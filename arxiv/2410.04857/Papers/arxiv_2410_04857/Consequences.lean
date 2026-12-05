module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim Cera Da Conceição, "Multinomial
   Catalan Numbers and Lucas Analogues", arXiv:2410.04857 (v1), https://arxiv.org/abs/2410.04857
   (J. Integer Sequences 26 (2023) Article 23.9.7). Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_2410_04857.Lucasnomial

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# First Consequences: Valuation Bounds, Non-Integrality Families, and Defectiveness Criteria

This module formalizes Section 5 (`\label{Section5}`, `main.tex` lines 691–837) of Joaquim Cera Da
Conceição, *"Multinomial Catalan Numbers and Lucas Analogues"* (`arXiv:2410.04857v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_04857.not_dvd_den_lucasnomialCatalan_iff`,
  `Papers.arxiv_2410_04857.exists_int_cast_eq_lucasnomialCatalan_iff_not_dvd_den`, and
  `Papers.arxiv_2410_04857.exists_int_cast_eq_lucasnomialCatalan_iff_padicValInt`: prime
  denominator-divisibility and $p$-adic valuation characterizations of integrality of
  `lucasnomialCatalan P Q l n`.
- `Papers.arxiv_2410_04857.padicValInt_pow_le_centralLucasMultinomInt_of_lt_lucasRank` and
  `Papers.arxiv_2410_04857.not_dvd_den_lucasnomialCatalan_of_lt_lucasRank`: Theorem 19, proving
  $v_p(C_{U,l}(n)) \ge 0$ whenever $p \nmid Q$ and $\rho_U(p) > l$.
- `Papers.arxiv_2410_04857.lucasnomialCatalan_one_int` and
  `Papers.arxiv_2410_04857.isMultiCatalan_one`: Ekhad's integrality theorem for $C_{U,1}(n)$ on
  any regular Lucas sequence $U$.
- `Papers.arxiv_2410_04857.lucasnomialCatalan_not_int_of_lucasRank_eq_lt_prime` and
  `Papers.arxiv_2410_04857.not_isMultiCatalan_of_lucasRank_eq_lt_prime`: Lemma 20, non-integrality
  of $C_{U,l}(l p^j - 1)$ when $\rho_U(p) = l < p$.
- `Papers.arxiv_2410_04857.lucasnomialCatalan_succ_not_int_of_lucasRank` and
  `Papers.arxiv_2410_04857.not_isMultiCatalan_succ_of_lucasRank`: Proposition 21, non-integrality
  of $C_{U,p+1}(p q^j - 1)$ when $p > 3$, $\rho_U(p) = p + 1$, and $\rho_U(q) = p$.
- `Papers.arxiv_2410_04857.isDefective_of_isMultiCatalan` and
  `Papers.arxiv_2410_04857.isDefective_pred_of_isMultiCatalan`: Theorem 22,
  relating multi-Catalan Lucas sequences to $l$-defectiveness and $(l - 1)$-defectiveness.
- `Papers.arxiv_2410_04857.lucasnomialCatalan_not_int_of_rank_le_min` and
  `Papers.arxiv_2410_04857.not_isMultiCatalan_of_rank_le_min`: Lemma 23,
  non-integrality of $C_{U,l}(\rho p^j - 1)$ for $j \ge 1$ when $\rho \le l \le \min(2\rho, p - 1)$.
- `Papers.arxiv_2410_04857.padicValInt_pow_le_of_pred_prime_le_rank`,
  `Papers.arxiv_2410_04857.not_dvd_den_lucasnomialCatalan_of_pred_prime_le_rank`,
  `Papers.arxiv_2410_04857.padicValInt_centralLucasMultinomInt_rank_sub_one_of_exception`,
  `Papers.arxiv_2410_04857.lucasnomialCatalan_rank_sub_one_not_int_of_exception`,
  `Papers.arxiv_2410_04857.padicValInt_pow_le_of_rank_eq_sub_legendreSym`, and
  `Papers.arxiv_2410_04857.not_dvd_den_lucasnomialCatalan_of_rank_eq_sub_legendreSym`: Lemma 24,
  both in generalized prime-independent form (`p - 1 ≤ ρ`) and in literal
  Legendre-symbol form, together with exact valuation evaluation at the exceptional index
  $n = \rho - 1$.

## Source correspondence

- `\label{Section5}` (`main.tex` lines 694–696): `not_dvd_den_lucasnomialCatalan_iff`,
  `exists_int_cast_eq_lucasnomialCatalan_iff_not_dvd_den`,
  `exists_int_cast_eq_lucasnomialCatalan_iff_padicValInt`.
- `\label{ThmRho>l}` (`main.tex` lines 697–708):
  `padicValInt_pow_le_centralLucasMultinomInt_of_lt_lucasRank`,
  `not_dvd_den_lucasnomialCatalan_of_lt_lucasRank`.
- Ekhad's $l = 1$ integrality (`main.tex` lines 710–711): `lucasnomialCatalan_one_int`,
  `isMultiCatalan_one`.
- `\label{lemmap>l}` (`main.tex` lines 715–728):
  `lucasnomialCatalan_not_int_of_lucasRank_eq_lt_prime`,
  `not_isMultiCatalan_of_lucasRank_eq_lt_prime`.
- `\label{Propp+1}` (`main.tex` lines 733–748): `lucasnomialCatalan_succ_not_int_of_lucasRank`,
  `not_isMultiCatalan_succ_of_lucasRank`.
- `\label{thmDefect}` (`main.tex` lines 751–762): `isDefective_of_isMultiCatalan`,
  `isDefective_pred_of_isMultiCatalan`.
- `\label{lemmarho<2rho}` (`main.tex` lines 767–785): `lucasnomialCatalan_not_int_of_rank_le_min`,
  `not_isMultiCatalan_of_rank_le_min`.
- `\label{lemmap+1<l<}` (`main.tex` lines 790–836): `padicValInt_pow_le_of_pred_prime_le_rank`,
  `not_dvd_den_lucasnomialCatalan_of_pred_prime_le_rank`,
  `padicValInt_centralLucasMultinomInt_rank_sub_one_of_exception`,
  `lucasnomialCatalan_rank_sub_one_not_int_of_exception`,
  `padicValInt_pow_le_of_rank_eq_sub_legendreSym`,
  `not_dvd_den_lucasnomialCatalan_of_rank_eq_sub_legendreSym`, `fib_section5_witness`.
-/

public section

namespace Papers.arxiv_2410_04857

private lemma coprime_natAbs_of_not_dvd {p : ℕ} {Q : ℤ} (hp : p.Prime) (hpQ : ¬ (p : ℤ) ∣ Q) :
    Nat.Coprime p Q.natAbs :=
  hp.coprime_iff_not_dvd.mpr fun h ↦ hpQ (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))

private lemma two_le_lucasRank_of_not_dvd {P Q : ℤ} {p : ℕ} (hp : p.Prime) (hpQ : ¬ (p : ℤ) ∣ Q) :
    2 ≤ lucasRank P Q p := by
  have hcop := coprime_natAbs_of_not_dvd hp hpQ
  have hpos := lucasRank_pos P hp.one_lt.le hcop
  by_contra! hlt
  have hd := dvd_lucasSeqInt_lucasRank P hp.one_lt.le hcop
  rw [show lucasRank P Q p = 1 by omega, lucasSeqInt_one] at hd
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hd)

private lemma pv_nat_mul {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [Nat.padicValNat_def]
  exact Nat.multiplicity_mul ha hb

private lemma pv_nat_zero {p a : ℕ} (hp : p.Prime) (h : ¬ p ∣ a) : padicValNat p a = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd h

private lemma pv_nat_pow {p k : ℕ} (hp : p.Prime) : padicValNat p (p ^ k) = k := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def]
  exact multiplicity_pow_self_of_prime hp.prime k

private lemma pv_nat_pos_iff {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) :
    0 < padicValNat p a ↔ p ∣ a := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def, show 0 < multiplicity p a ↔ 1 ≤ multiplicity p a by omega,
    ← multiplicity_dvd_iff_le ha, pow_one]

private lemma padicValInt_pow_eq {p : ℕ} (hp : p.Prime) {u : ℤ} (hu : u ≠ 0) (l : ℕ) :
    padicValInt p (u ^ l) = l * padicValInt p u := by
  have : Fact p.Prime := ⟨hp⟩
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ', padicValInt.mul hu (pow_ne_zero l hu), ih, Nat.succ_mul, add_comm]

/-! ### 1. Prime Denominator and Valuation Criteria for Integrality -/

private lemma not_dvd_den_div_int_iff {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) {p : ℕ} (hp : p.Prime) :
    ¬ p ∣ ((a : ℚ) / (b : ℚ)).den ↔ padicValInt p b ≤ padicValInt p a := by
  have : Fact p.Prime := ⟨hp⟩
  set q : ℚ := (a : ℚ) / (b : ℚ)
  have hq_ne : q ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr ha) (Int.cast_ne_zero.mpr hb)
  have hnum_ne : q.num ≠ 0 := Rat.num_ne_zero.mpr hq_ne
  have hden_ne : (q.den : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hcross : q.num * b = a * (q.den : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := q.num_div_den
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr q.den_nz) (Int.cast_ne_zero.mpr hb)] at h1
    exact_mod_cast h1
  have hval_eq :
      padicValInt p q.num + padicValInt p b = padicValInt p a + padicValInt p (q.den : ℤ) := by
    have hv := congrArg (padicValInt p) hcross
    rwa [padicValInt.mul hnum_ne hb, padicValInt.mul ha hden_ne] at hv
  refine ⟨fun hndvd ↦ ?_, fun hle hdvd ↦ ?_⟩
  · have hv_den : padicValInt p (q.den : ℤ) = 0 :=
      padicValInt.eq_zero_of_not_dvd fun h ↦ hndvd (Int.natCast_dvd_natCast.mp h)
    omega
  · have hndvd_num : ¬ (p : ℤ) ∣ q.num := fun hnum ↦ by
      have hp_num_abs : p ∣ q.num.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hnum)
      exact hp.not_dvd_one (q.reduced ▸ Nat.dvd_gcd hp_num_abs hdvd)
    have hv_num : padicValInt p q.num = 0 := padicValInt.eq_zero_of_not_dvd hndvd_num
    have hv_den_pos : 1 ≤ padicValInt p (q.den : ℤ) :=
      ((padicValInt_dvd_iff 1 (q.den : ℤ)).mp
        (by simpa only [pow_one] using Int.natCast_dvd_natCast.mpr hdvd)).resolve_left hden_ne
    omega

/-- For any non-degenerate Lucas sequence $U(P, Q)$ and prime $p$, $p$ does not divide the reduced
denominator of $C_{U,l}(n)$ if and only if $l \, v_p(U_{n+1}) \le v_p\bigl(\binom{(l+1)n}{n}_{U,l}
\bigr)$. -/
theorem not_dvd_den_lucasnomialCatalan_iff {P Q : ℤ} (hU : LucasSequence.IsNonDegenerate P Q)
    {p : ℕ} (hp : p.Prime) (l n : ℕ) :
    ¬ p ∣ (lucasnomialCatalan P Q l n).den ↔
      l * padicValInt p (lucasSeqInt P Q (n + 1)) ≤
        padicValInt p (centralLucasMultinomInt P Q l n) := by
  have hu_ne : lucasSeqInt P Q (n + 1) ≠ 0 :=
    (LucasSequence.isNonDegenerate_iff.mp hU).2.2 (n + 1) (Nat.succ_pos n)
  have hc_ne : centralLucasMultinomInt P Q l n ≠ 0 := centralLucasMultinomInt_ne_zero hU l n
  rw [lucasnomialCatalan_def, ← cast_centralLucasMultinomInt_eq hU, ← Int.cast_pow,
    not_dvd_den_div_int_iff hc_ne (pow_ne_zero l hu_ne) hp, padicValInt_pow_eq hp hu_ne l]

/-- A rational $l$-Lucasnomial Catalan number $C_{U,l}(n)$ is an integer if and only if no prime $p$
divides its reduced denominator. -/
theorem exists_int_cast_eq_lucasnomialCatalan_iff_not_dvd_den (P Q : ℤ) (l n : ℕ) :
    (∃ z : ℤ, (z : ℚ) = lucasnomialCatalan P Q l n) ↔
      ∀ p : ℕ, p.Prime → ¬ p ∣ (lucasnomialCatalan P Q l n).den := by
  set q := lucasnomialCatalan P Q l n
  refine ⟨fun ⟨z, hz⟩ p hp ↦ ?_, fun hno ↦ ?_⟩
  · have hden : q.den = 1 := by rw [← hz]; exact Rat.den_intCast z
    rw [hden]; exact hp.not_dvd_one
  · have hden1 : q.den = 1 := by
      by_contra hne1
      obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne1
      exact hno p hp hdvd
    exact ⟨q.num, by have h := q.num_div_den; rwa [hden1, Nat.cast_one, div_one] at h⟩

/-- Prime-valuation characterization of integrality of $C_{U,l}(n)$ for a non-degenerate Lucas
sequence $U(P, Q)$: $C_{U,l}(n) \in \mathbb{Z}$ if and only if
$l \, v_p(U_{n+1}) \le v_p\bigl(\binom{(l+1)n}{n}_{U,l}\bigr)$ for every prime $p \mid U_{n+1}$. -/
theorem exists_int_cast_eq_lucasnomialCatalan_iff_padicValInt {P Q : ℤ}
    (hU : LucasSequence.IsNonDegenerate P Q) (l n : ℕ) :
    (∃ z : ℤ, (z : ℚ) = lucasnomialCatalan P Q l n) ↔
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ lucasSeqInt P Q (n + 1) →
        l * padicValInt p (lucasSeqInt P Q (n + 1)) ≤
          padicValInt p (centralLucasMultinomInt P Q l n) := by
  rw [exists_int_cast_eq_lucasnomialCatalan_iff_not_dvd_den]
  refine ⟨fun h p hp _ ↦ (not_dvd_den_lucasnomialCatalan_iff hU hp l n).mp (h p hp),
    fun h p hp ↦ (not_dvd_den_lucasnomialCatalan_iff hU hp l n).mpr ?_⟩
  by_cases hdvd : (p : ℤ) ∣ lucasSeqInt P Q (n + 1)
  · exact h p hp hdvd
  · have : Fact p.Prime := ⟨hp⟩
    rw [padicValInt.eq_zero_of_not_dvd hdvd, mul_zero]
    exact Nat.zero_le _

/-! ### 2. Parametrization of `p ∣ U_{n+1}` and Theorem 19 -/

private lemma padicValInt_lucasSeqInt_param {P Q : ℤ} (hU : LucasSequence.IsNonDegenerate P Q)
    {p : ℕ} (hp : p.Prime) (hpQ : ¬ (p : ℤ) ∣ Q) {lam : ℕ} (hlam : 1 ≤ lam)
    (hp_lam : ¬ p ∣ lam) (j : ℕ) :
    let ρ := lucasRank P Q p
    padicValInt p (lucasSeqInt P Q (lam * ρ * p ^ j - 1 + 1)) =
      padicValInt p (lucasSeqInt P Q ρ) + j + lucasDyadicDeltaAt P Q p j := by
  intro ρ
  have hρ_pos : 1 ≤ ρ := lucasRank_pos_of_not_dvd_Q P hp hpQ
  have hpj_pos : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
  have hm_pos : 1 ≤ lam * p ^ j := Nat.mul_pos hlam hpj_pos
  have hprod_pos : 1 ≤ lam * ρ * p ^ j := Nat.mul_pos (Nat.mul_pos hlam hρ_pos) hpj_pos
  have hpv : padicValNat p (lam * p ^ j) = j := by
    rw [pv_nat_mul hp (by omega) (by omega), pv_nat_zero hp hp_lam, zero_add, pv_nat_pow hp]
  rw [Nat.sub_add_cancel hprod_pos, show lam * ρ * p ^ j = ρ * (lam * p ^ j) by ring,
    padicValInt_lucasSeqInt_lucasRank_mul hU hp hpQ hm_pos, hpv]

private lemma exists_param_of_dvd_lucasSeqInt {P Q : ℤ} {p n : ℕ} (hp : p.Prime)
    (hpQ : ¬ (p : ℤ) ∣ Q) (hdvd : (p : ℤ) ∣ lucasSeqInt P Q (n + 1)) :
    ∃ lam j : ℕ, 1 ≤ lam ∧ ¬ p ∣ lam ∧ n = lam * lucasRank P Q p * p ^ j - 1 := by
  set ρ := lucasRank P Q p
  obtain ⟨m, hm⟩ := (dvd_lucasSeqInt_iff_lucasRank_dvd hp hpQ (n + 1)).mp hdvd
  have hm_ne : m ≠ 0 := fun h0 ↦ by simp [h0] at hm
  set j := multiplicity p m
  set lam := m.divMaxPow p
  have hm_eq : p ^ j * lam = m := Nat.pow_multiplicity_mul_divMaxPow p m
  have hlam_pos : 1 ≤ lam := Nat.pos_of_ne_zero fun h0 ↦ hm_ne (by rw [← hm_eq, h0, mul_zero])
  have hlam_ndvd : ¬ p ∣ lam := Nat.not_dvd_divMaxPow hp.one_lt hm_ne
  refine ⟨lam, j, hlam_pos, hlam_ndvd, ?_⟩
  have h1 : n + 1 = lam * ρ * p ^ j := by rw [hm, ← hm_eq]; ring
  omega

/-- Theorem 19 (`\label{ThmRho>l}`, `main.tex` lines 697–708), valuation form: if $p \nmid Q$ is a
prime with $\rho_U(p) > l$, then $l \, v_p(U_{n+1}) \le v_p\bigl(\binom{(l+1)n}{n}_{U,l}\bigr)$ for
all $n \ge 0$. -/
theorem padicValInt_pow_le_centralLucasMultinomInt_of_lt_lucasRank {P Q : ℤ}
    (hU : LucasSequence.IsNonDegenerate P Q) {p l : ℕ} (hp : p.Prime) (hpQ : ¬ (p : ℤ) ∣ Q)
    (hl : l < lucasRank P Q p) (n : ℕ) :
    l * padicValInt p (lucasSeqInt P Q (n + 1)) ≤
      padicValInt p (centralLucasMultinomInt P Q l n) := by
  by_cases hdvd : (p : ℤ) ∣ lucasSeqInt P Q (n + 1)
  · obtain ⟨lam, j, hlam, hp_lam, rfl⟩ := exists_param_of_dvd_lucasSeqInt hp hpQ hdvd
    set ρ := lucasRank P Q p
    set K := padicValInt p (lucasSeqInt P Q ρ) + j + lucasDyadicDeltaAt P Q p j
    rw [padicValInt_lucasSeqInt_param hU hp hpQ hlam hp_lam j,
      padicValInt_centralLucasMultinomInt hU hp]
    calc
      l * K = ∑ _i ∈ Finset.Icc 1 l, K := by simp [Nat.card_Icc]
      _ ≤ ∑ i ∈ Finset.Icc 1 l,
            padicValInt p (lucasBinomInt P Q ((i + 1) * (lam * ρ * p ^ j - 1))
              (lam * ρ * p ^ j - 1)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        obtain ⟨hi1, hil⟩ := Finset.mem_Icc.mp hi
        have hi_lt : i < ρ := lt_of_le_of_lt hil hl
        have hle := le_padicValInt_lucasBinomInt_le_rank hU hp hpQ (j := j) hlam hp_lam hi1 hi_lt.le
        dsimp only at hle
        simp only [show i < lucasRank P Q p from hi_lt, ↓reduceIte] at hle
        dsimp only [K, ρ]
        omega
  · have : Fact p.Prime := ⟨hp⟩
    rw [padicValInt.eq_zero_of_not_dvd hdvd, mul_zero]
    exact Nat.zero_le _

/-- Theorem 19 (`\label{ThmRho>l}`, `main.tex` lines 697–708): if $p \nmid Q$ satisfies
$\rho_U(p) > l$, then $v_p(C_{U,l}(n)) \ge 0$ (equivalently, $p$ does not divide the reduced
denominator of $C_{U,l}(n)$) for all $n$. -/
theorem not_dvd_den_lucasnomialCatalan_of_lt_lucasRank {P Q : ℤ}
    (hU : LucasSequence.IsNonDegenerate P Q) {p l : ℕ} (hp : p.Prime) (hpQ : ¬ (p : ℤ) ∣ Q)
    (hl : l < lucasRank P Q p) (n : ℕ) :
    ¬ p ∣ (lucasnomialCatalan P Q l n).den :=
  (not_dvd_den_lucasnomialCatalan_iff hU hp l n).mpr
    (padicValInt_pow_le_centralLucasMultinomInt_of_lt_lucasRank hU hp hpQ hl n)

/-! ### 3. Ekhad's Integrality Theorem for `l = 1` (`main.tex` lines 710–711) -/

/-- Ekhad's theorem (`main.tex` lines 710–711): for any regular Lucas sequence $U(P, Q)$, every
Lucasnomial Catalan number $C_{U,1}(n)$ is an integer. -/
theorem lucasnomialCatalan_one_int {P Q : ℤ} (hU : LucasSequence.IsRegular P Q) (n : ℕ) :
    ∃ z : ℤ, (z : ℚ) = lucasnomialCatalan P Q 1 n := by
  have hnd : LucasSequence.IsNonDegenerate P Q := (LucasSequence.isRegular_iff.mp hU).1
  rw [exists_int_cast_eq_lucasnomialCatalan_iff_padicValInt hnd 1 n]
  intro p hp hdvd
  have hpQ : ¬ (p : ℤ) ∣ Q :=
    (exists_pos_dvd_lucasSeqInt_iff hU hp).mp ⟨n + 1, Nat.succ_pos n, hdvd⟩
  have h2ρ : 2 ≤ lucasRank P Q p := two_le_lucasRank_of_not_dvd hp hpQ
  exact padicValInt_pow_le_centralLucasMultinomInt_of_lt_lucasRank hnd hp hpQ (by omega) n

/-- For any regular Lucas sequence $U(P, Q)$, $C_{U,1}$ is a multi-Catalan sequence. -/
theorem isMultiCatalan_one {P Q : ℤ} (hU : LucasSequence.IsRegular P Q) :
    IsMultiCatalan P Q 1 := by
  rw [isMultiCatalan_iff]
  refine Set.Finite.subset Set.finite_empty fun n hn ↦ ?_
  exact False.elim (hn.2 (lucasnomialCatalan_one_int hU n))

/-! ### 4. Lemma 20 and Infinite Non-Integral Families -/

private lemma not_isMultiCatalan_of_prime_pow_family {P Q : ℤ} {l k q : ℕ} (hk : 1 ≤ k)
    (hq : q.Prime)
    (hnot : ∀ j : ℕ, 1 ≤ j → ¬ ∃ z : ℤ, (z : ℚ) = lucasnomialCatalan P Q l (k * q ^ j - 1)) :
    ¬ IsMultiCatalan P Q l := by
  rw [isMultiCatalan_iff]
  intro hfin
  let f : ℕ → ℕ := fun j ↦ k * q ^ (j + 1) - 1
  have hpos : ∀ j, 1 ≤ f j := fun j ↦ by
    dsimp only [f]
    have hqj : 2 ≤ q ^ (j + 1) :=
      le_trans hq.two_le (le_self_pow₀ hq.one_lt.le (Nat.succ_ne_zero j))
    have : 2 ≤ k * q ^ (j + 1) := le_trans hqj (Nat.le_mul_of_pos_left _ hk)
    omega
  have hmono : StrictMono f := fun a b hab ↦ by
    dsimp only [f]
    have hpow : q ^ (a + 1) < q ^ (b + 1) :=
      Nat.pow_lt_pow_right hq.one_lt (Nat.succ_lt_succ hab)
    have hmul : k * q ^ (a + 1) < k * q ^ (b + 1) := Nat.mul_lt_mul_of_pos_left hpow hk
    have ha1 : 1 ≤ k * q ^ (a + 1) := Nat.mul_pos hk (pow_pos hq.pos _)
    omega
  exact Set.infinite_range_of_injective hmono.injective
    (hfin.subset fun _ ⟨j, hj⟩ ↦ hj ▸ ⟨hpos j, hnot (j + 1) (Nat.succ_pos j)⟩)

private lemma padicValInt_lucasRank_pos {P Q : ℤ} (hU : LucasSequence.IsNonDegenerate P Q)
    {p : ℕ} (hp : p.Prime) (hpQ : ¬ (p : ℤ) ∣ Q) :
    1 ≤ padicValInt p (lucasSeqInt P Q (lucasRank P Q p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcop := coprime_natAbs_of_not_dvd hp hpQ
  have hρ_pos := lucasRank_pos P hp.one_lt.le hcop
  have hdvd := dvd_lucasSeqInt_lucasRank P hp.one_lt.le hcop
  have hne := (LucasSequence.isNonDegenerate_iff.mp hU).2.2 (lucasRank P Q p) hρ_pos
  exact ((padicValInt_dvd_iff 1 _).mp (by simpa only [pow_one] using hdvd)).resolve_left hne

/-- Lemma 20 (`\label{lemmap>l}`, `main.tex` lines 715–728): if $p > l$ is a prime with $p \nmid Q$
and $\rho_U(p) = l$, then $C_{U,l}(l p^j - 1)$ is not an integer for every $j \ge 0$. -/
theorem lucasnomialCatalan_not_int_of_lucasRank_eq_lt_prime {P Q : ℤ}
    (hU : LucasSequence.IsNonDegenerate P Q) {p l : ℕ} (hp : p.Prime) (hpQ : ¬ (p : ℤ) ∣ Q)
    (hlp : l < p) (hrank : lucasRank P Q p = l) (j : ℕ) :
    ¬ ∃ z : ℤ, (z : ℚ) = lucasnomialCatalan P Q l (l * p ^ j - 1) := by
  rw [exists_int_cast_eq_lucasnomialCatalan_iff_not_dvd_den]
  push Not
  refine ⟨p, hp, ?_⟩
  by_contra hndvd
  have hval_le := (not_dvd_den_lucasnomialCatalan_iff hU hp l (l * p ^ j - 1)).mp hndvd
  have h2l : 2 ≤ l := hrank ▸ two_le_lucasRank_of_not_dvd hp hpQ
  have hp2 : p ≠ 2 := by omega
  have hn_eq : l * p ^ j - 1 = 1 * lucasRank P Q p * p ^ j - 1 := by rw [hrank, one_mul]
  have hv_den : padicValInt p (lucasSeqInt P Q (l * p ^ j - 1 + 1)) =
      padicValInt p (lucasSeqInt P Q l) + j := by
    rw [hn_eq, padicValInt_lucasSeqInt_param hU hp hpQ le_rfl hp.not_dvd_one j,
      lucasDyadicDeltaAt_of_ne_two P Q hp2, add_zero, hrank]
  set v := padicValInt p (lucasSeqInt P Q l)
  have hv_pos : 1 ≤ v := by dsimp only [v]; rw [← hrank]; exact padicValInt_lucasRank_pos hU hp hpQ
  have hterm : ∀ i ∈ Finset.Icc 1 l,
      padicValInt p (lucasBinomInt P Q ((i + 1) * (l * p ^ j - 1)) (l * p ^ j - 1)) =
        j + if i < l then v else 0 := by
    intro i hi
    obtain ⟨hi1, hil⟩ := Finset.mem_Icc.mp hi
    have hstep := padicValInt_lucasBinomInt_le_rank hU hp hpQ (lam := 1) (j := j) (i := i)
      le_rfl hp.not_dvd_one hi1 (hrank ▸ hil)
    dsimp only at hstep
    have hpv_i : padicValNat p (1 * (i + 1) - 1) = 0 := by
      rw [one_mul, Nat.add_sub_cancel]
      exact pv_nat_zero hp (Nat.not_dvd_of_pos_of_lt hi1 (lt_of_le_of_lt hil hlp))
    rw [← hn_eq] at hstep
    rw [hstep, lucasDyadicDelta_of_ne_two P Q hp2, ite_self, hpv_i, ite_self,
      show (1 : ℕ) - 1 = 0 from rfl, baseCarries_zero_left, hrank]
    simp only [add_zero]; rfl
  rw [hv_den, padicValInt_centralLucasMultinomInt hU hp, Finset.sum_congr rfl hterm,
    show Finset.Icc 1 l = insert l (Finset.Icc 1 (l - 1)) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp; omega)] at hval_le
  simp only [lt_self_iff_false, ↓reduceIte, add_zero] at hval_le
  have hsum_init :
      (∑ x ∈ Finset.Icc 1 (l - 1), (j + if x < l then v else 0)) = (l - 1) * (j + v) := by
    trans ∑ _x ∈ Finset.Icc 1 (l - 1), (j + v)
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx_lt : x < l := by have := (Finset.mem_Icc.mp hx).2; omega
      simp only [hx_lt, ↓reduceIte]
    · simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
      rw [show l - 1 + 1 - 1 = l - 1 by omega]
  rw [hsum_init] at hval_le
  have hmul_sub : (l - 1) * (j + v) + (j + v) = l * (j + v) := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
  have hl_mul : l * (v + j) = l * (j + v) := by ring
  omega

/-- Corollary of Lemma 20: if there exists a prime $p > l$ with $p \nmid Q$
and $\rho_U(p) = l$, then $C_{U,l}$ is not a multi-Catalan sequence. -/
theorem not_isMultiCatalan_of_lucasRank_eq_lt_prime {P Q : ℤ}
    (hU : LucasSequence.IsNonDegenerate P Q) {p l : ℕ} (hp : p.Prime) (hpQ : ¬ (p : ℤ) ∣ Q)
    (hlp : l < p) (hrank : lucasRank P Q p = l) :
    ¬ IsMultiCatalan P Q l := by
  have h1l : 1 ≤ l := by have := two_le_lucasRank_of_not_dvd (P := P) hp hpQ; omega
  exact not_isMultiCatalan_of_prime_pow_family h1l hp fun j _ ↦
    lucasnomialCatalan_not_int_of_lucasRank_eq_lt_prime hU hp hpQ hlp hrank j

/-! ### 5. Proposition 21 (`\label{Propp+1}`, `main.tex` lines 733–748) -/

private lemma succ_lt_of_odd_primes_dvd_sub_or_add {p q : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hq : q.Prime) (hq2 : 2 < q) (hdvd : p ∣ q - 1 ∨ p ∣ q + 1) :
    p + 1 < q := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hcop : Nat.Coprime 2 p :=
    Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr fun h2p ↦ by
      obtain ⟨k, hk⟩ := hp_odd; omega
  rcases hdvd with hm1 | hp1
  · have h2 : 2 ∣ q - 1 := by obtain ⟨k, rfl⟩ := hq_odd; exact ⟨k, by omega⟩
    have hle : 2 * p ≤ q - 1 := Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2 hm1)
    omega
  · have h2 : 2 ∣ q + 1 := by obtain ⟨k, rfl⟩ := hq_odd; exact ⟨k + 1, by ring⟩
    have hle : 2 * p ≤ q + 1 := Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2 hp1)
    omega

/-- Proposition 21 (`\label{Propp+1}`, `main.tex` lines 733–748): if $p > 3$ is a prime with
$\rho_U(p) = p + 1$ (which entails $p \nmid Q$ via `lucasRank_eq_zero_of_dvd_Q`) and $q \nmid Q$ is
a prime with $\rho_U(q) = p$, then $C_{U,p+1}(p q^j - 1)$ is not an integer for every $j \ge 0$. -/
theorem lucasnomialCatalan_succ_not_int_of_lucasRank {P Q : ℤ}
    (hU : LucasSequence.IsNonDegenerate P Q) {p q : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hrank_p : lucasRank P Q p = p + 1) (hq : q.Prime) (hqQ : ¬ (q : ℤ) ∣ Q)
    (hrank_q : lucasRank P Q q = p) (j : ℕ) :
    ¬ ∃ z : ℤ, (z : ℚ) = lucasnomialCatalan P Q (p + 1) (p * q ^ j - 1) := by
  have hpq : p ≠ q := fun heq ↦ by subst heq; omega
  have hq2 : 2 < q := by
    by_contra! hle2
    obtain rfl : q = 2 := by have := hq.two_le; omega
    rcases lucasRank_two_eq_two_or_three (P := P) hqQ with h2 | h3 <;> omega
  have : Fact q.Prime := ⟨hq⟩
  have hp_dvd_q : p ∣ q - 1 ∨ p ∣ q + 1 := by
    set Δ := P ^ 2 - 4 * Q
    have hdvd := lucasRank_dvd_sub_legendreSym (P := P) (Q := Q) hq2 hqQ
    rw [hrank_q] at hdvd
    by_cases hΔ0 : (Δ : ZMod q) = 0
    · rw [(legendreSym.eq_zero_iff q Δ).mpr hΔ0, sub_zero] at hdvd
      have hp_dvd_q' : p ∣ q := Int.natCast_dvd_natCast.mp hdvd
      exact absurd ((hq.dvd_iff_eq hp.ne_one).mp hp_dvd_q') hpq.symm
    · rcases legendreSym.eq_one_or_neg_one q hΔ0 with h1 | hm1
      · rw [h1, show (q : ℤ) - 1 = ((q - 1 : ℕ) : ℤ) by omega] at hdvd
        exact Or.inl (Int.natCast_dvd_natCast.mp hdvd)
      · rw [hm1, sub_neg_eq_add, show (q : ℤ) + 1 = ((q + 1 : ℕ) : ℤ) by push_cast; rfl] at hdvd
        exact Or.inr (Int.natCast_dvd_natCast.mp hdvd)
  have hp1_lt_q : p + 1 < q := succ_lt_of_odd_primes_dvd_sub_or_add hp hp3 hq hq2 hp_dvd_q
  have hq_ne2 : q ≠ 2 := by omega
  rw [exists_int_cast_eq_lucasnomialCatalan_iff_not_dvd_den]
  push Not
  refine ⟨q, hq, ?_⟩
  by_contra hndvd
  have hval_le := (not_dvd_den_lucasnomialCatalan_iff hU hq (p + 1) (p * q ^ j - 1)).mp hndvd
  have hn_eq : p * q ^ j - 1 = 1 * lucasRank P Q q * q ^ j - 1 := by rw [hrank_q, one_mul]
  have hv_den : padicValInt q (lucasSeqInt P Q (p * q ^ j - 1 + 1)) =
      padicValInt q (lucasSeqInt P Q p) + j := by
    rw [hn_eq, padicValInt_lucasSeqInt_param hU hq hqQ le_rfl hq.not_dvd_one j,
      lucasDyadicDeltaAt_of_ne_two P Q hq_ne2, add_zero, hrank_q]
  set v := padicValInt q (lucasSeqInt P Q p)
  have hv_pos : 1 ≤ v := by
    dsimp only [v]; rw [← hrank_q]; exact padicValInt_lucasRank_pos hU hq hqQ
  have hle_p : ∀ i ∈ Finset.Icc 1 p,
      padicValInt q (lucasBinomInt P Q ((i + 1) * (p * q ^ j - 1)) (p * q ^ j - 1)) =
        j + if i < p then v else 0 := by
    intro i hi
    obtain ⟨hi1, hip⟩ := Finset.mem_Icc.mp hi
    have hstep := padicValInt_lucasBinomInt_le_rank hU hq hqQ (lam := 1) (j := j) (i := i)
      le_rfl hq.not_dvd_one hi1 (hrank_q ▸ hip)
    dsimp only at hstep
    have hpv_i : padicValNat q (1 * (i + 1) - 1) = 0 := by
      rw [one_mul, Nat.add_sub_cancel]
      exact pv_nat_zero hq (Nat.not_dvd_of_pos_of_lt hi1 (by omega))
    rw [← hn_eq] at hstep
    rw [hstep, lucasDyadicDelta_of_ne_two P Q hq_ne2, ite_self, hpv_i, ite_self,
      show (1 : ℕ) - 1 = 0 from rfl, baseCarries_zero_left, hrank_q]
    simp only [add_zero]; rfl
  have hlast :
      padicValInt q (lucasBinomInt P Q ((p + 1 + 1) * (p * q ^ j - 1)) (p * q ^ j - 1)) =
        j + v := by
    have hstep := padicValInt_lucasBinomInt_gt_rank_lt_two_rank hU hq hqQ (lam := 1) (j := j)
      (i := p + 1) le_rfl hq.not_dvd_one (by omega) (by omega)
    dsimp only at hstep
    set s0 := if j = 0 then 1 else 0
    have hΛ_pos : 1 ≤ 1 * (p + 1 + 1) - 1 - s0 := by dsimp [s0]; split_ifs <;> omega
    have hΛ_lt : 1 * (p + 1 + 1) - 1 - s0 < q := by dsimp [s0]; split_ifs <;> omega
    have hpv_Λ : padicValNat q (1 * (p + 1 + 1) - 1 - s0) = 0 :=
      pv_nat_zero hq (Nat.not_dvd_of_pos_of_lt hΛ_pos hΛ_lt)
    rw [← hn_eq] at hstep
    rw [hstep, lucasDyadicDelta_of_ne_two P Q hq_ne2, ite_self, hpv_Λ,
      show (1 : ℕ) - 1 = 0 from rfl, baseCarries_zero_left, hrank_q]
    simp only [add_zero]; rfl
  rw [hv_den, padicValInt_centralLucasMultinomInt hU hq,
    show Finset.Icc 1 (p + 1) = insert (p + 1) (Finset.Icc 1 p) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), hlast, Finset.sum_congr rfl hle_p,
    show Finset.Icc 1 p = insert p (Finset.Icc 1 (p - 1)) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp; omega)] at hval_le
  simp only [lt_self_iff_false, ↓reduceIte, add_zero] at hval_le
  have hsum_init :
      (∑ x ∈ Finset.Icc 1 (p - 1), (j + if x < p then v else 0)) = (p - 1) * (j + v) := by
    trans ∑ _x ∈ Finset.Icc 1 (p - 1), (j + v)
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx_lt : x < p := by have := (Finset.mem_Icc.mp hx).2; omega
      simp only [hx_lt, ↓reduceIte]
    · simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
      rw [show p - 1 + 1 - 1 = p - 1 by omega]
  rw [hsum_init] at hval_le
  have hmul_sub : (p - 1) * (j + v) + (j + v) = p * (j + v) := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
  have hp_mul : (p + 1) * (v + j) = p * (j + v) + (j + v) := by ring
  omega

/-- Corollary of Proposition 21: under the hypotheses of Proposition 21,
$C_{U,p+1}$ is not a multi-Catalan sequence. -/
theorem not_isMultiCatalan_succ_of_lucasRank {P Q : ℤ}
    (hU : LucasSequence.IsNonDegenerate P Q) {p q : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hrank_p : lucasRank P Q p = p + 1) (hq : q.Prime) (hqQ : ¬ (q : ℤ) ∣ Q)
    (hrank_q : lucasRank P Q q = p) :
    ¬ IsMultiCatalan P Q (p + 1) :=
  not_isMultiCatalan_of_prime_pow_family (by omega : 1 ≤ p) hq fun j _ ↦
    lucasnomialCatalan_succ_not_int_of_lucasRank hU hp hp3 hrank_p hq hqQ hrank_q j

/-! ### 6. Theorem 22 (`\label{thmDefect}`, `main.tex` lines 751–762) -/

/-- Theorem 22(1) (`\label{thmDefect}`, `main.tex` line 754): for a $\Delta$-regular Lucas sequence
$U(P, Q)$ and $l \ge 2$, if $C_{U,l}$ is a multi-Catalan sequence and either $l - 1$ is not prime or
$\rho_U(l - 1) \ne l$, then $U$ is $l$-defective. -/
theorem isDefective_of_isMultiCatalan {P Q : ℤ} (hU : LucasSequence.IsDeltaRegular P Q)
    {l : ℕ} (hl : 2 ≤ l) (hmc : IsMultiCatalan P Q l)
    (h : ¬ (l - 1).Prime ∨ lucasRank P Q (l - 1) ≠ l) :
    LucasSequence.IsDefective P Q l := by
  have hnd : LucasSequence.IsNonDegenerate P Q :=
    (LucasSequence.isRegular_iff.mp (LucasSequence.isDeltaRegular_iff.mp hU).1).1
  rw [hU.isDefective_iff_forall_prime_rank (by omega : 1 ≤ l)]
  intro p hp hpΔ hrank
  have hpQ : ¬ (p : ℤ) ∣ Q := fun hq ↦ by
    have := lucasRank_eq_zero_of_dvd_Q (P := P) hp hq; omega
  have hp_le_l : p ≤ l := by
    by_contra! hlt
    exact not_isMultiCatalan_of_lucasRank_eq_lt_prime hnd hp hpQ hlt hrank hmc
  have hp_eq_pred : p = l - 1 := by
    by_cases hp2 : p = 2
    · subst hp2
      have h3 := lucasRank_two_of_not_dvd_disc hpQ hpΔ
      omega
    · have hp2_lt : 2 < p := by have := hp.two_le; omega
      have : Fact p.Prime := ⟨hp⟩
      set Δ := P ^ 2 - 4 * Q
      have hΔ0 : (Δ : ZMod p) ≠ 0 := fun h0 ↦
        hpΔ ((ZMod.intCast_zmod_eq_zero_iff_dvd Δ p).mp h0)
      have hdvd := lucasRank_dvd_sub_legendreSym (P := P) (Q := Q) hp2_lt hpQ
      rw [hrank] at hdvd
      rcases legendreSym.eq_one_or_neg_one p hΔ0 with h1 | hm1
      · rw [h1, show (p : ℤ) - 1 = ((p - 1 : ℕ) : ℤ) by omega] at hdvd
        have hnat : l ∣ p - 1 := Int.natCast_dvd_natCast.mp hdvd
        exact absurd (Nat.le_of_dvd (by omega) hnat) (by omega)
      · rw [hm1, sub_neg_eq_add, show (p : ℤ) + 1 = ((p + 1 : ℕ) : ℤ) by push_cast; rfl] at hdvd
        have hnat : l ∣ p + 1 := Int.natCast_dvd_natCast.mp hdvd
        have hle := Nat.le_of_dvd (by omega) hnat
        have hp_ne_l : p ≠ l := fun heq ↦
          hp.not_dvd_one (by subst heq; exact (Nat.dvd_add_right (dvd_refl p)).mp hnat)
        omega
  rcases h with hnotp | hnerank
  · exact hnotp (hp_eq_pred ▸ hp)
  · exact hnerank (hp_eq_pred ▸ hrank)

/-- Theorem 22(2) (`\label{thmDefect}`, `main.tex` line 756): for a $\Delta$-regular Lucas sequence
$U(P, Q)$ and $l \ge 2$, if $C_{U,l}$ is a multi-Catalan sequence and $l - 1 > 3$ is a prime of rank
$l$ in $U$, then $U$ is $(l - 1)$-defective. -/
theorem isDefective_pred_of_isMultiCatalan {P Q : ℤ} (hU : LucasSequence.IsDeltaRegular P Q)
    {l : ℕ} (hl : 2 ≤ l) (hmc : IsMultiCatalan P Q l)
    (hp : (l - 1).Prime) (hp3 : 3 < l - 1) (hrank : lucasRank P Q (l - 1) = l) :
    LucasSequence.IsDefective P Q (l - 1) := by
  have hnd : LucasSequence.IsNonDegenerate P Q :=
    (LucasSequence.isRegular_iff.mp (LucasSequence.isDeltaRegular_iff.mp hU).1).1
  rw [hU.isDefective_iff_forall_prime_rank (by omega : 1 ≤ l - 1)]
  intro q hq _ hrank_q
  have hqQ : ¬ (q : ℤ) ∣ Q := fun hdiv ↦ by
    have := lucasRank_eq_zero_of_dvd_Q (P := P) hq hdiv; omega
  have hl_eq : l = (l - 1) + 1 := by omega
  exact not_isMultiCatalan_succ_of_lucasRank hnd hp hp3 (hl_eq ▸ hrank) hq hqQ hrank_q
    (hl_eq ▸ hmc)

/-! ### 7. Lemma 23 (`\label{lemmarho<2rho}`, `main.tex` lines 767–785) -/

/-- Lemma 23 (`\label{lemmarho<2rho}`, `main.tex` lines 767–785): if $p \nmid Q$ is an odd prime of
rank $\rho = \rho_U(p)$ with $\rho \le l \le \min(2\rho, p - 1)$, then $C_{U,l}(\rho p^j - 1)$ is
not an integer for every $j \ge 1$. -/
theorem lucasnomialCatalan_not_int_of_rank_le_min {P Q : ℤ}
    (hU : LucasSequence.IsNonDegenerate P Q) {p l j : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpQ : ¬ (p : ℤ) ∣ Q) (hρl : lucasRank P Q p ≤ l)
    (hl_ub : l ≤ min (2 * lucasRank P Q p) (p - 1)) (hj : 1 ≤ j) :
    ¬ ∃ z : ℤ, (z : ℚ) = lucasnomialCatalan P Q l (lucasRank P Q p * p ^ j - 1) := by
  set ρ := lucasRank P Q p
  have h2ρ : 2 ≤ ρ := two_le_lucasRank_of_not_dvd hp hpQ
  have hp_gt2 : 2 < p := by have := hp.two_le; omega
  have hl_2ρ : l ≤ 2 * ρ := le_trans hl_ub (min_le_left _ _)
  have hl_lt_p : l < p := by have := le_trans hl_ub (min_le_right _ _); omega
  rw [exists_int_cast_eq_lucasnomialCatalan_iff_not_dvd_den]
  push Not
  refine ⟨p, hp, ?_⟩
  by_contra hndvd
  have hval_le := (not_dvd_den_lucasnomialCatalan_iff hU hp l (ρ * p ^ j - 1)).mp hndvd
  have hn_eq : ρ * p ^ j - 1 = 1 * lucasRank P Q p * p ^ j - 1 := by rw [one_mul]
  have hv_den : padicValInt p (lucasSeqInt P Q (ρ * p ^ j - 1 + 1)) =
      padicValInt p (lucasSeqInt P Q ρ) + j := by
    rw [hn_eq, padicValInt_lucasSeqInt_param hU hp hpQ le_rfl hp.not_dvd_one j,
      lucasDyadicDeltaAt_of_ne_two P Q hp2, add_zero]
  set v := padicValInt p (lucasSeqInt P Q ρ)
  have hv_pos : 1 ≤ v := padicValInt_lucasRank_pos hU hp hpQ
  set f : ℕ → ℕ := fun i ↦
    padicValInt p (lucasBinomInt P Q ((i + 1) * (ρ * p ^ j - 1)) (ρ * p ^ j - 1))
  have hf_ρ : f ρ = j := by
    have hstep := padicValInt_lucasBinomInt_le_rank hU hp hpQ (lam := 1) (j := j) (i := ρ)
      le_rfl hp.not_dvd_one (by omega) le_rfl
    dsimp only at hstep
    have hpv : padicValNat p (1 * (ρ + 1) - 1) = 0 := by
      rw [one_mul, Nat.add_sub_cancel]
      exact pv_nat_zero hp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    dsimp only [f]
    rw [← hn_eq] at hstep
    rw [hstep, lucasDyadicDelta_of_ne_two P Q hp2, ite_self, hpv, ite_self,
      show (1 : ℕ) - 1 = 0 from rfl, baseCarries_zero_left]
    simp only [show ¬ ρ < lucasRank P Q p from lt_irrefl _, ↓reduceIte, add_zero]
  have hf_le : ∀ i ∈ (Finset.Icc 1 l).erase ρ, f i ≤ j + v := by
    intro i hi
    obtain ⟨hne, hi_mem⟩ := Finset.mem_erase.mp hi
    obtain ⟨hi1, hil⟩ := Finset.mem_Icc.mp hi_mem
    have hpv_i : padicValNat p i = 0 :=
      pv_nat_zero hp (Nat.not_dvd_of_pos_of_lt hi1 (lt_of_le_of_lt hil hl_lt_p))
    rcases lt_or_gt_of_ne hne with hi_lt | hi_gt
    · have hstep := padicValInt_lucasBinomInt_le_rank hU hp hpQ (lam := 1) (j := j) (i := i)
        le_rfl hp.not_dvd_one hi1 hi_lt.le
      dsimp only at hstep; dsimp only [f]
      rw [← hn_eq] at hstep
      rw [hstep, lucasDyadicDelta_of_ne_two P Q hp2, ite_self, one_mul, Nat.add_sub_cancel, hpv_i,
        ite_self, show (1 : ℕ) - 1 = 0 from rfl, baseCarries_zero_left]
      simp only [show i < lucasRank P Q p from hi_lt, ↓reduceIte, add_zero]; exact le_rfl
    · rcases lt_or_eq_of_le (le_trans hil hl_2ρ) with hi_lt2 | rfl
      · have hstep := padicValInt_lucasBinomInt_gt_rank_lt_two_rank hU hp hpQ (lam := 1) (j := j)
          (i := i) le_rfl hp.not_dvd_one hi_gt hi_lt2
        dsimp only at hstep; dsimp only [f]
        rw [← hn_eq] at hstep
        simp only [show j ≠ 0 by omega, ↓reduceIte, Nat.sub_zero, one_mul, Nat.add_sub_cancel,
          lucasDyadicDelta_of_ne_two P Q hp2, ite_self, hpv_i,
          show (1 : ℕ) - 1 = 0 from rfl, baseCarries_zero_left, add_zero] at hstep
        exact hstep.le
      · have hstep := padicValInt_lucasBinomInt_eq_two_rank hU hp hpQ (lam := 1) (j := j)
          le_rfl hp.not_dvd_one
        dsimp only at hstep; dsimp only [f]
        rw [← hn_eq] at hstep
        change padicValNat p (2 * lucasRank P Q p) = 0 at hpv_i
        simp only [show (1 : ℕ) - 1 = 0 from rfl, baseCarries_zero_left, zero_add, hp_gt2,
          ↓reduceIte, show 0 < j by omega, one_mul, Nat.add_sub_cancel, hpv_i, add_zero] at hstep
        rw [hstep]; omega
  rw [hv_den, padicValInt_centralLucasMultinomInt hU hp] at hval_le
  change l * (v + j) ≤ ∑ i ∈ Finset.Icc 1 l, f i at hval_le
  have hρ_mem : ρ ∈ Finset.Icc 1 l := Finset.mem_Icc.mpr ⟨by omega, hρl⟩
  have hsum_ub : ∑ i ∈ Finset.Icc 1 l, f i ≤ j + (l - 1) * (j + v) := by
    rw [← Finset.add_sum_erase _ _ hρ_mem, hf_ρ]
    have hcard : ((Finset.Icc 1 l).erase ρ).card = l - 1 := by
      rw [Finset.card_erase_of_mem hρ_mem, Nat.card_Icc]; omega
    calc
      j + ∑ i ∈ (Finset.Icc 1 l).erase ρ, f i
        ≤ j + ∑ _i ∈ (Finset.Icc 1 l).erase ρ, (j + v) :=
          Nat.add_le_add_left (Finset.sum_le_sum hf_le) j
      _ = j + (l - 1) * (j + v) := by simp [hcard]
  have hmul_sub : (l - 1) * (j + v) + (j + v) = l * (j + v) := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
  have hl_mul : l * (v + j) = l * (j + v) := by ring
  omega

/-- Corollary of Lemma 23: if there exists an odd prime $p \nmid Q$ of
rank $\rho$ in $U$ with $\rho \le l \le \min(2\rho, p - 1)$, then $C_{U,l}$ is not a multi-Catalan
sequence. -/
theorem not_isMultiCatalan_of_rank_le_min {P Q : ℤ}
    (hU : LucasSequence.IsNonDegenerate P Q) {p l : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpQ : ¬ (p : ℤ) ∣ Q) (hρl : lucasRank P Q p ≤ l)
    (hl_ub : l ≤ min (2 * lucasRank P Q p) (p - 1)) :
    ¬ IsMultiCatalan P Q l := by
  have hρ_pos : 1 ≤ lucasRank P Q p := lucasRank_pos_of_not_dvd_Q P hp hpQ
  exact not_isMultiCatalan_of_prime_pow_family hρ_pos hp fun j hj ↦
    lucasnomialCatalan_not_int_of_rank_le_min hU hp hp2 hpQ hρl hl_ub hj

/-! ### 8. Lemma 24 (`\label{lemmap+1<l<}`, `main.tex` lines 790–836) -/

private lemma exists_inv_index_mod_prime {p lam : ℕ} (hp : p.Prime) (hlam_ndvd : ¬ p ∣ lam) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ p - 1 ∧ p ∣ lam * r - 1 ∧
      (lam % p ≠ 1 → 2 ≤ r) := by
  have : Fact p.Prime := ⟨hp⟩
  have hlam_zmod : (lam : ZMod p) ≠ 0 := fun h0 ↦
    hlam_ndvd ((ZMod.natCast_eq_zero_iff lam p).mp h0)
  set x : ZMod p := (lam : ZMod p)⁻¹
  have hx_ne : x ≠ 0 := inv_ne_zero hlam_zmod
  set r := x.val
  have hr_lt : r < p := x.val_lt
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 ↦ hx_ne (by
    rw [← ZMod.natCast_zmod_val x]; change (r : ZMod p) = 0; rw [hr0, Nat.cast_zero])
  have hmul_zmod : ((lam * r : ℕ) : ZMod p) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val x, mul_inv_cancel₀ hlam_zmod]
  have hlam_pos : 1 ≤ lam := Nat.pos_of_ne_zero fun h0 ↦ hlam_ndvd (h0 ▸ dvd_zero p)
  have hdvd : p ∣ lam * r - 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hge : 1 ≤ lam * r := Nat.mul_pos hlam_pos hr_pos
    rw [Nat.cast_sub hge, hmul_zmod, Nat.cast_one, sub_self]
  refine ⟨r, hr_pos, by omega, hdvd, fun hmod_ne ↦ ?_⟩
  by_contra! hr1
  have hr_eq1 : r = 1 := by omega
  rw [hr_eq1, mul_one, ← Nat.cast_one] at hmul_zmod
  have hmod1 : lam % p = 1 % p := by
    have h1 := congrArg ZMod.val hmul_zmod
    rwa [ZMod.val_natCast, ZMod.val_natCast] at h1
  rw [Nat.mod_eq_of_lt hp.one_lt] at hmod1
  exact hmod_ne hmod1

private lemma one_le_baseCarries_of_lt_and_ge {p a b : ℕ} (hp : p.Prime) (ha : a < p)
    (hb : b < p) (hab : p ≤ a + b) :
    1 ≤ baseCarries p a b := by
  rw [baseCarries_of_two_le hp.two_le]
  have hlog : 1 ≤ Nat.log p (a + b) :=
    Nat.le_log_of_pow_le hp.one_lt (by simpa only [pow_one] using hab)
  have hmem : 1 ∈ (Finset.Ico 1 (Nat.log p (a + b) + 1)).filter
      (fun k ↦ p ^ k ≤ a % p ^ k + b % p ^ k) := by
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨le_rfl, by omega⟩, ?_⟩
    simpa only [pow_one, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hab
  exact Finset.card_pos.mpr ⟨1, hmem⟩

private lemma exists_carry_index_of_mod_one {p lam : ℕ} (hp : p.Prime) (hlam2 : 2 ≤ lam)
    (hmod1 : lam % p = 1) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ p - 1 ∧ 1 ≤ baseCarries p (lam - 1) (lam * i - 1) := by
  have hdvd : p ∣ lam - 1 := by
    have := Nat.div_add_mod lam p
    exact ⟨lam / p, by omega⟩
  set s := multiplicity p (lam - 1)
  set M := (lam - 1).divMaxPow p
  have hM_eq : p ^ s * M = lam - 1 := Nat.pow_multiplicity_mul_divMaxPow p (lam - 1)
  have hlam_sub_ne : lam - 1 ≠ 0 := by omega
  have hs_pos : 1 ≤ s := by
    have : Fact p.Prime := ⟨hp⟩
    exact (multiplicity_dvd_iff_le hlam_sub_ne).mp (by simpa only [pow_one] using hdvd)
  have hM_ndvd : ¬ p ∣ M := Nat.not_dvd_divMaxPow hp.one_lt hlam_sub_ne
  set lam_s := M % p
  set b := M / p
  have hM_decomp : M = b * p + lam_s := by
    have hdiv := Nat.div_add_mod M p
    change p * b + lam_s = M at hdiv
    linarith
  have hlams_lt : lam_s < p := Nat.mod_lt M hp.pos
  have hlams_pos : 1 ≤ lam_s :=
    Nat.pos_of_ne_zero fun h0 ↦ hM_ndvd (Nat.dvd_of_mod_eq_zero h0)
  let i := if 1 < lam_s then p / lam_s else p - 1
  have hi_bounds : 1 ≤ i ∧ i ≤ p - 1 ∧ i * lam_s < p ∧ p ≤ lam_s + i * lam_s := by
    dsimp only [i]
    by_cases hgt : 1 < lam_s
    · simp only [hgt, ↓reduceIte]
      have hdiv_pos : 1 ≤ p / lam_s := Nat.div_pos hlams_lt.le hlams_pos
      have hdiv_le : p / lam_s ≤ p - 1 := by
        have : p / lam_s ≤ p / 2 := Nat.div_le_div_left (by omega) (by decide)
        omega
      have hrem_ne : p % lam_s ≠ 0 := fun hrem ↦ by
        have heq := (hp.dvd_iff_eq (by omega)).mp (Nat.dvd_of_mod_eq_zero hrem)
        omega
      have heucl := Nat.div_add_mod p lam_s
      have hrem_lt : p % lam_s < lam_s := Nat.mod_lt p hlams_pos
      have hmul_comm : (p / lam_s) * lam_s = lam_s * (p / lam_s) := mul_comm _ _
      exact ⟨hdiv_pos, hdiv_le, by omega, by omega⟩
    · have hlams1 : lam_s = 1 := by omega
      have := hp.two_le
      simp only [hlams1, lt_self_iff_false, ↓reduceIte, mul_one]
      exact ⟨by omega, le_rfl, by omega, by omega⟩
  obtain ⟨hi1, hi_le, hilams_lt, hsum_ge⟩ := hi_bounds
  refine ⟨i, hi1, hi_le, ?_⟩
  have hps_ge_p : p ≤ p ^ s := le_self_pow₀ hp.one_lt.le (by omega)
  have hi_sub_lt : i - 1 < p ^ s := by omega
  have hA1 : lam - 1 = (b * p + lam_s) * p ^ s + 0 := by
    rw [add_zero, ← hM_decomp, mul_comm]; exact hM_eq.symm
  have hA2 : lam * i - 1 = (b * i * p + i * lam_s) * p ^ s + (i - 1) := by
    have hlam_eq : lam = (b * p + lam_s) * p ^ s + 1 := by omega
    rw [hlam_eq, add_mul, one_mul,
      show (b * p + lam_s) * p ^ s * i = (b * i * p + i * lam_s) * p ^ s by ring]
    omega
  have hc1 := baseCarries_add_le hp s (b * p + lam_s) (b * i * p + i * lam_s) 0 (i - 1)
    (pow_pos hp.pos s) hi_sub_lt
  rw [← hA1, ← hA2] at hc1
  have hc2 := baseCarries_add_le hp 1 b (b * i) lam_s (i * lam_s)
    (by simpa only [pow_one] using hlams_lt) (by simpa only [pow_one] using hilams_lt)
  simp only [pow_one] at hc2
  have hc3 := one_le_baseCarries_of_lt_and_ge hp hlams_lt hilams_lt hsum_ge
  omega

/-- Generalized Lemma 24 (`\label{lemmap+1<l<}`, `main.tex` lines 790–836), valuation form: for any
prime $p \nmid Q$ (including $p = 2$ and $p = 3$) of rank $\rho = \rho_U(p) \ge p - 1$ satisfying
$v_p(U_\rho) = 1$, $\max(\rho, p) \le l < 2\rho$, $\lambda \ge 1$, $p \nmid \lambda$, and
$n = \lambda \rho p^j - 1$, we have $l \, v_p(U_{n+1}) \le v_p\bigl(\binom{(l+1)n}{n}_{U,l}\bigr)$
except when $n = \rho - 1$ and either $\rho = p = l$ or $\rho = p - 1$ and $l = p$. -/
theorem padicValInt_pow_le_of_pred_prime_le_rank {P Q : ℤ}
    (hU : LucasSequence.IsNonDegenerate P Q) {p l lam j : ℕ} (hp : p.Prime)
    (hpQ : ¬ (p : ℤ) ∣ Q) (hρ_ge : p - 1 ≤ lucasRank P Q p)
    (hval : padicValInt p (lucasSeqInt P Q (lucasRank P Q p)) = 1)
    (hl_lo : max (lucasRank P Q p) p ≤ l) (hl_hi : l < 2 * lucasRank P Q p)
    (hlam_pos : 1 ≤ lam) (hlam_ndvd : ¬ p ∣ lam)
    (hexc : ¬ (lam * lucasRank P Q p * p ^ j - 1 = lucasRank P Q p - 1 ∧
      ((lucasRank P Q p = p ∧ l = p) ∨ (lucasRank P Q p = p - 1 ∧ l = p)))) :
    l * padicValInt p (lucasSeqInt P Q (lam * lucasRank P Q p * p ^ j - 1 + 1)) ≤
      padicValInt p (centralLucasMultinomInt P Q l (lam * lucasRank P Q p * p ^ j - 1)) := by
  have hval' : padicValInt p (lucasSeqInt P Q (lucasRank P Q p)) = 1 := hval
  let ρ := lucasRank P Q p
  have h2ρ : 2 ≤ ρ := two_le_lucasRank_of_not_dvd hp hpQ
  have hρ_le_l : ρ ≤ l := le_trans (le_max_left _ _) hl_lo
  have hp_le_l : p ≤ l := le_trans (le_max_right _ _) hl_lo
  have hρ_mem : ρ ∈ Finset.Icc 1 l := Finset.mem_Icc.mpr ⟨by omega, hρ_le_l⟩
  rw [padicValInt_lucasSeqInt_param hU hp hpQ hlam_pos hlam_ndvd j, hval,
    padicValInt_centralLucasMultinomInt hU hp]
  let f : ℕ → ℕ := fun i ↦
    padicValInt p (lucasBinomInt P Q ((i + 1) * (lam * lucasRank P Q p * p ^ j - 1))
      (lam * lucasRank P Q p * p ^ j - 1))
  change l * (1 + j + lucasDyadicDeltaAt P Q p j) ≤ ∑ x ∈ Finset.Icc 1 l, f x
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · simp only [lucasDyadicDeltaAt_zero, add_zero, mul_one]
    have hbase : ∀ i ∈ Finset.Icc 1 l, (if i = ρ then 0 else 1) ≤ f i := by
      intro i hi
      obtain ⟨hi1, hil⟩ := Finset.mem_Icc.mp hi
      rcases lt_trichotomy i ρ with hi_lt | rfl | hi_gt
      · have hle := le_padicValInt_lucasBinomInt_le_rank hU hp hpQ (j := 0) hlam_pos hlam_ndvd
          hi1 hi_lt.le
        dsimp only [f] at hle ⊢
        simp only [show i < lucasRank P Q p from hi_lt, ↓reduceIte, hval', hi_lt.ne] at hle ⊢
        omega
      · simp only [↓reduceIte]; exact Nat.zero_le _
      · have hle := le_padicValInt_lucasBinomInt_gt_rank_lt_two_rank hU hp hpQ (j := 0)
          hlam_pos hlam_ndvd hi_gt (lt_of_le_of_lt hil hl_hi)
        dsimp only [f] at hle ⊢; rw [hval'] at hle
        simp only [hi_gt.ne', ↓reduceIte]; omega
    suffices hextra : ∃ i₀ ∈ Finset.Icc 1 l, (if i₀ = ρ then 0 else 1) + 1 ≤ f i₀ by
      obtain ⟨i₀, hi₀_mem, hi₀_le⟩ := hextra
      have hsum_base : ∑ i ∈ Finset.Icc 1 l, (if i = ρ then 0 else 1) = l - 1 := by
        rw [← Finset.add_sum_erase _ _ hρ_mem]
        simp only [↓reduceIte, zero_add]
        trans ∑ _i ∈ (Finset.Icc 1 l).erase ρ, 1
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp only [(Finset.mem_erase.mp hi).1, ↓reduceIte]
        · simp only [Finset.sum_const, smul_eq_mul, mul_one,
            Finset.card_erase_of_mem hρ_mem, Nat.card_Icc]
          omega
      have h1 := Finset.add_sum_erase (Finset.Icc 1 l) (fun i ↦ if i = ρ then 0 else 1) hi₀_mem
      have h2 := Finset.add_sum_erase (Finset.Icc 1 l) f hi₀_mem
      have hrest : ∑ i ∈ (Finset.Icc 1 l).erase i₀, (if i = ρ then 0 else 1) ≤
          ∑ i ∈ (Finset.Icc 1 l).erase i₀, f i :=
        Finset.sum_le_sum fun i hi ↦ hbase i (Finset.erase_subset _ _ hi)
      have := hp.two_le
      omega
    by_cases hmod1 : lam % p ≠ 1
    · obtain ⟨r, _, hr_ub, hdvd_r, hr2⟩ := exists_inv_index_mod_prime hp hlam_ndvd
      have hr_ge2 : 2 ≤ r := hr2 hmod1
      refine ⟨r - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      have hi_lt : r - 1 < ρ := by omega
      have hle := le_padicValInt_lucasBinomInt_le_rank hU hp hpQ (j := 0) hlam_pos hlam_ndvd
        (i := r - 1) (by omega) hi_lt.le
      dsimp only [f] at hle ⊢
      have hpv_pos : 0 < padicValNat p (lam * (r - 1 + 1) - 1) := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ r),
          pv_nat_pos_iff hp (by have := Nat.mul_le_mul hlam_pos hr_ge2; omega)]
        exact hdvd_r
      simp only [show r - 1 < lucasRank P Q p from hi_lt, ↓reduceIte, or_true, hval',
        hi_lt.ne] at hle ⊢
      omega
    · push Not at hmod1
      rcases lt_or_eq_of_le hlam_pos with hlam2 | hlam1
      · obtain ⟨i₀, hi₀1, hi₀_ub, hcar⟩ := exists_carry_index_of_mod_one hp hlam2 hmod1
        have hi₀_le_ρ : i₀ ≤ ρ := le_trans hi₀_ub hρ_ge
        refine ⟨i₀, Finset.mem_Icc.mpr ⟨hi₀1, le_trans hi₀_le_ρ hρ_le_l⟩, ?_⟩
        have hle := le_padicValInt_lucasBinomInt_le_rank hU hp hpQ (j := 0) hlam_pos hlam_ndvd
          hi₀1 hi₀_le_ρ
        dsimp only [f] at hle ⊢
        rcases lt_or_eq_of_le hi₀_le_ρ with hi_lt | rfl
        · simp only [show i₀ < lucasRank P Q p from hi_lt, ↓reduceIte, hval', hi_lt.ne] at hle ⊢
          omega
        · simp only [show ¬ ρ < lucasRank P Q p from lt_irrefl _, lt_self_iff_false, or_self,
            ↓reduceIte] at hle ⊢
          omega
      · subst hlam1
        have hpv_p : padicValNat p p = 1 := by simpa only [pow_one] using pv_nat_pow (k := 1) hp
        have hn_eq_exc : 1 * lucasRank P Q p * p ^ 0 - 1 = lucasRank P Q p - 1 := by simp
        have hnot_cases : ¬ ((ρ = p ∧ l = p) ∨ (ρ = p - 1 ∧ l = p)) := fun hc ↦
          hexc ⟨hn_eq_exc, hc⟩
        rcases lt_or_eq_of_le hρ_ge with hρ_gt | hρ_pred
        · rcases lt_or_eq_of_le (show p ≤ ρ by omega) with hp_lt_ρ | hp_eq_ρ
          · refine ⟨p, Finset.mem_Icc.mpr ⟨hp.pos, hp_le_l⟩, ?_⟩
            have hle := le_padicValInt_lucasBinomInt_le_rank hU hp hpQ (lam := 1) (j := 0)
              (i := p) le_rfl hlam_ndvd hp.pos hp_lt_ρ.le
            dsimp only [f] at hle ⊢
            simp only [show p < lucasRank P Q p from hp_lt_ρ, ↓reduceIte, or_true, hval',
              one_mul, Nat.add_sub_cancel, hpv_p, hp_lt_ρ.ne] at hle ⊢
            omega
          · have hpl_lt : p + 1 ≤ l := by omega
            refine ⟨p + 1, Finset.mem_Icc.mpr ⟨by omega, hpl_lt⟩, ?_⟩
            have hle := le_padicValInt_lucasBinomInt_gt_rank_lt_two_rank hU hp hpQ (lam := 1)
              (j := 0) (i := p + 1) le_rfl hlam_ndvd (by omega) (lt_of_le_of_lt hpl_lt hl_hi)
            dsimp only [f] at hle ⊢
            simp only [↓reduceIte, hval', one_mul, show p + 1 + 1 - 1 - 1 = p by omega,
              hpv_p, show p + 1 ≠ ρ by omega] at hle ⊢
            omega
        · have hpl_lt : p + 1 ≤ l := by omega
          refine ⟨p + 1, Finset.mem_Icc.mpr ⟨by omega, hpl_lt⟩, ?_⟩
          have hle := le_padicValInt_lucasBinomInt_gt_rank_lt_two_rank hU hp hpQ (lam := 1)
            (j := 0) (i := p + 1) le_rfl hlam_ndvd (by omega) (lt_of_le_of_lt hpl_lt hl_hi)
          dsimp only [f] at hle ⊢
          simp only [↓reduceIte, hval', one_mul, show p + 1 + 1 - 1 - 1 = p by omega,
            hpv_p, show p + 1 ≠ ρ by omega] at hle ⊢
          omega
  · set K := j + lucasDyadicDeltaAt P Q p j
    obtain ⟨r, hr1, hr_ub, hdvd_r, _⟩ := exists_inv_index_mod_prime hp hlam_ndvd
    set i₀ := if r = 1 then p else r - 1
    have hi₀_mem : i₀ ∈ Finset.Icc 1 l := by
      dsimp only [i₀]; split_ifs with hr_eq1
      · exact Finset.mem_Icc.mpr ⟨hp.pos, hp_le_l⟩
      · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hpv_i₀ : 1 ≤ padicValNat p (lam * (i₀ + 1) - 1) := by
      have hpos_val : lam * (i₀ + 1) - 1 ≠ 0 := by
        have : 1 ≤ i₀ := (Finset.mem_Icc.mp hi₀_mem).1
        have := Nat.mul_pos hlam_pos (show 1 ≤ i₀ + 1 by omega)
        have : 2 ≤ lam * (i₀ + 1) := by nlinarith
        omega
      rw [Nat.one_le_iff_ne_zero, ← pos_iff_ne_zero, pv_nat_pos_iff hp hpos_val]
      dsimp only [i₀]; split_ifs with hr_eq1
      · subst hr_eq1
        rw [mul_one] at hdvd_r
        have h1 : lam * (p + 1) - 1 = (lam - 1) + lam * p := by
          rw [mul_add, mul_one]; have := Nat.mul_pos hlam_pos hp.pos; omega
        rw [h1]
        exact dvd_add hdvd_r (dvd_mul_left p lam)
      · rw [Nat.sub_add_cancel hr1]
        exact hdvd_r
    have hterm_lb : ∀ i ∈ Finset.Icc 1 l,
        K + (if i = ρ then 0 else 1) + padicValNat p (lam * (i + 1) - 1) ≤ f i := by
      intro i hi
      obtain ⟨hi1, hil⟩ := Finset.mem_Icc.mp hi
      rcases lt_trichotomy i ρ with hi_lt | rfl | hi_gt
      · have hle := le_padicValInt_lucasBinomInt_le_rank hU hp hpQ (j := j) hlam_pos hlam_ndvd
          hi1 hi_lt.le
        dsimp only [f] at hle ⊢
        simp only [hj_pos, true_or, show i < lucasRank P Q p from hi_lt, ↓reduceIte,
          hval', hi_lt.ne] at hle ⊢
        dsimp only [K]; omega
      · have hle := le_padicValInt_lucasBinomInt_le_rank hU hp hpQ (j := j) hlam_pos hlam_ndvd
          hi1 le_rfl
        dsimp only [f] at hle ⊢
        simp only [hj_pos, true_or, show ¬ ρ < lucasRank P Q p from lt_irrefl _,
          ↓reduceIte] at hle ⊢
        dsimp only [K]; omega
      · have hle := le_padicValInt_lucasBinomInt_gt_rank_lt_two_rank hU hp hpQ (j := j)
          hlam_pos hlam_ndvd hi_gt (lt_of_le_of_lt hil hl_hi)
        dsimp only [f] at hle ⊢
        simp only [hj_pos.ne', ↓reduceIte, Nat.sub_zero, hval', hi_gt.ne'] at hle ⊢
        dsimp only [K]; omega
    have hsum1 : ∑ i ∈ Finset.Icc 1 l, (K + (if i = ρ then 0 else 1)) = l * K + (l - 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
        show l + 1 - 1 = l by omega, smul_eq_mul, ← Finset.add_sum_erase _ _ hρ_mem]
      simp only [↓reduceIte, zero_add]
      have hrest : ∑ i ∈ (Finset.Icc 1 l).erase ρ, (if i = ρ then 0 else 1) = l - 1 := by
        trans ∑ _i ∈ (Finset.Icc 1 l).erase ρ, 1
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp only [(Finset.mem_erase.mp hi).1, ↓reduceIte]
        · simp only [Finset.sum_const, smul_eq_mul, mul_one,
            Finset.card_erase_of_mem hρ_mem, Nat.card_Icc]
          omega
      rw [hrest]
    have hpv_sum : 1 ≤ ∑ i ∈ Finset.Icc 1 l, padicValNat p (lam * (i + 1) - 1) :=
      le_trans hpv_i₀ (Finset.single_le_sum (f := fun i ↦ padicValNat p (lam * (i + 1) - 1))
        (fun _ _ ↦ Nat.zero_le _) hi₀_mem)
    have hsum_tot :
        (∑ i ∈ Finset.Icc 1 l, (K + (if i = ρ then 0 else 1))) +
          ∑ i ∈ Finset.Icc 1 l, padicValNat p (lam * (i + 1) - 1) ≤
        ∑ i ∈ Finset.Icc 1 l, f i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hterm_lb
    have := hp.two_le
    rw [hsum1] at hsum_tot
    have htarget : l * (1 + j + lucasDyadicDeltaAt P Q p j) = l * K + l := by dsimp [K]; ring
    omega

/-- Generalized Lemma 24 (`\label{lemmap+1<l<}`, `main.tex` lines 790–836), denominator form:
under the hypotheses of `padicValInt_pow_le_of_pred_prime_le_rank`, $p$ does not divide the reduced
denominator of $C_{U,l}(\lambda \rho p^j - 1)$. -/
theorem not_dvd_den_lucasnomialCatalan_of_pred_prime_le_rank {P Q : ℤ}
    (hU : LucasSequence.IsNonDegenerate P Q) {p l lam j : ℕ} (hp : p.Prime)
    (hpQ : ¬ (p : ℤ) ∣ Q) (hρ_ge : p - 1 ≤ lucasRank P Q p)
    (hval : padicValInt p (lucasSeqInt P Q (lucasRank P Q p)) = 1)
    (hl_lo : max (lucasRank P Q p) p ≤ l) (hl_hi : l < 2 * lucasRank P Q p)
    (hlam_pos : 1 ≤ lam) (hlam_ndvd : ¬ p ∣ lam)
    (hexc : ¬ (lam * lucasRank P Q p * p ^ j - 1 = lucasRank P Q p - 1 ∧
      ((lucasRank P Q p = p ∧ l = p) ∨ (lucasRank P Q p = p - 1 ∧ l = p)))) :
    ¬ p ∣ (lucasnomialCatalan P Q l (lam * lucasRank P Q p * p ^ j - 1)).den :=
  (not_dvd_den_lucasnomialCatalan_iff hU hp l _).mpr
    (padicValInt_pow_le_of_pred_prime_le_rank hU hp hpQ hρ_ge hval hl_lo hl_hi
      hlam_pos hlam_ndvd hexc)

/-- Exact $p$-adic valuation evaluation in the two exceptional cases of Lemma 24 (`main.tex` lines
831–835): when $v_p(U_\rho) = 1$ and either $(\rho, l) = (p, p)$ or $(\rho, l) = (p - 1, p)$, we
have $v_p\bigl(\binom{(l+1)(\rho-1)}{\rho-1}_{U,l}\bigr) = l - 1$ whereas $l \, v_p(U_\rho) = l$. -/
theorem padicValInt_centralLucasMultinomInt_rank_sub_one_of_exception {P Q : ℤ}
    (hU : LucasSequence.IsNonDegenerate P Q) {p l : ℕ} (hp : p.Prime)
    (hpQ : ¬ (p : ℤ) ∣ Q) (hval : padicValInt p (lucasSeqInt P Q (lucasRank P Q p)) = 1)
    (hexc : (lucasRank P Q p = p ∧ l = p) ∨ (lucasRank P Q p = p - 1 ∧ l = p)) :
    padicValInt p (centralLucasMultinomInt P Q l (lucasRank P Q p - 1)) = l - 1 ∧
      l * padicValInt p (lucasSeqInt P Q (lucasRank P Q p - 1 + 1)) = l := by
  have hval' : padicValInt p (lucasSeqInt P Q (lucasRank P Q p)) = 1 := hval
  set ρ := lucasRank P Q p
  have h2ρ : 2 ≤ ρ := two_le_lucasRank_of_not_dvd hp hpQ
  have hdelta0 : lucasDyadicDelta P Q p = 0 := by
    by_cases hp2 : p = 2
    · subst hp2
      have hρ2 : ρ = 2 := by rcases hexc with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      have h2P : (2 : ℤ) ∣ P := by
        by_contra hnot2P
        have h3 := lucasRank_two_of_not_dvd_P hnot2P hpQ
        omega
      exact lucasDyadicDelta_of_dvd_P Q 2 h2P
    · exact lucasDyadicDelta_of_ne_two P Q hp2
  refine ⟨?_, by rw [Nat.sub_add_cancel (by omega : 1 ≤ ρ), hval, mul_one]⟩
  have hn_eq : ρ - 1 = 1 * lucasRank P Q p * p ^ 0 - 1 := by simp [ρ]
  rw [padicValInt_centralLucasMultinomInt hU hp]
  rcases hexc with ⟨hρ_eq, hl_eq⟩ | ⟨hρ_eq, hl_eq⟩
  · rw [hl_eq]
    have hterm : ∀ i ∈ Finset.Icc 1 p,
        padicValInt p (lucasBinomInt P Q ((i + 1) * (ρ - 1)) (ρ - 1)) =
          if i < p then 1 else 0 := by
      intro i hi
      obtain ⟨hi1, hip⟩ := Finset.mem_Icc.mp hi
      have hstep := padicValInt_lucasBinomInt_le_rank hU hp hpQ (lam := 1) (j := 0) (i := i)
        le_rfl hp.not_dvd_one hi1 (show i ≤ lucasRank P Q p by omega)
      dsimp only at hstep
      rw [← hn_eq] at hstep
      rw [hstep, hdelta0, ite_self, hval', show (1 : ℕ) - 1 = 0 from rfl, baseCarries_zero_left]
      rcases lt_or_eq_of_le hip with hi_lt | hi_eq
      · have hpv0 : padicValNat p (1 * (i + 1) - 1) = 0 := by
          rw [one_mul, Nat.add_sub_cancel]
          exact pv_nat_zero hp (Nat.not_dvd_of_pos_of_lt hi1 hi_lt)
        simp only [show i < lucasRank P Q p by omega, hi_lt, ↓reduceIte, or_true, hpv0, add_zero]
      · rw [hi_eq]
        simp only [show ¬ p < lucasRank P Q p by omega, lt_self_iff_false, or_self, ↓reduceIte]
    rw [Finset.sum_congr rfl hterm,
      show Finset.Icc 1 p = insert p (Finset.Icc 1 (p - 1)) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp; have := hp.two_le; omega)]
    simp only [lt_self_iff_false, ↓reduceIte, zero_add]
    trans ∑ _i ∈ Finset.Icc 1 (p - 1), 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < p := by have := (Finset.mem_Icc.mp hi).2; omega
      simp only [hi_lt, ↓reduceIte]
    · simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
      have := hp.two_le; omega
  · rw [hl_eq]
    have hp3 : 3 ≤ p := by omega
    have hle_term : ∀ i ∈ Finset.Icc 1 (p - 1),
        padicValInt p (lucasBinomInt P Q ((i + 1) * (ρ - 1)) (ρ - 1)) =
          if i < p - 1 then 1 else 0 := by
      intro i hi
      obtain ⟨hi1, hip⟩ := Finset.mem_Icc.mp hi
      have hstep := padicValInt_lucasBinomInt_le_rank hU hp hpQ (lam := 1) (j := 0) (i := i)
        le_rfl hp.not_dvd_one hi1 (show i ≤ lucasRank P Q p by omega)
      dsimp only at hstep
      rw [← hn_eq] at hstep
      rw [hstep, hdelta0, ite_self, hval', show (1 : ℕ) - 1 = 0 from rfl, baseCarries_zero_left]
      rcases lt_or_eq_of_le hip with hi_lt | hi_eq
      · have hpv0 : padicValNat p (1 * (i + 1) - 1) = 0 := by
          rw [one_mul, Nat.add_sub_cancel]
          exact pv_nat_zero hp (Nat.not_dvd_of_pos_of_lt hi1 (by omega))
        simp only [show i < lucasRank P Q p by omega, hi_lt, ↓reduceIte, or_true, hpv0, add_zero]
      · rw [hi_eq]
        simp only [show ¬ p - 1 < lucasRank P Q p by omega, lt_self_iff_false, or_self, ↓reduceIte]
    have hlast :
        padicValInt p (lucasBinomInt P Q ((p + 1) * (ρ - 1)) (ρ - 1)) = 1 := by
      have hstep := padicValInt_lucasBinomInt_gt_rank_lt_two_rank hU hp hpQ (lam := 1) (j := 0)
        (i := p) le_rfl hp.not_dvd_one (by omega) (by omega)
      dsimp only at hstep
      have hpv0 : padicValNat p (1 * (p + 1) - 1 - 1) = 0 := by
        rw [show 1 * (p + 1) - 1 - 1 = p - 1 by omega]
        exact pv_nat_zero hp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      rw [← hn_eq] at hstep
      simp only [↓reduceIte] at hstep
      rw [hstep, hdelta0, ite_self, hval', hpv0,
        show (1 : ℕ) - 1 = 0 from rfl, baseCarries_zero_left]
    rw [show Finset.Icc 1 p = insert p (Finset.Icc 1 (p - 1)) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp; omega), hlast, Finset.sum_congr rfl hle_term,
      show Finset.Icc 1 (p - 1) = insert (p - 1) (Finset.Icc 1 (p - 2)) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp; omega)]
    simp only [lt_self_iff_false, ↓reduceIte, zero_add]
    have hsum_init : (∑ x ∈ Finset.Icc 1 (p - 2), (if x < p - 1 then 1 else 0)) = p - 2 := by
      trans ∑ _x ∈ Finset.Icc 1 (p - 2), 1
      · refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx_lt : x < p - 1 := by have := (Finset.mem_Icc.mp hx).2; omega
        simp only [hx_lt, ↓reduceIte]
      · simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]; omega
    rw [hsum_init]; omega

/-- In the two exceptional cases of Lemma 24 (`(ρ, l) = (p, p)` or `(ρ, l) = (p - 1, p)` with
$v_p(U_\rho) = 1$), $C_{U,l}(\rho - 1)$ is not an integer. -/
theorem lucasnomialCatalan_rank_sub_one_not_int_of_exception {P Q : ℤ}
    (hU : LucasSequence.IsNonDegenerate P Q) {p l : ℕ} (hp : p.Prime)
    (hpQ : ¬ (p : ℤ) ∣ Q) (hval : padicValInt p (lucasSeqInt P Q (lucasRank P Q p)) = 1)
    (hexc : (lucasRank P Q p = p ∧ l = p) ∨ (lucasRank P Q p = p - 1 ∧ l = p)) :
    ¬ ∃ z : ℤ, (z : ℚ) = lucasnomialCatalan P Q l (lucasRank P Q p - 1) := by
  obtain ⟨hv_num, hv_den⟩ :=
    padicValInt_centralLucasMultinomInt_rank_sub_one_of_exception hU hp hpQ hval hexc
  rw [exists_int_cast_eq_lucasnomialCatalan_iff_not_dvd_den]
  push Not
  refine ⟨p, hp, ?_⟩
  by_contra hndvd
  have hle := (not_dvd_den_lucasnomialCatalan_iff hU hp l (lucasRank P Q p - 1)).mp hndvd
  have hl_ge2 : 2 ≤ l := by
    have := hp.two_le; rcases hexc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact this
  omega

/-- Literal Legendre-symbol valuation form of Lemma 24 (`\label{lemmap+1<l<}`, `main.tex` lines
790–836): for an odd prime $p \nmid Q$ satisfying $\rho_U(p) = p - \left(\frac{\Delta}{p}\right)$,
$v_p(U_\rho) = 1$, $\max(\rho, p) \le l < 2\rho$, $\lambda \ge 1$, and $p \nmid \lambda$, we have
$l(j + 1) \le v_p\bigl(\binom{(l+1)n}{n}_{U,l}\bigr)$ at $n = \lambda \rho p^j - 1$ outside the two
exceptional cases at $n = \rho - 1$. -/
theorem padicValInt_pow_le_of_rank_eq_sub_legendreSym {P Q : ℤ}
    (hU : LucasSequence.IsNonDegenerate P Q) {p l lam j : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hpQ : ¬ (p : ℤ) ∣ Q)
    (hrank : (lucasRank P Q p : ℤ) = (p : ℤ) - legendreSym p (P ^ 2 - 4 * Q))
    (hval : padicValInt p (lucasSeqInt P Q (lucasRank P Q p)) = 1)
    (hl_lo : max (lucasRank P Q p) p ≤ l) (hl_hi : l < 2 * lucasRank P Q p)
    (hlam_pos : 1 ≤ lam) (hlam_ndvd : ¬ p ∣ lam)
    (hexc : ¬ (lam * lucasRank P Q p * p ^ j - 1 = lucasRank P Q p - 1 ∧
      ((lucasRank P Q p = p ∧ l = p) ∨ (lucasRank P Q p = p - 1 ∧ l = p)))) :
    l * (j + 1) ≤
      padicValInt p (centralLucasMultinomInt P Q l (lam * lucasRank P Q p * p ^ j - 1)) := by
  have hp : p.Prime := Fact.out
  have hleg_le : legendreSym p (P ^ 2 - 4 * Q) ≤ 1 := by
    set Δ := P ^ 2 - 4 * Q
    by_cases hΔ0 : (Δ : ZMod p) = 0
    · rw [(legendreSym.eq_zero_iff p Δ).mpr hΔ0]; decide
    · rcases legendreSym.eq_one_or_neg_one p hΔ0 with h1 | hm1 <;> omega
  have hρ_ge : p - 1 ≤ lucasRank P Q p := by omega
  have hle := padicValInt_pow_le_of_pred_prime_le_rank hU hp hpQ hρ_ge hval hl_lo hl_hi
    hlam_pos hlam_ndvd hexc
  rw [padicValInt_lucasSeqInt_param hU hp hpQ hlam_pos hlam_ndvd j, hval,
    lucasDyadicDeltaAt_of_ne_two P Q hp2 j, add_zero, add_comm 1 j] at hle
  exact hle

/-- Literal Legendre-symbol specialization of Lemma 24 (`\label{lemmap+1<l<}`, `main.tex` lines
790–796): for an odd prime $p \nmid Q$ satisfying $\rho_U(p) = p - \left(\frac{\Delta}{p}\right)$,
$v_p(U_\rho) = 1$, $\max(\rho, p) \le l < 2\rho$, $\lambda \ge 1$, and $p \nmid \lambda$, $p$ does
not divide the denominator of $C_{U,l}(\lambda \rho p^j - 1)$ outside the two exceptional cases at
$n = \rho - 1$. -/
theorem not_dvd_den_lucasnomialCatalan_of_rank_eq_sub_legendreSym {P Q : ℤ}
    (hU : LucasSequence.IsNonDegenerate P Q) {p l lam j : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hpQ : ¬ (p : ℤ) ∣ Q)
    (hrank : (lucasRank P Q p : ℤ) = (p : ℤ) - legendreSym p (P ^ 2 - 4 * Q))
    (hval : padicValInt p (lucasSeqInt P Q (lucasRank P Q p)) = 1)
    (hl_lo : max (lucasRank P Q p) p ≤ l) (hl_hi : l < 2 * lucasRank P Q p)
    (hlam_pos : 1 ≤ lam) (hlam_ndvd : ¬ p ∣ lam)
    (hexc : ¬ (lam * lucasRank P Q p * p ^ j - 1 = lucasRank P Q p - 1 ∧
      ((lucasRank P Q p = p ∧ l = p) ∨ (lucasRank P Q p = p - 1 ∧ l = p)))) :
    ¬ p ∣ (lucasnomialCatalan P Q l (lam * lucasRank P Q p * p ^ j - 1)).den := by
  have hp : p.Prime := Fact.out
  rw [not_dvd_den_lucasnomialCatalan_iff hU hp,
    padicValInt_lucasSeqInt_param hU hp hpQ hlam_pos hlam_ndvd j, hval,
    lucasDyadicDeltaAt_of_ne_two P Q hp2 j, add_zero, add_comm 1 j]
  exact padicValInt_pow_le_of_rank_eq_sub_legendreSym hU hp2 hpQ hrank hval hl_lo hl_hi
    hlam_pos hlam_ndvd hexc

/-- Concrete Fibonacci $(P, Q) = (1, -1)$ verification of Section 5 results: $C_{F,1}$ is
multi-Catalan (`isMultiCatalan_one`), $C_{F,5}(4)$ is non-integral at the Lemma 24 exceptional
index $n = 4$ (`p = 5, ρ = 5`), whereas $5 \nmid \mathrm{den}(C_{F,5}(9))$ at $\lambda = 2, j = 0$.
-/
theorem fib_section5_witness :
    IsMultiCatalan 1 (-1) 1 ∧
      (¬ ∃ z : ℤ, (z : ℚ) = lucasnomialCatalan 1 (-1) 5 4) ∧
      ¬ 5 ∣ (lucasnomialCatalan 1 (-1) 5 9).den := by
  have hfib : LucasSequence.IsDeltaRegular 1 (-1) := LucasSequence.isDeltaRegular_fib
  have hreg : LucasSequence.IsRegular 1 (-1) := (LucasSequence.isDeltaRegular_iff.mp hfib).1
  have hnd : LucasSequence.IsNonDegenerate 1 (-1) := (LucasSequence.isRegular_iff.mp hreg).1
  have hrank5 : lucasRank 1 (-1) 5 = 5 := lucasRank_fib_and_pell.2.1
  have hp5 : Nat.Prime 5 := by decide
  have hv5 : padicValInt 5 (lucasSeqInt 1 (-1) (lucasRank 1 (-1) 5)) = 1 := by
    rw [hrank5, LucasSequence.lucasSeqInt_five]
    have : (1 : ℤ) ^ 4 - 3 * 1 ^ 2 * (-1) + (-1) ^ 2 = (5 : ℕ) := by decide
    rw [this]
    have : Fact (Nat.Prime 5) := ⟨hp5⟩
    exact padicValInt_self
  refine ⟨isMultiCatalan_one hreg, ?_, ?_⟩
  · have h := lucasnomialCatalan_rank_sub_one_not_int_of_exception hnd hp5 (by decide) hv5
      (Or.inl ⟨hrank5, rfl⟩)
    rwa [hrank5] at h
  · have h := not_dvd_den_lucasnomialCatalan_of_pred_prime_le_rank hnd (l := 5) (lam := 2) (j := 0)
      hp5 (by decide) (by omega) hv5 (by omega) (by omega) (by decide) (by decide) (by omega)
    rw [hrank5, show 2 * 5 * 5 ^ 0 - 1 = 9 by decide] at h
    exact h

end Papers.arxiv_2410_04857
