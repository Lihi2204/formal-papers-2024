module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim Cera Da Conceição, "Multinomial
   Catalan Numbers and Lucas Analogues", arXiv:2410.04857 (v1), https://arxiv.org/abs/2410.04857
   (J. Integer Sequences 26 (2023) Article 23.9.7). Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2410_04857.Carries

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Integrality of Multinomial Catalan Numbers

This module formalizes Section 3 and the introductory integrality theorem of
Joaquim Cera Da Conceição, *"Multinomial Catalan Numbers and Lucas Analogues"*
(`arXiv:2410.04857v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_04857.exists_int_cast_eq_multinomialCatalan_iff_padicValNat` and
  `Papers.arxiv_2410_04857.exists_int_cast_eq_multinomialCatalan_iff_carries`: prime-valuation
  and base-$p$ carry characterizations of integrality of $C_l(n)$.
- `Papers.arxiv_2410_04857.real_logb_le_iff_le_pow`,
  `Papers.arxiv_2410_04857.multinomialCatalan_int_of_le_pow_padicValNat`,
  `Papers.arxiv_2410_04857.multinomialCatalan_int_of_logb_le_padicValNat`, and
  `Papers.arxiv_2410_04857.multinomialCatalan_one_int`: sufficient prime-valuation criterion
  $v_p(n + 1) \ge \log_p(l + 1)$ for integrality of $C_l(n)$ and recovery of classical Catalan
  integrality at $l = 1$.
- `Papers.arxiv_2410_04857.isPrimePow_and_two_le_nonzero_digits_of_not_int`: if $C_l(n)$ is not
  an integer, then $n + 1$ is a prime power and $l + 1$ has at least two nonzero digits in base
  $n + 1$.
- `Papers.arxiv_2410_04857.finite_not_int_multinomialCatalan`,
  `Papers.arxiv_2410_04857.finite_pos_not_int_multinomialCatalan`,
  `Papers.arxiv_2410_04857.exists_prime_pow_form_le_pow_of_not_int`, and
  `Papers.arxiv_2410_04857.exists_prime_pow_form_of_not_int`: finiteness and prime-power form
  $n = p^j - 1$ of non-integer indices $n$.
- `Papers.arxiv_2410_04857.multinomialCatalan_three_one`,
  `Papers.arxiv_2410_04857.not_thm3_form_three_one`,
  `Papers.arxiv_2410_04857.multinomialCatalan_five_three`, and
  `Papers.arxiv_2410_04857.thm3_form_and_int_five_three`: evaluation of $C_3(1) = 3$, analysis
  of the $(l, n) = (3, 1)$ example, and the non-sufficiency witness $(l, n) = (5, 3)$ with
  $C_5(3) = 134008875$.
- `Papers.arxiv_2410_04857.multinomialCatalan_int_of_le`,
  `Papers.arxiv_2410_04857.multinomialCatalan_pred_not_int_of_prime`, and
  `Papers.arxiv_2410_04857.isGreatest_not_int_multinomialCatalan_of_prime`: integrality of
  $C_l(n)$ for all $n \ge l$, non-integrality of $C_l(l - 1)$ for prime $l$, and maximality of
  $l - 1$ among exceptional indices when $l$ is prime.

## Source correspondence

- `\label{Section3}` (`main.tex` lines 383, 392–396):
  `exists_int_cast_eq_multinomialCatalan_iff_padicValNat`,
  `exists_int_cast_eq_multinomialCatalan_iff_carries`.
- `\label{Thm1}` (`main.tex` lines 386–400): `real_logb_le_iff_le_pow`,
  `multinomialCatalan_int_of_le_pow_padicValNat`,
  `multinomialCatalan_int_of_logb_le_padicValNat`, `multinomialCatalan_one_int`.
- `\label{Lemma4}` (`main.tex` lines 403–434):
  `isPrimePow_and_two_le_nonzero_digits_of_not_int`.
- `\label{Thm3}` (`main.tex` lines 437–448): `finite_not_int_multinomialCatalan`,
  `finite_pos_not_int_multinomialCatalan`, `exists_prime_pow_form_le_pow_of_not_int`,
  `exists_prime_pow_form_of_not_int`.
- Remark on non-sufficiency (`main.tex` lines 453–455): `multinomialCatalan_three_one`,
  `not_thm3_form_three_one`, `multinomialCatalan_five_three`, `thm3_form_and_int_five_three`.
- `\label{ThmIntro}` and concluding corollary (`main.tex` lines 123–125, 458–464):
  `multinomialCatalan_int_of_le`, `multinomialCatalan_pred_not_int_of_prime`,
  `isGreatest_not_int_multinomialCatalan_of_prime`.

## Formalization Notes

- `main.tex` lines 453–455 (`arXiv:2410.04857v1`): the remark illustrates non-sufficiency of the
  necessary prime-power form in `\label{Thm3}` using $(l, n) = (3, 1)$, where indeed $C_3(1) = 3$
  (`multinomialCatalan_three_one`). However, $n = 1 = p^j - 1$ forces $p = 2$ and $j = 1$, for
  which $k = 2$ and $a = 1 \in \llbracket 1, p - 1 \rrbracket$ give $a p^{kj} - 1 = 3 = l$ (and
  $l + 1 = 4 = (100)_2$ has a single nonzero digit in base $n + 1 = 2$), so $(l, n) = (3, 1)$ does
  not satisfy the exclusion clause of `\label{Thm3}` (`not_thm3_form_three_one`). The intended
  non-sufficiency phenomenon holds at $(l, n) = (5, 3)$ ($p = 2, j = 2$), where $3 = 2^2 - 1$,
  $2^2 \le 5$, $l + 1 = 6 = (12)_4$ has two nonzero base-$4$ digits, $5 \ne a \cdot 2^{2k} - 1$
  for all $k \ge 1$ and $1 \le a \le 2^2 - 1$, and $C_5(3) = 134008875 \in \mathbb{Z}$
  (`multinomialCatalan_five_three`, `thm3_form_and_int_five_three`).
-/

public section

namespace Papers.arxiv_2410_04857

/-! ### 1. Prime-Valuation and Carry Criteria for Integrality -/

/-- The multinomial Catalan number $C_l(n)$ is an integer if and only if for every prime $p$
dividing $n + 1$, $l \, v_p(n + 1)$ is at most the $p$-adic valuation of
`centralMultinomial l n`. -/
theorem exists_int_cast_eq_multinomialCatalan_iff_padicValNat (l n : ℕ) :
    (∃ z : ℤ, (z : ℚ) = multinomialCatalan l n) ↔
      ∀ p : ℕ, p.Prime → p ∣ n + 1 →
        l * padicValNat p (n + 1) ≤ padicValNat p (centralMultinomial l n) := by
  rw [exists_int_cast_eq_multinomialCatalan_iff]
  constructor
  · intro hdvd p hp hp_dvd
    let j := padicValNat p (n + 1)
    have hpj_dvd : p ^ j ∣ n + 1 :=
      ⟨(n + 1).divMaxPow p, by rw [mul_comm, Nat.divMaxPow_mul_pow_padicValNat]⟩
    have hpow_dvd : p ^ (l * j) ∣ centralMultinomial l n := by
      refine dvd_trans ?_ hdvd
      rw [mul_comm l j, pow_mul]
      exact pow_dvd_pow_of_dvd hpj_dvd l
    rw [Nat.padicValNat_def (n := centralMultinomial l n)]
    exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (centralMultinomial_ne_zero l n)).mp hpow_dvd
  · intro hval
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hpk_dvd
    have : Fact p.Prime := ⟨hp⟩
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hp_dvd_pow : p ∣ (n + 1) ^ l := dvd_trans (dvd_pow_self p hk0) hpk_dvd
      have hp_dvd : p ∣ n + 1 := hp.dvd_of_dvd_pow hp_dvd_pow
      have hk_le : k ≤ l * padicValNat p (n + 1) := by
        have h1 :=
          (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (pow_ne_zero l (Nat.succ_ne_zero n))).mp
            hpk_dvd
        rwa [Nat.multiplicity_pow, ← Nat.padicValNat_def] at h1
      have hle_mult : k ≤ multiplicity p (centralMultinomial l n) := by
        rw [← Nat.padicValNat_def]
        exact hk_le.trans (hval p hp hp_dvd)
      exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (centralMultinomial_ne_zero l n)).mpr
        hle_mult

/-- Generalized-Kummer criterion for integrality: $C_l(n)$ is an integer if and only if for every
prime $p$ dividing $n + 1$, at least $l \, v_p(n + 1)$ carries occur in the $(l + 1)$-fold base-$p$
addition of $n$. -/
theorem exists_int_cast_eq_multinomialCatalan_iff_carries (l n : ℕ) :
    (∃ z : ℤ, (z : ℚ) = multinomialCatalan l n) ↔
      ∀ p : ℕ, p.Prime → p ∣ n + 1 → l * padicValNat p (n + 1) ≤ mFoldCarries p (l + 1) n := by
  rw [exists_int_cast_eq_multinomialCatalan_iff_padicValNat]
  refine forall_congr' fun p ↦ imp_congr_right fun hp ↦ imp_congr_right fun _ ↦ ?_
  rw [mFoldCarries_eq_padicValNat_centralMultinomial hp]

/-! ### 2. Sufficient Prime-Valuation Criterion and Classical Catalan Integrality -/

/-- For any prime $p$ and natural numbers $l, j$, the real base-$p$ logarithm bound
$\log_p(l + 1) \le j$ holds if and only if $l + 1 \le p^j$. -/
theorem real_logb_le_iff_le_pow {p : ℕ} (hp : p.Prime) (l j : ℕ) :
    Real.logb (p : ℝ) (l + 1 : ℝ) ≤ (j : ℝ) ↔ l + 1 ≤ p ^ j := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hlpos : (0 : ℝ) < (l + 1 : ℝ) := by positivity
  rw [Real.logb_le_iff_le_rpow hp1 hlpos, Real.rpow_natCast]
  norm_cast

private lemma padicValNat_pos_of_prime_dvd {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) (hdvd : p ∣ m) :
    1 ≤ padicValNat p m := by
  by_contra! h0
  have hj0 : padicValNat p m = 0 := by omega
  have hmul := Nat.divMaxPow_mul_pow_padicValNat p m
  rw [hj0, pow_zero, mul_one] at hmul
  exact Nat.not_dvd_divMaxPow hp.one_lt hm (hmul.symm ▸ hdvd)

private lemma pred_divMaxPow_decomp {p n : ℕ} (hp : p.Prime) :
    let j := padicValNat p (n + 1)
    let lam := (n + 1).divMaxPow p
    1 ≤ lam ∧ ¬p ∣ lam ∧ lam * p ^ j = n + 1 ∧ n = (lam - 1) * p ^ j + (p ^ j - 1) := by
  intro j lam
  have hmul : lam * p ^ j = n + 1 := Nat.divMaxPow_mul_pow_padicValNat p (n + 1)
  have hndvd : ¬p ∣ lam := Nat.not_dvd_divMaxPow hp.one_lt (Nat.succ_ne_zero n)
  have hlam_pos : 1 ≤ lam := by
    by_contra! h0
    have hlam0 : lam = 0 := by omega
    rw [hlam0, zero_mul] at hmul
    exact Nat.succ_ne_zero n hmul.symm
  have hpj_pos : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
  have hn_eq : n = (lam - 1) * p ^ j + (p ^ j - 1) := by
    rw [Nat.sub_one_mul, hmul]
    have hpj_le : p ^ j ≤ n + 1 := hmul ▸ Nat.le_mul_of_pos_left (p ^ j) hlam_pos
    omega
  exact ⟨hlam_pos, hndvd, hmul, hn_eq⟩

private lemma le_mFoldCarries_of_le_pow_padicValNat {p l n : ℕ} (hp : p.Prime)
    (hp_dvd : p ∣ n + 1) (hl_le : l + 1 ≤ p ∨ l + 1 ≤ p ^ padicValNat p (n + 1)) :
    l * padicValNat p (n + 1) ≤ mFoldCarries p (l + 1) n := by
  let j := padicValNat p (n + 1)
  let lam := (n + 1).divMaxPow p
  have hj : 1 ≤ j := padicValNat_pos_of_prime_dvd hp (Nat.succ_ne_zero n) hp_dvd
  obtain ⟨_, _, _, hn_eq⟩ := pred_divMaxPow_decomp (n := n) hp
  have hN_lt : p ^ j - 1 < p ^ j := Nat.sub_lt (pow_pos hp.pos j) zero_lt_one
  have hlow : mFoldCarries p (l + 1) (p ^ j - 1) ≤ mFoldCarries p (l + 1) n := by
    rw [hn_eq]
    exact le_trans (Nat.le_add_left _ _) (mFoldCarries_add_le hp (l + 1) j (lam - 1) _ hN_lt)
  have hN_carries : mFoldCarries p (l + 1) (p ^ j - 1) = l * j := by
    rcases hl_le with hlp | hlpj
    · simpa using mFoldCarries_prime_pow_sub_one_of_le_prime hp hj (Nat.succ_pos l) hlp
    · simpa using mFoldCarries_prime_pow_sub_one_of_le_pow hp hj (Nat.succ_pos l) hlpj
  rwa [hN_carries] at hlow

/-- If $l + 1 \le p^{v_p(n + 1)}$ holds for every prime $p \le l$ dividing $n + 1$, then the
multinomial Catalan number $C_l(n)$ is an integer. -/
theorem multinomialCatalan_int_of_le_pow_padicValNat {l n : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ≤ l → p ∣ n + 1 → l + 1 ≤ p ^ padicValNat p (n + 1)) :
    ∃ z : ℤ, (z : ℚ) = multinomialCatalan l n := by
  rw [exists_int_cast_eq_multinomialCatalan_iff_carries]
  intro p hp hp_dvd
  rcases le_or_gt (l + 1) p with hlp | hpl
  · exact le_mFoldCarries_of_le_pow_padicValNat hp hp_dvd (Or.inl hlp)
  · exact le_mFoldCarries_of_le_pow_padicValNat hp hp_dvd (Or.inr (h p hp (by omega) hp_dvd))

/-- Logarithmic form of `multinomialCatalan_int_of_le_pow_padicValNat`: if
$\log_p(l + 1) \le v_p(n + 1)$ holds for every prime $p \le l$ dividing $n + 1$, then $C_l(n)$ is
an integer. -/
theorem multinomialCatalan_int_of_logb_le_padicValNat {l n : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ≤ l → p ∣ n + 1 →
      Real.logb (p : ℝ) (l + 1 : ℝ) ≤ (padicValNat p (n + 1) : ℝ)) :
    ∃ z : ℤ, (z : ℚ) = multinomialCatalan l n := by
  refine multinomialCatalan_int_of_le_pow_padicValNat fun p hp hpl hp_dvd ↦ ?_
  exact (real_logb_le_iff_le_pow hp l (padicValNat p (n + 1))).mp (h p hp hpl hp_dvd)

/-- Every classical Catalan number $C_1(n)$ is an integer, recovered directly from
`multinomialCatalan_int_of_logb_le_padicValNat` since no prime satisfies $p \le 1$. -/
theorem multinomialCatalan_one_int (n : ℕ) :
    ∃ z : ℤ, (z : ℚ) = multinomialCatalan 1 n := by
  refine multinomialCatalan_int_of_logb_le_padicValNat fun p hp hpl _ ↦ ?_
  exact absurd hpl (not_le_of_gt hp.one_lt)

/-! ### 3. Prime-Power Structure of Exceptional Denominators -/

private lemma ofDigits_eq_sum_range (b : ℕ) :
    ∀ L : List ℕ, Nat.ofDigits b L = ∑ k ∈ Finset.range L.length, L.getD k 0 * b ^ k
  | [] => by simp
  | a :: tl => by
    rw [Nat.ofDigits_cons, ofDigits_eq_sum_range b tl, List.length_cons, Finset.sum_range_succ']
    simp [pow_succ', mul_left_comm, Finset.mul_sum, add_comm]

private lemma card_filter_range_getD_ne_zero :
    ∀ L : List ℕ,
      ((Finset.range L.length).filter (fun k ↦ L.getD k 0 ≠ 0)).card = (L.filter (· ≠ 0)).length
  | [] => by simp
  | a :: tl => by
    rw [Finset.card_filter, List.length_cons, Finset.sum_range_succ', List.filter_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    have ih := card_filter_range_getD_ne_zero tl
    rw [Finset.card_filter] at ih
    rw [ih]
    by_cases ha : a = 0 <;> simp [ha, add_comm]

private lemma sum_sub_one_add_card_eq {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, 1 ≤ f i) :
    (∑ i ∈ s, (f i - 1)) + s.card = ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    have hx : 1 ≤ f x := hf x (Finset.mem_insert_self x s)
    have hs : ∀ i ∈ s, 1 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hxs, Finset.card_insert_of_notMem hxs, Finset.sum_insert hxs]
    have hstep := ih hs
    omega

private lemma base_pow_digits_carries_bound {p j m : ℕ} (hp : p.Prime) (hj : 1 ≤ j) :
    let D := Nat.digits (p ^ j) m
    let η := (D.filter (· ≠ 0)).length
    η ≤ m ∧ (m - η) * j ≤ mFoldCarries p m (p ^ j - 1) := by
  intro D η
  let b := p ^ j
  have hb_gt : 1 < b := one_lt_pow₀ hp.one_lt (Nat.ne_of_gt hj)
  let s : Finset ℕ := (Finset.range D.length).filter (fun k ↦ D.getD k 0 ≠ 0)
  have hs_card : s.card = η := card_filter_range_getD_ne_zero D
  have hm_sum : m = ∑ k ∈ s, D.getD k 0 * b ^ k := by
    have h1 : m = ∑ k ∈ Finset.range D.length, D.getD k 0 * b ^ k :=
      (Nat.ofDigits_digits b m).symm.trans (ofDigits_eq_sum_range b D)
    refine h1.trans ?_
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk_range hk ↦ ?_
    simp only [s, Finset.mem_filter, not_and, not_not] at hk
    rw [hk hk_range, zero_mul]
  have hf_pos : ∀ k ∈ s, 1 ≤ D.getD k 0 * b ^ k := by
    intro k hk
    simp only [s, Finset.mem_filter] at hk
    exact Nat.mul_pos (Nat.pos_of_ne_zero hk.2) (pow_pos (zero_lt_one.trans hb_gt) k)
  have hsum_sub := sum_sub_one_add_card_eq s (fun k ↦ D.getD k 0 * b ^ k) hf_pos
  rw [hs_card, ← hm_sum] at hsum_sub
  refine ⟨by omega, ?_⟩
  have hsub_eq : ∑ k ∈ s, (D.getD k 0 * b ^ k - 1) * j = (m - η) * j := by
    rw [← Finset.sum_mul]
    congr 1
    omega
  rw [← hsub_eq]
  refine le_trans ?_ (mFoldCarries_finset_sum_le hp s (fun k ↦ D.getD k 0 * b ^ k) hm_sum _)
  refine Finset.sum_le_sum fun k hk ↦ ?_
  simp only [s, Finset.mem_filter, Finset.mem_range] at hk
  have hDk_pos : 1 ≤ D.getD k 0 := Nat.pos_of_ne_zero hk.2
  have hDk_mem : D.getD k 0 ∈ D := by simp [List.getD_eq_getElem?_getD, hk.1]
  have hDk_lt : D.getD k 0 < p ^ j := Nat.digits_lt_base hb_gt hDk_mem
  have hpow : b ^ k = p ^ (j * k) := by rw [← pow_mul]
  rw [hpow, mFoldCarries_mul hp (D.getD k 0) (p ^ (j * k)) (p ^ j - 1),
    mFoldCarries_mul_prime_pow hp (j * k) (D.getD k 0) (p ^ j - 1),
    mFoldCarries_prime_pow_sub_one_of_le_pow hp hj hDk_pos hDk_lt.le,
    mFoldCarries_prime_pow_fold hp hj (j * k)]
  have hpjk_pos : 1 ≤ p ^ (j * k) := Nat.one_le_pow _ p hp.pos
  have hcomb : D.getD k 0 - 1 + D.getD k 0 * (p ^ (j * k) - 1) = D.getD k 0 * p ^ (j * k) - 1 := by
    rw [Nat.mul_sub_one]
    have : D.getD k 0 ≤ D.getD k 0 * p ^ (j * k) := Nat.le_mul_of_pos_right _ hpjk_pos
    omega
  have hexp :
      (D.getD k 0 - 1) * j + D.getD k 0 * ((p ^ (j * k) - 1) * j) =
        (D.getD k 0 * p ^ (j * k) - 1) * j := by
    calc
      (D.getD k 0 - 1) * j + D.getD k 0 * ((p ^ (j * k) - 1) * j)
        = (D.getD k 0 - 1 + D.getD k 0 * (p ^ (j * k) - 1)) * j := by ring
      _ = (D.getD k 0 * p ^ (j * k) - 1) * j := by rw [hcomb]
  exact hexp.ge

private lemma mFoldCarries_prime_eq_sum_digits {p x : ℕ} (hp : p.Prime) :
    mFoldCarries p p x = (Nat.digits p x).sum := by
  have hk := sub_one_mul_multinomialCarries_add_sum_digits hp (fun _ : Fin p ↦ x)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← mFoldCarries_def] at hk
  have hpx_sum : (Nat.digits p (p * x)).sum = (Nat.digits p x).sum := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hp2 : 2 ≤ p := hp.two_le
      have hpx_pos : 0 < p * x := Nat.mul_pos hp.pos (Nat.pos_of_ne_zero hx)
      rw [Nat.digits_of_two_le_of_pos hp2 hpx_pos]
      simp [Nat.mul_div_right x hp.pos]
  rw [hpx_sum] at hk
  have hmul : (p - 1) * mFoldCarries p p x = (p - 1) * (Nat.digits p x).sum := by
    have : p * (Nat.digits p x).sum - (Nat.digits p x).sum = (p - 1) * (Nat.digits p x).sum := by
      rw [Nat.sub_one_mul]
    omega
  exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.one_lt) hmul

private lemma div_prime_le_mFoldCarries_of_pos {p m x : ℕ} (hp : p.Prime) (hx : 1 ≤ x) :
    m / p ≤ mFoldCarries p m x := by
  have hx_ne : x ≠ 0 := by omega
  have hd_ne : Nat.digits p x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hx_ne
  have hlast_pos : 1 ≤ (Nat.digits p x).getLast hd_ne :=
    Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero p hx_ne)
  have hsum_pos : 1 ≤ (Nat.digits p x).sum :=
    le_trans hlast_pos (List.le_sum_of_mem (List.getLast_mem hd_ne))
  have hp_carries : 1 ≤ mFoldCarries p p x := by
    rwa [mFoldCarries_prime_eq_sum_digits hp]
  let q := m / p
  let r := m % p
  have hm_eq : m = q * p + r := (Nat.div_add_mod' m p).symm
  calc
    q = q * 1 := (mul_one q).symm
    _ ≤ q * mFoldCarries p p x := Nat.mul_le_mul_left q hp_carries
    _ ≤ mFoldCarries p q (p * x) + q * mFoldCarries p p x := Nat.le_add_left _ _
    _ = mFoldCarries p (q * p) x := (mFoldCarries_mul hp q p x).symm
    _ ≤ mFoldCarries p (q * p + r) x := by
      rw [mFoldCarries_add hp]; omega
    _ = mFoldCarries p m x := by rw [← hm_eq]

private lemma succ_le_two_pow : ∀ k : ℕ, k + 1 ≤ 2 ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := succ_le_two_pow k
    rw [pow_succ]
    omega

/-- If the multinomial Catalan number $C_l(n)$ is not an integer, then $n + 1$ is a prime power
and $l + 1$ has at least two nonzero digits in base $n + 1$. -/
theorem isPrimePow_and_two_le_nonzero_digits_of_not_int {l n : ℕ}
    (h : ¬ ∃ z : ℤ, (z : ℚ) = multinomialCatalan l n) :
    IsPrimePow (n + 1) ∧ 2 ≤ ((Nat.digits (n + 1) (l + 1)).filter (· ≠ 0)).length := by
  rw [exists_int_cast_eq_multinomialCatalan_iff_carries] at h
  push Not at h
  obtain ⟨p, hp, hp_dvd, hcarries_lt⟩ := h
  obtain ⟨hlam_pos, _, hlam_eq, hn_eq⟩ := pred_divMaxPow_decomp (n := n) hp
  have hj : 1 ≤ padicValNat p (n + 1) :=
    padicValNat_pos_of_prime_dvd hp (Nat.succ_ne_zero n) hp_dvd
  have hpj_lt : p ^ padicValNat p (n + 1) < l + 1 := by
    by_contra! hle
    exact (not_le_of_gt hcarries_lt) (le_mFoldCarries_of_le_pow_padicValNat hp hp_dvd (Or.inr hle))
  set j := padicValNat p (n + 1)
  set lam := (n + 1).divMaxPow p
  obtain ⟨hη_le, hN_bound⟩ := base_pow_digits_carries_bound (m := l + 1) hp hj
  set D := Nat.digits (p ^ j) (l + 1) with hD_def
  set η := (D.filter (· ≠ 0)).length
  have hN_lt : p ^ j - 1 < p ^ j := Nat.sub_lt (pow_pos hp.pos j) zero_lt_one
  have hadd_carries :
      mFoldCarries p (l + 1) (lam - 1) + mFoldCarries p (l + 1) (p ^ j - 1) ≤
        mFoldCarries p (l + 1) n := by
    rw [hn_eq]
    exact mFoldCarries_add_le hp (l + 1) j (lam - 1) (p ^ j - 1) hN_lt
  have hη_ge_two : 2 ≤ η := by
    by_contra! hη_lt
    have hlj_le : l * j ≤ ((l + 1) - η) * j := Nat.mul_le_mul_right j (by omega)
    have : l * j ≤ mFoldCarries p (l + 1) n :=
      le_trans hlj_le (le_trans hN_bound (le_trans (Nat.le_add_left _ _) hadd_carries))
    exact (not_le_of_gt hcarries_lt) this
  have hlam_one : lam = 1 := by
    by_contra! hlam_ne
    have hlam_two : 2 ≤ lam := by omega
    have hdiv_le : (l + 1) / p ≤ mFoldCarries p (l + 1) (lam - 1) :=
      div_prime_le_mFoldCarries_of_pos hp (by omega)
    have hb_gt : 1 < p ^ j := one_lt_pow₀ hp.one_lt (Nat.ne_of_gt hj)
    have hlen_ge_two : 2 ≤ D.length := by
      by_contra! hlen_le_one
      have hlen1 : (Nat.digits (p ^ j) (l + 1)).length ≤ 1 := by rw [← hD_def]; omega
      have hlt_b : l + 1 < (p ^ j) ^ 1 := (Nat.digits_length_le_iff hb_gt (l + 1)).mp hlen1
      rw [pow_one] at hlt_b
      omega
    set θ := D.length - 1
    have hθ_pos : 1 ≤ θ := by omega
    have hθ_lt_len : θ < (Nat.digits (p ^ j) (l + 1)).length := by rw [← hD_def]; omega
    have hpow_le : p ^ (θ * j) ≤ l + 1 := by
      have h1 : (p ^ j) ^ θ ≤ l + 1 := (Nat.lt_digits_length_iff hb_gt (l + 1)).mp hθ_lt_len
      rwa [← pow_mul, mul_comm j θ] at h1
    have hθj_pos : 1 ≤ θ * j := Nat.mul_pos hθ_pos hj
    have hp_pow_div : p ^ (θ * j - 1) ≤ (l + 1) / p := by
      rw [Nat.le_div_iff_mul_le hp.pos, ← pow_succ, Nat.sub_add_cancel hθj_pos]
      exact hpow_le
    have hθj_le_div : θ * j ≤ (l + 1) / p := by
      calc
        θ * j = (θ * j - 1) + 1 := (Nat.sub_add_cancel hθj_pos).symm
        _ ≤ 2 ^ (θ * j - 1) := succ_le_two_pow (θ * j - 1)
        _ ≤ p ^ (θ * j - 1) := Nat.pow_le_pow_left hp.two_le (θ * j - 1)
        _ ≤ (l + 1) / p := hp_pow_div
    have hη_le_len : η ≤ θ + 1 := by
      have hfilt : η ≤ D.length := List.length_filter_le _ D
      omega
    have hθ_le_l : θ ≤ l := by
      have h1 : θ + 1 ≤ p ^ (θ * j) := by
        calc
          θ + 1 ≤ 2 ^ θ := succ_le_two_pow θ
          _ ≤ (p ^ j) ^ θ := Nat.pow_le_pow_left (by omega) θ
          _ = p ^ (θ * j) := by rw [← pow_mul, mul_comm]
      omega
    have hcomb_j : l * j ≤ ((l + 1) - η) * j + θ * j := by
      rw [← add_mul]
      exact Nat.mul_le_mul_right j (by omega)
    have htot : l * j ≤ mFoldCarries p (l + 1) n := by
      calc
        l * j ≤ ((l + 1) - η) * j + θ * j := hcomb_j
        _ ≤ mFoldCarries p (l + 1) (p ^ j - 1) + mFoldCarries p (l + 1) (lam - 1) :=
          add_le_add hN_bound (le_trans hθj_le_div hdiv_le)
        _ = mFoldCarries p (l + 1) (lam - 1) + mFoldCarries p (l + 1) (p ^ j - 1) := add_comm _ _
        _ ≤ mFoldCarries p (l + 1) n := hadd_carries
    exact (not_le_of_gt hcarries_lt) htot
  have hn1_eq : n + 1 = p ^ j := by
    rw [← hlam_eq, hlam_one, one_mul]
  refine ⟨?_, ?_⟩
  · rw [isPrimePow_nat_iff]
    exact ⟨p, j, hp, hj, hn1_eq.symm⟩
  · rwa [hn1_eq]

/-! ### 4. Finiteness and Necessary Prime-Power Form of Exceptional Indices -/

private lemma digits_mul_base_pow_filter_length {b k a : ℕ} (hb : 2 ≤ b) (ha1 : 1 ≤ a)
    (hab : a < b) :
    ((Nat.digits b (a * b ^ k)).filter (· ≠ 0)).length = 1 := by
  have hval : Nat.ofDigits b (List.replicate k 0 ++ [a]) = a * b ^ k := by
    rw [Nat.ofDigits_append, Nat.ofDigits_replicate_zero, zero_add, List.length_replicate,
      Nat.ofDigits_singleton, mul_comm]
  have hlt : ∀ x ∈ List.replicate k 0 ++ [a], x < b := by
    intro x hx
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
    rcases hx with ⟨_, rfl⟩ | rfl <;> omega
  have hdig : Nat.digits b (a * b ^ k) = List.replicate k 0 ++ [a] := by
    rw [← hval]
    refine Nat.digits_ofDigits b (by omega) _ hlt fun _ ↦ ?_
    rw [List.getLast_append_of_right_ne_nil _ _ (List.cons_ne_nil _ _)]
    simp only [List.getLast_singleton]
    omega
  rw [hdig, List.filter_append, List.filter_replicate_of_neg (by simp)]
  simp [Nat.ne_of_gt ha1]

/-- Strengthened necessary form of exceptional indices: if $C_l(n)$ is not an integer, then
$n = p^j - 1$ for a prime $p$ and $j \ge 1$ satisfying $p^j \le l$ and $l \ne a p^{kj} - 1$ for
every $k \ge 1$ and $1 \le a \le p^j - 1$. -/
theorem exists_prime_pow_form_le_pow_of_not_int {l n : ℕ}
    (h : ¬ ∃ z : ℤ, (z : ℚ) = multinomialCatalan l n) :
    ∃ p j : ℕ, p.Prime ∧ 1 ≤ j ∧ n = p ^ j - 1 ∧ p ^ j ≤ l ∧
      ∀ k a : ℕ, 1 ≤ k → 1 ≤ a → a ≤ p ^ j - 1 → l ≠ a * p ^ (k * j) - 1 := by
  obtain ⟨hpp, hdig2⟩ := isPrimePow_and_two_le_nonzero_digits_of_not_int h
  rw [isPrimePow_nat_iff] at hpp
  obtain ⟨p, j, hp, hj, hpj_eq⟩ := hpp
  have hb2 : 2 ≤ p ^ j := le_trans hp.two_le (le_self_pow₀ hp.one_lt.le (Nat.ne_of_gt hj))
  rw [← hpj_eq] at hdig2
  have hpj_le_l : p ^ j ≤ l := by
    by_contra! hlt
    rcases lt_or_eq_of_le (show l + 1 ≤ p ^ j by omega) with hlt_b | heq_b
    · have hlen1 : (Nat.digits (p ^ j) (l + 1)).length ≤ 1 :=
        (Nat.digits_length_le_iff (by omega) (l + 1)).mpr (by simpa using hlt_b)
      have hfilt :
          ((Nat.digits (p ^ j) (l + 1)).filter (· ≠ 0)).length ≤
            (Nat.digits (p ^ j) (l + 1)).length :=
        List.length_filter_le _ _
      omega
    · have h1 := digits_mul_base_pow_filter_length (k := 1) (a := 1) hb2 le_rfl (by omega)
      rw [one_mul, pow_one] at h1
      rw [heq_b, h1] at hdig2
      omega
  refine ⟨p, j, hp, hj, by omega, hpj_le_l, ?_⟩
  intro k a _ ha1 ha_le hl_eq
  have hapow_pos : 1 ≤ a * (p ^ j) ^ k :=
    Nat.mul_pos ha1 (pow_pos (by omega) k)
  have hl1_eq : l + 1 = a * (p ^ j) ^ k := by
    rw [← pow_mul, mul_comm j k]
    have : 1 ≤ a * p ^ (k * j) := by rwa [← pow_mul, mul_comm j k] at hapow_pos
    omega
  have h1 := digits_mul_base_pow_filter_length (k := k) hb2 ha1 (by omega)
  rw [← hl1_eq] at h1
  rw [h1] at hdig2
  omega

/-- Necessary prime-power form of exceptional indices: if $C_l(n)$ is not an integer, then
$n = p^j - 1$ for a prime $p$ and $j \ge 1$ satisfying $p^j \le l$ and $l \ne a p^{kj} - 1$ for
every $k \ge 1$ and $1 \le a \le p - 1$. -/
theorem exists_prime_pow_form_of_not_int {l n : ℕ}
    (h : ¬ ∃ z : ℤ, (z : ℚ) = multinomialCatalan l n) :
    ∃ p j : ℕ, p.Prime ∧ 1 ≤ j ∧ n = p ^ j - 1 ∧ p ^ j ≤ l ∧
      ∀ k a : ℕ, 1 ≤ k → 1 ≤ a → a ≤ p - 1 → l ≠ a * p ^ (k * j) - 1 := by
  obtain ⟨p, j, hp, hj, hn_eq, hpj_le, hall⟩ := exists_prime_pow_form_le_pow_of_not_int h
  have hp_le_pj : p ≤ p ^ j := le_self_pow₀ hp.one_lt.le (Nat.ne_of_gt hj)
  exact ⟨p, j, hp, hj, hn_eq, hpj_le, fun k a hk ha1 hap ↦ hall k a hk ha1 (by omega)⟩

/-- For every fixed $l : \mathbb{N}$, the set of natural numbers $n$ for which $C_l(n)$ is not an
integer is finite. -/
theorem finite_not_int_multinomialCatalan (l : ℕ) :
    {n : ℕ | ¬ ∃ z : ℤ, (z : ℚ) = multinomialCatalan l n}.Finite := by
  refine (Set.finite_le_nat l).subset fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq] at hn ⊢
  obtain ⟨p, j, _, _, hn_eq, hpj_le, _⟩ := exists_prime_pow_form_of_not_int hn
  omega

/-- For every fixed $l : \mathbb{N}$, there are at most finitely many positive integers $n \ge 1$
such that $C_l(n)$ is not an integer. -/
theorem finite_pos_not_int_multinomialCatalan (l : ℕ) :
    {n : ℕ | 1 ≤ n ∧ ¬ ∃ z : ℤ, (z : ℚ) = multinomialCatalan l n}.Finite :=
  (finite_not_int_multinomialCatalan l).subset fun _ hn ↦ hn.2

/-! ### 5. Explicit Evaluations and Non-Sufficiency of the Prime-Power Condition -/

/-- Explicit evaluation $C_3(1) = 3$. -/
theorem multinomialCatalan_three_one : multinomialCatalan 3 1 = 3 := by
  have hcm : centralMultinomial 3 1 = 24 := by
    have h := centralMultinomial_mul_factorial_pow 3 1
    norm_num [Nat.factorial] at h
    exact h
  rw [multinomialCatalan_def, hcm]
  norm_num

/-- At $(l, n) = (3, 1)$, there are no $p, j$ with $p$ prime, $j \ge 1$, $1 = p^j - 1$,
$p^j \le 3$, and $3 \ne a p^{kj} - 1$ for all $k \ge 1$ and $1 \le a \le p - 1$ (since $p = 2,
j = 1$ yields $1 \cdot 2^{2 \cdot 1} - 1 = 3$ at $k = 2, a = 1$). -/
theorem not_thm3_form_three_one :
    ¬ ∃ p j : ℕ, p.Prime ∧ 1 ≤ j ∧ 1 = p ^ j - 1 ∧ p ^ j ≤ 3 ∧
      ∀ k a : ℕ, 1 ≤ k → 1 ≤ a → a ≤ p - 1 → 3 ≠ a * p ^ (k * j) - 1 := by
  rintro ⟨p, j, hp, hj, h1, _, hall⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hp_le_pj : p ≤ p ^ j := le_self_pow₀ hp.one_lt.le (Nat.ne_of_gt hj)
  have hpj2 : p ^ j = 2 := by omega
  have hp_eq : p = 2 := by omega
  subst hp_eq
  have hj_eq : j = 1 := by
    by_contra! hj_ne
    have hj2 : 2 ≤ j := by omega
    have h4 : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right Nat.zero_lt_two hj2
    omega
  subst hj_eq
  exact hall 2 1 (by omega) le_rfl (by omega) rfl

/-- Explicit evaluation $C_5(3) = 134008875$. -/
theorem multinomialCatalan_five_three : multinomialCatalan 5 3 = 134008875 := by
  have hcm : centralMultinomial 5 3 = 137225088000 := by
    rw [centralMultinomial_eq_prod_choose]
    decide
  rw [multinomialCatalan_def, hcm]
  norm_num

/-- Sharp non-sufficiency witness at $(l, n) = (5, 3)$ ($p = 2, j = 2$): $n = 3 = 2^2 - 1$
satisfies $2^2 \le 5$, $l + 1 = 6$ has two nonzero digits in base $n + 1 = 4$, and
$5 \ne a \cdot 2^{2k} - 1$ holds for all $k \ge 1$ and $1 \le a \le 2^2 - 1$, yet $C_5(3)$ is an
integer. -/
theorem thm3_form_and_int_five_three :
    3 = 2 ^ 2 - 1 ∧
      2 ^ 2 ≤ 5 ∧
      2 ≤ ((Nat.digits 4 6).filter (· ≠ 0)).length ∧
      (∀ k a : ℕ, 1 ≤ k → 1 ≤ a → a ≤ 2 ^ 2 - 1 → 5 ≠ a * 2 ^ (k * 2) - 1) ∧
      ∃ z : ℤ, (z : ℚ) = multinomialCatalan 5 3 := by
  refine ⟨by norm_num, by norm_num, by decide, ?_, ⟨134008875, ?_⟩⟩
  · intro k a hk _ _ h5
    have hk2 : 2 ≤ k * 2 := by omega
    have hpow : 2 ^ (k * 2) = 4 * 2 ^ (k * 2 - 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.add_sub_of_le hk2]
    let t := a * 2 ^ (k * 2 - 2)
    have hmul : a * 2 ^ (k * 2) = 4 * t := by rw [hpow]; ring
    rw [hmul] at h5
    omega
  · rw [multinomialCatalan_five_three]; norm_num

/-! ### 6. Integrality for `l ≤ n` and Sharpness at Prime `l` -/

/-- Every multinomial Catalan number $C_l(n)$ with $l \le n$ is an integer. -/
theorem multinomialCatalan_int_of_le {l n : ℕ} (h : l ≤ n) :
    ∃ z : ℤ, (z : ℚ) = multinomialCatalan l n := by
  by_contra hnot
  obtain ⟨p, j, hp, _, hn_eq, hpj_le, _⟩ := exists_prime_pow_form_of_not_int hnot
  have hpj_pos : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
  omega

/-- For every prime $l$, the multinomial Catalan number $C_l(l - 1)$ is not an integer. -/
theorem multinomialCatalan_pred_not_int_of_prime {l : ℕ} (hl : l.Prime) :
    ¬ ∃ z : ℤ, (z : ℚ) = multinomialCatalan l (l - 1) := by
  rw [exists_int_cast_eq_multinomialCatalan_iff_carries]
  intro hall
  have hl1 : l - 1 + 1 = l := Nat.sub_add_cancel hl.pos
  have hval : padicValNat l l = 1 := by
    rw [Nat.padicValNat_def, Nat.multiplicity_self hl.one_lt]
  have hle := hall l hl (hl1 ▸ dvd_rfl)
  rw [hl1, hval, mul_one] at hle
  have hcarries : mFoldCarries l (l + 1) (l - 1) = l - 1 := by
    simpa using mFoldCarries_prime_pow_add_one hl le_rfl
  rw [hcarries] at hle
  exact absurd hle (not_le_of_gt (Nat.sub_lt hl.pos zero_lt_one))

/-- When $l$ is prime, $l - 1$ is the greatest natural number $n$ for which $C_l(n)$ is not an
integer: $C_l(l - 1) \notin \mathbb{Z}$, while $C_l(n) \in \mathbb{Z}$ for all $n \ge l$. -/
theorem isGreatest_not_int_multinomialCatalan_of_prime {l : ℕ} (hl : l.Prime) :
    IsGreatest {n : ℕ | ¬ ∃ z : ℤ, (z : ℚ) = multinomialCatalan l n} (l - 1) := by
  refine ⟨multinomialCatalan_pred_not_int_of_prime hl, fun n hn ↦ ?_⟩
  by_contra! hgt
  exact hn (multinomialCatalan_int_of_le (by omega))

end Papers.arxiv_2410_04857
