module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Gaitanas, "An extension of
   Wilson's Theorem", arXiv:2403.09644 (v1), https://arxiv.org/abs/2403.09644v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2403_09644.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Wilson
import Papers.arxiv_2403_09644.AnalyticLemmas
import Papers.arxiv_2403_09644.PolynomialCongruence

/-!
# Main Theorems and Corollary of Gaitanas's Extension of Wilson's Theorem

This module formalizes all theorems and corollaries of Konstantinos Gaitanas's paper
*An extension of Wilson's Theorem* (`arXiv:2403.09644v1`):

- Classical Wilson's Theorem (Section 1, Theorem `\label{theorem}`).
- Vanishing modulo $n$ of $\sum_{M \in \mathcal{N}[n - 1 - c]} M$ whenever $n \ge (2c + 3)^2$ is
  not of the form $(c + 1)p$ with $p$ prime (Section 4, Theorem `\label{main}`).
- The congruence $((-1)^c + \sum_{M \in \mathcal{N}[n - 1 - c]} M) \cdot (c + 1) \equiv 0 \pmod{n}$
  for every $n = (c + 1)p$ with $p$ prime (Section 4, second theorem).
- The if-and-only-if primality criterion for $n \ge (2c + 3)^2$ (Section 4, Corollary), together
  with an intended-domain witness verifying joint satisfiability.

## Main declarations

- `Papers.arxiv_2403_09644.wilson_theorem`: classical Wilson's theorem for $n > 1$.
- `Papers.arxiv_2403_09644.theorem_main`:
  $\sum_{M \in \mathcal{N}[n - 1 - c]} M \equiv 0 \pmod{n}$ for $n \ge (2c + 3)^2$ not of the form
  $(c + 1)p$.
- `Papers.arxiv_2403_09644.theorem_prime_multiple`: `wilsonExtensionModEq ((c + 1) * p) c`
  for every prime $p$ and $c \in \mathbb{N}$.
- `Papers.arxiv_2403_09644.corollary_wilson_extension`: for $n \ge (2c + 3)^2$,
  `wilsonExtensionModEq n c ↔ ∃ p, Nat.Prime p ∧ n = (c + 1) * p`.

## Source correspondence

- Section 1, Theorem `\label{theorem}` (`\eqref{eq1}`, p. 2): `wilson_theorem` and
  `wilson_theorem_subsetProdSum`.
- Section 4, Theorem `\label{main}` (`\eqref{eq5}`, pp. 4–5): `theorem_main`.
- Section 4, second theorem (p. 6): `theorem_prime_multiple`.
- Section 4, Corollary (p. 6): `corollary_wilson_extension` and
  `corollary_wilson_extension_intModEq`.

## Formalization Notes

None.
-/

public section

open Finset Nat Polynomial

open scoped Nat

namespace Papers.arxiv_2403_09644

/-- **Wilson's Theorem**: an integer `n > 1` is prime if and only if `(n - 1)! ≡ -1 [MOD n]`,
expressed in `ZMod n`. -/
theorem wilson_theorem {n : ℕ} (hn : 1 < n) :
    Nat.Prime n ↔ ((n - 1)! : ZMod n) = -1 :=
  Nat.prime_iff_fac_equiv_neg_one hn.ne'

/-- Wilson's Theorem restated in terms of `subsetProdSum n (n - 1)`. -/
theorem wilson_theorem_subsetProdSum {n : ℕ} (hn : 1 < n) :
    Nat.Prime n ↔ (subsetProdSum n (n - 1) : ZMod n) = -1 := by
  rw [subsetProdSum_pred_self (by omega)]
  exact wilson_theorem hn

private lemma poly_bound_expand {n c : ℕ} (hn : (2 * c + 3) ^ 2 ≤ n) :
    4 * c ^ 2 + 12 * c + 9 ≤ n := by
  linarith [show (2 * c + 3) ^ 2 = 4 * c ^ 2 + 12 * c + 9 by ring]

private lemma composite_dvd_factorial_of_nine_le {n : ℕ} (hn : 9 ≤ n) (hnp : ¬ Nat.Prime n) :
    n ∣ (n - 1)! := by
  obtain ⟨d, hd, hd1, hdn⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hnp
  have hfac : (n - 1)! = ∏ x ∈ Ico 1 n, x := by
    conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n)]
    exact (Finset.prod_Ico_id_eq_factorial (n - 1)).symm
  rw [hfac]
  rcases eq_or_ne d (n / d) with heq | hne
  · have hsq : n = d * d := by
      have hmul := Nat.mul_div_cancel' hd
      rw [← heq] at hmul
      exact hmul.symm
    have hd3 : 3 ≤ d := by nlinarith
    have h2d : 2 * d < n := by nlinarith
    have hd_mem : d ∈ Ico 1 n := mem_Ico.mpr ⟨by omega, hdn⟩
    have h2d_mem : 2 * d ∈ Ico 1 n := mem_Ico.mpr ⟨by omega, h2d⟩
    have hne_pair : d ≠ 2 * d := by omega
    have hpair_dvd : d * (2 * d) ∣ ∏ x ∈ Ico 1 n, x := by
      rw [← Finset.prod_pair (f := fun x => x) hne_pair]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.insert_subset hd_mem (by simp [h2d_mem]))
    exact dvd_trans ⟨2, by rw [hsq]; ring⟩ hpair_dvd
  · have hd'_mem : n / d ∈ Ico 1 n := by
      rw [mem_Ico]
      refine ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by omega),
        Nat.div_lt_self (by omega) hd1⟩
    have hd_mem : d ∈ Ico 1 n := mem_Ico.mpr ⟨by omega, hdn⟩
    have hpair_dvd : d * (n / d) ∣ ∏ x ∈ Ico 1 n, x := by
      rw [← Finset.prod_pair (f := fun x => x) hne]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.insert_subset hd_mem (by simp [hd'_mem]))
    rwa [Nat.mul_div_cancel' hd] at hpair_dvd

private lemma geom_sum_two_pow_bound {x : ℕ} (hx : 4 ≤ x) :
    (15 : ℝ) / 16 ≤ ∑ i ∈ Ico 1 (x + 1), (1 : ℝ) / (2 : ℝ) ^ i := by
  have hsum_eq : ∀ m : ℕ,
      (∑ i ∈ Ico 1 (m + 1), (1 : ℝ) / (2 : ℝ) ^ i) = 1 - 1 / (2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), ih]
      ring
  rw [hsum_eq x]
  have hpow : (16 : ℝ) ≤ (2 : ℝ) ^ x := by
    have hnat : 16 ≤ 2 ^ x := by
      calc
        16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ x := Nat.pow_le_pow_right (by norm_num) hx
    exact_mod_cast hnat
  have hinv : (1 : ℝ) / (2 : ℝ) ^ x ≤ 1 / 16 :=
    one_div_le_one_div_of_le (by norm_num) hpow
  linarith

private lemma two_pow_dvd_subsetProdSum_of_two_le {n c a : ℕ} (hc : 1 ≤ c)
    (hn : (2 * c + 3) ^ 2 ≤ n) (hpa : 2 ^ a ∣ n) :
    2 ^ a ∣ subsetProdSum n (n - 1 - c) := by
  have hn_exp := poly_bound_expand hn
  have hn25 : 25 ≤ n := by nlinarith
  have hc_le : c ≤ n - 1 := by omega
  let x := Nat.log 2 n
  have h2x_le : 2 ^ x ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt : n < 2 ^ (x + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have ha_le_x : a ≤ x := Nat.le_log_of_pow_le (by norm_num) (Nat.le_of_dvd (by omega) hpa)
  have hx4 : 4 ≤ x := by
    have : 2 ^ 4 ≤ n := by omega
    exact Nat.le_log_of_pow_le (by norm_num) this
  have hstep := two_valuation_step_bound hc hn h2x_le
  have hgeom := geom_sum_two_pow_bound hx4
  have hsum_real :
      (15 * (n : ℝ)) / 16 - (x : ℝ) ≤
        ((∑ i ∈ Ico 1 (x + 1), (n - 1) / 2 ^ i : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    have hterm : ∀ i ∈ Ico 1 (x + 1),
        (n : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ i) - 1 ≤ (((n - 1) / 2 ^ i : ℕ) : ℝ) := by
      intro i _
      have hfl := floor_pred_div_ge (by omega : 1 ≤ n) (Nat.one_le_pow i 2 (by norm_num))
      push_cast at hfl
      linarith [show (n : ℝ) / (2 : ℝ) ^ i = (n : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ i) by ring]
    have hsum_le := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico,
      Nat.add_sub_cancel, nsmul_eq_mul, mul_one] at hsum_le
    have hmul : (15 * (n : ℝ)) / 16 ≤ (n : ℝ) * ∑ i ∈ Ico 1 (x + 1), (1 : ℝ) / (2 : ℝ) ^ i := by
      have := mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg n)
      linarith
    linarith
  have hsum_nat : (c + 1) * x ≤ ∑ i ∈ Ico 1 (x + 1), (n - 1) / 2 ^ i := by
    have h15 : (((c + 2) * x : ℕ) : ℝ) ≤ (15 * (n : ℝ)) / 16 := by
      have hcast : (((c + 2) * x : ℕ) : ℝ) ≤ (((15 * n) / 16 : ℕ) : ℝ) := Nat.cast_le.mpr hstep
      have hdiv : (((15 * n) / 16 : ℕ) : ℝ) ≤ ((15 * n : ℕ) : ℝ) / (16 : ℕ) := Nat.cast_div_le
      push_cast at hcast hdiv ⊢
      linarith
    have hreal : (((c + 1) * x : ℕ) : ℝ) ≤
        ((∑ i ∈ Ico 1 (x + 1), (n - 1) / 2 ^ i : ℕ) : ℝ) := by
      push_cast at h15 hsum_real ⊢
      linarith
    exact Nat.cast_le.mp hreal
  have hlog_lt : Nat.log 2 (n - 1) < x + 1 :=
    Nat.lt_succ_of_le (Nat.log_mono_right (Nat.sub_le n 1))
  have hfac : 2 ^ (a + c * x) ∣ (n - 1)! :=
    pow_dvd_factorial_of_legendre Nat.prime_two hlog_lt
      (by nlinarith : a + c * x ≤ ∑ i ∈ Ico 1 (x + 1), (n - 1) / 2 ^ i)
  rw [subsetProdSum_sub_eq_sum_div hc_le]
  exact Finset.dvd_sum fun s hs => pow_dvd_factorial_div_prod Nat.prime_two hn_lt hfac hs

private lemma odd_prime_pow_dvd_subsetProdSum_of_two_le {p n c a : ℕ} (hp : p.Prime)
    (hp3 : 3 ≤ p) (hn : (2 * c + 3) ^ 2 ≤ n) (ha : 2 ≤ a) (hpa : p ^ a ∣ n) :
    p ^ a ∣ subsetProdSum n (n - 1 - c) := by
  have hn_exp := poly_bound_expand hn
  have hn9 : 9 ≤ n := by omega
  have hc_le : c ≤ n - 1 := by omega
  let x := Nat.log p n
  have hpx_le : p ^ x ≤ n := Nat.pow_log_le_self p (by omega)
  have hn_lt : n < p ^ (x + 1) := Nat.lt_pow_succ_log_self hp.one_lt n
  have ha_le_x : a ≤ x := Nat.le_log_of_pow_le hp.one_lt (Nat.le_of_dvd (by omega) hpa)
  have hp2_le : p ^ 2 ≤ n :=
    le_trans (Nat.pow_le_pow_right hp.pos ha) (Nat.le_of_dvd (by omega) hpa)
  have hstep := odd_prime_valuation_step_bound hp3 hp2_le hpx_le hn
  have hp_dvd_n : p ∣ n := dvd_trans (dvd_pow_self p (by omega : a ≠ 0)) hpa
  have hdiv_pred : (n - 1) / p = n / p - 1 := by
    obtain ⟨k, rfl⟩ := hp_dvd_n
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp at hn9
      · exact hpos
    have hpk1 : 1 ≤ p * k := by omega
    rw [Nat.mul_div_cancel_left _ hp.pos]
    have hrew : p * k - 1 = (p - 1) + (k - 1) * p := by
      zify [hk1, hp.one_lt.le, hpk1]
      ring
    rw [hrew, Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt (by omega : p - 1 < p), zero_add]
  have hp_le_pred : p ≤ n - 1 := by
    have h3p : 3 * p ≤ p * p := Nat.mul_le_mul_right p hp3
    have hsq : p * p = p ^ 2 := (sq p).symm
    omega
  have hlog1 : 1 ≤ Nat.log p (n - 1) := Nat.le_log_of_pow_le hp.one_lt (by simpa using hp_le_pred)
  have hsingle : (n - 1) / p ≤ ∑ i ∈ Ico 1 (Nat.log p (n - 1) + 1), (n - 1) / p ^ i := by
    have hmem : 1 ∈ Ico 1 (Nat.log p (n - 1) + 1) := mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hle :=
      Finset.single_le_sum (f := fun i => (n - 1) / p ^ i) (fun _ _ => Nat.zero_le _) hmem
    simpa using hle
  have hfac : p ^ (a + c * x) ∣ (n - 1)! :=
    pow_dvd_factorial_of_legendre hp (Nat.lt_succ_self _)
      (by nlinarith : a + c * x ≤ ∑ i ∈ Ico 1 (Nat.log p (n - 1) + 1), (n - 1) / p ^ i)
  rw [subsetProdSum_sub_eq_sum_div hc_le]
  exact Finset.dvd_sum fun s hs => pow_dvd_factorial_div_prod hp hn_lt hfac hs

private lemma prime_dvd_subsetProdSum_of_not_mul {p n c : ℕ} (hp : p.Prime)
    (hn : (2 * c + 3) ^ 2 ≤ n) (hnp : n ≠ (c + 1) * p) (hpn : p ∣ n) :
    p ∣ subsetProdSum n (n - 1 - c) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff]
  have hn_exp := poly_bound_expand hn
  obtain ⟨k, rfl⟩ := hpn
  rw [mul_comm p k] at hn hn_exp hnp ⊢
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp at hn_exp
    · exact hpos
  have hc_le : c ≤ k * p - 1 := by omega
  by_cases hkc : c < k - 1
  · rw [subsetProdSum_zmod_eq_sum_multiples p (k * p) c hc_le]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [mem_filter, mem_powersetCard] at hs
    have hcard_le := Finset.card_le_card hs.2
    have hM_card : #((Ico 1 (k * p)).filter (fun m => p ∣ m)) = k - 1 := by
      have hbij : #((Ico 1 (k * p)).filter (fun m => p ∣ m)) = #(range (k - 1)) := by
        refine Finset.card_bij (fun m _ => m / p - 1) ?_ ?_ ?_
        · intro m hm
          rw [mem_filter, mem_Ico] at hm
          rw [mem_range]
          have hdiv_pos : 1 ≤ m / p := Nat.div_pos (Nat.le_of_dvd hm.1.1 hm.2) hp.pos
          have hdiv_lt : m / p < k := Nat.div_lt_of_lt_mul (by nlinarith)
          omega
        · intro m₁ hm₁ m₂ hm₂ heq
          rw [mem_filter, mem_Ico] at hm₁ hm₂
          have hdiv_pos₁ : 1 ≤ m₁ / p := Nat.div_pos (Nat.le_of_dvd hm₁.1.1 hm₁.2) hp.pos
          have hdiv_pos₂ : 1 ≤ m₂ / p := Nat.div_pos (Nat.le_of_dvd hm₂.1.1 hm₂.2) hp.pos
          have hq : m₁ / p = m₂ / p := by omega
          rw [← Nat.mul_div_cancel' hm₁.2, ← Nat.mul_div_cancel' hm₂.2, hq]
        · intro j hj
          rw [mem_range] at hj
          refine ⟨(j + 1) * p,
            mem_filter.mpr ⟨mem_Ico.mpr ⟨by nlinarith, ?_⟩, dvd_mul_left p _⟩, ?_⟩
          · have hj2 : j + 2 ≤ k := by omega
            have hmul : (j + 2) * p ≤ k * p := Nat.mul_le_mul_right p hj2
            nlinarith
          · rw [Nat.mul_div_cancel _ hp.pos, Nat.add_sub_cancel]
      rwa [card_range] at hbij
    omega
  · have hk_le_c : k - 1 ≤ c := by omega
    rw [subsetProdSum_zmod_eq_coeff p k c hk1 hk_le_c hc_le]
    have hnot_dvd : ¬ p - 1 ∣ c - (k - 1) := by
      intro hdvd
      have hk_ne : k ≠ c + 1 := fun heq => hnp (by rw [heq])
      have hk_le : k ≤ c := by omega
      have hpos : 0 < c - (k - 1) := by omega
      have hle := Nat.le_of_dvd hpos hdvd
      have hp_le : p ≤ c + 1 := by omega
      have hkp_lt : k * p < (c + 1) * (c + 1) :=
        Nat.mul_lt_mul_of_lt_of_le' (by omega : k < c + 1) hp_le hp.pos
      nlinarith
    rw [coeff_X_pow_sub_one_pow_eq_zero_of_not_dvd p k (c - (k - 1)) hnot_dvd, mul_zero]

/-- **Main Theorem** (Section 4, Theorem `\label{main}`): if `n ≥ (2 * c + 3) ^ 2` and `n` is
not of the form `(c + 1) * p` for any prime `p`, then `subsetProdSum n (n - 1 - c) ≡ 0 [MOD n]`,
stated in `ZMod n`. -/
theorem theorem_main {n c : ℕ} (hn : (2 * c + 3) ^ 2 ≤ n)
    (hnp : ∀ p : ℕ, Nat.Prime p → n ≠ (c + 1) * p) :
    (subsetProdSum n (n - 1 - c) : ZMod n) = 0 := by
  have hn_exp := poly_bound_expand hn
  rw [ZMod.natCast_eq_zero_iff]
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp only [Nat.zero_add, Nat.one_mul, Nat.sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero] at hn hn_exp hnp ⊢
    rw [subsetProdSum_pred_self (by omega : 1 ≤ n)]
    exact composite_dvd_factorial_of_nine_le hn_exp fun hp => hnp n hp rfl
  · rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p a hp hpa
    rcases Nat.eq_zero_or_pos a with rfl | ha1
    · simp
    · by_cases ha2 : 2 ≤ a
      · rcases hp.eq_two_or_odd' with rfl | hp_odd
        · exact two_pow_dvd_subsetProdSum_of_two_le hc hn hpa
        · have hp2 := hp.two_le
          have hmod2 : p % 2 = 1 := Nat.odd_iff.mp hp_odd
          have hp3 : 3 ≤ p := by omega
          exact odd_prime_pow_dvd_subsetProdSum_of_two_le hp hp3 hn ha2 hpa
      · have ha_eq : a = 1 := by omega
        subst ha_eq
        rw [pow_one] at hpa ⊢
        exact prime_dvd_subsetProdSum_of_not_mul hp hn (hnp p hp) hpa

/-- For every prime `p` and `c : ℕ`, `((-1)^c + ∑_{M ∈ N[n-1-c]} M) * (c + 1) ≡ 0 [MOD n]`
when `n = (c + 1) * p`. -/
theorem theorem_prime_multiple {p c : ℕ} (hp : Nat.Prime p) :
    wilsonExtensionModEq ((c + 1) * p) c := by
  have : Fact p.Prime := ⟨hp⟩
  rw [wilsonExtensionModEq_iff_dvd, wilsonExtensionResidue_def]
  push_cast
  rw [mul_comm _ ((c : ℤ) + 1)]
  refine mul_dvd_mul_left ((c : ℤ) + 1) ?_
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have hc_le : c ≤ (c + 1) * p - 1 := by
    have hmul : (c + 1) * 2 ≤ (c + 1) * p := Nat.mul_le_mul_left (c + 1) hp.two_le
    omega
  rw [subsetProdSum_zmod_eq_coeff p (c + 1) c (by omega) (by simp) hc_le,
    Nat.add_sub_cancel, Nat.sub_self, Nat.sub_zero, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one]
  have hp1 : 1 ≤ p - 1 := by
    have := hp.two_le
    omega
  rw [zero_pow (by omega : p - 1 ≠ 0), zero_sub, ← pow_add]
  have hexp : (c + 1) * (p - 1) + (c + 1) = (c + 1) * p := by
    zify [hp.one_lt.le]
    ring
  rw [hexp]
  rcases hp.eq_two_or_odd' with rfl | hp_odd
  · have hneg : (-1 : ZMod 2) = 1 := rfl
    simp only [hneg, one_pow]
    have h2 : (2 : ZMod 2) = 0 := CharP.cast_eq_zero (ZMod 2) 2
    exact (two_mul (1 : ZMod 2)).symm.trans (by rw [mul_one]; exact h2)
  · have heven_p : Even (p - 1) := Nat.Odd.sub_odd hp_odd odd_one
    have heven : Even ((c + 1) * (p - 1)) := heven_p.mul_left (c + 1)
    have hmul_pow : (-1 : ZMod p) ^ ((c + 1) * p) = (-1 : ZMod p) ^ (c + 1) := by
      rw [← hexp, pow_add, heven.neg_one_pow, one_mul]
    rw [hmul_pow, pow_succ, mul_neg_one, add_neg_cancel]

/-- **Extension of Wilson's Theorem** (Section 4, Corollary): for `n ≥ (2 * c + 3) ^ 2`,
`((-1)^c + ∑_{M ∈ N[n-1-c]} M) * (c + 1) ≡ 0 [MOD n]` if and only if `n = (c + 1) * p`
for some prime `p`. -/
theorem corollary_wilson_extension {n c : ℕ} (hn : (2 * c + 3) ^ 2 ≤ n) :
    wilsonExtensionModEq n c ↔ ∃ p : ℕ, Nat.Prime p ∧ n = (c + 1) * p := by
  constructor
  · intro hmod
    by_contra hnot
    push Not at hnot
    have hmain := theorem_main hn hnot
    rw [wilsonExtensionModEq_def, hmain, add_zero] at hmod
    have hunit : IsUnit ((-1 : ZMod n) ^ c) := IsUnit.pow c isUnit_one.neg
    have hc_zero : ((c + 1 : ℕ) : ZMod n) = 0 := hunit.mul_right_eq_zero.mp hmod
    rw [ZMod.natCast_eq_zero_iff] at hc_zero
    have hle : n ≤ c + 1 := Nat.le_of_dvd (Nat.succ_pos c) hc_zero
    nlinarith
  · rintro ⟨p, hp, rfl⟩
    exact theorem_prime_multiple hp

/-- Restates `corollary_wilson_extension` directly as an integer congruence modulo `n`. -/
theorem corollary_wilson_extension_intModEq {n c : ℕ} (hn : (2 * c + 3) ^ 2 ≤ n) :
    wilsonExtensionResidue n c ≡ 0 [ZMOD n] ↔ ∃ p : ℕ, Nat.Prime p ∧ n = (c + 1) * p :=
  (wilsonExtensionModEq_iff_intModEq n c).symm.trans (corollary_wilson_extension hn)

/-- Joint intended-domain non-vacuity and sharpness witness for `c = 1`: `n = 26 = (1 + 1) * 13`
satisfies `wilsonExtensionModEq 26 1`, whereas `n = 25` does not. -/
theorem nonvacuity_witness_c1 :
    wilsonExtensionModEq 26 1 ∧ ¬ wilsonExtensionModEq 25 1 := by
  refine ⟨?_, ?_⟩
  · exact (corollary_wilson_extension (by norm_num)).mpr ⟨13, by decide, by norm_num⟩
  · rw [corollary_wilson_extension (by norm_num)]
    rintro ⟨p, _, hp_eq⟩
    omega

end Papers.arxiv_2403_09644
