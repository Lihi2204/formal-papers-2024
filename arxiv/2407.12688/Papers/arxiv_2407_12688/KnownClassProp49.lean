module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sartaj Ul Hasan, Ramandeep Kaur, "Some new
   classes of permutation polynomials and their compositional inverses", arXiv:2407.12688,
   https://arxiv.org/abs/2407.12688, DOI: https://doi.org/10.1016/j.ffa.2025.102685. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_12688.KnownClassTable3

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.CharP.Frobenius

/-!
# Shared Cubic-Trace Inequivalence Engines and Proposition 4.9 (Table 3 Row 11)

This module formalizes the shared cubic-trace inequivalence engines and Proposition 4.9
(`\label{P6}`, Table 3 Row 11 `[WY1]`) of Section 4.2.3 in Sartaj Ul Hasan and Ramandeep Kaur,
*Some new classes of permutation polynomials and their compositional inverses*
(`arXiv:2407.12688`, `main.tex`, lines 761–766):

1. **Shared cubic-trace engines (`SharedEngines`)**:
   * Frobenius power identities (`pow_card_eq_self_galoisField`, `pow_q_cube_eq_self`) and
     linear-part degree/coefficient/support bounds (`cubicLinPart_isQLinearized`,
     `cubicLinPart_natDegree_le`, `cubicLinPart_coeff_eq`,
     `two_le_support_card_cubicLinPart`, `injective_on_ker_trace_of_isPermutation`,
     `ne_of_isPermutation_cubicLocalMethod`).
   * `not_isQMEquivalent_cubicTrace_of_linear_add_pow`: shared QM-inequivalence engine against
     $b X + g_2(X)^{s'}$ whenever $L_t$ has at least two nonzero monomials and is injective on
     $\ker(\mathrm{Tr}_m^{3m})$.
2. **Proposition 4.9 (`Prop49Row11`, Table 3 Row 11 `[WY1]`)**:
   * `exists_counterexample_prop49_row11`: refutes the literal statement at $p = 7$, $m = 1$,
     $s = 5$, $a = 2 \in \mu_{57} \setminus \{1\}$, where `permPolyF5 7 1 5 2` is QM-equivalent
     via $d = 49$, $\alpha = \beta = 1$ to `table3Row11Poly 7 1 5 6 2 1` because two
     coefficients of its linear part coincide ($6 = 6$).
   * `not_isQMEquivalent_cubicTrace_table3Row11`: sharp repaired QM-inequivalence whenever
     $(p^m - 1) \nmid (s - 1)$, $(p^m - 1) \nmid (s' - 1)$, and the three coefficients $2$,
     $a + b$, and $a^{1 + q^2} + b^{1 + q^2}$ of $L_t$ are pairwise distinct.

## Formalization Notes

* In `main.tex` (`\label{P6}`, lines 761–766), the proof of
  Proposition 4.9 assumes that comparing exponents forces $d = 1$ and asserts that the
  coefficients of $X^{q^2}$ and $X^q$ in $L_t$ cannot coincide; both fail when $d = q^2$ and
  two coefficients of $L_t$ coincide (`exists_counterexample_prop49_row11`).
-/

public section

namespace Papers.arxiv_2407_12688

open Finset Polynomial

/-! ### 1. Shared Cubic-Trace & Linear-Plus-Power Inequivalence Engines -/

section SharedEngines

/-- Every element of `GaloisField p (3 * m)` satisfies $x^{p^{3m}} = x$ when $0 < m$. -/
theorem pow_card_eq_self_galoisField {p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    (x : GaloisField p (3 * m)) :
    x ^ (p ^ (3 * m)) = x := by
  let _ : Fintype (GaloisField p (3 * m)) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p (3 * m)) = p ^ (3 * m) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p (3 * m) (by positivity)
  rw [← hcard]
  exact FiniteField.pow_card x

/-- Every element of `GaloisField p (3 * m)` satisfies $x^{(p^m)^3} = x$ when $0 < m$. -/
theorem pow_q_cube_eq_self {p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    (x : GaloisField p (3 * m)) :
    x ^ ((p ^ m) ^ 3) = x := by
  rw [← pow_mul, mul_comm m 3]
  exact pow_card_eq_self_galoisField hm x

/-- The cubic linear part $2 X^{q^2} + (a + b) X^q + (a^{1 + q^2} + b^{1 + q^2}) X$ is
$q$-linearized. -/
theorem cubicLinPart_isQLinearized {R : Type*} [CommRing R] (q : ℕ) (a b : R) :
    (2 * X ^ (q ^ 2) + C (a + b) * X ^ q + C (a ^ (1 + q ^ 2) + b ^ (1 + q ^ 2)) * X).IsQLinearized
      q := by
  have h2 : (2 * X ^ (q ^ 2) : R[X]) = C (2 : R) * X ^ (q ^ 2) := by
    rw [_root_.map_ofNat]
  rw [h2]
  exact ((Polynomial.IsQLinearized.C_mul_X_pow q 2 (2 : R)).add
    (by simpa only [pow_one] using Polynomial.IsQLinearized.C_mul_X_pow q 1 (a + b))).add
    (Polynomial.IsQLinearized.C_mul_X q (a ^ (1 + q ^ 2) + b ^ (1 + q ^ 2)))

/-- When $1 \le q$, the cubic linear part has degree at most $q^2$. -/
theorem cubicLinPart_natDegree_le {R : Type*} [CommRing R] {q : ℕ} (hq : 1 ≤ q) (a b : R) :
    (2 * X ^ (q ^ 2) + C (a + b) * X ^ q +
      C (a ^ (1 + q ^ 2) + b ^ (1 + q ^ 2)) * X).natDegree ≤ q ^ 2 := by
  have h1 : (2 * X ^ (q ^ 2) : R[X]).natDegree ≤ q ^ 2 := by
    rw [show (2 * X ^ (q ^ 2) : R[X]) = C (2 : R) * X ^ (q ^ 2) by rw [_root_.map_ofNat]]
    exact natDegree_C_mul_X_pow_le (2 : R) (q ^ 2)
  have h2 : (C (a + b) * X ^ q : R[X]).natDegree ≤ q ^ 2 :=
    (natDegree_C_mul_X_pow_le (a + b) q).trans (Nat.le_self_pow two_ne_zero q)
  have h3 : (C (a ^ (1 + q ^ 2) + b ^ (1 + q ^ 2)) * X : R[X]).natDegree ≤ q ^ 2 :=
    ((natDegree_C_mul_le _ X).trans natDegree_X_le).trans (Nat.one_le_pow 2 q hq)
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le h1 h2)) h3)

/-- When $2 \le q$, the coefficients of $X^{q^2}$, $X^q$, and $X$ in the cubic linear part are
$2$, $a + b$, and $a^{1 + q^2} + b^{1 + q^2}$, respectively. -/
theorem cubicLinPart_coeff_eq {R : Type*} [CommRing R] {q : ℕ} (hq : 2 ≤ q) (a b : R) :
    let L : R[X] :=
      2 * X ^ (q ^ 2) + C (a + b) * X ^ q + C (a ^ (1 + q ^ 2) + b ^ (1 + q ^ 2)) * X
    L.coeff (q ^ 2) = 2 ∧ L.coeff q = a + b ∧
      L.coeff 1 = a ^ (1 + q ^ 2) + b ^ (1 + q ^ 2) := by
  intro L
  have h1q : (1 : ℕ) ≠ q := by omega
  have hq2 : q < q ^ 2 := by nlinarith
  have h1q2 : (1 : ℕ) ≠ q ^ 2 := by nlinarith
  have hqq2 : q ≠ q ^ 2 := hq2.ne
  have hL : L = C (2 : R) * X ^ (q ^ 2) + C (a + b) * X ^ q +
      C (a ^ (1 + q ^ 2) + b ^ (1 + q ^ 2)) * X ^ 1 := by
    dsimp only [L]
    rw [_root_.map_ofNat, pow_one]
  rw [hL]
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff_add, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
      ite_eq_left rfl, ite_eq_right hqq2.symm, ite_eq_right h1q2.symm, add_zero, add_zero]
  · rw [coeff_add, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
      ite_eq_right hqq2, ite_eq_left rfl, ite_eq_right h1q.symm, zero_add, add_zero]
  · rw [coeff_add, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
      ite_eq_right h1q2, ite_eq_right h1q, ite_eq_left rfl, zero_add, zero_add]

/-- If $L_t$ is $(p^m)$-linearized and $L_t + \mathrm{Tr}_m^{3m}(X)^s$ is a permutation
polynomial with $0 < s$, then $L_t$ is injective on $\ker(\mathrm{Tr}_m^{3m})$. -/
theorem injective_on_ker_trace_of_isPermutation {p m s : ℕ} [Fact p.Prime] (hm : 0 < m)
    (hs : 0 < s) {L_t : (GaloisField p (3 * m))[X]} (hLt : L_t.IsQLinearized (p ^ m))
    (hf : (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s).IsPermutation) :
    ∀ x : GaloisField p (3 * m),
      (relTracePoly (GaloisField p (3 * m)) p m (3 * m)).eval x = 0 →
      L_t.eval x = 0 → x = 0 := by
  have hp : p.Prime := Fact.out
  have hq : 1 < p ^ m := one_lt_pow₀ hp.one_lt hm.ne'
  intro x hTrx hLtx
  apply hf.1
  simp only [eval_add, eval_pow, hTrx, hLtx, zero_pow hs.ne', add_zero]
  rw [hLt.eval_zero hq, (isQLinearized_relTracePoly _ p m (3 * m)).eval_zero hq,
    zero_pow hs.ne', add_zero]

/-- If $a, b \in \mu_{q^2 + q + 1}$ are distinct, then the cubic linear part has at least two
nonzero monomials. -/
theorem two_le_support_card_cubicLinPart {p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    {a b : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hb : b ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hab : a ≠ b) :
    2 ≤ (2 * X ^ ((p ^ m) ^ 2) + C (a + b) * X ^ (p ^ m) +
      C (a ^ (1 + (p ^ m) ^ 2) + b ^ (1 + (p ^ m) ^ 2)) * X).support.card := by
  let E := GaloisField p (3 * m)
  set q := p ^ m
  have hp : p.Prime := Fact.out
  have hq2 : 2 ≤ q := le_trans hp.two_le (Nat.le_self_pow hm.ne' p)
  have hcoeffs := cubicLinPart_coeff_eq (R := E) hq2 a b
  set L : E[X] :=
    2 * X ^ (q ^ 2) + C (a + b) * X ^ q + C (a ^ (1 + q ^ 2) + b ^ (1 + q ^ 2)) * X
  by_cases hp2 : p = 2
  · subst hp2
    have h2 : (2 : E) = 0 := CharP.cast_eq_zero E 2
    have hab_ne : a + b ≠ 0 := by
      intro h0
      apply hab
      have : a = -b := eq_neg_of_add_eq_zero_left h0
      simpa [CharTwo.neg_eq] using this
    have hab2_ne : a ^ (1 + q ^ 2) + b ^ (1 + q ^ 2) ≠ 0 := by
      intro h0
      have heq : a ^ (1 + q ^ 2) = b ^ (1 + q ^ 2) := by
        have := eq_neg_of_add_eq_zero_left h0
        simpa [CharTwo.neg_eq] using this
      rw [pow_one_add_sq_eq_inv_pow ha, pow_one_add_sq_eq_inv_pow hb, inv_inj] at heq
      have hcube : (a ^ q) ^ (q ^ 2) = (b ^ q) ^ (q ^ 2) := congrArg (· ^ (q ^ 2)) heq
      rw [← pow_mul a q (q ^ 2), ← pow_mul b q (q ^ 2), show q * q ^ 2 = q ^ 3 by ring,
        pow_cube_eq_self ha, pow_cube_eq_self hb] at hcube
      exact hab hcube
    have hsub : ({1, q} : Finset ℕ) ⊆ L.support := by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact mem_support_iff.mpr (by rw [hcoeffs.2.2]; exact hab2_ne)
      · exact mem_support_iff.mpr (by rw [hcoeffs.2.1]; exact hab_ne)
    calc 2 = ({1, q} : Finset ℕ).card := by rw [card_pair (by omega)]
      _ ≤ L.support.card := card_le_card hsub
  · have h2ne : (2 : E) ≠ 0 := by
      intro h0
      have hcast : ((2 : ℕ) : E) = 0 := by simpa using h0
      rw [CharP.cast_eq_zero_iff E p 2] at hcast
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hcast)
    by_cases hab0 : a + b = 0
    · have hba : b = -a := eq_neg_of_add_eq_zero_right hab0
      have hodd_p : Odd p := hp.odd_of_ne_two hp2
      have heven : Even (1 + q ^ 2) := by
        have hq_odd : Odd q := hodd_p.pow
        have hq2_odd : Odd (q ^ 2) := hq_odd.pow
        exact odd_one.add_odd hq2_odd
      have hpow_neg : (-a) ^ (1 + q ^ 2) = a ^ (1 + q ^ 2) := heven.neg_pow a
      have ha0 : a ≠ 0 := ne_zero_of_mem_cubicUnitCircle ha
      have hab2_ne : a ^ (1 + q ^ 2) + b ^ (1 + q ^ 2) ≠ 0 := by
        rw [hba, hpow_neg, ← two_mul]
        exact mul_ne_zero h2ne (pow_ne_zero _ ha0)
      have hsub : ({1, q ^ 2} : Finset ℕ) ⊆ L.support := by
        intro k hk
        simp only [mem_insert, mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact mem_support_iff.mpr (by rw [hcoeffs.2.2]; exact hab2_ne)
        · exact mem_support_iff.mpr (by rw [hcoeffs.1]; exact h2ne)
      calc 2 = ({1, q ^ 2} : Finset ℕ).card := by rw [card_pair (by nlinarith)]
        _ ≤ L.support.card := card_le_card hsub
    · have hsub : ({q, q ^ 2} : Finset ℕ) ⊆ L.support := by
        intro k hk
        simp only [mem_insert, mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact mem_support_iff.mpr (by rw [hcoeffs.2.1]; exact hab0)
        · exact mem_support_iff.mpr (by rw [hcoeffs.1]; exact h2ne)
      calc 2 = ({q, q ^ 2} : Finset ℕ).card := by rw [card_pair (by nlinarith)]
        _ ≤ L.support.card := card_le_card hsub

/-- If the cubic local-method polynomial `FiniteField.localMethodPoly (p ^ m) 3 ![a, b, 1] 1
![1, 1, s]` is a permutation polynomial for $a, b \in \mu_{q^2 + q + 1}$, then $a \neq b$. -/
theorem ne_of_isPermutation_cubicLocalMethod {p m s : ℕ} [Fact p.Prime] (hm : 0 < m)
    (hs : 0 < s) {a b : GaloisField p (3 * m)}
    (ha : a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hb : b ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1))
    (hf : (FiniteField.localMethodPoly (p ^ m) 3 ![a, b, 1] 1 ![1, 1, s]).IsPermutation) :
    a ≠ b := by
  intro hab
  subst hab
  have hdet := ((isPermutation_cubicLocalMethod_iff hm hs ha ha).mp hf).2.2
  rw [det_cubicD2, sub_self] at hdet
  exact hdet rfl

private lemma exists_prime_pow_mul_not_dvd {p : ℕ} (hp : p.Prime) :
    ∀ r : ℕ, 0 < r → ∃ v t : ℕ, r = p ^ v * t ∧ ¬ p ∣ t := by
  intro r hr
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hdvd : p ∣ r
    · have hdiv_pos : 0 < r / p := Nat.div_pos (Nat.le_of_dvd hr hdvd) hp.pos
      obtain ⟨v, t, hrt, hnd⟩ := ih (r / p) (Nat.div_lt_self hr hp.one_lt) hdiv_pos
      refine ⟨v + 1, t, ?_, hnd⟩
      rw [pow_succ', mul_assoc, ← hrt, Nat.mul_div_cancel' hdvd]
    · exact ⟨0, r, by simp, hdvd⟩

private lemma four_le_support_card_relTracePoly_pow {p m r : ℕ} [Fact p.Prime] (hm : 0 < m)
    (hr2 : 2 ≤ r) (hrq : r < p ^ m) (hnpow : ¬ ∃ j : ℕ, r = p ^ j) :
    4 ≤ ((relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ r).support.card := by
  let E := GaloisField p (3 * m)
  set q := p ^ m
  have hp : p.Prime := Fact.out
  have hq3 : 3 ≤ q := Nat.lt_of_le_of_lt hr2 hrq
  obtain ⟨v, t, hrt, hnd⟩ := exists_prime_pow_mul_not_dvd hp r (by omega)
  set k := p ^ v
  have hk_pos : 0 < k := pow_pos hp.pos v
  have ht2 : 2 ≤ t := by
    by_contra ht_lt
    have ht_cases : t = 0 ∨ t = 1 := by omega
    rcases ht_cases with rfl | rfl
    · rw [mul_zero] at hrt; omega
    · rw [mul_one] at hrt; exact hnpow ⟨v, hrt⟩
  have hTr_pow : (relTracePoly E p m (3 * m)) ^ r =
      (X ^ k + X ^ (k * q) + X ^ (k * q ^ 2) : E[X]) ^ t := by
    rw [relTracePoly_three_mul E p hm, hrt, pow_mul, add_pow_char_pow, add_pow_char_pow,
      ← pow_mul, ← pow_mul, mul_comm q k, mul_comm (q ^ 2) k]
  let A : E[X] := X ^ k + X ^ (k * q)
  have hA_pow : A ^ t = ∑ j ∈ range (t + 1),
      C ((t.choose j : ℕ) : E) * X ^ ((t - j) * k + j * (k * q)) := by
    dsimp only [A]
    rw [add_comm (X ^ k) (X ^ (k * q)), add_pow]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← pow_mul, ← pow_mul, pow_add, ← C_eq_natCast]
    ring
  have hA_deg : A.natDegree ≤ k * q := by
    refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_X_pow_le _))
    exact (natDegree_X_pow_le k).trans (Nat.le_mul_of_pos_right k (by omega))
  have hcoeff_lt_kq2 : ∀ e : ℕ, e < k * q ^ 2 →
      ((A + X ^ (k * q ^ 2)) ^ t).coeff e = (A ^ t).coeff e := by
    intro e he
    rw [add_pow, finsetSum_coeff, Finset.sum_eq_single t]
    · simp
    · intro c hc hct
      have hc_le : c ≤ t - 1 := by have := mem_range.mp hc; omega
      have htc1 : 1 ≤ t - c := by omega
      have hmul : A ^ c * (X ^ (k * q ^ 2)) ^ (t - c) * (t.choose c : E[X]) =
          (A ^ c * (t.choose c : E[X])) * X ^ (k * q ^ 2 * (t - c)) := by
        rw [← pow_mul]; ring
      rw [hmul, coeff_mul_X_pow']
      have hlt : e < k * q ^ 2 * (t - c) := lt_of_lt_of_le he (Nat.le_mul_of_pos_right _ htc1)
      rw [ite_eq_right (not_le.mpr hlt)]
    · intro ht_mem; exact absurd (mem_range.mpr (Nat.lt_succ_self t)) ht_mem
  have h_e1 : (A ^ t).coeff (t * k) ≠ 0 := by
    rw [hA_pow, finsetSum_coeff, Finset.sum_eq_single 0]
    · simp
    · intro j hj hj0
      have : k * q ≤ j * (k * q) := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hj0)
      have : t * k < k * q := by nlinarith [hrt, hrq, hk_pos]
      rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
    · intro h0; exact absurd (mem_range.mpr (Nat.succ_pos t)) h0
  have h_e2 : (A ^ t).coeff ((t - 1) * k + k * q) ≠ 0 := by
    rw [hA_pow, finsetSum_coeff, Finset.sum_eq_single 1]
    · rw [coeff_C_mul_X_pow, ite_eq_left (by ring), Nat.choose_one_right]
      intro h0
      exact hnd ((CharP.cast_eq_zero_iff E p t).mp h0)
    · intro j hj hj1
      rw [coeff_C_mul_X_pow, ite_eq_right]
      rcases eq_or_ne j 0 with rfl | hj0
      · simp only [Nat.sub_zero, zero_mul, add_zero]
        have : k < k * q := by nlinarith [hk_pos, hq3]
        have : t * k = (t - 1) * k + k := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
        omega
      · have hj2 : 2 ≤ j := by omega
        have h2kq : 2 * (k * q) ≤ j * (k * q) := Nat.mul_le_mul_right _ hj2
        have htk_lt : (t - 1) * k < k * q := by
          have : (t - 1) * k < t * k := Nat.mul_lt_mul_of_pos_right (by omega) hk_pos
          have : t * k < k * q := by nlinarith [hrt, hrq, hk_pos]
          omega
        omega
    · intro h1; exact absurd (mem_range.mpr (by omega)) h1
  have h_e3 : (A ^ t).coeff (t * (k * q)) ≠ 0 := by
    rw [hA_pow, finsetSum_coeff, Finset.sum_eq_single t]
    · simp
    · intro j hj hjt
      have hj_le : j ≤ t - 1 := by
        have := mem_range.mp hj; omega
      have h1 : (t - j) * k ≤ t * k := Nat.mul_le_mul_right k (Nat.sub_le t j)
      have h2 : t * k < k * q := by nlinarith [hrt, hrq, hk_pos]
      have h3 : j * (k * q) ≤ (t - 1) * (k * q) := Nat.mul_le_mul_right _ hj_le
      have h4 : (t - 1) * (k * q) + k * q = t * (k * q) := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
      rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
    · intro ht_mem; exact absurd (mem_range.mpr (Nat.lt_succ_self t)) ht_mem
  have h_e4 : ((A + X ^ (k * q ^ 2)) ^ t).coeff (t * (k * q ^ 2)) ≠ 0 := by
    rw [add_pow, finsetSum_coeff, Finset.sum_eq_single 0]
    · rw [pow_zero, one_mul, Nat.sub_zero, ← pow_mul, Nat.choose_zero_right, Nat.cast_one,
        mul_one, coeff_X_pow, ite_eq_left (by ring)]
      exact one_ne_zero
    · intro c hc hc0
      have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc0
      have hdeg_term : (A ^ c * (X ^ (k * q ^ 2)) ^ (t - c) * (t.choose c : E[X])).natDegree <
          t * (k * q ^ 2) := by
        calc (A ^ c * (X ^ (k * q ^ 2)) ^ (t - c) * (t.choose c : E[X])).natDegree
            ≤ (A ^ c * (X ^ (k * q ^ 2)) ^ (t - c)).natDegree +
                ((t.choose c : ℕ) : E[X]).natDegree := natDegree_mul_le
          _ ≤ (A ^ c).natDegree + ((X ^ (k * q ^ 2)) ^ (t - c)).natDegree + 0 := by
              gcongr
              · exact natDegree_mul_le
              · simp
          _ ≤ c * A.natDegree + (t - c) * (k * q ^ 2) := by
              rw [add_zero]
              exact Nat.add_le_add natDegree_pow_le
                (by rw [← pow_mul, mul_comm (k * q ^ 2) (t - c)]; exact natDegree_X_pow_le _)
          _ ≤ c * (k * q) + (t - c) * (k * q ^ 2) := by gcongr
          _ ≤ t * (k * q) + (t - 1) * (k * q ^ 2) :=
              Nat.add_le_add
                (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (mem_range.mp hc)))
                (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hc1 t))
          _ < k * q ^ 2 + (t - 1) * (k * q ^ 2) := by
              have : t * (k * q) < k * q ^ 2 := by nlinarith [hrt, hrq, hk_pos]
              omega
          _ = t * (k * q ^ 2) := by
              rw [add_comm, ← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
      exact coeff_eq_zero_of_natDegree_lt hdeg_term
    · intro h0; exact absurd (mem_range.mpr (Nat.succ_pos t)) h0
  set e₁ := t * k
  set e₂ := (t - 1) * k + k * q
  set e₃ := t * (k * q)
  set e₄ := t * (k * q ^ 2)
  have h12 : e₁ < e₂ := by
    have : t * k = (t - 1) * k + k := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    have : k < k * q := by nlinarith [hk_pos, hq3]
    omega
  have h23 : e₂ < e₃ := by
    have : t * (k * q) = (t - 1) * (k * q) + k * q := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    have hlt_k : k < k * q := by nlinarith [hk_pos, hq3]
    have : (t - 1) * k < (t - 1) * (k * q) :=
      Nat.mul_lt_mul_of_pos_left hlt_k (by omega)
    omega
  have h34 : e₃ < e₄ := by
    have h1 : t * (k * q) < k * q ^ 2 := by nlinarith [hrt, hrq, hk_pos]
    have h2 : k * q ^ 2 ≤ t * (k * q ^ 2) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have he3_lt : e₃ < k * q ^ 2 := by
    dsimp only [e₃]; nlinarith [hrt, hrq, hk_pos]
  have hS : ({e₁, e₂, e₃, e₄} : Finset ℕ) ⊆ ((relTracePoly E p m (3 * m)) ^ r).support := by
    rw [hTr_pow]
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact mem_support_iff.mpr (by rw [hcoeff_lt_kq2 e₁ (by omega)]; exact h_e1)
    · exact mem_support_iff.mpr (by rw [hcoeff_lt_kq2 e₂ (by omega)]; exact h_e2)
    · exact mem_support_iff.mpr (by rw [hcoeff_lt_kq2 e₃ he3_lt]; exact h_e3)
    · exact mem_support_iff.mpr h_e4
  have hcard4 : ({e₁, e₂, e₃, e₄} : Finset ℕ).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair (by omega)]
    · simp only [mem_insert, mem_singleton]; omega
    · simp only [mem_insert, mem_singleton]; omega
  calc 4 = ({e₁, e₂, e₃, e₄} : Finset ℕ).card := hcard4.symm
    _ ≤ ((relTracePoly E p m (3 * m)) ^ r).support.card := card_le_card hS

private lemma exists_nonzero_ker_trace {p m : ℕ} [Fact p.Prime] (hm : 0 < m) :
    ∃ x : GaloisField p (3 * m),
      (relTracePoly (GaloisField p (3 * m)) p m (3 * m)).eval x = 0 ∧ x ≠ 0 := by
  let E := GaloisField p (3 * m)
  let F := baseField p m (3 * m)
  have hp : p.Prime := Fact.out
  have hq : 1 < p ^ m := one_lt_pow₀ hp.one_lt hm.ne'
  have hcard : Nat.card (LinearMap.ker (Algebra.trace F E)) = (p ^ m) ^ 2 := by
    rw [FiniteField.natCard_ker_trace, finrank_baseField_three_mul hm,
      natCard_baseField_three_mul hm]
  have _ : Finite (LinearMap.ker (Algebra.trace F E)) := Subtype.finite
  have _ : Nontrivial (LinearMap.ker (Algebra.trace F E)) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; nlinarith)
  obtain ⟨⟨x, hx_mem⟩, hx_ne⟩ := exists_ne (0 : LinearMap.ker (Algebra.trace F E))
  refine ⟨x, ?_, fun h ↦ hx_ne (Subtype.ext h)⟩
  rw [eval_relTracePoly_eq_algebraTrace hm (by positivity) (dvd_mul_left m 3) x,
    LinearMap.mem_ker.mp hx_mem, map_zero]

/-- Shared QM-inequivalence engine against `C b * X + g₂ ^ s'`: if $L_t$ is $(p^m)$-linearized
of degree $\le (p^m)^2$, injective on $\ker(\mathrm{Tr}_m^{3m})$, and has at least two nonzero
monomials, while $(p^m - 1) \nmid (s - 1)$, $b \neq 0$, and $g_2$ is $(p^m)$-linearized, then
$L_t + \mathrm{Tr}_m^{3m}(X)^s$ is not QM-equivalent to $b X + g_2(X)^{s'}$. -/
theorem not_isQMEquivalent_cubicTrace_of_linear_add_pow {p m s s' : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s) (hs' : 0 < s') (hndvd : ¬ (p ^ m - 1) ∣ (s - 1))
    {L_t g₂ : (GaloisField p (3 * m))[X]}
    (hLt_lin : L_t.IsQLinearized (p ^ m)) (hLt_deg : L_t.natDegree ≤ (p ^ m) ^ 2)
    (hLt_supp : 2 ≤ L_t.support.card)
    (hLt_inj : ∀ x : GaloisField p (3 * m),
      (relTracePoly (GaloisField p (3 * m)) p m (3 * m)).eval x = 0 →
      L_t.eval x = 0 → x = 0)
    {b : GaloisField p (3 * m)} (hb : b ≠ 0) (hg₂ : g₂.IsQLinearized (p ^ m)) :
    ¬ FiniteField.IsQMEquivalent
      (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s) (C b * X + g₂ ^ s') := by
  let E := GaloisField p (3 * m)
  let F := baseField p m (3 * m)
  let Tr := relTracePoly E p m (3 * m)
  set q := p ^ m
  have hp : p.Prime := Fact.out
  have h3m_pos : 0 < 3 * m := Nat.mul_pos (by decide) hm
  have hcardF : Nat.card F = q := natCard_baseField_three_mul hm
  have hTr_lin : Tr.IsQLinearized q := isQLinearized_relTracePoly E p m (3 * m)
  have hcardE : Nat.card E = p ^ (3 * m) := GaloisField.card p (3 * m) h3m_pos.ne'
  have hq3_eq : q ^ 3 = p ^ (3 * m) := by dsimp only [q]; rw [← pow_mul, mul_comm m 3]
  have hq2 : 2 ≤ q := le_trans hp.two_le (Nat.le_self_pow hm.ne' p)
  rintro ⟨d, hd1, hd2, hcop, α, hα, β, hβ, heval⟩
  rw [hcardE] at hd2 hcop
  by_cases hdiv' : (q - 1) ∣ (s' - 1)
  · obtain ⟨k', hk'⟩ := hdiv'
    let _ : Fintype F := Fintype.ofFinite F
    have hpow_s' : ∀ c : F, c ^ s' = c := fun c ↦ by
      by_cases hc : c = 0
      · rw [hc, zero_pow hs'.ne']
      · have hc1 : c ^ (q - 1) = 1 := by
          rw [← hcardF, Nat.card_eq_fintype_card]
          exact FiniteField.pow_card_sub_one_eq_one c hc
        have hs'_eq : s' = (q - 1) * k' + 1 := by omega
        rw [hs'_eq, pow_add, pow_mul, hc1, one_pow, one_mul, pow_one]
    have hscale : ∀ (x : E) (c : F),
        algebraMap F E c * L_t.eval x + algebraMap F E (c ^ s) * (Tr.eval x) ^ s =
          algebraMap F E (c ^ d) * (L_t.eval x + (Tr.eval x) ^ s) := by
      intro x c
      have hc := heval (algebraMap F E c * x)
      have h1 := heval x
      simp only [eval_add, eval_pow, eval_mul, eval_C, eval_X] at hc h1
      have hLt_c : L_t.eval (algebraMap F E c * x) = algebraMap F E c * L_t.eval x := by
        have h := hLt_lin; rw [← hcardF] at h
        rw [← Algebra.smul_def, ← Algebra.smul_def]; exact h.eval_smul c x
      have hTr_c : Tr.eval (algebraMap F E c * x) = algebraMap F E c * Tr.eval x := by
        have h := hTr_lin; rw [← hcardF] at h
        rw [← Algebra.smul_def, ← Algebra.smul_def]; exact h.eval_smul c x
      have harg : β * (algebraMap F E c * x) ^ d = algebraMap F E (c ^ d) * (β * x ^ d) := by
        rw [mul_pow, ← map_pow]; ring
      have hg₂_c : g₂.eval (β * (algebraMap F E c * x) ^ d) =
          algebraMap F E (c ^ d) * g₂.eval (β * x ^ d) := by
        rw [harg]
        have h := hg₂; rw [← hcardF] at h
        rw [← Algebra.smul_def, ← Algebra.smul_def]; exact h.eval_smul (c ^ d) (β * x ^ d)
      rw [hLt_c, hTr_c, mul_pow, ← map_pow, hg₂_c, harg, mul_pow, ← map_pow, hpow_s'] at hc
      rw [h1]
      linear_combination hc
    obtain ⟨x₁, hTr1, hx1_ne⟩ := exists_nonzero_ker_trace (p := p) hm
    have hLt1 : L_t.eval x₁ ≠ 0 := fun h ↦ hx1_ne (hLt_inj x₁ hTr1 h)
    have hcd : ∀ c : F, c ^ d = c := fun c ↦ by
      have h := hscale x₁ c
      rw [hTr1, zero_pow hs.ne', mul_zero, add_zero, add_zero] at h
      exact (algebraMap F E).injective (mul_right_cancel₀ hLt1 h).symm
    obtain ⟨x₀, hx₀⟩ := FiniteField.trace_surjective (K := F) (L := E) 1
    have hTr0 : Tr.eval x₀ = 1 := by
      rw [eval_relTracePoly_eq_algebraTrace hm h3m_pos (dvd_mul_left m 3) x₀, hx₀, map_one]
    obtain ⟨c, hc0, hcs⟩ := FiniteField.exists_ne_zero_pow_ne_self_of_not_dvd (F := F) hs
      (hcardF.symm ▸ hndvd)
    have h := hscale x₀ c
    rw [hTr0, one_pow, mul_one, hcd c] at h
    have hEq : algebraMap F E (c ^ s) = algebraMap F E c := by linear_combination h
    exact hcs ((algebraMap F E).injective hEq)
  · have hlin_cb : (C b * X : E[X]).IsQLinearized q := Polynomial.IsQLinearized.C_mul_X q b
    rcases isQMEquivalent_cubicTrace_decompose hm hs hs' hdiv' hLt_lin hlin_cb hg₂ hLt_inj hd1
        hcop hα heval with ⟨hmod, _⟩ | ⟨_, hzero⟩
    · have hsplit := isQMEquivalent_cubicTrace_eq_of_modEq hm hs hndvd hLt_lin hlin_cb hg₂ hd1
        hmod heval
      let R : E[X] := C (α * b * β) * X ^ d
      have hLt_lt : L_t.natDegree < p ^ (3 * m) :=
        hLt_deg.trans_lt (hq3_eq ▸ (by nlinarith))
      have hR_lt : R.natDegree < p ^ (3 * m) :=
        (natDegree_C_mul_X_pow_le (α * b * β) d).trans_lt (by omega)
      let _ : Fintype E := Fintype.ofFinite E
      have hcardE' : Fintype.card E = p ^ (3 * m) := by rw [← Nat.card_eq_fintype_card, hcardE]
      have hEq : L_t = R := by
        apply sub_eq_zero.mp
        apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (L_t - R)
          Function.injective_id
        · intro x
          have hx := hsplit.2.1 x
          simp only [id_eq, eval_sub, eval_mul, eval_C, eval_X, eval_X_pow, R] at hx ⊢
          rw [hx]; ring
        · rw [hcardE']; exact (natDegree_sub_le L_t R).trans_lt (max_lt hLt_lt hR_lt)
      have hcard_le : L_t.support.card ≤ 1 := by
        rw [hEq]
        exact (card_le_card (support_C_mul_X_pow_subset d (α * b * β))).trans (by simp)
      omega
    · obtain ⟨x₀, hTr0, hx0⟩ := exists_nonzero_ker_trace (p := p) hm
      have h0 := hzero x₀ hTr0
      simp only [eval_mul, eval_C, eval_X] at h0
      exact mul_ne_zero hb (mul_ne_zero hβ (pow_ne_zero d hx0)) h0

end SharedEngines

/-! ### 2. Proposition 4.9 (Table 3 Row 11: Counterexample and Sharp Repair) -/

section Prop49Row11

/-- **Counterexample to the literal statement of Proposition 4.9**: over
$\mathbb{F}_{7^3}$ ($p = 7$, $m = 1$, $s = 5$), taking $a = 2 \in \mu_{57} \setminus \{1\}$ yields
a Table 2 permutation polynomial `permPolyF5 7 1 5 2` whose exponent $s = 5$ is non-additive on
$\mathbb{F}_7$ ($6 \nmid 4$), yet it is QM-equivalent (with $d = 49$, $\alpha = \beta = 1$) to the
Table 3 Row 11 permutation polynomial `table3Row11Poly 7 1 5 6 2 1` because the coefficients of
$X^7$ and $X$ in `linPartF5 7 1 2` coincide ($6 = 6$). -/
theorem exists_counterexample_prop49_row11 :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∃ a ∈ unitCircle (GaloisField 7 (3 * 1)) ((7 ^ 1) ^ 2 + 7 ^ 1 + 1),
      a ≠ 1 ∧ ¬ (7 ^ 1 - 1) ∣ (5 - 1) ∧
      (∃ u v : baseField 7 1 (3 * 1), (u + v) ^ 5 ≠ u ^ 5 + v ^ 5) ∧
      (permPolyF5 7 1 5 a).IsPermutation ∧
      (table3Row11Poly 7 1 5 6 2 1).IsPermutation ∧
      FiniteField.IsQMEquivalent (permPolyF5 7 1 5 a) (table3Row11Poly 7 1 5 6 2 1) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let E := GaloisField 7 (3 * 1)
  have h7 : (7 : E) = 0 := CharP.cast_eq_zero E 7
  have h2_cube : (2 : E) ^ 3 = 1 := by
    have : (2 : E) ^ 3 - 1 = 7 := by ring
    rw [h7] at this; exact sub_eq_zero.mp this
  have h2_mem : (2 : E) ∈ unitCircle E ((7 ^ 1) ^ 2 + 7 ^ 1 + 1) := by
    rw [mem_unitCircle, show (7 ^ 1) ^ 2 + 7 ^ 1 + 1 = 3 * 19 by decide, pow_mul, h2_cube,
      one_pow]
  have h2_ne : (2 : E) ≠ 1 := by
    intro h; exact one_ne_zero (by linear_combination h : (1 : E) = 0)
  have hf_perm : (permPolyF5 7 1 5 (2 : E)).IsPermutation :=
    (isPermutation_permPolyF5_iff (p := 7) (m := 1) (s := 5) zero_lt_one (by decide) h2_mem).mpr
      ⟨h2_ne, by decide⟩
  have hqm : FiniteField.IsQMEquivalent (permPolyF5 7 1 5 (2 : E))
      (table3Row11Poly 7 1 5 6 2 1) := by
    refine ⟨49, by decide, ?_, ?_, 1, one_ne_zero, 1, one_ne_zero, fun x ↦ ?_⟩
    · rw [GaloisField.card 7 (3 * 1) (by decide)]; decide
    · rw [GaloisField.card 7 (3 * 1) (by decide)]; decide
    · have hx343 : x ^ 343 = x := by
        simpa using pow_card_eq_self_galoisField (p := 7) (m := 1) zero_lt_one x
      have hx49_7 : (x ^ 49) ^ 7 = x := by rw [← pow_mul]; exact hx343
      have hx49_49 : (x ^ 49) ^ 49 = x ^ 7 := by
        rw [← pow_mul, show 49 * 49 = 343 * 7 by decide, pow_mul, hx343]
      have h2_50 : (2 : E) ^ 50 = 4 := by
        rw [show (50 : ℕ) = 3 * 16 + 2 by decide, pow_add, pow_mul, h2_cube, one_pow, one_mul]
        norm_num
      have h2_100 : (2 : E) ^ 100 = 2 := by
        rw [show (100 : ℕ) = 3 * 33 + 1 by decide, pow_add, pow_mul, h2_cube, one_pow, one_mul,
          pow_one]
      have hTr_eq : (relTracePoly E 7 1 (3 * 1)).eval x = x + x ^ 7 + x ^ 49 := by
        rw [relTracePoly_three_mul E 7 zero_lt_one]
        simp only [eval_add, eval_X, eval_pow]; norm_num
      have h7_1 : 7 ^ 1 = 7 := by decide
      have h7_2 : (7 ^ 1) ^ 2 = 49 := by decide
      have h1_49 : 1 + 49 = 50 := by decide
      have h2_50' : 2 * 50 = 100 := by decide
      rw [eval_permPolyF5, eval_linPartF5, eval_table3Row11Poly, hTr_eq, h7_2, h7_1, h1_49,
        h2_50', h2_50, h2_100]
      simp only [one_mul, mul_one, one_pow]
      rw [hx49_49, hx49_7]
      ring
  refine ⟨2, h2_mem, h2_ne, by decide, ⟨1, 1, ?_⟩, hf_perm, hqm.isPermutation_iff.mp hf_perm,
    hqm⟩
  intro h
  have hE : algebraMap (baseField 7 1 (3 * 1)) E ((1 + 1) ^ 5) =
      algebraMap (baseField 7 1 (3 * 1)) E (1 ^ 5 + 1 ^ 5) := congrArg _ h
  simp only [map_pow, map_add, map_one] at hE
  have h2_5 : (2 : E) ^ 5 = 4 := by
    rw [show (5 : ℕ) = 3 + 2 by decide, pow_add, h2_cube, one_mul]; norm_num
  have h42 : (4 : E) = 2 := by
    have : (1 + 1 : E) ^ 5 = 4 := by simpa only [one_add_one_eq_two] using h2_5
    rw [this, one_pow, one_add_one_eq_two] at hE
    exact hE
  have h20 : (2 : E) = 0 := by linear_combination h42
  have h10 : (1 : E) = 0 := by linear_combination 4 * h20 - h7
  exact one_ne_zero h10

private lemma branch2_eval_trace_eq {p m s s' d : ℕ} [Fact p.Prime] (hm : 0 < m)
    (hs : 0 < s) (hs' : 0 < s') (hndvd : ¬ (p ^ m - 1) ∣ (s - 1))
    {L_t g₁ g₂ : (GaloisField p (3 * m))[X]}
    (hLt : L_t.IsQLinearized (p ^ m)) (hg₁ : g₁.IsQLinearized (p ^ m))
    (hg₂ : g₂.IsQLinearized (p ^ m))
    (hd1 : 1 ≤ d) (hds' : d * s' ≡ 1 [MOD p ^ m - 1])
    {α β : GaloisField p (3 * m)}
    (heval : ∀ x : GaloisField p (3 * m),
      (L_t + (relTracePoly (GaloisField p (3 * m)) p m (3 * m)) ^ s).eval x =
        α * (g₁ + g₂ ^ s').eval (β * x ^ d)) :
    ∀ x : GaloisField p (3 * m),
      ((relTracePoly (GaloisField p (3 * m)) p m (3 * m)).eval x) ^ s =
        α * g₁.eval (β * x ^ d) := by
  let E := GaloisField p (3 * m)
  let F := baseField p m (3 * m)
  let Tr := relTracePoly E p m (3 * m)
  set q := p ^ m
  have hcardF : Nat.card F = q := natCard_baseField_three_mul hm
  have hTr_lin : Tr.IsQLinearized q := isQLinearized_relTracePoly E p m (3 * m)
  let _ : Fintype F := Fintype.ofFinite F
  have h3m_pos : 0 < 3 * m := Nat.mul_pos (by decide) hm
  have hpow_ds' : ∀ c : F, c ≠ 0 → c ^ (d * s') = c := fun c hc ↦ by
    have hds1 : 1 ≤ d * s' := Nat.mul_pos hd1 hs'
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hds1).mp hds'.symm
    have heq : d * s' = (q - 1) * k + 1 := by omega
    have hc1 : c ^ (q - 1) = 1 := by
      rw [← hcardF, Nat.card_eq_fintype_card]; exact FiniteField.pow_card_sub_one_eq_one c hc
    rw [heq, pow_add, pow_mul, hc1, one_pow, one_mul, pow_one]
  have heq_all : ∀ (x : E) (c : F), c ≠ 0 →
      algebraMap F E c * (L_t.eval x - α * (g₂.eval (β * x ^ d)) ^ s') +
        algebraMap F E (c ^ s) * (Tr.eval x) ^ s =
          algebraMap F E (c ^ d) * (α * g₁.eval (β * x ^ d)) := by
    intro x c hc
    have h := heval (algebraMap F E c * x)
    simp only [eval_add, eval_pow] at h
    have hsmul : ∀ (P : E[X]), P.IsQLinearized q → ∀ (c' : F) (y : E),
        P.eval (algebraMap F E c' * y) = algebraMap F E c' * P.eval y := fun P hP c' y ↦ by
      rw [← hcardF] at hP
      rw [← Algebra.smul_def, ← Algebra.smul_def]
      exact hP.eval_smul c' y
    have harg : β * (algebraMap F E c * x) ^ d = algebraMap F E (c ^ d) * (β * x ^ d) := by
      rw [mul_pow, ← map_pow]; ring
    rw [hsmul L_t hLt c x, hsmul Tr hTr_lin c x,
      mul_pow, ← map_pow, harg, hsmul g₁ hg₁ (c ^ d), hsmul g₂ hg₂ (c ^ d),
      mul_pow, ← map_pow, ← pow_mul, hpow_ds' c hc] at h
    linear_combination h
  obtain ⟨x₀, hx₀⟩ := FiniteField.trace_surjective (K := F) (L := E) 1
  have hTr0 : Tr.eval x₀ = 1 := by
    rw [eval_relTracePoly_eq_algebraTrace hm h3m_pos (dvd_mul_left m 3) x₀, hx₀, map_one]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, hcardF]
  have hgs_ne : (g : F) ^ s ≠ (g : F) := by
    intro heq
    apply hndvd
    have hmul : (g : F) ^ (s - 1) * (g : F) = 1 * (g : F) := by
      rw [one_mul, ← pow_succ, Nat.sub_add_cancel hs, heq]
    have hg1 : g ^ (s - 1) = 1 := Units.ext (by simpa using mul_right_cancel₀ g.ne_zero hmul)
    rwa [← hord, orderOf_dvd_iff_pow_eq_one]
  have hgs_eq_gd : (g : F) ^ s = (g : F) ^ d := by
    by_contra hne
    set u : E := L_t.eval x₀ - α * (g₂.eval (β * x₀ ^ d)) ^ s'
    set v : E := α * g₁.eval (β * x₀ ^ d)
    have hrel : ∀ c : F, c ≠ 0 →
        algebraMap F E c * u + algebraMap F E (c ^ s) = algebraMap F E (c ^ d) * v := by
      intro c hc
      have h := heq_all x₀ c hc
      rwa [hTr0, one_pow, mul_one] at h
    let a₁ : E := algebraMap F E (g : F)
    let a₂ : E := algebraMap F E ((g : F) ^ s)
    let a₃ : E := algebraMap F E ((g : F) ^ d)
    have e0 : u + 1 - v = 0 := by
      have h0 := hrel 1 one_ne_zero
      simp only [one_pow, map_one, one_mul] at h0; linear_combination h0
    have e1 : a₁ * u + a₂ * 1 - a₃ * v = 0 := by
      have h1 := hrel (g : F) g.ne_zero; linear_combination h1
    have e2 : a₁ ^ 2 * u + a₂ ^ 2 * 1 - a₃ ^ 2 * v = 0 := by
      have h2 := hrel ((g : F) ^ 2) (pow_ne_zero 2 g.ne_zero)
      have hp2 : ∀ n : ℕ,
          algebraMap F E (((g : F) ^ 2) ^ n) = (algebraMap F E ((g : F) ^ n)) ^ 2 := fun n ↦ by
        rw [← pow_mul, mul_comm 2 n, pow_mul, map_pow]
      rw [map_pow, hp2 s, hp2 d] at h2; linear_combination h2
    have hvand : (a₂ - a₁) * (a₂ - a₃) * (1 : E) = 0 := by
      linear_combination e2 - (a₁ + a₃) * e1 + a₁ * a₃ * e0
    rw [mul_one, mul_eq_zero] at hvand
    rcases hvand with h21 | h23
    · exact hgs_ne ((algebraMap F E).injective (sub_eq_zero.mp h21))
    · exact hne ((algebraMap F E).injective (sub_eq_zero.mp h23))
  have hsd_c : ∀ c : F, c ≠ 0 → c ^ d = c ^ s := fun c hc ↦ by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 c hc))
    have hgu : g ^ s = g ^ d := Units.ext (by simpa using hgs_eq_gd)
    have hpow_z : (g ^ k) ^ d = (g ^ k) ^ s := by
      have h1 : (g ^ k) ^ (d : ℤ) = (g ^ (d : ℤ)) ^ k := by
        rw [← zpow_mul, mul_comm k d, zpow_mul]
      have h2 : (g ^ k) ^ (s : ℤ) = (g ^ (s : ℤ)) ^ k := by
        rw [← zpow_mul, mul_comm k s, zpow_mul]
      rw [← zpow_natCast (g ^ k) d, h1, zpow_natCast g d, ← hgu, ← zpow_natCast g s, ← h2,
        zpow_natCast (g ^ k) s]
    have hmk : (g ^ k : Fˣ) = Units.mk0 c hc := hk
    have := congrArg (fun u : Fˣ ↦ (u : F)) (hmk ▸ hpow_z)
    simpa using this
  intro x
  obtain ⟨c, hc0, hcs⟩ := FiniteField.exists_ne_zero_pow_ne_self_of_not_dvd (F := F) hs
    (hcardF.symm ▸ hndvd)
  have h1 := heq_all x 1 one_ne_zero
  simp only [one_pow, map_one, one_mul] at h1
  have hc := heq_all x c hc0
  rw [hsd_c c hc0] at hc
  have hdiff : (algebraMap F E (c ^ s) - algebraMap F E c) *
      ((Tr.eval x) ^ s - α * g₁.eval (β * x ^ d)) = 0 := by
    linear_combination hc - algebraMap F E c * h1
  have hne : algebraMap F E (c ^ s) - algebraMap F E c ≠ 0 := by
    intro h0; exact hcs ((algebraMap F E).injective (sub_eq_zero.mp h0))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne)

/-- **Sharp Repaired Proposition 4.9 (`\label{P6}`, Table 3 Row 11 `[WY1]`)**: for $0 < m, s, s'$
with $(p^m - 1) \nmid (s - 1)$ and $(p^m - 1) \nmid (s' - 1)$, if the cubic local-method polynomial
`FiniteField.localMethodPoly (p ^ m) 3 ![a, b, 1] 1 ![1, 1, s]` permutes $\mathbb{F}_{p^{3m}}$
and the three coefficients $2$, $a + b$, $a^{1 + q^2} + b^{1 + q^2}$ of its linear part are
pairwise distinct, then it is not QM-equivalent to `table3Row11Poly p m s' a₀ c₀ γ`. -/
theorem not_isQMEquivalent_cubicTrace_table3Row11 {p m s s' : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hs : 0 < s) (hs' : 0 < s')
    (hndvd : ¬ (p ^ m - 1) ∣ (s - 1)) (hndvd' : ¬ (p ^ m - 1) ∣ (s' - 1))
    {a b a₀ c₀ γ : GaloisField p (3 * m)}
    (hf : (FiniteField.localMethodPoly (p ^ m) 3 ![a, b, 1] 1 ![1, 1, s]).IsPermutation)
    (hdist₁ : (2 : GaloisField p (3 * m)) ≠ a + b)
    (hdist₂ : (2 : GaloisField p (3 * m)) ≠ a ^ (1 + (p ^ m) ^ 2) + b ^ (1 + (p ^ m) ^ 2))
    (hdist₃ : a + b ≠ a ^ (1 + (p ^ m) ^ 2) + b ^ (1 + (p ^ m) ^ 2)) :
    ¬ FiniteField.IsQMEquivalent
      (FiniteField.localMethodPoly (p ^ m) 3 ![a, b, 1] 1 ![1, 1, s])
      (table3Row11Poly p m s' a₀ c₀ γ) := by
  let E := GaloisField p (3 * m)
  let F := baseField p m (3 * m)
  let Tr := relTracePoly E p m (3 * m)
  set q := p ^ m
  have hp : p.Prime := Fact.out
  have h3m_pos : 0 < 3 * m := Nat.mul_pos (by decide) hm
  have hcardF : Nat.card F = q := natCard_baseField_three_mul hm
  have hTr_lin : Tr.IsQLinearized q := isQLinearized_relTracePoly E p m (3 * m)
  have hcardE : Nat.card E = p ^ (3 * m) := GaloisField.card p (3 * m) h3m_pos.ne'
  have hq3_eq : q ^ 3 = p ^ (3 * m) := by dsimp only [q]; rw [← pow_mul, mul_comm m 3]
  have hq2 : 2 ≤ q := le_trans hp.two_le (Nat.le_self_pow hm.ne' p)
  have hq3 : 3 ≤ q := by
    by_contra hlt
    have hq_eq2 : q = 2 := by omega
    rw [hq_eq2] at hndvd; exact hndvd (one_dvd _)
  let L_t : E[X] :=
    2 * X ^ (q ^ 2) + C (a + b) * X ^ q + C (a ^ (1 + q ^ 2) + b ^ (1 + q ^ 2)) * X
  let g₁ : E[X] := C a₀ * X ^ (q ^ 2) + C (a₀ * γ) * X ^ q + C c₀ * X
  let g₂ : E[X] := X ^ (q ^ 2) + C γ * X ^ q + C (γ ^ (1 + q ^ 2)) * X
  have hf_eq : FiniteField.localMethodPoly q 3 ![a, b, 1] 1 ![1, 1, s] = L_t + Tr ^ s := by
    rw [localMethodPoly_cubic_eq, ← relTracePoly_three_mul_eq_localTracePoly_one E p hm]
  have hg_eq : table3Row11Poly p m s' a₀ c₀ γ = g₁ + g₂ ^ s' := table3Row11Poly_def p m s' a₀ c₀ γ
  rw [hf_eq, hg_eq]
  rw [hf_eq] at hf
  have hLt_lin : L_t.IsQLinearized q := cubicLinPart_isQLinearized q a b
  have hg₁_lin : g₁.IsQLinearized q :=
    ((Polynomial.IsQLinearized.C_mul_X_pow q 2 a₀).add
      (by simpa only [pow_one] using Polynomial.IsQLinearized.C_mul_X_pow q 1 (a₀ * γ))).add
      (Polynomial.IsQLinearized.C_mul_X q c₀)
  have hg₂_lin : g₂.IsQLinearized q := by
    have h1 : (X ^ (q ^ 2) : E[X]) = C (1 : E) * X ^ (q ^ 2) := by simp
    dsimp only [g₂]; rw [h1]
    exact ((Polynomial.IsQLinearized.C_mul_X_pow q 2 1).add
      (by simpa only [pow_one] using Polynomial.IsQLinearized.C_mul_X_pow q 1 γ)).add
      (Polynomial.IsQLinearized.C_mul_X q (γ ^ (1 + q ^ 2)))
  have hLt_inj := injective_on_ker_trace_of_isPermutation hm hs hLt_lin hf
  rintro ⟨d, hd1, hd2, hcop, α, hα, β, hβ, heval⟩
  rw [hcardE] at hd2 hcop
  set M := q ^ 3 - 1
  have hM_eq : M = p ^ (3 * m) - 1 := by rw [← hq3_eq]
  have hq3_ge : 3 ≤ q ^ 3 := hq3.trans (Nat.le_self_pow (by decide) q)
  have hM_pos : 0 < M := by dsimp only [M]; omega
  have hcop_q : q.Coprime M := by
    rw [show M = q * q ^ 2 - 1 by dsimp only [M]; ring]
    have hcop_p : p.Coprime (p ^ (3 * m) - 1) := by
      rw [hp.coprime_iff_not_dvd]
      intro hdvd
      have h1 : p ^ (3 * m) - 1 + 1 = p ^ (3 * m) := by
        have : 3 ≤ p ^ (3 * m) := hq3_eq ▸ hq3_ge
        omega
      exact hp.not_dvd_one ((Nat.dvd_add_right hdvd).mp (h1 ▸ dvd_pow_self p h3m_pos.ne'))
    rw [← show M = q * q ^ 2 - 1 by dsimp only [M]; ring, hM_eq]
    exact hcop_p.pow_left m
  set e₀ := d % M
  set e₁ := (q * d) % M
  set e₂ := (q ^ 2 * d) % M
  have he_ne0 : ∀ i : ℕ, (q ^ i * d) % M ≠ 0 := fun i h0 ↦ by
    have hdvd_d := (hcop_q.pow_left i).symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h0)
    have hle : M ≤ d := Nat.le_of_dvd hd1 hdvd_d
    omega
  have hx_mod : ∀ (x : E) (i : ℕ), x ^ (q ^ i * d) = x ^ ((q ^ i * d) % M) := fun x i ↦ by
    by_cases hx : x = 0
    · rw [hx, zero_pow (Nat.mul_pos (pow_pos (by omega) i) hd1).ne', zero_pow (he_ne0 i)]
    · let _ : Fintype E := Fintype.ofFinite E
      have hx1 : x ^ M = 1 := by
        rw [hM_eq, ← hcardE, Nat.card_eq_fintype_card]
        exact FiniteField.pow_card_sub_one_eq_one x hx
      conv_lhs => rw [← Nat.div_add_mod (q ^ i * d) M]
      rw [pow_add, pow_mul, hx1, one_pow, one_mul]
  let R₁ : E[X] := C (α * a₀ * β ^ (q ^ 2)) * X ^ e₂ + C (α * (a₀ * γ) * β ^ q) * X ^ e₁ +
    C (α * c₀ * β) * X ^ e₀
  have hR₁_deg : R₁.natDegree < p ^ (3 * m) := by
    have hlt : ∀ e : ℕ, e < M → e < p ^ (3 * m) := fun e he ↦ by omega
    refine (natDegree_add_le _ _).trans_lt
      (max_lt ((natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)) ?_)
    · exact (natDegree_C_mul_X_pow_le _ _).trans_lt (hlt _ (Nat.mod_lt _ hM_pos))
    · exact (natDegree_C_mul_X_pow_le _ _).trans_lt (hlt _ (Nat.mod_lt _ hM_pos))
    · exact (natDegree_C_mul_X_pow_le _ _).trans_lt (hlt _ (Nat.mod_lt _ hM_pos))
  have hR₁_eval : ∀ x : E, R₁.eval x = α * g₁.eval (β * x ^ d) := fun x ↦ by
    dsimp only [R₁, g₁]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
    have h0 := hx_mod x 0; simp only [pow_zero, one_mul] at h0
    have h1 := hx_mod x 1; simp only [pow_one] at h1
    have h2 := hx_mod x 2
    rw [mul_pow, mul_pow, ← pow_mul x d q, ← pow_mul x d (q ^ 2), mul_comm d q, mul_comm d (q ^ 2),
      h2, h1, h0]
    ring
  let _ : Fintype E := Fintype.ofFinite E
  have hcardE' : Fintype.card E = p ^ (3 * m) := by rw [← Nat.card_eq_fintype_card, hcardE]
  rcases isQMEquivalent_cubicTrace_decompose hm hs hs' hndvd' hLt_lin hg₁_lin hg₂_lin hLt_inj
      hd1 hcop hα heval with ⟨hmod, hker_g₂⟩ | ⟨hds', _⟩
  · have hsplit := isQMEquivalent_cubicTrace_eq_of_modEq hm hs hndvd hLt_lin hg₁_lin hg₂_lin
      hd1 hmod heval
    have hLt_deg : L_t.natDegree < p ^ (3 * m) :=
      (cubicLinPart_natDegree_le (by omega) a b).trans_lt (hq3_eq ▸ (by nlinarith))
    have hLt_eq_R₁ : L_t = R₁ := by
      apply sub_eq_zero.mp
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (L_t - R₁)
        Function.injective_id
      · intro x; simp only [id_eq, eval_sub, hR₁_eval x, hsplit.2.1 x, sub_self]
      · rw [hcardE']; exact (natDegree_sub_le L_t R₁).trans_lt (max_lt hLt_deg hR₁_deg)
    have hLt_ne : L_t ≠ 0 := by
      intro h0
      dsimp only [L_t] at h0
      have hc := cubicLinPart_coeff_eq (R := E) hq2 a b
      have hc2 : (2 : E) = 0 := by rw [← hc.1, h0, coeff_zero]
      have hcq : a + b = 0 := by rw [← hc.2.1, h0, coeff_zero]
      exact hdist₁ (hc2.trans hcq.symm)
    have hsupp_ne : L_t.support.Nonempty := support_nonempty.mpr hLt_ne
    obtain ⟨k, hk_supp⟩ := hsupp_ne
    have hk_in_Lt : k = 1 ∨ k = q ∨ k = q ^ 2 := by
      obtain ⟨i, rfl⟩ := (Polynomial.isQLinearized_iff.mp hLt_lin) k (mem_support_iff.mp hk_supp)
      have hi_le : i ≤ 2 := (Nat.pow_le_pow_iff_right (by omega : 1 < q)).mp
        ((le_natDegree_of_ne_zero (mem_support_iff.mp hk_supp)).trans
          (cubicLinPart_natDegree_le (by omega) a b))
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · left; exact pow_zero q
      · right; left; exact pow_one q
      · right; right; rfl
    have hk_in_R₁ : k = e₀ ∨ k = e₁ ∨ k = e₂ := by
      rw [hLt_eq_R₁] at hk_supp
      have hsub : R₁.support ⊆ {e₂, e₁, e₀} := by
        refine (support_add).trans (union_subset ((support_add).trans (union_subset ?_ ?_)) ?_)
        · exact (support_C_mul_X_pow_subset e₂ _).trans (singleton_subset_iff.mpr (by simp))
        · exact (support_C_mul_X_pow_subset e₁ _).trans (singleton_subset_iff.mpr (by simp))
        · exact (support_C_mul_X_pow_subset e₀ _).trans (singleton_subset_iff.mpr (by simp))
      have hmem := hsub hk_supp
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · right; right; rfl
      · right; left; rfl
      · left; rfl
    have hd_cases : d = 1 ∨ d = q ∨ d = q ^ 2 := by
      have hq2_lt_M : q ^ 2 < M := by
        dsimp only [M]
        have hq3_mul : q ^ 3 = q * q ^ 2 := by ring
        have h3q2 : 3 * q ^ 2 ≤ q * q ^ 2 := Nat.mul_le_mul_right _ hq3
        have hq2_ge1 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q (by omega)
        omega
      have hq3_mod : q ^ 3 ≡ 1 [MOD M] :=
        ((Nat.modEq_iff_dvd' (by omega : 1 ≤ q ^ 3)).mpr (dvd_refl M)).symm
      have hfrom_mod : ∀ u i : ℕ, u ≤ 2 → i ≤ 2 → (q ^ i * d) % M = q ^ u →
          d = 1 ∨ d = q ∨ d = q ^ 2 := by
        intro u i hu hi hmod_ui
        have hqu_lt : q ^ u < M := lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hu) hq2_lt_M
        have h1 : q ^ (3 - i) * (q ^ i * d) ≡ q ^ (3 - i) * q ^ u [MOD M] := by
          have h0 : q ^ i * d ≡ q ^ u [MOD M] := by
            rw [Nat.ModEq, hmod_ui, Nat.mod_eq_of_lt hqu_lt]
          exact h0.mul_left _
        have h2 : q ^ (3 - i) * (q ^ i * d) ≡ d [MOD M] := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : i ≤ 3)]
          simpa only [one_mul] using hq3_mod.mul_right d
        have h3 : d ≡ q ^ (3 - i + u) [MOD M] := by
          rw [pow_add]; exact h2.symm.trans h1
        set w := (3 - i + u) % 3
        have hw_le : w ≤ 2 := by omega
        have h4 : q ^ (3 - i + u) ≡ q ^ w [MOD M] := by
          have hdiv := (Nat.div_add_mod (3 - i + u) 3).symm
          conv_lhs => rw [hdiv, pow_add, pow_mul]
          exact (hq3_mod.pow _).mul_right (q ^ w) |>.trans (by rw [one_pow, one_mul])
        have hdw : d ≡ q ^ w [MOD M] := h3.trans h4
        have hd_lt : d < M := by omega
        have hqw_lt : q ^ w < M := lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hw_le) hq2_lt_M
        have hdeq : d = q ^ w := by
          rw [Nat.ModEq, Nat.mod_eq_of_lt hd_lt, Nat.mod_eq_of_lt hqw_lt] at hdw
          exact hdw
        rcases (show w = 0 ∨ w = 1 ∨ w = 2 by omega) with hw0 | hw1 | hw2
        · left; rw [hw0, pow_zero] at hdeq; exact hdeq
        · right; left; rw [hw1, pow_one] at hdeq; exact hdeq
        · right; right; rw [hw2] at hdeq; exact hdeq
      have hk_pow : ∃ u ≤ 2, k = q ^ u := by
        rcases hk_in_Lt with rfl | rfl | rfl
        · exact ⟨0, by omega, (pow_zero q).symm⟩
        · exact ⟨1, by omega, (pow_one q).symm⟩
        · exact ⟨2, by omega, rfl⟩
      have hk_mod : ∃ i ≤ 2, k = (q ^ i * d) % M := by
        rcases hk_in_R₁ with rfl | rfl | rfl
        · exact ⟨0, by omega, by dsimp only [e₀]; rw [pow_zero, one_mul]⟩
        · exact ⟨1, by omega, by dsimp only [e₁]; rw [pow_one]⟩
        · exact ⟨2, by omega, rfl⟩
      obtain ⟨u, hu, hku⟩ := hk_pow
      obtain ⟨i, hi, hki⟩ := hk_mod
      exact hfrom_mod u i hu hi (by rw [← hki, hku])
    let Q : E[X] := C (β ^ (q ^ 2)) * X ^ e₂ + C (γ * β ^ q) * X ^ e₁ +
      C (γ ^ (1 + q ^ 2) * β) * X ^ e₀
    have hQ_deg : Q.natDegree < p ^ (3 * m) := by
      have hlt : ∀ e : ℕ, e < M → e < p ^ (3 * m) := fun e he ↦ by omega
      refine (natDegree_add_le _ _).trans_lt
        (max_lt ((natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)) ?_)
      · exact (natDegree_C_mul_X_pow_le _ _).trans_lt (hlt _ (Nat.mod_lt _ hM_pos))
      · exact (natDegree_C_mul_X_pow_le _ _).trans_lt (hlt _ (Nat.mod_lt _ hM_pos))
      · exact (natDegree_C_mul_X_pow_le _ _).trans_lt (hlt _ (Nat.mod_lt _ hM_pos))
    have hQ_eval : ∀ x : E, Q.eval x = g₂.eval (β * x ^ d) := fun x ↦ by
      dsimp only [Q, g₂]
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
      have h0 := hx_mod x 0; simp only [pow_zero, one_mul] at h0
      have h1 := hx_mod x 1; simp only [pow_one] at h1
      have h2 := hx_mod x 2
      rw [mul_pow, mul_pow, ← pow_mul x d q, ← pow_mul x d (q ^ 2), mul_comm d q,
        mul_comm d (q ^ 2), h2, h1, h0]
      ring
    have he_perm : (e₀ = 1 ∧ e₁ = q ∧ e₂ = q ^ 2) ∨
        (e₀ = q ∧ e₁ = q ^ 2 ∧ e₂ = 1) ∨ (e₀ = q ^ 2 ∧ e₁ = 1 ∧ e₂ = q) := by
      have hltq2 : q ^ 2 < M := by
        dsimp only [M]
        have hq3_mul : q ^ 3 = q * q ^ 2 := by ring
        have h3q2 : 3 * q ^ 2 ≤ q * q ^ 2 := Nat.mul_le_mul_right _ hq3
        have hq2_ge1 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q (by omega)
        omega
      have hlt1 : 1 < M := by dsimp only [M]; omega
      have hltq : q < M := lt_of_lt_of_le (by nlinarith [hq3]) hltq2.le
      have hq3_mod : q ^ 3 % M = 1 := by
        have : q ^ 3 = M + 1 := by dsimp only [M]; omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hlt1]
      have hq4_mod : q ^ 4 % M = q := by
        rw [show q ^ 4 = q * q ^ 3 by ring, Nat.mul_mod, hq3_mod, mul_one,
          Nat.mod_mod_of_dvd _ (dvd_refl M), Nat.mod_eq_of_lt hltq]
      rcases hd_cases with rfl | rfl | rfl
      · exact Or.inl ⟨by dsimp only [e₀]; exact Nat.mod_eq_of_lt hlt1,
          by dsimp only [e₁]; rw [mul_one, Nat.mod_eq_of_lt hltq],
          by dsimp only [e₂]; rw [mul_one, Nat.mod_eq_of_lt hltq2]⟩
      · exact Or.inr (Or.inl ⟨by dsimp only [e₀]; exact Nat.mod_eq_of_lt hltq,
          by dsimp only [e₁]; rw [← sq, Nat.mod_eq_of_lt hltq2],
          by dsimp only [e₂]; rw [show q ^ 2 * q = q ^ 3 by ring, hq3_mod]⟩)
      · exact Or.inr (Or.inr ⟨by dsimp only [e₀]; exact Nat.mod_eq_of_lt hltq2,
          by dsimp only [e₁]; rw [show q * q ^ 2 = q ^ 3 by ring, hq3_mod],
          by dsimp only [e₂]; rw [show q ^ 2 * q ^ 2 = q ^ 4 by ring, hq4_mod]⟩)
    have hQ_lin : Q.IsQLinearized q := by
      have hpow_q : ∀ e, e ∈ ({1, q, q ^ 2} : Finset ℕ) → ∀ c : E,
          (C c * X ^ e).IsQLinearized q := by
        intro e he c
        simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · simpa only [pow_one] using Polynomial.IsQLinearized.C_mul_X q c
        · simpa only [pow_one] using Polynomial.IsQLinearized.C_mul_X_pow q 1 c
        · exact Polynomial.IsQLinearized.C_mul_X_pow q 2 c
      rcases he_perm with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
        exact ((hpow_q e₂ (by simp [h2]) _).add (hpow_q e₁ (by simp [h1]) _)).add
          (hpow_q e₀ (by simp [h0]) _)
    obtain ⟨x₀, hx₀⟩ := FiniteField.trace_surjective (K := F) (L := E) 1
    have hTr0 : Tr.eval x₀ = 1 := by
      rw [eval_relTracePoly_eq_algebraTrace hm h3m_pos (dvd_mul_left m 3) x₀, hx₀, map_one]
    set lam : E := Q.eval x₀
    have hQ_eq_Tr : Q = C lam * Tr := by
      have hTr_deg : (C lam * Tr).natDegree < p ^ (3 * m) := by
        have htd : Tr.natDegree ≤ q ^ 2 := by
          dsimp only [Tr]; rw [relTracePoly_three_mul E p hm]
          refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_))
            (natDegree_X_pow_le _))
          · exact natDegree_X_le.trans (Nat.one_le_pow 2 q (by omega))
          · exact (natDegree_X_pow_le q).trans (Nat.le_self_pow two_ne_zero q)
        exact (natDegree_C_mul_le lam Tr).trans_lt (htd.trans_lt (hq3_eq ▸ (by nlinarith)))
      apply sub_eq_zero.mp
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (Q - C lam * Tr)
        Function.injective_id
      · intro x
        simp only [id_eq, eval_sub, eval_mul, eval_C]
        set t : F := Algebra.trace F E x
        have hTrx : Tr.eval x = algebraMap F E t :=
          eval_relTracePoly_eq_algebraTrace hm h3m_pos (dvd_mul_left m 3) x
        have hker : Tr.eval (x - algebraMap F E t * x₀) = 0 := by
          have hT_sub : Tr.eval (x - algebraMap F E t * x₀) =
              Tr.eval x - Tr.eval (algebraMap F E t * x₀) := by
            have hT := hTr_lin; rw [← hcardF] at hT
            have := hT.eval_add (x - algebraMap F E t * x₀) (algebraMap F E t * x₀)
            rw [sub_add_cancel] at this; linear_combination -this
          rw [hT_sub]
          have hsmul : Tr.eval (algebraMap F E t * x₀) = algebraMap F E t * Tr.eval x₀ := by
            have hT' := hTr_lin; rw [← hcardF] at hT'
            rw [← Algebra.smul_def, ← Algebra.smul_def]; exact hT'.eval_smul t x₀
          rw [hsmul, hTr0, mul_one, hTrx, sub_self]
        have hQ0 : Q.eval (x - algebraMap F E t * x₀) = 0 := by
          rw [hQ_eval]; exact hker_g₂ _ hker
        have hQ_add := by
          have hQ' := hQ_lin; rw [← hcardF] at hQ'
          exact hQ'.eval_add (x - algebraMap F E t * x₀) (algebraMap F E t * x₀)
        rw [sub_add_cancel, hQ0, zero_add] at hQ_add
        have hQ_smul : Q.eval (algebraMap F E t * x₀) = algebraMap F E t * Q.eval x₀ := by
          have hQ' := hQ_lin; rw [← hcardF] at hQ'
          rw [← Algebra.smul_def, ← Algebra.smul_def]; exact hQ'.eval_smul t x₀
        rw [hQ_add, hQ_smul, hTrx]; ring
      · rw [hcardE']; exact (natDegree_sub_le Q _).trans_lt (max_lt hQ_deg hTr_deg)
    have hcoeff_Tr : ∀ e, e ∈ ({1, q, q ^ 2} : Finset ℕ) → (C lam * Tr).coeff e = lam := by
      intro e he
      rw [coeff_C_mul]
      dsimp only [Tr]; rw [relTracePoly_three_mul E p hm]
      have h1q : (1 : ℕ) ≠ q := by omega
      have hqq2 : q ≠ q ^ 2 := ne_of_lt (by nlinarith only [hq3])
      have h1q2 : (1 : ℕ) ≠ q ^ 2 := ne_of_lt (by nlinarith only [hq3])
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · rw [coeff_add, coeff_add, coeff_X, coeff_X_pow, coeff_X_pow,
          ite_eq_left rfl, ite_eq_right h1q, ite_eq_right h1q2, add_zero, add_zero, mul_one]
      · rw [coeff_add, coeff_add, coeff_X, coeff_X_pow, coeff_X_pow,
          ite_eq_right h1q, ite_eq_left rfl, ite_eq_right hqq2, zero_add, add_zero, mul_one]
      · rw [coeff_add, coeff_add, coeff_X, coeff_X_pow, coeff_X_pow,
          ite_eq_right h1q2, ite_eq_right hqq2.symm, ite_eq_left rfl,
          zero_add, zero_add, mul_one]
    have hq_lt_q2 : q < q ^ 2 := by nlinarith only [hq3]
    have he_ne : e₂ ≠ e₁ ∧ e₂ ≠ e₀ ∧ e₁ ≠ e₀ := by
      rcases he_perm with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
        rw [h0, h1, h2] <;> exact ⟨by omega, by omega, by omega⟩
    have hβ_eq : β ^ (q ^ 2) = γ * β ^ q := by
      have hQ2 : Q.coeff e₂ = β ^ (q ^ 2) := by
        dsimp only [Q]
        rw [coeff_add, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
          ite_eq_left rfl, ite_eq_right he_ne.1, ite_eq_right he_ne.2.1, add_zero, add_zero]
      have hQ1 : Q.coeff e₁ = γ * β ^ q := by
        dsimp only [Q]
        rw [coeff_add, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
          ite_eq_right he_ne.1.symm, ite_eq_left rfl, ite_eq_right he_ne.2.2, zero_add, add_zero]
      have hm2 : e₂ ∈ ({1, q, q ^ 2} : Finset ℕ) := by
        rcases he_perm with ⟨_, _, h2⟩ | ⟨_, _, h2⟩ | ⟨_, _, h2⟩ <;>
          simp only [h2, mem_insert, mem_singleton, true_or, or_true]
      have hm1 : e₁ ∈ ({1, q, q ^ 2} : Finset ℕ) := by
        rcases he_perm with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;>
          simp only [h1, mem_insert, mem_singleton, true_or, or_true]
      rw [← hQ2, ← hQ1, hQ_eq_Tr, hcoeff_Tr e₂ hm2, hcoeff_Tr e₁ hm1]
    have hLt_eq_coeff : L_t.coeff e₂ = L_t.coeff e₁ := by
      rw [hLt_eq_R₁]
      have hR2 : R₁.coeff e₂ = α * a₀ * β ^ (q ^ 2) := by
        dsimp only [R₁]
        rw [coeff_add, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
          ite_eq_left rfl, ite_eq_right he_ne.1, ite_eq_right he_ne.2.1, add_zero, add_zero]
      have hR1 : R₁.coeff e₁ = α * (a₀ * γ) * β ^ q := by
        dsimp only [R₁]
        rw [coeff_add, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
          ite_eq_right he_ne.1.symm, ite_eq_left rfl, ite_eq_right he_ne.2.2, zero_add, add_zero]
      rw [hR2, hR1, hβ_eq]; ring
    have hc := cubicLinPart_coeff_eq (R := E) hq2 a b
    rcases he_perm with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
    · rw [h2, h1, hc.1, hc.2.1] at hLt_eq_coeff; exact hdist₁ hLt_eq_coeff
    · rw [h2, h1, hc.2.2, hc.1] at hLt_eq_coeff; exact hdist₂ hLt_eq_coeff.symm
    · rw [h2, h1, hc.2.1, hc.2.2] at hLt_eq_coeff; exact hdist₃ hLt_eq_coeff
  · have hTr_eq := branch2_eval_trace_eq hm hs hs' hndvd hLt_lin hg₁_lin hg₂_lin
      hd1 hds' heval
    let r : ℕ := if s % (q - 1) = 0 then q - 1 else s % (q - 1)
    have hr2 : 2 ≤ r := by
      dsimp only [r]
      split_ifs with h0
      · omega
      · by_contra hlt
        have hmod1 : s % (q - 1) = 1 := by omega
        have hdvd : (q - 1) ∣ (s - 1) := by
          have := Nat.div_add_mod s (q - 1)
          rw [hmod1] at this
          exact ⟨s / (q - 1), by omega⟩
        exact hndvd hdvd
    have hr_lt : r < q := by
      dsimp only [r]
      split_ifs with h0
      · omega
      · exact (Nat.mod_lt s (by omega)).trans_le (Nat.sub_le q 1)
    have hTr_r : ∀ x : E, (Tr.eval x) ^ s = (Tr.eval x) ^ r := fun x ↦ by
      rw [eval_relTracePoly_eq_algebraTrace hm h3m_pos (dvd_mul_left m 3) x,
        ← map_pow (algebraMap F E), ← map_pow (algebraMap F E)]
      congr 1
      set t := Algebra.trace F E x
      by_cases ht : t = 0
      · rw [ht, zero_pow hs.ne', zero_pow (by omega)]
      · let _ : Fintype F := Fintype.ofFinite F
        have ht1 : t ^ (q - 1) = 1 := by
          rw [← hcardF, Nat.card_eq_fintype_card]
          exact FiniteField.pow_card_sub_one_eq_one t ht
        have hs_mod : t ^ s = t ^ (s % (q - 1)) := by
          conv_lhs => rw [← Nat.div_add_mod s (q - 1)]
          rw [pow_add, pow_mul, ht1, one_pow, one_mul]
        dsimp only [r]
        split_ifs with h0
        · rw [hs_mod, h0, pow_zero, ht1]
        · exact hs_mod
    have hTr_r_deg : (Tr ^ r).natDegree < p ^ (3 * m) := by
      have hTr_deg : Tr.natDegree ≤ q ^ 2 := by
        dsimp only [Tr]; rw [relTracePoly_three_mul E p hm]
        refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_))
          (natDegree_X_pow_le _))
        · exact natDegree_X_le.trans (Nat.one_le_pow 2 q (by omega))
        · exact (natDegree_X_pow_le q).trans (Nat.le_self_pow two_ne_zero q)
      calc (Tr ^ r).natDegree ≤ r * Tr.natDegree := natDegree_pow_le
        _ ≤ (q - 1) * q ^ 2 := Nat.mul_le_mul (by omega) hTr_deg
        _ < q * q ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
        _ = p ^ (3 * m) := by rw [← pow_succ', hq3_eq]
    have hTr_eq_R₁ : Tr ^ r = R₁ := by
      apply sub_eq_zero.mp
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (Tr ^ r - R₁)
        Function.injective_id
      · intro x
        simp only [id_eq, eval_sub, eval_pow, ← hTr_r x, hR₁_eval x]
        dsimp only [Tr]
        rw [hTr_eq x, sub_self]
      · rw [hcardE']; exact (natDegree_sub_le (Tr ^ r) R₁).trans_lt (max_lt hTr_r_deg hR₁_deg)
    have hR₁_sub : R₁.support ⊆ {e₂, e₁, e₀} := by
      refine (support_add).trans (union_subset ((support_add).trans (union_subset ?_ ?_)) ?_)
      · exact (support_C_mul_X_pow_subset e₂ _).trans
          (singleton_subset_iff.mpr (by simp only [mem_insert, true_or]))
      · exact (support_C_mul_X_pow_subset e₁ _).trans
          (singleton_subset_iff.mpr (by simp only [mem_insert, mem_singleton, true_or, or_true]))
      · exact (support_C_mul_X_pow_subset e₀ _).trans
          (singleton_subset_iff.mpr (by simp only [mem_insert, mem_singleton, or_true]))
    by_cases hr_pow : ∃ j : ℕ, r = p ^ j
    · obtain ⟨j, hj⟩ := hr_pow
      have hTr_pj : Tr ^ r = X ^ (p ^ j) + X ^ (p ^ j * q) + X ^ (p ^ j * q ^ 2) := by
        dsimp only [Tr]
        rw [relTracePoly_three_mul E p hm, hj, add_pow_char_pow, add_pow_char_pow,
          ← pow_mul, ← pow_mul, mul_comm q (p ^ j), mul_comm (q ^ 2) (p ^ j)]
      have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
      have hpj_lt : p ^ j < q := hj ▸ hr_lt
      have h12 : p ^ j < p ^ j * q := by
        calc p ^ j = p ^ j * 1 := (mul_one _).symm
          _ < p ^ j * q := Nat.mul_lt_mul_of_pos_left (by omega) hpj_pos
      have h23 : p ^ j * q < p ^ j * q ^ 2 := by
        calc p ^ j * q = p ^ j * q * 1 := (mul_one _).symm
          _ < p ^ j * q * q := Nat.mul_lt_mul_of_pos_left (by omega) (mul_pos hpj_pos (by omega))
          _ = p ^ j * q ^ 2 := by rw [sq, mul_assoc]
      have hsupp_Tr : (Tr ^ r).support = {p ^ j, p ^ j * q, p ^ j * q ^ 2} := by
        ext k
        rw [hTr_pj, mem_support_iff, coeff_add, coeff_add, coeff_X_pow, coeff_X_pow, coeff_X_pow]
        simp only [mem_insert, mem_singleton]
        constructor
        · intro hne
          by_contra hnot
          push Not at hnot
          rw [ite_eq_right hnot.1, ite_eq_right hnot.2.1, ite_eq_right hnot.2.2,
            add_zero, add_zero] at hne
          exact hne rfl
        · rintro (rfl | rfl | rfl)
          · rw [ite_eq_left rfl, ite_eq_right h12.ne, ite_eq_right (h12.trans h23).ne,
              add_zero, add_zero]
            exact one_ne_zero
          · rw [ite_eq_right h12.ne', ite_eq_left rfl, ite_eq_right h23.ne, zero_add, add_zero]
            exact one_ne_zero
          · rw [ite_eq_right (h12.trans h23).ne', ite_eq_right h23.ne', ite_eq_left rfl,
              zero_add, zero_add]
            exact one_ne_zero
      have hcard_Tr : (Tr ^ r).support.card = 3 := by
        rw [hsupp_Tr, card_insert_of_notMem, card_pair h23.ne]
        simp only [mem_insert, mem_singleton]; omega
      have hcard_e : ({e₂, e₁, e₀} : Finset ℕ).card = 3 := by
        have hle : ({e₂, e₁, e₀} : Finset ℕ).card ≤ 3 :=
          (card_insert_le _ _).trans (Nat.succ_le_succ (card_le_two))
        have hge : 3 ≤ ({e₂, e₁, e₀} : Finset ℕ).card :=
          hcard_Tr ▸ hTr_eq_R₁ ▸ card_le_card hR₁_sub
        omega
      have he_ne : e₂ ≠ e₁ ∧ e₂ ≠ e₀ ∧ e₁ ≠ e₀ := by
        refine ⟨?_, ?_, ?_⟩
        · intro h
          have hsub : ({e₂, e₁, e₀} : Finset ℕ) ⊆ {e₁, e₀} := fun z hz ↦ by
            simp only [mem_insert, mem_singleton] at hz ⊢
            rcases hz with hz | hz | hz
            · exact Or.inl (hz.trans h)
            · exact Or.inl hz
            · exact Or.inr hz
          have := (card_le_card hsub).trans card_le_two; omega
        · intro h
          have hsub : ({e₂, e₁, e₀} : Finset ℕ) ⊆ {e₁, e₀} := fun z hz ↦ by
            simp only [mem_insert, mem_singleton] at hz ⊢
            rcases hz with hz | hz | hz
            · exact Or.inr (hz.trans h)
            · exact Or.inl hz
            · exact Or.inr hz
          have := (card_le_card hsub).trans card_le_two; omega
        · intro h
          have hsub : ({e₂, e₁, e₀} : Finset ℕ) ⊆ {e₂, e₀} := fun z hz ↦ by
            simp only [mem_insert, mem_singleton] at hz ⊢
            rcases hz with hz | hz | hz
            · exact Or.inl hz
            · exact Or.inr (hz.trans h)
            · exact Or.inr hz
          have := (card_le_card hsub).trans card_le_two; omega
      have hset_eq : ({e₂, e₁, e₀} : Finset ℕ) = {p ^ j, p ^ j * q, p ^ j * q ^ 2} :=
        Finset.eq_of_subset_of_card_le (hsupp_Tr ▸ hTr_eq_R₁ ▸ hR₁_sub)
          (by rw [hcard_e, ← hsupp_Tr, hcard_Tr]) |>.symm
      have hcoeff_one : ∀ e ∈ ({p ^ j, p ^ j * q, p ^ j * q ^ 2} : Finset ℕ),
          (Tr ^ r).coeff e = 1 := fun e he ↦ by
        rw [hTr_pj, coeff_add, coeff_add, coeff_X_pow, coeff_X_pow, coeff_X_pow]
        simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · rw [ite_eq_left rfl, ite_eq_right h12.ne, ite_eq_right (h12.trans h23).ne,
            add_zero, add_zero]
        · rw [ite_eq_right h12.ne', ite_eq_left rfl, ite_eq_right h23.ne, zero_add, add_zero]
        · rw [ite_eq_right (h12.trans h23).ne', ite_eq_right h23.ne', ite_eq_left rfl,
            zero_add, zero_add]
      have hR2_one : α * a₀ * β ^ (q ^ 2) = 1 := by
        have h := hcoeff_one e₂ (hset_eq ▸ by simp only [mem_insert, true_or])
        rw [hTr_eq_R₁] at h
        dsimp only [R₁] at h
        rw [coeff_add, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
          ite_eq_left rfl, ite_eq_right he_ne.1, ite_eq_right he_ne.2.1, add_zero, add_zero] at h
        exact h
      have hR1_one : α * (a₀ * γ) * β ^ q = 1 := by
        have h := hcoeff_one e₁
          (hset_eq ▸ by simp only [mem_insert, mem_singleton, true_or, or_true])
        rw [hTr_eq_R₁] at h
        dsimp only [R₁] at h
        rw [coeff_add, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
          ite_eq_right he_ne.1.symm, ite_eq_left rfl, ite_eq_right he_ne.2.2,
          zero_add, add_zero] at h
        exact h
      have hαa₀ : α * a₀ ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hR2_one, h0, zero_mul])
      have hγβ : γ * β ^ q = β ^ (q ^ 2) := by
        apply mul_left_cancel₀ hαa₀
        calc α * a₀ * (γ * β ^ q) = α * (a₀ * γ) * β ^ q := by ring
          _ = 1 := hR1_one
          _ = α * a₀ * β ^ (q ^ 2) := hR2_one.symm
      have hβ3 : β ^ (q ^ 3) = β := pow_q_cube_eq_self hm β
      have hγ_last : γ ^ (1 + q ^ 2) * β = β ^ (q ^ 2) := by
        have h1 : (γ * β ^ q) ^ (1 + q ^ 2) = (β ^ (q ^ 2)) ^ (1 + q ^ 2) :=
          congrArg (· ^ (1 + q ^ 2)) hγβ
        rw [mul_pow, ← pow_mul β q (1 + q ^ 2), ← pow_mul β (q ^ 2) (1 + q ^ 2)] at h1
        have hbq : (β ^ (q * (1 + q ^ 2))) = β ^ (q + 1) := by
          rw [show q * (1 + q ^ 2) = q + q ^ 3 by ring, pow_add, hβ3, ← pow_succ]
        have hbq2 : β ^ (q ^ 2 * (1 + q ^ 2)) = β ^ (q ^ 2 + q) := by
          rw [show q ^ 2 * (1 + q ^ 2) = q ^ 2 + q ^ 3 * q by ring, pow_add, pow_mul, hβ3,
            ← pow_add]
        rw [hbq, hbq2] at h1
        have hmul : (γ ^ (1 + q ^ 2) * β) * β ^ q = β ^ (q ^ 2) * β ^ q := by
          calc (γ ^ (1 + q ^ 2) * β) * β ^ q = γ ^ (1 + q ^ 2) * β ^ (q + 1) := by
                rw [pow_succ]; ring
            _ = β ^ (q ^ 2 + q) := h1
            _ = β ^ (q ^ 2) * β ^ q := pow_add β (q ^ 2) q
        exact mul_right_cancel₀ (pow_ne_zero q hβ) hmul
      have hg₂_eq : ∀ x : E, g₂.eval (β * x ^ d) = β ^ (q ^ 2) * (Tr.eval x) ^ r := fun x ↦ by
        have hsum_e : x ^ e₂ + x ^ e₁ + x ^ e₀ = (Tr ^ r).eval x := by
          have h1 : ∑ e ∈ ({e₂, e₁, e₀} : Finset ℕ), x ^ e =
              ∑ e ∈ ({p ^ j, p ^ j * q, p ^ j * q ^ 2} : Finset ℕ), x ^ e := by rw [hset_eq]
          rw [sum_insert (by simp only [mem_insert, mem_singleton, he_ne.1, he_ne.2.1,
              or_self, not_false_eq_true]), sum_pair he_ne.2.2,
            sum_insert (by simp only [mem_insert, mem_singleton, h12.ne, (h12.trans h23).ne,
              or_self, not_false_eq_true]), sum_pair h23.ne] at h1
          rw [hTr_pj]
          simp only [eval_add, eval_pow, eval_X]
          linear_combination h1
        dsimp only [g₂]
        simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
        have h0 := hx_mod x 0; simp only [pow_zero, one_mul] at h0
        have h1 := hx_mod x 1; simp only [pow_one] at h1
        have h2 := hx_mod x 2
        rw [mul_pow, mul_pow, ← pow_mul x d q, ← pow_mul x d (q ^ 2), mul_comm d q,
          mul_comm d (q ^ 2), h2, h1, h0]
        calc β ^ (q ^ 2) * x ^ e₂ + γ * (β ^ q * x ^ e₁) + γ ^ (1 + q ^ 2) * (β * x ^ e₀)
            = β ^ (q ^ 2) * x ^ e₂ + (γ * β ^ q) * x ^ e₁ + (γ ^ (1 + q ^ 2) * β) * x ^ e₀ := by
              ring
          _ = β ^ (q ^ 2) * (x ^ e₂ + x ^ e₁ + x ^ e₀) := by rw [hγβ, hγ_last]; ring
          _ = β ^ (q ^ 2) * (Tr.eval x) ^ r := by rw [hsum_e, eval_pow]
      obtain ⟨x₀, hTr0, hx0⟩ := exists_nonzero_ker_trace (p := p) hm
      have hx_ev := heval x₀
      simp only [eval_add, eval_pow] at hx_ev
      have hg₁0 : α * g₁.eval (β * x₀ ^ d) = 0 := by
        rw [← hTr_eq x₀, hTr0, zero_pow hs.ne']
      rw [hTr0, zero_pow hs.ne', add_zero, mul_add, hg₁0, zero_add, hg₂_eq x₀, hTr0,
        zero_pow (by omega), mul_zero, zero_pow hs'.ne', mul_zero] at hx_ev
      exact hx0 (hLt_inj x₀ hTr0 hx_ev)
    · have hge4 := four_le_support_card_relTracePoly_pow hm hr2 hr_lt hr_pow
      have hle3 : R₁.support.card ≤ 3 :=
        (card_le_card hR₁_sub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ card_le_two))
      rw [hTr_eq_R₁] at hge4
      omega

/-- **Counterexample to Proposition 4.9 when $(q - 1) \mid (s - 1)$**: over $\mathbb{F}_{3^3}$
($p = 3$, $m = 1$, $q = 3$, $s = s' = 3 > 1$, $\gcd(3, 2) = 1$), there exists
$a \in \mu_{13} \setminus \{1\}$ such that the three coefficients $2$, $a + a^2$, and
$a^{10} + a^{20}$ of `linPartF5 3 1 a` are pairwise distinct, `permPolyF5 3 1 3 a` and
`table3Row11Poly 3 1 3 1 2 1` are both permutation polynomials, and they are QM-equivalent
(via $d = 9$). -/
theorem exists_counterexample_prop49_dvd :
    ∃ a ∈ unitCircle (GaloisField 3 (3 * 1)) ((3 ^ 1) ^ 2 + 3 ^ 1 + 1),
      a ≠ 1 ∧
      (2 : GaloisField 3 (3 * 1)) ≠ a + a ^ 2 ∧
      (2 : GaloisField 3 (3 * 1)) ≠ a ^ (1 + (3 ^ 1) ^ 2) + (a ^ 2) ^ (1 + (3 ^ 1) ^ 2) ∧
      a + a ^ 2 ≠ a ^ (1 + (3 ^ 1) ^ 2) + (a ^ 2) ^ (1 + (3 ^ 1) ^ 2) ∧
      (permPolyF5 3 1 3 a).IsPermutation ∧
      (table3Row11Poly 3 1 3 1 2 1).IsPermutation ∧
      FiniteField.IsQMEquivalent (permPolyF5 3 1 3 a) (table3Row11Poly 3 1 3 1 2 1) := by
  classical
  let E := GaloisField 3 (3 * 1)
  have hchar3 : (3 : E) = 0 := CharP.cast_eq_zero E 3
  have h2_plus_1 : (2 : E) + 1 = 0 := by
    rw [show (2 : E) + 1 = (3 : E) by norm_num, hchar3]
  have hcardE : Nat.card E = 27 := by
    rw [GaloisField.card 3 (3 * 1) (by decide)]; decide
  let _ : Fintype E := Fintype.ofFinite E
  have hcardU : Fintype.card Eˣ = 26 := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card, hcardE]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord : orderOf g = 26 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcardU]
  let S : Finset E := (Finset.Icc 1 5).image (fun k : ℕ ↦ ((g ^ (2 * k) : Eˣ) : E))
  have hS_inj : Set.InjOn (fun k : ℕ ↦ ((g ^ (2 * k) : Eˣ) : E)) (Finset.Icc 1 5) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
    have hpow : g ^ (2 * i) = g ^ (2 * j) := Units.ext hij
    have hmod : 2 * i ≡ 2 * j [MOD orderOf g] := pow_eq_pow_iff_modEq.mp hpow
    rw [hord, Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    omega
  have hS_card : S.card = 5 := by
    rw [Finset.card_image_of_injOn hS_inj, Nat.card_Icc]
  let P : E[X] := X ^ 4 + X ^ 3 + 1
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have := congrArg (fun f : E[X] ↦ f.eval 0) h0; simp [P] at this
  have hP_deg : P.natDegree ≤ 4 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
      (max_le (natDegree_X_pow_le 4) ((natDegree_X_pow_le 3).trans (by decide)))) (by simp))
  have hex : ∃ a ∈ S, P.eval a ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : S.val ⊆ P.roots := fun a ha ↦ (mem_roots hP_ne).mpr (hall a ha)
    have hle := (Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hsub)).trans
      (Polynomial.card_roots' P)
    change S.card ≤ P.natDegree at hle; omega
  obtain ⟨a, haS, hPa⟩ := hex
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp haS
  rw [Finset.mem_Icc] at hk
  set a : E := ((g ^ (2 * k) : Eˣ) : E)
  have ha13 : a ^ 13 = 1 := by
    change (((g ^ (2 * k)) ^ 13 : Eˣ) : E) = 1
    rw [← pow_mul, show 2 * k * 13 = 26 * k by ring, pow_mul, ← hord, pow_orderOf_eq_one,
      one_pow, Units.val_one]
  have ha1 : a ≠ 1 := by
    intro h1
    have hpow : g ^ (2 * k) = 1 := Units.ext h1
    have hdvd : 26 ∣ 2 * k := hord ▸ orderOf_dvd_of_pow_eq_one hpow
    omega
  have ha_mem : a ∈ unitCircle E ((3 ^ 1) ^ 2 + 3 ^ 1 + 1) := by
    simpa only [mem_unitCircle, show (3 ^ 1) ^ 2 + 3 ^ 1 + 1 = 13 by decide] using ha13
  have ha0 : a ≠ 0 := ne_zero_of_mem_cubicUnitCircle ha_mem
  have ha_pow3_ne1 : a ^ 3 ≠ 1 := fun h3 ↦ ha1 <| by
    have h1 : a ^ 13 = (a ^ 3) ^ 4 * a := by ring
    rw [ha13, h3, one_pow, one_mul] at h1; exact h1.symm
  have ha_pow4_ne1 : a ^ 4 ≠ 1 := fun h4 ↦ ha1 <| by
    have h1 : a ^ 13 = (a ^ 4) ^ 3 * a := by ring
    rw [ha13, h4, one_pow, one_mul] at h1; exact h1.symm
  have hc1_ne : a + a ^ 2 + 1 ≠ 0 := fun h0 ↦ ha_pow3_ne1 <| sub_eq_zero.mp <| by
    linear_combination (a - 1) * h0
  have hdist1 : (2 : E) ≠ a + a ^ 2 := fun h ↦ hc1_ne (by linear_combination h2_plus_1 - h)
  have hdist2 : (2 : E) ≠ a ^ (1 + (3 ^ 1) ^ 2) + (a ^ 2) ^ (1 + (3 ^ 1) ^ 2) := by
    intro h
    rw [show 1 + (3 ^ 1) ^ 2 = 10 by decide] at h
    have h10 : a ^ 10 + (a ^ 10) ^ 2 + 1 = 0 := by linear_combination h2_plus_1 - h
    have ha30 : a ^ 30 = 1 := by
      have h30 : (a ^ 10) ^ 3 - 1 = 0 := by linear_combination (a ^ 10 - 1) * h10
      simpa only [← pow_mul] using sub_eq_zero.mp h30
    exact ha_pow4_ne1 <| by
      have h1 : a ^ 30 = (a ^ 13) ^ 2 * a ^ 4 := by ring
      rw [ha30, ha13, one_pow, one_mul] at h1; exact h1.symm
  have hdist3 : a + a ^ 2 ≠ a ^ (1 + (3 ^ 1) ^ 2) + (a ^ 2) ^ (1 + (3 ^ 1) ^ 2) := by
    intro h
    rw [show 1 + (3 ^ 1) ^ 2 = 10 by decide] at h
    have hfac : (a - a ^ 10) * (1 + a + a ^ 10) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hfac with hsub | hsum
    · have ha9 : a ^ 9 = 1 := mul_left_cancel₀ ha0 (by
        calc a * a ^ 9 = a ^ 10 := by ring
          _ = a := (sub_eq_zero.mp hsub).symm
          _ = a * 1 := (mul_one a).symm)
      exact ha_pow4_ne1 <| by
        have h1 : a ^ 13 = a ^ 9 * a ^ 4 := by ring
        rw [ha13, ha9, one_mul] at h1; exact h1.symm
    · apply hPa
      simp only [P, eval_add, eval_pow, eval_X, eval_one]
      have hmul : a ^ 3 * (1 + a + a ^ 10) = a ^ 4 + a ^ 3 + 1 := by
        calc a ^ 3 * (1 + a + a ^ 10) = a ^ 4 + a ^ 3 + a ^ 13 := by ring
          _ = a ^ 4 + a ^ 3 + 1 := by rw [ha13]
      rw [← hmul, hsum, mul_zero]
  have hf5_perm : (permPolyF5 3 1 3 a).IsPermutation :=
    (isPermutation_permPolyF5_iff zero_lt_one (by decide) ha_mem).mpr ⟨ha1, by decide⟩
  let c₁ : E := a + a ^ 2 + 1
  let c₀ : E := a ^ 10 + a ^ 20 + 1
  have hc₀_eq : c₀ = a ^ 7 * c₁ ^ 3 := by
    have h3 : c₁ ^ 3 = a ^ 3 + a ^ 6 + 1 := by
      dsimp only [c₁]; rw [add_pow_char, add_pow_char, ← pow_mul, one_pow]
    have hmul : a ^ 6 * c₀ = c₁ ^ 3 := by
      rw [h3]; dsimp only [c₀]
      calc a ^ 6 * (a ^ 10 + a ^ 20 + 1)
          = a ^ 13 * a ^ 3 + (a ^ 13) ^ 2 * 1 + a ^ 6 := by ring
        _ = a ^ 3 + a ^ 6 + 1 := by rw [ha13, one_pow, one_mul, one_mul]; ring
    calc c₀ = a ^ 13 * c₀ := by rw [ha13, one_mul]
      _ = a ^ 7 * (a ^ 6 * c₀) := by ring
      _ = a ^ 7 * c₁ ^ 3 := by rw [hmul]
  let β : E := a ^ 10 * c₁
  have hβ0 : β ≠ 0 := mul_ne_zero (pow_ne_zero 10 ha0) hc1_ne
  have hβ_sq : c₁ * β ^ 2 = c₀ := by
    rw [hc₀_eq]; dsimp only [β]
    calc c₁ * (a ^ 10 * c₁) ^ 2 = a ^ 13 * a ^ 7 * c₁ ^ 3 := by ring
      _ = a ^ 7 * c₁ ^ 3 := by rw [ha13, one_mul]
  have hTr3 : ∀ x : E, (relTracePoly E 3 1 (3 * 1)).eval x ^ 3 = x + x ^ 3 + x ^ 9 := fun x ↦ by
    rw [relTracePoly_three_mul E 3 zero_lt_one]
    simp only [eval_add, eval_X, eval_pow, pow_one, show (3 : ℕ) ^ 2 = 9 by decide]
    rw [add_pow_char, add_pow_char, ← pow_mul, ← pow_mul, show 9 * 3 = 3 ^ (3 * 1) by decide,
      pow_card_eq_self_galoisField (p := 3) (m := 1) zero_lt_one x]; ring
  have hf5_eval : ∀ x : E, (permPolyF5 3 1 3 a).eval x = c₁ * x ^ 3 + c₀ * x := fun x ↦ by
    rw [permPolyF5_def, eval_add, eval_pow, hTr3 x, linPartF5_def]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_ofNat, pow_one,
      show (3 : ℕ) ^ 2 = 9 by decide, show 1 + 9 = 10 by decide, show 2 * 10 = 20 by decide]
    dsimp only [c₁, c₀]; linear_combination x ^ 9 * h2_plus_1
  have hr11_eval : ∀ y : E, (table3Row11Poly 3 1 3 1 2 1).eval y = 2 * (y ^ 9 + y ^ 3) := fun y ↦ by
    rw [eval_table3Row11Poly]
    simp only [one_pow, one_mul, pow_one, show (3 : ℕ) ^ 2 = 9 by decide]
    have htr : (y ^ 9 + y ^ 3 + y) ^ 3 = y + y ^ 3 + y ^ 9 := by
      rw [add_pow_char, add_pow_char, ← pow_mul, ← pow_mul, show 9 * 3 = 3 ^ (3 * 1) by decide,
        pow_card_eq_self_galoisField (p := 3) (m := 1) zero_lt_one y]; ring
    rw [htr]; linear_combination y * h2_plus_1
  have hqm : FiniteField.IsQMEquivalent (permPolyF5 3 1 3 a) (table3Row11Poly 3 1 3 1 2 1) := by
    have hc₀0 : c₀ ≠ 0 := by rw [← hβ_sq]; exact mul_ne_zero hc1_ne (pow_ne_zero 2 hβ0)
    have h2ne0 : (2 : E) ≠ 0 := fun h ↦ one_ne_zero (by linear_combination h2_plus_1 - h)
    refine ⟨9, by decide, by rw [hcardE]; decide, by rw [hcardE]; decide,
      2 * (c₀ * β), mul_ne_zero h2ne0 (mul_ne_zero hc₀0 hβ0),
      (β⁻¹) ^ 9, pow_ne_zero 9 (inv_ne_zero hβ0), fun x ↦ ?_⟩
    rw [hr11_eval, hf5_eval]
    have h4 : (2 : E) * 2 = 1 := by linear_combination 2 * h2_plus_1 - h2_plus_1
    have hbx9 : ((β⁻¹) ^ 9 * x ^ 9) ^ 9 = (β⁻¹ * x) ^ 3 := by
      calc ((β⁻¹) ^ 9 * x ^ 9) ^ 9 = ((β⁻¹ * x) ^ (3 ^ (3 * 1))) ^ 3 := by ring
        _ = (β⁻¹ * x) ^ 3 := by
          rw [pow_card_eq_self_galoisField (p := 3) (m := 1) zero_lt_one (β⁻¹ * x)]
    have hbx3 : ((β⁻¹) ^ 9 * x ^ 9) ^ 3 = β⁻¹ * x := by
      calc ((β⁻¹) ^ 9 * x ^ 9) ^ 3 = (β⁻¹ * x) ^ (3 ^ (3 * 1)) := by ring
        _ = β⁻¹ * x := pow_card_eq_self_galoisField (p := 3) (m := 1) zero_lt_one (β⁻¹ * x)
    rw [hbx9, hbx3]
    have hinv_c₁ : c₀ * β * (β⁻¹) ^ 3 = c₁ := by rw [← hβ_sq]; field_simp [hβ0]
    calc c₁ * x ^ 3 + c₀ * x
        = (c₀ * β * (β⁻¹) ^ 3) * x ^ 3 + c₀ * (β * β⁻¹) * x := by
          rw [hinv_c₁, mul_inv_cancel₀ hβ0, mul_one c₀]
      _ = 1 * (c₀ * β * ((β⁻¹ * x) ^ 3 + β⁻¹ * x)) := by ring
      _ = 2 * (c₀ * β) * (2 * ((β⁻¹ * x) ^ 3 + β⁻¹ * x)) := by rw [← h4]; ring
  exact ⟨a, ha_mem, ha1, hdist1, hdist2, hdist3, hf5_perm,
    hqm.isPermutation_iff.mp hf5_perm, hqm⟩

end Prop49Row11

end Papers.arxiv_2407_12688
