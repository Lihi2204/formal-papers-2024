module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soniya Takshak, Giorgos Kapetanakis,
   Rajendra Kumar Sharma, "$\mathbb{F}_q$-primitive points on varieties over finite fields",
   arXiv:2410.03836 (v1), https://arxiv.org/abs/2410.03836. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03836.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

/-!
# Divisor-Totient-Möbius Identity and Square-Free Divisor Upper Bounds

This module proves the two number-theoretic divisor lemmas used in Sections 2 and 4 of Takshak,
Kapetanakis, and Sharma (`arXiv:2410.03836v1`):

1. **Lemma 2.1 (`sum_abs_moebius_div_totient_mul_totient`)**: for all positive integers
   $R, r \ge 1$,
   $$
     \sum_{d \mid R} \frac{|\mu(d_{(r)})|}{\phi(d_{(r)})} \cdot \phi(d)
       = \gcd(R, r) \cdot W(\gcd(R, R_{(r)})).
   $$
2. **Lemma 4.1 (`squarefreeDivisorCount_le_const_mul_rpow`)**: for every positive integer
   $n \ge 1$,
   $$
     W(n) \le K_{64} \, n^{1/6}, \qquad
     K_{64} = \frac{2^{18}}{\left(\prod_{p < 64 \text{ prime}} p\right)^{1/6}},
   $$
   together with the explicit rational/real upper bounds $K_{64} < 37.469$ and
   $K_{64}^2 < 1403.926$.

## Main declarations

- `Papers.«arxiv-2410.03836».sum_abs_moebius_div_totient_mul_totient`
- `Papers.«arxiv-2410.03836».smallPrimes64`
- `Papers.«arxiv-2410.03836».constK64`
- `Papers.«arxiv-2410.03836».squarefreeDivisorCount_le_const_mul_rpow`
- `Papers.«arxiv-2410.03836».constK64_lt`, `Papers.«arxiv-2410.03836».constK64_sq_lt`

## Source correspondence

`main.tex` (`arXiv:2410.03836v1`):
- Section 2, Lemma 2.1: `sum_abs_moebius_div_totient_mul_totient`.
- Section 4, Lemma 4.1 (`\label{bound on C}`): `smallPrimes64`, `constK64`,
  `squarefreeDivisorCount_le_const_mul_rpow`, `constK64_lt`, `constK64_sq_lt`.
-/

@[expose] public section

open Finset ArithmeticFunction
open scoped BigOperators

namespace Papers.arxiv_2410_03836

/-! ### 1. Lemma 2.1: Divisor-totient-Möbius identity -/

private noncomputable def lhsTerm (r d : ℕ) : ℝ :=
  (|(ArithmeticFunction.moebius (partCoprime d r) : ℝ)| /
    (Nat.totient (partCoprime d r) : ℝ)) * (Nat.totient d : ℝ)

private lemma lhsTerm_one (r : ℕ) : lhsTerm r 1 = 1 := by
  simp [lhsTerm, partCoprime_def]

private lemma lhsTerm_mul_of_coprime (r : ℕ) {a b : ℕ} (hab : Nat.Coprime a b) :
    lhsTerm r (a * b) = lhsTerm r a * lhsTerm r b := by
  unfold lhsTerm
  have hpart_cop : Nat.Coprime (partCoprime a r) (partCoprime b r) :=
    hab.coprime_dvd_left (partCoprime_dvd_left a r) |>.coprime_dvd_right (partCoprime_dvd_left b r)
  have hpart_mul : partCoprime (a * b) r = partCoprime a r * partCoprime b r := by
    rw [partCoprime_def, partCoprime_def, partCoprime_def]
    have hgcd : Nat.gcd (a * b) r = Nat.gcd a r * Nat.gcd b r := by
      rw [Nat.gcd_comm (a * b) r, Nat.gcd_comm a r, Nat.gcd_comm b r]
      exact hab.gcd_mul r
    rw [hgcd]
    exact Nat.mul_div_mul_comm (Nat.gcd_dvd_left a r) (Nat.gcd_dvd_left b r)
  rw [hpart_mul, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hpart_cop,
    Nat.totient_mul hpart_cop, Nat.totient_mul hab]
  push_cast
  rw [abs_mul]
  ring

private lemma lhsTerm_primePow {p k r : ℕ} (hp : p.Prime) (hr : 0 < r) :
    lhsTerm r (p ^ k) =
      if k ≤ r.factorization p then (Nat.totient (p ^ k) : ℝ)
      else if k = r.factorization p + 1 then (p ^ (r.factorization p) : ℝ)
      else 0 := by
  set b := r.factorization p
  have hgcd' : Nat.gcd (p ^ k) r = p ^ min k b := gcd_primePow_eq hp hr
  have hpart : partCoprime (p ^ k) r = p ^ (k - min k b) := by
    rw [partCoprime_def, hgcd', Nat.pow_div (min_le_left k b) hp.pos]
  unfold lhsTerm
  rw [hpart]
  split_ifs with hle heq
  · have hsub : k - min k b = 0 := by omega
    rw [hsub, pow_zero]
    simp
  · have hsub : k - min k b = 1 := by omega
    rw [hsub, pow_one, ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp]
    have hk_pos : 0 < k := by omega
    rw [Nat.totient_prime_pow hp hk_pos, show k - 1 = b by omega]
    have hp1 : ((p : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      linarith
    push_cast [Nat.cast_sub hp.one_lt.le]
    rw [abs_neg, abs_one, one_div]
    field_simp [hp1]
  · have hsub : 2 ≤ k - min k b := by omega
    have hnot_sq : ¬ Squarefree (p ^ (k - min k b)) := by
      rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
      omega
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sq]
    simp

private lemma sum_totient_range_prime_pow {p : ℕ} (hp : p.Prime) (b : ℕ) :
    ∑ x ∈ Finset.range (b + 1), Nat.totient (p ^ x) = p ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, ih, Nat.totient_prime_pow hp (Nat.succ_pos b), Nat.succ_sub_one]
    have hp1 : 1 ≤ p := hp.pos
    zify [hp1]
    ring

/-- For any positive integers $R, r \ge 1$,
$$\sum_{d \mid R} \frac{|\mu(d_{(r)})|}{\phi(d_{(r)})} \cdot \phi(d)
  = \gcd(R, r) \cdot W(\gcd(R, R_{(r)})).$$ -/
theorem sum_abs_moebius_div_totient_mul_totient {R r : ℕ} (hR : 0 < R) (hr : 0 < r) :
    ∑ d ∈ R.divisors,
      (|(ArithmeticFunction.moebius (partCoprime d r) : ℝ)| /
        (Nat.totient (partCoprime d r) : ℝ)) * (Nat.totient d : ℝ) =
      (Nat.gcd R r : ℝ) * (squarefreeDivisorCount (Nat.gcd R (partCoprime R r)) : ℝ) := by
  let f : ArithmeticFunction ℝ :=
    { toFun := fun n ↦ if n = 0 then 0 else lhsTerm r n
      map_zero' := by simp }
  have hf_mul : f.IsMultiplicative := by
    refine ⟨by simp [f, lhsTerm_one], fun {a b} hab ↦ ?_⟩
    rcases eq_or_ne a 0 with rfl | ha
    · simp [f]
    · rcases eq_or_ne b 0 with rfl | hb
      · simp [f]
      · dsimp [f]
        rw [ite_eq_right (fun h ↦ absurd h (mul_ne_zero ha hb)),
          ite_eq_right (fun h ↦ absurd h ha),
          ite_eq_right (fun h ↦ absurd h hb)]
        exact lhsTerm_mul_of_coprime r hab
  let g : ArithmeticFunction ℝ :=
    { toFun := fun n ↦ if n = 0 then 0 else
        (Nat.gcd n r : ℝ) * (squarefreeDivisorCount (Nat.gcd n (partCoprime n r)) : ℝ)
      map_zero' := by simp }
  have hg_mul : g.IsMultiplicative := by
    refine ⟨by simp [g], fun {a b} hab ↦ ?_⟩
    rcases eq_or_ne a 0 with rfl | ha
    · simp [g]
    · rcases eq_or_ne b 0 with rfl | hb
      · simp [g]
      · dsimp [g]
        rw [ite_eq_right (fun h ↦ absurd h (mul_ne_zero ha hb)),
          ite_eq_right (fun h ↦ absurd h ha),
          ite_eq_right (fun h ↦ absurd h hb)]
        have hgcd_ab : Nat.gcd (a * b) r = Nat.gcd a r * Nat.gcd b r := by
          rw [Nat.gcd_comm (a * b) r, Nat.gcd_comm a r, Nat.gcd_comm b r]
          exact hab.gcd_mul r
        have hpart_ab : partCoprime (a * b) r = partCoprime a r * partCoprime b r := by
          rw [partCoprime_def, partCoprime_def, partCoprime_def, hgcd_ab]
          exact Nat.mul_div_mul_comm (Nat.gcd_dvd_left a r) (Nat.gcd_dvd_left b r)
        have hpart_cop : Nat.Coprime (partCoprime a r) (partCoprime b r) :=
          (hab.coprime_dvd_left (partCoprime_dvd_left a r)).coprime_dvd_right
            (partCoprime_dvd_left b r)
        have hcop_a_pb : Nat.Coprime a (partCoprime b r) :=
          hab.coprime_dvd_right (partCoprime_dvd_left b r)
        have hcop_b_pa : Nat.Coprime b (partCoprime a r) :=
          hab.symm.coprime_dvd_right (partCoprime_dvd_left a r)
        have hgcd2 : Nat.gcd (a * b) (partCoprime (a * b) r) =
            Nat.gcd a (partCoprime a r) * Nat.gcd b (partCoprime b r) := by
          rw [hpart_ab, hpart_cop.gcd_mul (a * b),
            hcop_b_pa.gcd_mul_right_cancel a, hcop_a_pb.gcd_mul_left_cancel b]
        have hcop_gcd2 : Nat.Coprime (Nat.gcd a (partCoprime a r)) (Nat.gcd b (partCoprime b r)) :=
          (hab.coprime_dvd_left (Nat.gcd_dvd_left a _)).coprime_dvd_right (Nat.gcd_dvd_left b _)
        rw [hgcd_ab, hgcd2, squarefreeDivisorCount_mul_of_coprime hcop_gcd2]
        push_cast
        ring
  have hfz_mul : (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)).IsMultiplicative :=
    hf_mul.mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have hprime_pow : ∀ {p a : ℕ}, p.Prime → 0 < a →
      (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (p ^ a) = g (p ^ a) := by
    intro p a hp ha
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal
        (fun d e ↦ f d * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) e)),
      Nat.sum_divisors_prime_pow hp]
    have hsum_clean : ∑ x ∈ Finset.range (a + 1),
        f (p ^ x) * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) (p ^ a / p ^ x)) =
        ∑ x ∈ Finset.range (a + 1), lhsTerm r (p ^ x) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxa : x ≤ a := by have := Finset.mem_range.mp hx; omega
      have hdiv_pos : 0 < p ^ a / p ^ x :=
        Nat.div_pos (Nat.pow_dvd_pow p hxa |> Nat.le_of_dvd (pow_pos hp.pos a)) (pow_pos hp.pos x)
      simp [f, hp.ne_zero, hdiv_pos.ne']
    rw [hsum_clean]
    dsimp [g]
    rw [ite_eq_right (fun h ↦ absurd h (pow_ne_zero a hp.ne_zero))]
    obtain ⟨b, hb⟩ : ∃ b, r.factorization p = b := ⟨_, rfl⟩
    have hgcd_pa : Nat.gcd (p ^ a) r = p ^ min a b := by
      rw [← hb]; exact gcd_primePow_eq hp hr
    have hpart_pa : partCoprime (p ^ a) r = p ^ (a - min a b) := by
      rw [partCoprime_def, hgcd_pa, Nat.pow_div (min_le_left a b) hp.pos]
    have hgcd2_pa : Nat.gcd (p ^ a) (partCoprime (p ^ a) r) = p ^ (a - min a b) := by
      rw [hpart_pa]
      exact Nat.gcd_eq_right (Nat.pow_dvd_pow p (Nat.sub_le a _))
    rw [hgcd_pa, hgcd2_pa]
    by_cases hab : a ≤ b
    · have hmin : min a b = a := min_eq_left hab
      rw [hmin, Nat.sub_self, pow_zero, squarefreeDivisorCount_one, Nat.cast_one, mul_one]
      have hterm : ∀ x ∈ Finset.range (a + 1), lhsTerm r (p ^ x) = (Nat.totient (p ^ x) : ℝ) := by
        intro x hx
        have hxb : x ≤ b := by have := Finset.mem_range.mp hx; omega
        rw [lhsTerm_primePow hp hr, hb]
        simp [hxb]
      rw [Finset.sum_congr rfl hterm]
      exact_mod_cast sum_totient_range_prime_pow hp a
    · push Not at hab
      have hmin : min a b = b := min_eq_right hab.le
      rw [hmin, squarefreeDivisorCount_primePow hp (by omega)]
      have hsplit : Finset.range (a + 1) =
          Finset.range (b + 1) ∪ insert (b + 1) (Finset.Ioo (b + 1) (a + 1)) := by
        ext x
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Ioo]
        omega
      have hdisj : Disjoint (Finset.range (b + 1))
          (insert (b + 1) (Finset.Ioo (b + 1) (a + 1))) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo] at hx1 hx2
        omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert (by simp)]
      have hs1 : ∑ x ∈ Finset.range (b + 1), lhsTerm r (p ^ x) = (p ^ b : ℝ) := by
        have hterm : ∀ x ∈ Finset.range (b + 1),
            lhsTerm r (p ^ x) = (Nat.totient (p ^ x) : ℝ) := fun x hx ↦ by
          have hxb : x ≤ b := by have := Finset.mem_range.mp hx; omega
          rw [lhsTerm_primePow hp hr, hb]
          simp [hxb]
        rw [Finset.sum_congr rfl hterm]
        exact_mod_cast sum_totient_range_prime_pow hp b
      have hs2 : lhsTerm r (p ^ (b + 1)) = (p ^ b : ℝ) := by
        rw [lhsTerm_primePow hp hr, hb]
        simp
      have hs3 : ∑ x ∈ Finset.Ioo (b + 1) (a + 1), lhsTerm r (p ^ x) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hx' := Finset.mem_Ioo.mp hx
        have h1 : ¬ x ≤ b := by omega
        have h2 : ¬ x = b + 1 := by omega
        rw [lhsTerm_primePow hp hr, hb]
        simp [h1, h2]
      rw [hs1, hs2, hs3]
      push_cast
      ring
  have hall_eq : ∀ n : ℕ, (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n = g n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · rcases eq_or_ne n 1 with rfl | hn1
        · rw [hfz_mul.map_one, hg_mul.map_one]
        · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
          set k := n.factorization p
          have hk_pos : 0 < k := hp.factorization_pos_of_dvd hn0 hpn
          have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
          set m := n / p ^ k
          have hm_pos : 0 < m :=
            Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpk_dvd) (pow_pos hp.pos k)
          have hnm : n = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
          have hcop : Nat.Coprime (p ^ k) m := (Nat.coprime_ordCompl hp hn0).pow_left k
          have hm_lt : m < n := by
            rw [hnm]
            exact lt_mul_of_one_lt_left hm_pos (one_lt_pow₀ hp.one_lt hk_pos.ne')
          rw [hnm, hfz_mul.map_mul_of_coprime hcop, hg_mul.map_mul_of_coprime hcop,
            hprime_pow hp hk_pos, ih m hm_lt]
  have hR_eval := hall_eq R
  rw [ArithmeticFunction.mul_apply] at hR_eval
  have hsum_R :
      ∑ x ∈ R.divisorsAntidiagonal, f x.1 * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) x.2) =
      ∑ d ∈ R.divisors, lhsTerm r d := by
    rw [Nat.sum_divisorsAntidiagonal
      (fun d e ↦ f d * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) e))]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hquot_pos : 0 < R / d := Nat.div_pos (Nat.le_of_dvd hR (Nat.dvd_of_mem_divisors hd)) hd_pos
    simp [f, hd_pos.ne', hquot_pos.ne']
  rw [hsum_R] at hR_eval
  dsimp [g] at hR_eval
  rw [ite_eq_right (fun h ↦ absurd h hR.ne')] at hR_eval
  exact hR_eval

/-! ### 2. Lemma 4.1: Upper bound $W(n) \le K_{64} n^{1/6}$ -/

private lemma prod_primeFactors_pow_factorization {n : ℕ} (hn : 0 < n) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1; simp
    · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
      set k := n.factorization p
      have hk_pos : 0 < k := hp.factorization_pos_of_dvd hn.ne' hpn
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      set m := n / p ^ k
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hpk_dvd) (pow_pos hp.pos k)
      have hnm : n = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
      have hcop : Nat.Coprime (p ^ k) m := (Nat.coprime_ordCompl hp hn.ne').pow_left k
      have hm_lt : m < n := by
        rw [hnm]
        exact lt_mul_of_one_lt_left hm_pos (one_lt_pow₀ hp.one_lt hk_pos.ne')
      have hpf_eq : n.primeFactors = insert p m.primeFactors := by
        rw [hnm, Nat.primeFactors_mul (pow_ne_zero k hp.ne_zero) hm_pos.ne',
          Nat.primeFactors_pow p hk_pos.ne', hp.primeFactors, Finset.singleton_union]
      have hp_not_m : p ∉ m.primeFactors := by
        intro hpm
        have hpm_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hpm
        have hpk_dvd_self : p ∣ p ^ k := dvd_pow_self p hk_pos.ne'
        exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpk_dvd_self hpm_dvd)
      rw [hpf_eq, Finset.prod_insert hp_not_m]
      have hfac_m : ∀ q ∈ m.primeFactors, n.factorization q = m.factorization q := by
        intro q hq
        rw [hnm, Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm_pos.ne']
        have hqp : q ≠ p := fun h ↦ hp_not_m (h ▸ hq)
        simp [hp.factorization_pow, hqp]
      rw [Finset.prod_congr rfl fun q hq ↦ by rw [hfac_m q hq], ih m hm_lt hm_pos, ← hnm]

private lemma finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- The finite set of all primes strictly less than $2^6 = 64$. -/
def smallPrimes64 : Finset ℕ := (Finset.range 64).filter Nat.Prime

lemma smallPrimes64_def : smallPrimes64 = (Finset.range 64).filter Nat.Prime := rfl

lemma mem_smallPrimes64 {p : ℕ} : p ∈ smallPrimes64 ↔ p < 64 ∧ p.Prime := by
  unfold smallPrimes64
  simp

/-- The constant $K_{64} = 2^{|\{p < 64\}|} / (\prod_{p < 64} p)^{1/6}$ appearing in the
sixth-root upper bound for $W(n)$. -/
noncomputable def constK64 : ℝ :=
  (2 : ℝ) ^ smallPrimes64.card / ((∏ p ∈ smallPrimes64, (p : ℝ)) ^ ((1 : ℝ) / 6))

lemma constK64_def :
    constK64 =
      (2 : ℝ) ^ smallPrimes64.card / ((∏ p ∈ smallPrimes64, (p : ℝ)) ^ ((1 : ℝ) / 6)) := rfl

/-- For every positive integer $n \ge 1$, $W(n) \le K_{64} n^{1/6}$. -/
theorem squarefreeDivisorCount_le_const_mul_rpow {n : ℕ} (hn : 0 < n) :
    (squarefreeDivisorCount n : ℝ) ≤ constK64 * (n : ℝ) ^ ((1 : ℝ) / 6) := by
  have hsmall_pos : 0 < ∏ p ∈ smallPrimes64, (p : ℝ) :=
    Finset.prod_pos fun p hp ↦ Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos
  have h64_sixth : (2 : ℝ) ≤ (64 : ℝ) ^ ((1 : ℝ) / 6) := by
    rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hn_prod : (∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p : ℝ)) = (n : ℝ) := by
    have hnat : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
      prod_primeFactors_pow_factorization hn
    have hcast : ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℝ) = (n : ℝ) :=
      congrArg Nat.cast hnat
    rw [Nat.cast_prod] at hcast
    simpa [Real.rpow_natCast] using hcast
  have hrpow_prod : (n : ℝ) ^ ((1 : ℝ) / 6) =
      ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p : ℝ)) ^ ((1 : ℝ) / 6) := by
    rw [← hn_prod, finset_prod_rpow_nonneg _ _ (fun p _ ↦ by positivity)]
  have hW_prod : (squarefreeDivisorCount n : ℝ) = ∏ _p ∈ n.primeFactors, (2 : ℝ) := by
    simp [squarefreeDivisorCount]
  have hge64 : ∀ p ∈ n.primeFactors \ smallPrimes64,
      (2 : ℝ) ≤ ((p : ℝ) ^ (n.factorization p : ℝ)) ^ ((1 : ℝ) / 6) := by
    intro p hp
    obtain ⟨hpn, hpnot⟩ := Finset.mem_sdiff.mp hp
    have hp_prime := Nat.prime_of_mem_primeFactors hpn
    have h64_le : 64 ≤ p := by
      by_contra hlt
      exact hpnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp_prime⟩)
    have hfac_pos : 1 ≤ n.factorization p :=
      Nat.succ_le_of_lt (hp_prime.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hpn))
    have hp_le : (64 : ℝ) ≤ (p : ℝ) ^ (n.factorization p : ℝ) := by
      calc (64 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h64_le
        _ = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (p : ℝ) ^ (n.factorization p : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp_prime.one_lt.le)
            (by exact_mod_cast hfac_pos)
    exact h64_sixth.trans (Real.rpow_le_rpow (by norm_num) hp_le (by norm_num))
  have hle_small : ∀ p ∈ n.primeFactors ∩ smallPrimes64,
      (p : ℝ) ^ ((1 : ℝ) / 6) ≤ ((p : ℝ) ^ (n.factorization p : ℝ)) ^ ((1 : ℝ) / 6) := by
    intro p hp
    have hpn := (Finset.mem_inter.mp hp).1
    have hp_prime := Nat.prime_of_mem_primeFactors hpn
    have hfac_pos : 1 ≤ n.factorization p :=
      Nat.succ_le_of_lt (hp_prime.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hpn))
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (p : ℝ) ^ (n.factorization p : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp_prime.one_lt.le)
          (by exact_mod_cast hfac_pos)
  have hrest_small : ∀ p ∈ smallPrimes64 \ n.primeFactors,
      (p : ℝ) ^ ((1 : ℝ) / 6) ≤ (2 : ℝ) := by
    intro p hp
    obtain ⟨hps, _⟩ := Finset.mem_sdiff.mp hp
    have hp64 : p < 64 := Finset.mem_range.mp (Finset.mem_filter.mp hps).1
    have hp_le : (p : ℝ) ≤ 64 := by exact_mod_cast hp64.le
    calc (p : ℝ) ^ ((1 : ℝ) / 6) ≤ (64 : ℝ) ^ ((1 : ℝ) / 6) :=
          Real.rpow_le_rpow (by positivity) hp_le (by norm_num)
      _ = 2 := by
          rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
  have hsmall_rpow : (∏ p ∈ smallPrimes64, (p : ℝ)) ^ ((1 : ℝ) / 6) =
      ∏ p ∈ smallPrimes64, (p : ℝ) ^ ((1 : ℝ) / 6) :=
    finset_prod_rpow_nonneg _ _ (fun p _ ↦ by positivity) _
  have hsplit_prod : ∀ (A B : Finset ℕ) (g : ℕ → ℝ),
      ∏ p ∈ A, g p = (∏ p ∈ A \ B, g p) * (∏ p ∈ A ∩ B, g p) := fun A B g ↦ by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  rw [constK64, div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hsmall_pos _)]
  rw [hW_prod, hrpow_prod, hsmall_rpow]
  rw [hsplit_prod n.primeFactors smallPrimes64 (fun _ ↦ (2 : ℝ)),
    hsplit_prod n.primeFactors smallPrimes64
      (fun p ↦ ((p : ℝ) ^ (n.factorization p : ℝ)) ^ ((1 : ℝ) / 6)),
    hsplit_prod smallPrimes64 n.primeFactors (fun p ↦ (p : ℝ) ^ ((1 : ℝ) / 6)),
    Finset.inter_comm smallPrimes64 n.primeFactors]
  have ha : (∏ _p ∈ n.primeFactors \ smallPrimes64, (2 : ℝ)) ≤
      ∏ p ∈ n.primeFactors \ smallPrimes64,
        ((p : ℝ) ^ (n.factorization p : ℝ)) ^ ((1 : ℝ) / 6) :=
    prod_le_prod_nonneg _ _ _ (fun _ _ ↦ by positivity) hge64
  have hb : (∏ p ∈ n.primeFactors ∩ smallPrimes64, (p : ℝ) ^ ((1 : ℝ) / 6)) ≤
      ∏ p ∈ n.primeFactors ∩ smallPrimes64,
        ((p : ℝ) ^ (n.factorization p : ℝ)) ^ ((1 : ℝ) / 6) :=
    prod_le_prod_nonneg _ _ _ (fun _ _ ↦ by positivity) hle_small
  have hc : (∏ p ∈ smallPrimes64 \ n.primeFactors, (p : ℝ) ^ ((1 : ℝ) / 6)) ≤
      ∏ _p ∈ smallPrimes64 \ n.primeFactors, (2 : ℝ) :=
    prod_le_prod_nonneg _ _ _ (fun _ _ ↦ by positivity) hrest_small
  have h1 : (∏ _p ∈ n.primeFactors \ smallPrimes64, (2 : ℝ)) *
      (∏ _p ∈ n.primeFactors ∩ smallPrimes64, (2 : ℝ)) *
      ((∏ p ∈ smallPrimes64 \ n.primeFactors, (p : ℝ) ^ ((1 : ℝ) / 6)) *
        (∏ p ∈ n.primeFactors ∩ smallPrimes64, (p : ℝ) ^ ((1 : ℝ) / 6))) ≤
      ((∏ _p ∈ smallPrimes64 \ n.primeFactors, (2 : ℝ)) *
        (∏ _p ∈ n.primeFactors ∩ smallPrimes64, (2 : ℝ))) *
      ((∏ p ∈ n.primeFactors \ smallPrimes64,
          ((p : ℝ) ^ (n.factorization p : ℝ)) ^ ((1 : ℝ) / 6)) *
        (∏ p ∈ n.primeFactors ∩ smallPrimes64,
          ((p : ℝ) ^ (n.factorization p : ℝ)) ^ ((1 : ℝ) / 6))) := by
    calc _ = ((∏ _p ∈ n.primeFactors \ smallPrimes64, (2 : ℝ)) *
              (∏ p ∈ n.primeFactors ∩ smallPrimes64, (p : ℝ) ^ ((1 : ℝ) / 6)) *
              (∏ p ∈ smallPrimes64 \ n.primeFactors, (p : ℝ) ^ ((1 : ℝ) / 6))) *
              (∏ _p ∈ n.primeFactors ∩ smallPrimes64, (2 : ℝ)) := by ring
      _ ≤ ((∏ p ∈ n.primeFactors \ smallPrimes64,
                ((p : ℝ) ^ (n.factorization p : ℝ)) ^ ((1 : ℝ) / 6)) *
              (∏ p ∈ n.primeFactors ∩ smallPrimes64,
                ((p : ℝ) ^ (n.factorization p : ℝ)) ^ ((1 : ℝ) / 6)) *
              (∏ _p ∈ smallPrimes64 \ n.primeFactors, (2 : ℝ))) *
              (∏ _p ∈ n.primeFactors ∩ smallPrimes64, (2 : ℝ)) := by
            gcongr
      _ = _ := by ring
  simpa [Finset.prod_const, ← pow_add, Finset.inter_comm n.primeFactors smallPrimes64,
    Finset.card_sdiff_add_card_inter smallPrimes64 n.primeFactors] using h1

/-- Numerical upper bound $K_{64} < 37.469$. -/
theorem constK64_lt : constK64 < 37.469 := by
  have hcard : smallPrimes64.card = 18 := by decide
  have hprod : ∏ p ∈ smallPrimes64, p = 117288381359406970983270 := by decide
  have hprod_real : ∏ p ∈ smallPrimes64, (p : ℝ) = (117288381359406970983270 : ℝ) := by
    rw [← Nat.cast_prod, hprod]
    norm_num
  rw [constK64, hcard, hprod_real, div_lt_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
  have h6 : ((2 : ℝ) ^ 18) ^ (6 : ℕ) <
      (37.469 * (117288381359406970983270 : ℝ) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) := by
    rw [mul_pow, ← Real.rpow_natCast ((117288381359406970983270 : ℝ) ^ ((1 : ℝ) / 6)) 6,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 6 (by positivity) h6

/-- Numerical upper bound $K_{64}^2 < 1403.926$. -/
theorem constK64_sq_lt : constK64 ^ 2 < 1403.926 := by
  have hpos : 0 ≤ constK64 := by
    unfold constK64
    exact div_nonneg (by positivity)
      (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) _)
  calc constK64 ^ 2 < 37.469 ^ 2 := pow_lt_pow_left₀ constK64_lt hpos (by decide)
    _ < 1403.926 := by norm_num

end Papers.arxiv_2410_03836
