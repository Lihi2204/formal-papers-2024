module

/- Source paper provenance (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yasuo Ohno and Mika Sakata, "On congruence properties of poly-Bernoulli numbers with negative
upper-indices", arXiv:2409.18404 (v1), https://arxiv.org/abs/2409.18404v1. Dedicated to the public
domain under CC0 1.0 Universal (https://creativecommons.org/publicdomain/zero/1.0/), provided
without warranties (see Section 4(b) of
https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See Papers/arxiv_2409_18404/README.md. -/

public import Papers.arxiv_2409_18404.Periodicity

import PaperLib.Combinatorics.Enumerative.Twelvefold

/-!
# Congruences and Period-Sum Vanishing for Negative-Order Poly-Bernoulli Numbers

This module formalizes the prime congruences, classical Bernoulli vanishing congruence, and
Euler-totient period-sum divisibility properties for negative-order poly-Bernoulli numbers,
companion poly-Bernoulli numbers, and lonesum matrix counts established in Section 3 of Yasuo Ohno
and Mika Sakata, *On congruence properties of poly-Bernoulli numbers with negative upper-indices*
(`arXiv:2409.18404v1`).

## Main declarations

- `Papers.arxiv_2409_18404.negPolyBernoulli_prime_sub_one_modEq`: for any odd prime $p$ and
  $k \in \mathbb{N}$, $B_{p-1}^{(-k)} \equiv 1 \pmod{p}$ if $k = 0$ or
  $k \not\equiv 0 \pmod{p - 1}$, and $B_{p-1}^{(-k)} \equiv 2 \pmod{p}$ otherwise.
- `Papers.arxiv_2409_18404.negPolyBernoulliC_succ_prime_sub_two_modEq`: for any odd prime $p$ and
  $k \in \mathbb{N}$, $C_{p-2}^{(-k-1)} \equiv 1 \pmod{p}$ if $k \equiv 0 \pmod{p - 1}$ and
  $0 \pmod{p}$ otherwise.
- `Papers.arxiv_2409_18404.negPolyBernoulliC_succ_prime_sub_one_modEq`: for any odd prime $p$ and
  $k \in \mathbb{N}$, $C_{p-1}^{(-k-1)} \equiv 1 \pmod{p}$.
- `Papers.arxiv_2409_18404.negPolyBernoulli_modEq_two_of_modEq_zero_or_one`: for any odd prime $p$
  and positive integers $k, n$ with $k \equiv n \equiv 0 \pmod{p - 1}$ or
  $k \equiv n \equiv 1 \pmod{p - 1}$, $B_n^{(-k)} \equiv 2 \pmod{p}$.
- `Papers.arxiv_2409_18404.negPolyBernoulli_prime_sub_three_modEq_zero`: for any prime $p \ge 7$,
  $B_{p-3}^{(-p+3)} \equiv 0 \pmod{p}$.
- `Papers.arxiv_2409_18404.sum_totient_prime_pow_negPolyBernoulli_eq`,
  `Papers.arxiv_2409_18404.sum_totient_prime_pow_negPolyBernoulli_modEq_zero`,
  `Papers.arxiv_2409_18404.sum_totient_prime_pow_negPolyBernoulli_left_modEq_zero`: prime-power
  period-sum duality and vanishing modulo $p^N$.
- `Papers.arxiv_2409_18404.sum_totient_negPolyBernoulli_modEq_zero`,
  `Papers.arxiv_2409_18404.sum_totient_negPolyBernoulli_left_modEq_zero`,
  `Papers.arxiv_2409_18404.sum_totient_negPolyBernoulli_modEq_zero_sup`,
  `Papers.arxiv_2409_18404.sum_totient_negPolyBernoulli_left_modEq_zero_sup`: composite-modulus
  period-sum vanishing modulo $M$ over $\varphi(M)$ consecutive indices in prime-divisor and
  `Finset.sup` forms.
- `Papers.arxiv_2409_18404.sum_totient_lonesumCount_eq`,
  `Papers.arxiv_2409_18404.sum_totient_lonesumCount_modEq_zero`,
  `Papers.arxiv_2409_18404.sum_totient_lonesumCount_left_modEq_zero`,
  `Papers.arxiv_2409_18404.sum_totient_lonesumCount_modEq_zero_sup`,
  `Papers.arxiv_2409_18404.sum_totient_lonesumCount_left_modEq_zero_sup`: composite-modulus
  period-sum symmetry and vanishing modulo $M$ for lonesum matrix counts $L(k, n)$ in prime-divisor
  and `Finset.sup` forms.
- `Papers.arxiv_2409_18404.negPolyBernoulli_four_four_modEq_seven`,
  `Papers.arxiv_2409_18404.sum_totient_lonesumCount_two_twelve_modEq_zero`: concrete
  intended-domain instantiations at $p = 7$ and $M = 12$.

## Source correspondence

`main.tex` (`arXiv:2409.18404v1`, Section 3):

- `\label{yosou2}` (`main.tex:238–247`):
  `Papers.arxiv_2409_18404.negPolyBernoulli_prime_sub_one_modEq`.
- `\label{yosou2''}` (`main.tex:278–287`):
  `Papers.arxiv_2409_18404.negPolyBernoulliC_succ_prime_sub_two_modEq`.
- `\label{yosou2'}` (`main.tex:311–316`):
  `Papers.arxiv_2409_18404.negPolyBernoulliC_succ_prime_sub_one_modEq`.
- `\label{yosou3}` (`main.tex:339–345`):
  `Papers.arxiv_2409_18404.negPolyBernoulli_modEq_two_of_modEq_zero_or_one`.
- `\label{yosou3'}` (`main.tex:359–364`):
  `Papers.arxiv_2409_18404.negPolyBernoulli_prime_sub_three_modEq_zero`,
  `Papers.arxiv_2409_18404.negPolyBernoulli_four_four_modEq_seven`.
- `\label{yosou4}` (`main.tex:379–386`, generalized to all $N \in \mathbb{N}$):
  `Papers.arxiv_2409_18404.sum_totient_prime_pow_negPolyBernoulli_eq`,
  `Papers.arxiv_2409_18404.sum_totient_prime_pow_negPolyBernoulli_modEq_zero`,
  `Papers.arxiv_2409_18404.sum_totient_prime_pow_negPolyBernoulli_left_modEq_zero`.
- `\label{cor3.7}` (`main.tex:407–415`):
  `Papers.arxiv_2409_18404.sum_totient_negPolyBernoulli_modEq_zero`,
  `Papers.arxiv_2409_18404.sum_totient_negPolyBernoulli_left_modEq_zero`,
  `Papers.arxiv_2409_18404.sum_totient_negPolyBernoulli_modEq_zero_sup`,
  `Papers.arxiv_2409_18404.sum_totient_negPolyBernoulli_left_modEq_zero_sup`.
- Unlabelled Section 3 lonesum theorem (`main.tex:429–434`):
  `Papers.arxiv_2409_18404.sum_totient_lonesumCount_eq`,
  `Papers.arxiv_2409_18404.sum_totient_lonesumCount_modEq_zero`,
  `Papers.arxiv_2409_18404.sum_totient_lonesumCount_left_modEq_zero`,
  `Papers.arxiv_2409_18404.sum_totient_lonesumCount_modEq_zero_sup`,
  `Papers.arxiv_2409_18404.sum_totient_lonesumCount_left_modEq_zero_sup`,
  `Papers.arxiv_2409_18404.sum_totient_lonesumCount_two_twelve_modEq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open Bernoulli Finset Matrix

namespace Papers.arxiv_2409_18404

/-! ### Prime power-sum, Stirling, and periodicity helpers -/

private lemma sum_Ico_pow_zmod_prime {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∑ a ∈ Finset.Ico 1 p, (a : ZMod p) ^ k) = if (p - 1) ∣ k then -1 else 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have ha_ne : ∀ a ∈ Finset.Ico 1 p, (a : ZMod p) ≠ 0 := fun a ha ↦ by
    rw [Finset.mem_Ico] at ha
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) ha.2
  have hbij : (∑ a ∈ Finset.Ico 1 p, (a : ZMod p) ^ k) =
      ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ k := by
    refine Finset.sum_bij (fun a ha ↦ Units.mk0 (a : ZMod p) (ha_ne a ha))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_)
      (fun u _ ↦ ?_)
      (fun a ha ↦ by simp)
    · have hcast : (a₁ : ZMod p) = (a₂ : ZMod p) := congrArg Units.val heq
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt (Finset.mem_Ico.mp ha₁).2,
        ZMod.val_natCast_of_lt (Finset.mem_Ico.mp ha₂).2] at hval
    · refine ⟨(u : ZMod p).val, Finset.mem_Ico.mpr ⟨?_, ZMod.val_lt (u : ZMod p)⟩, ?_⟩
      · exact Nat.pos_of_ne_zero ((ZMod.val_ne_zero (u : ZMod p)).mpr (Units.ne_zero u))
      · ext
        simp
  rw [hbij, FiniteField.sum_pow_units (ZMod p) k, ZMod.card p]

private lemma neg_one_pow_mul_factorial_mul_stirlingSecond_zmod {p r : ℕ}
    (hp : p.Prime) (hr1 : 1 ≤ r) (hrp : r ≤ p - 1) :
    (-1 : ZMod p) ^ r * (r.factorial : ZMod p) *
      (Nat.stirlingSecond (p - 1) r : ZMod p) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hst := congrArg (Int.cast (R := ZMod p))
    (Nat.factorial_mul_stirlingSecond_eq_alternating_sum (p - 1) r)
  push_cast at hst
  have hmul : (-1 : ZMod p) ^ r * (r.factorial : ZMod p) *
      (Nat.stirlingSecond (p - 1) r : ZMod p) =
      ∑ j ∈ Finset.range (r + 1),
        (-1 : ZMod p) ^ j * (r.choose j : ZMod p) * (j : ZMod p) ^ (p - 1) := by
    rw [mul_assoc, hst, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsign : (-1 : ZMod p) ^ r * (-1 : ZMod p) ^ (r - j) = (-1 : ZMod p) ^ j := by
      have hexp : r + (r - j) = 2 * (r - j) + j := by omega
      rw [← pow_add, hexp, pow_add, pow_mul]
      simp
    rw [← mul_assoc, ← mul_assoc, hsign]
  rw [hmul, Finset.sum_range_succ' _ r]
  have hp1_ne : p - 1 ≠ 0 := by have := hp.two_le; omega
  rw [Nat.cast_zero, zero_pow hp1_ne, mul_zero, add_zero]
  have hflt : ∀ k ∈ Finset.range r,
      (-1 : ZMod p) ^ (k + 1) * (r.choose (k + 1) : ZMod p) *
        ((k + 1 : ℕ) : ZMod p) ^ (p - 1) =
      (-1 : ZMod p) ^ (k + 1) * (r.choose (k + 1) : ZMod p) := fun k hk ↦ by
    have hk_lt : k + 1 < p := by rw [Finset.mem_range] at hk; omega
    have hne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) hk_lt
    rw [ZMod.pow_card_sub_one_eq_one hne, mul_one]
  rw [Finset.sum_congr rfl hflt]
  have hbinom : ((-1 : ZMod p) + 1) ^ r =
      (∑ k ∈ Finset.range r, (-1 : ZMod p) ^ (k + 1) * (r.choose (k + 1) : ZMod p)) + 1 := by
    rw [add_pow, Finset.sum_range_succ' _ r]
    simp
  have hzero : ((-1 : ZMod p) + 1) ^ r = 0 := by
    rw [neg_add_cancel, zero_pow (by omega : r ≠ 0)]
  linear_combination hzero - hbinom

private lemma negPolyBernoulli_modEq_prime {p : ℕ} (hp : p.Prime) (k : ℕ) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n ≡ m [MOD p - 1]) :
    negPolyBernoulli k n ≡ negPolyBernoulli k m [ZMOD (p : ℤ)] := by
  have hnm' : n ≡ m [MOD Nat.totient (p ^ 1)] := by rwa [pow_one, Nat.totient_prime hp]
  simpa using negPolyBernoulli_modEq_of_modEq_totient_prime_pow hp k hn hm hnm'

/-! ### Prime congruences for negative-order poly-Bernoulli numbers -/

/-- For any odd prime $p$ and any $k \in \mathbb{N}$, the negative-order poly-Bernoulli number
$B_{p-1}^{(-k)}$ satisfies $B_{p-1}^{(-k)} \equiv 1 \pmod{p}$ when $k = 0$ or
$k \not\equiv 0 \pmod{p - 1}$, and $B_{p-1}^{(-k)} \equiv 2 \pmod{p}$ when $k \neq 0$ and
$k \equiv 0 \pmod{p - 1}$. -/
theorem negPolyBernoulli_prime_sub_one_modEq {p : ℕ}
    (hp : p.Prime) (hodd : Odd p) (k : ℕ) :
    negPolyBernoulli k (p - 1) ≡
      (if k = 0 ∨ ¬ k ≡ 0 [MOD p - 1] then 1 else 2) [ZMOD (p : ℤ)] := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [negPolyBernoulli_zero_left]
  have hp3 : 3 ≤ p := by obtain ⟨c, rfl⟩ := hodd; have := hp.two_le; omega
  have hsign : ∀ m ≤ p - 1, (-1 : ℤ) ^ (p - 1 - m) = (-1 : ℤ) ^ m := fun m hm ↦ by
    obtain ⟨c, rfl⟩ := hodd
    have h1 : 2 * c - m + m = 2 * c := by omega
    have hmul : (-1 : ℤ) ^ (2 * c - m) * (-1 : ℤ) ^ m = 1 := by
      rw [← pow_add, h1, pow_mul]; norm_num
    have hsq : (-1 : ℤ) ^ m * (-1 : ℤ) ^ m = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc
      (-1 : ℤ) ^ (2 * c + 1 - 1 - m) = (-1 : ℤ) ^ (2 * c - m) * 1 := by simp
      _ = (-1 : ℤ) ^ (2 * c - m) * ((-1 : ℤ) ^ m * (-1 : ℤ) ^ m) := by rw [hsq]
      _ = ((-1 : ℤ) ^ (2 * c - m) * (-1 : ℤ) ^ m) * (-1 : ℤ) ^ m := by ring
      _ = (-1 : ℤ) ^ m := by rw [hmul, one_mul]
  rw [← ZMod.intCast_eq_intCast_iff, negPolyBernoulli_def]
  have hsum_sign : (∑ m ∈ Finset.range (p - 1 + 1),
        (-1 : ℤ) ^ (p - 1 - m) * (m.factorial : ℤ) *
          (Nat.stirlingSecond (p - 1) m : ℤ) * (m + 1 : ℤ) ^ k) =
      ∑ m ∈ Finset.range (p - 1 + 1),
        (-1 : ℤ) ^ m * (m.factorial : ℤ) *
          (Nat.stirlingSecond (p - 1) m : ℤ) * (m + 1 : ℤ) ^ k :=
    Finset.sum_congr rfl fun m hm ↦ by
      rw [hsign m (by rw [Finset.mem_range] at hm; omega)]
  rw [hsum_sign]
  push_cast
  rw [Finset.sum_range_succ _ (p - 1)]
  have hlast : (-1 : ZMod p) ^ (p - 1) * ((p - 1).factorial : ZMod p) *
      (Nat.stirlingSecond (p - 1) (p - 1) : ZMod p) * (((p - 1 : ℕ) : ZMod p) + 1) ^ k = 0 := by
    have hp_cast : (((p - 1 : ℕ) : ZMod p) + 1) = 0 := by
      rw [← Nat.cast_add_one, show p - 1 + 1 = p by omega, ZMod.natCast_self]
    rw [hp_cast, zero_pow hk0, mul_zero]
  rw [hlast, add_zero]
  have hrange : Finset.range (p - 1) = Finset.range (p - 2 + 1) :=
    congrArg Finset.range (by omega)
  rw [hrange, Finset.sum_range_succ' _ (p - 2)]
  have hfirst : (-1 : ZMod p) ^ 0 * ((0 : ℕ).factorial : ZMod p) *
      (Nat.stirlingSecond (p - 1) 0 : ZMod p) * (((0 : ℕ) : ZMod p) + 1) ^ k = 0 := by
    have hst0 : Nat.stirlingSecond (p - 1) 0 = 0 := by
      rw [show p - 1 = (p - 2) + 1 by omega, Nat.stirlingSecond_succ_zero]
    rw [hst0, Nat.cast_zero, mul_zero, zero_mul]
  rw [hfirst, add_zero]
  have hmid : (∑ m ∈ Finset.range (p - 2),
        (-1 : ZMod p) ^ (m + 1) * ((m + 1).factorial : ZMod p) *
          (Nat.stirlingSecond (p - 1) (m + 1) : ZMod p) * (((m + 1 : ℕ) : ZMod p) + 1) ^ k) =
      -∑ a ∈ Finset.Ico 2 p, (a : ZMod p) ^ k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun m _ ↦ m + 2)
      (fun m hm ↦ by rw [Finset.mem_range] at hm; rw [Finset.mem_Ico]; omega)
      (fun m₁ _ m₂ _ heq ↦ by omega)
      (fun a ha ↦ ⟨a - 2, by rw [Finset.mem_Ico] at ha; rw [Finset.mem_range]; omega,
        by rw [Finset.mem_Ico] at ha; omega⟩)
      (fun m hm ↦ ?_)
    rw [Finset.mem_range] at hm
    rw [neg_one_pow_mul_factorial_mul_stirlingSecond_zmod hp (by omega) (by omega)]
    push_cast
    ring
  rw [hmid]
  have hIco : (∑ a ∈ Finset.Ico 1 p, (a : ZMod p) ^ k) =
      1 + ∑ a ∈ Finset.Ico 2 p, (a : ZMod p) ^ k := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < p), Nat.cast_one, one_pow]
  have hsub_sum : -(∑ a ∈ Finset.Ico 2 p, (a : ZMod p) ^ k) =
      1 - ∑ a ∈ Finset.Ico 1 p, (a : ZMod p) ^ k := by
    rw [hIco]
    ring
  rw [hsub_sum, sum_Ico_pow_zmod_prime hp k]
  by_cases hmod : k ≡ 0 [MOD p - 1]
  · have hdvd : (p - 1) ∣ k := Nat.modEq_zero_iff_dvd.mp hmod
    simp only [hk0, hmod, hdvd, not_true_eq_false, or_self, ↓reduceIte]
    ring
  · have hdvd : ¬ (p - 1) ∣ k := mt Nat.modEq_zero_iff_dvd.mpr hmod
    simp [hk0, hmod, hdvd]

/-- For any odd prime $p$ and any $k \in \mathbb{N}$, the companion poly-Bernoulli number
$C_{p-2}^{(-k-1)}$ satisfies $C_{p-2}^{(-k-1)} \equiv 1 \pmod{p}$ if $k \equiv 0 \pmod{p - 1}$,
and $C_{p-2}^{(-k-1)} \equiv 0 \pmod{p}$ otherwise. -/
theorem negPolyBernoulliC_succ_prime_sub_two_modEq {p : ℕ}
    (hp : p.Prime) (hodd : Odd p) (k : ℕ) :
    negPolyBernoulliC (k + 1) (p - 2) ≡
      (if k ≡ 0 [MOD p - 1] then 1 else 0) [ZMOD (p : ℤ)] := by
  have hp3 : 3 ≤ p := by obtain ⟨c, rfl⟩ := hodd; have := hp.two_le; omega
  have hsign : ∀ m ≤ p - 2, (-1 : ℤ) ^ (p - 2 - m) = (-1 : ℤ) ^ (m + 1) := fun m hm ↦ by
    obtain ⟨c, rfl⟩ := hodd
    have h1 : (2 * c + 1 - 2 - m) + (m + 1) = 2 * c := by omega
    have hmul : (-1 : ℤ) ^ (2 * c + 1 - 2 - m) * (-1 : ℤ) ^ (m + 1) = 1 := by
      rw [← pow_add, h1, pow_mul]; norm_num
    have hsq : (-1 : ℤ) ^ (m + 1) * (-1 : ℤ) ^ (m + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc
      (-1 : ℤ) ^ (2 * c + 1 - 2 - m) = (-1 : ℤ) ^ (2 * c + 1 - 2 - m) * 1 := by simp
      _ = (-1 : ℤ) ^ (2 * c + 1 - 2 - m) * ((-1 : ℤ) ^ (m + 1) * (-1 : ℤ) ^ (m + 1)) := by
        rw [hsq]
      _ = ((-1 : ℤ) ^ (2 * c + 1 - 2 - m) * (-1 : ℤ) ^ (m + 1)) * (-1 : ℤ) ^ (m + 1) := by ring
      _ = (-1 : ℤ) ^ (m + 1) := by rw [hmul, one_mul]
  rw [← ZMod.intCast_eq_intCast_iff, negPolyBernoulliC_def]
  have hp2 : p - 2 + 1 = p - 1 := by omega
  rw [hp2]
  have hrew : (∑ m ∈ Finset.range (p - 1),
        (-1 : ℤ) ^ (p - 2 - m) * (m.factorial : ℤ) *
          (Nat.stirlingSecond (p - 1) (m + 1) : ℤ) * (m + 1 : ℤ) ^ (k + 1)) =
      ∑ m ∈ Finset.range (p - 1),
        (-1 : ℤ) ^ (m + 1) * ((m + 1).factorial : ℤ) *
          (Nat.stirlingSecond (p - 1) (m + 1) : ℤ) * (m + 1 : ℤ) ^ k :=
    Finset.sum_congr rfl fun m hm ↦ by
      rw [hsign m (by rw [Finset.mem_range] at hm; omega), Nat.factorial_succ, _root_.pow_succ']
      push_cast
      ring
  rw [hrew]
  push_cast
  have hbij : (∑ m ∈ Finset.range (p - 1),
        (-1 : ZMod p) ^ (m + 1) * ((m + 1).factorial : ZMod p) *
          (Nat.stirlingSecond (p - 1) (m + 1) : ZMod p) * ((m : ZMod p) + 1) ^ k) =
      -∑ a ∈ Finset.Ico 1 p, (a : ZMod p) ^ k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun m _ ↦ m + 1)
      (fun m hm ↦ by rw [Finset.mem_range] at hm; rw [Finset.mem_Ico]; omega)
      (fun m₁ _ m₂ _ heq ↦ by omega)
      (fun a ha ↦ ⟨a - 1, by rw [Finset.mem_Ico] at ha; rw [Finset.mem_range]; omega,
        by rw [Finset.mem_Ico] at ha; omega⟩)
      (fun m hm ↦ ?_)
    rw [Finset.mem_range] at hm
    rw [neg_one_pow_mul_factorial_mul_stirlingSecond_zmod hp (by omega) (by omega)]
    push_cast
    ring
  rw [hbij, sum_Ico_pow_zmod_prime hp k]
  by_cases hmod : k ≡ 0 [MOD p - 1]
  · have hdvd : (p - 1) ∣ k := Nat.modEq_zero_iff_dvd.mp hmod
    simp [hmod, hdvd]
  · have hdvd : ¬ (p - 1) ∣ k := mt Nat.modEq_zero_iff_dvd.mpr hmod
    simp [hmod, hdvd]

/-- For any odd prime $p$ and any $k \in \mathbb{N}$, the companion poly-Bernoulli number
$C_{p-1}^{(-k-1)}$ satisfies $C_{p-1}^{(-k-1)} \equiv 1 \pmod{p}$. -/
theorem negPolyBernoulliC_succ_prime_sub_one_modEq {p : ℕ}
    (hp : p.Prime) (hodd : Odd p) (k : ℕ) :
    negPolyBernoulliC (k + 1) (p - 1) ≡ 1 [ZMOD (p : ℤ)] := by
  have hp2 : p - 2 + 1 = p - 1 := by have := hp.two_le; omega
  have hrec := negPolyBernoulli_succ_eq_add_negPolyBernoulliC (k + 1) (p - 2)
  rw [hp2] at hrec
  have hsub : negPolyBernoulliC (k + 1) (p - 1) =
      negPolyBernoulli (k + 1) (p - 1) - negPolyBernoulliC (k + 2) (p - 2) := by
    linarith
  rw [hsub]
  have hB := negPolyBernoulli_prime_sub_one_modEq hp hodd (k + 1)
  have hC := negPolyBernoulliC_succ_prime_sub_two_modEq hp hodd (k + 1)
  have hrhs : (if k + 1 = 0 ∨ ¬ k + 1 ≡ 0 [MOD p - 1] then (1 : ℤ) else 2) -
      (if k + 1 ≡ 0 [MOD p - 1] then 1 else 0) = 1 := by
    by_cases hmod : k + 1 ≡ 0 [MOD p - 1] <;> simp [hmod]
  simpa only [hrhs] using hB.sub hC

/-- For any odd prime $p$ and positive integers $k, n \ge 1$ satisfying either
$k \equiv n \equiv 0 \pmod{p - 1}$ or $k \equiv n \equiv 1 \pmod{p - 1}$, the negative-order
poly-Bernoulli number satisfies $B_n^{(-k)} \equiv 2 \pmod{p}$. -/
theorem negPolyBernoulli_modEq_two_of_modEq_zero_or_one {p k n : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hkn : (k ≡ 0 [MOD p - 1] ∧ n ≡ 0 [MOD p - 1]) ∨
      (k ≡ 1 [MOD p - 1] ∧ n ≡ 1 [MOD p - 1])) :
    negPolyBernoulli k n ≡ 2 [ZMOD (p : ℤ)] := by
  rcases hkn with ⟨hk0, hn0⟩ | ⟨hk1, hn1⟩
  · have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
    have hnp : n ≡ p - 1 [MOD p - 1] := hn0.trans (Nat.ModEq.symm (Nat.mod_self (p - 1)))
    have hper := negPolyBernoulli_modEq_prime hp k hn hp1 hnp
    have hval := negPolyBernoulli_prime_sub_one_modEq hp hodd k
    have hk_ne : k ≠ 0 := by omega
    simp only [hk_ne, hk0, not_true_eq_false, or_self, ↓reduceIte] at hval
    exact hper.trans hval
  · have h1 : negPolyBernoulli k n ≡ negPolyBernoulli k 1 [ZMOD (p : ℤ)] :=
      negPolyBernoulli_modEq_prime hp k hn le_rfl hn1
    have h2 : negPolyBernoulli 1 k ≡ negPolyBernoulli 1 1 [ZMOD (p : ℤ)] :=
      negPolyBernoulli_modEq_prime hp 1 hk le_rfl hk1
    rw [negPolyBernoulli_symm k 1] at h1
    rw [negPolyBernoulli_one_left 1, pow_one] at h2
    exact h1.trans h2

/-- For every prime $p \ge 7$, the diagonal negative-order poly-Bernoulli number $B_{p-3}^{(-p+3)}$
satisfies $B_{p-3}^{(-p+3)} \equiv 0 \pmod{p}$. -/
theorem negPolyBernoulli_prime_sub_three_modEq_zero {p : ℕ}
    (hp : p.Prime) (hp7 : 7 ≤ p) :
    negPolyBernoulli (p - 3) (p - 3) ≡ 0 [ZMOD (p : ℤ)] := by
  have : Fact p.Prime := ⟨hp⟩
  have hstep := negPolyBernoulli_succ_eq_add_negPolyBernoulliC (p - 3) (p - 4)
  have hduality := negPolyBernoulliC_succ_symm (p - 4) (p - 3)
  have hp3 : p - 4 + 1 = p - 3 := by omega
  have hp2 : p - 3 + 1 = p - 2 := by omega
  rw [hp3, hp2] at hstep hduality
  have hdouble : negPolyBernoulli (p - 3) (p - 3) = 2 * negPolyBernoulliC (p - 2) (p - 4) := by
    linarith
  rw [hdouble, ← ZMod.intCast_eq_intCast_iff]
  push_cast
  let F : ℕ := (p - 3).factorial
  let quotF : ℕ → ℕ := fun m ↦ F / (m + 1)
  have hdvdF : ∀ m ∈ Finset.range (p - 3), m + 1 ∣ F := fun m hm ↦
    Nat.dvd_factorial (Nat.succ_pos m) (by rw [Finset.mem_range] at hm; omega)
  let S : ℤ := ∑ m ∈ Finset.range (p - 3),
    (-1 : ℤ) ^ (p - 4 - m) * (m.factorial : ℤ) *
      (Nat.stirlingSecond (p - 3) (m + 1) : ℤ) * (quotF m : ℤ)
  have hS_rat : (S : ℚ) = (F : ℚ) * polyBernoulliC 1 (p - 4) := by
    rw [polyBernoulliC_def, hp3, Finset.mul_sum]
    dsimp only [S]
    push_cast
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_ne : (m + 1 : ℚ) ≠ 0 := mod_cast Nat.succ_ne_zero m
    have hdiv_cast : (quotF m : ℚ) = (F : ℚ) / (m + 1 : ℚ) := by
      dsimp only [quotF]
      rw [Nat.cast_div (hdvdF m hm) (by exact_mod_cast hm_ne), Nat.cast_add_one]
    rw [hdiv_cast, pow_one]
    ring
  have hodd_p4 : Odd (p - 4) := by
    obtain ⟨c, rfl⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨c - 2, by omega⟩
  have hbern0 : polyBernoulliC 1 (p - 4) = 0 := by
    rw [polyBernoulliC_one_left]
    exact bernoulli_eq_zero_of_odd hodd_p4 (by omega)
  have hS0 : S = 0 := by
    apply Int.cast_injective (α := ℚ)
    rw [hS_rat, hbern0, mul_zero, Int.cast_zero]
  have hFC : (F : ZMod p) * (negPolyBernoulliC (p - 2) (p - 4) : ZMod p) = (S : ZMod p) := by
    rw [negPolyBernoulliC_def, hp3]
    dsimp only [S]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m + 1 < p := by rw [Finset.mem_range] at hm; omega
    have hm_ne : ((m + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m) hm_lt
    have hflt : ((m + 1 : ℕ) : ZMod p) * ((m + 1 : ℕ) : ZMod p) ^ (p - 2) = 1 := by
      rw [← _root_.pow_succ', show p - 2 + 1 = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hm_ne
    have hF_split : (F : ZMod p) = (quotF m : ZMod p) * ((m + 1 : ℕ) : ZMod p) := by
      dsimp only [quotF]
      rw [← Nat.cast_mul, Nat.div_mul_cancel (hdvdF m hm)]
    rw [hF_split]
    push_cast at hflt ⊢
    calc
      ((quotF m : ZMod p) * ((m : ZMod p) + 1)) *
          ((-1 : ZMod p) ^ (p - 4 - m) * (m.factorial : ZMod p) *
            (Nat.stirlingSecond (p - 3) (m + 1) : ZMod p) * ((m : ZMod p) + 1) ^ (p - 2)) =
        (-1 : ZMod p) ^ (p - 4 - m) * (m.factorial : ZMod p) *
          (Nat.stirlingSecond (p - 3) (m + 1) : ZMod p) * (quotF m : ZMod p) *
          (((m : ZMod p) + 1) * ((m : ZMod p) + 1) ^ (p - 2)) := by ring
      _ = (-1 : ZMod p) ^ (p - 4 - m) * (m.factorial : ZMod p) *
          (Nat.stirlingSecond (p - 3) (m + 1) : ZMod p) * (quotF m : ZMod p) := by
        rw [hflt, mul_one]
  rw [hS0, Int.cast_zero] at hFC
  have hF_ne : (F : ZMod p) ≠ 0 := by
    have hfac_ne : ∀ r < p, (r.factorial : ZMod p) ≠ 0 := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        rw [Nat.factorial_succ, Nat.cast_mul]
        refine mul_ne_zero ?_ (ih (by omega))
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos r) hr
    exact hfac_ne (p - 3) (by omega)
  have hC0 : (negPolyBernoulliC (p - 2) (p - 4) : ZMod p) = 0 :=
    (mul_eq_zero.mp hFC).resolve_left hF_ne
  rw [hC0, mul_zero]

/-! ### Period-sum vanishing modulo prime powers and composite integers -/

private lemma prime_pow_dvd_sum_negPolyBernoulli {p k N n L : ℕ}
    (hp : p.Prime) (hk : 1 ≤ k) (hn : N ≤ n) (hL : (p ^ N).totient ∣ L) :
    ((p ^ N : ℕ) : ℤ) ∣ ∑ i ∈ Finset.range L, negPolyBernoulli k (n + i) := by
  have hswap : (∑ i ∈ Finset.range L, negPolyBernoulli k (n + i)) =
      ∑ m ∈ Finset.range (k + 1),
        ∑ i ∈ Finset.range L,
          (-1 : ℤ) ^ (k - m) * (m.factorial : ℤ) * (Nat.stirlingSecond k m : ℤ) *
            (m + 1 : ℤ) ^ (n + i) := by
    simp_rw [negPolyBernoulli_symm k, negPolyBernoulli_def]
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.dvd_sum fun m _ ↦ ?_
  cases m with
  | zero =>
    have hst0 : Nat.stirlingSecond k 0 = 0 := by
      rw [show k = (k - 1) + 1 by omega, Nat.stirlingSecond_succ_zero]
    simp [hst0]
  | succ r =>
    have hgeom : (∑ i ∈ Finset.range L,
          (-1 : ℤ) ^ (k - (r + 1)) * ((r + 1).factorial : ℤ) *
            (Nat.stirlingSecond k (r + 1) : ℤ) * ((r + 1 : ℕ) + 1 : ℤ) ^ (n + i)) =
        ((-1 : ℤ) ^ (k - (r + 1)) * (r.factorial : ℤ) * (Nat.stirlingSecond k (r + 1) : ℤ)) *
          (((r + 2 : ℕ) : ℤ) ^ n * (((r + 2 : ℕ) : ℤ) ^ L - 1)) := by
      have hterm : ∀ i ∈ Finset.range L,
          (-1 : ℤ) ^ (k - (r + 1)) * ((r + 1).factorial : ℤ) *
            (Nat.stirlingSecond k (r + 1) : ℤ) * ((r + 1 : ℕ) + 1 : ℤ) ^ (n + i) =
          ((-1 : ℤ) ^ (k - (r + 1)) * (r.factorial : ℤ) * (Nat.stirlingSecond k (r + 1) : ℤ)) *
            (((r + 2 : ℕ) : ℤ) ^ n *
              (((r + 2 : ℕ) : ℤ) ^ i * (((r + 2 : ℕ) : ℤ) - 1))) := fun i _ ↦ by
        rw [Nat.factorial_succ, pow_add]
        push_cast
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
        geom_sum_mul]
    rw [hgeom]
    refine dvd_mul_of_dvd_right ?_ _
    by_cases hdiv : p ∣ r + 2
    · refine dvd_mul_of_dvd_left ?_ _
      have hpz : (p : ℤ) ∣ ((r + 2 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hdiv
      rw [Nat.cast_pow]
      exact (pow_dvd_pow_of_dvd hpz N).trans (pow_dvd_pow ((r + 2 : ℕ) : ℤ) hn)
    · refine dvd_mul_of_dvd_right ?_ _
      have hcop : (r + 2).Coprime (p ^ N) :=
        (hp.coprime_iff_not_dvd.mpr hdiv).symm.pow_right N
      obtain ⟨q, rfl⟩ := hL
      have hmod : (r + 2) ^ ((p ^ N).totient * q) ≡ 1 [MOD p ^ N] := by
        rw [pow_mul]
        simpa using (Nat.ModEq.pow_totient hcop).pow q
      have hzmod : ((r + 2 : ℕ) : ℤ) ^ ((p ^ N).totient * q) ≡ 1 [ZMOD ((p ^ N : ℕ) : ℤ)] := by
        simpa using Int.natCast_modEq_iff.mpr hmod
      exact Int.modEq_iff_dvd.mp hzmod.symm

/-- By Kaneko's duality, summing $B_{n+i}^{(-k)}$ over any block of $L$ consecutive indices equals
summing $B_k^{(-n-i)}$ over the same block. -/
theorem sum_totient_prime_pow_negPolyBernoulli_eq (k n L : ℕ) :
    (∑ i ∈ Finset.range L, negPolyBernoulli k (n + i)) =
      ∑ i ∈ Finset.range L, negPolyBernoulli (n + i) k :=
  Finset.sum_congr rfl fun i _ ↦ negPolyBernoulli_symm k (n + i)

/-- For any prime $p$, positive integer $k \ge 1$, and $N, n \in \mathbb{N}$ with $N \le n$, the
period sum of negative-order poly-Bernoulli numbers over $\varphi(p^N)$ consecutive lower indices
vanishes modulo $p^N$: $\sum_{i=0}^{\varphi(p^N)-1} B_{n+i}^{(-k)} \equiv 0 \pmod{p^N}$. -/
theorem sum_totient_prime_pow_negPolyBernoulli_modEq_zero {p k N n : ℕ}
    (hp : p.Prime) (hk : 1 ≤ k) (hn : N ≤ n) :
    (∑ i ∈ Finset.range (Nat.totient (p ^ N)), negPolyBernoulli k (n + i)) ≡
      0 [ZMOD (p ^ N : ℤ)] := by
  rw [← Nat.cast_pow, Int.modEq_zero_iff_dvd]
  exact prime_pow_dvd_sum_negPolyBernoulli hp hk hn dvd_rfl

/-- For any prime $p$, positive integer $k \ge 1$, and $N, n \in \mathbb{N}$ with $N \le n$, the
period sum of negative-order poly-Bernoulli numbers over $\varphi(p^N)$ consecutive upper indices
vanishes modulo $p^N$: $\sum_{i=0}^{\varphi(p^N)-1} B_k^{(-n-i)} \equiv 0 \pmod{p^N}$. -/
theorem sum_totient_prime_pow_negPolyBernoulli_left_modEq_zero {p k N n : ℕ}
    (hp : p.Prime) (hk : 1 ≤ k) (hn : N ≤ n) :
    (∑ i ∈ Finset.range (Nat.totient (p ^ N)), negPolyBernoulli (n + i) k) ≡
      0 [ZMOD (p ^ N : ℤ)] := by
  rw [← sum_totient_prime_pow_negPolyBernoulli_eq]
  exact sum_totient_prime_pow_negPolyBernoulli_modEq_zero hp hk hn

/-- For any positive integers $M, k \ge 1$ and any $n \in \mathbb{N}$ greater than or equal to the
multiplicity of every prime divisor of $M$, the period sum over $\varphi(M)$ consecutive lower
indices satisfies $\sum_{i=0}^{\varphi(M)-1} B_{n+i}^{(-k)} \equiv 0 \pmod{M}$. -/
theorem sum_totient_negPolyBernoulli_modEq_zero {M k n : ℕ}
    (hM : 1 ≤ M) (hk : 1 ≤ k)
    (hn : ∀ p ∈ M.primeFactors, M.factorization p ≤ n) :
    (∑ i ∈ Finset.range M.totient, negPolyBernoulli k (n + i)) ≡
      0 [ZMOD (M : ℤ)] := by
  rw [Int.modEq_zero_iff_dvd]
  have hM_fac : (M : ℤ) = ∏ p ∈ M.primeFactors, ((p ^ M.factorization p : ℕ) : ℤ) := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization (by omega : M ≠ 0)]
    rw [Nat.cast_prod]
  rw [hM_fac]
  refine Finset.prod_dvd_of_coprime (fun p hp q hq hpq ↦ ?_) (fun p hp ↦ ?_)
  · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    exact Nat.isCoprime_iff_coprime.mpr
      (((Nat.coprime_primes hp_prime hq_prime).mpr hpq).pow _ _)
  · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have htot : (p ^ M.factorization p).totient ∣ M.totient :=
      Nat.totient_dvd_of_dvd (Nat.ordProj_dvd M p)
    exact prime_pow_dvd_sum_negPolyBernoulli hp_prime hk (hn p hp) htot

/-- For any positive integers $M, k \ge 1$ and any $n \in \mathbb{N}$ greater than or equal to the
multiplicity of every prime divisor of $M$, the period sum over $\varphi(M)$ consecutive upper
indices satisfies $\sum_{i=0}^{\varphi(M)-1} B_k^{(-n-i)} \equiv 0 \pmod{M}$. -/
theorem sum_totient_negPolyBernoulli_left_modEq_zero {M k n : ℕ}
    (hM : 1 ≤ M) (hk : 1 ≤ k)
    (hn : ∀ p ∈ M.primeFactors, M.factorization p ≤ n) :
    (∑ i ∈ Finset.range M.totient, negPolyBernoulli (n + i) k) ≡
      0 [ZMOD (M : ℤ)] := by
  rw [← sum_totient_prime_pow_negPolyBernoulli_eq]
  exact sum_totient_negPolyBernoulli_modEq_zero hM hk hn

/-- For any positive integers $M, k \ge 1$ and any $n \ge \max_{p \mid M} v_p(M)$, the period sum
over $\varphi(M)$ consecutive lower indices satisfies
$\sum_{i=0}^{\varphi(M)-1} B_{n+i}^{(-k)} \equiv 0 \pmod{M}$. -/
theorem sum_totient_negPolyBernoulli_modEq_zero_sup {M k n : ℕ}
    (hM : 1 ≤ M) (hk : 1 ≤ k) (hn : M.primeFactors.sup M.factorization ≤ n) :
    (∑ i ∈ Finset.range M.totient, negPolyBernoulli k (n + i)) ≡
      0 [ZMOD (M : ℤ)] :=
  sum_totient_negPolyBernoulli_modEq_zero hM hk (Finset.sup_le_iff.mp hn)

/-- For any positive integers $M, k \ge 1$ and any $n \ge \max_{p \mid M} v_p(M)$, the period sum
over $\varphi(M)$ consecutive upper indices satisfies
$\sum_{i=0}^{\varphi(M)-1} B_k^{(-n-i)} \equiv 0 \pmod{M}$. -/
theorem sum_totient_negPolyBernoulli_left_modEq_zero_sup {M k n : ℕ}
    (hM : 1 ≤ M) (hk : 1 ≤ k) (hn : M.primeFactors.sup M.factorization ≤ n) :
    (∑ i ∈ Finset.range M.totient, negPolyBernoulli (n + i) k) ≡
      0 [ZMOD (M : ℤ)] :=
  sum_totient_negPolyBernoulli_left_modEq_zero hM hk (Finset.sup_le_iff.mp hn)

/-- Concrete non-degenerate prime instantiation at $p = 7$: $B_4^{(-4)} \equiv 0 \pmod{7}$. -/
theorem negPolyBernoulli_four_four_modEq_seven :
    negPolyBernoulli 4 4 ≡ 0 [ZMOD (7 : ℤ)] :=
  negPolyBernoulli_prime_sub_three_modEq_zero (by decide : Nat.Prime 7) le_rfl

/-! ### Period-sum congruences for lonesum matrix counts -/

/-- Summing the lonesum matrix count $L(k, n + i)$ over $\varphi(M)$ consecutive column sizes
equals summing $L(n + i, k)$ over $\varphi(M)$ consecutive row sizes. -/
theorem sum_totient_lonesumCount_eq (M k n : ℕ) :
    (∑ i ∈ Finset.range M.totient, lonesumCount k (n + i)) =
      ∑ i ∈ Finset.range M.totient, lonesumCount (n + i) k :=
  Finset.sum_congr rfl fun i _ ↦ lonesumCount_comm k (n + i)

/-- For any positive integers $M, k \ge 1$ and any $n \in \mathbb{N}$ greater than or equal to the
multiplicity of every prime divisor of $M$, the sum of $k \times (n + i)$ lonesum matrix counts
over $0 \le i < \varphi(M)$ satisfies $\sum_{i=0}^{\varphi(M)-1} L(k, n + i) \equiv 0 \pmod{M}$. -/
theorem sum_totient_lonesumCount_modEq_zero {M k n : ℕ}
    (hM : 1 ≤ M) (hk : 1 ≤ k)
    (hn : ∀ p ∈ M.primeFactors, M.factorization p ≤ n) :
    (∑ i ∈ Finset.range M.totient, lonesumCount k (n + i)) ≡ 0 [MOD M] := by
  rw [← Int.natCast_modEq_iff, Nat.cast_sum, Nat.cast_zero]
  simp_rw [cast_lonesumCount_eq_negPolyBernoulli]
  exact sum_totient_negPolyBernoulli_modEq_zero hM hk hn

/-- For any positive integers $M, k \ge 1$ and any $n \in \mathbb{N}$ greater than or equal to the
multiplicity of every prime divisor of $M$, the sum of $(n + i) \times k$ lonesum matrix counts
over $0 \le i < \varphi(M)$ satisfies $\sum_{i=0}^{\varphi(M)-1} L(n + i, k) \equiv 0 \pmod{M}$. -/
theorem sum_totient_lonesumCount_left_modEq_zero {M k n : ℕ}
    (hM : 1 ≤ M) (hk : 1 ≤ k)
    (hn : ∀ p ∈ M.primeFactors, M.factorization p ≤ n) :
    (∑ i ∈ Finset.range M.totient, lonesumCount (n + i) k) ≡ 0 [MOD M] := by
  rw [← sum_totient_lonesumCount_eq]
  exact sum_totient_lonesumCount_modEq_zero hM hk hn

/-- For any positive integers $M, k \ge 1$ and any $n \ge \max_{p \mid M} v_p(M)$, the sum of
$k \times (n + i)$ lonesum matrix counts over $0 \le i < \varphi(M)$ satisfies
$\sum_{i=0}^{\varphi(M)-1} L(k, n + i) \equiv 0 \pmod{M}$. -/
theorem sum_totient_lonesumCount_modEq_zero_sup {M k n : ℕ}
    (hM : 1 ≤ M) (hk : 1 ≤ k) (hn : M.primeFactors.sup M.factorization ≤ n) :
    (∑ i ∈ Finset.range M.totient, lonesumCount k (n + i)) ≡ 0 [MOD M] :=
  sum_totient_lonesumCount_modEq_zero hM hk (Finset.sup_le_iff.mp hn)

/-- For any positive integers $M, k \ge 1$ and any $n \ge \max_{p \mid M} v_p(M)$, the sum of
$(n + i) \times k$ lonesum matrix counts over $0 \le i < \varphi(M)$ satisfies
$\sum_{i=0}^{\varphi(M)-1} L(n + i, k) \equiv 0 \pmod{M}$. -/
theorem sum_totient_lonesumCount_left_modEq_zero_sup {M k n : ℕ}
    (hM : 1 ≤ M) (hk : 1 ≤ k) (hn : M.primeFactors.sup M.factorization ≤ n) :
    (∑ i ∈ Finset.range M.totient, lonesumCount (n + i) k) ≡ 0 [MOD M] :=
  sum_totient_lonesumCount_left_modEq_zero hM hk (Finset.sup_le_iff.mp hn)

/-- Concrete composite-modulus instantiation at $M = 12 = 2^2 \cdot 3$, $k = 2$, and $n = 2$:
$\sum_{i=0}^{\varphi(12)-1} L(2, 2 + i) \equiv 0 \pmod{12}$. -/
theorem sum_totient_lonesumCount_two_twelve_modEq_zero :
    (∑ i ∈ Finset.range (Nat.totient 12), lonesumCount 2 (2 + i)) ≡ 0 [MOD 12] := by
  refine sum_totient_lonesumCount_modEq_zero (by omega) (by omega) fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ^ (12 : ℕ).factorization p ∣ 12 := Nat.ordProj_dvd 12 p
  by_contra hgt
  have hp3_dvd : p ^ 3 ∣ 12 := (pow_dvd_pow p (by omega)).trans hdvd
  have hp3_le : p ^ 3 ≤ 12 := Nat.le_of_dvd (by omega) hp3_dvd
  rcases lt_or_ge p 3 with hlt | hge
  · have hp2 : p = 2 := by have := hp_prime.two_le; omega
    rw [hp2] at hp3_dvd
    omega
  · have h27 : 27 ≤ p ^ 3 := Nat.pow_le_pow_left hge 3
    omega

end Papers.arxiv_2409_18404
