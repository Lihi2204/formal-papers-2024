module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evelina Dubovski, "Divisor Functions:
   Train-like Structure and Density Properties", arXiv:2406.03497,
   https://arxiv.org/abs/2406.03497. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03497.Basic
public import Papers.arxiv_2406_03497.GlobalDensity
public import Papers.arxiv_2406_03497.Train

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HeathBrownPrimes
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Wolke Approximation for Normalized Divisor Functions

Unconditional formalization under standard Lean axioms of Theorem 5 and
Wolke's classical $s = 1$ inequality from Evelina Dubovski,
*Divisor Functions: Train-like Structure and Density Properties* (`arXiv:2406.03497`):

* For every real parameter $s \in (0, 1]$, every target $a \ge 1$, and every $\varepsilon > 0$,
  the inequality
  $$|f_s(n) - a| \le \frac{1}{n^{0.4 s - \varepsilon}} = \frac{1}{n^{(2/5)s - \varepsilon}}$$
  has infinitely many solutions $n \ge 2$ (and hence $n \ge 1$).
* In particular, at $s = 1$, there are infinitely many positive integers $n$ satisfying
  $|f_1(n) - a| \le 1 / n^{0.4 - \varepsilon}$.
* When $a \in R(f_s)$, the stronger bound $|f_s(n) - a| \le 1 / n^{s - \varepsilon}$ already
  holds via `wolke_on_range_sub_eps_two_le`; when $0.4 s \le \varepsilon$, the bound follows
  directly from `global_density_infinite`; and in the remaining case $1 < a$,
  $a \notin R(f_s)$, and $\varepsilon < 0.4 s$, a greedy prime-product sequence driven by the
  unconditional short-interval prime existence theorem `Nat.exists_prime_gt_and_le_add_rpow` at
  exponent $\theta = 3 / 5 \in (7 / 12, 1]$ yields the required super-polynomial growth.

## Main declarations

- `Papers.arxiv_2406_03497.wolke_generalized_infinite_two_le`,
  `Papers.arxiv_2406_03497.wolke_generalized_infinite`,
  `Papers.arxiv_2406_03497.wolke_generalized_infinite_two_fifths_two_le`,
  `Papers.arxiv_2406_03497.wolke_generalized_infinite_two_fifths`.
- `Papers.arxiv_2406_03497.wolke_one_infinite_two_le`,
  `Papers.arxiv_2406_03497.wolke_one_infinite`,
  `Papers.arxiv_2406_03497.wolke_one_infinite_two_fifths`.

## Source correspondence

- `main.tex` (`arXiv:2406.03497`), Section 3,
  Theorem 5 (`\label{thm4}`, eq. `\label{wolke3}`, lines 451–542):
  `wolke_generalized_infinite_two_le`, `wolke_generalized_infinite`,
  `wolke_generalized_infinite_two_fifths_two_le`,
  `wolke_generalized_infinite_two_fifths`.
- `main.tex` (`arXiv:2406.03497`), Section 1,
  eq. (`\label{Wolke}`, line 96): `wolke_one_infinite_two_le`, `wolke_one_infinite`,
  `wolke_one_infinite_two_fifths`.

## Formalization Notes

None. Theorem 5 (`\label{thm4}`, `arXiv:2406.03497`) holds as stated; in the proof
(lines 518–532), the iterated power-growth exponents contain extra factors of $s$
(writing $p_k^{(1.4 - \delta)^2 s^2}$ and $(1.4 s - \delta s)^{-m}$ in place of
$p_k^{(1.4 - \delta)^2 s}$ and $(1.4 - \delta)^{-m}$), and the formalization replaces the
asymptotic Montgomery prime-gap citation with the unconditional short-interval prime
existence theorem `Nat.exists_prime_gt_and_le_add_rpow` at $\theta = 3 / 5$.
-/

@[expose] public section

namespace Papers.arxiv_2406_03497

open Filter
open scoped Topology

section ShortIntervalPrimeHelpers

private noncomputable def nextPrime (p : ℕ) : ℕ := by
  classical
  exact Nat.find (Nat.exists_infinite_primes (p + 1))

private lemma lt_nextPrime (p : ℕ) : p < nextPrime p :=
  (Nat.find_spec (Nat.exists_infinite_primes (p + 1))).1

private lemma nextPrime_prime (p : ℕ) : (nextPrime p).Prime :=
  (Nat.find_spec (Nat.exists_infinite_primes (p + 1))).2

private lemma nextPrime_le {p q : ℕ} (hq : q.Prime) (hpq : p < q) : nextPrime p ≤ q :=
  Nat.find_le ⟨hpq, hq⟩

private def prevPrime (p : ℕ) : ℕ :=
  ((Finset.range p).filter Nat.Prime).sup id

private lemma sup_id_mem_of_nonempty {S : Finset ℕ} (hS : S.Nonempty) : S.sup id ∈ S := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert a T _ ih =>
    rw [Finset.sup_insert]
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simp
    · have hmem : T.sup id ∈ T := ih hT
      change max a (T.sup id) ∈ insert a T
      rcases le_total a (T.sup id) with hle | hle
      · rw [sup_eq_right.mpr hle]
        exact Finset.mem_insert_of_mem hmem
      · rw [sup_eq_left.mpr hle]
        exact Finset.mem_insert_self a T

private lemma prevPrime_mem {p : ℕ} (hp : 2 < p) :
    prevPrime p ∈ (Finset.range p).filter Nat.Prime :=
  sup_id_mem_of_nonempty ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp, Nat.prime_two⟩⟩

private lemma prevPrime_lt {p : ℕ} (hp : 2 < p) : prevPrime p < p :=
  Finset.mem_range.mp (Finset.mem_filter.mp (prevPrime_mem hp)).1

private lemma prevPrime_prime {p : ℕ} (hp : 2 < p) : (prevPrime p).Prime :=
  (Finset.mem_filter.mp (prevPrime_mem hp)).2

private lemma le_prevPrime {p q : ℕ} (hq : q.Prime) (hqp : q < p) : q ≤ prevPrime p :=
  Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqp, hq⟩)

private lemma rpow_three_fifths_le_div_ten {u : ℝ} (hu : 4000 ≤ u) :
    u ^ (3 / 5 : ℝ) ≤ u / 10 := by
  have hu_pos : 0 < u := by linarith
  have h1 : 0 ≤ u ^ (3 / 5 : ℝ) := Real.rpow_nonneg hu_pos.le (3 / 5)
  have h2 : 0 ≤ u / 10 := by linarith
  rw [← pow_le_pow_iff_left₀ h1 h2 (by decide : 5 ≠ 0)]
  rw [← Real.rpow_natCast (u ^ (3 / 5 : ℝ)) 5, ← Real.rpow_mul hu_pos.le]
  have hexp : (3 / 5 : ℝ) * ((5 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  rw [hexp, Real.rpow_natCast]
  have hu2 : (100000 : ℝ) ≤ u ^ 2 := by nlinarith
  have hu3 : 0 ≤ u ^ 3 := by positivity
  calc
    u ^ 3 = u ^ 3 * 100000 / 100000 := by ring
    _ ≤ u ^ 3 * u ^ 2 / 100000 := by gcongr
    _ = (u / 10) ^ 5 := by ring

private structure PrimeThreshold where
  Y : ℕ
  hY : 2000 ≤ Y
  hprev_sub : ∀ p : ℕ, 2 * Y ≤ p → (p : ℝ) - (p : ℝ) ^ (3 / 5 : ℝ) < (prevPrime p : ℝ)
  hprev_lo : ∀ p : ℕ, 2 * Y ≤ p → (9 / 10 : ℝ) * (p : ℝ) ≤ (prevPrime p : ℝ)
  hnext_hi : ∀ p : ℕ, 2 * Y ≤ p → (nextPrime p : ℝ) ≤ 2 * (p : ℝ)

private lemma nonempty_primeThreshold : Nonempty PrimeThreshold := by
  obtain ⟨X₀, hX₀, hprime⟩ :=
    Nat.exists_prime_gt_and_le_add_rpow (by norm_num : (7 : ℝ) / 12 < 3 / 5)
      (by norm_num : (3 : ℝ) / 5 ≤ 1)
  let Y : ℕ := max ⌈X₀⌉₊ 2000
  have hY_ge : 2000 ≤ Y := le_max_right _ _
  have hX₀_le_Y : X₀ ≤ (Y : ℝ) :=
    (Nat.le_ceil X₀).trans (Nat.cast_le (α := ℝ).mpr (le_max_left _ _))
  have hprev_aux : ∀ p : ℕ, 2 * Y ≤ p →
      (p : ℝ) - (p : ℝ) ^ (3 / 5 : ℝ) < (prevPrime p : ℝ) ∧
        (9 / 10 : ℝ) * (p : ℝ) ≤ (prevPrime p : ℝ) := by
    intro p hp
    have hp_4000 : (4000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 4000 ≤ p)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hrpow_le : (p : ℝ) ^ (3 / 5 : ℝ) ≤ (p : ℝ) / 10 :=
      rpow_three_fifths_le_div_ten hp_4000
    set x : ℝ := (p : ℝ) - (p : ℝ) ^ (3 / 5 : ℝ)
    have hx_ge_nine_tenths : (9 / 10 : ℝ) * (p : ℝ) ≤ x := by dsimp only [x]; linarith
    have hx_ge_X₀ : X₀ ≤ x := by
      have h2Y : 2 * (Y : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    have hx_pos : 0 < x := by linarith
    have hx_lt_p : x < (p : ℝ) := by
      have hrpow_pos : 0 < (p : ℝ) ^ (3 / 5 : ℝ) := Real.rpow_pos_of_pos hp_pos (3 / 5)
      dsimp only [x]; linarith
    have hxrpow_lt : x ^ (3 / 5 : ℝ) < (p : ℝ) ^ (3 / 5 : ℝ) :=
      Real.rpow_lt_rpow hx_pos.le hx_lt_p (by norm_num : (0 : ℝ) < 3 / 5)
    obtain ⟨q, hq_prime, hx_lt_q, hq_le⟩ := hprime x hx_ge_X₀
    have hq_lt_p : q < p := by
      have h1 : (q : ℝ) ≤ x + x ^ (3 / 5 : ℝ) := hq_le
      have h2 : (q : ℝ) < (p : ℝ) := by
        dsimp only [x] at h1 ⊢
        linarith
      exact Nat.cast_lt.mp h2
    have hq_cast : (q : ℝ) ≤ (prevPrime p : ℝ) := Nat.cast_le.mpr (le_prevPrime hq_prime hq_lt_p)
    dsimp only [x] at hx_lt_q
    exact ⟨by linarith, by linarith⟩
  refine ⟨⟨Y, hY_ge, fun p hp ↦ (hprev_aux p hp).1, fun p hp ↦ (hprev_aux p hp).2, ?_⟩⟩
  intro p hp
  have hp_4000 : (4000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 4000 ≤ p)
  have hrpow_le : (p : ℝ) ^ (3 / 5 : ℝ) ≤ (p : ℝ) / 10 :=
    rpow_three_fifths_le_div_ten hp_4000
  have hXp : X₀ ≤ (p : ℝ) := by
    have hY_cast : (Y : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : Y ≤ p)
    exact hX₀_le_Y.trans hY_cast
  obtain ⟨q, hq_prime, hp_lt_q, hq_le⟩ := hprime (p : ℝ) hXp
  have hnext_cast : (nextPrime p : ℝ) ≤ (q : ℝ) :=
    Nat.cast_le.mpr (nextPrime_le hq_prime (Nat.cast_lt.mp hp_lt_q))
  linarith

private lemma prevPrime_rpow_neg_le {s : ℝ} (hs : 0 < s) (hs_le : s ≤ 1) {p : ℕ}
    (hp : 0 < p) (hprev_lo : (9 / 10 : ℝ) * (p : ℝ) ≤ (prevPrime p : ℝ)) :
    (prevPrime p : ℝ) ^ (-s) ≤ (10 / 9 : ℝ) * (p : ℝ) ^ (-s) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have h1 : (prevPrime p : ℝ) ^ (-s) ≤ ((9 / 10 : ℝ) * (p : ℝ)) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hprev_lo (by linarith)
  have hmul : ((9 / 10 : ℝ) * (p : ℝ)) ^ (-s) = (9 / 10 : ℝ) ^ (-s) * (p : ℝ) ^ (-s) :=
    Real.mul_rpow (by norm_num) hp_pos.le
  have hconst : (9 / 10 : ℝ) ^ (-s) ≤ 10 / 9 := by
    rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
    have hinv : ((9 / 10 : ℝ)⁻¹) = 10 / 9 := by norm_num
    rw [hinv]
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10 / 9) hs_le
  have hp_neg_nonneg : 0 ≤ (p : ℝ) ^ (-s) := Real.rpow_nonneg hp_pos.le (-s)
  calc
    (prevPrime p : ℝ) ^ (-s)
      ≤ (9 / 10 : ℝ) ^ (-s) * (p : ℝ) ^ (-s) := h1.trans_eq hmul
    _ ≤ (10 / 9 : ℝ) * (p : ℝ) ^ (-s) :=
        mul_le_mul_of_nonneg_right hconst hp_neg_nonneg

private lemma three_prime_ineq {s : ℝ} (hs : 0 < s) (hs_le : s ≤ 1) {p : ℕ}
    (hp : 0 < p) (hprev_lo : (9 / 10 : ℝ) * (p : ℝ) ≤ (prevPrime p : ℝ))
    (hnext_hi : (nextPrime p : ℝ) ≤ 2 * (p : ℝ)) :
    1 + (prevPrime p : ℝ) ^ (-s) <
      (1 + (p : ℝ) ^ (-s)) * (1 + (nextPrime p : ℝ) ^ (-s)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hnext_pos : (0 : ℝ) < (nextPrime p : ℝ) := Nat.cast_pos.mpr (nextPrime_prime p).pos
  have hprev_neg : (prevPrime p : ℝ) ^ (-s) ≤ (10 / 9 : ℝ) * (p : ℝ) ^ (-s) :=
    prevPrime_rpow_neg_le hs hs_le hp hprev_lo
  have hnext_neg : (1 / 2 : ℝ) * (p : ℝ) ^ (-s) ≤ (nextPrime p : ℝ) ^ (-s) := by
    have h1 : (2 * (p : ℝ)) ^ (-s) ≤ (nextPrime p : ℝ) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos hnext_pos hnext_hi (by linarith)
    have hmul : (2 * (p : ℝ)) ^ (-s) = (2 : ℝ) ^ (-s) * (p : ℝ) ^ (-s) :=
      Real.mul_rpow (by norm_num) hp_pos.le
    have hconst : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-s) := by
      have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by linarith : (-1 : ℝ) ≤ -s)
      have h2 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by norm_num
      rwa [h2] at hpow
    have hp_neg_nonneg : 0 ≤ (p : ℝ) ^ (-s) := Real.rpow_nonneg hp_pos.le (-s)
    exact (mul_le_mul_of_nonneg_right hconst hp_neg_nonneg).trans (hmul ▸ h1)
  have hp_neg_pos : 0 < (p : ℝ) ^ (-s) := Real.rpow_pos_of_pos hp_pos (-s)
  have hnext_neg_pos : 0 < (nextPrime p : ℝ) ^ (-s) := Real.rpow_pos_of_pos hnext_pos (-s)
  have hmul_pos : 0 < (p : ℝ) ^ (-s) * (nextPrime p : ℝ) ^ (-s) :=
    mul_pos hp_neg_pos hnext_neg_pos
  have hsum_lt : (prevPrime p : ℝ) ^ (-s) < (p : ℝ) ^ (-s) + (nextPrime p : ℝ) ^ (-s) := by
    linarith
  nlinarith

end ShortIntervalPrimeHelpers

section InductivePrimeSequence

private def tailPrimeProd (M m : ℕ) : ℕ :=
  ∏ q ∈ (Finset.Icc M m).filter Nat.Prime, q

private lemma tailPrimeProd_pos (M m : ℕ) : 0 < tailPrimeProd M m :=
  Finset.prod_pos fun _ hq ↦ (Finset.mem_filter.mp hq).2.pos

private lemma prime_dvd_prod_mem {q : ℕ} (hq : q.Prime) (S : Finset ℕ)
    (hS : ∀ r ∈ S, r.Prime) (hdvd : q ∣ ∏ r ∈ S, r) : q ∈ S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd hdvd hq.not_dvd_one
  | @insert a T haT ih =>
    rw [Finset.prod_insert haT] at hdvd
    rcases hq.dvd_mul.mp hdvd with hqa | hqT
    · have ha_prime : a.Prime := hS a (Finset.mem_insert_self a T)
      have heq : q = a := (Nat.dvd_prime ha_prime).mp hqa |>.resolve_left hq.ne_one
      exact heq ▸ Finset.mem_insert_self a T
    · exact Finset.mem_insert_of_mem (ih (fun r hr ↦ hS r (Finset.mem_insert_of_mem hr)) hqT)

private lemma primeFactors_tailPrimeProd_subset (M m : ℕ) :
    (tailPrimeProd M m).primeFactors ⊆ (Finset.Icc M m).filter Nat.Prime := by
  intro q hq
  exact prime_dvd_prod_mem (Nat.prime_of_mem_primeFactors hq) _
    (fun _ hr ↦ (Finset.mem_filter.mp hr).2) (Nat.dvd_of_mem_primeFactors hq)

private lemma divisorRatio_tailPrimeProd (s : ℝ) (M m : ℕ) :
    divisorRatio s (tailPrimeProd M m) =
      ∏ q ∈ (Finset.Icc M m).filter Nat.Prime, (1 + (q : ℝ) ^ (-s)) := by
  induction m with
  | zero =>
    have hempty : (Finset.Icc M 0).filter Nat.Prime = ∅ := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
      intro hle hq
      have hq0 : q = 0 := by omega
      subst hq0
      exact Nat.not_prime_zero hq
    simp [tailPrimeProd, hempty]
  | succ m ih =>
    rcases lt_or_ge (m + 1) M with hlt | hge
    · have hempty₁ : (Finset.Icc M (m + 1)).filter Nat.Prime = ∅ := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
        omega
      have hempty₂ : (Finset.Icc M m).filter Nat.Prime = ∅ := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
        omega
      simp only [tailPrimeProd, hempty₁, Finset.prod_empty, divisorRatio_one]
    · have hIcc : Finset.Icc M (m + 1) = insert (m + 1) (Finset.Icc M m) := by
        ext q
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot_mem : m + 1 ∉ Finset.Icc M m := by
        simp only [Finset.mem_Icc, not_and, not_le]
        omega
      by_cases hp : (m + 1).Prime
      · have hfilt : (Finset.Icc M (m + 1)).filter Nat.Prime =
            insert (m + 1) ((Finset.Icc M m).filter Nat.Prime) := by
          rw [hIcc, Finset.filter_insert, ite_eq_left hp]
        have hnot_filt : m + 1 ∉ (Finset.Icc M m).filter Nat.Prime :=
          fun h ↦ hnot_mem (Finset.mem_filter.mp h).1
        have hprod_eq : tailPrimeProd M (m + 1) = tailPrimeProd M m * (m + 1) := by
          rw [tailPrimeProd, hfilt, Finset.prod_insert hnot_filt, mul_comm, tailPrimeProd]
        have hndvd : ¬ (m + 1) ∣ tailPrimeProd M m := by
          intro hdvd
          have hmem : m + 1 ∈ (tailPrimeProd M m).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hp, hdvd, (tailPrimeProd_pos M m).ne'⟩
          exact hnot_filt (primeFactors_tailPrimeProd_subset M m hmem)
        rw [hprod_eq, divisorRatio_mul_prime_of_not_dvd hp hndvd, ih, hfilt,
          Finset.prod_insert hnot_filt, mul_comm]
      · have hfilt : (Finset.Icc M (m + 1)).filter Nat.Prime =
            (Finset.Icc M m).filter Nat.Prime := by
          rw [hIcc, Finset.filter_insert, ite_eq_right hp]
        have hprod_eq : tailPrimeProd M (m + 1) = tailPrimeProd M m := by
          rw [tailPrimeProd, hfilt, tailPrimeProd]
        rw [hprod_eq, ih, hfilt]

private lemma exists_tailPrimeProd_ge {s a : ℝ} (hs : 0 < s) (hs_le : s ≤ 1) (ha : 1 < a)
    {M : ℕ} (hM : 2 ≤ (M : ℝ) ^ s) :
    ∃ m : ℕ, M ≤ m ∧ a ≤ divisorRatio s (tailPrimeProd M m) := by
  have htend := tendsto_prod_eulerFactor_tail_atTop hs hs_le M
  obtain ⟨m, hm⟩ := (tendsto_atTop.mp htend (a ^ 2 + 1)).exists
  have hm_ge : M ≤ m := by
    by_contra! hlt
    have hempty : (Finset.Icc M m).filter Nat.Prime = ∅ := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
      omega
    rw [hempty, Finset.prod_empty] at hm
    nlinarith
  refine ⟨m, hm_ge, ?_⟩
  rw [divisorRatio_tailPrimeProd]
  have hfactor : ∀ q ∈ (Finset.Icc M m).filter Nat.Prime,
      eulerFactor s q ≤ (1 + (q : ℝ) ^ (-s)) ^ 2 := by
    intro q hq
    have hq_mem := Finset.mem_filter.mp hq
    have hq_ge : M ≤ q := (Finset.mem_Icc.mp hq_mem.1).1
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_mem.2.pos
    have hq_pow : 2 ≤ (q : ℝ) ^ s := by
      have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      exact hM.trans (Real.rpow_le_rpow hM_nonneg (Nat.cast_le.mpr hq_ge) hs.le)
    have hsub_pos : 0 < (q : ℝ) ^ s - 1 := by linarith
    have hdiv_le : 1 / ((q : ℝ) ^ s - 1) ≤ 2 * (q : ℝ) ^ (-s) := by
      rw [Real.rpow_neg hq_pos.le s]
      have hqs_pos : 0 < (q : ℝ) ^ s := by positivity
      rw [div_le_iff₀ hsub_pos]
      have hid : 2 * ((q : ℝ) ^ s)⁻¹ * ((q : ℝ) ^ s - 1) =
          2 - 2 * ((q : ℝ) ^ s)⁻¹ := by
        field_simp
      have hinv_le : ((q : ℝ) ^ s)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div, one_div_le hqs_pos (by norm_num)]
        linarith
      linarith
    have hsq_nonneg : 0 ≤ ((q : ℝ) ^ (-s)) ^ 2 := sq_nonneg _
    rw [eulerFactor_def]
    calc
      1 + 1 / ((q : ℝ) ^ s - 1) ≤ 1 + 2 * (q : ℝ) ^ (-s) := by linarith
      _ ≤ 1 + 2 * (q : ℝ) ^ (-s) + ((q : ℝ) ^ (-s)) ^ 2 := by linarith
      _ = (1 + (q : ℝ) ^ (-s)) ^ 2 := by ring
  have hprod_le : ∏ q ∈ (Finset.Icc M m).filter Nat.Prime, eulerFactor s q ≤
      (∏ q ∈ (Finset.Icc M m).filter Nat.Prime, (1 + (q : ℝ) ^ (-s))) ^ 2 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod₀
      (fun q hq ↦ (eulerFactor_pos hs (Finset.mem_filter.mp hq).2).le) hfactor
  have ha_sq : a ^ 2 < (∏ q ∈ (Finset.Icc M m).filter Nat.Prime, (1 + (q : ℝ) ^ (-s))) ^ 2 := by
    linarith
  have hprod_nonneg : 0 ≤ ∏ q ∈ (Finset.Icc M m).filter Nat.Prime, (1 + (q : ℝ) ^ (-s)) :=
    Finset.prod_nonneg fun _ _ ↦ by positivity
  exact (lt_of_pow_lt_pow_left₀ 2 hprod_nonneg ha_sq).le

private structure StepState (s a : ℝ) (Y : ℕ) where
  nPrev : ℕ
  pCur : ℕ
  hnPrev_pos : 0 < nPrev
  hfactors_lt : ∀ q ∈ nPrev.primeFactors, q < pCur
  hpCur_prime : pCur.Prime
  hpCur_ge : 2 * Y ≤ pCur
  hstep_lt : divisorRatio s nPrev * (1 + (pCur : ℝ) ^ (-s)) < a
  hprev_gt : a < divisorRatio s nPrev * (1 + (prevPrime pCur : ℝ) ^ (-s))

private lemma exists_next_prime_lt {s a : ℝ} (hs : 0 < s) {n : ℕ} (pMin : ℕ) (hn : 0 < n)
    (hlt : divisorRatio s n < a) :
    ∃ p : ℕ, pMin < p ∧ p.Prime ∧ divisorRatio s n * (1 + (p : ℝ) ^ (-s)) < a := by
  have hr_pos : 0 < divisorRatio s n := divisorRatio_pos hn
  have hc : 0 < a / divisorRatio s n - 1 := sub_pos.mpr ((one_lt_div hr_pos).mpr hlt)
  have htend : Tendsto (fun p : ℕ ↦ (p : ℝ) ^ (-s)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend (Iio_mem_nhds hc))
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max (pMin + 1) N)
  have hp_gt : pMin < p := lt_of_lt_of_le (Nat.lt_succ_self pMin) ((le_max_left _ _).trans hp_ge)
  have hp_N : N ≤ p := (le_max_right _ _).trans hp_ge
  have hpow_lt : (p : ℝ) ^ (-s) < a / divisorRatio s n - 1 := hN p hp_N
  have hmul_lt : divisorRatio s n * (1 + (p : ℝ) ^ (-s)) < a := by
    have h1 : 1 + (p : ℝ) ^ (-s) < a / divisorRatio s n := by linarith
    exact (lt_div_iff₀' hr_pos).mp h1
  exact ⟨p, hp_gt, hp_prime, hmul_lt⟩

private lemma exists_init_base_prime {s a : ℝ} (hs : 0 < s) (hs_le : s ≤ 1)
    (ha : 1 < a) (ha_not : a ∉ posDivisorRange s) (Y : ℕ) :
    ∃ n₀ p₀ : ℕ, 0 < n₀ ∧ p₀.Prime ∧ 2 * Y < p₀ ∧
      (∀ q ∈ n₀.primeFactors, q < p₀) ∧
      divisorRatio s n₀ < a ∧
      a < divisorRatio s n₀ * (1 + (p₀ : ℝ) ^ (-s)) := by
  classical
  have htend_neg : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-s)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (htend_neg (Iio_mem_nhds (sub_pos.mpr ha)))
  have htend_pos : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ s) atTop atTop :=
    (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (htend_pos (eventually_ge_atTop 2))
  let M : ℕ := max (2 * Y) (max N₁ N₂)
  have hM_Y : 2 * Y ≤ M := le_max_left _ _
  have hM_neg : 1 + (M : ℝ) ^ (-s) < a := by
    have h := hN₁ M ((le_max_left N₁ N₂).trans (le_max_right _ _))
    rw [Set.mem_Iio] at h
    linarith
  have hM_two : 2 ≤ (M : ℝ) ^ s := hN₂ M ((le_max_right N₁ N₂).trans (le_max_right _ _))
  have hM_lt : divisorRatio s (tailPrimeProd M M) < a := by
    rw [divisorRatio_tailPrimeProd]
    by_cases hMp : M.Prime
    · have hfilt : (Finset.Icc M M).filter Nat.Prime = {M} := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨h1, h2⟩, _⟩; omega
        · rintro rfl; exact ⟨⟨le_rfl, le_rfl⟩, hMp⟩
      rw [hfilt, Finset.prod_singleton]
      exact hM_neg
    · have hfilt : (Finset.Icc M M).filter Nat.Prime = ∅ := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
        intro ⟨h1, h2⟩ hq
        have heq : q = M := by omega
        exact hMp (heq ▸ hq)
      rw [hfilt, Finset.prod_empty]
      exact ha
  have hex : ∃ m : ℕ, M ≤ m ∧ a ≤ divisorRatio s (tailPrimeProd M m) :=
    exists_tailPrimeProd_ge hs hs_le ha hM_two
  let m₁ : ℕ := Nat.find hex
  have hm₁_spec : M ≤ m₁ ∧ a ≤ divisorRatio s (tailPrimeProd M m₁) := Nat.find_spec hex
  have hm₁_ne : m₁ ≠ M := by
    intro hm1
    rw [hm1] at hm₁_spec
    linarith [hm₁_spec.2, hM_lt]
  let m₀ : ℕ := m₁ - 1
  have hm₀_ge : M ≤ m₀ := by omega
  have hm₁_eq : m₁ = m₀ + 1 := by omega
  have hm₀_lt : divisorRatio s (tailPrimeProd M m₀) < a := by
    have hnot := Nat.find_min hex (by omega : m₀ < m₁)
    push Not at hnot
    exact hnot hm₀_ge
  have hm₁_gt : a < divisorRatio s (tailPrimeProd M (m₀ + 1)) := by
    have hle : a ≤ divisorRatio s (tailPrimeProd M (m₀ + 1)) := hm₁_eq ▸ hm₁_spec.2
    have hne : divisorRatio s (tailPrimeProd M (m₀ + 1)) ≠ a := fun heq ↦
      ha_not ⟨tailPrimeProd M (m₀ + 1), tailPrimeProd_pos M (m₀ + 1), heq⟩
    exact lt_of_le_of_ne hle hne.symm
  have hp₀_prime : (m₀ + 1).Prime := by
    by_contra hnp
    have hIcc : Finset.Icc M (m₀ + 1) = insert (m₀ + 1) (Finset.Icc M m₀) := by
      ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hfilt : (Finset.Icc M (m₀ + 1)).filter Nat.Prime =
        (Finset.Icc M m₀).filter Nat.Prime := by
      rw [hIcc, Finset.filter_insert, ite_eq_right hnp]
    have heq : tailPrimeProd M (m₀ + 1) = tailPrimeProd M m₀ := by
      rw [tailPrimeProd, hfilt, tailPrimeProd]
    linarith [heq ▸ hm₁_gt, hm₀_lt]
  refine ⟨tailPrimeProd M m₀, m₀ + 1, tailPrimeProd_pos M m₀, hp₀_prime, by omega, ?_, hm₀_lt, ?_⟩
  · intro q hq
    have hq_mem := primeFactors_tailPrimeProd_subset M m₀ hq
    have hq_le : q ≤ m₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq_mem).1).2
    omega
  · have hndvd : ¬ (m₀ + 1) ∣ tailPrimeProd M m₀ := fun hdvd ↦ by
      have hmem := primeFactors_tailPrimeProd_subset M m₀
        (Nat.mem_primeFactors.mpr ⟨hp₀_prime, hdvd, (tailPrimeProd_pos M m₀).ne'⟩)
      have hle : m₀ + 1 ≤ m₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
      omega
    have hIcc : Finset.Icc M (m₀ + 1) = insert (m₀ + 1) (Finset.Icc M m₀) := by
      ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot_mem : m₀ + 1 ∉ Finset.Icc M m₀ := by
      simp only [Finset.mem_Icc, not_and, not_le]; omega
    have hfilt : (Finset.Icc M (m₀ + 1)).filter Nat.Prime =
        insert (m₀ + 1) ((Finset.Icc M m₀).filter Nat.Prime) := by
      rw [hIcc, Finset.filter_insert, ite_eq_left hp₀_prime]
    have hnot_filt : m₀ + 1 ∉ (Finset.Icc M m₀).filter Nat.Prime :=
      fun h ↦ hnot_mem (Finset.mem_filter.mp h).1
    have hprod_eq : tailPrimeProd M (m₀ + 1) = tailPrimeProd M m₀ * (m₀ + 1) := by
      rw [tailPrimeProd, hfilt, Finset.prod_insert hnot_filt, mul_comm, tailPrimeProd]
    rw [hprod_eq, divisorRatio_mul_prime_of_not_dvd hp₀_prime hndvd] at hm₁_gt
    exact hm₁_gt

private noncomputable def nextCandidatePrime {s a : ℝ} (hs : 0 < s) {n : ℕ} (pMin : ℕ)
    (hn : 0 < n) (hlt : divisorRatio s n < a) : ℕ := by
  classical
  exact Nat.find (exists_next_prime_lt hs pMin hn hlt)

private lemma lt_nextCandidatePrime {s a : ℝ} (hs : 0 < s) {n : ℕ} (pMin : ℕ)
    (hn : 0 < n) (hlt : divisorRatio s n < a) :
    pMin < nextCandidatePrime hs pMin hn hlt :=
  (Nat.find_spec (exists_next_prime_lt hs pMin hn hlt)).1

private lemma nextCandidatePrime_prime {s a : ℝ} (hs : 0 < s) {n : ℕ} (pMin : ℕ)
    (hn : 0 < n) (hlt : divisorRatio s n < a) :
    (nextCandidatePrime hs pMin hn hlt).Prime :=
  (Nat.find_spec (exists_next_prime_lt hs pMin hn hlt)).2.1

private lemma nextCandidatePrime_mul_lt {s a : ℝ} (hs : 0 < s) {n : ℕ} (pMin : ℕ)
    (hn : 0 < n) (hlt : divisorRatio s n < a) :
    divisorRatio s n * (1 + (nextCandidatePrime hs pMin hn hlt : ℝ) ^ (-s)) < a :=
  (Nat.find_spec (exists_next_prime_lt hs pMin hn hlt)).2.2

private lemma nextCandidatePrime_le {s a : ℝ} (hs : 0 < s) {n : ℕ} (pMin : ℕ) {p : ℕ}
    (hn : 0 < n) (hlt : divisorRatio s n < a) (hp_gt : pMin < p) (hp : p.Prime)
    (hmul : divisorRatio s n * (1 + (p : ℝ) ^ (-s)) < a) :
    nextCandidatePrime hs pMin hn hlt ≤ p :=
  Nat.find_le ⟨hp_gt, hp, hmul⟩

private lemma nextCandidatePrime_prev_gt {s a : ℝ} (hs : 0 < s)
    (ha_not : a ∉ posDivisorRange s) {n : ℕ} (pMin : ℕ) (hn : 0 < n) (hpMin : pMin.Prime)
    (hfactors : ∀ q ∈ n.primeFactors, q ≤ pMin) (hlt : divisorRatio s n < a)
    (hpMin_gt : a < divisorRatio s n * (1 + (pMin : ℝ) ^ (-s))) :
    a < divisorRatio s n * (1 + (prevPrime (nextCandidatePrime hs pMin hn hlt) : ℝ) ^ (-s)) := by
  set p := nextCandidatePrime hs pMin hn hlt
  have hpMin_lt : pMin < p := lt_nextCandidatePrime hs pMin hn hlt
  have hpMin_le_prev : pMin ≤ prevPrime p := le_prevPrime hpMin hpMin_lt
  have hp_gt2 : 2 < p := by have := hpMin.two_le; omega
  have hprev_prime : (prevPrime p).Prime := prevPrime_prime hp_gt2
  rcases eq_or_lt_of_le hpMin_le_prev with heq | hlt_prev
  · exact heq ▸ hpMin_gt
  · have hle : a ≤ divisorRatio s n * (1 + (prevPrime p : ℝ) ^ (-s)) := by
      by_contra! hlt_a
      have hle_p := nextCandidatePrime_le hs pMin hn hlt hlt_prev hprev_prime hlt_a
      exact (prevPrime_lt hp_gt2).not_ge hle_p
    have hndvd : ¬ prevPrime p ∣ n := fun hdvd ↦ by
      have hq := hfactors (prevPrime p)
        (Nat.mem_primeFactors.mpr ⟨hprev_prime, hdvd, hn.ne'⟩)
      omega
    have hne : divisorRatio s n * (1 + (prevPrime p : ℝ) ^ (-s)) ≠ a := by
      rw [← divisorRatio_mul_prime_of_not_dvd hprev_prime hndvd]
      exact fun heq ↦ ha_not ⟨n * prevPrime p, mul_pos hn hprev_prime.pos, heq⟩
    exact lt_of_le_of_ne hle hne.symm

private noncomputable def initStepState {s a : ℝ} (hs : 0 < s) (hs_le : s ≤ 1)
    (ha : 1 < a) (ha_not : a ∉ posDivisorRange s) (Y : ℕ) : StepState s a Y :=
  let hbase := exists_init_base_prime hs hs_le ha ha_not Y
  let n₀ : ℕ := hbase.choose
  let p₀ : ℕ := hbase.choose_spec.choose
  have hspec := hbase.choose_spec.choose_spec
  have hn₀_pos : 0 < n₀ := hspec.1
  have hp₀_prime : p₀.Prime := hspec.2.1
  have hp₀_gt : 2 * Y < p₀ := hspec.2.2.1
  have hn₀_factors : ∀ q ∈ n₀.primeFactors, q < p₀ := hspec.2.2.2.1
  have hn₀_lt : divisorRatio s n₀ < a := hspec.2.2.2.2.1
  have hp₀_mul_gt : a < divisorRatio s n₀ * (1 + (p₀ : ℝ) ^ (-s)) := hspec.2.2.2.2.2
  let p₁ : ℕ := nextCandidatePrime hs p₀ hn₀_pos hn₀_lt
  have hp₀_lt_p₁ : p₀ < p₁ := lt_nextCandidatePrime hs p₀ hn₀_pos hn₀_lt
  have hp₁_prime : p₁.Prime := nextCandidatePrime_prime hs p₀ hn₀_pos hn₀_lt
  have hp₁_mul_lt : divisorRatio s n₀ * (1 + (p₁ : ℝ) ^ (-s)) < a :=
    nextCandidatePrime_mul_lt hs p₀ hn₀_pos hn₀_lt
  have hp₁_prev_gt : a < divisorRatio s n₀ * (1 + (prevPrime p₁ : ℝ) ^ (-s)) :=
    nextCandidatePrime_prev_gt hs ha_not p₀ hn₀_pos hp₀_prime
      (fun q hq ↦ (hn₀_factors q hq).le) hn₀_lt hp₀_mul_gt
  { nPrev := n₀
    pCur := p₁
    hnPrev_pos := hn₀_pos
    hfactors_lt := fun q hq ↦ (hn₀_factors q hq).trans hp₀_lt_p₁
    hpCur_prime := hp₁_prime
    hpCur_ge := by omega
    hstep_lt := hp₁_mul_lt
    hprev_gt := hp₁_prev_gt }

private noncomputable def nextStepState {s a : ℝ} (hs : 0 < s) (hs_le : s ≤ 1)
    (ha_not : a ∉ posDivisorRange s) (T : PrimeThreshold)
    (st : StepState s a T.Y) : StepState s a T.Y :=
  let nCur : ℕ := st.nPrev * st.pCur
  have hnCur_pos : 0 < nCur := mul_pos st.hnPrev_pos st.hpCur_prime.pos
  have hndvd_cur : ¬ st.pCur ∣ st.nPrev := fun hdvd ↦
    (st.hfactors_lt st.pCur
      (Nat.mem_primeFactors.mpr ⟨st.hpCur_prime, hdvd, st.hnPrev_pos.ne'⟩)).false
  have hnCur_ratio : divisorRatio s nCur =
      divisorRatio s st.nPrev * (1 + (st.pCur : ℝ) ^ (-s)) :=
    divisorRatio_mul_prime_of_not_dvd st.hpCur_prime hndvd_cur
  have hnCur_lt : divisorRatio s nCur < a := hnCur_ratio ▸ st.hstep_lt
  have h3p : 1 + (prevPrime st.pCur : ℝ) ^ (-s) <
      (1 + (st.pCur : ℝ) ^ (-s)) * (1 + (nextPrime st.pCur : ℝ) ^ (-s)) :=
    three_prime_ineq hs hs_le st.hpCur_prime.pos
      (T.hprev_lo st.pCur st.hpCur_ge) (T.hnext_hi st.pCur st.hpCur_ge)
  have hnext_gt : a < divisorRatio s nCur * (1 + (nextPrime st.pCur : ℝ) ^ (-s)) := by
    have hr_pos : 0 < divisorRatio s st.nPrev := divisorRatio_pos st.hnPrev_pos
    calc
      a < divisorRatio s st.nPrev * (1 + (prevPrime st.pCur : ℝ) ^ (-s)) := st.hprev_gt
      _ < divisorRatio s st.nPrev *
          ((1 + (st.pCur : ℝ) ^ (-s)) * (1 + (nextPrime st.pCur : ℝ) ^ (-s))) :=
          mul_lt_mul_of_pos_left h3p hr_pos
      _ = divisorRatio s nCur * (1 + (nextPrime st.pCur : ℝ) ^ (-s)) := by
          rw [hnCur_ratio, mul_assoc]
  let pNext : ℕ := nextCandidatePrime hs (nextPrime st.pCur) hnCur_pos hnCur_lt
  have hnext_lt : nextPrime st.pCur < pNext :=
    lt_nextCandidatePrime hs (nextPrime st.pCur) hnCur_pos hnCur_lt
  have hcur_lt : st.pCur < pNext := (lt_nextPrime st.pCur).trans hnext_lt
  have hpNext_prime : pNext.Prime :=
    nextCandidatePrime_prime hs (nextPrime st.pCur) hnCur_pos hnCur_lt
  have hpNext_mul_lt : divisorRatio s nCur * (1 + (pNext : ℝ) ^ (-s)) < a :=
    nextCandidatePrime_mul_lt hs (nextPrime st.pCur) hnCur_pos hnCur_lt
  have hnCur_factors : ∀ q ∈ nCur.primeFactors, q ≤ st.pCur := by
    intro q hq
    rw [Nat.primeFactors_mul st.hnPrev_pos.ne' st.hpCur_prime.ne_zero, Finset.mem_union] at hq
    rcases hq with hq | hq
    · exact (st.hfactors_lt q hq).le
    · rw [st.hpCur_prime.primeFactors, Finset.mem_singleton] at hq
      exact hq.le
  have hpNext_prev_gt : a < divisorRatio s nCur * (1 + (prevPrime pNext : ℝ) ^ (-s)) :=
    nextCandidatePrime_prev_gt hs ha_not (nextPrime st.pCur) hnCur_pos (nextPrime_prime st.pCur)
      (fun q hq ↦ (hnCur_factors q hq).trans (lt_nextPrime st.pCur).le) hnCur_lt hnext_gt
  { nPrev := nCur
    pCur := pNext
    hnPrev_pos := hnCur_pos
    hfactors_lt := fun q hq ↦ (hnCur_factors q hq).trans_lt hcur_lt
    hpCur_prime := hpNext_prime
    hpCur_ge := le_trans st.hpCur_ge hcur_lt.le
    hstep_lt := hpNext_mul_lt
    hprev_gt := hpNext_prev_gt }

private lemma nextStepState_pCur_gt {s a : ℝ} (hs : 0 < s) (hs_le : s ≤ 1)
    (ha_not : a ∉ posDivisorRange s) (T : PrimeThreshold)
    (st : StepState s a T.Y) :
    st.pCur < (nextStepState hs hs_le ha_not T st).pCur := by
  have hndvd : ¬ st.pCur ∣ st.nPrev := fun hdvd ↦
    (st.hfactors_lt st.pCur
      (Nat.mem_primeFactors.mpr ⟨st.hpCur_prime, hdvd, st.hnPrev_pos.ne'⟩)).false
  have hlt : divisorRatio s (st.nPrev * st.pCur) < a :=
    (divisorRatio_mul_prime_of_not_dvd st.hpCur_prime hndvd) ▸ st.hstep_lt
  exact (lt_nextPrime st.pCur).trans
    (lt_nextCandidatePrime hs (nextPrime st.pCur) (mul_pos st.hnPrev_pos st.hpCur_prime.pos) hlt)

private noncomputable def seqState {s a : ℝ} (hs : 0 < s) (hs_le : s ≤ 1)
    (ha : 1 < a) (ha_not : a ∉ posDivisorRange s) (T : PrimeThreshold) :
    ℕ → StepState s a T.Y
  | 0 => initStepState hs hs_le ha ha_not T.Y
  | k + 1 => nextStepState hs hs_le ha_not T (seqState hs hs_le ha ha_not T k)

end InductivePrimeSequence

section GrowthAndErrorEstimates

private lemma rpow_sub_rpow_le_of_le_one {s q p : ℝ} (hs_le : s ≤ 1)
    (hq : 0 < q) (hqp : q < p) :
    p ^ s - q ^ s ≤ q ^ (s - 1) * (p - q) := by
  have hfc : ContinuousOn (fun t : ℝ ↦ t ^ s) (Set.Icc q p) := fun t ht ↦
    (Real.hasDerivAt_rpow_const (Or.inl (hq.trans_le ht.1).ne')).continuousAt.continuousWithinAt
  have hfd : ∀ t ∈ Set.Ioo q p, HasDerivAt (fun t : ℝ ↦ t ^ s) (s * t ^ (s - 1)) t :=
    fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hq.trans ht.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ s)
    (fun t : ℝ ↦ s * t ^ (s - 1)) hqp hfc hfd
  have hpq_ne : p - q ≠ 0 := sub_ne_zero.mpr hqp.ne'
  have hdiff : p ^ s - q ^ s = s * c ^ (s - 1) * (p - q) := by
    rw [eq_div_iff hpq_ne] at hslope
    exact hslope.symm
  have hpow_le : c ^ (s - 1) ≤ q ^ (s - 1) :=
    Real.rpow_le_rpow_of_nonpos hq hc.1.le (by linarith)
  have hc_nonneg : 0 ≤ c ^ (s - 1) := Real.rpow_nonneg (hq.trans hc.1).le (s - 1)
  have hq_nonneg : 0 ≤ q ^ (s - 1) := Real.rpow_nonneg hq.le (s - 1)
  have hpq_nonneg : 0 ≤ p - q := sub_nonneg.mpr hqp.le
  calc
    p ^ s - q ^ s = s * c ^ (s - 1) * (p - q) := hdiff
    _ ≤ 1 * q ^ (s - 1) * (p - q) := by gcongr
    _ = q ^ (s - 1) * (p - q) := by rw [one_mul]

private lemma inv_rpow_sub_inv_rpow_lt {s q p : ℝ} (hs_le : s ≤ 1)
    (hq : 0 < q) (hqp : q < p) (hq_lo : (9 / 10 : ℝ) * p ≤ q)
    (hq_sub : p - p ^ (3 / 5 : ℝ) < q) :
    q ^ (-s) - p ^ (-s) < (10 / 9 : ℝ) * p ^ (-(s + 2 / 5)) := by
  have hp : 0 < p := hq.trans hqp
  have hqs : 0 < q ^ s := Real.rpow_pos_of_pos hq s
  have hps : 0 < p ^ s := Real.rpow_pos_of_pos hp s
  have hsub_eq : q ^ (-s) - p ^ (-s) = (p ^ s - q ^ s) / (q ^ s * p ^ s) := by
    rw [Real.rpow_neg hq.le s, Real.rpow_neg hp.le s]
    field_simp
  have hmvt : p ^ s - q ^ s ≤ q ^ (s - 1) * (p - q) :=
    rpow_sub_rpow_le_of_le_one hs_le hq hqp
  have hpq_lt : p - q < p ^ (3 / 5 : ℝ) := by linarith
  have hq_sm1_pos : 0 < q ^ (s - 1) := Real.rpow_pos_of_pos hq (s - 1)
  have hnum_lt : p ^ s - q ^ s < q ^ (s - 1) * p ^ (3 / 5 : ℝ) :=
    hmvt.trans_lt (mul_lt_mul_of_pos_left hpq_lt hq_sm1_pos)
  have hdiv_lt : (p ^ s - q ^ s) / (q ^ s * p ^ s) <
      (q ^ (s - 1) * p ^ (3 / 5 : ℝ)) / (q ^ s * p ^ s) :=
    div_lt_div_of_pos_right hnum_lt (mul_pos hqs hps)
  have hqs_split : q ^ s = q ^ (s - 1) * q := by
    simpa [sub_add_cancel] using Real.rpow_add hq (s - 1) 1
  have hq_simp : q ^ (s - 1) / q ^ s = q⁻¹ := by
    rw [hqs_split]
    field_simp
  have hp_simp : p ^ (3 / 5 : ℝ) / p ^ s = p ^ (3 / 5 - s) :=
    (Real.rpow_sub hp (3 / 5) s).symm
  have hsplit : (q ^ (s - 1) * p ^ (3 / 5 : ℝ)) / (q ^ s * p ^ s) =
      q⁻¹ * p ^ (3 / 5 - s) := by
    rw [← div_mul_div_comm, hq_simp, hp_simp]
  have hq_inv_le : q⁻¹ ≤ (10 / 9 : ℝ) * p⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div,
      show (10 / 9 : ℝ) * (1 / p) = (10 / 9) / p by ring, div_le_div_iff₀ hq hp]
    linarith
  have hp_inv : p⁻¹ = p ^ (-1 : ℝ) := (Real.rpow_neg_one p).symm
  have hp_merge : p ^ (-1 : ℝ) * p ^ (3 / 5 - s) = p ^ (-(s + 2 / 5)) := by
    rw [← Real.rpow_add hp (-1) (3 / 5 - s)]
    congr 1
    ring
  calc
    q ^ (-s) - p ^ (-s)
      = (p ^ s - q ^ s) / (q ^ s * p ^ s) := hsub_eq
    _ < (q ^ (s - 1) * p ^ (3 / 5 : ℝ)) / (q ^ s * p ^ s) := hdiv_lt
    _ = q⁻¹ * p ^ (3 / 5 - s) := hsplit
    _ ≤ ((10 / 9 : ℝ) * p⁻¹) * p ^ (3 / 5 - s) :=
        mul_le_mul_of_nonneg_right hq_inv_le (Real.rpow_nonneg hp.le _)
    _ = (10 / 9 : ℝ) * (p ^ (-1 : ℝ) * p ^ (3 / 5 - s)) := by rw [hp_inv]; ring
    _ = (10 / 9 : ℝ) * p ^ (-(s + 2 / 5)) := by rw [hp_merge]

private lemma seqState_step_bounds {s a : ℝ} (hs : 0 < s) (hs_le : s ≤ 1)
    (ha : 1 < a) (ha_not : a ∉ posDivisorRange s) (T : PrimeThreshold) (k : ℕ) :
    let st := seqState hs hs_le ha ha_not T k
    let stNext := seqState hs hs_le ha ha_not T (k + 1)
    (9 / 10 : ℝ) * (st.pCur : ℝ) ^ (s + 2 / 5) < (stNext.pCur : ℝ) ^ s ∧
      |divisorRatio s (st.nPrev * st.pCur) - a| ≤
        (2 * a) * (st.pCur : ℝ) ^ (-(s + 2 / 5)) := by
  intro st stNext
  have hnCur_eq : stNext.nPrev = st.nPrev * st.pCur := by
    change (nextStepState hs hs_le ha_not T st).nPrev = st.nPrev * st.pCur
    rfl
  have hndvd : ¬ st.pCur ∣ st.nPrev := fun hdvd ↦
    (st.hfactors_lt st.pCur
      (Nat.mem_primeFactors.mpr ⟨st.hpCur_prime, hdvd, st.hnPrev_pos.ne'⟩)).false
  have hnCur_ratio : divisorRatio s (st.nPrev * st.pCur) =
      divisorRatio s st.nPrev * (1 + (st.pCur : ℝ) ^ (-s)) :=
    divisorRatio_mul_prime_of_not_dvd st.hpCur_prime hndvd
  have hmul_lt : divisorRatio s st.nPrev * (1 + (st.pCur : ℝ) ^ (-s)) *
      (1 + (stNext.pCur : ℝ) ^ (-s)) <
      divisorRatio s st.nPrev * (1 + (prevPrime st.pCur : ℝ) ^ (-s)) := by
    have h1 := stNext.hstep_lt
    rw [hnCur_eq, hnCur_ratio] at h1
    exact h1.trans st.hprev_gt
  have hr_pos : 0 < divisorRatio s st.nPrev := divisorRatio_pos st.hnPrev_pos
  have h1_lt : (1 + (st.pCur : ℝ) ^ (-s)) * (1 + (stNext.pCur : ℝ) ^ (-s)) <
      1 + (prevPrime st.pCur : ℝ) ^ (-s) := by
    rw [mul_assoc] at hmul_lt
    exact lt_of_mul_lt_mul_left hmul_lt hr_pos.le
  have hp_pos : (0 : ℝ) < (st.pCur : ℝ) := Nat.cast_pos.mpr st.hpCur_prime.pos
  have hpNext_pos : (0 : ℝ) < (stNext.pCur : ℝ) := Nat.cast_pos.mpr stNext.hpCur_prime.pos
  have hmul_pos : 0 < (st.pCur : ℝ) ^ (-s) * (stNext.pCur : ℝ) ^ (-s) :=
    mul_pos (Real.rpow_pos_of_pos hp_pos (-s)) (Real.rpow_pos_of_pos hpNext_pos (-s))
  have hnext_neg_lt : (stNext.pCur : ℝ) ^ (-s) <
      (prevPrime st.pCur : ℝ) ^ (-s) - (st.pCur : ℝ) ^ (-s) := by
    nlinarith
  have hp_gt2 : 2 < st.pCur := by have := T.hY; have := st.hpCur_ge; omega
  have hprev_pos : (0 : ℝ) < (prevPrime st.pCur : ℝ) :=
    Nat.cast_pos.mpr (prevPrime_prime hp_gt2).pos
  have hprev_lt : (prevPrime st.pCur : ℝ) < (st.pCur : ℝ) :=
    Nat.cast_lt.mpr (prevPrime_lt hp_gt2)
  have hdiff_lt := inv_rpow_sub_inv_rpow_lt hs_le hprev_pos hprev_lt
    (T.hprev_lo st.pCur st.hpCur_ge) (T.hprev_sub st.pCur st.hpCur_ge)
  have hpNext_neg_bound : (stNext.pCur : ℝ) ^ (-s) <
      (10 / 9 : ℝ) * (st.pCur : ℝ) ^ (-(s + 2 / 5)) :=
    hnext_neg_lt.trans hdiff_lt
  refine ⟨?_, ?_⟩
  · have hinv := (inv_lt_inv₀
      (by positivity : 0 < (10 / 9 : ℝ) * (st.pCur : ℝ) ^ (-(s + 2 / 5)))
      (Real.rpow_pos_of_pos hpNext_pos (-s))).mpr hpNext_neg_bound
    have hrhs : ((stNext.pCur : ℝ) ^ (-s))⁻¹ = (stNext.pCur : ℝ) ^ s := by
      rw [Real.rpow_neg hpNext_pos.le s, inv_inv]
    have hlhs : ((10 / 9 : ℝ) * (st.pCur : ℝ) ^ (-(s + 2 / 5)))⁻¹ =
        (9 / 10 : ℝ) * (st.pCur : ℝ) ^ (s + 2 / 5) := by
      rw [mul_inv, Real.rpow_neg hp_pos.le (s + 2 / 5), inv_inv]
      norm_num
    rw [hrhs, hlhs] at hinv
    exact hinv
  · have hnCur_lt : divisorRatio s (st.nPrev * st.pCur) < a :=
      hnCur_ratio ▸ st.hstep_lt
    have habs : |divisorRatio s (st.nPrev * st.pCur) - a| =
        a - divisorRatio s (st.nPrev * st.pCur) := by
      rw [abs_of_neg (sub_neg.mpr hnCur_lt), neg_sub]
    have hprev_next : a < divisorRatio s (st.nPrev * st.pCur) *
        (1 + (prevPrime stNext.pCur : ℝ) ^ (-s)) :=
      hnCur_eq ▸ stNext.hprev_gt
    have hsub_lt1 : a - divisorRatio s (st.nPrev * st.pCur) <
        divisorRatio s (st.nPrev * st.pCur) * (prevPrime stNext.pCur : ℝ) ^ (-s) := by
      linarith
    have hprevNext_pos : 0 < (prevPrime stNext.pCur : ℝ) ^ (-s) := by
      have hpNext_gt2 : 2 < stNext.pCur := by have := T.hY; have := stNext.hpCur_ge; omega
      exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (prevPrime_prime hpNext_gt2).pos) (-s)
    have hsub_lt2 : divisorRatio s (st.nPrev * st.pCur) * (prevPrime stNext.pCur : ℝ) ^ (-s) <
        a * (prevPrime stNext.pCur : ℝ) ^ (-s) :=
      mul_lt_mul_of_pos_right hnCur_lt hprevNext_pos
    have hprevNext_le : (prevPrime stNext.pCur : ℝ) ^ (-s) ≤
        (10 / 9 : ℝ) * (stNext.pCur : ℝ) ^ (-s) :=
      prevPrime_rpow_neg_le hs hs_le stNext.hpCur_prime.pos (T.hprev_lo stNext.pCur stNext.hpCur_ge)
    have hp_neg_nonneg : 0 ≤ (st.pCur : ℝ) ^ (-(s + 2 / 5)) :=
      Real.rpow_nonneg hp_pos.le _
    exact (calc
      |divisorRatio s (st.nPrev * st.pCur) - a|
        = a - divisorRatio s (st.nPrev * st.pCur) := habs
      _ < a * (prevPrime stNext.pCur : ℝ) ^ (-s) := hsub_lt1.trans hsub_lt2
      _ ≤ a * ((10 / 9 : ℝ) * (stNext.pCur : ℝ) ^ (-s)) :=
          mul_le_mul_of_nonneg_left hprevNext_le (zero_lt_one.trans ha).le
      _ ≤ a * ((10 / 9 : ℝ) * ((10 / 9 : ℝ) * (st.pCur : ℝ) ^ (-(s + 2 / 5)))) := by
          gcongr
      _ = (100 / 81 : ℝ) * a * (st.pCur : ℝ) ^ (-(s + 2 / 5)) := by ring
      _ ≤ (2 * a) * (st.pCur : ℝ) ^ (-(s + 2 / 5)) := by
          have ha_pos : 0 < a := zero_lt_one.trans ha
          nlinarith).le

private lemma prod_range_succ_le_rpow {p : ℕ → ℝ} {β : ℝ} (hβ : 1 < β)
    (hp_gt1 : ∀ m, 1 < p m) (hstep : ∀ m, p m ^ β ≤ p (m + 1)) (t : ℕ) :
    (∏ i ∈ Finset.range (t + 1), p i) ≤ p t ^ (β / (β - 1)) := by
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have hp_pos : ∀ m, 0 < p m := fun m ↦ zero_lt_one.trans (hp_gt1 m)
  have hiter : ∀ d k : ℕ, p k ^ (β ^ d) ≤ p (k + d) := by
    intro d
    induction d with
    | zero =>
      intro k
      simp
    | succ d ih =>
      intro k
      rw [pow_succ, Real.rpow_mul (hp_pos k).le]
      have h1 : (p k ^ (β ^ d)) ^ β ≤ p (k + d) ^ β :=
        Real.rpow_le_rpow (Real.rpow_nonneg (hp_pos k).le _) (ih k) hβ_pos.le
      exact h1.trans (hstep (k + d))
  have hback : ∀ i : ℕ, i ≤ t → p i ≤ p t ^ ((β⁻¹) ^ (t - i)) := by
    intro i hit
    set d := t - i
    have hid : i + d = t := Nat.add_sub_of_le hit
    have hle : p i ^ (β ^ d) ≤ p t := hid ▸ hiter d i
    have hpow_pos : 0 < (β ^ d)⁻¹ := inv_pos.mpr (pow_pos hβ_pos d)
    have h2 : (p i ^ (β ^ d)) ^ (β ^ d)⁻¹ ≤ p t ^ (β ^ d)⁻¹ :=
      Real.rpow_le_rpow (Real.rpow_nonneg (hp_pos i).le _) hle hpow_pos.le
    rw [← Real.rpow_mul (hp_pos i).le, mul_inv_cancel₀ (pow_ne_zero d hβ_pos.ne'),
      Real.rpow_one, ← inv_pow] at h2
    exact h2
  have hprod_le : (∏ i ∈ Finset.range (t + 1), p i) ≤
      ∏ i ∈ Finset.range (t + 1), p t ^ ((β⁻¹) ^ (t - i)) := by
    refine Finset.prod_le_prod₀ (fun i _ ↦ (hp_pos i).le) fun i hi ↦ ?_
    exact hback i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have hprod_eq : (∏ i ∈ Finset.range (t + 1), p t ^ ((β⁻¹) ^ (t - i))) =
      p t ^ (∑ m ∈ Finset.range (t + 1), (β⁻¹) ^ m) := by
    rw [← Real.rpow_sum_of_pos (hp_pos t)]
    congr 1
    exact Finset.sum_range_reflect (fun m ↦ (β⁻¹) ^ m) (t + 1)
  have h1sub : 0 < 1 - β⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hβ)
  have hsum_le : ∑ m ∈ Finset.range (t + 1), (β⁻¹) ^ m ≤ β / (β - 1) := by
    have hgeom : (∑ m ∈ Finset.range (t + 1), (β⁻¹) ^ m) * (1 - β⁻¹) = 1 - (β⁻¹) ^ (t + 1) :=
      geom_sum_mul_neg (β⁻¹) (t + 1)
    have hpow_nonneg : 0 ≤ (β⁻¹) ^ (t + 1) := by positivity
    have hle1 : (∑ m ∈ Finset.range (t + 1), (β⁻¹) ^ m) * (1 - β⁻¹) ≤ 1 := by linarith
    have hid : (1 : ℝ) / (1 - β⁻¹) = β / (β - 1) := by
      have hne : β ≠ 0 := hβ_pos.ne'
      have hne1 : β - 1 ≠ 0 := sub_ne_zero.mpr hβ.ne'
      field_simp
    rw [← hid, le_div_iff₀ h1sub]
    exact hle1
  have hrpow_le : p t ^ (∑ m ∈ Finset.range (t + 1), (β⁻¹) ^ m) ≤ p t ^ (β / (β - 1)) :=
    Real.rpow_le_rpow_of_exponent_le (hp_gt1 t).le hsum_le
  exact hprod_le.trans (hprod_eq ▸ hrpow_le)

private lemma wolke_generalized_case3 {s a ε : ℝ} (hs : 0 < s) (hs_le : s ≤ 1)
    (ha : 1 < a) (ha_not : a ∉ posDivisorRange s) (hε : 0 < ε) (hε_lt : ε < 0.4 * s) :
    Set.Infinite {n : ℕ | 2 ≤ n ∧ |divisorRatio s n - a| ≤ 1 / (n : ℝ) ^ (0.4 * s - ε)} := by
  obtain ⟨T⟩ := nonempty_primeThreshold
  let st : ℕ → StepState s a T.Y := seqState hs hs_le ha ha_not T
  let pSeq : ℕ → ℕ := fun k ↦ (st k).pCur
  let nSeq : ℕ → ℕ := fun k ↦ (st k).nPrev * (st k).pCur
  have hnSeq_succ : ∀ k : ℕ, nSeq (k + 1) = nSeq k * pSeq (k + 1) := by
    intro k
    change (nextStepState hs hs_le ha_not T (st k)).nPrev * (st (k + 1)).pCur =
      ((st k).nPrev * (st k).pCur) * (st (k + 1)).pCur
    rfl
  have hp_strictMono : StrictMono pSeq :=
    strictMono_nat_of_lt_succ fun k ↦ nextStepState_pCur_gt hs hs_le ha_not T (st k)
  have hn_strictMono : StrictMono nSeq := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    rw [hnSeq_succ k]
    have hn_pos : 0 < nSeq k := mul_pos (st k).hnPrev_pos (st k).hpCur_prime.pos
    exact lt_mul_of_one_lt_right hn_pos (st (k + 1)).hpCur_prime.one_lt
  have hn_ge2 : ∀ k : ℕ, 2 ≤ nSeq k := fun k ↦ by
    have hn_pos : 0 < nSeq k := mul_pos (st k).hnPrev_pos (st k).hpCur_prime.pos
    have hp_ge2 : 2 ≤ pSeq k := (st k).hpCur_prime.two_le
    exact hp_ge2.trans (Nat.le_mul_of_pos_left _ (st k).hnPrev_pos)
  let δ : ℝ := ε / (2 * s)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 / 5 := by
    dsimp only [δ]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let β : ℝ := 1 + (2 / (5 * s)) * (1 - δ)
  let η : ℝ := (2 / (5 * s)) * δ
  have hη_pos : 0 < η := by positivity
  have hβ_gt1 : 1 < β := by
    have h1 : 0 < (2 / (5 * s)) * (1 - δ) := mul_pos (by positivity) (by linarith)
    dsimp only [β]
    linarith
  have hβ_pos : 0 < β := zero_lt_one.trans hβ_gt1
  have hp_tendsto : Tendsto (fun k : ℕ ↦ (pSeq k : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.cast_le.mpr (hp_strictMono.id_le k))
      tendsto_natCast_atTop_atTop
  have hη_tendsto : Tendsto (fun k : ℕ ↦ (pSeq k : ℝ) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη_pos).comp hp_tendsto
  have hconst_pos : 0 < (9 / 10 : ℝ) ^ s⁻¹ := Real.rpow_pos_of_pos (by norm_num) s⁻¹
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hη_tendsto (eventually_ge_atTop ((9 / 10 : ℝ) ^ s⁻¹)⁻¹))
  have hp_step_rpow : ∀ k : ℕ, K₀ ≤ k → (pSeq k : ℝ) ^ β ≤ (pSeq (k + 1) : ℝ) := by
    intro k hk
    have hstep_k := (seqState_step_bounds hs hs_le ha ha_not T k).1
    have hp_pos : (0 : ℝ) < (pSeq k : ℝ) := Nat.cast_pos.mpr (st k).hpCur_prime.pos
    have hp1_pos : (0 : ℝ) < (pSeq (k + 1) : ℝ) := Nat.cast_pos.mpr (st (k + 1)).hpCur_prime.pos
    have hrpow_le : ((9 / 10 : ℝ) * (pSeq k : ℝ) ^ (s + 2 / 5)) ^ s⁻¹ ≤
        ((pSeq (k + 1) : ℝ) ^ s) ^ s⁻¹ :=
      Real.rpow_le_rpow (by positivity) hstep_k.le (inv_pos.mpr hs).le
    have hrhs_eq : ((pSeq (k + 1) : ℝ) ^ s) ^ s⁻¹ = (pSeq (k + 1) : ℝ) := by
      rw [← Real.rpow_mul hp1_pos.le s s⁻¹, mul_inv_cancel₀ hs.ne', Real.rpow_one]
    have hlhs_eq : ((9 / 10 : ℝ) * (pSeq k : ℝ) ^ (s + 2 / 5)) ^ s⁻¹ =
        ((9 / 10 : ℝ) ^ s⁻¹ * (pSeq k : ℝ) ^ η) * (pSeq k : ℝ) ^ β := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hp_pos.le _),
        ← Real.rpow_mul hp_pos.le (s + 2 / 5) s⁻¹]
      have hexp : (s + 2 / 5) * s⁻¹ = η + β := by
        dsimp only [η, β, δ]
        field_simp
        ring
      rw [hexp, Real.rpow_add hp_pos η β]
      ring
    have hcoeff_ge : 1 ≤ (9 / 10 : ℝ) ^ s⁻¹ * (pSeq k : ℝ) ^ η := by
      have h1 := (inv_le_iff_one_le_mul₀ hconst_pos).mp (hK₀ k hk)
      simpa [mul_comm] using h1
    rw [hlhs_eq, hrhs_eq] at hrpow_le
    calc
      (pSeq k : ℝ) ^ β = 1 * (pSeq k : ℝ) ^ β := (one_mul _).symm
      _ ≤ ((9 / 10 : ℝ) ^ s⁻¹ * (pSeq k : ℝ) ^ η) * (pSeq k : ℝ) ^ β :=
          mul_le_mul_of_nonneg_right hcoeff_ge (Real.rpow_nonneg hp_pos.le β)
      _ ≤ (pSeq (k + 1) : ℝ) := hrpow_le
  have hn_bound : ∀ t : ℕ,
      (nSeq (K₀ + t) : ℝ) ≤ (nSeq K₀ : ℝ) * (pSeq (K₀ + t) : ℝ) ^ (β / (β - 1)) := by
    intro t
    have hprod_eq : ∀ m : ℕ, nSeq (K₀ + m) = nSeq K₀ * ∏ i ∈ Finset.range m, pSeq (K₀ + 1 + i) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [← add_assoc, hnSeq_succ (K₀ + m), ih, Finset.prod_range_succ, mul_assoc,
          show K₀ + m + 1 = K₀ + 1 + m by omega]
    rw [hprod_eq t, Nat.cast_mul, Nat.cast_prod]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp only [add_zero, Finset.range_zero, Finset.prod_empty, mul_one]
      have hpK₀_ge1 : (1 : ℝ) ≤ (pSeq K₀ : ℝ) := by
        exact_mod_cast (st K₀).hpCur_prime.one_lt.le
      have hexp_nonneg : 0 ≤ β / (β - 1) := div_nonneg hβ_pos.le (sub_pos.mpr hβ_gt1).le
      have hone_le : (1 : ℝ) ≤ (pSeq K₀ : ℝ) ^ (β / (β - 1)) :=
        Real.one_le_rpow hpK₀_ge1 hexp_nonneg
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) hone_le
    · obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
      have hkt_eq : K₀ + (t' + 1) = K₀ + 1 + t' := by omega
      rw [hkt_eq]
      have hprod_le := prod_range_succ_le_rpow (p := fun m ↦ (pSeq (K₀ + 1 + m) : ℝ))
        hβ_gt1 (fun m ↦ Nat.one_lt_cast.mpr (st (K₀ + 1 + m)).hpCur_prime.one_lt)
        (fun m ↦ hp_step_rpow (K₀ + 1 + m) (by omega)) t'
      exact mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
  let γ : ℝ := (β - 1) / β
  have hγ_pos : 0 < γ := div_pos (sub_pos.mpr hβ_gt1) hβ_pos
  have hγ_inv : (β / (β - 1)) * γ = 1 := by
    have hne : β ≠ 0 := hβ_pos.ne'
    have hne1 : β - 1 ≠ 0 := sub_ne_zero.mpr hβ_gt1.ne'
    dsimp only [γ]
    field_simp
  have hnK₀_pos : (0 : ℝ) < (nSeq K₀ : ℝ) :=
    Nat.cast_pos.mpr (mul_pos (st K₀).hnPrev_pos (st K₀).hpCur_prime.pos)
  let C : ℝ := 2 * a * ((nSeq K₀ : ℝ) ^ (-γ)) ^ (-(s + 2 / 5))
  let α : ℝ := (s + 2 / 5) * γ
  have herr_bound : ∀ t : ℕ,
      |divisorRatio s (nSeq (K₀ + t)) - a| ≤ C * (nSeq (K₀ + t) : ℝ) ^ (-α) := by
    intro t
    have hstep_err := (seqState_step_bounds hs hs_le ha ha_not T (K₀ + t)).2
    have hp_pos : (0 : ℝ) < (pSeq (K₀ + t) : ℝ) := Nat.cast_pos.mpr (st (K₀ + t)).hpCur_prime.pos
    have hn_pos : (0 : ℝ) < (nSeq (K₀ + t) : ℝ) :=
      Nat.cast_pos.mpr (mul_pos (st (K₀ + t)).hnPrev_pos (st (K₀ + t)).hpCur_prime.pos)
    have hdiv_le : (nSeq (K₀ + t) : ℝ) / (nSeq K₀ : ℝ) ≤
        (pSeq (K₀ + t) : ℝ) ^ (β / (β - 1)) :=
      (div_le_iff₀' hnK₀_pos).mpr (hn_bound t)
    have hrpow_ge : ((nSeq (K₀ + t) : ℝ) / (nSeq K₀ : ℝ)) ^ γ ≤ (pSeq (K₀ + t) : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hdiv_le hγ_pos.le
      have h2 : ((pSeq (K₀ + t) : ℝ) ^ (β / (β - 1))) ^ γ = (pSeq (K₀ + t) : ℝ) := by
        rw [← Real.rpow_mul hp_pos.le, hγ_inv, Real.rpow_one]
      exact h1.trans_eq h2
    have hsplit_lhs : ((nSeq (K₀ + t) : ℝ) / (nSeq K₀ : ℝ)) ^ γ =
        (nSeq K₀ : ℝ) ^ (-γ) * (nSeq (K₀ + t) : ℝ) ^ γ := by
      rw [Real.div_rpow hn_pos.le hnK₀_pos.le, div_eq_mul_inv, ← Real.rpow_neg hnK₀_pos.le γ,
        mul_comm]
    have hp_lo : (nSeq K₀ : ℝ) ^ (-γ) * (nSeq (K₀ + t) : ℝ) ^ γ ≤ (pSeq (K₀ + t) : ℝ) :=
      hsplit_lhs ▸ hrpow_ge
    have hp_neg_le : (pSeq (K₀ + t) : ℝ) ^ (-(s + 2 / 5)) ≤
        ((nSeq K₀ : ℝ) ^ (-γ) * (nSeq (K₀ + t) : ℝ) ^ γ) ^ (-(s + 2 / 5)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hp_lo (by linarith)
    have hsplit_neg : ((nSeq K₀ : ℝ) ^ (-γ) * (nSeq (K₀ + t) : ℝ) ^ γ) ^ (-(s + 2 / 5)) =
        ((nSeq K₀ : ℝ) ^ (-γ)) ^ (-(s + 2 / 5)) * (nSeq (K₀ + t) : ℝ) ^ (-α) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hnK₀_pos.le _) (Real.rpow_nonneg hn_pos.le _),
        ← Real.rpow_mul hn_pos.le γ (-(s + 2 / 5))]
      have hexp : γ * (-(s + 2 / 5)) = -α := by
        dsimp only [α]
        ring
      rw [hexp]
    have ha_pos : 0 < a := zero_lt_one.trans ha
    calc
      |divisorRatio s (nSeq (K₀ + t)) - a|
        ≤ (2 * a) * (pSeq (K₀ + t) : ℝ) ^ (-(s + 2 / 5)) := hstep_err
      _ ≤ (2 * a) * (((nSeq K₀ : ℝ) ^ (-γ)) ^ (-(s + 2 / 5)) *
          (nSeq (K₀ + t) : ℝ) ^ (-α)) :=
          mul_le_mul_of_nonneg_left (hp_neg_le.trans_eq hsplit_neg) (by positivity)
      _ = C * (nSeq (K₀ + t) : ℝ) ^ (-α) := by
          dsimp only [C]
          ring
  have hα_gt : 0.4 * s - ε < α := by
    have hβ_eq : β = (5 * s + 2 - 2 * δ) / (5 * s) := by
      dsimp only [β]
      field_simp
      ring
    have hden_pos : 0 < 5 * s + 2 - 2 * δ := by linarith
    have hγ_eq : γ = (2 * (1 - δ)) / (5 * s + 2 - 2 * δ) := by
      dsimp only [γ]
      rw [hβ_eq]
      field_simp
      ring
    have hα_eq : α = (2 / 5 : ℝ) * (1 - δ) * ((5 * s + 2) / (5 * s + 2 - 2 * δ)) := by
      dsimp only [α]
      rw [hγ_eq]
      ring
    have hfac_gt1 : 1 < (5 * s + 2) / (5 * s + 2 - 2 * δ) := by
      rw [one_lt_div hden_pos]
      linarith
    have h1d_pos : 0 < (2 / 5 : ℝ) * (1 - δ) := by linarith
    have hstep1 : (2 / 5 : ℝ) * (1 - δ) < α := by
      rw [hα_eq]
      exact lt_mul_of_one_lt_right h1d_pos hfac_gt1
    have hstep2 : (2 / 5 : ℝ) * s * (1 - δ) ≤ (2 / 5 : ℝ) * (1 - δ) := by
      have hmul : (2 / 5 : ℝ) * s * (1 - δ) = ((2 / 5 : ℝ) * (1 - δ)) * s := by ring
      rw [hmul]
      exact mul_le_of_le_one_right h1d_pos.le hs_le
    have hstep3 : (2 / 5 : ℝ) * s * (1 - δ) = (2 / 5 : ℝ) * s - ε / 5 := by
      dsimp only [δ]
      field_simp
    have hstep4 : (0.4 : ℝ) * s - ε < (2 / 5 : ℝ) * s - ε / 5 := by linarith
    linarith
  let η₂ : ℝ := α - (0.4 * s - ε)
  have hη₂_pos : 0 < η₂ := sub_pos.mpr hα_gt
  have hn_tendsto : Tendsto (fun t : ℕ ↦ (nSeq (K₀ + t) : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun t ↦ Nat.cast_le.mpr
      ((hn_strictMono.comp (fun _ _ h ↦ Nat.add_lt_add_left h K₀)).id_le t))
      tendsto_natCast_atTop_atTop
  have hn_pow_tendsto : Tendsto (fun t : ℕ ↦ (nSeq (K₀ + t) : ℝ) ^ η₂) atTop atTop :=
    (tendsto_rpow_atTop hη₂_pos).comp hn_tendsto
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hn_pow_tendsto (eventually_ge_atTop C))
  let seq : ℕ → ℕ := fun t ↦ nSeq (K₀ + (T₀ + t))
  have hseq_mono : StrictMono seq :=
    hn_strictMono.comp (fun _ _ h ↦ Nat.add_lt_add_left (Nat.add_lt_add_left h T₀) K₀)
  refine (Set.infinite_range_of_injective hseq_mono.injective).mono ?_
  rintro _ ⟨t, rfl⟩
  refine ⟨hn_ge2 _, ?_⟩
  have hn_pos : (0 : ℝ) < (seq t : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) (hn_ge2 (K₀ + (T₀ + t))))
  have hC_le : C ≤ (seq t : ℝ) ^ η₂ := hT₀ (T₀ + t) (Nat.le_add_right T₀ t)
  have hC_mul_le : C * (seq t : ℝ) ^ (-η₂) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hn_pos.le (-η₂))
    have h2 : (seq t : ℝ) ^ η₂ * (seq t : ℝ) ^ (-η₂) = 1 := by
      rw [← Real.rpow_add hn_pos η₂ (-η₂), add_neg_cancel, Real.rpow_zero]
    exact h1.trans_eq h2
  have hexp_split : -α = -η₂ + -(0.4 * s - ε) := by
    dsimp only [η₂]
    ring
  calc
    |divisorRatio s (seq t) - a|
      ≤ C * (seq t : ℝ) ^ (-α) := herr_bound (T₀ + t)
    _ = (C * (seq t : ℝ) ^ (-η₂)) * (seq t : ℝ) ^ (-(0.4 * s - ε)) := by
        rw [hexp_split, Real.rpow_add hn_pos (-η₂) (-(0.4 * s - ε))]
        ring
    _ ≤ 1 * (seq t : ℝ) ^ (-(0.4 * s - ε)) :=
        mul_le_mul_of_nonneg_right hC_mul_le (Real.rpow_nonneg hn_pos.le _)
    _ = 1 / (seq t : ℝ) ^ (0.4 * s - ε) := by
        rw [one_mul, Real.rpow_neg hn_pos.le (0.4 * s - ε), one_div]

end GrowthAndErrorEstimates

section MainTheorems

/-- For every real exponent $0 < s \le 1$, every $a \ge 1$, and every $\varepsilon > 0$, there
exist infinitely many integers $n \ge 2$ such that
$|f_s(n) - a| \le \frac{1}{n^{0.4 s - \varepsilon}}$. -/
theorem wolke_generalized_infinite_two_le {s : ℝ} (hs : 0 < s) (hs_le : s ≤ 1)
    {a : ℝ} (ha : 1 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    Set.Infinite {n : ℕ | 2 ≤ n ∧ |divisorRatio s n - a| ≤ 1 / (n : ℝ) ^ (0.4 * s - ε)} := by
  by_cases ha_mem : a ∈ posDivisorRange s
  · set δ : ℝ := min ε (s / 2)
    have hδ : 0 < δ := lt_min hε (half_pos hs)
    refine (wolke_on_range_sub_eps_two_le hs ha_mem hδ).mono ?_
    rintro n ⟨hn2, hle⟩
    refine ⟨hn2, hle.trans ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hexp_le : 0.4 * s - ε ≤ s - δ := by
      have hδ_le : δ ≤ ε := min_le_left ε (s / 2)
      linarith
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn_pos _)
      (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le)
  · have ha_gt : 1 < a := by
      refine lt_of_le_of_ne ha ?_
      rintro rfl
      exact ha_mem (one_mem_posDivisorRange s)
    by_cases hε_ge : 0.4 * s ≤ ε
    · have hinf : ({n : ℕ | 0 < n ∧ |divisorRatio s n - a| < 1} \
          (Finset.range 2 : Set ℕ)).Infinite :=
        (global_density_infinite hs hs_le ha one_pos).sdiff (Finset.finite_toSet _)
      refine hinf.mono ?_
      intro n hn
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range, not_lt] at hn
      have hn2 : 2 ≤ n := hn.2
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hrpow_le : (n : ℝ) ^ (0.4 * s - ε) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith : 0.4 * s - ε ≤ 0)
      have hone_le : 1 ≤ 1 / (n : ℝ) ^ (0.4 * s - ε) := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _), one_mul]
        exact hrpow_le
      exact ⟨hn2, hn.1.2.le.trans hone_le⟩
    · exact wolke_generalized_case3 hs hs_le ha_gt ha_mem hε (lt_of_not_ge hε_ge)

/-- For every real exponent $0 < s \le 1$, every $a \ge 1$, and every $\varepsilon > 0$, there
exist infinitely many positive integers $n$ such that
$|f_s(n) - a| \le \frac{1}{n^{0.4 s - \varepsilon}}$. -/
theorem wolke_generalized_infinite {s : ℝ} (hs : 0 < s) (hs_le : s ≤ 1)
    {a : ℝ} (ha : 1 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    Set.Infinite {n : ℕ | 0 < n ∧ |divisorRatio s n - a| ≤ 1 / (n : ℝ) ^ (0.4 * s - ε)} := by
  refine (wolke_generalized_infinite_two_le hs hs_le ha hε).mono ?_
  rintro n ⟨hn2, hle⟩
  exact ⟨by omega, hle⟩

/-- For every real exponent $0 < s \le 1$, every $a \ge 1$, and every $\varepsilon > 0$, there
exist infinitely many integers $n \ge 2$ such that
$|f_s(n) - a| \le \frac{1}{n^{(2/5) s - \varepsilon}}$. -/
theorem wolke_generalized_infinite_two_fifths_two_le {s : ℝ} (hs : 0 < s) (hs_le : s ≤ 1)
    {a : ℝ} (ha : 1 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    Set.Infinite {n : ℕ | 2 ≤ n ∧ |divisorRatio s n - a| ≤ 1 / (n : ℝ) ^ (2 / 5 * s - ε)} := by
  have heq : (2 / 5 : ℝ) * s - ε = 0.4 * s - ε := by norm_num
  simpa only [heq] using wolke_generalized_infinite_two_le hs hs_le ha hε

/-- For every real exponent $0 < s \le 1$, every $a \ge 1$, and every $\varepsilon > 0$, there
exist infinitely many positive integers $n$ such that
$|f_s(n) - a| \le \frac{1}{n^{(2/5) s - \varepsilon}}$. -/
theorem wolke_generalized_infinite_two_fifths {s : ℝ} (hs : 0 < s) (hs_le : s ≤ 1)
    {a : ℝ} (ha : 1 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    Set.Infinite {n : ℕ | 0 < n ∧ |divisorRatio s n - a| ≤ 1 / (n : ℝ) ^ (2 / 5 * s - ε)} := by
  have heq : (2 / 5 : ℝ) * s - ε = 0.4 * s - ε := by norm_num
  simpa only [heq] using wolke_generalized_infinite hs hs_le ha hε

/-- For every $a \ge 1$ and every $\varepsilon > 0$, there exist infinitely many integers $n \ge 2$
such that $|f_1(n) - a| \le \frac{1}{n^{0.4 - \varepsilon}}$. -/
theorem wolke_one_infinite_two_le {a : ℝ} (ha : 1 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    Set.Infinite {n : ℕ | 2 ≤ n ∧ |divisorRatio 1 n - a| ≤ 1 / (n : ℝ) ^ (0.4 - ε)} := by
  simpa only [mul_one] using wolke_generalized_infinite_two_le zero_lt_one le_rfl ha hε

/-- For every $a \ge 1$ and every $\varepsilon > 0$, there exist infinitely many positive integers
$n$ such that $|f_1(n) - a| \le \frac{1}{n^{0.4 - \varepsilon}}$. -/
theorem wolke_one_infinite {a : ℝ} (ha : 1 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    Set.Infinite {n : ℕ | 0 < n ∧ |divisorRatio 1 n - a| ≤ 1 / (n : ℝ) ^ (0.4 - ε)} := by
  simpa only [mul_one] using wolke_generalized_infinite zero_lt_one le_rfl ha hε

/-- For every $a \ge 1$ and every $\varepsilon > 0$, there exist infinitely many positive integers
$n$ such that $|f_1(n) - a| \le \frac{1}{n^{2/5 - \varepsilon}}$. -/
theorem wolke_one_infinite_two_fifths {a : ℝ} (ha : 1 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    Set.Infinite {n : ℕ | 0 < n ∧ |divisorRatio 1 n - a| ≤ 1 / (n : ℝ) ^ (2 / 5 - ε)} := by
  simpa only [mul_one] using wolke_generalized_infinite_two_fifths zero_lt_one le_rfl ha hε

end MainTheorems

end Papers.arxiv_2406_03497
