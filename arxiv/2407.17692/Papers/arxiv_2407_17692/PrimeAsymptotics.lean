module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Arithmetic and
   $k$-maximality of the cyclic free magma", arXiv:2407.17692 (v1),
   https://arxiv.org/abs/2407.17692, DOI: https://doi.org/10.1007/s00012-019-0608-2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17692.FactorTuples

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Closed-Form Prime Counts and Asymptotic Density in the Cyclic Free Magma

This module formalizes closed-form formulas for $\Pi_{p^k}, \Pi_{pq}, \Pi_{p^2},
\Pi_{p^2 q}, \Pi_{pqr}, \Pi_{p^3}$, the OEIS `A035010` initial table $\Pi_1, \dots,
\Pi_{13}$, and the asymptotic abundance theorem $\lim_{n \to \infty} \Pi_n / c_n = 1$ in
Section 3 of Carles Cardó, *Arithmetic and $k$-maximality of the
cyclic free magma* (`arXiv:2407.17692v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_17692.FreeAddMagma.posCompositions`,
  `FreeAddMagma.primeCount_pow_of_prime`, `FreeAddMagma.primeCount_mul_primes`,
  `FreeAddMagma.primeCount_sq_of_prime`, `FreeAddMagma.primeCount_sq_mul_primes`,
  `FreeAddMagma.primeCount_mul_three_primes`, `FreeAddMagma.primeCount_cube_of_prime`
- `FreeAddMagma.primeCount_two`, `FreeAddMagma.primeCount_three`, `FreeAddMagma.primeCount_four`,
  `FreeAddMagma.primeCount_five`, `FreeAddMagma.primeCount_six`, `FreeAddMagma.primeCount_seven`,
  `FreeAddMagma.primeCount_eight`, `FreeAddMagma.primeCount_nine`, `FreeAddMagma.primeCount_ten`,
  `FreeAddMagma.primeCount_eleven`, `FreeAddMagma.primeCount_twelve`,
  `FreeAddMagma.primeCount_thirteen`
- `Papers.arxiv_2407_17692.FreeAddMagma.tendsto_primeCount_div_catalan`

## Source correspondence

- `\label{CountingPrimes}`: `FreeAddMagma.primeCount_pow_of_prime`,
  `FreeAddMagma.primeCount_mul_primes`, `FreeAddMagma.primeCount_sq_of_prime`,
  `FreeAddMagma.primeCount_sq_mul_primes`, `FreeAddMagma.primeCount_mul_three_primes`,
  `FreeAddMagma.primeCount_cube_of_prime`, `FreeAddMagma.primeCount_thirteen`,
  `FreeAddMagma.tendsto_primeCount_div_catalan`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Papers.arxiv_2407_17692.FreeAddMagma

namespace Papers.arxiv_2407_17692

namespace FreeAddMagma
open _root_.FreeAddMagma

/-! ### Part 3: Closed-form prime-counting formulas and initial OEIS `A035010` values -/

section ClosedFormExamplesAndTable

/-- Finite set of compositions of `k` into `s` strictly positive natural-number parts `a i ≥ 1`
with `∑ i, a i = k`. -/
def posCompositions (s k : ℕ) : Finset (Fin s → ℕ) :=
  (Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 k).filter fun a ↦ ∑ i, a i = k

theorem posCompositions_def (s k : ℕ) :
    posCompositions s k =
      (Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 k).filter fun a ↦ ∑ i, a i = k := rfl

@[simp, grind =]
theorem mem_posCompositions {s k : ℕ} {a : Fin s → ℕ} :
    a ∈ posCompositions s k ↔ (∀ i, 1 ≤ a i) ∧ ∑ i, a i = k := by
  simp only [posCompositions_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun ⟨ha, hsum⟩ ↦ ⟨fun i ↦ (ha i).1, hsum⟩,
    fun ⟨ha, hsum⟩ ↦ ⟨fun i ↦ ⟨ha i, ?_⟩, hsum⟩⟩
  rw [← hsum]
  exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (a j)) (Finset.mem_univ i)

/-- Closed-form prime-tree count at the square of a prime: $\Pi_{p^2} = c_{p^2} - c_p^2$. -/
theorem primeCount_sq_of_prime {p : ℕ} (hp : Nat.Prime p) :
    (primeCount (p ^ 2) : ℤ) = (magmaCatalan (p ^ 2) : ℤ) - (magmaCatalan p : ℤ) ^ 2 := by
  have hp2 : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
  rw [natCast_primeCount_eq_sub_sum hp2]
  have hdiv : (Nat.divisors (p ^ 2)).filter (fun d ↦ 1 < d ∧ d < p ^ 2) = {p} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors_prime_pow hp, Finset.mem_singleton]
    refine ⟨?_, fun hd ↦ ?_⟩
    · rintro ⟨⟨j, hj, rfl⟩, hd1, hdp2⟩
      have hj0 : j ≠ 0 := by rintro rfl; simp at hd1
      have hj2 : j ≠ 2 := by rintro rfl; exact lt_irrefl _ hdp2
      have hj1 : j = 1 := by omega
      rw [hj1, pow_one]
    · subst d
      exact ⟨⟨1, by decide, (pow_one p).symm⟩, hp.one_lt, by nlinarith [hp.two_le]⟩
  have hquot : p ^ 2 / p = p := by rw [sq, Nat.mul_div_cancel_left p hp.pos]
  rw [hdiv, Finset.sum_singleton, primeCount_eq_magmaCatalan_of_prime hp, hquot]
  ring

/-- Closed-form prime-tree count at the cube of a prime:
$\Pi_{p^3} = c_{p^3} - 2 c_p c_{p^2} + c_p^3$. -/
theorem primeCount_cube_of_prime {p : ℕ} (hp : Nat.Prime p) :
    (primeCount (p ^ 3) : ℤ) =
      (magmaCatalan (p ^ 3) : ℤ) - 2 * (magmaCatalan p : ℤ) * (magmaCatalan (p ^ 2) : ℤ) +
        (magmaCatalan p : ℤ) ^ 3 := by
  have hp3 : 1 < p ^ 3 := one_lt_pow₀ hp.one_lt (by decide)
  rw [natCast_primeCount_eq_sub_sum hp3]
  have hp_lt_p2 : p < p ^ 2 := by nlinarith [hp.two_le]
  have hp2_lt_p3 : p ^ 2 < p ^ 3 := by
    rw [pow_succ]; have := pow_pos hp.pos 2; nlinarith [hp.two_le]
  have hdiv : (Nat.divisors (p ^ 3)).filter (fun d ↦ 1 < d ∧ d < p ^ 3) = {p, p ^ 2} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors_prime_pow hp, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨?_, fun hd ↦ ?_⟩
    · rintro ⟨⟨j, hj, rfl⟩, hd1, hdp3⟩
      have hj0 : j ≠ 0 := by rintro rfl; simp at hd1
      have hj3 : j ≠ 3 := by rintro rfl; exact lt_irrefl _ hdp3
      rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
      · exact Or.inl (pow_one p)
      · exact Or.inr rfl
    · rcases hd with hd | hd <;> subst d
      · exact ⟨⟨1, by decide, (pow_one p).symm⟩, hp.one_lt, hp_lt_p2.trans hp2_lt_p3⟩
      · exact ⟨⟨2, by decide, rfl⟩, hp.one_lt.trans hp_lt_p2, hp2_lt_p3⟩
  have hq1 : p ^ 3 / p = p ^ 2 := by rw [pow_succ', Nat.mul_div_cancel_left _ hp.pos]
  have hq2 : p ^ 3 / p ^ 2 = p := by rw [pow_succ, Nat.mul_div_cancel_left _ (pow_pos hp.pos 2)]
  rw [hdiv, Finset.sum_pair hp_lt_p2.ne, primeCount_eq_magmaCatalan_of_prime hp,
    primeCount_sq_of_prime hp, hq1, hq2]
  ring

/-- Closed-form alternating composition sum for $\Pi_{p^k}$ at a prime power (`Nat.Prime p`,
`1 ≤ k`):
$$\Pi_{p^k} = \sum_{s=1}^k (-1)^{s+1}
  \sum_{\substack{a_1 + \dots + a_s = k \\ a_i \ge 1}} c_{p^{a_1}} \cdots c_{p^{a_s}}.$$ -/
theorem primeCount_pow_of_prime {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) :
    (primeCount (p ^ k) : ℤ) =
      ∑ s ∈ Finset.Icc 1 k,
        (-1 : ℤ) ^ (s + 1) *
          ∑ a ∈ posCompositions s k, ∏ i, (magmaCatalan (p ^ a i) : ℤ) := by
  have hpk : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
  rw [primeCount_eq_altSum_factorTuples hpk, hp.primeFactorsList_pow k, List.length_replicate]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  symm
  refine Finset.sum_bij (fun a _ i ↦ p ^ a i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro a ha
    rw [mem_posCompositions] at ha
    rw [mem_factorTuples]
    exact ⟨fun i ↦ one_lt_pow₀ hp.one_lt (by have := ha.1 i; omega),
      by rw [Finset.prod_pow_eq_pow_sum, ha.2]⟩
  · intro a₁ _ a₂ _ heq
    exact funext fun i ↦ Nat.pow_right_injective hp.two_le (congrFun heq i)
  · intro m hm
    rw [mem_factorTuples] at hm
    rcases hm with ⟨hm_gt, hprod⟩
    let a : Fin s → ℕ := fun i ↦ (m i).primeFactorsList.length
    have hma : ∀ i, p ^ a i = m i := fun i ↦ by
      have hdvd : m i ∣ p ^ k := hprod ▸ Finset.dvd_prod_of_mem m (Finset.mem_univ i)
      obtain ⟨j, _, hmj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      have hai : a i = j := by dsimp [a]; rw [hmj, hp.primeFactorsList_pow j, List.length_replicate]
      rw [hai, hmj]
    have ha_ge : ∀ i, 1 ≤ a i := fun i ↦
      List.length_pos_iff_ne_nil.mpr ((Nat.primeFactorsList_ne_nil (m i)).mpr (hm_gt i))
    have ha_sum : ∑ i, a i = k :=
      Nat.pow_right_injective hp.two_le
        (by dsimp only; rw [← Finset.prod_pow_eq_pow_sum]; simpa only [hma] using hprod)
    exact ⟨a, mem_posCompositions.mpr ⟨ha_ge, ha_sum⟩, funext hma⟩

private lemma dvd_mul_of_coprime_iff {a b d : ℕ} (hab : a.Coprime b) :
    d ∣ a * b ↔ ∃ u v, u ∣ a ∧ v ∣ b ∧ d = u * v :=
  ⟨fun hd ↦ ⟨d.gcd a, d.gcd b, Nat.gcd_dvd_right d a, Nat.gcd_dvd_right d b,
      ((Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hab).mpr hd).symm⟩,
    fun ⟨_, _, hu, hv, hd⟩ ↦ hd ▸ Nat.mul_dvd_mul hu hv⟩

/-- Closed-form prime-tree count at the product of two distinct primes:
$\Pi_{pq} = c_{pq} - 2 c_p c_q$. -/
theorem primeCount_mul_primes {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) :
    (primeCount (p * q) : ℤ) =
      (magmaCatalan (p * q) : ℤ) - 2 * (magmaCatalan p : ℤ) * (magmaCatalan q : ℤ) := by
  have hpq_gt : 1 < p * q := by nlinarith [hp.two_le, hq.two_le]
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  rw [natCast_primeCount_eq_sub_sum hpq_gt]
  have hdiv : (Nat.divisors (p * q)).filter (fun d ↦ 1 < d ∧ d < p * q) = {p, q} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun hd ↦ ?_⟩
    · rintro ⟨⟨hdvd, _⟩, hd1, hdpq⟩
      obtain ⟨u, v, hu, hv, rfl⟩ := (dvd_mul_of_coprime_iff hcop).mp hdvd
      rcases hp.eq_one_or_self_of_dvd u hu with rfl | hu' <;>
        rcases hq.eq_one_or_self_of_dvd v hv with rfl | hv'
      · omega
      · exact Or.inr (by rw [hv', Nat.one_mul])
      · exact Or.inl (by rw [hu', Nat.mul_one])
      · rw [hu', hv'] at hdpq; exact (lt_irrefl _ hdpq).elim
    · rcases hd with hd | hd <;> subst d
      · exact ⟨⟨dvd_mul_right p q, by omega⟩, hp.one_lt, by nlinarith [hp.two_le, hq.two_le]⟩
      · exact ⟨⟨dvd_mul_left q p, by omega⟩, hq.one_lt, by nlinarith [hp.two_le, hq.two_le]⟩
  rw [hdiv, Finset.sum_pair hpq, primeCount_eq_magmaCatalan_of_prime hp,
    primeCount_eq_magmaCatalan_of_prime hq, Nat.mul_div_cancel_left q hp.pos,
    Nat.mul_div_cancel p hq.pos]
  ring

/-- Closed-form prime-tree count at `p ^ 2 * q` for distinct primes `p ≠ q`:
$\Pi_{p^2 q} = c_{p^2 q} - 2(c_p c_{pq} + c_q c_{p^2}) + 3 c_p^2 c_q$. -/
theorem primeCount_sq_mul_primes {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) :
    (primeCount (p ^ 2 * q) : ℤ) =
      (magmaCatalan (p ^ 2 * q) : ℤ) -
        2 * ((magmaCatalan p : ℤ) * (magmaCatalan (p * q) : ℤ) +
          (magmaCatalan q : ℤ) * (magmaCatalan (p ^ 2) : ℤ)) +
        3 * (magmaCatalan p : ℤ) ^ 2 * (magmaCatalan q : ℤ) := by
  have hp2 : 4 ≤ p ^ 2 := by nlinarith [hp.two_le]
  have hn_gt : 1 < p ^ 2 * q := by nlinarith [hq.two_le]
  have hcop : (p ^ 2).Coprime q := ((Nat.coprime_primes hp hq).mpr hpq).pow_left 2
  rw [natCast_primeCount_eq_sub_sum hn_gt]
  have hdiv :
      (Nat.divisors (p ^ 2 * q)).filter (fun d ↦ 1 < d ∧ d < p ^ 2 * q) =
        {p, p ^ 2, q, p * q} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun hd ↦ ?_⟩
    · rintro ⟨⟨hdvd, _⟩, hd1, hdlt⟩
      obtain ⟨u, v, hu, hv, rfl⟩ := (dvd_mul_of_coprime_iff hcop).mp hdvd
      obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hu
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
        rcases hq.eq_one_or_self_of_dvd v hv with rfl | rfl <;>
        first | (simp at hd1; done) | (simp; done) | exact (lt_irrefl _ hdlt).elim
    · have hp_ge := hp.two_le; have hq_ge := hq.two_le
      rcases hd with hd | hd | hd | hd <;> subst d
      · exact ⟨⟨⟨p * q, by ring⟩, by omega⟩, hp.one_lt, by nlinarith⟩
      · exact ⟨⟨dvd_mul_right (p ^ 2) q, by omega⟩, by omega, by nlinarith⟩
      · exact ⟨⟨dvd_mul_left q (p ^ 2), by omega⟩, hq.one_lt, by nlinarith⟩
      · exact ⟨⟨⟨p, by ring⟩, by omega⟩, by nlinarith, by nlinarith⟩
  have hp_ne_p2 : p ≠ p ^ 2 := by nlinarith [hp.two_le]
  have hp_ne_pq : p ≠ p * q := by nlinarith [hp.two_le, hq.two_le]
  have hp2_ne_q : p ^ 2 ≠ q := fun h ↦
    (hq.eq_one_or_self_of_dvd p (h ▸ dvd_pow_self p (by decide))).elim hp.ne_one hpq
  have hp2_ne_pq : p ^ 2 ≠ p * q := fun h ↦
    hpq (Nat.eq_of_mul_eq_mul_left hp.pos (by simpa [sq] using h))
  have hq_ne_pq : q ≠ p * q := by nlinarith [hp.two_le, hq.two_le]
  rw [hdiv, Finset.sum_insert (by simp [hp_ne_p2, hpq, hp_ne_pq]),
    Finset.sum_insert (by simp [hp2_ne_q, hp2_ne_pq]), Finset.sum_pair hq_ne_pq]
  have hq_p : p ^ 2 * q / p = p * q := by
    rw [show p ^ 2 * q = p * (p * q) by ring, Nat.mul_div_cancel_left _ hp.pos]
  have hq_p2 : p ^ 2 * q / p ^ 2 = q := Nat.mul_div_cancel_left q (pow_pos hp.pos 2)
  have hq_q : p ^ 2 * q / q = p ^ 2 := Nat.mul_div_cancel (p ^ 2) hq.pos
  have hq_pq : p ^ 2 * q / (p * q) = p := by
    rw [show p ^ 2 * q = p * q * p by ring, Nat.mul_div_cancel_left _ (Nat.mul_pos hp.pos hq.pos)]
  rw [hq_p, hq_p2, hq_q, hq_pq, primeCount_eq_magmaCatalan_of_prime hp,
    primeCount_sq_of_prime hp, primeCount_eq_magmaCatalan_of_prime hq,
    primeCount_mul_primes hp hq hpq]
  ring

/-- Closed-form prime-tree count at the product of three pairwise distinct primes `p, q, r`:
$\Pi_{pqr} = c_{pqr} - 2(c_p c_{qr} + c_q c_{pr} + c_r c_{pq}) + 6 c_p c_q c_r$. -/
theorem primeCount_mul_three_primes {p q r : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hr : Nat.Prime r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (primeCount (p * q * r) : ℤ) =
      (magmaCatalan (p * q * r) : ℤ) -
        2 * ((magmaCatalan p : ℤ) * (magmaCatalan (q * r) : ℤ) +
          (magmaCatalan q : ℤ) * (magmaCatalan (p * r) : ℤ) +
          (magmaCatalan r : ℤ) * (magmaCatalan (p * q) : ℤ)) +
        6 * (magmaCatalan p : ℤ) * (magmaCatalan q : ℤ) * (magmaCatalan r : ℤ) := by
  have hcop_pq : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have hcop_pr : p.Coprime r := (Nat.coprime_primes hp hr).mpr hpr
  have hcop_qr : q.Coprime r := (Nat.coprime_primes hq hr).mpr hqr
  have hcop_pqr : (p * q).Coprime r := hcop_pr.mul_left hcop_qr
  have hpq4 : 4 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
  have hpr4 : 4 ≤ p * r := Nat.mul_le_mul hp.two_le hr.two_le
  have hqr4 : 4 ≤ q * r := Nat.mul_le_mul hq.two_le hr.two_le
  rw [natCast_primeCount_eq_sub_sum (by nlinarith [hr.two_le])]
  have hdiv :
      (Nat.divisors (p * q * r)).filter (fun d ↦ 1 < d ∧ d < p * q * r) =
        {p, q, r, p * q, p * r, q * r} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun hd ↦ ?_⟩
    · rintro ⟨⟨hdvd, _⟩, hd1, hdlt⟩
      obtain ⟨w, c, hw, hc, rfl⟩ := (dvd_mul_of_coprime_iff hcop_pqr).mp hdvd
      obtain ⟨a, b, ha, hb, rfl⟩ := (dvd_mul_of_coprime_iff hcop_pq).mp hw
      rcases hp.eq_one_or_self_of_dvd a ha with rfl | rfl <;>
        rcases hq.eq_one_or_self_of_dvd b hb with rfl | rfl <;>
        rcases hr.eq_one_or_self_of_dvd c hc with rfl | rfl <;>
        first | (simp at hd1; done) | (simp; done) | exact (lt_irrefl _ hdlt).elim
    · have hp2 := hp.two_le; have hq2 := hq.two_le; have hr2 := hr.two_le
      have hpqr_ne : p * q * r ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos)
      rcases hd with hd | hd | hd | hd | hd | hd <;> subst d
      · exact ⟨⟨⟨q * r, by ring⟩, hpqr_ne⟩, hp.one_lt, by rw [Nat.mul_assoc]; nlinarith⟩
      · exact ⟨⟨⟨p * r, by ring⟩, hpqr_ne⟩, hq.one_lt,
          by rw [show p * q * r = q * (p * r) by ring]; nlinarith⟩
      · exact ⟨⟨⟨p * q, by ring⟩, hpqr_ne⟩, hr.one_lt, by nlinarith⟩
      · exact ⟨⟨dvd_mul_right (p * q) r, hpqr_ne⟩, by omega, by nlinarith⟩
      · exact ⟨⟨⟨q, by ring⟩, hpqr_ne⟩, by omega,
          by rw [show p * q * r = p * r * q by ring]; nlinarith⟩
      · exact ⟨⟨⟨p, by ring⟩, hpqr_ne⟩, by omega, by rw [Nat.mul_assoc]; nlinarith⟩
  have prime_ne_mul : ∀ {x y z : ℕ}, Nat.Prime x → Nat.Prime y → Nat.Prime z → x ≠ y * z := by
    intro x y z hx hy hz h
    rcases hx.eq_one_or_self_of_dvd y ⟨z, h⟩ with rfl | rfl
    · exact hy.ne_one rfl
    · exact hz.ne_one (Nat.eq_of_mul_eq_mul_left hx.pos (by simpa using h.symm))
  have hp_mem : p ∉ ({q, r, p * q, p * r, q * r} : Finset ℕ) := by
    simp [hpq, hpr, prime_ne_mul hp hp hq, prime_ne_mul hp hp hr, prime_ne_mul hp hq hr]
  have hq_mem : q ∉ ({r, p * q, p * r, q * r} : Finset ℕ) := by
    simp [hqr, prime_ne_mul hq hp hq, prime_ne_mul hq hp hr, prime_ne_mul hq hq hr]
  have hr_mem : r ∉ ({p * q, p * r, q * r} : Finset ℕ) := by
    simp [prime_ne_mul hr hp hq, prime_ne_mul hr hp hr, prime_ne_mul hr hq hr]
  have hpq_ne_pr : p * q ≠ p * r := fun h ↦ hqr (Nat.eq_of_mul_eq_mul_left hp.pos h)
  have hpq_ne_qr : p * q ≠ q * r := fun h ↦
    hpr (Nat.eq_of_mul_eq_mul_right hq.pos (by simpa [Nat.mul_comm] using h))
  have hpr_ne_qr : p * r ≠ q * r := fun h ↦ hpq (Nat.eq_of_mul_eq_mul_right hr.pos h)
  rw [hdiv, Finset.sum_insert hp_mem, Finset.sum_insert hq_mem, Finset.sum_insert hr_mem,
    Finset.sum_insert (by simp [hpq_ne_pr, hpq_ne_qr]), Finset.sum_pair hpr_ne_qr]
  have hdiv_p : p * q * r / p = q * r := by rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
  have hdiv_q : p * q * r / q = p * r := by
    rw [show p * q * r = q * (p * r) by ring, Nat.mul_div_cancel_left _ hq.pos]
  have hdiv_r : p * q * r / r = p * q := Nat.mul_div_cancel (p * q) hr.pos
  have hdiv_pq : p * q * r / (p * q) = r :=
    Nat.mul_div_cancel_left r (Nat.mul_pos hp.pos hq.pos)
  have hdiv_pr : p * q * r / (p * r) = q := by
    rw [show p * q * r = p * r * q by ring, Nat.mul_div_cancel_left _ (Nat.mul_pos hp.pos hr.pos)]
  have hdiv_qr : p * q * r / (q * r) = p := by
    rw [Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.mul_pos hq.pos hr.pos)]
  rw [hdiv_p, hdiv_q, hdiv_r, hdiv_pq, hdiv_pr, hdiv_qr,
    primeCount_eq_magmaCatalan_of_prime hp, primeCount_eq_magmaCatalan_of_prime hq,
    primeCount_eq_magmaCatalan_of_prime hr, primeCount_mul_primes hp hq hpq,
    primeCount_mul_primes hp hr hpr, primeCount_mul_primes hq hr hqr]
  ring

private lemma succ_add_one_mul_catalan_succ (n : ℕ) :
    (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
  rw [succ_mul_catalan_eq_centralBinom (n + 1), ← Nat.mul_right_inj (Nat.succ_ne_zero n)]
  calc
    (n + 1) * (n + 1).centralBinom = 2 * (2 * n + 1) * n.centralBinom :=
      Nat.succ_mul_centralBinom_succ n
    _ = 2 * (2 * n + 1) * ((n + 1) * catalan n) := by rw [succ_mul_catalan_eq_centralBinom n]
    _ = (n + 1) * (2 * (2 * n + 1) * catalan n) := by ring

private lemma catalan_succ_of_eq {n c c' : ℕ} (hc : catalan n = c)
    (h : (n + 2) * c' = 2 * (2 * n + 1) * c) : catalan (n + 1) = c' :=
  Nat.eq_of_mul_eq_mul_left (by omega : 0 < n + 2)
    (by rw [succ_add_one_mul_catalan_succ, hc, ← h])

private lemma magmaCatalan_six_to_thirteen :
    magmaCatalan 6 = 42 ∧ magmaCatalan 7 = 132 ∧ magmaCatalan 8 = 429 ∧
      magmaCatalan 9 = 1430 ∧ magmaCatalan 10 = 4862 ∧ magmaCatalan 11 = 16796 ∧
      magmaCatalan 12 = 58786 ∧ magmaCatalan 13 = 208012 := by
  have hc4 : catalan 4 = 14 := by simpa [magmaCatalan_succ] using magmaCatalan_five
  have hc5 : catalan 5 = 42 := catalan_succ_of_eq hc4 rfl
  have hc6 : catalan 6 = 132 := catalan_succ_of_eq hc5 rfl
  have hc7 : catalan 7 = 429 := catalan_succ_of_eq hc6 rfl
  have hc8 : catalan 8 = 1430 := catalan_succ_of_eq hc7 rfl
  have hc9 : catalan 9 = 4862 := catalan_succ_of_eq hc8 rfl
  have hc10 : catalan 10 = 16796 := catalan_succ_of_eq hc9 rfl
  have hc11 : catalan 11 = 58786 := catalan_succ_of_eq hc10 rfl
  have hc12 : catalan 12 = 208012 := catalan_succ_of_eq hc11 rfl
  exact ⟨by simpa [magmaCatalan_succ] using hc5, by simpa [magmaCatalan_succ] using hc6,
    by simpa [magmaCatalan_succ] using hc7, by simpa [magmaCatalan_succ] using hc8,
    by simpa [magmaCatalan_succ] using hc9, by simpa [magmaCatalan_succ] using hc10,
    by simpa [magmaCatalan_succ] using hc11, by simpa [magmaCatalan_succ] using hc12⟩

/-- Exact prime-tree count $\Pi_2 = 1$. -/
@[simp] theorem primeCount_two : primeCount 2 = 1 := by
  rw [primeCount_eq_magmaCatalan_of_prime Nat.prime_two, magmaCatalan_two]

/-- Exact prime-tree count $\Pi_3 = 2$. -/
@[simp] theorem primeCount_three : primeCount 3 = 2 := by
  rw [primeCount_eq_magmaCatalan_of_prime Nat.prime_three, magmaCatalan_three]

/-- Exact prime-tree count $\Pi_4 = 4$. -/
@[simp] theorem primeCount_four : primeCount 4 = 4 := by
  have h := primeCount_sq_of_prime Nat.prime_two
  norm_num [magmaCatalan_four, magmaCatalan_two] at h; exact_mod_cast h

/-- Exact prime-tree count $\Pi_5 = 14$. -/
@[simp] theorem primeCount_five : primeCount 5 = 14 := by
  rw [primeCount_eq_magmaCatalan_of_prime (by decide : Nat.Prime 5), magmaCatalan_five]

/-- Exact prime-tree count $\Pi_6 = 38$. -/
@[simp] theorem primeCount_six : primeCount 6 = 38 := by
  have h := primeCount_mul_primes Nat.prime_two Nat.prime_three (by decide)
  norm_num [magmaCatalan_six_to_thirteen.1, magmaCatalan_two, magmaCatalan_three] at h
  exact_mod_cast h

/-- Exact prime-tree count $\Pi_7 = 132$. -/
@[simp] theorem primeCount_seven : primeCount 7 = 132 := by
  rw [primeCount_eq_magmaCatalan_of_prime (by decide : Nat.Prime 7),
    magmaCatalan_six_to_thirteen.2.1]

/-- Exact prime-tree count $\Pi_8 = 420$. -/
@[simp] theorem primeCount_eight : primeCount 8 = 420 := by
  have h := primeCount_cube_of_prime Nat.prime_two
  norm_num [magmaCatalan_six_to_thirteen.2.2.1, magmaCatalan_four, magmaCatalan_two] at h
  exact_mod_cast h

/-- Exact prime-tree count $\Pi_9 = 1426$. -/
@[simp] theorem primeCount_nine : primeCount 9 = 1426 := by
  have h := primeCount_sq_of_prime Nat.prime_three
  norm_num [magmaCatalan_six_to_thirteen.2.2.2.1, magmaCatalan_three] at h
  exact_mod_cast h

/-- Exact prime-tree count $\Pi_{10} = 4834$. -/
@[simp] theorem primeCount_ten : primeCount 10 = 4834 := by
  have h := primeCount_mul_primes Nat.prime_two (by decide : Nat.Prime 5) (by decide)
  norm_num [magmaCatalan_six_to_thirteen.2.2.2.2.1, magmaCatalan_two, magmaCatalan_five] at h
  exact_mod_cast h

/-- Exact prime-tree count $\Pi_{11} = 16796$. -/
@[simp] theorem primeCount_eleven : primeCount 11 = 16796 := by
  rw [primeCount_eq_magmaCatalan_of_prime (by decide : Nat.Prime 11),
    magmaCatalan_six_to_thirteen.2.2.2.2.2.1]

/-- Exact prime-tree count $\Pi_{12} = 58688$. -/
@[simp] theorem primeCount_twelve : primeCount 12 = 58688 := by
  have h := primeCount_sq_mul_primes Nat.prime_two Nat.prime_three (by decide)
  norm_num [magmaCatalan_six_to_thirteen.2.2.2.2.2.2.1, magmaCatalan_six_to_thirteen.1,
    magmaCatalan_four, magmaCatalan_three, magmaCatalan_two] at h
  exact_mod_cast h

/-- Exact prime-tree count $\Pi_{13} = 208012$. -/
@[simp] theorem primeCount_thirteen : primeCount 13 = 208012 := by
  rw [primeCount_eq_magmaCatalan_of_prime (by decide : Nat.Prime 13),
    magmaCatalan_six_to_thirteen.2.2.2.2.2.2.2]

/-- Initial values $\Pi_1, \dots, \Pi_{13}$ matching OEIS `A035010`:
`[0, 1, 2, 4, 14, 38, 132, 420, 1426, 4834, 16796, 58688, 208012]`. -/
theorem map_primeCount_one_to_thirteen :
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13].map primeCount) =
      [0, 1, 2, 4, 14, 38, 132, 420, 1426, 4834, 16796, 58688, 208012] := by
  simp

end ClosedFormExamplesAndTable

/-! ### Part 4: Asymptotic abundance of prime trees -/

section AsymptoticDensity

/-- Elementary exponential upper bound $c_n \le 4^{n-1}$ for all `1 ≤ n`. -/
theorem magmaCatalan_le_four_pow {n : ℕ} (hn : 1 ≤ n) :
    magmaCatalan n ≤ 4 ^ (n - 1) := by
  rw [magmaCatalan_eq_catalan hn]
  calc
    catalan (n - 1) ≤ (n - 1 + 1) * catalan (n - 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    _ = (n - 1).centralBinom := succ_mul_catalan_eq_centralBinom (n - 1)
    _ ≤ 4 ^ (n - 1) := Nat.centralBinom_le_four_pow (n - 1)

/-- Elementary exponential lower bound $4^{n-1} < n^2 c_n$ for all `5 ≤ n`. -/
theorem four_pow_lt_sq_mul_magmaCatalan {n : ℕ} (hn : 5 ≤ n) :
    4 ^ (n - 1) < n ^ 2 * magmaCatalan n := by
  rw [magmaCatalan_eq_catalan (by omega)]
  have hlt : 4 ^ (n - 1) < (n - 1) * (n - 1).centralBinom :=
    Nat.four_pow_lt_mul_centralBinom (n - 1) (by omega)
  have hmul : n * catalan (n - 1) = (n - 1).centralBinom := by
    simpa [show n - 1 + 1 = n by omega] using succ_mul_catalan_eq_centralBinom (n - 1)
  calc
    4 ^ (n - 1) < (n - 1) * (n * catalan (n - 1)) := by rwa [← hmul] at hlt
    _ ≤ n * (n * catalan (n - 1)) := Nat.mul_le_mul_right _ (by omega)
    _ = n ^ 2 * catalan (n - 1) := by ring

private lemma composite_sum_mul_two_pow_le {n : ℕ} (hn : 5 ≤ n) :
    (∑ d ∈ (Nat.divisors n).filter (fun d ↦ 1 < d ∧ d < n),
        primeCount d * magmaCatalan (n / d)) * 2 ^ n ≤
      4 * n ^ 3 * magmaCatalan n := by
  have hterm :
      ∀ d ∈ (Nat.divisors n).filter (fun d ↦ 1 < d ∧ d < n),
        primeCount d * magmaCatalan (n / d) ≤ 4 ^ (n / 2) := by
    intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rcases hd with ⟨⟨hdvd, _⟩, hd1, hdn⟩
    have hq_mul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
    have hq_ge : 2 ≤ n / d := by
      rcases hdvd with ⟨q, hnq⟩
      have hq_eq : n / d = q := by rw [hnq, Nat.mul_div_cancel_left q (by omega)]
      nlinarith
    have hexp : (d - 1) + (n / d - 1) ≤ n / 2 := by
      rw [Nat.le_div_iff_mul_le zero_lt_two]
      have hprod_ge : 2 * (d - 2) + 2 * (n / d - 2) + 4 ≤ (d - 2 + 2) * (n / d - 2 + 2) := by
        nlinarith
      rw [show d - 2 + 2 = d by omega, show n / d - 2 + 2 = n / d by omega, hq_mul] at hprod_ge
      omega
    calc
      primeCount d * magmaCatalan (n / d)
          ≤ magmaCatalan d * magmaCatalan (n / d) :=
        Nat.mul_le_mul_right _ (primeCount_le_magmaCatalan d)
      _ ≤ 4 ^ (d - 1) * 4 ^ (n / d - 1) :=
        Nat.mul_le_mul (magmaCatalan_le_four_pow (by omega))
          (magmaCatalan_le_four_pow (by omega))
      _ = 4 ^ ((d - 1) + (n / d - 1)) := (Nat.pow_add 4 (d - 1) (n / d - 1)).symm
      _ ≤ 4 ^ (n / 2) := Nat.pow_le_pow_right (by decide) hexp
  have hsum_le :
      ∑ d ∈ (Nat.divisors n).filter (fun d ↦ 1 < d ∧ d < n),
          primeCount d * magmaCatalan (n / d) ≤ n * 4 ^ (n / 2) :=
    calc
      ∑ d ∈ (Nat.divisors n).filter (fun d ↦ 1 < d ∧ d < n),
          primeCount d * magmaCatalan (n / d)
          ≤ ∑ _d ∈ (Nat.divisors n).filter (fun d ↦ 1 < d ∧ d < n), 4 ^ (n / 2) :=
        Finset.sum_le_sum hterm
      _ = ((Nat.divisors n).filter (fun d ↦ 1 < d ∧ d < n)).card * 4 ^ (n / 2) := by simp
      _ ≤ (Nat.divisors n).card * 4 ^ (n / 2) :=
        Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      _ ≤ n * 4 ^ (n / 2) := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self n)
  have hpow_le : 4 ^ (n / 2) * 2 ^ n ≤ 4 ^ n := by
    rw [show 4 ^ (n / 2) = 2 ^ (2 * (n / 2)) by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_mul],
      show 4 ^ n = 2 ^ (2 * n) by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_mul], ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h4n_le : 4 ^ n ≤ 4 * n ^ 2 * magmaCatalan n := by
    have h4eq : 4 ^ n = 4 * 4 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    calc
      4 ^ n = 4 * 4 ^ (n - 1) := h4eq
      _ ≤ 4 * (n ^ 2 * magmaCatalan n) :=
        Nat.mul_le_mul_left 4 (Nat.le_of_lt (four_pow_lt_sq_mul_magmaCatalan hn))
      _ = 4 * n ^ 2 * magmaCatalan n := (Nat.mul_assoc 4 (n ^ 2) _).symm
  calc
    (∑ d ∈ (Nat.divisors n).filter (fun d ↦ 1 < d ∧ d < n),
        primeCount d * magmaCatalan (n / d)) * 2 ^ n
        ≤ (n * 4 ^ (n / 2)) * 2 ^ n := Nat.mul_le_mul_right _ hsum_le
    _ = n * (4 ^ (n / 2) * 2 ^ n) := Nat.mul_assoc _ _ _
    _ ≤ n * 4 ^ n := Nat.mul_le_mul_left n hpow_le
    _ ≤ n * (4 * n ^ 2 * magmaCatalan n) := Nat.mul_le_mul_left n h4n_le
    _ = 4 * n ^ 3 * magmaCatalan n := by ring

/-- The normalized composite-tree fraction $(\Pi \star c)_n / c_n$ converges to `0` as
`n → ∞`. -/
theorem tendsto_partialDirichletConv_div_magmaCatalan :
    Filter.Tendsto
      (fun n : ℕ ↦
        (partialDirichletConv (fun k ↦ (primeCount k : ℤ))
          (fun k ↦ (magmaCatalan k : ℤ)) n : ℝ) / (magmaCatalan n : ℝ))
      Filter.atTop (nhds 0) := by
  have hcast (n : ℕ) :
      (partialDirichletConv (fun k ↦ (primeCount k : ℤ))
          (fun k ↦ (magmaCatalan k : ℤ)) n : ℝ) =
        ((∑ d ∈ (Nat.divisors n).filter (fun d ↦ 1 < d ∧ d < n),
            primeCount d * magmaCatalan (n / d) : ℕ) : ℝ) := by
    simp [partialDirichletConv_def]
  have hupper_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ 4 * ((n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ n))
        Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one 3
        (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto
    (Filter.eventually_atTop.mpr ⟨5, fun n _ ↦ by rw [hcast]; positivity⟩)
    (Filter.eventually_atTop.mpr ⟨5, fun n hn ↦ ?_⟩)
  rw [hcast]
  have hc_pos : (0 : ℝ) < (magmaCatalan n : ℝ) := by
    exact_mod_cast magmaCatalan_pos (by omega : 1 ≤ n)
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hnat_le :
      ((∑ d ∈ (Nat.divisors n).filter (fun d ↦ 1 < d ∧ d < n),
          primeCount d * magmaCatalan (n / d) : ℕ) : ℝ) * (2 : ℝ) ^ n ≤
        4 * (n : ℝ) ^ 3 * (magmaCatalan n : ℝ) := by
    exact_mod_cast composite_sum_mul_two_pow_le hn
  rw [div_le_iff₀ hc_pos]
  have h12 : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hrhs :
      4 * ((n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ n) * (magmaCatalan n : ℝ) * (2 : ℝ) ^ n =
        4 * (n : ℝ) ^ 3 * (magmaCatalan n : ℝ) := by
    calc
      4 * ((n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ n) * (magmaCatalan n : ℝ) * (2 : ℝ) ^ n
          = 4 * (n : ℝ) ^ 3 * (magmaCatalan n : ℝ) *
              ((1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n) := by ring
      _ = 4 * (n : ℝ) ^ 3 * (magmaCatalan n : ℝ) := by rw [h12, mul_one]
  exact le_of_mul_le_mul_right (hrhs ▸ hnat_le) h2_pos

/-- Asymptotic abundance of prime elements in the cyclic free magma:
$$\lim_{n \to \infty} \frac{\Pi_n}{c_n} = 1.$$ -/
theorem tendsto_primeCount_div_catalan :
    Filter.Tendsto (fun n : ℕ ↦ (primeCount n : ℝ) / (magmaCatalan n : ℝ))
      Filter.atTop (nhds 1) := by
  have hsub :
      Filter.Tendsto
        (fun n : ℕ ↦
          1 - (partialDirichletConv (fun k ↦ (primeCount k : ℤ))
            (fun k ↦ (magmaCatalan k : ℤ)) n : ℝ) / (magmaCatalan n : ℝ))
        Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub tendsto_partialDirichletConv_div_magmaCatalan
  refine hsub.congr' (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
  have hc_ne : (magmaCatalan n : ℝ) ≠ 0 :=
    ne_of_gt (by exact_mod_cast magmaCatalan_pos (by omega : 1 ≤ n))
  have hrec :
      (primeCount n : ℝ) =
        (magmaCatalan n : ℝ) -
          (partialDirichletConv (fun k ↦ (primeCount k : ℤ))
            (fun k ↦ (magmaCatalan k : ℤ)) n : ℝ) := by
    exact_mod_cast primeCount_eq_magmaCatalan_sub_partialDirichletConv (by omega : 1 < n)
  dsimp only
  rw [hrec, sub_div, div_self hc_ne]

/-- Asymptotic density $\lim_{n \to \infty} \Pi_n / C_{n-1} = 1$ stated directly in terms of
`catalan (n - 1)`. -/
theorem tendsto_primeCount_div_catalan_sub_one :
    Filter.Tendsto (fun n : ℕ ↦ (primeCount n : ℝ) / (catalan (n - 1) : ℝ))
      Filter.atTop (nhds 1) :=
  tendsto_primeCount_div_catalan.congr'
    (Filter.eventually_atTop.mpr ⟨1, fun _ hn ↦ by simp [magmaCatalan_eq_catalan hn]⟩)

end AsymptoticDensity

end FreeAddMagma

end Papers.arxiv_2407_17692
