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

public import Papers.arxiv_2410_03836.CohenHuczynskaSieve

import Mathlib.Data.Finset.Sort

/-!
# Explicit Thresholds for $C_{d, r}$ and $C_{2, 2}$ (Section 4)

This module formalizes Section 4 (lines 246–267) of Takshak, Kapetanakis, and Sharma
(`arXiv:2410.03836v1`), deriving explicit upper bounds on the existence threshold $C_{d, r}$
from Lemma 4.1 (`squarefreeDivisorCount_le_const_mul_rpow`) and specializing via the
Cohen–Huczynska sieving theorem (`improved_sieve`) to $r = 2, d = 2$ for both
$q \equiv 1 \pmod 4$ and $q \equiv 3 \pmod 4$.

## Main declarations

- `Papers.«arxiv-2410.03836».mem_mathfrakB_of_gt_explicit_C`: general bound
  $q > 7.65712 \times 10^{18} (r d)^6 \implies q \in \mathfrak{B}_f$.
- `Papers.«arxiv-2410.03836».mem_mathfrakB_of_r2_d2_mod4_eq1`: for $r = 2, d = 2$ and
  $q \equiv 1 \pmod 4$, $q > 4.072 \times 10^9 \implies q \in \mathfrak{B}_f$.
- `Papers.«arxiv-2410.03836».mem_mathfrakB_of_r2_d2_mod4_eq3`: for $r = 2, d = 2$ and
  $q \equiv 3 \pmod 4$, $q > 9.026 \times 10^8 \implies q \in \mathfrak{B}_f$.

## Source correspondence

`main.tex` (`arXiv:2410.03836v1`, Section 4, lines 254–267):
- General bound (line 254): `mem_mathfrakB_of_gt_explicit_C`.
- Subsection 4.1.1 ($q \equiv 1 \pmod 4$, line 260): `mem_mathfrakB_of_r2_d2_mod4_eq1`.
- Subsection 4.1.2 ($q \equiv 3 \pmod 4$, lines 263–264): `mem_mathfrakB_of_r2_d2_mod4_eq3`.
-/

public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2410_03836

section GeneralExplicitBound

variable {F : Type*} [Field F] [Fintype F]

private lemma constK64_pos_real : 0 < constK64 := by
  rw [constK64_def]
  refine div_pos (by positivity) (Real.rpow_pos_of_pos ?_ _)
  exact Finset.prod_pos fun p hp ↦ Nat.cast_pos.mpr (mem_smallPrimes64.mp hp).2.pos

/-- Explicit general bound on $C_{d, r}$: for any $d, r \ge 1$ and any prime power
$q > 7.65712 \times 10^{18} (r d)^6$ with $r \mid q - 1$, every $f \in \Delta_q(d)$ satisfying
`NoPrimMonomialPowerFactor f` has $q \in \mathfrak{B}_f$. -/
theorem mem_mathfrakB_of_gt_explicit_C
    {r d : ℕ} (hr_pos : 0 < r) (hd_pos : 0 < d) (hr_dvd : r ∣ Fintype.card F - 1)
    {f : FractionRing (MvPolynomial (Fin 2) F)}
    (hDelta : f ∈ DeltaSet F d)
    (hnonmon : NoPrimMonomialPowerFactor f)
    (hq_gt : (7.65712e18 : ℝ) * ((r : ℝ) * (d : ℝ)) ^ 6 < (Fintype.card F : ℝ)) :
    Fintype.card F ∈ mathfrakB r f := by
  set q := Fintype.card F
  have hrd_ge1 : (1 : ℝ) ≤ (r : ℝ) * (d : ℝ) := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    nlinarith
  have hq : 2 < q := by
    have hpow_ge1 : (1 : ℝ) ≤ ((r : ℝ) * (d : ℝ)) ^ 6 := one_le_pow₀ hrd_ge1
    have hgt2 : (2 : ℝ) < (q : ℝ) := by nlinarith
    exact_mod_cast hgt2
  set q1 := q - 1
  have hq1_pos : 0 < q1 := by omega
  have hW1 : (squarefreeDivisorCount q1 : ℝ) ≤ constK64 * (q1 : ℝ) ^ ((1 : ℝ) / 6) :=
    squarefreeDivisorCount_le_const_mul_rpow hq1_pos
  have hW2 : (squarefreeDivisorCount (q1 / r) : ℝ) ≤ (squarefreeDivisorCount q1 : ℝ) := by
    exact_mod_cast squarefreeDivisorCount_dvd_le (Nat.div_dvd_of_dvd hr_dvd) hq1_pos.ne'
  have hW1_nonneg : 0 ≤ (squarefreeDivisorCount q1 : ℝ) := Nat.cast_nonneg _
  have hW2_nonneg : 0 ≤ (squarefreeDivisorCount (q1 / r) : ℝ) := Nat.cast_nonneg _
  have hK_pos : 0 < constK64 := constK64_pos_real
  have hq1_lt_q : (q1 : ℝ) ^ ((1 : ℝ) / 6) ≤ (q : ℝ) ^ ((1 : ℝ) / 6) :=
    Real.rpow_le_rpow (Nat.cast_nonneg q1) (by exact_mod_cast Nat.sub_le q 1) (by norm_num)
  have hq_nonneg : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
  have hW_prod :
      (squarefreeDivisorCount q1 : ℝ) * (squarefreeDivisorCount (q1 / r) : ℝ) <
      (1403.926 : ℝ) * (q : ℝ) ^ ((1 : ℝ) / 3) := by
    have hsq : (squarefreeDivisorCount q1 : ℝ) * (squarefreeDivisorCount (q1 / r) : ℝ) ≤
        (constK64 * (q : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 := by
      have h1 : (squarefreeDivisorCount q1 : ℝ) ≤ constK64 * (q : ℝ) ^ ((1 : ℝ) / 6) :=
        hW1.trans (mul_le_mul_of_nonneg_left hq1_lt_q hK_pos.le)
      nlinarith
    have hrpow_sq : ((q : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 = (q : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast ((q : ℝ) ^ ((1 : ℝ) / 6)) 2, ← Real.rpow_mul hq_nonneg]
      norm_num
    have hK2 : constK64 ^ 2 < 1403.926 := constK64_sq_lt
    have hq13_pos : 0 < (q : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
    calc (squarefreeDivisorCount q1 : ℝ) * (squarefreeDivisorCount (q1 / r) : ℝ)
        ≤ constK64 ^ 2 * ((q : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 := by
          linarith [sq (constK64 * (q : ℝ) ^ ((1 : ℝ) / 6))]
      _ = constK64 ^ 2 * (q : ℝ) ^ ((1 : ℝ) / 3) := by rw [hrpow_sq]
      _ < 1403.926 * (q : ℝ) ^ ((1 : ℝ) / 3) := mul_lt_mul_of_pos_right hK2 hq13_pos
  have hrd_pos : 0 < (r : ℝ) * (d : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hr_pos) (Nat.cast_pos.mpr hd_pos)
  have h16_gt : 1403.926 * ((r : ℝ) * (d : ℝ)) < (q : ℝ) ^ ((1 : ℝ) / 6) := by
    have hpow6 :
        (1403.926 * ((r : ℝ) * (d : ℝ))) ^ (6 : ℕ) < ((q : ℝ) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) := by
      rw [← Real.rpow_natCast ((q : ℝ) ^ ((1 : ℝ) / 6)) 6, ← Real.rpow_mul hq_nonneg]
      norm_num
      have hnum : (1403.926 : ℝ) ^ 6 < 7.65712e18 := by norm_num
      nlinarith [pow_pos hrd_pos 6]
    by_contra hle
    push Not at hle
    exact not_lt_of_ge (pow_le_pow_left₀ (by positivity) hle 6) hpow6
  have hbound :
      (r : ℝ) * (d : ℝ) * (squarefreeDivisorCount q1 : ℝ) *
        (squarefreeDivisorCount (q1 / r) : ℝ) < Real.sqrt (q : ℝ) := by
    have hq12 : (q : ℝ) ^ ((1 : ℝ) / 3) * (q : ℝ) ^ ((1 : ℝ) / 6) = Real.sqrt (q : ℝ) := by
      rw [← Real.rpow_add (Nat.cast_pos.mpr (by omega)), Real.sqrt_eq_rpow]
      norm_num
    calc (r : ℝ) * (d : ℝ) * (squarefreeDivisorCount q1 : ℝ) *
          (squarefreeDivisorCount (q1 / r) : ℝ)
        = ((r : ℝ) * (d : ℝ)) *
            ((squarefreeDivisorCount q1 : ℝ) * (squarefreeDivisorCount (q1 / r) : ℝ)) := by ring
      _ ≤ ((r : ℝ) * (d : ℝ)) * (1403.926 * (q : ℝ) ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hW_prod.le hrd_pos.le
      _ = (1403.926 * ((r : ℝ) * (d : ℝ))) * (q : ℝ) ^ ((1 : ℝ) / 3) := by ring
      _ < (q : ℝ) ^ ((1 : ℝ) / 6) * (q : ℝ) ^ ((1 : ℝ) / 3) :=
          mul_lt_mul_of_pos_right h16_gt (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
      _ = Real.sqrt (q : ℝ) := by rw [mul_comm, hq12]
  exact (sufficient_condition hq hr_pos hr_dvd hDelta hnonmon hbound).2

private lemma mem_mathfrakB_of_r2_mod4_eq3_gt
    {d : ℕ} (hd_pos : 0 < d) (hq_mod : Fintype.card F % 4 = 3)
    {f : FractionRing (MvPolynomial (Fin 2) F)}
    (hDelta : f ∈ DeltaSet F d)
    (hnonmon : NoPrimMonomialPowerFactor f)
    (hq_gt : (7.65712e18 : ℝ) * (d : ℝ) ^ 6 < (Fintype.card F : ℝ)) :
    Fintype.card F ∈ mathfrakB 2 f := by
  set q := Fintype.card F
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
  have hq : 2 < q := by
    have hpow_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ 6 := one_le_pow₀ hd_ge1
    have hgt2 : (2 : ℝ) < (q : ℝ) := by nlinarith
    exact_mod_cast hgt2
  set q1 := q - 1
  have hq1_pos : 0 < q1 := by omega
  have hr_dvd : 2 ∣ q1 := by omega
  set R₀ := q1 / 2
  have hR₀_odd : ¬ 2 ∣ R₀ := by omega
  have hW_half : 2 * squarefreeDivisorCount R₀ = squarefreeDivisorCount q1 := by
    have hq1_eq : q1 = 2 * R₀ := by omega
    have hcop : Nat.Coprime 2 R₀ := Nat.prime_two.coprime_iff_not_dvd.mpr hR₀_odd
    rw [hq1_eq, squarefreeDivisorCount_mul_of_coprime hcop,
      show (2 : ℕ) = 2 ^ 1 by rfl, squarefreeDivisorCount_primePow Nat.prime_two one_pos, pow_one]
  have hW1 : (squarefreeDivisorCount q1 : ℝ) ≤ constK64 * (q1 : ℝ) ^ ((1 : ℝ) / 6) :=
    squarefreeDivisorCount_le_const_mul_rpow hq1_pos
  have hK_pos : 0 < constK64 := constK64_pos_real
  have hq_nonneg : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
  have hq1_lt_q : (q1 : ℝ) ^ ((1 : ℝ) / 6) ≤ (q : ℝ) ^ ((1 : ℝ) / 6) :=
    Real.rpow_le_rpow (Nat.cast_nonneg q1) (by exact_mod_cast Nat.sub_le q 1) (by norm_num)
  have hW_sq :
      (squarefreeDivisorCount q1 : ℝ) ^ 2 < (1403.926 : ℝ) * (q : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 : (squarefreeDivisorCount q1 : ℝ) ≤ constK64 * (q : ℝ) ^ ((1 : ℝ) / 6) :=
      hW1.trans (mul_le_mul_of_nonneg_left hq1_lt_q hK_pos.le)
    have hrpow_sq : ((q : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 = (q : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast ((q : ℝ) ^ ((1 : ℝ) / 6)) 2, ← Real.rpow_mul hq_nonneg]
      norm_num
    have hq13_pos : 0 < (q : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
    have hW0 : 0 ≤ (squarefreeDivisorCount q1 : ℝ) := Nat.cast_nonneg _
    calc (squarefreeDivisorCount q1 : ℝ) ^ 2
        ≤ (constK64 * (q : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 := by nlinarith
      _ = constK64 ^ 2 * ((q : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 := by ring
      _ = constK64 ^ 2 * (q : ℝ) ^ ((1 : ℝ) / 3) := by rw [hrpow_sq]
      _ < 1403.926 * (q : ℝ) ^ ((1 : ℝ) / 3) := mul_lt_mul_of_pos_right constK64_sq_lt hq13_pos
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have h16_gt : 1403.926 * (d : ℝ) < (q : ℝ) ^ ((1 : ℝ) / 6) := by
    have hpow6 : (1403.926 * (d : ℝ)) ^ (6 : ℕ) < ((q : ℝ) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) := by
      rw [← Real.rpow_natCast ((q : ℝ) ^ ((1 : ℝ) / 6)) 6, ← Real.rpow_mul hq_nonneg]
      norm_num
      have hnum : (1403.926 : ℝ) ^ 6 < 7.65712e18 := by norm_num
      nlinarith [pow_pos hd_pos_r 6]
    by_contra hle
    push Not at hle
    exact not_lt_of_ge (pow_le_pow_left₀ (by positivity) hle 6) hpow6
  have hW_eq_r : (2 : ℝ) * (squarefreeDivisorCount R₀ : ℝ) = (squarefreeDivisorCount q1 : ℝ) := by
    exact_mod_cast hW_half
  have hbound :
      (2 : ℝ) * (d : ℝ) * (squarefreeDivisorCount q1 : ℝ) *
        (squarefreeDivisorCount R₀ : ℝ) < Real.sqrt (q : ℝ) := by
    have hq12 : (q : ℝ) ^ ((1 : ℝ) / 3) * (q : ℝ) ^ ((1 : ℝ) / 6) = Real.sqrt (q : ℝ) := by
      rw [← Real.rpow_add (Nat.cast_pos.mpr (by omega)), Real.sqrt_eq_rpow]
      norm_num
    calc (2 : ℝ) * (d : ℝ) * (squarefreeDivisorCount q1 : ℝ) *
          (squarefreeDivisorCount R₀ : ℝ)
        = (d : ℝ) * ((squarefreeDivisorCount q1 : ℝ) *
            ((2 : ℝ) * (squarefreeDivisorCount R₀ : ℝ))) := by ring
      _ = (d : ℝ) * (squarefreeDivisorCount q1 : ℝ) ^ 2 := by rw [hW_eq_r, sq]
      _ ≤ (d : ℝ) * (1403.926 * (q : ℝ) ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hW_sq.le hd_pos_r.le
      _ = (1403.926 * (d : ℝ)) * (q : ℝ) ^ ((1 : ℝ) / 3) := by ring
      _ < (q : ℝ) ^ ((1 : ℝ) / 6) * (q : ℝ) ^ ((1 : ℝ) / 3) :=
          mul_lt_mul_of_pos_right h16_gt (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
      _ = Real.sqrt (q : ℝ) := by rw [mul_comm, hq12]
  exact (sufficient_condition hq (by decide) hr_dvd hDelta hnonmon hbound).2

end GeneralExplicitBound

section SieveThresholdsR2D2

private def smallPrimesList : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

private lemma smallPrimesList_next_prime_le {s p : ℕ}
    (hs : s + 1 < smallPrimesList.length) (hp : Nat.Prime p)
    (hlt : smallPrimesList[s]! < p) : smallPrimesList[s + 1]! ≤ p := by
  by_contra hnot
  push Not at hnot
  have hs17 : s < 17 := by simp [smallPrimesList] at hs; omega
  have hnone : ∀ q ∈ Finset.Ioo smallPrimesList[s]! smallPrimesList[s + 1]!, ¬ Nat.Prime q := by
    interval_cases s <;> decide
  exact hnone p (Finset.mem_Ioo.mpr ⟨hlt, hnot⟩) hp

private lemma smallPrimesList_le_pairwise_primes :
    ∀ (i s : ℕ) (M : List ℕ),
      M.Pairwise (· < ·) → (∀ p ∈ M, Nat.Prime p) →
      (∀ p ∈ M, smallPrimesList[s]! ≤ p) →
      i < M.length → s + i < smallPrimesList.length →
      smallPrimesList[s + i]! ≤ M[i]! := by
  intro i
  induction i with
  | zero =>
    intro s M _ _ hbase hi _
    cases M with
    | nil => simp at hi
    | cons a tl => simpa using hbase a (by simp)
  | succ i ih =>
    intro s M hpair hprime hbase hi hlen
    cases M with
    | nil => simp at hi
    | cons a tl =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      have hcons := List.pairwise_cons.mp hpair
      have hbase_tl : ∀ p ∈ tl, smallPrimesList[s + 1]! ≤ p := fun p hp ↦ by
        have ha_le : smallPrimesList[s]! ≤ a := hbase a (by simp)
        have ha_lt : a < p := hcons.1 p hp
        exact smallPrimesList_next_prime_le (by omega) (hprime p (by simp [hp]))
          (lt_of_le_of_lt ha_le ha_lt)
      have hstep := ih (s + 1) tl hcons.2 (fun p hp ↦ hprime p (by simp [hp])) hbase_tl hi
        (by omega)
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hstep

private lemma sorted_primeFactors_getElem_ge_shift {n s : ℕ}
    (hbase : ∀ p ∈ n.primeFactors, smallPrimesList[s]! ≤ p) :
    let L := n.primeFactors.sort (· ≤ ·)
    ∀ i < L.length, s + i < smallPrimesList.length → smallPrimesList[s + i]! ≤ L[i]! := by
  intro L i hi hlen
  have hpair_le : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hnodup : L.Nodup := Finset.sort_nodup _ _
  have hpair_lt : L.Pairwise (· < ·) :=
    (hpair_le.and hnodup).imp fun {a b} h ↦ lt_of_le_of_ne h.1 h.2
  have hprime : ∀ p ∈ L, Nat.Prime p := fun p hp ↦
    Nat.prime_of_mem_primeFactors ((Finset.mem_sort _).mp hp)
  have hbaseL : ∀ p ∈ L, smallPrimesList[s]! ≤ p := fun p hp ↦
    hbase p ((Finset.mem_sort _).mp hp)
  exact smallPrimesList_le_pairwise_primes i s L hpair_lt hprime hbaseL hi hlen

private lemma prod_take_primeFactors_dvd (n m : ℕ) :
    let L := n.primeFactors.sort (· ≤ ·)
    0 < (L.take m).prod ∧ (L.take m).prod ∣ n := by
  intro L
  have hsub : ∀ p ∈ L.take m, p ∈ n.primeFactors := fun p hp ↦
    (Finset.mem_sort _).mp (List.mem_of_mem_take hp)
  have hnodup : (L.take m).Nodup := (Finset.sort_nodup _ _).sublist (List.take_sublist _ _)
  refine ⟨List.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors (hsub p hp)).pos, ?_⟩
  have hprod_eq : (L.take m).prod = ∏ p ∈ (L.take m).toFinset, p := by
    simpa [List.map_id] using (List.prod_toFinset id hnodup).symm
  rw [hprod_eq]
  exact (Finset.prod_dvd_prod_of_subset _ _ id fun p hp ↦
    hsub p (List.mem_toFinset.mp hp)).trans (Nat.prod_primeFactors_dvd n)

private lemma primeFactors_take_prod_eq (n m : ℕ) :
    let L := n.primeFactors.sort (· ≤ ·)
    (L.take m).prod.primeFactors = (L.take m).toFinset := by
  intro L
  have hℓ_pos : 0 < (L.take m).prod := (prod_take_primeFactors_dvd n m).1
  ext p
  simp only [Nat.mem_primeFactors, ne_eq, hℓ_pos.ne', not_false_eq_true, and_true,
    List.mem_toFinset]
  constructor
  · rintro ⟨hp, hpd⟩
    have hpd' : p ∣ ((L.take m : Multiset ℕ)).prod := by simpa using hpd
    obtain ⟨q, hq, hpq⟩ := (Nat.prime_iff.mp hp).exists_mem_multiset_dvd hpd'
    have hq_mem : q ∈ n.primeFactors := (Finset.mem_sort _).mp (List.mem_of_mem_take hq)
    have hq_prime := Nat.prime_of_mem_primeFactors hq_mem
    have heq : p = q := ((hq_prime.dvd_iff_eq hp.ne_one).mp hpq).symm
    exact heq ▸ hq
  · intro hp
    have hp_mem : p ∈ n.primeFactors := (Finset.mem_sort _).mp (List.mem_of_mem_take hp)
    exact ⟨Nat.prime_of_mem_primeFactors hp_mem, List.dvd_prod hp⟩

private lemma sdiff_take_primeFactors_eq (n m : ℕ) :
    let L := n.primeFactors.sort (· ≤ ·)
    n.primeFactors \ (L.take m).prod.primeFactors = (L.drop m).toFinset := by
  intro L
  have hnodup : L.Nodup := Finset.sort_nodup _ _
  ext p
  rw [Finset.mem_sdiff, primeFactors_take_prod_eq n m, List.mem_toFinset, List.mem_toFinset]
  constructor
  · rintro ⟨hp_pf, hnot⟩
    have hpL : p ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hp_pf
    rw [← List.take_append_drop m L, List.mem_append] at hpL
    exact hpL.resolve_left hnot
  · intro hpR
    have hpL : p ∈ L := List.mem_of_mem_drop hpR
    refine ⟨(Finset.mem_sort (· ≤ ·)).mp hpL, fun hpT ↦ ?_⟩
    have hnodup' : (L.take m ++ L.drop m).Nodup := by rwa [List.take_append_drop]
    exact (List.nodup_append.mp hnodup').2.2 p hpT p hpR rfl

private lemma prod_take_dvd_of_primeFactors_eq {n m R₀ : ℕ}
    (hpf_eq : n.primeFactors = R₀.primeFactors) :
    let L := n.primeFactors.sort (· ≤ ·)
    (L.take m).prod ∣ R₀ := by
  intro L
  have hnodup : (L.take m).Nodup := (Finset.sort_nodup _ _).sublist (List.take_sublist _ _)
  have hprod_eq : (L.take m).prod = ∏ p ∈ (L.take m).toFinset, p := by
    simpa [List.map_id] using (List.prod_toFinset id hnodup).symm
  rw [hprod_eq]
  refine (Finset.prod_dvd_prod_of_subset _ _ id fun p hp ↦ ?_).trans
    (Nat.prod_primeFactors_dvd R₀)
  rw [← hpf_eq]
  exact (Finset.mem_sort _).mp (List.mem_of_mem_take (List.mem_toFinset.mp hp))

private lemma list_prod_le_of_getElem_le :
    ∀ (k : ℕ) (A B : List ℕ),
      A.length = k → B.length = k → (∀ j < k, A[j]! ≤ B[j]!) → A.prod ≤ B.prod := by
  intro k
  induction k with
  | zero =>
    intro A B hA hB _
    cases A <;> cases B <;> simp at hA hB ⊢
  | succ k ih =>
    intro A B hA hB hidx
    cases A with
    | nil => simp at hA
    | cons a as =>
      cases B with
      | nil => simp at hB
      | cons b bs =>
        simp only [List.length_cons, Nat.add_left_inj] at hA hB
        simp only [List.prod_cons]
        refine Nat.mul_le_mul (by simpa using hidx 0 (Nat.zero_lt_succ k))
          (ih as bs hA hB fun j hj ↦ by simpa using hidx (j + 1) (Nat.add_lt_add_right hj 1))

private lemma getElem!_take_of_lt (l : List ℕ) {k j : ℕ} (h : j < k) :
    (l.take k)[j]! = l[j]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt h, List.getElem!_eq_getElem?_getD]

private lemma prod_first_primes_le_of_card_ge {n k : ℕ} (hn : 0 < n)
    (hk_len : k ≤ smallPrimesList.length) (hk_card : k ≤ n.primeFactors.card) :
    (smallPrimesList.take k).prod ≤ n := by
  set L := n.primeFactors.sort (· ≤ ·)
  have hL_len : k ≤ L.length := by simpa [L, Finset.length_sort] using hk_card
  have hbase : ∀ p ∈ n.primeFactors, smallPrimesList[0]! ≤ p := fun p hp ↦
    (Nat.prime_of_mem_primeFactors hp).two_le
  have hidx : ∀ j < k, (smallPrimesList.take k)[j]! ≤ (L.take k)[j]! := by
    intro j hj
    rw [getElem!_take_of_lt _ hj, getElem!_take_of_lt _ hj]
    simpa [Nat.zero_add] using
      sorted_primeFactors_getElem_ge_shift hbase j (lt_of_lt_of_le hj hL_len) (by omega)
  have hprod_le := list_prod_le_of_getElem_le k (smallPrimesList.take k) (L.take k)
    (List.length_take_of_le hk_len) (List.length_take_of_le hL_len) hidx
  exact hprod_le.trans (Nat.le_of_dvd hn (prod_take_primeFactors_dvd n k).2)

private lemma list_inv_sum_eq_sum_range :
    ∀ (t : ℕ) (M : List ℕ), M.length = t →
      (M.map (fun p : ℕ ↦ (1 : ℝ) / (p : ℝ))).sum =
        ∑ j ∈ Finset.range t, (1 : ℝ) / (M[j]! : ℝ) := by
  intro t
  induction t with
  | zero =>
    intro M hlen
    cases M with
    | nil => simp
    | cons _ _ => simp at hlen
  | succ t ih =>
    intro M hlen
    cases M with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.length_cons, Nat.add_left_inj] at hlen
      rw [List.map_cons, List.sum_cons, Finset.sum_range_succ', ih as hlen]
      simp [add_comm]

private lemma sum_inv_sdiff_take_le_shift {n m k s : ℕ} (_hn : n ≠ 0)
    (hbase : ∀ p ∈ n.primeFactors, smallPrimesList[s]! ≤ p)
    (hm : m ≤ n.primeFactors.card) (hk : n.primeFactors.card ≤ k)
    (hk_len : s + k ≤ smallPrimesList.length) :
    let L := n.primeFactors.sort (· ≤ ·)
    let ℓ := (L.take m).prod
    (∑ p ∈ n.primeFactors \ ℓ.primeFactors, (1 : ℝ) / (p : ℝ)) ≤
      ∑ i ∈ Finset.Ico (s + m) (s + k), (1 : ℝ) / (smallPrimesList[i]! : ℝ) := by
  intro L ℓ
  have hnodup : L.Nodup := Finset.sort_nodup _ _
  have hL_len : L.length = n.primeFactors.card := Finset.length_sort _
  rw [sdiff_take_primeFactors_eq n m, List.sum_toFinset _ (hnodup.sublist (List.drop_sublist _ _))]
  have hdrop_len : (L.drop m).length = n.primeFactors.card - m := by
    rw [List.length_drop, hL_len]
  rw [list_inv_sum_eq_sum_range (n.primeFactors.card - m) (L.drop m) hdrop_len]
  have hshift : (∑ j ∈ Finset.range (n.primeFactors.card - m), (1 : ℝ) / ((L.drop m)[j]! : ℝ)) =
      ∑ i ∈ Finset.Ico m n.primeFactors.card, (1 : ℝ) / (L[i]! : ℝ) := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : m + j < L.length := by have := Finset.mem_range.mp hj; omega
    congr 2
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_drop, List.getElem!_eq_getElem?_getD]
  rw [hshift]
  have hle_shift :
      (∑ i ∈ Finset.Ico m n.primeFactors.card, (1 : ℝ) / (L[i]! : ℝ)) ≤
        ∑ i ∈ Finset.Ico m n.primeFactors.card,
          (1 : ℝ) / (smallPrimesList[s + i]! : ℝ) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_lt : i < L.length := by have := Finset.mem_Ico.mp hi; omega
    have hi_small : s + i < smallPrimesList.length := by
      have := (Finset.mem_Ico.mp hi).2
      omega
    have hsp_pos : (0 : ℝ) < (smallPrimesList[s + i]! : ℝ) := by
      have hsi18 : s + i < 18 := by simpa [smallPrimesList] using hi_small
      have : 0 < smallPrimesList[s + i]! := by
        set idx := s + i
        interval_cases idx <;> decide
      exact_mod_cast this
    have hle_i : (smallPrimesList[s + i]! : ℝ) ≤ (L[i]! : ℝ) := by
      exact_mod_cast sorted_primeFactors_getElem_ge_shift hbase i hi_lt hi_small
    exact one_div_le_one_div_of_le hsp_pos hle_i
  have hadd : (∑ i ∈ Finset.Ico m n.primeFactors.card, (1 : ℝ) / (smallPrimesList[s + i]! : ℝ)) =
      ∑ j ∈ Finset.Ico (s + m) (s + n.primeFactors.card),
        (1 : ℝ) / (smallPrimesList[j]! : ℝ) := by
    have h := Finset.sum_Ico_add (fun j : ℕ ↦ (1 : ℝ) / (smallPrimesList[j]! : ℝ))
      m n.primeFactors.card s
    rw [Nat.add_comm m s, Nat.add_comm n.primeFactors.card s] at h
    exact h
  calc (∑ i ∈ Finset.Ico m n.primeFactors.card, (1 : ℝ) / (L[i]! : ℝ))
      ≤ ∑ j ∈ Finset.Ico (s + m) (s + n.primeFactors.card),
          (1 : ℝ) / (smallPrimesList[j]! : ℝ) := hadd ▸ hle_shift
    _ ≤ ∑ j ∈ Finset.Ico (s + m) (s + k), (1 : ℝ) / (smallPrimesList[j]! : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
          (fun _ _ _ ↦ by positivity)

private lemma sum_inv_sdiff_take_le {n m k : ℕ} (hn : n ≠ 0)
    (hm : m ≤ n.primeFactors.card) (hk : n.primeFactors.card ≤ k)
    (hk_len : k ≤ smallPrimesList.length) :
    let L := n.primeFactors.sort (· ≤ ·)
    let ℓ := (L.take m).prod
    (∑ p ∈ n.primeFactors \ ℓ.primeFactors, (1 : ℝ) / (p : ℝ)) ≤
      ∑ i ∈ Finset.Ico m k, (1 : ℝ) / (smallPrimesList[i]! : ℝ) := by
  simpa [Nat.zero_add] using sum_inv_sdiff_take_le_shift (s := 0) hn
    (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le) hm hk (by simpa using hk_len)

private lemma sum_inv_sdiff_take_odd_le {n m k : ℕ} (hn : n ≠ 0) (hn_odd : ¬ 2 ∣ n)
    (hm : m ≤ n.primeFactors.card) (hk : n.primeFactors.card ≤ k)
    (hk_len : 1 + k ≤ smallPrimesList.length) :
    let L := n.primeFactors.sort (· ≤ ·)
    let ℓ := (L.take m).prod
    (∑ p ∈ n.primeFactors \ ℓ.primeFactors, (1 : ℝ) / (p : ℝ)) ≤
      ∑ i ∈ Finset.Ico (1 + m) (1 + k), (1 : ℝ) / (smallPrimesList[i]! : ℝ) := by
  refine sum_inv_sdiff_take_le_shift (s := 1) hn (fun p hp ↦ ?_) hm hk hk_len
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp_ne2 : p ≠ 2 := fun h ↦ hn_odd (h ▸ Nat.dvd_of_mem_primeFactors hp)
  have := hp_prime.two_le
  change 3 ≤ p
  omega

private lemma card_sdiff_take_eq {n m : ℕ} (_hn : n ≠ 0) :
    let L := n.primeFactors.sort (· ≤ ·)
    let ℓ := (L.take m).prod
    (n.primeFactors \ ℓ.primeFactors).card = n.primeFactors.card - m := by
  intro L _
  have hnodup : L.Nodup := Finset.sort_nodup _ _
  have hL_len : L.length = n.primeFactors.card := Finset.length_sort _
  rw [sdiff_take_primeFactors_eq n m,
    List.toFinset_card_of_nodup (hnodup.sublist (List.drop_sublist _ _)),
    List.length_drop, hL_len]

private lemma squarefreeDivisorCount_take_eq {n m : ℕ} (hm : m ≤ n.primeFactors.card) :
    let L := n.primeFactors.sort (· ≤ ·)
    squarefreeDivisorCount (L.take m).prod = 2 ^ m := by
  intro L
  have hnodup : L.Nodup := Finset.sort_nodup _ _
  have hL_len : L.length = n.primeFactors.card := Finset.length_sort _
  rw [squarefreeDivisorCount_def, primeFactors_take_prod_eq n m,
    List.toFinset_card_of_nodup (hnodup.sublist (List.take_sublist _ _)), List.length_take_of_le]
  omega

private def prodTakeSmallPrimes (b : ℕ) : ℕ :=
  (smallPrimesList.take b).prod

private def invSumNumerSmallPrimes (a b : ℕ) : ℕ :=
  ((List.range (b - a)).map fun j ↦ prodTakeSmallPrimes b / smallPrimesList[a + j]!).foldr (· + ·) 0

private lemma list_foldr_add (k : ℕ) (l : List ℕ) :
    l.foldr (· + ·) k = l.foldr (· + ·) 0 + k := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [ih, Nat.add_assoc]

private lemma sum_range_eq_list_foldr (n : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ Finset.range n, f j = ((List.range n).map f).foldr (· + ·) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.map_singleton,
      List.foldr_append, List.foldr_cons, List.foldr_nil, Nat.add_zero, list_foldr_add (f n)]

private lemma smallPrimesList_pos : ∀ p ∈ smallPrimesList, 0 < p := by decide

private lemma getElem!_smallPrimesList_mem_take {i b : ℕ} (hi : i < b)
    (hb : b ≤ smallPrimesList.length) :
    smallPrimesList[i]! ∈ smallPrimesList.take b := by
  have hi_len : i < smallPrimesList.length := lt_of_lt_of_le hi hb
  have hi_take : i < (smallPrimesList.take b).length := by
    rw [List.length_take_of_le hb]; exact hi
  have heq : smallPrimesList[i]! = (smallPrimesList.take b)[i] := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi_len, Option.getD_some,
      List.getElem_take]
  rw [heq]
  exact List.getElem_mem hi_take

private lemma sum_Ico_smallPrimes_lt (a b num den : ℕ)
    (hb : b ≤ smallPrimesList.length) (hden : 0 < den)
    (hlt : invSumNumerSmallPrimes a b * den < num * prodTakeSmallPrimes b) :
    (∑ i ∈ Finset.Ico a b, (1 : ℝ) / (smallPrimesList[i]! : ℝ)) <
      (num : ℝ) / (den : ℝ) := by
  set D := prodTakeSmallPrimes b
  have hD_pos : 0 < D :=
    List.prod_pos fun p hp ↦ smallPrimesList_pos p (List.mem_of_mem_take hp)
  have hsum_eq :
      (D : ℝ) * ∑ i ∈ Finset.Ico a b, (1 : ℝ) / (smallPrimesList[i]! : ℝ) =
        (invSumNumerSmallPrimes a b : ℝ) := by
    rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    have hcongr :
        (∑ j ∈ Finset.range (b - a), (D : ℝ) * ((1 : ℝ) / (smallPrimesList[a + j]! : ℝ))) =
          ∑ j ∈ Finset.range (b - a), ((D / smallPrimesList[a + j]! : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : a + j < b := by have := Finset.mem_range.mp hj; omega
      have hmem := getElem!_smallPrimesList_mem_take hj_lt hb
      have hp_pos : 0 < smallPrimesList[a + j]! :=
        smallPrimesList_pos _ (List.mem_of_mem_take hmem)
      have hdvd : smallPrimesList[a + j]! ∣ D := List.dvd_prod hmem
      rw [mul_one_div, Nat.cast_div hdvd (Nat.cast_ne_zero.mpr hp_pos.ne')]
    rw [hcongr, ← Nat.cast_sum, sum_range_eq_list_foldr, invSumNumerSmallPrimes]
  have hD_pos_r : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  have hden_pos_r : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hlt_r : (invSumNumerSmallPrimes a b : ℝ) * (den : ℝ) < (num : ℝ) * (D : ℝ) := by
    exact_mod_cast hlt
  rw [← hsum_eq] at hlt_r
  have hmul :
      (D : ℝ) * ((∑ i ∈ Finset.Ico a b, (1 : ℝ) / (smallPrimesList[i]! : ℝ)) * (den : ℝ)) <
        (D : ℝ) * (num : ℝ) := by
    linarith only [hlt_r]
  have hmul2 := lt_of_mul_lt_mul_left hmul hD_pos_r.le
  exact (lt_div_iff₀ hden_pos_r).mpr hmul2

private lemma sieve_r2_d2_step
    {F : Type*} [Field F] [Fintype F]
    (hq_gt2 : 2 < Fintype.card F) (hr_dvd : 2 ∣ Fintype.card F - 1)
    {ℓ ℓ' : ℕ} (hℓ_pos : 0 < ℓ) (hℓ_dvd : ℓ ∣ Fintype.card F - 1)
    (hℓ'_pos : 0 < ℓ') (hℓ'_dvd : ℓ' ∣ (Fintype.card F - 1) / 2)
    {f : FractionRing (MvPolynomial (Fin 2) F)}
    (hDelta : f ∈ DeltaSet F 2) (hnonmon : NoPrimMonomialPowerFactor f)
    {s₁ s₂ : ℝ} (δ_lb : ℝ) (t₁_ub t₂_ub : ℕ) {W₁ W₂ : ℕ}
    (hs1 : (∑ p ∈ (Fintype.card F - 1).primeFactors \ ℓ.primeFactors,
      (1 : ℝ) / (p : ℝ)) ≤ s₁)
    (hs2 : (∑ p ∈ ((Fintype.card F - 1) / 2).primeFactors \ ℓ'.primeFactors,
      (1 : ℝ) / (p : ℝ)) ≤ s₂)
    (hδ_lb_pos : 0 < δ_lb) (hδ_lb_le : δ_lb ≤ 1 - s₁ - s₂)
    (ht1 : ((Fintype.card F - 1).primeFactors \ ℓ.primeFactors).card ≤ t₁_ub)
    (ht2 : (((Fintype.card F - 1) / 2).primeFactors \ ℓ'.primeFactors).card ≤ t₂_ub)
    (ht_ge1 : 1 ≤ t₁_ub + t₂_ub)
    (hW1 : (squarefreeDivisorCount ℓ : ℝ) = (W₁ : ℝ))
    (hW2 : (squarefreeDivisorCount ℓ' : ℝ) = (W₂ : ℝ))
    (hbound_num :
      (2 : ℝ) * (2 : ℝ) * ((((t₁_ub + t₂_ub : ℕ) : ℝ) - 1) / δ_lb + 2) *
        (W₁ : ℝ) * (W₂ : ℝ) < Real.sqrt (Fintype.card F : ℝ)) :
    Fintype.card F ∈ mathfrakB 2 f := by
  set P₁ := (Fintype.card F - 1).primeFactors \ ℓ.primeFactors
  set P₂ := ((Fintype.card F - 1) / 2).primeFactors \ ℓ'.primeFactors
  set δ : ℝ := 1 - (∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) - ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ)
  have hδ_ge : δ_lb ≤ δ := by dsimp only [δ]; linarith only [hs1, hs2, hδ_lb_le]
  have hδ_pos : 0 < δ := lt_of_lt_of_le hδ_lb_pos hδ_ge
  have hbound :
      let P₁' := (Fintype.card F - 1).primeFactors \ ℓ.primeFactors
      let P₂' := ((Fintype.card F - 1) / 2).primeFactors \ ℓ'.primeFactors
      let δ' : ℝ := 1 - (∑ p ∈ P₁', (1 : ℝ) / (p : ℝ)) - ∑ p ∈ P₂', (1 : ℝ) / (p : ℝ)
      let S_sieve : ℝ := (((P₁'.card + P₂'.card : ℕ) : ℝ) - 1) / δ' + 2
      (2 : ℝ) * (2 : ℝ) * S_sieve *
        (squarefreeDivisorCount ℓ : ℝ) * (squarefreeDivisorCount ℓ' : ℝ) <
        Real.sqrt (Fintype.card F : ℝ) := by
    dsimp only
    rw [hW1, hW2]
    set S_sieve : ℝ := (((P₁.card + P₂.card : ℕ) : ℝ) - 1) / δ + 2
    have hS_le : S_sieve ≤ ((((t₁_ub + t₂_ub : ℕ) : ℝ) - 1) / δ_lb + 2) := by
      dsimp only [S_sieve]
      have hnum_le : (((P₁.card + P₂.card : ℕ) : ℝ) - 1) ≤ ((t₁_ub + t₂_ub : ℕ) : ℝ) - 1 := by
        have : (P₁.card + P₂.card : ℕ) ≤ t₁_ub + t₂_ub := Nat.add_le_add ht1 ht2
        have : ((P₁.card + P₂.card : ℕ) : ℝ) ≤ ((t₁_ub + t₂_ub : ℕ) : ℝ) := by exact_mod_cast this
        linarith only [this]
      by_cases hp0 : P₁.card + P₂.card = 0
      · have hneg : (((P₁.card + P₂.card : ℕ) : ℝ) - 1) / δ ≤ 0 := by
          rw [hp0]
          norm_num
          exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hδ_pos.le
        have hpos_ub : 0 ≤ (((t₁_ub + t₂_ub : ℕ) : ℝ) - 1) / δ_lb := by
          have : (1 : ℝ) ≤ ((t₁_ub + t₂_ub : ℕ) : ℝ) := by exact_mod_cast ht_ge1
          exact div_nonneg (by linarith only [this]) hδ_lb_pos.le
        linarith only [hneg, hpos_ub]
      · have hnum_nn : 0 ≤ (((P₁.card + P₂.card : ℕ) : ℝ) - 1) := by
          have : (1 : ℝ) ≤ ((P₁.card + P₂.card : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hp0)
          linarith only [this]
        have h1 : (((P₁.card + P₂.card : ℕ) : ℝ) - 1) / δ ≤
            (((t₁_ub + t₂_ub : ℕ) : ℝ) - 1) / δ :=
          div_le_div_of_nonneg_right hnum_le hδ_pos.le
        have h2 : (((t₁_ub + t₂_ub : ℕ) : ℝ) - 1) / δ ≤
            (((t₁_ub + t₂_ub : ℕ) : ℝ) - 1) / δ_lb :=
          div_le_div_of_nonneg_left (hnum_nn.trans hnum_le) hδ_lb_pos hδ_ge
        linarith only [h1, h2]
    have hcoeff_nn : 0 ≤ (2 : ℝ) * (2 : ℝ) * (W₁ : ℝ) * (W₂ : ℝ) := by positivity
    have hprod_le :
        (2 : ℝ) * (2 : ℝ) * S_sieve * (W₁ : ℝ) * (W₂ : ℝ) ≤
          (2 : ℝ) * (2 : ℝ) * ((((t₁_ub + t₂_ub : ℕ) : ℝ) - 1) / δ_lb + 2) *
            (W₁ : ℝ) * (W₂ : ℝ) := by
      calc (2 : ℝ) * (2 : ℝ) * S_sieve * (W₁ : ℝ) * (W₂ : ℝ)
          = ((2 : ℝ) * (2 : ℝ) * (W₁ : ℝ) * (W₂ : ℝ)) * S_sieve := by ring
        _ ≤ ((2 : ℝ) * (2 : ℝ) * (W₁ : ℝ) * (W₂ : ℝ)) *
              ((((t₁_ub + t₂_ub : ℕ) : ℝ) - 1) / δ_lb + 2) :=
            mul_le_mul_of_nonneg_left hS_le hcoeff_nn
        _ = (2 : ℝ) * (2 : ℝ) * ((((t₁_ub + t₂_ub : ℕ) : ℝ) - 1) / δ_lb + 2) *
              (W₁ : ℝ) * (W₂ : ℝ) := by ring
    exact lt_of_le_of_lt hprod_le hbound_num
  exact (improved_sieve hq_gt2 (by decide) hr_dvd hℓ_pos hℓ_dvd hℓ'_pos hℓ'_dvd
    hDelta hnonmon hδ_pos hbound).2

/-- Explicit threshold for $r = 2$, $d = 2$, and $q \equiv 1 \pmod 4$: when
$q > 4.072 \times 10^9$, every $f \in \Delta_q(2)$ satisfying `NoPrimMonomialPowerFactor f` has
$q \in \mathfrak{B}_f$. -/
theorem mem_mathfrakB_of_r2_d2_mod4_eq1
    {F : Type*} [Field F] [Fintype F]
    (hq_mod : Fintype.card F % 4 = 1)
    (hq_gt : (4.072e9 : ℝ) < (Fintype.card F : ℝ))
    {f : FractionRing (MvPolynomial (Fin 2) F)}
    (hDelta : f ∈ DeltaSet F 2)
    (hnonmon : NoPrimMonomialPowerFactor f) :
    Fintype.card F ∈ mathfrakB 2 f := by
  set q := Fintype.card F
  have hq_ge : 4072000001 ≤ q := by
    have : (4072000000 : ℝ) < (q : ℝ) := by linarith
    have : 4072000000 < q := by exact_mod_cast this
    omega
  have hq_gt2 : 2 < q := by omega
  set q1 := q - 1
  have hq1_pos : 0 < q1 := by omega
  have hr_dvd : 2 ∣ q1 := by omega
  set R₀ := q1 / 2
  have hR₀_pos : 0 < R₀ := by omega
  have hpf_eq : q1.primeFactors = R₀.primeFactors := by
    have hq1_eq : q1 = 2 * R₀ := by omega
    have h2_dvd : 2 ∣ R₀ := by omega
    rw [hq1_eq, Nat.primeFactors_mul (by decide) hR₀_pos.ne', Nat.Prime.primeFactors Nat.prime_two]
    exact Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2_dvd, hR₀_pos.ne'⟩))
  set k := q1.primeFactors.card
  by_cases hk18 : 18 ≤ k
  · have hprod18 : (smallPrimesList.take 18).prod ≤ q1 :=
      prod_first_primes_le_of_card_ge hq1_pos (by decide) hk18
    have hq_big : (7.65712e18 : ℝ) * ((2 : ℝ) * (2 : ℝ)) ^ 6 < (q : ℝ) := by
      have hnum_prod : (smallPrimesList.take 18).prod = 117288381359406970983270 := by decide
      rw [hnum_prod] at hprod18
      have hq1_r : (117288381359406970983270 : ℝ) ≤ (q1 : ℝ) := by exact_mod_cast hprod18
      have hq_r : (q1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
      linarith only [hq1_r, hq_r]
    exact mem_mathfrakB_of_gt_explicit_C (by decide) (by decide) hr_dvd hDelta hnonmon hq_big
  · push Not at hk18
    by_cases hk12 : 12 ≤ k
    · set L := q1.primeFactors.sort (· ≤ ·)
      set ℓ := (L.take 5).prod
      have hs1 : (∑ p ∈ q1.primeFactors \ ℓ.primeFactors, (1 : ℝ) / (p : ℝ)) ≤
          (430365 : ℝ) / (1000000 : ℝ) :=
        (sum_inv_sdiff_take_le (k := 17) hq1_pos.ne' (by omega) (by omega) (by decide)).trans
          (sum_Ico_smallPrimes_lt 5 17 430365 1000000 (by decide) (by decide) (by decide)).le
      have hs2 : (∑ p ∈ R₀.primeFactors \ ℓ.primeFactors, (1 : ℝ) / (p : ℝ)) ≤
          (430365 : ℝ) / (1000000 : ℝ) := by rw [← hpf_eq]; exact hs1
      have ht1 : (q1.primeFactors \ ℓ.primeFactors).card ≤ 12 := by
        rw [card_sdiff_take_eq hq1_pos.ne']; omega
      have ht2 : (R₀.primeFactors \ ℓ.primeFactors).card ≤ 12 := by rw [← hpf_eq]; exact ht1
      have hW : (squarefreeDivisorCount ℓ : ℝ) = (32 : ℕ) := by
        exact_mod_cast squarefreeDivisorCount_take_eq (n := q1) (m := 5) (by omega)
      have hprod12 : (smallPrimesList.take 12).prod ≤ q1 :=
        prod_first_primes_le_of_card_ge hq1_pos (by decide) hk12
      have hsqrt12 : (685000 : ℝ) < Real.sqrt (q : ℝ) := by
        have hnum12 : (smallPrimesList.take 12).prod = 7420738134810 := by decide
        rw [hnum12] at hprod12
        have h1 : (7420738134810 : ℝ) ≤ (q1 : ℝ) := by exact_mod_cast hprod12
        have h2 : (q1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
        have hsq : (685000 : ℝ) ^ 2 < (q : ℝ) := by linarith only [h1, h2]
        nlinarith [Real.sqrt_nonneg (q : ℝ), Real.sq_sqrt (Nat.cast_nonneg q)]
      have hnum :
          (2 : ℝ) * (2 : ℝ) * ((((12 + 12 : ℕ) : ℝ) - 1) / (13927 / 100000 : ℝ) + 2) *
            (32 : ℕ) * (32 : ℕ) ≤ 685000 := by norm_num
      exact sieve_r2_d2_step hq_gt2 hr_dvd (prod_take_primeFactors_dvd q1 5).1
        (prod_take_primeFactors_dvd q1 5).2 (prod_take_primeFactors_dvd q1 5).1
        (prod_take_dvd_of_primeFactors_eq hpf_eq) hDelta hnonmon
        (13927 / 100000 : ℝ) 12 12 hs1 hs2 (by norm_num) (by norm_num) ht1 ht2
        (by omega) hW hW (hnum.trans_lt hsqrt12)
    · push Not at hk12
      by_cases hk10 : 10 ≤ k
      · set L := q1.primeFactors.sort (· ≤ ·)
        set ℓ := (L.take 4).prod
        have hs1 : (∑ p ∈ q1.primeFactors \ ℓ.primeFactors, (1 : ℝ) / (p : ℝ)) ≤
            (389507 : ℝ) / (1000000 : ℝ) :=
          (sum_inv_sdiff_take_le (k := 11) hq1_pos.ne' (by omega) (by omega) (by decide)).trans
            (sum_Ico_smallPrimes_lt 4 11 389507 1000000 (by decide) (by decide) (by decide)).le
        have hs2 : (∑ p ∈ R₀.primeFactors \ ℓ.primeFactors, (1 : ℝ) / (p : ℝ)) ≤
            (389507 : ℝ) / (1000000 : ℝ) := by rw [← hpf_eq]; exact hs1
        have ht1 : (q1.primeFactors \ ℓ.primeFactors).card ≤ 7 := by
          rw [card_sdiff_take_eq hq1_pos.ne']; omega
        have ht2 : (R₀.primeFactors \ ℓ.primeFactors).card ≤ 7 := by rw [← hpf_eq]; exact ht1
        have hW : (squarefreeDivisorCount ℓ : ℝ) = (16 : ℕ) := by
          exact_mod_cast squarefreeDivisorCount_take_eq (n := q1) (m := 4) (by omega)
        have hprod10 : (smallPrimesList.take 10).prod ≤ q1 :=
          prod_first_primes_le_of_card_ge hq1_pos (by decide) hk10
        have hsqrt10 : (80000 : ℝ) < Real.sqrt (q : ℝ) := by
          have hnum10 : (smallPrimesList.take 10).prod = 6469693230 := by decide
          rw [hnum10] at hprod10
          have h1 : (6469693230 : ℝ) ≤ (q1 : ℝ) := by exact_mod_cast hprod10
          have h2 : (q1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
          have hsq : (80000 : ℝ) ^ 2 < (q : ℝ) := by linarith only [h1, h2]
          nlinarith [Real.sqrt_nonneg (q : ℝ), Real.sq_sqrt (Nat.cast_nonneg q)]
        have hnum :
            (2 : ℝ) * (2 : ℝ) * ((((7 + 7 : ℕ) : ℝ) - 1) / (220986 / 1000000 : ℝ) + 2) *
              (16 : ℕ) * (16 : ℕ) ≤ 80000 := by norm_num
        exact sieve_r2_d2_step hq_gt2 hr_dvd (prod_take_primeFactors_dvd q1 4).1
          (prod_take_primeFactors_dvd q1 4).2 (prod_take_primeFactors_dvd q1 4).1
          (prod_take_dvd_of_primeFactors_eq hpf_eq) hDelta hnonmon
          (220986 / 1000000 : ℝ) 7 7 hs1 hs2 (by norm_num) (by norm_num) ht1 ht2
          (by omega) hW hW (hnum.trans_lt hsqrt10)
      · push Not at hk10
        have hq_sqrt_gt : (63812 : ℝ) < Real.sqrt (q : ℝ) := by
          have : (63812 : ℝ) ^ 2 < (q : ℝ) := by linarith only [hq_gt]
          nlinarith [Real.sqrt_nonneg (q : ℝ), Real.sq_sqrt (Nat.cast_nonneg q)]
        by_cases hk3 : 3 ≤ k
        · set L := q1.primeFactors.sort (· ≤ ·)
          set ℓ := (L.take 3).prod
          have hs1 : (∑ p ∈ q1.primeFactors \ ℓ.primeFactors, (1 : ℝ) / (p : ℝ)) ≤
              (465625 : ℝ) / (1000000 : ℝ) :=
            (sum_inv_sdiff_take_le (k := 9) hq1_pos.ne' (by omega) (by omega) (by decide)).trans
              (sum_Ico_smallPrimes_lt 3 9 465625 1000000 (by decide) (by decide) (by decide)).le
          have hs2 : (∑ p ∈ R₀.primeFactors \ ℓ.primeFactors, (1 : ℝ) / (p : ℝ)) ≤
              (465625 : ℝ) / (1000000 : ℝ) := by rw [← hpf_eq]; exact hs1
          have ht1 : (q1.primeFactors \ ℓ.primeFactors).card ≤ 6 := by
            rw [card_sdiff_take_eq hq1_pos.ne']; omega
          have ht2 : (R₀.primeFactors \ ℓ.primeFactors).card ≤ 6 := by rw [← hpf_eq]; exact ht1
          have hW : (squarefreeDivisorCount ℓ : ℝ) = (8 : ℕ) := by
            exact_mod_cast squarefreeDivisorCount_take_eq (n := q1) (m := 3) (by omega)
          have hnum :
              (2 : ℝ) * (2 : ℝ) * ((((6 + 6 : ℕ) : ℝ) - 1) / (6875 / 100000 : ℝ) + 2) *
                (8 : ℕ) * (8 : ℕ) ≤ 63812 := by norm_num
          exact sieve_r2_d2_step hq_gt2 hr_dvd (prod_take_primeFactors_dvd q1 3).1
            (prod_take_primeFactors_dvd q1 3).2 (prod_take_primeFactors_dvd q1 3).1
            (prod_take_dvd_of_primeFactors_eq hpf_eq) hDelta hnonmon
            (6875 / 100000 : ℝ) 6 6 hs1 hs2 (by norm_num) (by norm_num) ht1 ht2
            (by omega) hW hW (hnum.trans_lt hq_sqrt_gt)
        · have hW_le4 : (squarefreeDivisorCount q1 : ℝ) ≤ 4 := by
            have hle : squarefreeDivisorCount q1 ≤ 4 := by
              rw [squarefreeDivisorCount_def]
              calc 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
                _ = 4 := by norm_num
            exact_mod_cast hle
          have hWR_le4 : (squarefreeDivisorCount R₀ : ℝ) ≤ 4 := by
            rw [squarefreeDivisorCount_def, ← hpf_eq, ← squarefreeDivisorCount_def]
            exact hW_le4
          have hbound :
              (2 : ℝ) * (2 : ℝ) * (squarefreeDivisorCount q1 : ℝ) *
                (squarefreeDivisorCount R₀ : ℝ) < Real.sqrt (q : ℝ) := by
            have hW0 : 0 ≤ (squarefreeDivisorCount q1 : ℝ) := Nat.cast_nonneg _
            have hWR0 : 0 ≤ (squarefreeDivisorCount R₀ : ℝ) := Nat.cast_nonneg _
            nlinarith only [hW_le4, hWR_le4, hW0, hWR0, hq_sqrt_gt]
          exact (sufficient_condition hq_gt2 (by decide) hr_dvd hDelta hnonmon hbound).2

/-- Explicit threshold for $r = 2$, $d = 2$, and $q \equiv 3 \pmod 4$: when
$q > 9.026 \times 10^8$, every $f \in \Delta_q(2)$ satisfying `NoPrimMonomialPowerFactor f` has
$q \in \mathfrak{B}_f$. -/
theorem mem_mathfrakB_of_r2_d2_mod4_eq3
    {F : Type*} [Field F] [Fintype F]
    (hq_mod : Fintype.card F % 4 = 3)
    (hq_gt : (9.026e8 : ℝ) < (Fintype.card F : ℝ))
    {f : FractionRing (MvPolynomial (Fin 2) F)}
    (hDelta : f ∈ DeltaSet F 2)
    (hnonmon : NoPrimMonomialPowerFactor f) :
    Fintype.card F ∈ mathfrakB 2 f := by
  set q := Fintype.card F
  have hq_ge : 902600001 ≤ q := by
    have : (902600000 : ℝ) < (q : ℝ) := by linarith
    have : 902600000 < q := by exact_mod_cast this
    omega
  have hq_gt2 : 2 < q := by omega
  set q1 := q - 1
  have hq1_pos : 0 < q1 := by omega
  have hr_dvd : 2 ∣ q1 := by omega
  set R₀ := q1 / 2
  have hR₀_pos : 0 < R₀ := by omega
  have hR₀_odd : ¬ 2 ∣ R₀ := by omega
  have hpf_eq : q1.primeFactors = insert 2 R₀.primeFactors := by
    have hq1_eq : q1 = 2 * R₀ := by omega
    rw [hq1_eq, Nat.primeFactors_mul (by decide) hR₀_pos.ne', Nat.Prime.primeFactors Nat.prime_two,
      Finset.singleton_union]
  have h2_not_R₀ : 2 ∉ R₀.primeFactors := fun h ↦
    hR₀_odd (Nat.dvd_of_mem_primeFactors h)
  set k := q1.primeFactors.card
  have hk_eq : k = R₀.primeFactors.card + 1 := by
    dsimp only [k]; rw [hpf_eq, Finset.card_insert_of_notMem h2_not_R₀]
  by_cases hk17 : 17 ≤ k
  · have hprod17 : (smallPrimesList.take 17).prod ≤ q1 :=
      prod_first_primes_le_of_card_ge hq1_pos (by decide) hk17
    have hq_big : (7.65712e18 : ℝ) * (2 : ℝ) ^ 6 < (q : ℝ) := by
      have hnum17 : (smallPrimesList.take 17).prod = 1922760350154212639070 := by decide
      rw [hnum17] at hprod17
      have h1 : (1922760350154212639070 : ℝ) ≤ (q1 : ℝ) := by exact_mod_cast hprod17
      have h2 : (q1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
      linarith only [h1, h2]
    exact mem_mathfrakB_of_r2_mod4_eq3_gt (by decide) hq_mod hDelta hnonmon hq_big
  · push Not at hk17
    by_cases hk11 : 11 ≤ k
    · set L₁ := q1.primeFactors.sort (· ≤ ·)
      set L₂ := R₀.primeFactors.sort (· ≤ ·)
      set ℓ := (L₁.take 4).prod
      set ℓ' := (L₂.take 4).prod
      have hs1 : (∑ p ∈ q1.primeFactors \ ℓ.primeFactors, (1 : ℝ) / (p : ℝ)) ≤
          (5044 : ℝ) / (10000 : ℝ) :=
        (sum_inv_sdiff_take_le (k := 16) hq1_pos.ne' (by omega) (by omega) (by decide)).trans
          (sum_Ico_smallPrimes_lt 4 16 5044 10000 (by decide) (by decide) (by decide)).le
      have hs2 : (∑ p ∈ R₀.primeFactors \ ℓ'.primeFactors, (1 : ℝ) / (p : ℝ)) ≤
          (4135 : ℝ) / (10000 : ℝ) :=
        (sum_inv_sdiff_take_odd_le (k := 15) hR₀_pos.ne' hR₀_odd (by omega) (by omega)
          (by decide)).trans
          (sum_Ico_smallPrimes_lt 5 16 4135 10000 (by decide) (by decide) (by decide)).le
      have ht1 : (q1.primeFactors \ ℓ.primeFactors).card ≤ 12 := by
        rw [card_sdiff_take_eq hq1_pos.ne']; omega
      have ht2 : (R₀.primeFactors \ ℓ'.primeFactors).card ≤ 11 := by
        rw [card_sdiff_take_eq hR₀_pos.ne']; omega
      have hW1 : (squarefreeDivisorCount ℓ : ℝ) = (16 : ℕ) := by
        exact_mod_cast squarefreeDivisorCount_take_eq (n := q1) (m := 4) (by omega)
      have hW2 : (squarefreeDivisorCount ℓ' : ℝ) = (16 : ℕ) := by
        exact_mod_cast squarefreeDivisorCount_take_eq (n := R₀) (m := 4) (by omega)
      have hprod11 : (smallPrimesList.take 11).prod ≤ q1 :=
        prod_first_primes_le_of_card_ge hq1_pos (by decide) hk11
      have hsqrt11 : (447839 : ℝ) < Real.sqrt (q : ℝ) := by
        have hnum11 : (smallPrimesList.take 11).prod = 200560490130 := by decide
        rw [hnum11] at hprod11
        have h1 : (200560490130 : ℝ) ≤ (q1 : ℝ) := by exact_mod_cast hprod11
        have h2 : (q1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
        have hsq : (447839 : ℝ) ^ 2 < (q : ℝ) := by linarith only [h1, h2]
        nlinarith [Real.sqrt_nonneg (q : ℝ), Real.sq_sqrt (Nat.cast_nonneg q)]
      have hnum :
          (2 : ℝ) * (2 : ℝ) * ((((12 + 11 : ℕ) : ℝ) - 1) / (821 / 10000 : ℝ) + 2) *
            (16 : ℕ) * (16 : ℕ) ≤ 447839 := by norm_num
      exact sieve_r2_d2_step hq_gt2 hr_dvd (prod_take_primeFactors_dvd q1 4).1
        (prod_take_primeFactors_dvd q1 4).2 (prod_take_primeFactors_dvd R₀ 4).1
        (prod_take_primeFactors_dvd R₀ 4).2 hDelta hnonmon (821 / 10000 : ℝ) 12 11
        hs1 hs2 (by norm_num) (by norm_num) ht1 ht2 (by omega) hW1 hW2 (hnum.trans_lt hsqrt11)
    · push Not at hk11
      have hq_sqrt_gt : (30043 : ℝ) < Real.sqrt (q : ℝ) := by
        have : (30043 : ℝ) ^ 2 < (q : ℝ) := by linarith only [hq_gt]
        nlinarith [Real.sqrt_nonneg (q : ℝ), Real.sq_sqrt (Nat.cast_nonneg q)]
      by_cases hk4 : 4 ≤ k
      · set L₁ := q1.primeFactors.sort (· ≤ ·)
        set L₂ := R₀.primeFactors.sort (· ≤ ·)
        set ℓ := (L₁.take 3).prod
        set ℓ' := (L₂.take 3).prod
        have hs1 : (∑ p ∈ q1.primeFactors \ ℓ.primeFactors, (1 : ℝ) / (p : ℝ)) ≤
            (5002 : ℝ) / (10000 : ℝ) :=
          (sum_inv_sdiff_take_le (k := 10) hq1_pos.ne' (by omega) (by omega) (by decide)).trans
            (sum_Ico_smallPrimes_lt 3 10 5002 10000 (by decide) (by decide) (by decide)).le
        have hs2 : (∑ p ∈ R₀.primeFactors \ ℓ'.primeFactors, (1 : ℝ) / (p : ℝ)) ≤
            (3573 : ℝ) / (10000 : ℝ) :=
          (sum_inv_sdiff_take_odd_le (k := 9) hR₀_pos.ne' hR₀_odd (by omega) (by omega)
            (by decide)).trans
            (sum_Ico_smallPrimes_lt 4 10 3573 10000 (by decide) (by decide) (by decide)).le
        have ht1 : (q1.primeFactors \ ℓ.primeFactors).card ≤ 7 := by
          rw [card_sdiff_take_eq hq1_pos.ne']; omega
        have ht2 : (R₀.primeFactors \ ℓ'.primeFactors).card ≤ 6 := by
          rw [card_sdiff_take_eq hR₀_pos.ne']; omega
        have hW1 : (squarefreeDivisorCount ℓ : ℝ) = (8 : ℕ) := by
          exact_mod_cast squarefreeDivisorCount_take_eq (n := q1) (m := 3) (by omega)
        have hW2 : (squarefreeDivisorCount ℓ' : ℝ) = (8 : ℕ) := by
          exact_mod_cast squarefreeDivisorCount_take_eq (n := R₀) (m := 3) (by omega)
        have hnum :
            (2 : ℝ) * (2 : ℝ) * ((((7 + 6 : ℕ) : ℝ) - 1) / (1425 / 10000 : ℝ) + 2) *
              (8 : ℕ) * (8 : ℕ) ≤ 30043 := by norm_num
        exact sieve_r2_d2_step hq_gt2 hr_dvd (prod_take_primeFactors_dvd q1 3).1
          (prod_take_primeFactors_dvd q1 3).2 (prod_take_primeFactors_dvd R₀ 3).1
          (prod_take_primeFactors_dvd R₀ 3).2 hDelta hnonmon (1425 / 10000 : ℝ) 7 6
          hs1 hs2 (by norm_num) (by norm_num) ht1 ht2 (by omega) hW1 hW2 (hnum.trans_lt hq_sqrt_gt)
      · have hW_le8 : (squarefreeDivisorCount q1 : ℝ) ≤ 8 := by
          have hle : squarefreeDivisorCount q1 ≤ 8 := by
            rw [squarefreeDivisorCount_def]
            calc 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
              _ = 8 := by norm_num
          exact_mod_cast hle
        have hWR_le4 : (squarefreeDivisorCount R₀ : ℝ) ≤ 4 := by
          have hle : squarefreeDivisorCount R₀ ≤ 4 := by
            rw [squarefreeDivisorCount_def]
            calc 2 ^ R₀.primeFactors.card ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
              _ = 4 := by norm_num
          exact_mod_cast hle
        have hbound :
            (2 : ℝ) * (2 : ℝ) * (squarefreeDivisorCount q1 : ℝ) *
              (squarefreeDivisorCount R₀ : ℝ) < Real.sqrt (q : ℝ) := by
          have hW0 : 0 ≤ (squarefreeDivisorCount q1 : ℝ) := Nat.cast_nonneg _
          have hWR0 : 0 ≤ (squarefreeDivisorCount R₀ : ℝ) := Nat.cast_nonneg _
          nlinarith only [hW_le8, hWR_le4, hW0, hWR0, hq_sqrt_gt]
        exact (sufficient_condition hq_gt2 (by decide) hr_dvd hDelta hnonmon hbound).2

end SieveThresholdsR2D2

end Papers.arxiv_2410_03836
