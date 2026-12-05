module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, "On properties of Schmidt
   Decomposition", arXiv:2411.05703 (v1), https://arxiv.org/abs/2411.05703. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.ExactThreeCover.PolyTime
public import Mathlib.Data.Nat.Nth
public import Papers.arxiv_2411_05703.ComplexityDefs

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.ExactThreeCover.Defs
import PaperLib.Computability.Complexity.KarpReduction.Basic
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.PrimeCounting

/-!
# NP-Completeness of `SCHMIDT-PARTITION` (Theorem 4) and Highest Schmidt Number (Corollary 1)

Formalizes **Theorem 4** (`\label{thm:Spart}`, `main.tex`, lines 291–296) and **Corollary 1**
(`main.tex`, lines 298–300) of Mithilesh Kumar, *"On properties of Schmidt Decomposition"*,
`arXiv:2411.05703v1`, under standard Lean axioms.

While `main.tex` (lines 294–296) reduces `SCHMIDT-PARTITION` forward to logarithmic Subset Sum
(which proves containment rather than hardness and would blow up exponentially under $a_i \mapsto
2^{a_i}$ in binary encoding), binary `SCHMIDT-PARTITION` is genuinely $\mathrm{NP}$-complete by a
polynomial-time many-one reduction from Exact Cover by 3-Sets
(`Computability.exactThreeCoverLanguage`) using the first $n + 1$ primes bounded quadratically via
central binomial coefficients (`nth_prime_le`).

## Main declarations

- `Papers.«arxiv-2411.05703».nth_prime_le`: elementary Chebyshev-style quadratic upper bound
  $p_k \le 2(k + 2)^2$.
- `Papers.«arxiv-2411.05703».x3cToSchmidtPartition`,
  `x3cToSchmidtPartition_mem_iff`, `computableInPolyTime_x3cToSchmidtPartition`,
  `polyTimeManyOneReducible_exactThreeCover_schmidtPartition`: polynomial-time Karp reduction from
  `Computability.exactThreeCoverLanguage` to `schmidtPartitionLanguage`.
- `Papers.«arxiv-2411.05703».schmidtPartitionLanguage_isNPHard`,
  `schmidtPartitionLanguage_isNPComplete`: **Theorem 4** (`\label{thm:Spart}`).
- `Papers.«arxiv-2411.05703».maxBipartiteSchmidtNumber`,
  `exists_state_achieving_maxBipartiteSchmidtNumber`, `schmidtRank_le_maxBipartiteSchmidtNumber`,
  `mem_schmidtPartitionLanguage_iff_le_maxBipartiteSchmidtNumber`,
  `highestSchmidtThresholdLanguage_isNPComplete`,
  `inP_schmidtPartition_of_computableInPolyTime_maxBipartiteSchmidtNumber`: **Corollary 1**.

## Source correspondence

- `main.tex`, Section II: **Theorem 4** (`\label{thm:Spart}`,
  lines 291–296) and **Corollary 1** (lines 298–300).

## Formalization notes

See `Papers/arxiv-2411.05703/README.md` for the proof-direction note on Theorem 4 (`main.tex`,
lines 294–296) and the threshold-decision versus search framing of Corollary 1.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_05703

open Computability Scheduling

/-! ### 1. Quadratic Upper Bound on the $k$-th Prime -/

section PrimeBound

private lemma two_mul_sq_add_one_le_two_pow (k : ℕ) : 2 * (k + 2) ^ 2 + 1 ≤ 2 ^ (k + 4) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases k with _ | k
    · decide
    · have hk3 : 3 ≤ k + 3 := by omega
      have h2 : 2 * ((k + 3) + 1) ^ 2 + 1 ≤ 2 * (2 * (k + 3) ^ 2 + 1) := by nlinarith
      have h3 : 2 * (k + 3) ^ 2 + 1 ≤ 2 ^ (k + 5) := by simpa [add_assoc] using ih
      have h4 : 2 * 2 ^ (k + 5) = 2 ^ ((k + 5) + 1) := (pow_succ' 2 (k + 5)).symm
      calc 2 * (k + 1 + 1 + 2) ^ 2 + 1
          = 2 * ((k + 3) + 1) ^ 2 + 1 := by ring_nf
        _ ≤ 2 * (2 * (k + 3) ^ 2 + 1) := h2
        _ ≤ 2 * 2 ^ (k + 5) := Nat.mul_le_mul_left 2 h3
        _ = 2 ^ (k + 1 + 1 + 4) := by rw [h4, show (k + 5) + 1 = k + 1 + 1 + 4 by omega]

/-- Elementary quadratic upper bound $p_k \le 2(k + 2)^2$ for the $k$-th prime
(`Nat.nth Nat.Prime`), proved from the central binomial coefficient $\binom{2m}{m}$. -/
theorem nth_prime_le (k : ℕ) : Nat.nth Nat.Prime k ≤ 2 * (k + 2) ^ 2 := by
  let m : ℕ := (k + 2) ^ 2
  have hm4 : 4 ≤ m := by
    change 2 ^ 2 ≤ (k + 2) ^ 2
    exact Nat.pow_le_pow_left (by omega) 2
  have hm_pos : 0 < 2 * m := by omega
  have h4 : 4 ^ m ≤ (2 * m + 1) * Nat.centralBinom m :=
    Nat.four_pow_le_two_mul_add_one_mul_centralBinom m
  have hcb_eq : Nat.centralBinom m =
      ∏ p ∈ Nat.primesLE (2 * m), p ^ (Nat.centralBinom m).factorization p := by
    conv_lhs => rw [← Nat.prod_pow_factorization_centralBinom m]
    rw [Nat.primesLE_eq_filter_range]
    symm
    refine Finset.prod_filter_of_ne fun p _ hp ↦ ?_
    by_contra hnp
    exact hp (by rw [Nat.factorization_eq_zero_of_not_prime _ hnp, Nat.pow_zero])
  have hcb_le : Nat.centralBinom m ≤ (2 * m) ^ Nat.primeCounting (2 * m) := by
    rw [hcb_eq, ← Nat.primesLE_card_eq_primeCounting (2 * m), ← Finset.prod_const]
    refine Finset.prod_le_prod fun p _ ↦ ?_
    exact Nat.pow_factorization_choose_le hm_pos
  have hlt_pow : (2 * m + 1) * (2 * m) ^ k < 4 ^ m := by
    have h1 : (2 * m + 1) * (2 * m) ^ k ≤ (2 * m + 1) ^ (k + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k)
    have h2 : (2 * m + 1) ^ (k + 1) ≤ (2 ^ (k + 4)) ^ (k + 1) :=
      Nat.pow_le_pow_left (two_mul_sq_add_one_le_two_pow k) (k + 1)
    have h3 : (2 ^ (k + 4)) ^ (k + 1) = 2 ^ ((k + 4) * (k + 1)) := by rw [← pow_mul]
    have hexp : (k + 4) * (k + 1) < 2 * m := by dsimp [m]; nlinarith
    have h4lt : 2 ^ ((k + 4) * (k + 1)) < 4 ^ m := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) hexp
    exact lt_of_le_of_lt (h1.trans (h2.trans_eq h3)) h4lt
  have hmul_lt : (2 * m + 1) * (2 * m) ^ k < (2 * m + 1) * (2 * m) ^ Nat.primeCounting (2 * m) :=
    lt_of_lt_of_le hlt_pow (h4.trans (Nat.mul_le_mul_left _ hcb_le))
  have hpow_lt : (2 * m) ^ k < (2 * m) ^ Nat.primeCounting (2 * m) :=
    Nat.lt_of_mul_lt_mul_left hmul_lt
  have hk_lt : k < Nat.primeCounting (2 * m) :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < 2 * m)).mp hpow_lt
  rw [Nat.primeCounting_eq_primeCounting'_succ] at hk_lt
  by_contra! hgt
  have hle : 2 * m + 1 ≤ Nat.nth Nat.Prime k := hgt
  have hmono : Nat.primeCounting' (2 * m + 1) ≤ Nat.primeCounting' (Nat.nth Nat.Prime k) :=
    Nat.monotone_primeCounting' hle
  rw [Nat.primeCounting'_nth_eq] at hmono
  omega

end PrimeBound

/-! ### 2. Exact X3C-to-`SCHMIDT-PARTITION` Reduction -/

section ReductionSemantics

/-- Number of candidate triples in `I` that contain element index `u`. -/
def countOccurrences (I : ExactThreeCoverInstance) (u : ℕ) : ℕ :=
  ((List.range I.triples.length).filter fun j ↦
    decide (tripleA1 I j = u) || decide (tripleA2 I j = u) || decide (tripleA3 I j = u)).length

theorem countOccurrences_def (I : ExactThreeCoverInstance) (u : ℕ) :
    countOccurrences I u = ((List.range I.triples.length).filter fun j ↦
      decide (tripleA1 I j = u) || decide (tripleA2 I j = u) ||
        decide (tripleA3 I j = u)).length := by rfl

private lemma countOccurrences_eq_card_filter (I : ExactThreeCoverInstance) (u : ℕ) :
    countOccurrences I u =
      ((Finset.range I.triples.length).filter fun j ↦
        tripleA1 I j = u ∨ tripleA2 I j = u ∨ tripleA3 I j = u).card := by
  rw [countOccurrences_def]
  let p : ℕ → Bool := fun j ↦
    decide (tripleA1 I j = u) || decide (tripleA2 I j = u) || decide (tripleA3 I j = u)
  have hnodup : ((List.range I.triples.length).filter p).Nodup := List.nodup_range.filter p
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext j
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter,
    Finset.mem_range, p, Bool.or_eq_true, decide_eq_true_eq, or_assoc]

private lemma countOccurrences_le_triples (I : ExactThreeCoverInstance) (u : ℕ) :
    countOccurrences I u ≤ I.triples.length := by
  rw [countOccurrences_def]
  exact (List.length_filter_le _ _).trans (by simp)

/-- Triple prime-product dimension encoding candidate triple `j` of an X3C instance. -/
def redTripleDim (I : ExactThreeCoverInstance) (j : ℕ) : ℕ :=
  Nat.nth Nat.Prime (tripleA1 I j) *
    (Nat.nth Nat.Prime (tripleA2 I j) * Nat.nth Nat.Prime (tripleA3 I j))

/-- Balancing subsystem dimension `B` ensuring product-sum matching on the chosen cover side. -/
def redDimB (I : ExactThreeCoverInstance) : ℕ :=
  Nat.nth Nat.Prime I.numElts *
    ∏ u ∈ Finset.range I.numElts, Nat.nth Nat.Prime u ^ (countOccurrences I u - 1)

/-- Guard subsystem dimension `C` paired on the non-cover side with unused candidate triples. -/
def redDimC (I : ExactThreeCoverInstance) : ℕ :=
  Nat.nth Nat.Prime I.numElts * ∏ u ∈ Finset.range I.numElts, Nat.nth Nat.Prime u

/-- Target Schmidt-number threshold `K` for the X3C-to-`SCHMIDT-PARTITION` reduction. -/
def redThresholdK (I : ExactThreeCoverInstance) : ℕ :=
  Nat.nth Nat.Prime I.numElts * ∏ j ∈ Finset.range I.triples.length, redTripleDim I j

/-- Polynomial-time many-one reduction from `Computability.exactThreeCoverLanguage` to binary
`schmidtPartitionLanguage`. -/
def x3cToSchmidtPartition (I : ExactThreeCoverInstance) : SchmidtPartitionInstance :=
  if decide I.IsWellFormed &&
      ((List.range I.numElts).all fun u ↦ decide (0 < countOccurrences I u)) then
    if decide (I.numElts = 0) then yesWitnessSchmidtPartition
    else ⟨redDimB I :: redDimC I :: (List.range I.triples.length).map (redTripleDim I),
      redThresholdK I⟩
  else noWitnessSchmidtPartition

theorem x3cToSchmidtPartition_def (I : ExactThreeCoverInstance) :
    x3cToSchmidtPartition I =
      if decide I.IsWellFormed &&
          ((List.range I.numElts).all fun u ↦ decide (0 < countOccurrences I u)) then
        if decide (I.numElts = 0) then yesWitnessSchmidtPartition
        else ⟨redDimB I :: redDimC I :: (List.range I.triples.length).map (redTripleDim I),
          redThresholdK I⟩
      else noWitnessSchmidtPartition := by rfl

private lemma prime_nth_inj {u₁ u₂ : ℕ} (h : Nat.nth Nat.Prime u₁ = Nat.nth Nat.Prime u₂) :
    u₁ = u₂ :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h

private lemma prime_dvd_finset_prod_iff {ι : Type*} {p : ℕ}
    (hp : Nat.Prime p) (s : Finset ι) (f : ι → ℕ) :
    p ∣ ∏ x ∈ s, f x ↔ ∃ x ∈ s, p ∣ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.ne_one]
  | insert a s ha ih => simp [Finset.prod_insert ha, hp.dvd_mul, ih]

private lemma prime_nth_dvd_prod_range_iff {v : ℕ} (s : Finset ℕ) :
    Nat.nth Nat.Prime v ∣ ∏ u ∈ s, Nat.nth Nat.Prime u ↔ v ∈ s := by
  rw [prime_dvd_finset_prod_iff (Nat.prime_nth_prime v)]
  constructor
  · rintro ⟨u, hu, hdvd⟩
    obtain rfl : v = u := prime_nth_inj
      (((Nat.prime_nth_prime u).dvd_iff_eq (Nat.prime_nth_prime v).ne_one).mp hdvd).symm
    exact hu
  · intro hv
    exact ⟨v, hv, dvd_rfl⟩

private lemma prod_redTripleDim_eq_pow_count {I : ExactThreeCoverInstance}
    (hwf : I.IsWellFormed) :
    (∏ j ∈ Finset.range I.triples.length, redTripleDim I j) =
      ∏ u ∈ Finset.range I.numElts, Nat.nth Nat.Prime u ^ countOccurrences I u := by
  have hsingle : ∀ j ∈ Finset.range I.triples.length,
      redTripleDim I j = ∏ u ∈ Finset.range I.numElts,
        if tripleA1 I j = u ∨ tripleA2 I j = u ∨ tripleA3 I j = u then
          Nat.nth Nat.Prime u else 1 := by
    intro j hj
    have hj_lt : j < I.triples.length := Finset.mem_range.mp hj
    have ht := hwf.2 _ (List.getElem_mem hj_lt)
    rw [ExactThreeCoverTriple.wellFormed_iff] at ht
    have ha1 : tripleA1 I j = (I.triples[j]'hj_lt).a₁ := tripleA1_of_lt hj_lt
    have ha2 : tripleA2 I j = (I.triples[j]'hj_lt).a₂ := tripleA2_of_lt hj_lt
    have ha3 : tripleA3 I j = (I.triples[j]'hj_lt).a₃ := tripleA3_of_lt hj_lt
    have h12 : tripleA1 I j < tripleA2 I j := ha1 ▸ ha2 ▸ ht.1
    have h23 : tripleA2 I j < tripleA3 I j := ha2 ▸ ha3 ▸ ht.2.1
    have h3n : tripleA3 I j < I.numElts := ha3 ▸ ht.2.2
    let f : ℕ → ℕ := fun u ↦
      if tripleA1 I j = u ∨ tripleA2 I j = u ∨ tripleA3 I j = u then Nat.nth Nat.Prime u else 1
    let S : Finset ℕ := {tripleA1 I j, tripleA2 I j, tripleA3 I j}
    have hsub : S ⊆ Finset.range I.numElts := by
      intro u hu
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
      rw [Finset.mem_range]
      rcases hu with rfl | rfl | rfl <;> omega
    have hrest : ∏ u ∈ Finset.range I.numElts, f u = ∏ u ∈ S, f u := by
      symm
      refine Finset.prod_subset hsub fun u _ hu ↦ ?_
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      simp [f, Ne.symm hu.1, Ne.symm hu.2.1, Ne.symm hu.2.2]
    rw [hrest, Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega), Finset.prod_singleton]
    simp [f, redTripleDim]
  calc
    ∏ j ∈ Finset.range I.triples.length, redTripleDim I j
        = ∏ j ∈ Finset.range I.triples.length, ∏ u ∈ Finset.range I.numElts,
            if tripleA1 I j = u ∨ tripleA2 I j = u ∨ tripleA3 I j = u then
              Nat.nth Nat.Prime u else 1 := Finset.prod_congr rfl hsingle
    _ = ∏ u ∈ Finset.range I.numElts, ∏ j ∈ Finset.range I.triples.length,
            if tripleA1 I j = u ∨ tripleA2 I j = u ∨ tripleA3 I j = u then
              Nat.nth Nat.Prime u else 1 := Finset.prod_comm
    _ = ∏ u ∈ Finset.range I.numElts, Nat.nth Nat.Prime u ^ countOccurrences I u := by
          refine Finset.prod_congr rfl fun u _ ↦ ?_
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
            countOccurrences_eq_card_filter]

private lemma prod_redDimB_mul_redDimC_eq {I : ExactThreeCoverInstance}
    (hwf : I.IsWellFormed) (hcnt : ∀ u < I.numElts, 0 < countOccurrences I u) :
    redDimB I * ∏ u ∈ Finset.range I.numElts, Nat.nth Nat.Prime u = redThresholdK I ∧
      redDimB I * redDimC I * ∏ j ∈ Finset.range I.triples.length, redTripleDim I j =
        redThresholdK I ^ 2 := by
  have hK : redThresholdK I =
      Nat.nth Nat.Prime I.numElts *
        ∏ u ∈ Finset.range I.numElts, Nat.nth Nat.Prime u ^ countOccurrences I u := by
    rw [redThresholdK, prod_redTripleDim_eq_pow_count hwf]
  have hpow : (∏ u ∈ Finset.range I.numElts, Nat.nth Nat.Prime u ^ (countOccurrences I u - 1)) *
      (∏ u ∈ Finset.range I.numElts, Nat.nth Nat.Prime u) =
      ∏ u ∈ Finset.range I.numElts, Nat.nth Nat.Prime u ^ countOccurrences I u := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u hu ↦ ?_
    have hc := hcnt u (Finset.mem_range.mp hu)
    rw [← pow_succ, Nat.sub_add_cancel hc]
  have h1 : redDimB I * ∏ u ∈ Finset.range I.numElts, Nat.nth Nat.Prime u = redThresholdK I := by
    rw [hK, redDimB, mul_assoc, hpow]
  refine ⟨h1, ?_⟩
  rw [prod_redTripleDim_eq_pow_count hwf, redDimB, redDimC, hK]
  calc
    (Nat.nth Nat.Prime I.numElts *
        ∏ u ∈ Finset.range I.numElts, Nat.nth Nat.Prime u ^ (countOccurrences I u - 1)) *
      (Nat.nth Nat.Prime I.numElts * ∏ u ∈ Finset.range I.numElts, Nat.nth Nat.Prime u) *
      ∏ u ∈ Finset.range I.numElts, Nat.nth Nat.Prime u ^ countOccurrences I u
        = (Nat.nth Nat.Prime I.numElts *
            ((∏ u ∈ Finset.range I.numElts, Nat.nth Nat.Prime u ^ (countOccurrences I u - 1)) *
              (∏ u ∈ Finset.range I.numElts, Nat.nth Nat.Prime u))) *
          (Nat.nth Nat.Prime I.numElts *
            ∏ u ∈ Finset.range I.numElts, Nat.nth Nat.Prime u ^ countOccurrences I u) := by ring
    _ = (Nat.nth Nat.Prime I.numElts *
          ∏ u ∈ Finset.range I.numElts, Nat.nth Nat.Prime u ^ countOccurrences I u) ^ 2 := by
          rw [hpow, sq]

private lemma tripleDim_not_prime_numElts {I : ExactThreeCoverInstance} (hwf : I.IsWellFormed)
    {j : ℕ} (hj : j < I.triples.length) :
    ¬ Nat.nth Nat.Prime I.numElts ∣ redTripleDim I j := by
  have ht := hwf.2 _ (List.getElem_mem hj)
  rw [ExactThreeCoverTriple.wellFormed_iff] at ht
  have ha1 : tripleA1 I j < I.numElts := by
    rw [tripleA1_of_lt hj]; exact lt_trans ht.1 (lt_trans ht.2.1 ht.2.2)
  have ha2 : tripleA2 I j < I.numElts := by
    rw [tripleA2_of_lt hj]; exact lt_trans ht.2.1 ht.2.2
  have ha3 : tripleA3 I j < I.numElts := by
    rw [tripleA3_of_lt hj]; exact ht.2.2
  have hp := Nat.prime_nth_prime I.numElts
  intro hdvd
  rcases hp.dvd_mul.mp hdvd with h1 | h23
  · have h := prime_nth_inj (((Nat.prime_nth_prime _).dvd_iff_eq hp.ne_one).mp h1)
    omega
  · rcases hp.dvd_mul.mp h23 with h2 | h3
    · have h := prime_nth_inj (((Nat.prime_nth_prime _).dvd_iff_eq hp.ne_one).mp h2)
      omega
    · have h := prime_nth_inj (((Nat.prime_nth_prime _).dvd_iff_eq hp.ne_one).mp h3)
      omega

private lemma redThresholdK_not_sq_dvd' {I : ExactThreeCoverInstance} (hwf : I.IsWellFormed) :
    ¬ Nat.nth Nat.Prime I.numElts ^ 2 ∣ redThresholdK I := by
  intro hdvd
  rw [redThresholdK, sq] at hdvd
  have hp_pos : 0 < Nat.nth Nat.Prime I.numElts := (Nat.prime_nth_prime I.numElts).pos
  have hdvd' : Nat.nth Nat.Prime I.numElts ∣
      ∏ j ∈ Finset.range I.triples.length, redTripleDim I j :=
    (mul_dvd_mul_iff_left hp_pos.ne').mp hdvd
  rw [prime_dvd_finset_prod_iff (Nat.prime_nth_prime I.numElts)] at hdvd'
  obtain ⟨j, hj, hd⟩ := hdvd'
  exact tripleDim_not_prime_numElts hwf (Finset.mem_range.mp hj) hd

private lemma prod_list_dims_split {I : ExactThreeCoverInstance}
    (dims : List ℕ) (hdims : dims =
      redDimB I :: redDimC I :: (List.range I.triples.length).map (redTripleDim I))
    (R : Finset (Fin dims.length)) :
    (∏ i ∈ R, dims[i]) =
      (if (⟨0, by simp [hdims]⟩ : Fin dims.length) ∈ R then redDimB I else 1) *
      (if (⟨1, by simp [hdims]⟩ : Fin dims.length) ∈ R then redDimC I else 1) *
      ∏ j ∈ (Finset.univ.filter fun j : Fin I.triples.length ↦
        (⟨j.1 + 2, by simp [hdims, j.2]⟩ : Fin dims.length) ∈ R), redTripleDim I j.1 := by
  subst hdims
  let L := redDimB I :: redDimC I :: (List.range I.triples.length).map (redTripleDim I)
  have hlen : L.length = I.triples.length + 2 := by simp [L]
  let e : Fin (I.triples.length + 2) ≃ Fin L.length := finCongr hlen.symm
  have hL0' : (∏ i ∈ R, L[i]) = ∏ i : Fin L.length, if i ∈ R then L[i] else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  have hL : (∏ i ∈ R, L[i]) =
      ∏ i : Fin (I.triples.length + 2), if e i ∈ R then L[e i] else 1 := by
    rw [hL0']
    exact (Fintype.prod_equiv e (fun i ↦ if e i ∈ R then L[e i] else 1)
      (fun i ↦ if i ∈ R then L[i] else 1) fun _ ↦ rfl).symm
  have he0 : e 0 = ⟨0, by simp [L]⟩ := Fin.ext rfl
  have he1 : e (Fin.succ 0) = ⟨1, by simp [L]⟩ := Fin.ext rfl
  have he2 : ∀ j : Fin I.triples.length,
      e j.succ.succ = ⟨j.1 + 2, by simp [L, j.2]⟩ := fun _ ↦ Fin.ext rfl
  have hL0 : L[(⟨0, by simp [L]⟩ : Fin L.length)] = redDimB I := rfl
  have hL1 : L[(⟨1, by simp [L]⟩ : Fin L.length)] = redDimC I := rfl
  have hL2 : ∀ j : Fin I.triples.length,
      L[(⟨j.1 + 2, by simp [L, j.2]⟩ : Fin L.length)] = redTripleDim I j.1 := fun j ↦ by
    simp [L]
  rw [hL, Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]
  simp only [he0, he1, he2, hL0, hL1, hL2]
  rw [← Finset.prod_filter]

/-- Exact semantic equivalence of the X3C-to-`SCHMIDT-PARTITION` reduction
(`x3cToSchmidtPartition`): `x3cToSchmidtPartition I ∈ schmidtPartitionLanguage ↔
I ∈ Computability.exactThreeCoverLanguage`. -/
theorem x3cToSchmidtPartition_mem_iff (I : ExactThreeCoverInstance) :
    x3cToSchmidtPartition I ∈ schmidtPartitionLanguage ↔ I ∈ exactThreeCoverLanguage := by
  rw [x3cToSchmidtPartition_def, mem_exactThreeCoverLanguage_iff]
  by_cases hcond : I.IsWellFormed ∧
      ∀ u ∈ List.range I.numElts, 0 < countOccurrences I u
  · have hb : (decide I.IsWellFormed &&
        ((List.range I.numElts).all fun u ↦ decide (0 < countOccurrences I u))) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      exact hcond
    rw [ite_eq_left hb]
    by_cases hn0 : I.numElts = 0
    · rw [ite_eq_left (decide_eq_true hn0)]
      refine ⟨fun _ ↦ ⟨hcond.1, ∅, Finset.empty_subset _, fun x ↦
        absurd (lt_of_lt_of_eq x.2 hn0) (Nat.not_lt_zero _)⟩,
        fun _ ↦ yesWitnessSchmidtPartition_mem⟩
    · rw [ite_eq_right (by simp [hn0])]
      obtain ⟨hwf, hcnt'⟩ := hcond
      have hcnt : ∀ u < I.numElts, 0 < countOccurrences I u := fun u hu ↦
        hcnt' u (List.mem_range.mpr hu)
      let dims := redDimB I :: redDimC I :: (List.range I.triples.length).map (redTripleDim I)
      let inst : SchmidtPartitionInstance := ⟨dims, redThresholdK I⟩
      have hBpos : 0 < redDimB I := by
        dsimp [redDimB]
        exact Nat.mul_pos (Nat.prime_nth_prime _).pos
          (Finset.prod_pos fun u _ ↦ pow_pos (Nat.prime_nth_prime u).pos _)
      have hCpos : 0 < redDimC I := by
        dsimp [redDimC]
        exact Nat.mul_pos (Nat.prime_nth_prime _).pos
          (Finset.prod_pos fun u _ ↦ (Nat.prime_nth_prime u).pos)
      have hDpos : ∀ j, 0 < redTripleDim I j := fun j ↦ by
        dsimp [redTripleDim]
        exact Nat.mul_pos (Nat.prime_nth_prime _).pos
          (Nat.mul_pos (Nat.prime_nth_prime _).pos (Nat.prime_nth_prime _).pos)
      have hKpos : 0 < redThresholdK I := by
        dsimp [redThresholdK]
        exact Nat.mul_pos (Nat.prime_nth_prime _).pos (Finset.prod_pos fun j _ ↦ hDpos j)
      have hdims_pos : ∀ d ∈ dims, 1 ≤ d := fun d hd ↦ by
        simp only [dims, List.mem_cons, List.mem_map, List.mem_range] at hd
        rcases hd with rfl | rfl | ⟨j, _, rfl⟩
        · exact hBpos
        · exact hCpos
        · exact hDpos j
      have ⟨hBK, hTot⟩ := prod_redDimB_mul_redDimC_eq hwf hcnt
      have hTot_dims : (∏ i : Fin dims.length, dims[i]) = redThresholdK I ^ 2 := by
        have hfull := prod_list_dims_split dims rfl Finset.univ
        simp only [Finset.mem_univ, ↓reduceIte, Finset.filter_true] at hfull
        rw [hfull]
        have hprod_fin : (∏ j : Fin I.triples.length, redTripleDim I j.1) =
            ∏ j ∈ Finset.range I.triples.length, redTripleDim I j := by
          rw [← Fin.prod_univ_eq_prod_range]
        rw [hprod_fin, hTot]
      rw [mem_schmidtPartitionLanguage_iff, hasBipartiteSchmidtState_iff_prod]
      constructor
      · rintro ⟨_, _, _, S, _, _, hprodS, hprodSc⟩
        have hmul := Finset.prod_mul_prod_compl S (fun i : Fin dims.length ↦ dims[i])
        rw [hTot_dims] at hmul
        have hSeq : (∏ i ∈ S, dims[i]) = redThresholdK I := by nlinarith
        have hSceq : (∏ i ∈ Sᶜ, dims[i]) = redThresholdK I := by nlinarith
        let i0 : Fin dims.length := ⟨0, by simp [dims]⟩
        let i1 : Fin dims.length := ⟨1, by simp [dims]⟩
        have hnot_both_S : ¬ (i0 ∈ S ∧ i1 ∈ S) := by
          rintro ⟨h0, h1⟩
          have hsp := prod_list_dims_split dims rfl S
          rw [ite_eq_left h0, ite_eq_left h1] at hsp
          have hdvd_p : Nat.nth Nat.Prime I.numElts ^ 2 ∣ redDimB I * redDimC I := by
            rw [sq]
            exact Nat.mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_right _ _)
          have hdvd_K : Nat.nth Nat.Prime I.numElts ^ 2 ∣ redThresholdK I := by
            rw [← hSeq, hsp]
            exact dvd_mul_of_dvd_left hdvd_p _
          exact redThresholdK_not_sq_dvd' hwf hdvd_K
        have hnot_both_Sc : ¬ (i0 ∈ Sᶜ ∧ i1 ∈ Sᶜ) := by
          rintro ⟨h0, h1⟩
          have hsp := prod_list_dims_split dims rfl Sᶜ
          rw [ite_eq_left h0, ite_eq_left h1] at hsp
          have hdvd_p : Nat.nth Nat.Prime I.numElts ^ 2 ∣ redDimB I * redDimC I := by
            rw [sq]
            exact Nat.mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_right _ _)
          have hdvd_K : Nat.nth Nat.Prime I.numElts ^ 2 ∣ redThresholdK I := by
            rw [← hSceq, hsp]
            exact dvd_mul_of_dvd_left hdvd_p _
          exact redThresholdK_not_sq_dvd' hwf hdvd_K
        let R : Finset (Fin dims.length) := if i0 ∈ S then S else Sᶜ
        have h0R : i0 ∈ R := by by_cases h : i0 ∈ S <;> simp [R, h]
        have h1R : i1 ∉ R := by
          by_cases h : i0 ∈ S
          · simp only [R, h, ↓reduceIte]; exact fun h1 ↦ hnot_both_S ⟨h, h1⟩
          · simp only [R, h, ↓reduceIte]; exact fun h1 ↦ hnot_both_Sc ⟨by simp [h], h1⟩
        have hReq : (∏ i ∈ R, dims[i]) = redThresholdK I := by
          by_cases h : i0 ∈ S
          · simp only [R, h, ↓reduceIte]; exact hSeq
          · simp only [R, h, ↓reduceIte]; exact hSceq
        let T : Finset (Fin I.triples.length) := Finset.univ.filter fun j ↦
          (⟨j.1 + 2, by simp [dims, j.2]⟩ : Fin dims.length) ∈ R
        have hBT : redDimB I * ∏ j ∈ T, redTripleDim I j.1 = redThresholdK I := by
          have hsp := prod_list_dims_split dims rfl R
          rw [ite_eq_left h0R, ite_eq_right h1R, mul_one] at hsp
          rwa [← hsp]
        have hT_prod : (∏ j ∈ T, redTripleDim I j.1) =
            ∏ u ∈ Finset.range I.numElts, Nat.nth Nat.Prime u := by
          rw [← hBK] at hBT
          exact Nat.mul_left_cancel hBpos hBT
        let cov : Finset (Finset (Fin I.numElts)) :=
          T.image fun j ↦ (I.triples[j.1]'j.2).toFinset I.numElts
        refine ⟨hwf, cov, ?_⟩
        rw [ExactThreeCoverInstance.isExactCover_iff_pairwiseDisjoint_biUnion]
        have hno_share : ∀ {j₁ j₂ : Fin I.triples.length}, j₁ ∈ T → j₂ ∈ T → j₁ ≠ j₂ →
            Disjoint ((I.triples[j₁.1]'j₁.2).toFinset I.numElts)
              ((I.triples[j₂.1]'j₂.2).toFinset I.numElts) := by
          intro j₁ j₂ hj₁ hj₂ hne
          rw [Finset.disjoint_left]
          intro u hu₁ hu₂
          have hp_u := Nat.prime_nth_prime u.1
          have hdvd1 : Nat.nth Nat.Prime u.1 ∣ redTripleDim I j₁.1 := by
            rw [ExactThreeCoverTriple.mem_toFinset_iff] at hu₁
            rw [redTripleDim, tripleA1_of_lt j₁.2, tripleA2_of_lt j₁.2,
              tripleA3_of_lt j₁.2]
            rcases hu₁ with h | h | h <;> rw [← h]
            · exact dvd_mul_right _ _
            · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
            · exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
          have hdvd2 : Nat.nth Nat.Prime u.1 ∣ redTripleDim I j₂.1 := by
            rw [ExactThreeCoverTriple.mem_toFinset_iff] at hu₂
            rw [redTripleDim, tripleA1_of_lt j₂.2, tripleA2_of_lt j₂.2,
              tripleA3_of_lt j₂.2]
            rcases hu₂ with h | h | h <;> rw [← h]
            · exact dvd_mul_right _ _
            · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
            · exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
          have hdvd_sq : Nat.nth Nat.Prime u.1 ^ 2 ∣ ∏ j ∈ T, redTripleDim I j.1 := by
            rw [← Finset.mul_prod_erase T _ hj₁]
            have hj₂' : j₂ ∈ T.erase j₁ := Finset.mem_erase.mpr ⟨hne.symm, hj₂⟩
            rw [← Finset.mul_prod_erase (T.erase j₁) _ hj₂', sq, ← mul_assoc]
            exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul hdvd1 hdvd2) _
          rw [hT_prod, ← Finset.mul_prod_erase (Finset.range I.numElts) _
            (Finset.mem_range.mpr u.2), sq] at hdvd_sq
          have hdvd_er : Nat.nth Nat.Prime u.1 ∣
              ∏ v ∈ (Finset.range I.numElts).erase u.1, Nat.nth Nat.Prime v :=
            (mul_dvd_mul_iff_left hp_u.pos.ne').mp hdvd_sq
          rw [prime_nth_dvd_prod_range_iff] at hdvd_er
          exact (Finset.notMem_erase u.1 _) hdvd_er
        refine ⟨fun S₀ hS₀ ↦ ?_, ?_, ?_⟩
        · rcases Finset.mem_image.mp hS₀ with ⟨j, _, rfl⟩
          exact ExactThreeCoverInstance.mem_collection_iff.mpr
            ⟨I.triples[j.1]'j.2, List.getElem_mem j.2, rfl⟩
        · intro S₁ hS₁ S₂ hS₂ hne
          rcases Finset.mem_image.mp hS₁ with ⟨j₁, hj₁, rfl⟩
          rcases Finset.mem_image.mp hS₂ with ⟨j₂, hj₂, rfl⟩
          exact hno_share hj₁ hj₂ (fun heq ↦ hne (by subst heq; rfl))
        · ext u
          simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
          have hdvd_u : Nat.nth Nat.Prime u.1 ∣ ∏ j ∈ T, redTripleDim I j.1 := by
            rw [hT_prod, prime_nth_dvd_prod_range_iff, Finset.mem_range]
            exact u.2
          rw [prime_dvd_finset_prod_iff (Nat.prime_nth_prime u.1)] at hdvd_u
          obtain ⟨j, hjT, hdvd_j⟩ := hdvd_u
          have hp := Nat.prime_nth_prime u.1
          have hmem_t : u ∈ (I.triples[j.1]'j.2).toFinset I.numElts := by
            rw [ExactThreeCoverTriple.mem_toFinset_iff]
            rw [redTripleDim] at hdvd_j
            rcases hp.dvd_mul.mp hdvd_j with h1 | h23
            · left
              rw [← tripleA1_of_lt j.2]
              exact prime_nth_inj
                (((Nat.prime_nth_prime _).dvd_iff_eq hp.ne_one).mp h1).symm
            · rcases hp.dvd_mul.mp h23 with h2 | h3
              · right; left
                rw [← tripleA2_of_lt j.2]
                exact prime_nth_inj
                  (((Nat.prime_nth_prime _).dvd_iff_eq hp.ne_one).mp h2).symm
              · right; right
                rw [← tripleA3_of_lt j.2]
                exact prime_nth_inj
                  (((Nat.prime_nth_prime _).dvd_iff_eq hp.ne_one).mp h3).symm
          exact ⟨_, Finset.mem_image.mpr ⟨j, hjT, rfl⟩, hmem_t⟩
      · rintro ⟨_, cov, hcov⟩
        have hcov' := (ExactThreeCoverInstance.isExactCover_iff_pairwiseDisjoint_biUnion I cov).mp
          hcov
        let pickIdx : ∀ S₀ ∈ cov, Fin I.triples.length := fun S₀ hS₀ ↦
          let hm := ExactThreeCoverInstance.mem_collection_iff.mp (hcov'.1 hS₀)
          let t := Classical.choose hm
          have ht : t ∈ I.triples ∧ t.toFinset I.numElts = S₀ := Classical.choose_spec hm
          let hg := List.getElem_of_mem ht.1
          ⟨Classical.choose hg, (Classical.choose_spec hg).1⟩
        have hpick_spec : ∀ (S₀ : Finset (Fin I.numElts)) (hS₀ : S₀ ∈ cov),
            (I.triples[(pickIdx S₀ hS₀).1]'(pickIdx S₀ hS₀).2).toFinset I.numElts = S₀ := by
          intro S₀ hS₀
          dsimp only [pickIdx]
          generalize_proofs hm hg
          have ht := Classical.choose_spec hm
          have hg2 := (Classical.choose_spec hg).2
          rw [hg2]
          exact ht.2
        let T : Finset (Fin I.triples.length) := cov.attach.image fun S₀ ↦ pickIdx S₀.1 S₀.2
        have hT_prod : (∏ j ∈ T, redTripleDim I j.1) =
            ∏ u ∈ Finset.range I.numElts, Nat.nth Nat.Prime u := by
          have hinj : ∀ S₁ ∈ cov.attach, ∀ S₂ ∈ cov.attach,
              pickIdx S₁.1 S₁.2 = pickIdx S₂.1 S₂.2 → S₁ = S₂ := by
            intro S₁ _ S₂ _ heq
            apply Subtype.ext
            rw [← hpick_spec S₁.1 S₁.2, ← hpick_spec S₂.1 S₂.2, heq]
          rw [Finset.prod_image (fun a ha b hb h ↦ hinj a ha b hb h)]
          have hterm : ∀ S₀ : {S₀ // S₀ ∈ cov},
              redTripleDim I (pickIdx S₀.1 S₀.2).1 = ∏ u ∈ S₀.1, Nat.nth Nat.Prime u.1 := by
            rintro ⟨S₀, hS₀⟩
            dsimp only
            let j := pickIdx S₀ hS₀
            have ht := hwf.2 _ (List.getElem_mem j.2)
            have htf := ExactThreeCoverTriple.toFinset_eq_of_wellFormed ht
            rw [hpick_spec S₀ hS₀] at htf
            rw [ExactThreeCoverTriple.wellFormed_iff] at ht
            have h12 : (⟨(I.triples[j.1]'j.2).a₁, ht.1.trans (ht.2.1.trans ht.2.2)⟩ :
                Fin I.numElts) ∉
                ({⟨(I.triples[j.1]'j.2).a₂, ht.2.1.trans ht.2.2⟩,
                  ⟨(I.triples[j.1]'j.2).a₃, ht.2.2⟩} : Finset (Fin I.numElts)) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
              omega
            have h23 : (⟨(I.triples[j.1]'j.2).a₂, ht.2.1.trans ht.2.2⟩ : Fin I.numElts) ≠
                ⟨(I.triples[j.1]'j.2).a₃, ht.2.2⟩ := by
              simp only [ne_eq, Fin.ext_iff]; exact ht.2.1.ne
            change redTripleDim I j.1 = ∏ u ∈ S₀, Nat.nth Nat.Prime u.1
            rw [htf, Finset.prod_insert h12, Finset.prod_insert (Finset.notMem_singleton.mpr h23),
              Finset.prod_singleton, redTripleDim, tripleA1_of_lt j.2, tripleA2_of_lt j.2,
              tripleA3_of_lt j.2]
          rw [Finset.prod_congr rfl fun S₀ _ ↦ hterm S₀, Finset.prod_attach cov
            (fun S₀ ↦ ∏ u ∈ S₀, Nat.nth Nat.Prime u.1)]
          have hbi : (∏ x ∈ cov, ∏ u ∈ id x, Nat.nth Nat.Prime u.1) =
              ∏ u ∈ cov.biUnion id, Nat.nth Nat.Prime u.1 :=
            (Finset.prod_biUnion (fun S₁ h₁ S₂ h₂ hne ↦ hcov'.2.1 h₁ h₂ hne)).symm
          change (∏ x ∈ cov, ∏ u ∈ id x, Nat.nth Nat.Prime u.1) = _
          rw [hbi, hcov'.2.2]
          exact Fin.prod_univ_eq_prod_range (fun u ↦ Nat.nth Nat.Prime u) I.numElts
        let S : Finset (Fin dims.length) :=
          insert ⟨0, by simp [dims]⟩ (Finset.univ.filter fun i ↦
            ∃ j ∈ T, (i : ℕ) = j.1 + 2)
        have h0S : (⟨0, by simp [dims]⟩ : Fin dims.length) ∈ S := Finset.mem_insert_self _ _
        have h1S : (⟨1, by simp [dims]⟩ : Fin dims.length) ∉ S := by
          simp only [S, Finset.mem_insert, Fin.ext_iff, Finset.mem_filter, Finset.mem_univ,
            true_and]
          omega
        have hT_filt : (Finset.univ.filter fun j : Fin I.triples.length ↦
            (⟨j.1 + 2, by simp [dims, j.2]⟩ : Fin dims.length) ∈ S) = T := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_insert,
            Fin.ext_iff]
          constructor
          · rintro (h0 | ⟨j', hj', heq⟩)
            · omega
            · obtain rfl : j = j' := Fin.ext (by omega)
              exact hj'
          · intro hj
            right
            exact ⟨j, hj, rfl⟩
        have hprodS : (∏ i ∈ S, dims[i]) = redThresholdK I := by
          rw [prod_list_dims_split dims rfl S]
          simp only [h0S, h1S, ↓reduceIte, mul_one, hT_filt, hT_prod, hBK]
        have hprodSc : (∏ i ∈ Sᶜ, dims[i]) = redThresholdK I := by
          have hmul := Finset.prod_mul_prod_compl S (fun i : Fin dims.length ↦ dims[i])
          rw [hTot_dims, hprodS, sq] at hmul
          exact Nat.mul_left_cancel hKpos hmul
        exact ⟨by simp, hdims_pos, hKpos, S, ⟨_, h0S⟩,
          ⟨⟨1, by simp⟩, Finset.mem_compl.mpr h1S⟩, hprodS.ge, hprodSc.ge⟩
  · have hb : (decide I.IsWellFormed &&
        ((List.range I.numElts).all fun u ↦ decide (0 < countOccurrences I u))) ≠ true := by
      rw [ne_eq, Bool.and_eq_true, not_and]
      intro hwf
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, not_forall, not_lt,
        Nat.le_zero]
      push Not at hcond
      obtain ⟨u, hu, h0⟩ := hcond (decide_eq_true_iff.mp hwf)
      exact ⟨u, List.mem_range.mp hu, by omega⟩
    rw [ite_eq_right hb]
    refine ⟨fun h ↦ absurd h noWitnessSchmidtPartition_not_mem, fun ⟨hwf, cov, hcov⟩ ↦ ?_⟩
    exfalso
    apply hcond
    refine ⟨hwf, fun u hu ↦ ?_⟩
    have hu_lt := List.mem_range.mp hu
    obtain ⟨S₀, ⟨hS₀C, huS₀⟩, _⟩ := hcov.2 ⟨u, hu_lt⟩
    obtain ⟨t, ht, rfl⟩ := ExactThreeCoverInstance.mem_collection_iff.mp (hcov.1 hS₀C)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    rw [ExactThreeCoverTriple.mem_toFinset_iff] at huS₀
    rw [countOccurrences_eq_card_filter, Finset.card_pos]
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, ?_⟩⟩
    rw [tripleA1_of_lt hj, tripleA2_of_lt hj, tripleA3_of_lt hj]
    rcases huS₀ with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h.symm)

end ReductionSemantics

/-! ### 3. Polynomial-Time Computability and NP-Completeness (Theorem 4) -/

section ReductionPolyTime

section LocalComb
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma pcons {b : α → Bool} {f : α → List Bool}
    (hb : ComputableInPolyTime ea encodeBool b) (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea id (fun x ↦ b x :: f x) :=
  (hb.prodMk hf).comp computableInPolyTime_list_cons
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma plen {f : α → List Bool} (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (f x).length) :=
  hf.comp (computableInPolyTime_length (id : List Bool → List Bool))
private lemma of_encode_eq {f : α → β} {h : α → List βΓ}
    (hh : ComputableInPolyTime ea id h) (heq : ∀ x, eb (f x) = h x) :
    ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hh with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with
    outputsFun := fun x ↦ by have ho := M.outputsFun x; rwa [← heq x] at ho }⟩
end LocalComb

private def isPrimeBool (x : ℕ) : Bool :=
  decide (2 ≤ x) && (List.range x).all fun d ↦ !(decide (2 ≤ d) && decide (x % d = 0))

private lemma isPrimeBool_eq (x : ℕ) : isPrimeBool x = true ↔ Nat.Prime x := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', Bool.and_eq_false_eq_eq_false_or_eq_false, decide_eq_false_iff_not,
    Nat.not_le, ← Nat.dvd_iff_mod_eq_zero]
  rw [Nat.prime_def_lt']
  constructor
  · rintro ⟨hx, hd⟩
    exact ⟨hx, fun d hd2 hdx ↦ by rcases hd d hdx with h | h <;> [omega; exact h]⟩
  · rintro ⟨hx, hd⟩
    refine ⟨hx, fun d hdx ↦ ?_⟩
    by_cases hd2 : 2 ≤ d
    · right; exact hd d hd2 hdx
    · left; omega

private lemma computableInPolyTime_isPrimeBool :
    ComputableInPolyTime unaryUnit encodeBool isPrimeBool := by
  have h2 := ple (pconst 2) (computableInPolyTime_id unaryUnit)
  have hall := (computableInPolyTime_id unaryUnit).forall_lt
    ((ple (pconst 2) psnd).and (peq (pmod pfst psnd) (pconst 0))).not
  exact (h2.and hall).of_eq fun _ ↦ rfl

private def primeCountBelow (x : ℕ) : ℕ :=
  ((List.range x).filter isPrimeBool).length

private lemma primeCountBelow_eq (x : ℕ) : primeCountBelow x = Nat.primeCounting' x := by
  rw [primeCountBelow, ← Nat.primesBelow_card_eq_primeCounting', Nat.primesBelow_eq_filter_range]
  have hnodup : ((List.range x).filter isPrimeBool).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext p
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter,
    Finset.mem_range, isPrimeBool_eq]

private lemma computableInPolyTime_primeCountBelow :
    ComputableInPolyTime unaryUnit unaryUnit primeCountBelow :=
  ((computableInPolyTime_id unaryUnit).count_lt (psnd.comp computableInPolyTime_isPrimeBool)).of_eq
    fun _ ↦ rfl

private def nthPrimeUnary (u : ℕ) : ℕ :=
  ((List.range (2 * (u + 2) ^ 2 + 1)).filter fun q ↦ decide (primeCountBelow (q + 1) ≤ u)).length

private lemma nthPrimeUnary_eq (u : ℕ) : nthPrimeUnary u = Nat.nth Nat.Prime u := by
  have hiff : ∀ q : ℕ, primeCountBelow (q + 1) ≤ u ↔ q < Nat.nth Nat.Prime u := fun q ↦ by
    rw [primeCountBelow_eq]
    constructor
    · intro hle
      by_contra! hge
      have hsucc : Nat.primeCounting' (Nat.nth Nat.Prime u + 1) ≤ Nat.primeCounting' (q + 1) :=
        Nat.monotone_primeCounting' (Nat.add_le_add_right hge 1)
      have hpc : Nat.primeCounting' (Nat.nth Nat.Prime u + 1) = u + 1 := by
        rw [← Nat.primeCounting_eq_primeCounting'_succ]
        rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ,
          ite_eq_left (Nat.prime_nth_prime u), ← Nat.primeCounting', Nat.primeCounting'_nth_eq]
      omega
    · intro hlt
      have hmono := Nat.monotone_primeCounting' (Nat.succ_le_of_lt hlt)
      rwa [Nat.primeCounting'_nth_eq] at hmono
  have hlt : Nat.nth Nat.Prime u < 2 * (u + 2) ^ 2 + 1 :=
    Nat.lt_succ_of_le (nth_prime_le u)
  rw [nthPrimeUnary]
  have hfilt : (List.range (2 * (u + 2) ^ 2 + 1)).filter
      (fun q ↦ decide (primeCountBelow (q + 1) ≤ u)) = List.range (Nat.nth Nat.Prime u) := by
    have heq : (List.range (2 * (u + 2) ^ 2 + 1)).filter
        (fun q ↦ decide (primeCountBelow (q + 1) ≤ u)) =
        (List.range (2 * (u + 2) ^ 2 + 1)).filter (fun q ↦ decide (q < Nat.nth Nat.Prime u)) :=
      List.filter_congr fun q _ ↦ Bool.eq_iff_iff.mpr (by simp [hiff q])
    rw [heq]
    have hsplit : 2 * (u + 2) ^ 2 + 1 =
        Nat.nth Nat.Prime u + (2 * (u + 2) ^ 2 + 1 - Nat.nth Nat.Prime u) := by omega
    conv_lhs => rw [hsplit]
    rw [List.range_add, List.filter_append]
    have h1 : (List.range (Nat.nth Nat.Prime u)).filter
        (fun q ↦ decide (q < Nat.nth Nat.Prime u)) = List.range (Nat.nth Nat.Prime u) :=
      List.filter_eq_self.mpr fun q hq ↦ decide_eq_true (List.mem_range.mp hq)
    have h2 : ((List.range (2 * (u + 2) ^ 2 + 1 - Nat.nth Nat.Prime u)).map
        (Nat.nth Nat.Prime u + ·)).filter
        (fun q ↦ decide (q < Nat.nth Nat.Prime u)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro q hq
      simp only [List.mem_map, List.mem_range] at hq
      obtain ⟨r, _, rfl⟩ := hq
      simp
    rw [h1, h2, List.append_nil]
  rw [hfilt, List.length_range]

private lemma computableInPolyTime_nthPrimeUnary :
    ComputableInPolyTime unaryUnit unaryUnit nthPrimeUnary := by
  have hbound : ComputableInPolyTime unaryUnit unaryUnit (fun u ↦ 2 * (u + 2) ^ 2 + 1) :=
    padd (pmul (pconst 2) (pmul (padd (computableInPolyTime_id unaryUnit) (pconst 2))
      (padd (computableInPolyTime_id unaryUnit) (pconst 2)))) (pconst 1) |>.of_eq
      fun u ↦ by dsimp only [id_eq]; ring
  have hpred : ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun p : ℕ × ℕ ↦ decide (primeCountBelow (p.2 + 1) ≤ p.1)) :=
    ple ((padd psnd (pconst 1)).comp computableInPolyTime_primeCountBelow) pfst
  exact (hbound.count_lt hpred).of_eq fun _ ↦ rfl

private def binPrime (u : ℕ) : List Bool := binOfUnary (nthPrimeUnary u)

private lemma binVal_binPrime (u : ℕ) : binVal (binPrime u) = Nat.nth Nat.Prime u := by
  rw [binPrime, binVal_binOfUnary, nthPrimeUnary_eq]

private lemma computableInPolyTime_binPrime :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) binPrime :=
  computableInPolyTime_nthPrimeUnary.comp computableInPolyTime_binOfUnary

private def encToken (bs : List Bool) : List Bool :=
  (binTrim bs).flatMap (fun b ↦ [true, b]) ++ [false, false]

private lemma encToken_eq (bs : List Bool) :
    encToken bs = (encodeBinaryNat (binVal bs)).flatMap (fun b ↦ [true, b]) ++ [false, false] := by
  rw [encToken, binTrim_eq_encodeBinaryNat]

private lemma range_flatMap_pair (l : List Bool) :
    (List.range l.length).flatMap (fun i ↦ [true, l.getD i false]) =
      l.flatMap (fun b ↦ [true, b]) := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons]
    simp only [List.getD_cons_zero, List.cons_append, List.nil_append]
    congr 2
    rw [List.flatMap_map, ← ih]
    exact List.flatMap_congr fun i _ ↦ by simp

private lemma computableInPolyTime_encToken :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) encToken := by
  have hpair : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p : List Bool × ℕ ↦ [true, p.1.getD p.2 false]) :=
    pcons (pconst true) (pcons (pgetD pfst psnd) (pconst []))
  have hfm : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun l : List Bool ↦ l.flatMap fun b ↦ [true, b]) :=
    ((plen (computableInPolyTime_id id)).build_flatMap_bool hpair).of_eq range_flatMap_pair
  exact (papp (computableInPolyTime_binTrim.comp hfm) (pconst [false, false])).of_eq fun _ ↦ rfl

private lemma computableInPolyTime_countOccurrences :
    ComputableInPolyTime (encodeProdList encodeExactThreeCover unaryUnit) unaryUnit
      (fun p ↦ countOccurrences p.1 p.2) := by
  let encP := encodeProdList encodeExactThreeCover unaryUnit
  let encQ := encodeProdList encP unaryUnit
  have hIJ : ComputableInPolyTime encQ (encodeProdList encodeExactThreeCover unaryUnit)
      (fun q ↦ (q.1.1, q.2)) := (pfst.comp pfst).prodMk psnd
  have ha1 := hIJ.comp computableInPolyTime_tripleA1
  have ha2 := hIJ.comp computableInPolyTime_tripleA2
  have ha3 := hIJ.comp computableInPolyTime_tripleA3
  have hu : ComputableInPolyTime encQ unaryUnit
      (fun q : (ExactThreeCoverInstance × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hhit := ((peq ha1 hu).or (peq ha2 hu)).or (peq ha3 hu)
  exact ((pfst.comp computableInPolyTime_numTriples_exactThreeCover).count_lt hhit).of_eq
    fun _ ↦ rfl

private lemma iterate_mul_poly {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {bound : α → ℕ} {factor : α × ℕ → List Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hfactor : ComputableInPolyTime (encodeProdList ea unaryUnit)
      (id : List Bool → List Bool) factor) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ iterUnary (fun q ↦ binMul q.2 (factor q.1)) (fun _ ↦ [true]) x (bound x)) := by
  rcases hbound.exists_output_length_poly with ⟨Bb, hBb⟩
  rcases hfactor.exists_output_length_poly with ⟨Bf, hBf⟩
  let C : Polynomial ℕ := Bf.comp (Polynomial.X + Bb)
  let step : (α × ℕ) × List Bool → List Bool := fun q ↦ binMul q.2 (factor q.1)
  have hinv : ∀ x j, j ≤ bound x →
      (iterUnary step (fun _ ↦ [true]) x j).length ≤ 1 + j * (2 * C.eval (ea x).length) := by
    intro x j
    induction j with
    | zero => intro _; simp [iterUnary_zero]
    | succ j ih =>
      intro hj
      rw [iterUnary_succ]
      have h1 := ih (by omega)
      have hlen := length_binMul_le (iterUnary step (fun _ ↦ [true]) x j) (factor (x, j))
      have hbf := hBf (x, j)
      simp only [id_eq, length_encodeProdList, length_unaryUnit] at hbf
      have hbi : j ≤ Bb.eval (ea x).length :=
        (by omega : j ≤ bound x).trans (by simpa [length_unaryUnit] using hBb x)
      have h2 : (factor (x, j)).length ≤ C.eval (ea x).length := hbf.trans (by
        simp only [C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
        exact Bf.monotone_eval_nat (by omega))
      nlinarith
  have hstep : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) id) id step :=
    (psnd.prodMk (pfst.comp hfactor)).comp computableInPolyTime_binMul
  exact hbound.iterate_unary (pconst [true]) hstep (Polynomial.C 1 + Bb * (Polynomial.C 2 * C))
    fun x j hj ↦ by
      have hi := hinv x j hj
      have hjb : j ≤ Bb.eval (ea x).length :=
        hj.trans (by simpa [length_unaryUnit] using hBb x)
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul]
      nlinarith

private lemma binVal_iterate_mul {α : Type} (factor : α × ℕ → List Bool) (x : α) (n : ℕ) :
    binVal (iterUnary (fun q ↦ binMul q.2 (factor q.1)) (fun _ ↦ [true]) x n) =
      ∏ k ∈ Finset.range n, binVal (factor (x, k)) := by
  induction n with
  | zero => simp [iterUnary_zero]
  | succ k ih =>
    rw [iterUnary_succ, binVal_binMul, ih, Finset.prod_range_succ]

/-- `x3cToSchmidtPartition` is computable in deterministic polynomial time from
`encodeExactThreeCover` to `encodeSchmidtPartition`. -/
theorem computableInPolyTime_x3cToSchmidtPartition :
    ComputableInPolyTime encodeExactThreeCover encodeSchmidtPartition x3cToSchmidtPartition := by
  let idB : List Bool → List Bool := id
  let encP := encodeProdList encodeExactThreeCover unaryUnit
  let encU := encodeProdList unaryUnit unaryUnit
  have hbinD : ComputableInPolyTime encP idB (fun p ↦
      binMul (binPrime (tripleA1 p.1 p.2))
        (binMul (binPrime (tripleA2 p.1 p.2)) (binPrime (tripleA3 p.1 p.2)))) :=
    ((computableInPolyTime_tripleA1.comp computableInPolyTime_binPrime).prodMk
      (((computableInPolyTime_tripleA2.comp computableInPolyTime_binPrime).prodMk
        (computableInPolyTime_tripleA3.comp computableInPolyTime_binPrime)).comp
          computableInPolyTime_binMul)).comp computableInPolyTime_binMul
  have hPowPrime : ComputableInPolyTime encU idB (fun q : ℕ × ℕ ↦
      iterUnary (fun r ↦ binMul r.2 (binPrime r.1.1.1)) (fun _ ↦ [true]) q q.2) :=
    iterate_mul_poly psnd ((pfst.comp pfst).comp computableInPolyTime_binPrime)
  have hPowFactor : ComputableInPolyTime encP idB (fun p ↦
      iterUnary (fun r ↦ binMul r.2 (binPrime r.1.1.1)) (fun _ ↦ [true])
        (p.2, countOccurrences p.1 p.2 - 1) (countOccurrences p.1 p.2 - 1)) :=
    (psnd.prodMk (psub computableInPolyTime_countOccurrences (pconst 1))).comp hPowPrime
  have hBProd := iterate_mul_poly computableInPolyTime_numElts_exactThreeCover hPowFactor
  have hCProd := iterate_mul_poly computableInPolyTime_numElts_exactThreeCover
    (psnd.comp computableInPolyTime_binPrime)
  have hKProd := iterate_mul_poly computableInPolyTime_numTriples_exactThreeCover hbinD
  have hPn : ComputableInPolyTime encodeExactThreeCover idB (fun I ↦ binPrime I.numElts) :=
    computableInPolyTime_numElts_exactThreeCover.comp computableInPolyTime_binPrime
  have hBinB := (hPn.prodMk hBProd).comp computableInPolyTime_binMul
  have hBinC := (hPn.prodMk hCProd).comp computableInPolyTime_binMul
  have hBinK := (hPn.prodMk hKProd).comp computableInPolyTime_binMul
  have hDs := computableInPolyTime_numTriples_exactThreeCover.build_flatMap_bool
    (hbinD.comp computableInPolyTime_encToken)
  have hMain := papp (hBinK.comp computableInPolyTime_encToken)
    (papp (hBinB.comp computableInPolyTime_encToken)
      (papp (hBinC.comp computableInPolyTime_encToken) hDs))
  have hCntAll := computableInPolyTime_numElts_exactThreeCover.forall_lt
    (plt (pconst 0) computableInPolyTime_countOccurrences)
  have hCond := computableInPolyTime_isWellFormed_exactThreeCover.and hCntAll
  have hn0 := peq computableInPolyTime_numElts_exactThreeCover (pconst 0)
  let raw : ExactThreeCoverInstance → List Bool := fun I ↦
    if decide I.IsWellFormed &&
        ((List.range I.numElts).all fun u ↦ decide (0 < countOccurrences I u)) then
      if decide (I.numElts = 0) then encodeSchmidtPartition yesWitnessSchmidtPartition
      else encodeSchmidtPartition
        ⟨redDimB I :: redDimC I :: (List.range I.triples.length).map (redTripleDim I),
          redThresholdK I⟩
    else encodeSchmidtPartition noWitnessSchmidtPartition
  have hRaw : ComputableInPolyTime encodeExactThreeCover idB raw := by
    have hIte := ComputableInPolyTime.ite hCond
      (ComputableInPolyTime.ite hn0 (pconst (encodeSchmidtPartition yesWitnessSchmidtPartition))
        hMain)
      (pconst (encodeSchmidtPartition noWitnessSchmidtPartition))
    refine hIte.of_eq fun I ↦ ?_
    dsimp only [raw]
    split_ifs <;> try rfl
    rw [encodeSchmidtPartition_def, encodeBinaryNatList_cons, encodeBinaryNatList_cons,
      encodeBinaryNatList_cons]
    have hfm : encodeBinaryNatList ((List.range I.triples.length).map (redTripleDim I)) =
        (List.range I.triples.length).flatMap fun j ↦
          encToken (binMul (binPrime (tripleA1 I j))
            (binMul (binPrime (tripleA2 I j)) (binPrime (tripleA3 I j)))) := by
      rw [encodeBinaryNatList_def, List.flatMap_map]
      refine List.flatMap_congr fun j _ ↦ ?_
      rw [encToken_eq, binVal_binMul, binVal_binMul, binVal_binPrime, binVal_binPrime,
        binVal_binPrime]
      rfl
    have hBinB_eq : binVal (binMul (binPrime I.numElts)
        (iterUnary (fun q : (ExactThreeCoverInstance × ℕ) × List Bool ↦ binMul q.2
          (iterUnary (fun r ↦ binMul r.2 (binPrime r.1.1.1)) (fun _ ↦ [true])
            (q.1.2, countOccurrences q.1.1 q.1.2 - 1) (countOccurrences q.1.1 q.1.2 - 1)))
          (fun _ ↦ [true]) I I.numElts)) = redDimB I := by
      rw [binVal_binMul, binVal_binPrime, binVal_iterate_mul
        (fun p : ExactThreeCoverInstance × ℕ ↦
          iterUnary (fun r ↦ binMul r.2 (binPrime r.1.1.1)) (fun _ ↦ [true])
            (p.2, countOccurrences p.1 p.2 - 1) (countOccurrences p.1 p.2 - 1)),
        redDimB]
      congr 1
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      rw [binVal_iterate_mul (fun r : (ℕ × ℕ) × ℕ ↦ binPrime r.1.1)]
      simp [binVal_binPrime]
    have hBinC_eq : binVal (binMul (binPrime I.numElts)
        (iterUnary (fun q : (ExactThreeCoverInstance × ℕ) × List Bool ↦
          binMul q.2 (binPrime q.1.2)) (fun _ ↦ [true]) I I.numElts)) = redDimC I := by
      rw [binVal_binMul, binVal_binPrime,
        binVal_iterate_mul (fun p : ExactThreeCoverInstance × ℕ ↦ binPrime p.2), redDimC]
      congr 1
      refine Finset.prod_congr rfl fun u _ ↦ by rw [binVal_binPrime]
    have hBinK_eq : binVal (binMul (binPrime I.numElts)
        (iterUnary (fun q : (ExactThreeCoverInstance × ℕ) × List Bool ↦
          binMul q.2 (binMul (binPrime (tripleA1 q.1.1 q.1.2))
            (binMul (binPrime (tripleA2 q.1.1 q.1.2)) (binPrime (tripleA3 q.1.1 q.1.2)))))
          (fun _ ↦ [true]) I I.triples.length)) = redThresholdK I := by
      rw [binVal_binMul, binVal_binPrime,
        binVal_iterate_mul (fun p : ExactThreeCoverInstance × ℕ ↦
          binMul (binPrime (tripleA1 p.1 p.2))
            (binMul (binPrime (tripleA2 p.1 p.2)) (binPrime (tripleA3 p.1 p.2)))),
        redThresholdK]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [binVal_binMul, binVal_binMul, binVal_binPrime, binVal_binPrime, binVal_binPrime]
      rfl
    have hEqL : ∀ bs : List Bool, (encodeBinaryNat (binVal bs)).flatMap (fun b ↦ [true, b]) ++
        [false, false] = encToken bs := fun bs ↦ (encToken_eq bs).symm
    have hEqK : (encodeBinaryNat (redThresholdK I)).flatMap (fun b ↦ [true, b]) ++
        [false, false] = encToken (binMul (binPrime I.numElts)
        (iterUnary (fun q : (ExactThreeCoverInstance × ℕ) × List Bool ↦
          binMul q.2 (binMul (binPrime (tripleA1 q.1.1 q.1.2))
            (binMul (binPrime (tripleA2 q.1.1 q.1.2)) (binPrime (tripleA3 q.1.1 q.1.2)))))
          (fun _ ↦ [true]) I I.triples.length)) := by
      rw [← hBinK_eq]; exact hEqL _
    have hEqB : (encodeBinaryNat (redDimB I)).flatMap (fun b ↦ [true, b]) ++
        [false, false] = encToken (binMul (binPrime I.numElts)
        (iterUnary (fun q : (ExactThreeCoverInstance × ℕ) × List Bool ↦ binMul q.2
          (iterUnary (fun r ↦ binMul r.2 (binPrime r.1.1.1)) (fun _ ↦ [true])
            (q.1.2, countOccurrences q.1.1 q.1.2 - 1) (countOccurrences q.1.1 q.1.2 - 1)))
          (fun _ ↦ [true]) I I.numElts)) := by
      rw [← hBinB_eq]; exact hEqL _
    have hEqC : (encodeBinaryNat (redDimC I)).flatMap (fun b ↦ [true, b]) ++
        [false, false] = encToken (binMul (binPrime I.numElts)
        (iterUnary (fun q : (ExactThreeCoverInstance × ℕ) × List Bool ↦
          binMul q.2 (binPrime q.1.2)) (fun _ ↦ [true]) I I.numElts)) := by
      rw [← hBinC_eq]; exact hEqL _
    dsimp only [Function.comp_apply]
    rw [hEqK, hEqB, hEqC, hfm]
  exact of_encode_eq hRaw fun I ↦ by
    dsimp only [raw]; rw [x3cToSchmidtPartition_def]; split_ifs <;> rfl

/-- Polynomial-time many-one reduction `exactThreeCoverLanguage ≤_m^p schmidtPartitionLanguage`. -/
theorem polyTimeManyOneReducible_exactThreeCover_schmidtPartition :
    PolyTimeManyOneReducible encodeExactThreeCover encodeSchmidtPartition
      exactThreeCoverLanguage schmidtPartitionLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨x3cToSchmidtPartition, computableInPolyTime_x3cToSchmidtPartition,
      fun I ↦ (x3cToSchmidtPartition_mem_iff I).symm⟩

/-- **Theorem 4, NP-hardness** (`\label{thm:Spart}`, `main.tex`, lines 291–296): binary
`SCHMIDT-PARTITION` is unconditionally $\mathrm{NP}$-hard. -/
theorem schmidtPartitionLanguage_isNPHard :
    IsNPHard encodeSchmidtPartition schmidtPartitionLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_exactThreeCover.trans
      polyTimeManyOneReducible_exactThreeCover_schmidtPartition)

/-- **Theorem 4 (`\label{thm:Spart}`)** (`main.tex`, lines 291–296): binary `SCHMIDT-PARTITION`
is unconditionally $\mathrm{NP}$-complete. -/
theorem schmidtPartitionLanguage_isNPComplete :
    IsNPComplete encodeSchmidtPartition schmidtPartitionLanguage :=
  isNPComplete_iff.mpr ⟨schmidtPartitionLanguage_inNP, schmidtPartitionLanguage_isNPHard⟩

end ReductionPolyTime

/-! ### 4. Highest Bipartite Schmidt Number (Corollary 1) -/

section Corollary1

private lemma exists_proper_bipartition_subset {n : ℕ} (hn : 2 ≤ n) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ Sᶜ.Nonempty := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, hn⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  exact ⟨{i0}, Finset.singleton_nonempty i0,
    ⟨i1, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hne.symm)⟩⟩

/-- Highest achievable bipartite Schmidt number over all proper two-part partitions of subsystems
with dimensions `dims` (`0` if `dims.length < 2` or some dimension vanishes). -/
def maxBipartiteSchmidtNumber (dims : List ℕ) : ℕ :=
  if h : 2 ≤ dims.length ∧ ∀ d ∈ dims, 1 ≤ d then
    (Finset.univ.filter (fun S : Finset (Fin dims.length) ↦ S.Nonempty ∧ Sᶜ.Nonempty)).sup'
      (by
        obtain ⟨S, hS, hSc⟩ := exists_proper_bipartition_subset h.1
        exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS, hSc⟩⟩)
      (fun S ↦ min (∏ i ∈ S, dims[i]) (∏ i ∈ Sᶜ, dims[i]))
  else 0

/-- Under any surjective bipartition of `dims`, every Schmidt rank of a state is bounded above by
`maxBipartiteSchmidtNumber dims`. -/
theorem schmidtRank_le_maxBipartiteSchmidtNumber {dims : List ℕ}
    (hlen : 2 ≤ dims.length) (hpos : ∀ d ∈ dims, 1 ≤ d)
    {p : Fin dims.length → Fin 2} (hp : Function.Surjective p)
    {ψ : EuclideanSpace ℂ (∀ j : Fin 2, PartFiber p (fun i ↦ Fin dims[i]) j)}
    {r : ℕ} (hr : HasSchmidtRank ψ r) :
    r ≤ maxBipartiteSchmidtNumber dims := by
  classical
  have hvalid : 2 ≤ dims.length ∧ ∀ d ∈ dims, 1 ≤ d := ⟨hlen, hpos⟩
  obtain ⟨lam, e, hd⟩ := hasSchmidtRank_iff.mp hr
  have he := (isSchmidtDecomposition_iff.mp hd).2.1
  let S : Finset (Fin dims.length) := Finset.univ.filter fun i ↦ p i = 0
  obtain ⟨i₀, hi₀⟩ := hp 0
  obtain ⟨i₁, hi₁⟩ := hp 1
  have hS : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  have hSc : Sᶜ.Nonempty := ⟨i₁, by simp [S, hi₁]⟩
  have hc0 : r ≤ Fintype.card (PartFiber p (fun i ↦ Fin dims[i]) 0) := by
    simpa [finrank_euclideanSpace] using (he 0).linearIndependent.fintype_card_le_finrank
  have hc1 : r ≤ Fintype.card (PartFiber p (fun i ↦ Fin dims[i]) 1) := by
    simpa [finrank_euclideanSpace] using (he 1).linearIndependent.fintype_card_le_finrank
  have hcard (j : Fin 2) : Fintype.card (PartFiber p (fun i ↦ Fin dims[i]) j) =
      ∏ i ∈ Finset.univ.filter (fun i ↦ p i = j), dims[i] := by
    have hpi : Fintype.card (PartFiber p (fun i ↦ Fin dims[i]) j) =
        Fintype.card (∀ i : {i : Fin dims.length // p i = j}, Fin dims[i.1]) := rfl
    rw [hpi, Fintype.card_pi]
    simp only [Fintype.card_fin]
    rw [← Finset.prod_coe_sort (Finset.univ.filter fun i ↦ p i = j)]
    let eqv : {i : Fin dims.length // p i = j} ≃
        ↥(Finset.univ.filter fun i : Fin dims.length ↦ p i = j) :=
      { toFun := fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        invFun := fun ⟨i, hi⟩ ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Fintype.prod_equiv eqv _ _ fun _ ↦ rfl
  have h1eq : Finset.univ.filter (fun i : Fin dims.length ↦ p i = 1) = Sᶜ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, S]
    rcases (by omega : (p i : ℕ) = 0 ∨ (p i : ℕ) = 1) with h | h <;> simp [Fin.ext_iff, h]
  rw [hcard 0] at hc0
  rw [hcard 1, h1eq] at hc1
  have hmin : r ≤ min (∏ i ∈ S, dims[i]) (∏ i ∈ Sᶜ, dims[i]) := le_min hc0 hc1
  rw [maxBipartiteSchmidtNumber, dite_eq_left hvalid]
  exact hmin.trans (Finset.le_sup' (fun T : Finset (Fin dims.length) ↦
    min (∏ i ∈ T, dims[i]) (∏ i ∈ Tᶜ, dims[i]))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS, hSc⟩))

/-- Whenever `2 ≤ dims.length` and every `d ∈ dims` satisfies `1 ≤ d`, `maxBipartiteSchmidtNumber
dims ≥ 1` and there exists a proper bipartition `p` and normalized state `ψ` attaining Schmidt
number `maxBipartiteSchmidtNumber dims`. -/
theorem exists_state_achieving_maxBipartiteSchmidtNumber {dims : List ℕ}
    (hlen : 2 ≤ dims.length) (hpos : ∀ d ∈ dims, 1 ≤ d) :
    1 ≤ maxBipartiteSchmidtNumber dims ∧
      HasBipartiteSchmidtState dims (maxBipartiteSchmidtNumber dims) := by
  have hvalid : 2 ≤ dims.length ∧ ∀ d ∈ dims, 1 ≤ d := ⟨hlen, hpos⟩
  let f : Finset (Fin dims.length) → ℕ := fun S ↦ min (∏ i ∈ S, dims[i]) (∏ i ∈ Sᶜ, dims[i])
  let P := Finset.univ.filter (fun S : Finset (Fin dims.length) ↦ S.Nonempty ∧ Sᶜ.Nonempty)
  have hP : P.Nonempty := by
    obtain ⟨S, hS, hSc⟩ := exists_proper_bipartition_subset hlen
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS, hSc⟩⟩
  obtain ⟨S₀, hS₀, hmax⟩ := Finset.exists_mem_eq_sup' hP f
  have hEq : maxBipartiteSchmidtNumber dims = f S₀ := by
    rw [maxBipartiteSchmidtNumber, dite_eq_left hvalid]; exact hmax
  have h1 : 1 ≤ f S₀ :=
    le_min (Finset.one_le_prod fun i _ ↦ hpos _ (List.getElem_mem i.2))
      (Finset.one_le_prod fun i _ ↦ hpos _ (List.getElem_mem i.2))
  have hS₀_mem := (Finset.mem_filter.mp hS₀).2
  refine ⟨hEq ▸ h1, (hasBipartiteSchmidtState_iff_prod dims _).mpr ?_⟩
  rw [hEq]
  exact ⟨hlen, hpos, h1, S₀, hS₀_mem.1, hS₀_mem.2, min_le_left _ _, min_le_right _ _⟩

/-- Characterization of `SCHMIDT-PARTITION` in terms of `maxBipartiteSchmidtNumber`: `I` belongs to
`schmidtPartitionLanguage` if and only if `I.dims` is valid and `1 ≤ I.threshold ≤
maxBipartiteSchmidtNumber I.dims`. -/
theorem mem_schmidtPartitionLanguage_iff_le_maxBipartiteSchmidtNumber
    (I : SchmidtPartitionInstance) :
    I ∈ schmidtPartitionLanguage ↔
      2 ≤ I.dims.length ∧ (∀ d ∈ I.dims, 1 ≤ d) ∧
        1 ≤ I.threshold ∧ I.threshold ≤ maxBipartiteSchmidtNumber I.dims := by
  rw [mem_schmidtPartitionLanguage_iff, hasBipartiteSchmidtState_iff_prod]
  constructor
  · rintro ⟨hlen, hpos, hK, S, hS, hSc, h1, h2⟩
    refine ⟨hlen, hpos, hK, ?_⟩
    rw [maxBipartiteSchmidtNumber, dite_eq_left ⟨hlen, hpos⟩]
    exact (le_min h1 h2).trans (Finset.le_sup'
      (fun T : Finset (Fin I.dims.length) ↦ min (∏ i ∈ T, I.dims[i]) (∏ i ∈ Tᶜ, I.dims[i]))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS, hSc⟩))
  · rintro ⟨hlen, hpos, hK, hle⟩
    let P := Finset.univ.filter (fun S : Finset (Fin I.dims.length) ↦ S.Nonempty ∧ Sᶜ.Nonempty)
    have hP : P.Nonempty := by
      obtain ⟨S, hS, hSc⟩ := exists_proper_bipartition_subset hlen
      exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS, hSc⟩⟩
    obtain ⟨S₀, hS₀, hmax⟩ := Finset.exists_mem_eq_sup' hP
      (fun S ↦ min (∏ i ∈ S, I.dims[i]) (∏ i ∈ Sᶜ, I.dims[i]))
    rw [maxBipartiteSchmidtNumber, dite_eq_left ⟨hlen, hpos⟩, hmax] at hle
    have hS₀_mem := (Finset.mem_filter.mp hS₀).2
    exact ⟨hlen, hpos, hK, S₀, hS₀_mem.1, hS₀_mem.2,
      hle.trans (min_le_left _ _), hle.trans (min_le_right _ _)⟩

/-- Threshold decision version of **Corollary 1** (`main.tex`, lines 298–300): deciding whether
valid subsystem dimensions `dims` admit a bipartition achieving Schmidt number at least
`threshold` (i.e., `threshold ≤ maxBipartiteSchmidtNumber dims`). -/
def highestSchmidtThresholdLanguage : Set SchmidtPartitionInstance :=
  {I | 2 ≤ I.dims.length ∧ (∀ d ∈ I.dims, 1 ≤ d) ∧
    1 ≤ I.threshold ∧ I.threshold ≤ maxBipartiteSchmidtNumber I.dims}

theorem highestSchmidtThresholdLanguage_eq :
    highestSchmidtThresholdLanguage = schmidtPartitionLanguage := by
  ext I
  exact (mem_schmidtPartitionLanguage_iff_le_maxBipartiteSchmidtNumber I).symm

/-- **Corollary 1 (Decision Version)** (`main.tex`, lines 298–300): the highest-Schmidt-number
threshold language is unconditionally $\mathrm{NP}$-complete. -/
theorem highestSchmidtThresholdLanguage_isNPComplete :
    IsNPComplete encodeSchmidtPartition highestSchmidtThresholdLanguage := by
  rw [highestSchmidtThresholdLanguage_eq]
  exact schmidtPartitionLanguage_isNPComplete

/-- **Corollary 1 (Search-to-Decision Reduction)** (`main.tex`, lines 298–300): if computing the
binary encoding of `maxBipartiteSchmidtNumber` is in deterministic polynomial time, then
`schmidtPartitionLanguage` belongs to `Computability.InP` (and hence $\mathrm{P} = \mathrm{NP}$
over `SchmidtPartitionInstance`). -/
theorem inP_schmidtPartition_of_computableInPolyTime_maxBipartiteSchmidtNumber
    (hOpt : ComputableInPolyTime encodeBinaryNatList (id : List Bool → List Bool)
      (fun dims ↦ encodeBinaryNat (maxBipartiteSchmidtNumber dims))) :
    InP encodeSchmidtPartition schmidtPartitionLanguage ∧
      ({S : Set SchmidtPartitionInstance | InP encodeSchmidtPartition S} =
        {S : Set SchmidtPartitionInstance | InNP encodeSchmidtPartition S}) := by
  have hLe : ComputableInPolyTime encodeSchmidtPartition encodeBool
      (fun I ↦ binLe (encodeBinaryNat I.threshold)
        (encodeBinaryNat (maxBipartiteSchmidtNumber I.dims))) :=
    (computableInPolyTime_schmidtThresholdBin.prodMk
      (computableInPolyTime_schmidtDims.comp hOpt)).comp computableInPolyTime_binLe
  have hDec := computableInPolyTime_schmidtValidPrefix.and hLe
  have hInP : InP encodeSchmidtPartition schmidtPartitionLanguage := by
    refine inP_iff.mpr ⟨_, fun I ↦ ?_, hDec⟩
    rw [mem_schmidtPartitionLanguage_iff_le_maxBipartiteSchmidtNumber]
    simp only [Bool.and_eq_true, decide_eq_true_eq, binLe_eq_decide, binVal_encodeBinaryNat]
    tauto
  exact ⟨hInP, schmidtPartitionLanguage_isNPComplete.inP_iff_eq.mp hInP⟩

end Corollary1

end Papers.arxiv_2411_05703
