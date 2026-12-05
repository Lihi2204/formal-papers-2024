module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabi Biswas, Nipen Saikia, "Some restricted
   partition functions in terms of 2-adic valuation", arXiv:2410.20064 (v1),
   https://arxiv.org/abs/2410.20064. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BinomialPartitionProduct
public import PaperLib.Combinatorics.Overpartition.Basic
public import PaperLib.Combinatorics.Overpartition.EvenParts
public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import PaperLib.Combinatorics.Overpartition.GeneratingSeries
import PaperLib.Combinatorics.Overpartition.Regular
import Mathlib.Tactic.FinCases

/-!
# Preliminaries, $2$-Adic Valuation Identities, and Master Binomial-Product Engine

Foundational recalls from `PaperLib`, $2$-adic valuation characterizations, dyadic telescoping
infinite products, and the formal-to-analytic binomial-product generating engine for
`arXiv:2410.20064v1`, proved in Lean under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Canonical `PaperLib` carrier recalls**: `multiplicityTuples`, `boundedMultiplicityTuples`,
  `partitionMultiplicityEquiv`, `evenParts`, `evenPartitionCount`, `evenPartsEquiv`,
  `evenPartitionSeries`, `binomialPartitionSum`.
- **Partition preliminaries and $n = 3$ benchmarks**: `card_partition_zero`,
  `image_sort_parts_three`, `card_partition_three`, `multiplicityTuples_three`,
  `sum_partitionMultiplicityEquiv`, `evenPartitionCount_zero`, `evenPartitionCount_of_odd`,
  `evenPartitionCount_two_mul`, `evenPartitionSeries_eq_expand_two_partitionSeries`.
- **$2$-adic valuation characterization and identities**:
  `isGreatest_dvd_two_pow_padicValNat`, `padicValNat_two_eq_sSup`,
  `isGreatest_dvd_two_pow_padicValInt`, `padicValInt_two_eq_sSup`, `emultiplicity_two_zero_nat`,
  `emultiplicity_two_zero_int`, `emultiplicity_two_eq_padicValNat`, `padicValNat_two_of_odd`,
  `padicValNat_two_mul_pos`, `padicValNat_four_mul_sub_two`, `padicValInt_four_mul_sub_two`,
  `padicValNat_two_le`, `hasPolyWeightGrowth_padicValNat_two`.
- **Master binomial-product generating engine**: `binomialPartitionSum_zero`,
  `binomialPartitionSum_eq_sum_multiplicityTuples`, `binomialPartitionSum_eq_sum_partitions`,
  `binomialPartitionSum_eq_sum_filter_partitions`, `hasProd_one_add_X_pow_binomial`,
  `multipliable_one_add_pow_weight`, `multipliable_pnat_one_add_pow_weight`,
  `summable_norm_binomialPartitionSum_mul_pow`, `summable_binomialPartitionSum_mul_pow`,
  `hasProd_binomialPartitionSum`, `hasSum_binomialPartitionSum_eq_tprod`,
  `tsum_binomialPartitionSum_eq_tprod`, `tsum_binomialPartitionSum_eq_tprod_pnat`,
  `tprod_pnat_one_add_pow_eq_tprod_sum_choose`,
  `tsum_binomialPartitionSum_eq_tsum_multiplicityTuples`, `eq_binomialPartitionSum_of_hasProd_int`,
  `summable_norm_of_hasProd_int`, `summable_of_hasProd_int`, `hasSum_pnat_of_hasProd_int`,
  `tsum_eq_tprod_pnat_of_hasProd_int`, `tsum_eq_tprod_of_hasProd_int`.
- **Dyadic infinite products and Section 1 generating functions**:
  `hasProd_one_add_pow_two_pow`, `inv_one_sub_eq_tprod_one_add_pow_two_pow`,
  `hasProd_one_add_pow_two_pow_mul_odd`, `inv_one_sub_pow_odd_eq_tprod_two_pow`,
  `hasProd_one_add_pow_two_pow_mul_even`, `inv_one_sub_pow_even_eq_tprod_two_pow`,
  `qPochhammerInf_self_ne_zero`, `tsum_card_partition_eq_one_div_qPochhammerInf`,
  `tsum_distincts_eq_qPochhammerInf`, `tsum_overpartitionCount_eq_div_qPochhammerInf` (plus
  $\mathbb{C}$ specializations).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.20064v1`):
- Section 1 (`main.tex` lines 134–158): partition benchmarks, multiplicity bijection, $2$-adic
  valuation maximum-power characterization and $v_2(0) = \infty$, Euler's partition generating
  function, the overpartition generating function, and even-part partitions $p_e(n)$.
- Section 2 (`main.tex` lines 179–204, equations `(2.2)`/`\label{o1}`, `(2.3)`/`\label{o2}`,
  `(2.4)`/`\label{o4}`, `(2.5)`/`\label{o5}`): dyadic infinite products and binomial-product
  Cauchy-multiplication engine.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_20064

open Filter
open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology Topology

/-! ### Canonical `PaperLib` Carrier Recalls -/

/-- Canonical finite set of multiplicity tuples $t : \mathrm{Fin}\, n \to \mathbb{N}$ with
$\sum_{k=0}^{n-1} (k + 1) t_k = n$ (from `Nat.Partition.multiplicityTuples`). -/
abbrev multiplicityTuples := Nat.Partition.multiplicityTuples

/-- Canonical finite set of $v$-bounded multiplicity tuples (from
`Nat.Partition.boundedMultiplicityTuples`). -/
abbrev boundedMultiplicityTuples := Nat.Partition.boundedMultiplicityTuples

/-- Canonical equivalence between `Nat.Partition n` and `multiplicityTuples n` (from
`Nat.Partition.partitionMultiplicityEquiv`). -/
abbrev partitionMultiplicityEquiv := Nat.Partition.partitionMultiplicityEquiv

/-- Canonical finite set of partitions of $n$ into even parts (from `Nat.Partition.evenParts`). -/
abbrev evenParts := Nat.Partition.evenParts

/-- Canonical counting function $p_e(n)$ of partitions of $n$ into even parts (from
`Nat.Partition.evenPartitionCount`). -/
abbrev evenPartitionCount := Nat.Partition.evenPartitionCount

/-- Canonical halving bijection between `evenParts (2 * m)` and `Nat.Partition m` (from
`Nat.Partition.evenPartsEquiv`). -/
abbrev evenPartsEquiv := Nat.Partition.evenPartsEquiv

/-- Canonical ordinary generating formal power series for $p_e(n)$ (from
`Nat.Partition.evenPartitionSeries`). -/
noncomputable abbrev evenPartitionSeries := Nat.Partition.evenPartitionSeries

/-- Canonical binomial-weighted partition sum
$\sum_{t_1 + 2 t_2 + \dots + n t_n = n,\, t_k \le v(k)} \prod_{k=1}^n \binom{v(k)}{t_k}$ (from
`Combinatorics.binomialPartitionSum`). -/
abbrev binomialPartitionSum := Combinatorics.binomialPartitionSum

/-! ### Partition Preliminaries, Multiplicity Representation, and Even Parts -/

/-- Base case $p(0) = 1$: there is a unique partition of $0$. -/
theorem card_partition_zero : Fintype.card (Nat.Partition 0) = 1 := Fintype.card_unique

private def partitionOfList (n : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) (hs : l.sum = n) :
    Nat.Partition n where
  parts := l
  parts_pos ha := hl _ (Multiset.mem_coe.mp ha)
  parts_sum := (Multiset.sum_coe l).trans hs

private theorem sort_coe_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ by omega)
    (Multiset.pairwise_sort _ _) h (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))

private theorem sort_parts_three (p : Nat.Partition 3) :
    p.parts.sort (· ≥ ·) = [3] ∨ p.parts.sort (· ≥ ·) = [2, 1] ∨
      p.parts.sort (· ≥ ·) = [1, 1, 1] := by
  have hs := Multiset.pairwise_sort p.parts (· ≥ ·)
  have hp : ∀ x ∈ p.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ p.parts_pos (by simpa using hx)
  have hsum : (p.parts.sort (· ≥ ·)).sum = 3 := Nat.Partition.sum_sort_parts p
  generalize p.parts.sort (· ≥ ·) = w at hs hp hsum ⊢
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  all_goals simp_all
  all_goals omega

/-- The decreasingly sorted parts of the partitions of $3$ are $[3]$, $[2, 1]$, and $[1, 1, 1]$. -/
theorem image_sort_parts_three :
    (Finset.univ : Finset (Nat.Partition 3)).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[3], [2, 1], [1, 1, 1]} := by
  ext l
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨p, hp⟩ ↦ hp ▸ sort_parts_three p, ?_⟩
  rintro (rfl | rfl | rfl)
  · exact ⟨partitionOfList 3 [3] (by decide) rfl, sort_coe_of_pairwise (by decide)⟩
  · exact ⟨partitionOfList 3 [2, 1] (by decide) rfl, sort_coe_of_pairwise (by decide)⟩
  · exact ⟨partitionOfList 3 [1, 1, 1] (by decide) rfl, sort_coe_of_pairwise (by decide)⟩

/-- Benchmark evaluation $p(3) = 3$. -/
theorem card_partition_three : Fintype.card (Nat.Partition 3) = 3 := by
  rw [← Finset.card_univ, ← Finset.card_image_of_injective _ Nat.Partition.sort_parts_injective,
    image_sort_parts_three]
  decide

/-- Definitional unfolding of `multiplicityTuples`. -/
theorem multiplicityTuples_def (n : ℕ) :
    multiplicityTuples n = (Fintype.piFinset fun _ : Fin n ↦ Finset.Iic n).filter
      fun t ↦ ∑ k : Fin n, (k.1 + 1) * t k = n :=
  Nat.Partition.multiplicityTuples_def n

/-- Membership in `multiplicityTuples n` is equivalent to $\sum_{k=0}^{n-1} (k + 1) t_k = n$. -/
theorem mem_multiplicityTuples {n : ℕ} {t : Fin n → ℕ} :
    t ∈ multiplicityTuples n ↔ ∑ k : Fin n, (k.1 + 1) * t k = n :=
  Nat.Partition.mem_multiplicityTuples

/-- Definitional unfolding of `boundedMultiplicityTuples`. -/
theorem boundedMultiplicityTuples_def (v : ℕ → ℕ) (n : ℕ) :
    boundedMultiplicityTuples v n =
      (Fintype.piFinset fun k : Fin n ↦ Finset.Iic (v (k.1 + 1))).filter
        fun t ↦ ∑ k : Fin n, (k.1 + 1) * t k = n :=
  Nat.Partition.boundedMultiplicityTuples_def v n

/-- Membership in `boundedMultiplicityTuples v n` is equivalent to
$\sum_{k=0}^{n-1} (k + 1) t_k = n$ together with $t_k \le v(k + 1)$ for all $k$. -/
theorem mem_boundedMultiplicityTuples {v : ℕ → ℕ} {n : ℕ} {t : Fin n → ℕ} :
    t ∈ boundedMultiplicityTuples v n ↔
      (∑ k : Fin n, (k.1 + 1) * t k = n) ∧ ∀ k : Fin n, t k ≤ v (k.1 + 1) :=
  Nat.Partition.mem_boundedMultiplicityTuples

/-- Part-count identity $\sum_{k=1}^n t_k = |\lambda|$ for a partition $\lambda$ of $n$. -/
theorem sum_partitionMultiplicityEquiv {n : ℕ} (p : Nat.Partition n) :
    ∑ k : Fin n, (partitionMultiplicityEquiv n p).1 k = p.parts.card :=
  Nat.Partition.sum_partitionMultiplicityEquiv p

/-- Benchmark evaluation of `multiplicityTuples 3`: the solutions to $t_1 + 2 t_2 + 3 t_3 = 3$ are
$(0, 0, 1)$, $(1, 1, 0)$, and $(3, 0, 0)$. -/
theorem multiplicityTuples_three :
    multiplicityTuples 3 = {![0, 0, 1], ![1, 1, 0], ![3, 0, 0]} := by
  ext t; rw [mem_multiplicityTuples, Fin.sum_univ_three]
  simp only [Fin.val_zero, zero_add, one_mul, Fin.val_one, Fin.val_two, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have ht : (t 0 = 0 ∧ t 1 = 0 ∧ t 2 = 1) ∨ (t 0 = 1 ∧ t 1 = 1 ∧ t 2 = 0) ∨
        (t 0 = 3 ∧ t 1 = 0 ∧ t 2 = 0) := by omega
    rcases ht with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · left; funext i; fin_cases i <;> simp [h0, h1, h2]
    · right; left; funext i; fin_cases i <;> simp [h0, h1, h2]
    · right; right; funext i; fin_cases i <;> simp [h0, h1, h2]
  · rintro (rfl | rfl | rfl) <;> decide

/-- Base case $p_e(0) = 1$. -/
theorem evenPartitionCount_zero : evenPartitionCount 0 = 1 :=
  Nat.Partition.evenPartitionCount_zero

/-- When $n$ is odd, there are no partitions of $n$ into even parts: $p_e(n) = 0$. -/
theorem evenPartitionCount_of_odd {n : ℕ} (h : Odd n) : evenPartitionCount n = 0 :=
  Nat.Partition.evenPartitionCount_of_odd h

/-- For every $m \in \mathbb{N}$, $p_e(2m) = p(m)$. -/
theorem evenPartitionCount_two_mul (m : ℕ) :
    evenPartitionCount (2 * m) = Fintype.card (Nat.Partition m) :=
  Nat.Partition.evenPartitionCount_two_mul m

/-- Over any commutative ring $R$, `evenPartitionSeries R` is the $X \mapsto X^2$ expansion of
`Nat.Partition.partitionSeries R`. -/
theorem evenPartitionSeries_eq_expand_two_partitionSeries (R : Type*) [CommRing R] :
    evenPartitionSeries R =
      PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries R) :=
  Nat.Partition.evenPartitionSeries_eq_expand_two_partitionSeries R

/-! ### $2$-Adic Valuation Characterization and Identities -/

/-- For $n > 0$, `padicValNat 2 n` is the greatest $k \in \mathbb{N}$ such that $2^k \mid n$. -/
theorem isGreatest_dvd_two_pow_padicValNat {n : ℕ} (hn : 0 < n) :
    IsGreatest {k : ℕ | 2 ^ k ∣ n} (padicValNat 2 n) := by
  have hiff : ∀ k : ℕ, 2 ^ k ∣ n ↔ k ≤ padicValNat 2 n := fun k ↦ by
    rw [Nat.padicValNat_def]; exact Nat.pow_dvd_iff_le_multiplicity (by decide) hn.ne'
  exact ⟨(hiff _).mpr le_rfl, fun k hk ↦ (hiff k).mp hk⟩

/-- Supremum characterization $v_2(n) = \sup\{k \in \mathbb{N} : 2^k \mid n\}$ for $n > 0$. -/
theorem padicValNat_two_eq_sSup {n : ℕ} (hn : 0 < n) :
    padicValNat 2 n = sSup {k : ℕ | 2 ^ k ∣ n} :=
  (isGreatest_dvd_two_pow_padicValNat hn).csSup_eq.symm

/-- For every nonzero integer $n \in \mathbb{Z}$, `padicValInt 2 n` is the greatest
$k \in \mathbb{N}$ such that $(2 : \mathbb{Z})^k \mid n$. -/
theorem isGreatest_dvd_two_pow_padicValInt {n : ℤ} (hn : n ≠ 0) :
    IsGreatest {k : ℕ | (2 : ℤ) ^ k ∣ n} (padicValInt 2 n) := by
  have hiff : ∀ k : ℕ, (2 : ℤ) ^ k ∣ n ↔ k ≤ padicValInt 2 n := fun k ↦ by
    rw [padicValInt, show (2 : ℤ) ^ k = ((2 ^ k : ℕ) : ℤ) by norm_num, Int.natCast_dvd]
    exact Nat.pow_dvd_iff_le_multiplicity (by decide) (Int.natAbs_ne_zero.mpr hn)
  exact ⟨(hiff _).mpr le_rfl, fun k hk ↦ (hiff k).mp hk⟩

/-- Supremum characterization $v_2(n) = \sup\{k \in \mathbb{N} : 2^k \mid n\}$ for
$n \in \mathbb{Z}$ with $n \ne 0$. -/
theorem padicValInt_two_eq_sSup {n : ℤ} (hn : n ≠ 0) :
    padicValInt 2 n = sSup {k : ℕ | (2 : ℤ) ^ k ∣ n} :=
  (isGreatest_dvd_two_pow_padicValInt hn).csSup_eq.symm

/-- Extended $2$-adic valuation at zero on $\mathbb{N}$: $\mathrm{emultiplicity}(2, 0) = \infty$. -/
theorem emultiplicity_two_zero_nat : emultiplicity (2 : ℕ) 0 = ⊤ :=
  emultiplicity_zero_right (2 : ℕ)

/-- Extended $2$-adic valuation at zero on $\mathbb{Z}$: $\mathrm{emultiplicity}(2, 0) = \infty$. -/
theorem emultiplicity_two_zero_int : emultiplicity (2 : ℤ) 0 = ⊤ :=
  emultiplicity_zero_right (2 : ℤ)

/-- For $n > 0$, $\mathrm{emultiplicity}(2, n)$ coincides with `(padicValNat 2 n : ℕ∞)`. -/
theorem emultiplicity_two_eq_padicValNat {n : ℕ} (hn : 0 < n) :
    emultiplicity 2 n = (padicValNat 2 n : ℕ∞) := by
  rw [Nat.padicValNat_def, multiplicity_eq_emultiplicity_of_ne_one (by decide) hn.ne']

/-- An odd natural number has $2$-adic valuation $0$. -/
theorem padicValNat_two_of_odd {n : ℕ} (h : Odd n) : padicValNat 2 n = 0 := by
  rw [Nat.padicValNat_def]
  refine Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr fun hdvd ↦ ?_))
  obtain ⟨k, rfl⟩ := h; omega

/-- For every positive natural number $m$, $v_2(2m) = 1 + v_2(m)$. -/
theorem padicValNat_two_mul_pos {m : ℕ} (hm : 0 < m) :
    padicValNat 2 (2 * m) = 1 + padicValNat 2 m := by
  have h2m : 0 < 2 * m := Nat.mul_pos two_pos hm
  refine le_antisymm ?_ ?_
  · have hdvd : 2 ^ padicValNat 2 (2 * m) ∣ 2 * m :=
      (isGreatest_dvd_two_pow_padicValNat h2m).1
    rcases Nat.eq_zero_or_pos (padicValNat 2 (2 * m)) with h0 | hpos
    · omega
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hpos
      rw [hk, pow_add, pow_one, mul_dvd_mul_iff_left two_ne_zero] at hdvd
      have hle : k ≤ padicValNat 2 m := (isGreatest_dvd_two_pow_padicValNat hm).2 hdvd
      omega
  · refine (isGreatest_dvd_two_pow_padicValNat h2m).2 ?_
    change 2 ^ (1 + padicValNat 2 m) ∣ 2 * m; rw [pow_add, pow_one]
    exact mul_dvd_mul_left 2 (isGreatest_dvd_two_pow_padicValNat hm).1

/-- For every integer $n \ge 1$, $v_2(4n - 2) = 1$. -/
theorem padicValNat_four_mul_sub_two {n : ℕ} (hn : 1 ≤ n) :
    padicValNat 2 (4 * n - 2) = 1 := by
  have hrew : 4 * n - 2 = 2 * (2 * n - 1) := by omega
  rw [hrew, padicValNat_two_mul_pos (by omega), padicValNat_two_of_odd ⟨n - 1, by omega⟩, add_zero]

/-- Non-truncated subtraction agreement: for $n \ge 1$, the integer $2$-adic valuation of
$4n - 2 \in \mathbb{Z}$ equals `padicValNat 2 (4 * n - 2)`. -/
theorem padicValInt_four_mul_sub_two {n : ℕ} (hn : 1 ≤ n) :
    padicValInt 2 (4 * (n : ℤ) - 2) = padicValNat 2 (4 * n - 2) := by
  have hcast : (4 * (n : ℤ) - 2 : ℤ) = ((4 * n - 2 : ℕ) : ℤ) := by omega
  rw [hcast, padicValInt.of_nat, Nat.padicValNat_def]

/-- Linear upper bound $v_2(n) \le n$ for every $n \ge 1$. -/
theorem padicValNat_two_le {n : ℕ} (hn : 1 ≤ n) : padicValNat 2 n ≤ n :=
  (Nat.lt_pow_self (by decide : 1 < 2)).le.trans
    (Nat.le_of_dvd hn (isGreatest_dvd_two_pow_padicValNat hn).1)

/-- The $2$-adic valuation sequence `padicValNat 2` has polynomial weight growth. -/
theorem hasPolyWeightGrowth_padicValNat_two :
    Combinatorics.HasPolyWeightGrowth (padicValNat 2) :=
  ⟨1, 1, fun _ hm ↦ by simpa using padicValNat_two_le hm⟩

/-! ### Master Binomial-Product Generating Engine (Recalled from `PaperLib`) -/

/-- Definitional unfolding of `binomialPartitionSum`. -/
theorem binomialPartitionSum_def (v : ℕ → ℕ) (n : ℕ) :
    binomialPartitionSum v n =
      ∑ t ∈ boundedMultiplicityTuples v n, ∏ k : Fin n, (v (k.1 + 1)).choose (t k) :=
  Combinatorics.binomialPartitionSum_def v n

/-- Base case: `binomialPartitionSum v 0 = 1` for every weight sequence $v$. -/
theorem binomialPartitionSum_zero (v : ℕ → ℕ) : binomialPartitionSum v 0 = 1 :=
  Combinatorics.binomialPartitionSum_zero v

/-- Unbounded multiplicity-tuple form of `binomialPartitionSum`, since $\binom{v(k)}{t_k} = 0$
whenever $t_k > v(k)$. -/
theorem binomialPartitionSum_eq_sum_multiplicityTuples (v : ℕ → ℕ) (n : ℕ) :
    binomialPartitionSum v n =
      ∑ t ∈ multiplicityTuples n, ∏ k : Fin n, (v (k.1 + 1)).choose (t k) :=
  Combinatorics.binomialPartitionSum_eq_sum_multiplicityTuples v n

/-- Partition-indexed form of `binomialPartitionSum` summing over all partitions of $n$. -/
theorem binomialPartitionSum_eq_sum_partitions (v : ℕ → ℕ) (n : ℕ) :
    binomialPartitionSum v n =
      ∑ p : Nat.Partition n, ∏ k ∈ Finset.Icc 1 n, (v k).choose (p.parts.count k) :=
  Combinatorics.binomialPartitionSum_eq_sum_partitions v n

/-- Filtered partition-indexed form of `binomialPartitionSum`, summing over partitions of $n$ in
which each part $k \in \{1, \dots, n\}$ has multiplicity at most $v(k)$. -/
theorem binomialPartitionSum_eq_sum_filter_partitions (v : ℕ → ℕ) (n : ℕ) :
    binomialPartitionSum v n =
      ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter
        (fun p ↦ ∀ k ∈ Finset.Icc 1 n, p.parts.count k ≤ v k),
        ∏ k ∈ Finset.Icc 1 n, (v k).choose (p.parts.count k) :=
  Combinatorics.binomialPartitionSum_eq_sum_filter_partitions v n

/-- Formal infinite product identity
$\prod_{k=0}^{\infty} (1 + X^{k+1})^{v(k+1)} =
\sum_{n=0}^{\infty} \mathrm{binomialPartitionSum}(v, n) X^n$ in `R⟦X⟧`. -/
theorem hasProd_one_add_X_pow_binomial (R : Type*) [CommSemiring R] [TopologicalSpace R]
    (v : ℕ → ℕ) :
    HasProd (fun k : ℕ ↦ (1 + (PowerSeries.X : R⟦X⟧) ^ (k + 1)) ^ v (k + 1))
      (PowerSeries.mk fun n ↦ (binomialPartitionSum v n : R)) :=
  Combinatorics.hasProd_one_add_X_pow_binomial R v

section AnalyticEngine
variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Unconditional convergence (`Multipliable`) of $\prod_{k=0}^\infty (1 + q^{k+1})^{v(k+1)}$ on
$\lVert q \rVert < 1$ under `Combinatorics.HasPolyWeightGrowth v`. -/
theorem multipliable_one_add_pow_weight {v : ℕ → ℕ} (hv : Combinatorics.HasPolyWeightGrowth v)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Multipliable fun k : ℕ ↦ (1 + q ^ (k + 1)) ^ v (k + 1) :=
  Combinatorics.multipliable_one_add_pow_weight hv hq

/-- Unconditional convergence of $\prod_{n \in \mathbb{N}_+} (1 + q^n)^{v(n)}$ on
$\lVert q \rVert < 1$. -/
theorem multipliable_pnat_one_add_pow_weight {v : ℕ → ℕ}
    (hv : Combinatorics.HasPolyWeightGrowth v) {q : 𝕜} (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ+ ↦ (1 + q ^ (n : ℕ)) ^ v n :=
  Combinatorics.multipliable_pnat_one_add_pow_weight hv hq

omit [CompleteSpace 𝕜] in
/-- Absolute summability of $\sum_{n=0}^\infty \mathrm{binomialPartitionSum}(v, n) q^n$ on
$\lVert q \rVert < 1$. -/
theorem summable_norm_binomialPartitionSum_mul_pow {v : ℕ → ℕ}
    (hv : Combinatorics.HasPolyWeightGrowth v) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(binomialPartitionSum v n : 𝕜) * q ^ n‖ :=
  Combinatorics.summable_norm_binomialPartitionSum_mul_pow hv hq

/-- Summability of $\sum_{n=0}^\infty \mathrm{binomialPartitionSum}(v, n) q^n$ on
$\lVert q \rVert < 1$. -/
theorem summable_binomialPartitionSum_mul_pow {v : ℕ → ℕ}
    (hv : Combinatorics.HasPolyWeightGrowth v) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (binomialPartitionSum v n : 𝕜) * q ^ n :=
  Combinatorics.summable_binomialPartitionSum_mul_pow hv hq

/-- Unconditional `HasProd` identity equating $\prod_{k=0}^\infty (1 + q^{k+1})^{v(k+1)}$ to
$\sum_{n=0}^\infty \mathrm{binomialPartitionSum}(v, n) q^n$ on $\lVert q \rVert < 1$. -/
theorem hasProd_binomialPartitionSum {v : ℕ → ℕ} (hv : Combinatorics.HasPolyWeightGrowth v)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasProd (fun k : ℕ ↦ (1 + q ^ (k + 1)) ^ v (k + 1))
      (∑' n : ℕ, (binomialPartitionSum v n : 𝕜) * q ^ n) :=
  Combinatorics.hasProd_binomialPartitionSum hv hq

/-- `HasSum` identity $\sum_{n=0}^\infty \mathrm{binomialPartitionSum}(v, n) q^n =
\prod_{k=0}^\infty (1 + q^{k+1})^{v(k+1)}$ on $\lVert q \rVert < 1$. -/
theorem hasSum_binomialPartitionSum_eq_tprod {v : ℕ → ℕ}
    (hv : Combinatorics.HasPolyWeightGrowth v) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (binomialPartitionSum v n : 𝕜) * q ^ n)
      (∏' k : ℕ, (1 + q ^ (k + 1)) ^ v (k + 1)) :=
  Combinatorics.hasSum_binomialPartitionSum_eq_tprod hv hq

/-- Analytic equality $\sum_{n=0}^\infty \mathrm{binomialPartitionSum}(v, n) q^n =
\prod_{k=0}^\infty (1 + q^{k+1})^{v(k+1)}$ on $\lVert q \rVert < 1$. -/
theorem tsum_binomialPartitionSum_eq_tprod {v : ℕ → ℕ}
    (hv : Combinatorics.HasPolyWeightGrowth v) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (binomialPartitionSum v n : 𝕜) * q ^ n) =
      ∏' k, (1 + q ^ (k + 1)) ^ v (k + 1) :=
  Combinatorics.tsum_binomialPartitionSum_eq_tprod hv hq

/-- Analytic equality $\sum_{n=0}^\infty \mathrm{binomialPartitionSum}(v, n) q^n =
\prod_{n \in \mathbb{N}_+} (1 + q^n)^{v(n)}$ on $\lVert q \rVert < 1$. -/
theorem tsum_binomialPartitionSum_eq_tprod_pnat {v : ℕ → ℕ}
    (hv : Combinatorics.HasPolyWeightGrowth v) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (binomialPartitionSum v n : 𝕜) * q ^ n) = ∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ v n :=
  Combinatorics.tsum_binomialPartitionSum_eq_tprod_pnat hv hq

/-- Coefficient extraction from $\mathbb{Z}\llbracket X \rrbracket$: if
$\prod_{k=0}^\infty (1 + X^{k+1})^{v(k+1)} = \sum_{n=0}^\infty c(n) X^n$, then
$c(n) = \mathrm{binomialPartitionSum}(v, n)$. -/
theorem eq_binomialPartitionSum_of_hasProd_int {c v : ℕ → ℕ}
    (h : HasProd (fun k : ℕ ↦ (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (k + 1)) ^ v (k + 1))
      (PowerSeries.mk fun n ↦ (c n : ℤ))) (n : ℕ) :
    c n = binomialPartitionSum v n :=
  Combinatorics.eq_binomialPartitionSum_of_hasProd_int h n

omit [CompleteSpace 𝕜] in
/-- Absolute summability of $\sum_{n=0}^\infty c(n) q^n$ from `ℤ⟦X⟧`. -/
theorem summable_norm_of_hasProd_int {c v : ℕ → ℕ} (hv : Combinatorics.HasPolyWeightGrowth v)
    (h : HasProd (fun k : ℕ ↦ (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (k + 1)) ^ v (k + 1))
      (PowerSeries.mk fun n ↦ (c n : ℤ))) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(c n : 𝕜) * q ^ n‖ :=
  Combinatorics.summable_norm_of_hasProd_int hv h hq

/-- Summability of $\sum_{n=0}^\infty c(n) q^n$ from `ℤ⟦X⟧`. -/
theorem summable_of_hasProd_int {c v : ℕ → ℕ} (hv : Combinatorics.HasPolyWeightGrowth v)
    (h : HasProd (fun k : ℕ ↦ (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (k + 1)) ^ v (k + 1))
      (PowerSeries.mk fun n ↦ (c n : ℤ))) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (c n : 𝕜) * q ^ n :=
  Combinatorics.summable_of_hasProd_int hv h hq

/-- `HasSum` identity $\sum_{n=0}^\infty c(n) q^n = \prod_{n \in \mathbb{N}_+} (1 + q^n)^{v(n)}$
transferred from $\mathbb{Z}\llbracket X \rrbracket$. -/
theorem hasSum_pnat_of_hasProd_int {c v : ℕ → ℕ} (hv : Combinatorics.HasPolyWeightGrowth v)
    (h : HasProd (fun k : ℕ ↦ (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (k + 1)) ^ v (k + 1))
      (PowerSeries.mk fun n ↦ (c n : ℤ))) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (c n : 𝕜) * q ^ n) (∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ v n) :=
  Combinatorics.hasSum_pnat_of_hasProd_int hv h hq

/-- Analytic equality $\sum_{n=0}^\infty c(n) q^n = \prod_{n \in \mathbb{N}_+} (1 + q^n)^{v(n)}$
transferred from $\mathbb{Z}\llbracket X \rrbracket$. -/
theorem tsum_eq_tprod_pnat_of_hasProd_int {c v : ℕ → ℕ} (hv : Combinatorics.HasPolyWeightGrowth v)
    (h : HasProd (fun k : ℕ ↦ (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (k + 1)) ^ v (k + 1))
      (PowerSeries.mk fun n ↦ (c n : ℤ))) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (c n : 𝕜) * q ^ n) = ∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ v n :=
  Combinatorics.tsum_eq_tprod_pnat_of_hasProd_int hv h hq

/-- Analytic equality $\sum_{n=0}^\infty c(n) q^n = \prod_{k=0}^\infty (1 + q^{k+1})^{v(k+1)}$
transferred from $\mathbb{Z}\llbracket X \rrbracket$. -/
theorem tsum_eq_tprod_of_hasProd_int {c v : ℕ → ℕ} (hv : Combinatorics.HasPolyWeightGrowth v)
    (h : HasProd (fun k : ℕ ↦ (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (k + 1)) ^ v (k + 1))
      (PowerSeries.mk fun n ↦ (c n : ℤ))) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (c n : 𝕜) * q ^ n) = ∏' k : ℕ, (1 + q ^ (k + 1)) ^ v (k + 1) :=
  Combinatorics.tsum_eq_tprod_of_hasProd_int hv h hq

end AnalyticEngine

/-- Binomial expansion inside the $\mathbb{N}_+$ infinite product:
$\prod_{n \in \mathbb{N}_+} (1 + q^n)^{v(n)} =
\prod_{n \in \mathbb{N}_+} (\sum_{j=0}^{v(n)} \binom{v(n)}{j} q^{j n})$. -/
theorem tprod_pnat_one_add_pow_eq_tprod_sum_choose {S : Type*} [CommSemiring S]
    [TopologicalSpace S] (v : ℕ → ℕ) (q : S) :
    (∏' n : ℕ+, (1 + q ^ (n : ℕ)) ^ v n) =
      ∏' n : ℕ+, (∑ j ∈ Finset.range (v n + 1), ((v n).choose j : S) * q ^ (j * (n : ℕ))) :=
  Combinatorics.tprod_pnat_one_add_pow_eq_tprod_sum_choose v q

/-- Cauchy-multiplied multiplicity-tuple series expansion of `binomialPartitionSum`. -/
theorem tsum_binomialPartitionSum_eq_tsum_multiplicityTuples {S : Type*} [CommSemiring S]
    [TopologicalSpace S] (v : ℕ → ℕ) (q : S) :
    (∑' n : ℕ, (binomialPartitionSum v n : S) * q ^ n) =
      ∑' n : ℕ, q ^ n *
        ∑ t ∈ multiplicityTuples n, ∏ j : Fin n, ((v (j.1 + 1)).choose (t j) : S) :=
  Combinatorics.tsum_binomialPartitionSum_eq_tsum_multiplicityTuples v q

/-! ### Dyadic Infinite Products and Classical Generating Functions -/

section DyadicAndGeneratingFunctions
variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private theorem one_sub_mul_prod_one_add_pow_two_pow {R : Type*} [CommRing R] (q : R) (N : ℕ) :
    (1 - q) * (∏ k ∈ Finset.range N, (1 + q ^ (2 ^ k))) = 1 - q ^ (2 ^ N) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.prod_range_succ, ← mul_assoc, ih, pow_succ, mul_two, pow_add]; ring

omit [CompleteSpace 𝕜] in
private theorem one_sub_ne_zero_of_norm_lt_one {q : 𝕜} (hq : ‖q‖ < 1) : (1 : 𝕜) - q ≠ 0 := by
  intro h0; have hq1 : q = 1 := (sub_eq_zero.mp h0).symm; rw [hq1, norm_one] at hq
  exact lt_irrefl 1 hq

omit [CompleteSpace 𝕜] in
private theorem norm_natCast_le_self (n : ℕ) : ‖(n : 𝕜)‖ ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    exact (norm_add_le (k : 𝕜) 1).trans (by rw [norm_one]; linarith)

/-- Unconditional dyadic infinite product $\prod_{k=0}^\infty (1 + q^{2^k}) = \frac{1}{1 - q}$ for
$\lVert q \rVert < 1$ in any complete normed field `𝕜` (equation `(2.2)`/`\label{o1}`). -/
theorem hasProd_one_add_pow_two_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    HasProd (fun k : ℕ ↦ 1 + q ^ (2 ^ k)) (1 / (1 - q)) := by
  have hsum : Summable fun k : ℕ ↦ ‖q ^ (2 ^ k)‖ :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun k ↦ by
        rw [norm_pow]
        exact pow_le_pow_of_le_one (norm_nonneg q) hq.le k.lt_two_pow_self.le
  rw [(multipliable_one_add_of_summable hsum).hasProd_iff_tendsto_nat]
  have hne : (1 : 𝕜) - q ≠ 0 := one_sub_ne_zero_of_norm_lt_one hq
  have htend_pow : Tendsto (fun N : ℕ ↦ q ^ (2 ^ N)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq)
    rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le N.lt_two_pow_self.le
  have htend : Tendsto (fun N : ℕ ↦ (1 - q ^ (2 ^ N)) / (1 - q)) atTop (𝓝 (1 / (1 - q))) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub htend_pow).div_const (1 - q)
  exact htend.congr fun N ↦
    (div_eq_iff hne).mpr (by rw [mul_comm, one_sub_mul_prod_one_add_pow_two_pow])

/-- Dyadic infinite product identity $\frac{1}{1 - q} = \prod_{k=0}^\infty (1 + q^{2^k})$ on
$\lVert q \rVert < 1$ (equation `(2.2)`/`\label{o1}`). -/
theorem inv_one_sub_eq_tprod_one_add_pow_two_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    1 / (1 - q) = ∏' k : ℕ, (1 + q ^ (2 ^ k)) := (hasProd_one_add_pow_two_pow hq).tprod_eq.symm

/-- Complex specialization of `hasProd_one_add_pow_two_pow` on $\lVert q \rVert < 1$. -/
theorem hasProd_complex_one_add_pow_two_pow {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun k : ℕ ↦ 1 + q ^ (2 ^ k)) (1 / (1 - q)) := hasProd_one_add_pow_two_pow hq

/-- Complex specialization: $\frac{1}{1 - q} = \prod_{k=0}^\infty (1 + q^{2^k})$ on
$\lVert q \rVert < 1$. -/
theorem inv_one_sub_complex_eq_tprod_one_add_pow_two_pow {q : ℂ} (hq : ‖q‖ < 1) :
    1 / (1 - q) = ∏' k : ℕ, (1 + q ^ (2 ^ k)) := inv_one_sub_eq_tprod_one_add_pow_two_pow hq

/-- Odd-power dyadic infinite product
$\prod_{k=0}^\infty (1 + q^{2^k (2n - 1)}) = \frac{1}{1 - q^{2n - 1}}$ for $\lVert q \rVert < 1$
and $n \ge 1$ (equation `(2.3)`/`\label{o2}`). -/
theorem hasProd_one_add_pow_two_pow_mul_odd {q : 𝕜} (hq : ‖q‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    HasProd (fun k : ℕ ↦ 1 + q ^ (2 ^ k * (2 * n - 1))) (1 / (1 - q ^ (2 * n - 1))) := by
  have hqn : ‖q ^ (2 * n - 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  exact (hasProd_one_add_pow_two_pow hqn).congr_fun fun k ↦ by rw [← pow_mul, mul_comm]

/-- Odd-power dyadic `tprod` identity
$\frac{1}{1 - q^{2n - 1}} = \prod_{k=0}^\infty (1 + q^{2^k (2n - 1)})$ for $\lVert q \rVert < 1$
and $n \ge 1$ (equation `(2.3)`/`\label{o2}`). -/
theorem inv_one_sub_pow_odd_eq_tprod_two_pow {q : 𝕜} (hq : ‖q‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    1 / (1 - q ^ (2 * n - 1)) = ∏' k : ℕ, (1 + q ^ (2 ^ k * (2 * n - 1))) :=
  (hasProd_one_add_pow_two_pow_mul_odd hq hn).tprod_eq.symm

/-- Complex specialization of `hasProd_one_add_pow_two_pow_mul_odd`. -/
theorem hasProd_complex_one_add_pow_two_pow_mul_odd {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    HasProd (fun k : ℕ ↦ 1 + q ^ (2 ^ k * (2 * n - 1))) (1 / (1 - q ^ (2 * n - 1))) :=
  hasProd_one_add_pow_two_pow_mul_odd hq hn

/-- Complex specialization of `inv_one_sub_pow_odd_eq_tprod_two_pow`. -/
theorem inv_one_sub_pow_odd_complex_eq_tprod_two_pow {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    1 / (1 - q ^ (2 * n - 1)) = ∏' k : ℕ, (1 + q ^ (2 ^ k * (2 * n - 1))) :=
  inv_one_sub_pow_odd_eq_tprod_two_pow hq hn

/-- Even-power dyadic infinite product
$\prod_{k=0}^\infty (1 + q^{2^k (2n)}) = \frac{1}{1 - q^{2n}}$ for $\lVert q \rVert < 1$ and
$n \ge 1$. -/
theorem hasProd_one_add_pow_two_pow_mul_even {q : 𝕜} (hq : ‖q‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    HasProd (fun k : ℕ ↦ 1 + q ^ (2 ^ k * (2 * n))) (1 / (1 - q ^ (2 * n))) := by
  have hqn : ‖q ^ (2 * n)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  exact (hasProd_one_add_pow_two_pow hqn).congr_fun fun k ↦ by rw [← pow_mul, mul_comm]

/-- Even-power dyadic `tprod` identity
$\frac{1}{1 - q^{2n}} = \prod_{k=0}^\infty (1 + q^{2^k (2n)})$ for $\lVert q \rVert < 1$ and
$n \ge 1$. -/
theorem inv_one_sub_pow_even_eq_tprod_two_pow {q : 𝕜} (hq : ‖q‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    1 / (1 - q ^ (2 * n)) = ∏' k : ℕ, (1 + q ^ (2 ^ k * (2 * n))) :=
  (hasProd_one_add_pow_two_pow_mul_even hq hn).tprod_eq.symm

/-- Complex specialization of `inv_one_sub_pow_even_eq_tprod_two_pow`. -/
theorem inv_one_sub_pow_even_complex_eq_tprod_two_pow {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    1 / (1 - q ^ (2 * n)) = ∏' k : ℕ, (1 + q ^ (2 ^ k * (2 * n))) :=
  inv_one_sub_pow_even_eq_tprod_two_pow hq hn

omit [CompleteSpace 𝕜] in
/-- Non-vanishing of $(q; q)_\infty$ on $\lVert q \rVert < 1$ in a normed field `𝕜`. -/
theorem qPochhammerInf_self_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q ≠ 0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq

/-- Complex specialization: $(q; q)_\infty \ne 0$ on $\lVert q \rVert < 1$. -/
theorem qPochhammerInf_complex_self_ne_zero {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q ≠ 0 := qPochhammerInf_self_ne_zero hq

omit [CompleteSpace 𝕜] in
/-- Absolute summability of $\sum_{n=0}^\infty p(n) q^n$ on $\lVert q \rVert < 1$. -/
theorem summable_norm_card_partition_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(Fintype.card (Nat.Partition n) : 𝕜) * q ^ n‖ := by
  simpa only [Combinatorics.weightedPartitionCount_const_one] using
    Combinatorics.summable_norm_weightedPartitionCount_mul_pow (𝕜 := 𝕜)
      Combinatorics.hasPolyWeightGrowth_const_one hq

/-- Summability of Euler's partition generating series $\sum_{n=0}^\infty p(n) q^n$ on
$\lVert q \rVert < 1$. -/
theorem summable_card_partition_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (Fintype.card (Nat.Partition n) : 𝕜) * q ^ n :=
  (summable_norm_card_partition_mul_pow hq).of_norm

/-- Complex specialization: summability of $\sum_{n=0}^\infty p(n) q^n$ on
$\lVert q \rVert < 1$. -/
theorem summable_complex_card_partition_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (Fintype.card (Nat.Partition n) : ℂ) * q ^ n :=
  summable_card_partition_mul_pow hq

/-- Euler's analytic partition generating function
$\sum_{n=0}^\infty p(n) q^n = \frac{1}{(q; q)_\infty}$ on $\lVert q \rVert < 1$. -/
theorem tsum_card_partition_eq_one_div_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Fintype.card (Nat.Partition n) : 𝕜) * q ^ n) = 1 / TauCeti.qPochhammerInf q q := by
  rw [(Nat.Partition.hasSum_partitionSeries_eval (𝕜 := 𝕜) hq).tsum_eq, one_div]

/-- Complex specialization: $\sum_{n=0}^\infty p(n) q^n = \frac{1}{(q; q)_\infty}$ on
$\lVert q \rVert < 1$. -/
theorem tsum_complex_card_partition_eq_one_div_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Fintype.card (Nat.Partition n) : ℂ) * q ^ n) = 1 / TauCeti.qPochhammerInf q q :=
  tsum_card_partition_eq_one_div_qPochhammerInf hq

private theorem hasProd_int_distinctsSeries_pow_one :
    HasProd (fun k : ℕ ↦ (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (k + 1)) ^ (1 : ℕ))
      (PowerSeries.mk fun n ↦ ((Nat.Partition.distincts n).card : ℤ)) := by
  simpa only [pow_one, Nat.Partition.distinctsSeries_def] using
    Nat.Partition.hasProd_distinctsSeries ℤ

omit [CompleteSpace 𝕜] in
/-- Absolute summability of $\sum_{n=0}^\infty p_d(n) q^n$ on $\lVert q \rVert < 1$. -/
theorem summable_norm_distincts_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖((Nat.Partition.distincts n).card : 𝕜) * q ^ n‖ :=
  summable_norm_of_hasProd_int (Combinatorics.hasPolyWeightGrowth_const 1)
    hasProd_int_distinctsSeries_pow_one hq

/-- Analytic distinct-parts generating function
$\sum_{n=0}^\infty p_d(n) q^n = \prod_{k=0}^\infty (1 + q^{k+1})$ on $\lVert q \rVert < 1$. -/
theorem tsum_distincts_eq_tprod {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((Nat.Partition.distincts n).card : 𝕜) * q ^ n) =
      ∏' k : ℕ, (1 + q ^ (k + 1)) := by
  simpa only [pow_one] using tsum_eq_tprod_of_hasProd_int
    (Combinatorics.hasPolyWeightGrowth_const 1) hasProd_int_distinctsSeries_pow_one hq

/-- Analytic distinct-parts generating function $\sum_{n=0}^\infty p_d(n) q^n = (-q; q)_\infty$ on
$\lVert q \rVert < 1$. -/
theorem tsum_distincts_eq_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((Nat.Partition.distincts n).card : 𝕜) * q ^ n) =
      TauCeti.qPochhammerInf (-q) q :=
  (Nat.Partition.hasSum_distinctsSeries_eval (𝕜 := 𝕜) hq).tsum_eq

omit [CompleteSpace 𝕜] in
/-- Absolute summability of $\sum_{n=0}^\infty \overline{p}(n) q^n$ on $\lVert q \rVert < 1$. -/
theorem summable_norm_overpartitionCount_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(Nat.Partition.overpartitionCount n : 𝕜) * q ^ n‖ := by
  have hd := (summable_norm_distincts_mul_pow (𝕜 := ℝ)
    (by rwa [Real.norm_of_nonneg (norm_nonneg q)] : ‖‖q‖‖ < 1)).of_norm
  have hp := (summable_norm_card_partition_mul_pow (𝕜 := ℝ)
    (by rwa [Real.norm_of_nonneg (norm_nonneg q)] : ‖‖q‖‖ < 1)).of_norm
  have hcauchy := summable_sum_mul_antidiagonal_of_summable_mul
    (summable_mul_of_summable_norm
      (hd.congr fun n ↦ (Real.norm_of_nonneg (by positivity)).symm)
      (hp.congr fun n ↦ (Real.norm_of_nonneg (by positivity)).symm))
  have hreal : Summable fun n : ℕ ↦ (Nat.Partition.overpartitionCount n : ℝ) * ‖q‖ ^ n := by
    refine hcauchy.congr fun n ↦ ?_
    rw [Nat.Partition.overpartitionCount_eq_sum_antidiagonal, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun xy hxy ↦ by
      rw [Nat.cast_mul, ← Finset.mem_antidiagonal.mp hxy, pow_add, mul_mul_mul_comm]
  refine hreal.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (norm_natCast_le_self _) (pow_nonneg (norm_nonneg q) n)

/-- Summability of $\sum_{n=0}^\infty \overline{p}(n) q^n$ on $\lVert q \rVert < 1$. -/
theorem summable_overpartitionCount_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (Nat.Partition.overpartitionCount n : 𝕜) * q ^ n :=
  (summable_norm_overpartitionCount_mul_pow hq).of_norm

/-- Complex specialization: summability of $\sum_{n=0}^\infty \overline{p}(n) q^n$ on
$\lVert q \rVert < 1$. -/
theorem summable_complex_overpartitionCount_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (Nat.Partition.overpartitionCount n : ℂ) * q ^ n :=
  summable_overpartitionCount_mul_pow hq

/-- Analytic overpartition generating function
$\sum_{n=0}^\infty \overline{p}(n) q^n = \frac{(-q; q)_\infty}{(q; q)_\infty}$ on
$\lVert q \rVert < 1$. -/
theorem tsum_overpartitionCount_eq_div_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Nat.Partition.overpartitionCount n : 𝕜) * q ^ n) =
      TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf q q :=
  (Nat.Partition.hasSum_overpartitionSeries_eval (𝕜 := 𝕜) hq).tsum_eq

/-- Complex specialization: $\sum_{n=0}^\infty \overline{p}(n) q^n =
\frac{(-q; q)_\infty}{(q; q)_\infty}$ on $\lVert q \rVert < 1$. -/
theorem tsum_complex_overpartitionCount_eq_div_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Nat.Partition.overpartitionCount n : ℂ) * q ^ n) =
      TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf q q :=
  tsum_overpartitionCount_eq_div_qPochhammerInf hq

end DyadicAndGeneratingFunctions

end Papers.arxiv_2410_20064
