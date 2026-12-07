module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed L. Nadji, Moussa Ahmia,
   "$s$-Modular, $s$-congruent and $s$-duplicate partitions", arXiv:2408.13589v3,
   https://arxiv.org/abs/2408.13589v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Overpartition.Basic
public import Mathlib.Data.Nat.ModEq

import Mathlib.Tactic
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Combinatorics.Enumerative.Partition.Small

/-!
# Definitions for $s$-Modular, $s$-Congruent, and $s$-Duplicate Partitions

Core partition predicates, finsets, counting functions, $\mathbb{Z}$-extended conventions (vanishing
at negative indices), length-refined counts, least-part dissections, trivariate duplicate
refinements, $t$-distinct / congruence specializations, and overpartition analogues for
`arXiv:2408.13589` (Nadji--Moussa, 2024).

## Main declarations

* `IsSModular`, `sModularPartitions`, `sModularCount`, `sModularCountZ`,
  `sModularPartitionsLen`, `sModularCountLen`, `sModularCountLenZ`: $s$-modular partitions and
  length-refined counts $M_s(n)$, $M_s(n, k)$.
* `IsSCongruent`, `isSCongruent_iff_ballantineWelch`, `sCongruentPartitions`, `sCongruentCount`,
  `sCongruentCountZ`, `sCongruentPartitionsLen`, `sCongruentCountLen`, `sCongruentCountLenZ`,
  `congruentMinParts`, `congruentOddLT`, `sCongruentPartitionsLeast`, `sCongruentCountLeastZ`,
  `sCongruentPartitionsGt`, `sCongruentCountGtZ`: $s$-congruent partitions $C_s(n)$,
  $C_s(n, k)$, and least-part dissections $C_s^\ell(n, k)$.
* `IsSDuplicate`, `sDuplicatePartitions`, `sDuplicateCount`, `sDuplicateCountZ`,
  `sDuplicatePartitionsLen`, `sDuplicateCountLen`, `sDuplicateCountLenZ`,
  `smallDistinctSubsets`, `sDuplicateTrivariatePartitions`, `sDuplicateTrivariateCount`:
  $s$-duplicate partitions $D_s(n)$, $D_s(n, k)$, and trivariate refinement $D_s(n, r, l)$.
* `IsSCongruentTDistinct`, `sCongruentTDistinctPartitions`, `sCongruentTDistinctCount`,
  `IsESet`, `eSetPartitions`, `eSetCount`: partitions simultaneously $s$-congruent and
  $t$-distinct, and the companion residue class $E_s^t(n)$.
* `IsSModularOverpartition`, `sModularOverpartitions`, `sModularOverpartitionCount`,
  `IsSCongruentOverpartition`, `sCongruentOverpartitions`, `sCongruentOverpartitionCount`,
  `IsSDuplicateOverpartition`, `sDuplicateOverpartitions`, `sDuplicateOverpartitionCount`:
  overpartition analogues $\overline{M}_s(n)$, $\overline{C}_s(n)$, and $\overline{D}_s(n)$.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2408.13589`, `CC BY 4.0`):
Definitions 1--3 (`paper.tex:147-153`), negative-index convention (`paper.tex:279`), length
notations (`paper.tex:688, 762-778, 887-890, 1021-1025`), Definitions 4--5
(`paper.tex:1192, 1222`), and Section 4 overpartition definitions (`paper.tex:1320`).
-/

public section

namespace Papers.arxiv_2408_13589

section BaseClasses

/-- A partition `p : Nat.Partition n` is `s`-modular if every part occurs with multiplicity
congruent to `0` or `1` modulo `s`. -/
@[expose] def IsSModular (s : ℕ) {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∀ a ∈ p.parts, p.parts.count a % s = 0 ∨ p.parts.count a % s = 1

theorem isSModular_def (s : ℕ) {n : ℕ} (p : Nat.Partition n) :
    IsSModular s p ↔ ∀ a ∈ p.parts, p.parts.count a % s = 0 ∨ p.parts.count a % s = 1 :=
  Iff.rfl

@[simp]
theorem isSModular_iff (s : ℕ) {n : ℕ} {p : Nat.Partition n} :
    IsSModular s p ↔ ∀ a ∈ p.parts, p.parts.count a % s = 0 ∨ p.parts.count a % s = 1 :=
  Iff.rfl

/-- Decidability of `IsSModular`. -/
instance instDecidableIsSModular (s : ℕ) {n : ℕ} (p : Nat.Partition n) :
    Decidable (IsSModular s p) :=
  decidable_of_iff _ (isSModular_iff s).symm

theorem isSModular_iff_forall {s : ℕ} {n : ℕ} {p : Nat.Partition n} :
    IsSModular s p ↔ ∀ a : ℕ, p.parts.count a % s = 0 ∨ p.parts.count a % s = 1 := by
  rw [isSModular_iff]
  refine ⟨fun h a ↦ ?_, fun h a _ ↦ h a⟩
  by_cases ha : a ∈ p.parts
  · exact h a ha
  · left; simp [Multiset.count_eq_zero.mpr ha, Nat.zero_mod]

/-- Finset of all `s`-modular partitions of `n`. -/
@[expose] def sModularPartitions (s n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter (IsSModular s)

theorem sModularPartitions_def (s n : ℕ) :
    sModularPartitions s n = Finset.univ.filter (IsSModular s) :=
  rfl

@[simp]
theorem mem_sModularPartitions {s n : ℕ} {p : Nat.Partition n} :
    p ∈ sModularPartitions s n ↔ IsSModular s p := by
  simp [sModularPartitions_def]

/-- Number `M_s(n)` of `s`-modular partitions of `n`. -/
@[expose] def sModularCount (s n : ℕ) : ℕ :=
  (sModularPartitions s n).card

theorem sModularCount_def (s n : ℕ) :
    sModularCount s n = (sModularPartitions s n).card :=
  rfl

@[simp]
theorem sModularCount_zero (s : ℕ) : sModularCount s 0 = 1 := by
  rw [sModularCount_def,
    show sModularPartitions s 0 = {default} by
      ext p; simp [Subsingleton.elim p default],
    Finset.card_singleton]

/-- A partition `p : Nat.Partition n` is `s`-congruent if no part is congruent to
`2, 4, ..., s - 2` modulo `s`. -/
@[expose] def IsSCongruent (s : ℕ) {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∀ a ∈ p.parts, ∀ k : ℕ, 1 ≤ k → 2 * k < s → a % s ≠ 2 * k

theorem isSCongruent_def (s : ℕ) {n : ℕ} (p : Nat.Partition n) :
    IsSCongruent s p ↔ ∀ a ∈ p.parts, ∀ k : ℕ, 1 ≤ k → 2 * k < s → a % s ≠ 2 * k :=
  Iff.rfl

@[simp]
theorem isSCongruent_iff (s : ℕ) {n : ℕ} {p : Nat.Partition n} :
    IsSCongruent s p ↔ ∀ a ∈ p.parts, ∀ k : ℕ, 1 ≤ k → 2 * k < s → a % s ≠ 2 * k :=
  Iff.rfl

/-- Decidability of `IsSCongruent`. -/
instance instDecidableIsSCongruent (s : ℕ) {n : ℕ} (p : Nat.Partition n) :
    Decidable (IsSCongruent s p) := by
  rw [isSCongruent_def]
  let _ : DecidablePred fun a : ℕ ↦ ∀ k ∈ Finset.Ico 1 ((s + 1) / 2), a % s ≠ 2 * k :=
    fun _ ↦ inferInstance
  refine decidable_of_iff
    (∀ a ∈ p.parts, ∀ k ∈ Finset.Ico 1 ((s + 1) / 2), a % s ≠ 2 * k) ?_
  simp only [Finset.mem_Ico]
  exact ⟨fun h a ha k hk1 hk2 ↦ h a ha k ⟨hk1, by omega⟩,
    fun h a ha k ⟨hk1, _⟩ ↦ h a ha k hk1 (by omega)⟩

/-- Ballantine--Welch characterization of `s`-congruent partitions for even `s > 0`:
all even parts are divisible by `s` (equivalently, every part is odd or a multiple of `s`). -/
theorem isSCongruent_iff_ballantineWelch {s : ℕ} (hs : Even s) (hs0 : 0 < s)
    {n : ℕ} {p : Nat.Partition n} :
    IsSCongruent s p ↔ ∀ a ∈ p.parts, Even a → s ∣ a := by
  obtain ⟨m, rfl⟩ := hs
  rw [isSCongruent_iff]
  refine ⟨fun h a ha hae ↦ ?_, fun h a ha k hk1 hk2 hmod ↦ ?_⟩
  · rw [Nat.dvd_iff_mod_eq_zero]
    by_contra hnz
    have hemod : Even (a % (m + m)) := by
      have h1 : a = (m + m) * (a / (m + m)) + a % (m + m) := (Nat.div_add_mod a (m + m)).symm
      have h2 : Even ((m + m) * (a / (m + m))) :=
        even_iff_two_dvd.mpr ⟨m * (a / (m + m)), by ring⟩
      rw [h1] at hae
      exact (Nat.even_add.mp hae).mp h2
    obtain ⟨k, hk⟩ := even_iff_two_dvd.mp hemod
    have hlt := Nat.mod_lt a hs0
    have hk1 : 1 ≤ k := by omega
    have hk2 : 2 * k < m + m := by omega
    exact h a ha k hk1 hk2 hk
  · have hae : Even a := by
      have h1 : a = (m + m) * (a / (m + m)) + a % (m + m) := (Nat.div_add_mod a (m + m)).symm
      rw [h1, hmod]
      exact even_iff_two_dvd.mpr ⟨m * (a / (m + m)) + k, by ring⟩
    have hdvd := Nat.dvd_iff_mod_eq_zero.mp (h a ha hae)
    omega

/-- Residue-class characterization of `IsSCongruent`: every part is odd or divisible by `s`. -/
theorem isSCongruent_iff_odd_or_dvd {s : ℕ} (hs : Even s) (hs0 : 0 < s)
    {n : ℕ} {p : Nat.Partition n} :
    IsSCongruent s p ↔ ∀ a ∈ p.parts, Odd a ∨ s ∣ a := by
  rw [isSCongruent_iff_ballantineWelch hs hs0]
  refine ⟨fun h a ha ↦ ?_, fun h a ha he ↦ ?_⟩
  · rcases Nat.even_or_odd a with he | ho
    · exact Or.inr (h a ha he)
    · exact Or.inl ho
  · rcases h a ha with ho | hd
    · exact False.elim ((Nat.not_even_iff_odd.mpr ho) he)
    · exact hd

/-- Finset of all `s`-congruent partitions of `n`. -/
@[expose] def sCongruentPartitions (s n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter (IsSCongruent s)

theorem sCongruentPartitions_def (s n : ℕ) :
    sCongruentPartitions s n = Finset.univ.filter (IsSCongruent s) :=
  rfl

@[simp]
theorem mem_sCongruentPartitions {s n : ℕ} {p : Nat.Partition n} :
    p ∈ sCongruentPartitions s n ↔ IsSCongruent s p := by
  simp [sCongruentPartitions_def]

/-- Number `C_s(n)` of `s`-congruent partitions of `n`. -/
@[expose] def sCongruentCount (s n : ℕ) : ℕ :=
  (sCongruentPartitions s n).card

theorem sCongruentCount_def (s n : ℕ) :
    sCongruentCount s n = (sCongruentPartitions s n).card :=
  rfl

@[simp]
theorem sCongruentCount_zero (s : ℕ) : sCongruentCount s 0 = 1 := by
  rw [sCongruentCount_def,
    show sCongruentPartitions s 0 = {default} by
      ext p; simp [Subsingleton.elim p default],
    Finset.card_singleton]

/-- For `s = 4`, `sCongruentPartitions 4 n` coincides with `Nat.Partition.notTwoModFour n`. -/
theorem sCongruentPartitions_four_eq_notTwoModFour (n : ℕ) :
    sCongruentPartitions 4 n = Nat.Partition.notTwoModFour n := by
  ext p
  rw [mem_sCongruentPartitions, Nat.Partition.mem_notTwoModFour, isSCongruent_iff]
  refine ⟨fun h a ha ↦ h a ha 1 le_rfl (by decide), fun h a ha k hk1 hk2 ↦ ?_⟩
  have hk : k = 1 := by omega
  rw [hk]
  exact h a ha

/-- For `s = 4`, `sCongruentCount 4 n` coincides with `Nat.Partition.notTwoModFourCount n`. -/
theorem sCongruentCount_four_eq_notTwoModFourCount (n : ℕ) :
    sCongruentCount 4 n = Nat.Partition.notTwoModFourCount n := by
  rw [sCongruentCount_def, Nat.Partition.notTwoModFourCount_def,
    sCongruentPartitions_four_eq_notTwoModFour]

/-- A partition `p : Nat.Partition n` is `s`-duplicate if every part with multiplicity strictly
greater than `1` is divisible by `s / 2`. -/
@[expose] def IsSDuplicate (s : ℕ) {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∀ a ∈ p.parts, 1 < p.parts.count a → (s / 2) ∣ a

theorem isSDuplicate_def (s : ℕ) {n : ℕ} (p : Nat.Partition n) :
    IsSDuplicate s p ↔ ∀ a ∈ p.parts, 1 < p.parts.count a → (s / 2) ∣ a :=
  Iff.rfl

@[simp]
theorem isSDuplicate_iff (s : ℕ) {n : ℕ} {p : Nat.Partition n} :
    IsSDuplicate s p ↔ ∀ a ∈ p.parts, 1 < p.parts.count a → (s / 2) ∣ a :=
  Iff.rfl

/-- Decidability of `IsSDuplicate`. -/
instance instDecidableIsSDuplicate (s : ℕ) {n : ℕ} (p : Nat.Partition n) :
    Decidable (IsSDuplicate s p) :=
  decidable_of_iff _ (isSDuplicate_iff s).symm

/-- Equivalence between `IsSDuplicate s p` and distinctness on parts indivisible by `s / 2`. -/
theorem isSDuplicate_iff_count_le_one (s : ℕ) {n : ℕ} {p : Nat.Partition n} :
    IsSDuplicate s p ↔ ∀ a ∈ p.parts, ¬ (s / 2) ∣ a → p.parts.count a ≤ 1 := by
  rw [isSDuplicate_iff]
  refine ⟨fun h a ha hnd ↦ ?_, fun h a ha hlt ↦ ?_⟩
  · by_contra hgt
    exact hnd (h a ha (by omega))
  · by_contra hnd
    have := h a ha hnd
    omega

/-- Finset of all `s`-duplicate partitions of `n`. -/
@[expose] def sDuplicatePartitions (s n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter (IsSDuplicate s)

theorem sDuplicatePartitions_def (s n : ℕ) :
    sDuplicatePartitions s n = Finset.univ.filter (IsSDuplicate s) :=
  rfl

@[simp]
theorem mem_sDuplicatePartitions {s n : ℕ} {p : Nat.Partition n} :
    p ∈ sDuplicatePartitions s n ↔ IsSDuplicate s p := by
  simp [sDuplicatePartitions_def]

/-- Number `D_s(n)` of `s`-duplicate partitions of `n`. -/
@[expose] def sDuplicateCount (s n : ℕ) : ℕ :=
  (sDuplicatePartitions s n).card

theorem sDuplicateCount_def (s n : ℕ) :
    sDuplicateCount s n = (sDuplicatePartitions s n).card :=
  rfl

@[simp]
theorem sDuplicateCount_zero (s : ℕ) : sDuplicateCount s 0 = 1 := by
  rw [sDuplicateCount_def,
    show sDuplicatePartitions s 0 = {default} by
      ext p; simp [Subsingleton.elim p default],
    Finset.card_singleton]

/-- For `s = 4`, `sDuplicatePartitions 4 n` coincides with `Nat.Partition.oddDistinctParts n`. -/
theorem sDuplicatePartitions_four_eq_oddDistinctParts (n : ℕ) :
    sDuplicatePartitions 4 n = Nat.Partition.oddDistinctParts n := by
  ext p
  rw [mem_sDuplicatePartitions, Nat.Partition.mem_oddDistinctParts,
    Nat.Partition.isOddDistinctPart_iff, isSDuplicate_iff_count_le_one]
  simp [← Nat.odd_iff]

/-- For `s = 4`, `sDuplicateCount 4 n` coincides with `Nat.Partition.podCount n`. -/
theorem sDuplicateCount_four_eq_podCount (n : ℕ) :
    sDuplicateCount 4 n = Nat.Partition.podCount n := by
  rw [sDuplicateCount_def, Nat.Partition.podCount_def,
    sDuplicatePartitions_four_eq_oddDistinctParts]

end BaseClasses

section IntegerAndLengthRefinements

/-- Integer-indexed `s`-modular count `M_s(n)`, defined to be `0` for `n < 0`. -/
@[expose] def sModularCountZ (s : ℕ) (n : ℤ) : ℕ :=
  if 0 ≤ n then sModularCount s n.toNat else 0

/-- Integer-indexed `s`-congruent count `C_s(n)`, defined to be `0` for `n < 0`. -/
@[expose] def sCongruentCountZ (s : ℕ) (n : ℤ) : ℕ :=
  if 0 ≤ n then sCongruentCount s n.toNat else 0

/-- Integer-indexed `s`-duplicate count `D_s(n)`, defined to be `0` for `n < 0`. -/
@[expose] def sDuplicateCountZ (s : ℕ) (n : ℤ) : ℕ :=
  if 0 ≤ n then sDuplicateCount s n.toNat else 0

theorem sModularCountZ_def (s : ℕ) (n : ℤ) :
    sModularCountZ s n = if 0 ≤ n then sModularCount s n.toNat else 0 :=
  rfl

theorem sCongruentCountZ_def (s : ℕ) (n : ℤ) :
    sCongruentCountZ s n = if 0 ≤ n then sCongruentCount s n.toNat else 0 :=
  rfl

theorem sDuplicateCountZ_def (s : ℕ) (n : ℤ) :
    sDuplicateCountZ s n = if 0 ≤ n then sDuplicateCount s n.toNat else 0 :=
  rfl

@[simp]
theorem sModularCountZ_natCast (s n : ℕ) :
    sModularCountZ s n = sModularCount s n := by
  simp [sModularCountZ_def]

@[simp]
theorem sModularCountZ_eq_zero_of_neg {s : ℕ} {n : ℤ} (hn : n < 0) :
    sModularCountZ s n = 0 := by
  simp [sModularCountZ_def, not_le.mpr hn]

@[simp]
theorem sCongruentCountZ_natCast (s n : ℕ) :
    sCongruentCountZ s n = sCongruentCount s n := by
  simp [sCongruentCountZ_def]

@[simp]
theorem sCongruentCountZ_eq_zero_of_neg {s : ℕ} {n : ℤ} (hn : n < 0) :
    sCongruentCountZ s n = 0 := by
  simp [sCongruentCountZ_def, not_le.mpr hn]

@[simp]
theorem sDuplicateCountZ_natCast (s n : ℕ) :
    sDuplicateCountZ s n = sDuplicateCount s n := by
  simp [sDuplicateCountZ_def]

@[simp]
theorem sDuplicateCountZ_eq_zero_of_neg {s : ℕ} {n : ℤ} (hn : n < 0) :
    sDuplicateCountZ s n = 0 := by
  simp [sDuplicateCountZ_def, not_le.mpr hn]

/-- Finset of `s`-modular partitions of `n` with exactly `k` parts. -/
@[expose] def sModularPartitionsLen (s n k : ℕ) : Finset (Nat.Partition n) :=
  (sModularPartitions s n).filter fun p ↦ p.parts.card = k

theorem sModularPartitionsLen_def (s n k : ℕ) :
    sModularPartitionsLen s n k = (sModularPartitions s n).filter fun p ↦ p.parts.card = k :=
  rfl

@[simp]
theorem mem_sModularPartitionsLen {s n k : ℕ} {p : Nat.Partition n} :
    p ∈ sModularPartitionsLen s n k ↔ IsSModular s p ∧ p.parts.card = k := by
  simp [sModularPartitionsLen_def]

/-- Number `M_s(n, k)` of `s`-modular partitions of `n` into `k` parts. -/
@[expose] def sModularCountLen (s n k : ℕ) : ℕ :=
  (sModularPartitionsLen s n k).card

theorem sModularCountLen_def (s n k : ℕ) :
    sModularCountLen s n k = (sModularPartitionsLen s n k).card :=
  rfl

@[simp]
theorem sModularCountLen_zero_zero (s : ℕ) : sModularCountLen s 0 0 = 1 := by
  rw [sModularCountLen_def,
    show sModularPartitionsLen s 0 0 = {default} by
      ext p; simp [Subsingleton.elim p default],
    Finset.card_singleton]

/-- Integer-indexed `M_s(n, k)`, vanishing when `n < 0` or `k < 0`. -/
@[expose] def sModularCountLenZ (s : ℕ) (n k : ℤ) : ℕ :=
  if 0 ≤ n ∧ 0 ≤ k then sModularCountLen s n.toNat k.toNat else 0

theorem sModularCountLenZ_def (s : ℕ) (n k : ℤ) :
    sModularCountLenZ s n k = if 0 ≤ n ∧ 0 ≤ k then sModularCountLen s n.toNat k.toNat else 0 :=
  rfl

@[simp]
theorem sModularCountLenZ_natCast (s n k : ℕ) :
    sModularCountLenZ s n k = sModularCountLen s n k := by
  simp [sModularCountLenZ_def]

@[simp]
theorem sModularCountLenZ_eq_zero_of_neg_left {s : ℕ} {n k : ℤ} (hn : n < 0) :
    sModularCountLenZ s n k = 0 := by
  simp [sModularCountLenZ_def, not_le.mpr hn]

@[simp]
theorem sModularCountLenZ_eq_zero_of_neg_right {s : ℕ} {n k : ℤ} (hk : k < 0) :
    sModularCountLenZ s n k = 0 := by
  simp [sModularCountLenZ_def, not_le.mpr hk]

/-- Finset of `s`-congruent partitions of `n` with exactly `k` parts. -/
@[expose] def sCongruentPartitionsLen (s n k : ℕ) : Finset (Nat.Partition n) :=
  (sCongruentPartitions s n).filter fun p ↦ p.parts.card = k

theorem sCongruentPartitionsLen_def (s n k : ℕ) :
    sCongruentPartitionsLen s n k = (sCongruentPartitions s n).filter fun p ↦ p.parts.card = k :=
  rfl

@[simp]
theorem mem_sCongruentPartitionsLen {s n k : ℕ} {p : Nat.Partition n} :
    p ∈ sCongruentPartitionsLen s n k ↔ IsSCongruent s p ∧ p.parts.card = k := by
  simp [sCongruentPartitionsLen_def]

/-- Number `C_s(n, k)` of `s`-congruent partitions of `n` into `k` parts. -/
@[expose] def sCongruentCountLen (s n k : ℕ) : ℕ :=
  (sCongruentPartitionsLen s n k).card

theorem sCongruentCountLen_def (s n k : ℕ) :
    sCongruentCountLen s n k = (sCongruentPartitionsLen s n k).card :=
  rfl

@[simp]
theorem sCongruentCountLen_zero_zero (s : ℕ) : sCongruentCountLen s 0 0 = 1 := by
  rw [sCongruentCountLen_def,
    show sCongruentPartitionsLen s 0 0 = {default} by
      ext p; simp [Subsingleton.elim p default],
    Finset.card_singleton]

/-- Integer-indexed `C_s(n, k)`, vanishing when `n < 0` or `k < 0`. -/
@[expose] def sCongruentCountLenZ (s : ℕ) (n k : ℤ) : ℕ :=
  if 0 ≤ n ∧ 0 ≤ k then sCongruentCountLen s n.toNat k.toNat else 0

theorem sCongruentCountLenZ_def (s : ℕ) (n k : ℤ) :
    sCongruentCountLenZ s n k = if 0 ≤ n ∧ 0 ≤ k then sCongruentCountLen s n.toNat k.toNat else 0 :=
  rfl

@[simp]
theorem sCongruentCountLenZ_natCast (s n k : ℕ) :
    sCongruentCountLenZ s n k = sCongruentCountLen s n k := by
  simp [sCongruentCountLenZ_def]

@[simp]
theorem sCongruentCountLenZ_eq_zero_of_neg_left {s : ℕ} {n k : ℤ} (hn : n < 0) :
    sCongruentCountLenZ s n k = 0 := by
  simp [sCongruentCountLenZ_def, not_le.mpr hn]

@[simp]
theorem sCongruentCountLenZ_eq_zero_of_neg_right {s : ℕ} {n k : ℤ} (hk : k < 0) :
    sCongruentCountLenZ s n k = 0 := by
  simp [sCongruentCountLenZ_def, not_le.mpr hk]

/-- The set `N(s) = {1, 3, ..., s - 1, s}` of admissible minimum parts at most `s`. -/
@[expose] def congruentMinParts (s : ℕ) : Finset ℕ :=
  (Finset.range s).filter Odd ∪ {s}

theorem congruentMinParts_def (s : ℕ) :
    congruentMinParts s = (Finset.range s).filter Odd ∪ {s} :=
  rfl

@[simp]
theorem mem_congruentMinParts {s l : ℕ} :
    l ∈ congruentMinParts s ↔ (l < s ∧ Odd l) ∨ l = s := by
  simp [congruentMinParts_def, or_comm]

/-- The set `N'(l)` of odd positive integers strictly less than `l`. -/
@[expose] def congruentOddLT (l : ℕ) : Finset ℕ :=
  (Finset.range l).filter Odd

theorem congruentOddLT_def (l : ℕ) :
    congruentOddLT l = (Finset.range l).filter Odd :=
  rfl

@[simp]
theorem mem_congruentOddLT {l i : ℕ} :
    i ∈ congruentOddLT l ↔ i < l ∧ Odd i := by
  simp [congruentOddLT_def]

/-- Finset `\mathbb{C}_s^l(n, k)` of `s`-congruent partitions of `n` into `k` parts whose
minimum part equals `l`. -/
@[expose] def sCongruentPartitionsLeast (s l n k : ℕ) : Finset (Nat.Partition n) :=
  (sCongruentPartitionsLen s n k).filter fun p ↦ l ∈ p.parts ∧ ∀ a ∈ p.parts, l ≤ a

theorem sCongruentPartitionsLeast_def (s l n k : ℕ) :
    sCongruentPartitionsLeast s l n k =
      (sCongruentPartitionsLen s n k).filter fun p ↦ l ∈ p.parts ∧ ∀ a ∈ p.parts, l ≤ a :=
  rfl

@[simp]
theorem mem_sCongruentPartitionsLeast {s l n k : ℕ} {p : Nat.Partition n} :
    p ∈ sCongruentPartitionsLeast s l n k ↔
      IsSCongruent s p ∧ p.parts.card = k ∧ l ∈ p.parts ∧ ∀ a ∈ p.parts, l ≤ a := by
  simp [sCongruentPartitionsLeast_def, and_assoc]

/-- Finset `\mathbb{C}_s^{s+1}(n, k)` of `s`-congruent partitions of `n` into `k` parts all
strictly greater than `s`. -/
@[expose] def sCongruentPartitionsGt (s n k : ℕ) : Finset (Nat.Partition n) :=
  (sCongruentPartitionsLen s n k).filter fun p ↦ ∀ a ∈ p.parts, s < a

theorem sCongruentPartitionsGt_def (s n k : ℕ) :
    sCongruentPartitionsGt s n k =
      (sCongruentPartitionsLen s n k).filter fun p ↦ ∀ a ∈ p.parts, s < a :=
  rfl

@[simp]
theorem mem_sCongruentPartitionsGt {s n k : ℕ} {p : Nat.Partition n} :
    p ∈ sCongruentPartitionsGt s n k ↔
      IsSCongruent s p ∧ p.parts.card = k ∧ ∀ a ∈ p.parts, s < a := by
  simp [sCongruentPartitionsGt_def, and_assoc]

/-- Integer-indexed count `C_s^l(n, k)` for partitions with minimum part `l`. -/
@[expose] def sCongruentCountLeastZ (s l : ℕ) (n k : ℤ) : ℕ :=
  if 0 ≤ n ∧ 0 ≤ k then (sCongruentPartitionsLeast s l n.toNat k.toNat).card else 0

theorem sCongruentCountLeastZ_def (s l : ℕ) (n k : ℤ) :
    sCongruentCountLeastZ s l n k =
      if 0 ≤ n ∧ 0 ≤ k then (sCongruentPartitionsLeast s l n.toNat k.toNat).card else 0 :=
  rfl

@[simp]
theorem sCongruentCountLeastZ_natCast (s l n k : ℕ) :
    sCongruentCountLeastZ s l n k = (sCongruentPartitionsLeast s l n k).card := by
  simp [sCongruentCountLeastZ_def]

@[simp]
theorem sCongruentCountLeastZ_eq_zero_of_neg_left {s l : ℕ} {n k : ℤ} (hn : n < 0) :
    sCongruentCountLeastZ s l n k = 0 := by
  simp [sCongruentCountLeastZ_def, not_le.mpr hn]

@[simp]
theorem sCongruentCountLeastZ_eq_zero_of_neg_right {s l : ℕ} {n k : ℤ} (hk : k < 0) :
    sCongruentCountLeastZ s l n k = 0 := by
  simp [sCongruentCountLeastZ_def, not_le.mpr hk]

/-- Integer-indexed count `C_s^{s+1}(n, k)` for partitions with all parts `> s`. -/
@[expose] def sCongruentCountGtZ (s : ℕ) (n k : ℤ) : ℕ :=
  if 0 ≤ n ∧ 0 ≤ k then (sCongruentPartitionsGt s n.toNat k.toNat).card else 0

theorem sCongruentCountGtZ_def (s : ℕ) (n k : ℤ) :
    sCongruentCountGtZ s n k =
      if 0 ≤ n ∧ 0 ≤ k then (sCongruentPartitionsGt s n.toNat k.toNat).card else 0 :=
  rfl

@[simp]
theorem sCongruentCountGtZ_natCast (s n k : ℕ) :
    sCongruentCountGtZ s n k = (sCongruentPartitionsGt s n k).card := by
  simp [sCongruentCountGtZ_def]

@[simp]
theorem sCongruentCountGtZ_eq_zero_of_neg_left {s : ℕ} {n k : ℤ} (hn : n < 0) :
    sCongruentCountGtZ s n k = 0 := by
  simp [sCongruentCountGtZ_def, not_le.mpr hn]

@[simp]
theorem sCongruentCountGtZ_eq_zero_of_neg_right {s : ℕ} {n k : ℤ} (hk : k < 0) :
    sCongruentCountGtZ s n k = 0 := by
  simp [sCongruentCountGtZ_def, not_le.mpr hk]

/-- Finset of `s`-duplicate partitions of `n` with exactly `k` parts. -/
@[expose] def sDuplicatePartitionsLen (s n k : ℕ) : Finset (Nat.Partition n) :=
  (sDuplicatePartitions s n).filter fun p ↦ p.parts.card = k

theorem sDuplicatePartitionsLen_def (s n k : ℕ) :
    sDuplicatePartitionsLen s n k = (sDuplicatePartitions s n).filter fun p ↦ p.parts.card = k :=
  rfl

@[simp]
theorem mem_sDuplicatePartitionsLen {s n k : ℕ} {p : Nat.Partition n} :
    p ∈ sDuplicatePartitionsLen s n k ↔ IsSDuplicate s p ∧ p.parts.card = k := by
  simp [sDuplicatePartitionsLen_def]

/-- Number `D_s(n, k)` of `s`-duplicate partitions of `n` into `k` parts. -/
@[expose] def sDuplicateCountLen (s n k : ℕ) : ℕ :=
  (sDuplicatePartitionsLen s n k).card

theorem sDuplicateCountLen_def (s n k : ℕ) :
    sDuplicateCountLen s n k = (sDuplicatePartitionsLen s n k).card :=
  rfl

@[simp]
theorem sDuplicateCountLen_zero_zero (s : ℕ) : sDuplicateCountLen s 0 0 = 1 := by
  rw [sDuplicateCountLen_def,
    show sDuplicatePartitionsLen s 0 0 = {default} by
      ext p; simp [Subsingleton.elim p default],
    Finset.card_singleton]

/-- Integer-indexed `D_s(n, k)`, vanishing when `n < 0` or `k < 0`. -/
@[expose] def sDuplicateCountLenZ (s : ℕ) (n k : ℤ) : ℕ :=
  if 0 ≤ n ∧ 0 ≤ k then sDuplicateCountLen s n.toNat k.toNat else 0

theorem sDuplicateCountLenZ_def (s : ℕ) (n k : ℤ) :
    sDuplicateCountLenZ s n k = if 0 ≤ n ∧ 0 ≤ k then sDuplicateCountLen s n.toNat k.toNat else 0 :=
  rfl

@[simp]
theorem sDuplicateCountLenZ_natCast (s n k : ℕ) :
    sDuplicateCountLenZ s n k = sDuplicateCountLen s n k := by
  simp [sDuplicateCountLenZ_def]

@[simp]
theorem sDuplicateCountLenZ_eq_zero_of_neg_left {s : ℕ} {n k : ℤ} (hn : n < 0) :
    sDuplicateCountLenZ s n k = 0 := by
  simp [sDuplicateCountLenZ_def, not_le.mpr hn]

@[simp]
theorem sDuplicateCountLenZ_eq_zero_of_neg_right {s : ℕ} {n k : ℤ} (hk : k < 0) :
    sDuplicateCountLenZ s n k = 0 := by
  simp [sDuplicateCountLenZ_def, not_le.mpr hk]

/-- The family `\mathbb{A}(s)` of subsets of `{1, ..., s / 2 - 1}`, representing partitions into
distinct parts strictly less than `s / 2` together with the empty partition. -/
@[expose] def smallDistinctSubsets (s : ℕ) : Finset (Finset ℕ) :=
  (Finset.Ico 1 (s / 2)).powerset

theorem smallDistinctSubsets_def (s : ℕ) :
    smallDistinctSubsets s = (Finset.Ico 1 (s / 2)).powerset :=
  rfl

theorem card_smallDistinctSubsets {s : ℕ} (_hs2 : 2 ≤ s) :
    (smallDistinctSubsets s).card = 2 ^ (s / 2 - 1) := by
  rw [smallDistinctSubsets_def, Finset.card_powerset, Nat.card_Ico]

/-- Finset of `s`-duplicate partitions of `n` with `r` total parts and `l` parts indivisible
by `s / 2` (matching the trivariate generating series `\prod (1 + z b q^n) / ...`). -/
@[expose] def sDuplicateTrivariatePartitions (s n r l : ℕ) : Finset (Nat.Partition n) :=
  (sDuplicatePartitions s n).filter fun p ↦
    p.parts.card = r ∧ (p.parts.filter fun a ↦ ¬ (s / 2) ∣ a).card = l

theorem sDuplicateTrivariatePartitions_def (s n r l : ℕ) :
    sDuplicateTrivariatePartitions s n r l = (sDuplicatePartitions s n).filter fun p ↦
      p.parts.card = r ∧ (p.parts.filter fun a ↦ ¬ (s / 2) ∣ a).card = l :=
  rfl

@[simp]
theorem mem_sDuplicateTrivariatePartitions {s n r l : ℕ} {p : Nat.Partition n} :
    p ∈ sDuplicateTrivariatePartitions s n r l ↔
      IsSDuplicate s p ∧ p.parts.card = r ∧ (p.parts.filter fun a ↦ ¬ (s / 2) ∣ a).card = l := by
  simp [sDuplicateTrivariatePartitions_def]

/-- Trivariate count `D_s(n, r, l)`. -/
@[expose] def sDuplicateTrivariateCount (s n r l : ℕ) : ℕ :=
  (sDuplicateTrivariatePartitions s n r l).card

theorem sDuplicateTrivariateCount_def (s n r l : ℕ) :
    sDuplicateTrivariateCount s n r l = (sDuplicateTrivariatePartitions s n r l).card :=
  rfl

end IntegerAndLengthRefinements

section SimultaneousAndOverpartitions

/-- A partition `p` is simultaneously `s`-congruent and `t`-distinct if it is `s`-congruent and
every part occurs strictly fewer than `t` times. -/
@[expose] def IsSCongruentTDistinct (s t : ℕ) {n : ℕ} (p : Nat.Partition n) : Prop :=
  IsSCongruent s p ∧ ∀ a ∈ p.parts, p.parts.count a < t

theorem isSCongruentTDistinct_def (s t : ℕ) {n : ℕ} (p : Nat.Partition n) :
    IsSCongruentTDistinct s t p ↔ IsSCongruent s p ∧ ∀ a ∈ p.parts, p.parts.count a < t :=
  Iff.rfl

@[simp]
theorem isSCongruentTDistinct_iff (s t : ℕ) {n : ℕ} {p : Nat.Partition n} :
    IsSCongruentTDistinct s t p ↔ IsSCongruent s p ∧ ∀ a ∈ p.parts, p.parts.count a < t :=
  Iff.rfl

/-- Decidability of `IsSCongruentTDistinct`. -/
instance instDecidableIsSCongruentTDistinct (s t : ℕ) {n : ℕ} (p : Nat.Partition n) :
    Decidable (IsSCongruentTDistinct s t p) :=
  decidable_of_iff _ (isSCongruentTDistinct_iff s t).symm

/-- Finset `\mathbb{C}_s^t(n)` of partitions simultaneously `s`-congruent and `t`-distinct. -/
@[expose] def sCongruentTDistinctPartitions (s t n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter (IsSCongruentTDistinct s t)

theorem sCongruentTDistinctPartitions_def (s t n : ℕ) :
    sCongruentTDistinctPartitions s t n = Finset.univ.filter (IsSCongruentTDistinct s t) :=
  rfl

@[simp]
theorem mem_sCongruentTDistinctPartitions {s t n : ℕ} {p : Nat.Partition n} :
    p ∈ sCongruentTDistinctPartitions s t n ↔ IsSCongruentTDistinct s t p := by
  simp [sCongruentTDistinctPartitions_def]

/-- Count `C_s^t(n)` of partitions of `n` simultaneously `s`-congruent and `t`-distinct. -/
@[expose] def sCongruentTDistinctCount (s t n : ℕ) : ℕ :=
  (sCongruentTDistinctPartitions s t n).card

theorem sCongruentTDistinctCount_def (s t n : ℕ) :
    sCongruentTDistinctCount s t n = (sCongruentTDistinctPartitions s t n).card :=
  rfl

@[simp]
theorem sCongruentTDistinctCount_zero (s t : ℕ) : sCongruentTDistinctCount s t 0 = 1 := by
  rw [sCongruentTDistinctCount_def,
    show sCongruentTDistinctPartitions s t 0 = {default} by
      ext p; simp [Subsingleton.elim p default],
    Finset.card_singleton]

/-- Residue-class predicate for `E_s^t(n)`: parts are `s`-congruent and not congruent to `0` or
`t (2r + 1)` modulo `t s` for `0 ≤ r < s / 2`. -/
@[expose] def IsESet (s t : ℕ) {n : ℕ} (p : Nat.Partition n) : Prop :=
  IsSCongruent s p ∧
    ∀ a ∈ p.parts, ¬ (t * s ∣ a) ∧ ∀ r < s / 2, ¬ (a ≡ t * (2 * r + 1) [MOD t * s])

theorem isESet_def (s t : ℕ) {n : ℕ} (p : Nat.Partition n) :
    IsESet s t p ↔ IsSCongruent s p ∧
      ∀ a ∈ p.parts, ¬ (t * s ∣ a) ∧ ∀ r < s / 2, ¬ (a ≡ t * (2 * r + 1) [MOD t * s]) :=
  Iff.rfl

@[simp]
theorem isESet_iff (s t : ℕ) {n : ℕ} {p : Nat.Partition n} :
    IsESet s t p ↔ IsSCongruent s p ∧
      ∀ a ∈ p.parts, ¬ (t * s ∣ a) ∧ ∀ r < s / 2, ¬ (a ≡ t * (2 * r + 1) [MOD t * s]) :=
  Iff.rfl

/-- Decidability of `IsESet`. -/
instance instDecidableIsESet (s t : ℕ) {n : ℕ} (p : Nat.Partition n) :
    Decidable (IsESet s t p) := by
  rw [isESet_def]
  let _ : DecidablePred fun a : ℕ ↦
      ¬ (t * s ∣ a) ∧ ∀ r ∈ Finset.range (s / 2), ¬ (a ≡ t * (2 * r + 1) [MOD t * s]) :=
    fun a ↦ inferInstance
  refine decidable_of_iff (IsSCongruent s p ∧
      ∀ a ∈ p.parts, ¬ (t * s ∣ a) ∧
        ∀ r ∈ Finset.range (s / 2), ¬ (a ≡ t * (2 * r + 1) [MOD t * s]))
    ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun a ha ↦ ⟨(h2 a ha).1, fun r hr ↦
      (h2 a ha).2 r (Finset.mem_range.mpr hr)⟩⟩,
     fun ⟨h1, h2⟩ ↦ ⟨h1, fun a ha ↦ ⟨(h2 a ha).1, fun r hr ↦
      (h2 a ha).2 r (Finset.mem_range.mp hr)⟩⟩⟩

/-- Finset `\mathbb{E}_s^t(n)` of partitions in the `E_s^t` residue class. -/
@[expose] def eSetPartitions (s t n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter (IsESet s t)

theorem eSetPartitions_def (s t n : ℕ) :
    eSetPartitions s t n = Finset.univ.filter (IsESet s t) :=
  rfl

@[simp]
theorem mem_eSetPartitions {s t n : ℕ} {p : Nat.Partition n} :
    p ∈ eSetPartitions s t n ↔ IsESet s t p := by
  simp [eSetPartitions_def]

/-- Count `E_s^t(n)` of partitions in `\mathbb{E}_s^t(n)`. -/
@[expose] def eSetCount (s t n : ℕ) : ℕ :=
  (eSetPartitions s t n).card

theorem eSetCount_def (s t n : ℕ) :
    eSetCount s t n = (eSetPartitions s t n).card :=
  rfl

@[simp]
theorem eSetCount_zero (s t : ℕ) : eSetCount s t 0 = 1 := by
  rw [eSetCount_def,
    show eSetPartitions s t 0 = {default} by
      ext p; simp [Subsingleton.elim p default],
    Finset.card_singleton]

/-- Overpartition `(p, S)` that is `s`-modular. -/
@[expose] def IsSModularOverpartition (s : ℕ) {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) :
    Prop :=
  Nat.Partition.IsOverpartition p S ∧ IsSModular s p

theorem isSModularOverpartition_def (s : ℕ) {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) :
    IsSModularOverpartition s p S ↔ Nat.Partition.IsOverpartition p S ∧ IsSModular s p :=
  Iff.rfl

@[simp]
theorem isSModularOverpartition_iff (s : ℕ) {n : ℕ} {p : Nat.Partition n} {S : Finset ℕ} :
    IsSModularOverpartition s p S ↔ Nat.Partition.IsOverpartition p S ∧ IsSModular s p :=
  Iff.rfl

/-- Decidability of `IsSModularOverpartition`. -/
instance instDecidableIsSModularOverpartition (s : ℕ) {n : ℕ}
    (p : Nat.Partition n) (S : Finset ℕ) : Decidable (IsSModularOverpartition s p S) :=
  decidable_of_iff _ (isSModularOverpartition_iff s).symm

/-- Finset of `s`-modular overpartitions of `n`. -/
@[expose] def sModularOverpartitions (s n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (Nat.Partition.overpartitions n).filter fun x ↦ IsSModular s x.1

theorem sModularOverpartitions_def (s n : ℕ) :
    sModularOverpartitions s n =
      (Nat.Partition.overpartitions n).filter fun x ↦ IsSModular s x.1 :=
  rfl

@[simp]
theorem mem_sModularOverpartitions {s n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ sModularOverpartitions s n ↔ IsSModularOverpartition s x.1 x.2 := by
  simp [sModularOverpartitions_def, Nat.Partition.mem_overpartitions]

/-- Count `\overline{M}_s(n)` of `s`-modular overpartitions of `n`. -/
@[expose] def sModularOverpartitionCount (s n : ℕ) : ℕ :=
  (sModularOverpartitions s n).card

theorem sModularOverpartitionCount_def (s n : ℕ) :
    sModularOverpartitionCount s n = (sModularOverpartitions s n).card :=
  rfl

@[simp]
theorem sModularOverpartitionCount_zero (s : ℕ) : sModularOverpartitionCount s 0 = 1 := by
  rw [sModularOverpartitionCount_def,
    show sModularOverpartitions s 0 = {(default, ∅)} by
      ext ⟨p, S⟩
      simp [Subsingleton.elim p default],
    Finset.card_singleton]

/-- Overpartition `(p, S)` that is `s`-congruent. -/
@[expose] def IsSCongruentOverpartition (s : ℕ) {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) :
    Prop :=
  Nat.Partition.IsOverpartition p S ∧ IsSCongruent s p

theorem isSCongruentOverpartition_def (s : ℕ) {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) :
    IsSCongruentOverpartition s p S ↔ Nat.Partition.IsOverpartition p S ∧ IsSCongruent s p :=
  Iff.rfl

@[simp]
theorem isSCongruentOverpartition_iff (s : ℕ) {n : ℕ} {p : Nat.Partition n} {S : Finset ℕ} :
    IsSCongruentOverpartition s p S ↔ Nat.Partition.IsOverpartition p S ∧ IsSCongruent s p :=
  Iff.rfl

/-- Decidability of `IsSCongruentOverpartition`. -/
instance instDecidableIsSCongruentOverpartition (s : ℕ) {n : ℕ}
    (p : Nat.Partition n) (S : Finset ℕ) : Decidable (IsSCongruentOverpartition s p S) :=
  decidable_of_iff _ (isSCongruentOverpartition_iff s).symm

/-- Finset of `s`-congruent overpartitions of `n`. -/
@[expose] def sCongruentOverpartitions (s n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (Nat.Partition.overpartitions n).filter fun x ↦ IsSCongruent s x.1

theorem sCongruentOverpartitions_def (s n : ℕ) :
    sCongruentOverpartitions s n =
      (Nat.Partition.overpartitions n).filter fun x ↦ IsSCongruent s x.1 :=
  rfl

@[simp]
theorem mem_sCongruentOverpartitions {s n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ sCongruentOverpartitions s n ↔ IsSCongruentOverpartition s x.1 x.2 := by
  simp [sCongruentOverpartitions_def, Nat.Partition.mem_overpartitions]

/-- Count `\overline{C}_s(n)` of `s`-congruent overpartitions of `n`. -/
@[expose] def sCongruentOverpartitionCount (s n : ℕ) : ℕ :=
  (sCongruentOverpartitions s n).card

theorem sCongruentOverpartitionCount_def (s n : ℕ) :
    sCongruentOverpartitionCount s n = (sCongruentOverpartitions s n).card :=
  rfl

@[simp]
theorem sCongruentOverpartitionCount_zero (s : ℕ) : sCongruentOverpartitionCount s 0 = 1 := by
  rw [sCongruentOverpartitionCount_def,
    show sCongruentOverpartitions s 0 = {(default, ∅)} by
      ext ⟨p, S⟩
      simp [Subsingleton.elim p default],
    Finset.card_singleton]

/-- Overpartition `(p, S)` that is `s`-duplicate. -/
@[expose] def IsSDuplicateOverpartition (s : ℕ) {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) :
    Prop :=
  Nat.Partition.IsOverpartition p S ∧ IsSDuplicate s p

theorem isSDuplicateOverpartition_def (s : ℕ) {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) :
    IsSDuplicateOverpartition s p S ↔ Nat.Partition.IsOverpartition p S ∧ IsSDuplicate s p :=
  Iff.rfl

@[simp]
theorem isSDuplicateOverpartition_iff (s : ℕ) {n : ℕ} {p : Nat.Partition n} {S : Finset ℕ} :
    IsSDuplicateOverpartition s p S ↔ Nat.Partition.IsOverpartition p S ∧ IsSDuplicate s p :=
  Iff.rfl

/-- Decidability of `IsSDuplicateOverpartition`. -/
instance instDecidableIsSDuplicateOverpartition (s : ℕ) {n : ℕ}
    (p : Nat.Partition n) (S : Finset ℕ) : Decidable (IsSDuplicateOverpartition s p S) :=
  decidable_of_iff _ (isSDuplicateOverpartition_iff s).symm

/-- Finset of `s`-duplicate overpartitions of `n`. -/
@[expose] def sDuplicateOverpartitions (s n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (Nat.Partition.overpartitions n).filter fun x ↦ IsSDuplicate s x.1

theorem sDuplicateOverpartitions_def (s n : ℕ) :
    sDuplicateOverpartitions s n =
      (Nat.Partition.overpartitions n).filter fun x ↦ IsSDuplicate s x.1 :=
  rfl

@[simp]
theorem mem_sDuplicateOverpartitions {s n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ sDuplicateOverpartitions s n ↔ IsSDuplicateOverpartition s x.1 x.2 := by
  simp [sDuplicateOverpartitions_def, Nat.Partition.mem_overpartitions]

/-- Count `\overline{D}_s(n)` of `s`-duplicate overpartitions of `n`. -/
@[expose] def sDuplicateOverpartitionCount (s n : ℕ) : ℕ :=
  (sDuplicateOverpartitions s n).card

theorem sDuplicateOverpartitionCount_def (s n : ℕ) :
    sDuplicateOverpartitionCount s n = (sDuplicateOverpartitions s n).card :=
  rfl

@[simp]
theorem sDuplicateOverpartitionCount_zero (s : ℕ) : sDuplicateOverpartitionCount s 0 = 1 := by
  rw [sDuplicateOverpartitionCount_def,
    show sDuplicateOverpartitions s 0 = {(default, ∅)} by
      ext ⟨p, S⟩
      simp [Subsingleton.elim p default],
    Finset.card_singleton]

end SimultaneousAndOverpartitions

section Witnesses

private def ofList (n : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) (hs : l.sum = n) :
    Nat.Partition n where
  parts := l
  parts_pos ha := hl _ (Multiset.mem_coe.mp ha)
  parts_sum := (Multiset.sum_coe l).trans hs

private theorem sort_coe_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 ↦ by omega)
    (Multiset.pairwise_sort _ _) h (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))

private theorem image_sort_parts_four (S : Finset (Nat.Partition 4)) :
    S.card = (S.image (fun p ↦ p.parts.sort (· ≥ ·))).card :=
  (Finset.card_image_of_injective S (Nat.Partition.sort_parts_injective (n := 4))).symm

/-- Exact evaluation `M_4(4) = 3`. -/
theorem sModularCount_four_four : sModularCount 4 4 = 3 := by
  rw [sModularCount_def, image_sort_parts_four]
  have himg : (sModularPartitions 4 4).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[4], [3, 1], [1, 1, 1, 1]} := by
    ext w
    simp only [Finset.mem_image, mem_sModularPartitions, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rcases Nat.Partition.sort_parts_four p with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exfalso
        have h2 : (2 : ℕ) ∈ p.parts := by rw [← Multiset.mem_sort (· ≥ ·), h]; simp
        have hcnt : p.parts.count 2 = 2 := by
          conv_lhs => rw [← Multiset.sort_eq p.parts (· ≥ ·), h]
          decide
        have := hp 2 h2; rw [hcnt] at this; revert this; decide
      · exfalso
        have h1 : (1 : ℕ) ∈ p.parts := by rw [← Multiset.mem_sort (· ≥ ·), h]; simp
        have hcnt : p.parts.count 1 = 2 := by
          conv_lhs => rw [← Multiset.sort_eq p.parts (· ≥ ·), h]
          decide
        have := hp 1 h1; rw [hcnt] at this; revert this; decide
      · exact Or.inr (Or.inr h)
    · rintro (rfl | rfl | rfl)
      · exact ⟨ofList 4 [4] (by decide) rfl, fun a ha ↦ by
          have : a = 4 := by simpa [ofList] using ha
          subst this; right; rfl, sort_coe_of_pairwise (by decide)⟩
      · exact ⟨ofList 4 [3, 1] (by decide) rfl, fun a ha ↦ by
          rcases (by simpa [ofList] using ha : a = 3 ∨ a = 1) with rfl | rfl <;> right <;> rfl,
          sort_coe_of_pairwise (by decide)⟩
      · exact ⟨ofList 4 [1, 1, 1, 1] (by decide) rfl, fun a ha ↦ by
          have : a = 1 := by simpa [ofList] using ha
          subst this; left
          change Multiset.count 1 (↑[1, 1, 1, 1] : Multiset ℕ) % 4 = 0; decide,
          sort_coe_of_pairwise (by decide)⟩
  rw [himg]; decide

/-- Exact evaluation `C_6(4) = 2`. -/
theorem sCongruentCount_six_four : sCongruentCount 6 4 = 2 := by
  rw [sCongruentCount_def, image_sort_parts_four]
  have himg : (sCongruentPartitions 6 4).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[3, 1], [1, 1, 1, 1]} := by
    ext w
    simp only [Finset.mem_image, mem_sCongruentPartitions, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rcases Nat.Partition.sort_parts_four p with h | h | h | h | h
      · exfalso
        have h4 : (4 : ℕ) ∈ p.parts := by rw [← Multiset.mem_sort (· ≥ ·), h]; simp
        exact hp 4 h4 2 (by decide) (by decide) rfl
      · exact Or.inl h
      · exfalso
        have h2 : (2 : ℕ) ∈ p.parts := by rw [← Multiset.mem_sort (· ≥ ·), h]; simp
        exact hp 2 h2 1 (by decide) (by decide) rfl
      · exfalso
        have h2 : (2 : ℕ) ∈ p.parts := by rw [← Multiset.mem_sort (· ≥ ·), h]; simp
        exact hp 2 h2 1 (by decide) (by decide) rfl
      · exact Or.inr h
    · rintro (rfl | rfl)
      · exact ⟨ofList 4 [3, 1] (by decide) rfl, fun a ha k hk1 hk2 ↦ by
          rcases (by simpa [ofList] using ha : a = 3 ∨ a = 1) with rfl | rfl <;> omega,
          sort_coe_of_pairwise (by decide)⟩
      · exact ⟨ofList 4 [1, 1, 1, 1] (by decide) rfl, fun a ha k hk1 hk2 ↦ by
          have : a = 1 := by simpa [ofList] using ha
          subst this; omega,
          sort_coe_of_pairwise (by decide)⟩
  rw [himg]; decide

/-- Small base-case sanity and non-vacuity witnesses (`M_4(0) = 1`, `M_4(4) = 3`,
`C_6(4) = 2`, plus genuine positive and negative partition witnesses for every core class). -/
theorem defs_nonvacuity_witness :
    sModularCount 4 0 = 1 ∧
      sModularCount 4 4 = 3 ∧
      sCongruentCount 6 4 = 2 ∧
      (∃ p : Nat.Partition 4, IsSModular 4 p) ∧
      (∃ p : Nat.Partition 4, ¬ IsSModular 4 p) ∧
      (∃ p : Nat.Partition 4, IsSCongruent 4 p) ∧
      (∃ p : Nat.Partition 4, ¬ IsSCongruent 4 p) ∧
      (∃ p : Nat.Partition 6, IsSDuplicate 6 p) ∧
      (∃ p : Nat.Partition 6, ¬ IsSDuplicate 6 p) ∧
      (∃ p : Nat.Partition 4, IsSCongruentTDistinct 4 3 p) ∧
      (∃ p : Nat.Partition 4, ¬ IsSCongruentTDistinct 4 3 p) ∧
      (∃ p : Nat.Partition 4, IsESet 4 3 p) ∧
      (∃ p : Nat.Partition 4, ¬ IsESet 4 3 p) := by
  refine ⟨sModularCount_zero 4, sModularCount_four_four, sCongruentCount_six_four,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨ofList 4 [4] (by decide) rfl, fun a ha ↦ by
      have : a = 4 := by simpa [ofList] using ha
      subst this; right; rfl⟩
  · refine ⟨ofList 4 [2, 2] (by decide) rfl, fun h ↦ ?_⟩
    have hcnt := h 2 (by simp [ofList])
    have hval : (ofList 4 [2, 2] (by decide) rfl).parts.count 2 = 2 := by
      change Multiset.count 2 (↑[2, 2] : Multiset ℕ) = 2; decide
    rw [hval] at hcnt; revert hcnt; decide
  · exact ⟨ofList 4 [4] (by decide) rfl, fun a ha k hk1 hk2 ↦ by
      have : a = 4 := by simpa [ofList] using ha
      subst this; have : k = 1 := by omega
      subst this; decide⟩
  · refine ⟨ofList 4 [2, 2] (by decide) rfl, fun h ↦ ?_⟩
    exact h 2 (by simp [ofList]) 1 le_rfl (by decide) rfl
  · exact ⟨ofList 6 [3, 3] (by decide) rfl, fun a ha _ ↦ by
      have : a = 3 := by simpa [ofList] using ha
      subst this; decide⟩
  · refine ⟨ofList 6 [2, 2, 2] (by decide) rfl, fun h ↦ ?_⟩
    have hcnt : 1 < (ofList 6 [2, 2, 2] (by decide) rfl).parts.count 2 := by
      change 1 < Multiset.count 2 (↑[2, 2, 2] : Multiset ℕ); decide
    have := h 2 (by simp [ofList]) hcnt; revert this; decide
  · exact ⟨ofList 4 [4] (by decide) rfl,
      ⟨fun a ha k hk1 hk2 ↦ by
        have : a = 4 := by simpa [ofList] using ha
        subst this; omega,
      fun a ha ↦ by
        have : a = 4 := by simpa [ofList] using ha
        subst this; change Multiset.count 4 (↑[4] : Multiset ℕ) < 3; decide⟩⟩
  · refine ⟨ofList 4 [1, 1, 1, 1] (by decide) rfl, fun ⟨_, h⟩ ↦ ?_⟩
    have := h 1 (by simp [ofList])
    have hcnt : (ofList 4 [1, 1, 1, 1] (by decide) rfl).parts.count 1 = 4 := by
      change Multiset.count 1 (↑[1, 1, 1, 1] : Multiset ℕ) = 4; decide
    omega
  · exact ⟨ofList 4 [4] (by decide) rfl,
      ⟨fun a ha k hk1 hk2 ↦ by
        have : a = 4 := by simpa [ofList] using ha
        subst this; omega,
      fun a ha ↦ by
        have : a = 4 := by simpa [ofList] using ha
        subst this
        refine ⟨by decide, fun r hr hmod ↦ ?_⟩
        have hr0 : r = 0 ∨ r = 1 := by omega
        rcases hr0 with rfl | rfl <;> revert hmod <;> decide⟩⟩
  · refine ⟨ofList 4 [3, 1] (by decide) rfl, fun ⟨_, h⟩ ↦ ?_⟩
    exact (h 3 (by simp [ofList])).2 0 (by decide) (by decide)

end Witnesses

end Papers.arxiv_2408_13589

end
