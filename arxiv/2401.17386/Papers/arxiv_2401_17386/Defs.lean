module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Gawron, Maciej Ulas, "Signs behaviour
   of sums of weighted numbers of compositions", arXiv:2401.17386v1,
   https://arxiv.org/abs/2401.17386v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.WeakComposition
public import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Restricted Compositions, Partitions, and Bivariate Generating Series

This module defines the combinatorial objects, generating series, and weighted alternating sums
underlying the study of signed weighted composition counts:

- **Restricted compositions, partitions, and cut sets**: `restrictedCompositions`,
  `restrictedCompositionsOfLength`, `restrictedPartitions`, `restrictedPartitionsOfLength`, and
  `cutSet`, together with the counting functions `compCount` ($c_A(n)$), `compLengthCount`
  ($c_A(i, n)$), `partCount` ($p_A(n)$), and `partLengthCount` ($p_A(i, n)$).
- **Generating series and polynomials**: the characteristic power series `charSeries` ($f_A(x)$),
  the ordinary generating series `compSeries` ($C_A(x)$) and `partSeries` ($P_A(x)$), the
  composition and partition polynomials `compPoly` ($f_{A,n}(t)$) and `partPoly` ($p_{A,n}(t)$),
  the bivariate generating series `compBivarSeries` ($C_A(t, x)$), and the alternating weighted
  moment sums `altMomentSum` ($S_{A,k}(n)$).
- **Functional equations and Section 1 benchmarks**: the product generating formula for
  `partSeries`, the power expansion `(charSeries R A) ^ i` and multiplicative inverse identities
  `(1 - charSeries R A) * compSeries R A = 1` and
  `(1 - PowerSeries.C Polynomial.X * charSeries R[X] A) * compBivarSeries R A = 1`, the inequality
  `partCount A n ≤ compCount A n`, the benchmark counts for $A = \{1, 2, 3\}$ at $n = 4$, and a
  counterexample and sharp repair for the strict inequality $p_A(n) < c_A(n)$.

## Main declarations

- `Combinatorics.restrictedCompositions`, `Combinatorics.restrictedCompositionsOfLength`,
  `Combinatorics.restrictedPartitions`, `Combinatorics.restrictedPartitionsOfLength`,
  `Combinatorics.cutSet`, `Combinatorics.compCount`, `Combinatorics.compLengthCount`,
  `Combinatorics.partCount`, `Combinatorics.partLengthCount`.
- `Combinatorics.charSeries`, `Combinatorics.compSeries`, `Combinatorics.partSeries`,
  `Combinatorics.compPoly`, `Combinatorics.partPoly`, `Combinatorics.compBivarSeries`,
  `Combinatorics.altMomentSum`.
- `Combinatorics.compLengthCount_succ_eq_sum`, `Combinatorics.hasProd_partSeries`,
  `Combinatorics.coeff_pow_charSeries`, `Combinatorics.one_sub_charSeries_mul_compSeries`,
  `Combinatorics.compSeries_mul_one_sub_charSeries`,
  `Combinatorics.one_sub_C_X_mul_compBivarSeries`,
  `Combinatorics.compBivarSeries_mul_one_sub_C_X`, `Combinatorics.isUnit_one_sub_charSeries`,
  `Combinatorics.isUnit_one_sub_C_X_mul_charSeries`, `Combinatorics.map_compBivarSeries`,
  `Combinatorics.invOfUnit_one_sub_charSeries`,
  `Combinatorics.invOfUnit_one_sub_C_X_mul_charSeries`, `Combinatorics.inv_one_sub_charSeries`,
  `Combinatorics.inv_one_sub_C_mul_charSeries`.
- `Combinatorics.partCount_le_compCount`, `Combinatorics.partCount_example_one_two_three_four`,
  `Combinatorics.compCount_example_one_two_three_four`,
  `Combinatorics.compCount_not_gt_partCount_counterexample`,
  `Combinatorics.partCount_lt_compCount_of_exists_ne`,
  `Combinatorics.partCount_lt_compCount_iff_exists_ne`,
  `Combinatorics.partCount_lt_compCount_of_add_mem`.

## Source correspondence

Source file: `main.tex` (`arXiv:2401.17386`),
Section 1 (lines 71–113) and Section 2 (lines 156–163):

- Lines 71–80: `Combinatorics.restrictedPartitions`, `Combinatorics.restrictedCompositions`,
  `Combinatorics.partCount`, `Combinatorics.compCount`, `Combinatorics.partCount_le_compCount`,
  `Combinatorics.partCount_example_one_two_three_four`,
  `Combinatorics.compCount_example_one_two_three_four`.
- Lines 81–90: `Combinatorics.partSeries`, `Combinatorics.hasProd_partSeries`,
  `Combinatorics.partPoly`, `Combinatorics.partLengthCount`.
- Lines 91–113: `Combinatorics.charSeries`, `Combinatorics.compSeries`,
  `Combinatorics.compBivarSeries`, `Combinatorics.compPoly`, `Combinatorics.compLengthCount`,
  `Combinatorics.altMomentSum`, `Combinatorics.one_sub_charSeries_mul_compSeries`,
  `Combinatorics.one_sub_C_X_mul_compBivarSeries`.
- Lines 156–163: `Combinatorics.altMomentSum_zero_eq_eval_neg_one`, `Combinatorics.cutSet`.
-/

public section

open scoped Finset Polynomial PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2401_17386.Combinatorics

open _root_.Combinatorics

/-! ### Restricted compositions, restricted partitions, and cut sets -/

section RestrictedEnumerations

/-- The finite set of all `A`-compositions of `n`, i.e., lists of positive integers in `A` whose
sum is `n`. -/
@[expose] noncomputable def restrictedCompositions (A : Set ℕ) (n : ℕ) : Finset (List ℕ) :=
  by classical exact (posCompositions n).filter fun K ↦ ∀ a ∈ K, a ∈ A

/-- Definitional unfolding of `Combinatorics.restrictedCompositions`. -/
theorem restrictedCompositions_def (A : Set ℕ) (n : ℕ) :
    restrictedCompositions A n =
      by classical exact (posCompositions n).filter fun K ↦ ∀ a ∈ K, a ∈ A :=
  rfl

/-- Membership characterization for `restrictedCompositions A n`: positive parts in `A` summing to
`n`. -/
@[simp, grind =]
theorem mem_restrictedCompositions_iff {A : Set ℕ} {n : ℕ} {K : List ℕ} :
    K ∈ restrictedCompositions A n ↔ (∀ k ∈ K, 1 ≤ k ∧ k ∈ A) ∧ K.sum = n := by
  classical
  rw [restrictedCompositions_def, Finset.mem_filter, mem_posCompositions_iff]
  exact ⟨fun ⟨⟨hpos, hsum⟩, hA⟩ ↦ ⟨fun k hk ↦ ⟨hpos k hk, hA k hk⟩, hsum⟩,
    fun ⟨hKA, hsum⟩ ↦ ⟨⟨fun k hk ↦ (hKA k hk).1, hsum⟩, fun k hk ↦ (hKA k hk).2⟩⟩

@[simp]
theorem restrictedCompositions_zero (A : Set ℕ) : restrictedCompositions A 0 = {[]} := by
  ext K
  simp only [mem_restrictedCompositions_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hKA, hsum⟩ ↦ ?_, fun h ↦ by simp [h]⟩
  have hlen := length_le_sum_of_forall_pos fun k hk ↦ (hKA k hk).1
  rwa [hsum, Nat.le_zero, List.length_eq_zero_iff] at hlen

/-- Every `A`-composition of `n` has length at most `n`. -/
theorem length_le_of_mem_restrictedCompositions {A : Set ℕ} {n : ℕ} {K : List ℕ}
    (hK : K ∈ restrictedCompositions A n) : K.length ≤ n := by
  classical
  exact length_le_of_mem_posCompositions ((Finset.mem_filter.mp hK).1)

/-- The finite set of all `A`-compositions of `n` having exact length `i`. -/
@[expose] noncomputable def restrictedCompositionsOfLength (A : Set ℕ) (i n : ℕ) :
    Finset (List ℕ) :=
  by classical exact (posCompositionsOfLength i n).filter fun K ↦ ∀ a ∈ K, a ∈ A

/-- Definitional unfolding of `Combinatorics.restrictedCompositionsOfLength`. -/
theorem restrictedCompositionsOfLength_def (A : Set ℕ) (i n : ℕ) :
    restrictedCompositionsOfLength A i n =
      by classical exact (posCompositionsOfLength i n).filter fun K ↦ ∀ a ∈ K, a ∈ A :=
  rfl

/-- Membership characterization for `restrictedCompositionsOfLength A i n`: length `i`, positive
parts in `A`, and sum `n`. -/
@[simp, grind =]
theorem mem_restrictedCompositionsOfLength_iff {A : Set ℕ} {i n : ℕ} {K : List ℕ} :
    K ∈ restrictedCompositionsOfLength A i n ↔
      K.length = i ∧ (∀ k ∈ K, 1 ≤ k ∧ k ∈ A) ∧ K.sum = n := by
  classical
  rw [restrictedCompositionsOfLength_def, Finset.mem_filter, mem_posCompositionsOfLength_iff]
  exact ⟨fun ⟨⟨hlen, hpos, hsum⟩, hA⟩ ↦ ⟨hlen, fun k hk ↦ ⟨hpos k hk, hA k hk⟩, hsum⟩,
    fun ⟨hlen, hKA, hsum⟩ ↦ ⟨⟨hlen, fun k hk ↦ (hKA k hk).1, hsum⟩, fun k hk ↦ (hKA k hk).2⟩⟩

@[simp]
theorem restrictedCompositionsOfLength_zero_left (A : Set ℕ) (n : ℕ) :
    restrictedCompositionsOfLength A 0 n = if n = 0 then {[]} else ∅ := by
  ext K
  split_ifs with hn
  · subst hn
    simp only [mem_restrictedCompositionsOfLength_iff, Finset.mem_singleton,
      List.length_eq_zero_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ by simp [h]⟩
  · simp only [mem_restrictedCompositionsOfLength_iff, Finset.notMem_empty, iff_false]
    rintro ⟨hlen, _, hsum⟩
    rw [List.length_eq_zero_iff.mp hlen] at hsum
    exact hn hsum.symm

/-- The `A`-compositions of `0` of length `i` are `{[]}` for `i = 0` and empty otherwise. -/
theorem restrictedCompositionsOfLength_zero_right (A : Set ℕ) (i : ℕ) :
    restrictedCompositionsOfLength A i 0 = if i = 0 then {[]} else ∅ := by
  ext K
  split_ifs with hi
  · subst hi; simp
  · simp only [mem_restrictedCompositionsOfLength_iff, Finset.notMem_empty, iff_false]
    rintro ⟨hlen, hKA, hsum⟩
    have hle := length_le_sum_of_forall_pos fun k hk ↦ (hKA k hk).1
    omega

/-- There are no `A`-compositions of `n` of length strictly greater than `n`. -/
theorem restrictedCompositionsOfLength_eq_empty_of_lt {A : Set ℕ} {i n : ℕ} (h : n < i) :
    restrictedCompositionsOfLength A i n = ∅ := by
  ext K
  simp only [mem_restrictedCompositionsOfLength_iff, Finset.notMem_empty, iff_false]
  rintro ⟨hlen, hKA, hsum⟩
  have hle := length_le_sum_of_forall_pos fun k hk ↦ (hKA k hk).1
  omega

/-- The cut set `V(n) = V ∩ {1, ..., n}` of elements of `V` in `1, ..., n`. -/
@[expose] noncomputable def cutSet (V : Set ℕ) (n : ℕ) : Finset ℕ :=
  by classical exact (Finset.Icc 1 n).filter (· ∈ V)

/-- Definitional unfolding of `Combinatorics.cutSet`. -/
theorem cutSet_def (V : Set ℕ) (n : ℕ) :
    cutSet V n = by classical exact (Finset.Icc 1 n).filter (· ∈ V) :=
  rfl

/-- Membership characterization for `cutSet V n`: elements of `V` between `1` and `n`. -/
@[simp, grind =]
theorem mem_cutSet_iff {V : Set ℕ} {n a : ℕ} :
    a ∈ cutSet V n ↔ 1 ≤ a ∧ a ≤ n ∧ a ∈ V := by
  classical
  simp [cutSet_def, and_assoc]

@[simp]
theorem cutSet_zero (V : Set ℕ) : cutSet V 0 = ∅ := by
  ext a
  simp only [mem_cutSet_iff, Finset.notMem_empty, iff_false]
  omega

/-- The finite set of all `A`-partitions of `n`, i.e., partitions of `n` whose parts all lie in
`A`. -/
@[expose] noncomputable def restrictedPartitions (A : Set ℕ) (n : ℕ) : Finset (Nat.Partition n) :=
  by classical exact Nat.Partition.restricted n (· ∈ A)

/-- Definitional unfolding of `Combinatorics.restrictedPartitions`. -/
theorem restrictedPartitions_def (A : Set ℕ) (n : ℕ) :
    restrictedPartitions A n = by classical exact Nat.Partition.restricted n (· ∈ A) :=
  rfl

/-- Membership characterization for `restrictedPartitions A n`: every part belongs to `A`. -/
@[simp, grind =]
theorem mem_restrictedPartitions_iff {A : Set ℕ} {n : ℕ} {p : Nat.Partition n} :
    p ∈ restrictedPartitions A n ↔ ∀ i ∈ p.parts, i ∈ A := by
  classical
  rw [restrictedPartitions_def, Nat.Partition.restricted, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ p, h⟩⟩

/-- The finite set of all `A`-partitions of `n` having exact length `i` (number of parts). -/
@[expose] noncomputable def restrictedPartitionsOfLength (A : Set ℕ) (i n : ℕ) :
    Finset (Nat.Partition n) :=
  (restrictedPartitions A n).filter fun p ↦ Multiset.card p.parts = i

/-- Definitional unfolding of `Combinatorics.restrictedPartitionsOfLength`. -/
theorem restrictedPartitionsOfLength_def (A : Set ℕ) (i n : ℕ) :
    restrictedPartitionsOfLength A i n =
      (restrictedPartitions A n).filter fun p ↦ Multiset.card p.parts = i :=
  rfl

/-- Membership characterization for `restrictedPartitionsOfLength A i n`: parts in `A` and
exact part count `i`. -/
@[simp, grind =]
theorem mem_restrictedPartitionsOfLength_iff {A : Set ℕ} {i n : ℕ} {p : Nat.Partition n} :
    p ∈ restrictedPartitionsOfLength A i n ↔
      (∀ j ∈ p.parts, j ∈ A) ∧ Multiset.card p.parts = i := by
  rw [restrictedPartitionsOfLength_def, Finset.mem_filter, mem_restrictedPartitions_iff]

/-- The number `c_A(n)` of `A`-compositions of `n`. -/
@[expose] noncomputable def compCount (A : Set ℕ) (n : ℕ) : ℕ :=
  (restrictedCompositions A n).card

/-- Definitional unfolding of `Combinatorics.compCount`. -/
theorem compCount_def (A : Set ℕ) (n : ℕ) :
    compCount A n = (restrictedCompositions A n).card :=
  rfl

@[simp]
theorem compCount_zero (A : Set ℕ) : compCount A 0 = 1 := by
  rw [compCount_def, restrictedCompositions_zero, Finset.card_singleton]

/-- The number `c_A(i, n)` of `A`-compositions of `n` having exact length `i`. -/
@[expose] noncomputable def compLengthCount (A : Set ℕ) (i n : ℕ) : ℕ :=
  (restrictedCompositionsOfLength A i n).card

/-- Definitional unfolding of `Combinatorics.compLengthCount`. -/
theorem compLengthCount_def (A : Set ℕ) (i n : ℕ) :
    compLengthCount A i n = (restrictedCompositionsOfLength A i n).card :=
  rfl

@[simp]
theorem compLengthCount_zero_left (A : Set ℕ) (n : ℕ) :
    compLengthCount A 0 n = if n = 0 then 1 else 0 := by
  rw [compLengthCount_def, restrictedCompositionsOfLength_zero_left]
  split_ifs <;> simp

/-- `c_A(i, 0)` equals `1` if `i = 0` and `0` otherwise. -/
theorem compLengthCount_zero_right (A : Set ℕ) (i : ℕ) :
    compLengthCount A i 0 = if i = 0 then 1 else 0 := by
  rw [compLengthCount_def, restrictedCompositionsOfLength_zero_right]
  split_ifs <;> simp

/-- For `n < i`, there are no `A`-compositions of `n` of length `i`. -/
theorem compLengthCount_eq_zero_of_lt {A : Set ℕ} {i n : ℕ} (h : n < i) :
    compLengthCount A i n = 0 := by
  rw [compLengthCount_def, restrictedCompositionsOfLength_eq_empty_of_lt h, Finset.card_empty]

/-- Stratification of `compCount A n` by composition length `i ∈ {0, ..., n}`. -/
theorem sum_compLengthCount_eq_compCount (A : Set ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), compLengthCount A i n = compCount A n := by
  have hpart : restrictedCompositions A n =
      (Finset.range (n + 1)).biUnion fun i ↦ restrictedCompositionsOfLength A i n := by
    ext K
    simp only [Finset.mem_biUnion, Finset.mem_range, mem_restrictedCompositionsOfLength_iff]
    refine ⟨fun hK ↦ ?_, fun ⟨_, _, _, hKA, hsum⟩ ↦ mem_restrictedCompositions_iff.mpr ⟨hKA, hsum⟩⟩
    have hlen : K.length ≤ n := length_le_of_mem_restrictedCompositions hK
    rcases mem_restrictedCompositions_iff.mp hK with ⟨hKA, hsum⟩
    exact ⟨K.length, by omega, rfl, hKA, hsum⟩
  rw [compCount_def, hpart, Finset.sum_congr rfl (fun i _ ↦ compLengthCount_def A i n),
    Finset.card_biUnion]
  intro i₁ _ i₂ _ hne
  refine Finset.disjoint_left.mpr fun K h₁ h₂ ↦ ?_
  rw [mem_restrictedCompositionsOfLength_iff] at h₁ h₂
  exact hne (h₁.1.symm.trans h₂.1)

private theorem restrictedCompositionsOfLength_succ_eq_biUnion (A : Set ℕ) (i : ℕ) {n : ℕ}
    (hn : 1 ≤ n) :
    restrictedCompositionsOfLength A (i + 1) n =
      (cutSet A n).biUnion fun a ↦
        (restrictedCompositionsOfLength A i (n - a)).image (List.cons a) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  ext K
  simp only [mem_restrictedCompositionsOfLength_iff, Finset.mem_biUnion, mem_cutSet_iff,
    Finset.mem_image]
  constructor
  · rintro ⟨hlen, hKA, hsum⟩
    rcases K with _ | ⟨a, L⟩
    · simp at hlen
    · simp only [List.length_cons, Nat.succ.injEq, List.sum_cons] at hlen hsum
      have ha : 1 ≤ a ∧ a ∈ A := hKA a (by simp)
      refine ⟨a, ⟨ha.1, by omega, ha.2⟩, L,
        ⟨hlen, fun k hk ↦ hKA k (by simp [hk]), by omega⟩, rfl⟩
  · rintro ⟨a, ⟨ha1, han, haA⟩, L, ⟨hLlen, hLKA, hLsum⟩, rfl⟩
    refine ⟨by simp [hLlen], fun k hk ↦ ?_, by simp only [List.sum_cons, hLsum]; omega⟩
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨ha1, haA⟩
    · exact hLKA k hk

/-- Head-splitting recurrence for `compLengthCount`: for `1 ≤ n`,
`c_A(i + 1, n) = ∑_{a ∈ A(n)} c_A(i, n - a)`. -/
theorem compLengthCount_succ_eq_sum (A : Set ℕ) (i : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    compLengthCount A (i + 1) n =
      ∑ a ∈ cutSet A n, compLengthCount A i (n - a) := by
  rw [compLengthCount_def, restrictedCompositionsOfLength_succ_eq_biUnion A i hn,
    Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2), compLengthCount_def]
  · intro a₁ _ a₂ _ hne
    refine Finset.disjoint_left.mpr fun K h₁ h₂ ↦ ?_
    rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨_, _, h⟩
    exact hne (List.cons.inj h).1.symm

/-- The number `p_A(n)` of `A`-partitions of `n`. -/
@[expose] noncomputable def partCount (A : Set ℕ) (n : ℕ) : ℕ :=
  (restrictedPartitions A n).card

/-- Definitional unfolding of `Combinatorics.partCount`. -/
theorem partCount_def (A : Set ℕ) (n : ℕ) :
    partCount A n = (restrictedPartitions A n).card :=
  rfl

@[simp]
theorem partCount_zero (A : Set ℕ) : partCount A 0 = 1 := by
  rw [partCount_def, Finset.card_eq_one]
  refine ⟨default, ?_⟩
  ext p
  simp only [mem_restrictedPartitions_iff, Finset.mem_singleton, Subsingleton.elim p default,
    iff_true]
  intro i hi
  simp at hi

/-- The number `p_A(i, n)` of `A`-partitions of `n` having exact length `i`. -/
@[expose] noncomputable def partLengthCount (A : Set ℕ) (i n : ℕ) : ℕ :=
  (restrictedPartitionsOfLength A i n).card

/-- Definitional unfolding of `Combinatorics.partLengthCount`. -/
theorem partLengthCount_def (A : Set ℕ) (i n : ℕ) :
    partLengthCount A i n = (restrictedPartitionsOfLength A i n).card :=
  rfl

private theorem card_parts_le_of_partition {n : ℕ} (p : Nat.Partition n) :
    Multiset.card p.parts ≤ n := by
  rcases Nat.Partition.ofComposition_surj p with ⟨c, rfl⟩
  simp

/-- For `n < i`, there are no `A`-partitions of `n` with `i` parts. -/
theorem partLengthCount_eq_zero_of_lt {A : Set ℕ} {i n : ℕ} (h : n < i) :
    partLengthCount A i n = 0 := by
  rw [partLengthCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_restrictedPartitionsOfLength_iff] at hp
  have hle := card_parts_le_of_partition p
  omega

/-- Stratification of `partCount A n` by partition length `i ∈ {0, ..., n}`. -/
theorem sum_partLengthCount_eq_partCount (A : Set ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), partLengthCount A i n = partCount A n := by
  have hpart : restrictedPartitions A n =
      (Finset.range (n + 1)).biUnion fun i ↦ restrictedPartitionsOfLength A i n := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_range, mem_restrictedPartitionsOfLength_iff,
      mem_restrictedPartitions_iff]
    refine ⟨fun hp ↦ ?_, fun ⟨_, _, hA, _⟩ ↦ hA⟩
    exact ⟨Multiset.card p.parts, Nat.lt_succ_of_le (card_parts_le_of_partition p), hp, rfl⟩
  rw [partCount_def, hpart, Finset.sum_congr rfl (fun i _ ↦ partLengthCount_def A i n),
    Finset.card_biUnion]
  intro i₁ _ i₂ _ hne
  refine Finset.disjoint_left.mpr fun p h₁ h₂ ↦ ?_
  rw [mem_restrictedPartitionsOfLength_iff] at h₁ h₂
  exact hne (h₁.2.symm.trans h₂.2)

end RestrictedEnumerations

/-! ### Generating series, composition and partition polynomials, and alternating moments -/

section GeneratingSeries

section Semiring

/-- The characteristic ordinary generating series `f_A(x) = ∑_{a ∈ A ∩ ℕ₊} x^a` in `R⟦X⟧`. -/
@[expose] noncomputable def charSeries (R : Type*) [Semiring R] (A : Set ℕ) : R⟦X⟧ :=
  by classical exact PowerSeries.mk fun n ↦ if 1 ≤ n ∧ n ∈ A then 1 else 0

/-- Definitional unfolding of `Combinatorics.charSeries`. -/
theorem charSeries_def (R : Type*) [Semiring R] (A : Set ℕ) :
    charSeries R A = by classical exact PowerSeries.mk fun n ↦ if 1 ≤ n ∧ n ∈ A then 1 else 0 :=
  rfl

/-- Coefficient of `x^n` in `charSeries R A`. -/
@[simp, grind =]
theorem coeff_charSeries {R : Type*} [Semiring R] (A : Set ℕ) (n : ℕ) :
    PowerSeries.coeff n (charSeries R A) =
      by classical exact if 1 ≤ n ∧ n ∈ A then 1 else 0 := by
  classical
  rw [charSeries_def, PowerSeries.coeff_mk]

@[simp]
theorem constantCoeff_charSeries {R : Type*} [Semiring R] (A : Set ℕ) :
    PowerSeries.constantCoeff (charSeries R A) = 0 := by
  classical
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_charSeries]
  simp

/-- When every element of `A` is at least `1`, the `n`-th coefficient of `charSeries R A` reduces
to the indicator of `n ∈ A`. -/
theorem coeff_charSeries_of_subset_pos {R : Type*} [Semiring R] {A : Set ℕ}
    (hA : ∀ a ∈ A, 1 ≤ a) (n : ℕ) :
    PowerSeries.coeff n (charSeries R A) = by classical exact if n ∈ A then 1 else 0 := by
  classical
  rw [coeff_charSeries]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.2 h2
  · exact absurd ⟨hA n h2, h2⟩ h1
  · rfl

@[simp]
theorem map_charSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (A : Set ℕ) :
    PowerSeries.map f (charSeries R A) = charSeries S A := by
  classical
  ext n
  rw [PowerSeries.coeff_map, coeff_charSeries, coeff_charSeries]
  split_ifs <;> simp

/-- The ordinary generating series `C_A(x) = ∑_{n=0}^∞ c_A(n) x^n` of `A`-compositions in
`R⟦X⟧`. -/
@[expose] noncomputable def compSeries (R : Type*) [Semiring R] (A : Set ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (compCount A n : R)

/-- Definitional unfolding of `Combinatorics.compSeries`. -/
theorem compSeries_def (R : Type*) [Semiring R] (A : Set ℕ) :
    compSeries R A = PowerSeries.mk fun n ↦ (compCount A n : R) :=
  rfl

/-- Coefficient of `x^n` in `compSeries R A`. -/
@[simp, grind =]
theorem coeff_compSeries {R : Type*} [Semiring R] (A : Set ℕ) (n : ℕ) :
    PowerSeries.coeff n (compSeries R A) = (compCount A n : R) := by
  rw [compSeries_def, PowerSeries.coeff_mk]

@[simp]
theorem constantCoeff_compSeries {R : Type*} [Semiring R] (A : Set ℕ) :
    PowerSeries.constantCoeff (compSeries R A) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_compSeries, compCount_zero,
    Nat.cast_one]

@[simp]
theorem map_compSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (A : Set ℕ) :
    PowerSeries.map f (compSeries R A) = compSeries S A := by
  ext n
  simp

/-- The ordinary generating series `P_A(x) = ∑_{n=0}^∞ p_A(n) x^n` of `A`-partitions in `R⟦X⟧`. -/
@[expose] noncomputable def partSeries (R : Type*) [Semiring R] (A : Set ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (partCount A n : R)

/-- Definitional unfolding of `Combinatorics.partSeries`. -/
theorem partSeries_def (R : Type*) [Semiring R] (A : Set ℕ) :
    partSeries R A = PowerSeries.mk fun n ↦ (partCount A n : R) :=
  rfl

/-- Coefficient of `x^n` in `partSeries R A`. -/
@[simp, grind =]
theorem coeff_partSeries {R : Type*} [Semiring R] (A : Set ℕ) (n : ℕ) :
    PowerSeries.coeff n (partSeries R A) = (partCount A n : R) := by
  rw [partSeries_def, PowerSeries.coeff_mk]

@[simp]
theorem constantCoeff_partSeries {R : Type*} [Semiring R] (A : Set ℕ) :
    PowerSeries.constantCoeff (partSeries R A) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_partSeries, partCount_zero,
    Nat.cast_one]

@[simp]
theorem map_partSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (A : Set ℕ) :
    PowerSeries.map f (partSeries R A) = partSeries S A := by
  ext n
  simp

/-- The `n`-th `A`-composition polynomial `f_{A,n}(t) = ∑_{i=0}^n c_A(i, n) t^i` in `R[X]`. -/
@[expose] noncomputable def compPoly (R : Type*) [Semiring R] (A : Set ℕ) (n : ℕ) : R[X] :=
  ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (compLengthCount A i n : R)

/-- Definitional unfolding of `Combinatorics.compPoly`. -/
theorem compPoly_def (R : Type*) [Semiring R] (A : Set ℕ) (n : ℕ) :
    compPoly R A n =
      ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (compLengthCount A i n : R) :=
  rfl

/-- The `i`-th coefficient of `compPoly R A n` is `(compLengthCount A i n : R)` for every `i`. -/
@[simp, grind =]
theorem coeff_compPoly {R : Type*} [Semiring R] (A : Set ℕ) (n i : ℕ) :
    (compPoly R A n).coeff i = (compLengthCount A i n : R) := by
  rw [compPoly_def, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  by_cases hi : i ≤ n
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj.symm]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hmem
  · have hlt : n < i := Nat.lt_of_not_ge hi
    rw [compLengthCount_eq_zero_of_lt hlt, Nat.cast_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    simp [show i ≠ j by omega]

/-- The degree of `compPoly R A n` is at most `n`. -/
theorem natDegree_compPoly_le (R : Type*) [Semiring R] (A : Set ℕ) (n : ℕ) :
    (compPoly R A n).natDegree ≤ n :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
    rw [coeff_compPoly, compLengthCount_eq_zero_of_lt hi, Nat.cast_zero]

@[simp]
theorem compPoly_zero {R : Type*} [Semiring R] (A : Set ℕ) : compPoly R A 0 = 1 := by
  ext i
  cases i with
  | zero => simp [compLengthCount_zero_right]
  | succ k =>
    rw [coeff_compPoly, compLengthCount_zero_right, ite_eq_right (Nat.succ_ne_zero k),
      Nat.cast_zero, Polynomial.coeff_one, ite_eq_right (Nat.succ_ne_zero k)]

/-- Evaluating `compPoly R A n` at `1` yields `compCount A n`. -/
theorem compPoly_eval_one (R : Type*) [Semiring R] (A : Set ℕ) (n : ℕ) :
    (compPoly R A n).eval 1 = (compCount A n : R) := by
  rw [compPoly_def, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial, one_pow, mul_one]
  rw [← Nat.cast_sum, sum_compLengthCount_eq_compCount]

/-- The `n`-th `A`-partition polynomial `p_{A,n}(t) = ∑_{i=0}^n p_A(i, n) t^i` in `R[X]`. -/
@[expose] noncomputable def partPoly (R : Type*) [Semiring R] (A : Set ℕ) (n : ℕ) : R[X] :=
  ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (partLengthCount A i n : R)

/-- Definitional unfolding of `Combinatorics.partPoly`. -/
theorem partPoly_def (R : Type*) [Semiring R] (A : Set ℕ) (n : ℕ) :
    partPoly R A n =
      ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (partLengthCount A i n : R) :=
  rfl

/-- The `i`-th coefficient of `partPoly R A n` is `(partLengthCount A i n : R)` for every `i`. -/
@[simp, grind =]
theorem coeff_partPoly {R : Type*} [Semiring R] (A : Set ℕ) (n i : ℕ) :
    (partPoly R A n).coeff i = (partLengthCount A i n : R) := by
  rw [partPoly_def, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  by_cases hi : i ≤ n
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj.symm]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hmem
  · have hlt : n < i := Nat.lt_of_not_ge hi
    rw [partLengthCount_eq_zero_of_lt hlt, Nat.cast_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    simp [show i ≠ j by omega]

/-- The degree of `partPoly R A n` is at most `n`. -/
theorem natDegree_partPoly_le (R : Type*) [Semiring R] (A : Set ℕ) (n : ℕ) :
    (partPoly R A n).natDegree ≤ n :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
    rw [coeff_partPoly, partLengthCount_eq_zero_of_lt hi, Nat.cast_zero]

@[simp]
theorem partPoly_zero {R : Type*} [Semiring R] (A : Set ℕ) : partPoly R A 0 = 1 := by
  ext i
  cases i with
  | zero =>
    have hcard : partLengthCount A 0 0 = 1 := by
      rw [partLengthCount_def, restrictedPartitionsOfLength_def, Finset.card_eq_one]
      refine ⟨default, ?_⟩
      ext p
      simp only [Finset.mem_filter, mem_restrictedPartitions_iff, Finset.mem_singleton,
        Subsingleton.elim p default, iff_true]
      exact ⟨fun j hj ↦ by simp at hj, by simp⟩
    rw [coeff_partPoly, hcard, Nat.cast_one, AddMonoidAlgebra.coeff_one_zero]
  | succ k =>
    rw [coeff_partPoly, partLengthCount_eq_zero_of_lt (Nat.succ_pos k), Nat.cast_zero,
      Polynomial.coeff_one, ite_eq_right (Nat.succ_ne_zero k)]

/-- Evaluating `partPoly R A n` at `1` yields `partCount A n`. -/
theorem partPoly_eval_one (R : Type*) [Semiring R] (A : Set ℕ) (n : ℕ) :
    (partPoly R A n).eval 1 = (partCount A n : R) := by
  rw [partPoly_def, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial, one_pow, mul_one]
  rw [← Nat.cast_sum, sum_partLengthCount_eq_partCount]

/-- The bivariate generating series `C_A(t, x) = ∑_{n=0}^∞ f_{A,n}(t) x^n` in `R[X]⟦X⟧`. -/
@[expose] noncomputable def compBivarSeries (R : Type*) [Semiring R] (A : Set ℕ) : R[X]⟦X⟧ :=
  PowerSeries.mk fun n ↦ compPoly R A n

/-- Definitional unfolding of `Combinatorics.compBivarSeries`. -/
theorem compBivarSeries_def (R : Type*) [Semiring R] (A : Set ℕ) :
    compBivarSeries R A = PowerSeries.mk fun n ↦ compPoly R A n :=
  rfl

/-- Coefficient of `x^n` in `compBivarSeries R A`. -/
@[simp, grind =]
theorem coeff_compBivarSeries {R : Type*} [Semiring R] (A : Set ℕ) (n : ℕ) :
    PowerSeries.coeff n (compBivarSeries R A) = compPoly R A n := by
  rw [compBivarSeries_def, PowerSeries.coeff_mk]

@[simp]
theorem constantCoeff_compBivarSeries {R : Type*} [Semiring R] (A : Set ℕ) :
    PowerSeries.constantCoeff (compBivarSeries R A) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_compBivarSeries, compPoly_zero]

/-- The `n`-th coefficient of `(charSeries R A) ^ i` is `(compLengthCount A i n : R)`. -/
theorem coeff_pow_charSeries (R : Type*) [Semiring R] (A : Set ℕ) (i n : ℕ) :
    PowerSeries.coeff n ((charSeries R A) ^ i) = (compLengthCount A i n : R) := by
  classical
  rw [coeff_pow_powerSeries_eq_sum_posCompositionsOfLength (constantCoeff_charSeries A) i n]
  have hterm :
      (∑ K ∈ posCompositionsOfLength i n,
          (K.map fun k ↦ PowerSeries.coeff k (charSeries R A)).prod) =
        ∑ K ∈ posCompositionsOfLength i n,
          if (∀ a ∈ K, a ∈ A) then (1 : R) else 0 := by
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    have hpos : ∀ k ∈ K, 1 ≤ k := (mem_posCompositionsOfLength_iff.mp hK).2.1
    split_ifs with hKA
    · refine List.prod_eq_one fun x hx ↦ ?_
      rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
      rw [coeff_charSeries, ite_eq_left ⟨hpos k hk, hKA k hk⟩]
    · push Not at hKA
      rcases hKA with ⟨k, hk, hkA⟩
      refine List.prod_eq_zero (List.mem_map.mpr ⟨k, hk, ?_⟩)
      rw [coeff_charSeries, ite_eq_right fun h ↦ hkA h.2]
  rw [hterm, compLengthCount_def, restrictedCompositionsOfLength_def, Finset.card_filter,
    Nat.cast_sum]
  exact Finset.sum_congr rfl fun K _ ↦ by split_ifs <;> simp

private theorem compCount_eq_sum_cutSet (A : Set ℕ) {n : ℕ} (hn : 1 ≤ n) :
    compCount A n = ∑ a ∈ cutSet A n, compCount A (n - a) := by
  rw [← sum_compLengthCount_eq_compCount, Finset.sum_range_succ',
    compLengthCount_zero_left, ite_eq_right (by omega), add_zero]
  have hstep :
      (∑ i ∈ Finset.range n, compLengthCount A (i + 1) n) =
        ∑ i ∈ Finset.range n, ∑ a ∈ cutSet A n, compLengthCount A i (n - a) :=
    Finset.sum_congr rfl fun i _ ↦ compLengthCount_succ_eq_sum A i hn
  rw [hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha1 : 1 ≤ a := (mem_cutSet_iff.mp ha).1
  rw [← sum_compLengthCount_eq_compCount A (n - a)]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega : n - a + 1 ≤ n)) fun i _ hi ↦ ?_
  simp only [Finset.mem_range, not_lt] at hi
  exact compLengthCount_eq_zero_of_lt (by omega)

private theorem sum_range_succ_charSeries {M : Type*} [AddCommMonoid M] (A : Set ℕ) (m : ℕ)
    (f : ℕ → M) :
    (∑ k ∈ Finset.range (m + 2), by
        classical exact if 1 ≤ k ∧ k ∈ A then f (m + 1 - k) else 0) =
      ∑ a ∈ cutSet A (m + 1), f (m + 1 - a) := by
  classical
  rw [Finset.sum_range_succ', ite_eq_right (by omega), add_zero, cutSet_def, Finset.sum_filter]
  refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro _ _ _ _ h
    omega
  · intro a ha
    rw [Finset.mem_Icc] at ha
    exact ⟨a - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _
    simp only [Nat.succ_le_succ_iff, Nat.zero_le, true_and]

private theorem charSeries_mul_compSeries_add_one (R : Type*) [Semiring R] (A : Set ℕ) :
    1 + charSeries R A * compSeries R A = compSeries R A := by
  classical
  ext n
  rw [map_add, PowerSeries.coeff_one, coeff_compSeries]
  cases n with
  | zero =>
    rw [ite_eq_left rfl, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      constantCoeff_charSeries, zero_mul, add_zero, compCount_zero, Nat.cast_one]
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m), zero_add, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i (charSeries R A) * PowerSeries.coeff j (compSeries R A)),
      compCount_eq_sum_cutSet A (Nat.succ_pos m), Nat.cast_sum]
    simp only [coeff_charSeries, coeff_compSeries, ite_mul, one_mul, zero_mul]
    exact sum_range_succ_charSeries A m (fun t ↦ (compCount A t : R))

private theorem compSeries_mul_charSeries_add_one (R : Type*) [Semiring R] (A : Set ℕ) :
    1 + compSeries R A * charSeries R A = compSeries R A := by
  classical
  have hcomm : compSeries R A * charSeries R A = charSeries R A * compSeries R A := by
    ext n
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap
      (f := fun p : ℕ × ℕ ↦
        PowerSeries.coeff p.1 (compSeries R A) * PowerSeries.coeff p.2 (charSeries R A))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Prod.fst_swap, Prod.snd_swap, coeff_charSeries, coeff_compSeries]
    split_ifs <;> simp
  rw [hcomm, charSeries_mul_compSeries_add_one]

private theorem compPoly_eq_X_mul_sum (R : Type*) [Semiring R] (A : Set ℕ) {n : ℕ} (hn : 1 ≤ n) :
    compPoly R A n = Polynomial.X * ∑ a ∈ cutSet A n, compPoly R A (n - a) := by
  ext i
  cases i with
  | zero =>
    rw [coeff_compPoly, compLengthCount_zero_left, ite_eq_right (by omega), Nat.cast_zero,
      Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul]
  | succ j =>
    rw [coeff_compPoly, compLengthCount_succ_eq_sum A j hn, Nat.cast_sum,
      Polynomial.coeff_X_mul, ← Polynomial.lcoeff_apply, map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ (coeff_compPoly A (n - a) j).symm

private theorem C_X_mul_charSeries_mul_compBivarSeries_add_one (R : Type*) [Semiring R]
    (A : Set ℕ) :
    1 + PowerSeries.C Polynomial.X * charSeries R[X] A * compBivarSeries R A =
      compBivarSeries R A := by
  classical
  refine PowerSeries.ext fun n ↦ ?_
  rw [map_add, PowerSeries.coeff_one, coeff_compBivarSeries]
  cases n with
  | zero =>
    rw [ite_eq_left rfl, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_mul,
      constantCoeff_charSeries, mul_zero, zero_mul, add_zero, compPoly_zero]
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m), zero_add, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i (charSeries R[X] A) *
          PowerSeries.coeff j (compBivarSeries R A)),
      compPoly_eq_X_mul_sum R A (Nat.succ_pos m)]
    congr 1
    simp only [coeff_charSeries, coeff_compBivarSeries, ite_mul, one_mul, zero_mul]
    exact sum_range_succ_charSeries A m (fun t ↦ compPoly R A t)

private theorem compBivarSeries_mul_C_X_mul_charSeries_add_one (R : Type*) [Semiring R]
    (A : Set ℕ) :
    1 + compBivarSeries R A * (PowerSeries.C Polynomial.X * charSeries R[X] A) =
      compBivarSeries R A := by
  classical
  have hcomm :
      compBivarSeries R A * (PowerSeries.C Polynomial.X * charSeries R[X] A) =
        PowerSeries.C Polynomial.X * charSeries R[X] A * compBivarSeries R A := by
    refine PowerSeries.ext fun n ↦ ?_
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap
      (f := fun p : ℕ × ℕ ↦
        PowerSeries.coeff p.1 (compBivarSeries R A) *
          PowerSeries.coeff p.2 (PowerSeries.C Polynomial.X * charSeries R[X] A))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Prod.fst_swap, Prod.snd_swap, PowerSeries.coeff_C_mul, coeff_charSeries,
      coeff_compBivarSeries]
    split_ifs with h
    · rw [mul_one, Polynomial.X_mul]
    · simp
  rw [hcomm, C_X_mul_charSeries_mul_compBivarSeries_add_one]

/-- The weighted alternating moment sum `S_{A,k}(n) = ∑_{i=0}^n (-1)^i i^k c_A(i, n)`. -/
@[expose] noncomputable def altMomentSum (A : Set ℕ) (k n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (i : ℤ) ^ k * (compLengthCount A i n : ℤ)

/-- Definitional unfolding of `Combinatorics.altMomentSum`. -/
theorem altMomentSum_def (A : Set ℕ) (k n : ℕ) :
    altMomentSum A k n =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (i : ℤ) ^ k * (compLengthCount A i n : ℤ) :=
  rfl

@[simp]
theorem altMomentSum_zero_right (A : Set ℕ) (k : ℕ) :
    altMomentSum A k 0 = if k = 0 then 1 else 0 := by
  rw [altMomentSum_def, Finset.range_one, Finset.sum_singleton, compLengthCount_zero_left,
    ite_eq_left rfl]
  by_cases hk : k = 0
  · subst hk; simp
  · rw [ite_eq_right hk, Nat.cast_zero, zero_pow hk, mul_zero, zero_mul]

end Semiring

section CommSemiring

/-- Infinite product formula for `partSeries R A`:
`P_A(x) = ∏_{a ∈ A} (1 - x^a)^{-1}` in `R⟦X⟧`. -/
theorem hasProd_partSeries (R : Type*) [CommSemiring R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalSemiring R] (A : Set ℕ) :
    HasProd
      (fun i : ℕ ↦ by
        classical exact
          if i + 1 ∈ A then ∑' j : ℕ, (PowerSeries.X ^ ((i + 1) * j) : R⟦X⟧) else 1)
      (partSeries R A) := by
  classical
  convert Nat.Partition.hasProd_powerSeriesMk_card_restricted R (· ∈ A) using 2
  ext n
  rw [coeff_partSeries, PowerSeries.coeff_mk, partCount_def, restrictedPartitions_def]

/-- Parameter specialization `t ↦ a` on `compBivarSeries R A` evaluates each coefficient
polynomial `compPoly R A n` at `a`. -/
theorem map_compBivarSeries (R : Type*) [CommSemiring R] (A : Set ℕ) (a : R) :
    PowerSeries.map (Polynomial.evalRingHom a) (compBivarSeries R A) =
      PowerSeries.mk fun n ↦ (compPoly R A n).eval a := by
  ext n
  rw [PowerSeries.coeff_map, coeff_compBivarSeries, PowerSeries.coeff_mk,
    Polynomial.coe_evalRingHom]

/-- Specializing `t = 1` in `compBivarSeries R A` recovers `compSeries R A`. -/
theorem map_evalRingHom_one_compBivarSeries (R : Type*) [CommSemiring R] (A : Set ℕ) :
    PowerSeries.map (Polynomial.evalRingHom (1 : R)) (compBivarSeries R A) = compSeries R A := by
  ext n
  rw [map_compBivarSeries, PowerSeries.coeff_mk, compPoly_eval_one, coeff_compSeries]

end CommSemiring

section Ring

/-- Evaluating `compPoly R A n` at `-1` yields the `k = 0` alternating moment sum
`altMomentSum A 0 n` coerced to `R`. -/
@[simp]
theorem altMomentSum_zero_eq_eval_neg_one {R : Type*} [Ring R] (A : Set ℕ) (n : ℕ) :
    (altMomentSum A 0 n : R) = (compPoly R A n).eval (-1) := by
  rw [altMomentSum_def, compPoly_def, Polynomial.eval_finsetSum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_monomial, pow_zero, mul_one, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast]
  exact (Nat.cast_comm (compLengthCount A i n) ((-1 : R) ^ i)).symm

/-- Evaluating `compPoly ℤ A n` at `-1` yields `altMomentSum A 0 n`. -/
theorem compPoly_eval_neg_one (A : Set ℕ) (n : ℕ) :
    (compPoly ℤ A n).eval (-1) = altMomentSum A 0 n :=
  (altMomentSum_zero_eq_eval_neg_one A n).symm

/-- General ring version of `compPoly_eval_neg_one`. -/
theorem compPoly_eval_neg_one_cast (R : Type*) [Ring R] (A : Set ℕ) (n : ℕ) :
    (compPoly R A n).eval (-1) = (altMomentSum A 0 n : R) :=
  (altMomentSum_zero_eq_eval_neg_one A n).symm

/-- Functional equation `(1 - f_A(x)) * C_A(x) = 1` in `R⟦X⟧`. -/
theorem one_sub_charSeries_mul_compSeries (R : Type*) [Ring R] (A : Set ℕ) :
    (1 - charSeries R A) * compSeries R A = 1 := by
  rw [sub_mul, one_mul]
  exact sub_eq_iff_eq_add.mpr (charSeries_mul_compSeries_add_one R A).symm

/-- Functional equation `C_A(x) * (1 - f_A(x)) = 1` in `R⟦X⟧`. -/
theorem compSeries_mul_one_sub_charSeries (R : Type*) [Ring R] (A : Set ℕ) :
    compSeries R A * (1 - charSeries R A) = 1 := by
  rw [mul_sub, mul_one]
  exact sub_eq_iff_eq_add.mpr (compSeries_mul_charSeries_add_one R A).symm

/-- Over any ring `R`, `1 - charSeries R A` is a unit in `R⟦X⟧`. -/
theorem isUnit_one_sub_charSeries (R : Type*) [Ring R] (A : Set ℕ) :
    IsUnit (1 - charSeries R A) :=
  ⟨⟨1 - charSeries R A, compSeries R A, one_sub_charSeries_mul_compSeries R A,
    compSeries_mul_one_sub_charSeries R A⟩, rfl⟩

/-- Functional equation `(1 - t * f_A(x)) * C_A(t, x) = 1` in `R[X]⟦X⟧`. -/
theorem one_sub_C_X_mul_compBivarSeries (R : Type*) [Ring R] (A : Set ℕ) :
    (1 - PowerSeries.C Polynomial.X * charSeries R[X] A) * compBivarSeries R A = 1 := by
  rw [sub_mul, one_mul]
  exact sub_eq_iff_eq_add.mpr (C_X_mul_charSeries_mul_compBivarSeries_add_one R A).symm

/-- Functional equation `C_A(t, x) * (1 - t * f_A(x)) = 1` in `R[X]⟦X⟧`. -/
theorem compBivarSeries_mul_one_sub_C_X (R : Type*) [Ring R] (A : Set ℕ) :
    compBivarSeries R A * (1 - PowerSeries.C Polynomial.X * charSeries R[X] A) = 1 := by
  rw [mul_sub, mul_one]
  exact sub_eq_iff_eq_add.mpr (compBivarSeries_mul_C_X_mul_charSeries_add_one R A).symm

/-- Over any ring `R`, `1 - t * charSeries R[X] A` is a unit in `R[X]⟦X⟧`. -/
theorem isUnit_one_sub_C_X_mul_charSeries (R : Type*) [Ring R] (A : Set ℕ) :
    IsUnit (1 - PowerSeries.C Polynomial.X * charSeries R[X] A) :=
  ⟨⟨1 - PowerSeries.C Polynomial.X * charSeries R[X] A, compBivarSeries R A,
    one_sub_C_X_mul_compBivarSeries R A, compBivarSeries_mul_one_sub_C_X R A⟩, rfl⟩

/-- Multiplicative inverse characterization of `compSeries R A` via `PowerSeries.invOfUnit`. -/
theorem invOfUnit_one_sub_charSeries (R : Type*) [Ring R] (A : Set ℕ) :
    PowerSeries.invOfUnit (1 - charSeries R A) 1 = compSeries R A := by
  have hconst : PowerSeries.constantCoeff (1 - charSeries R A) = ((1 : Rˣ) : R) := by simp
  calc
    PowerSeries.invOfUnit (1 - charSeries R A) 1
      = PowerSeries.invOfUnit (1 - charSeries R A) 1 *
          ((1 - charSeries R A) * compSeries R A) := by
            rw [one_sub_charSeries_mul_compSeries, mul_one]
    _ = (PowerSeries.invOfUnit (1 - charSeries R A) 1 * (1 - charSeries R A)) *
          compSeries R A := by rw [mul_assoc]
    _ = compSeries R A := by
          rw [PowerSeries.invOfUnit_mul _ 1 hconst, one_mul]

/-- Multiplicative inverse characterization of `compBivarSeries R A` via
`PowerSeries.invOfUnit`. -/
theorem invOfUnit_one_sub_C_X_mul_charSeries (R : Type*) [Ring R] (A : Set ℕ) :
    PowerSeries.invOfUnit (1 - PowerSeries.C Polynomial.X * charSeries R[X] A) 1 =
      compBivarSeries R A := by
  have hconst :
      PowerSeries.constantCoeff (1 - PowerSeries.C Polynomial.X * charSeries R[X] A) =
        ((1 : R[X]ˣ) : R[X]) := by simp
  calc
    PowerSeries.invOfUnit (1 - PowerSeries.C Polynomial.X * charSeries R[X] A) 1
      = PowerSeries.invOfUnit (1 - PowerSeries.C Polynomial.X * charSeries R[X] A) 1 *
          ((1 - PowerSeries.C Polynomial.X * charSeries R[X] A) * compBivarSeries R A) := by
            rw [one_sub_C_X_mul_compBivarSeries, mul_one]
    _ = (PowerSeries.invOfUnit (1 - PowerSeries.C Polynomial.X * charSeries R[X] A) 1 *
          (1 - PowerSeries.C Polynomial.X * charSeries R[X] A)) * compBivarSeries R A := by
            rw [mul_assoc]
    _ = compBivarSeries R A := by
          rw [PowerSeries.invOfUnit_mul _ 1 hconst, one_mul]

end Ring

section CommRing

/-- Parameter specialization of `(1 - t * f_A(x)) * C_A(t, x) = 1` at `t = a`. -/
theorem one_sub_C_mul_charSeries_mul_map_compBivarSeries (R : Type*) [CommRing R]
    (A : Set ℕ) (a : R) :
    (1 - PowerSeries.C a * charSeries R A) *
        PowerSeries.map (Polynomial.evalRingHom a) (compBivarSeries R A) = 1 := by
  have h := congrArg (PowerSeries.map (Polynomial.evalRingHom a))
    (one_sub_C_X_mul_compBivarSeries R A)
  simpa [Polynomial.coe_evalRingHom] using h

/-- Specializing `t = -1` in `compBivarSeries R A` yields the generating series of
`altMomentSum A 0 n`. -/
theorem map_evalRingHom_neg_one_compBivarSeries (R : Type*) [CommRing R] (A : Set ℕ) :
    PowerSeries.map (Polynomial.evalRingHom (-1 : R)) (compBivarSeries R A) =
      PowerSeries.mk fun n ↦ (altMomentSum A 0 n : R) := by
  ext n
  simp only [map_compBivarSeries, PowerSeries.coeff_mk, altMomentSum_zero_eq_eval_neg_one]

end CommRing

section Field

/-- Over a field `k`, `(1 - charSeries k A)⁻¹ = compSeries k A` in `k⟦X⟧`. -/
theorem inv_one_sub_charSeries (k : Type*) [Field k] (A : Set ℕ) :
    (1 - charSeries k A)⁻¹ = compSeries k A :=
  (PowerSeries.inv_eq_iff_mul_eq_one (by simp)).mpr (compSeries_mul_one_sub_charSeries k A)

/-- Over a field `k`, `(1 - PowerSeries.C a * charSeries k A)⁻¹` equals the `t = a`
specialization of `compBivarSeries k A`. -/
theorem inv_one_sub_C_mul_charSeries (k : Type*) [Field k] (A : Set ℕ) (a : k) :
    (1 - PowerSeries.C a * charSeries k A)⁻¹ =
      PowerSeries.map (Polynomial.evalRingHom a) (compBivarSeries k A) := by
  refine (PowerSeries.inv_eq_iff_mul_eq_one (by simp)).mpr ?_
  rw [mul_comm]
  exact one_sub_C_mul_charSeries_mul_map_compBivarSeries k A a

end Field

end GeneratingSeries

/-! ### Section 1 inequality, benchmark counts, and counterexample/repair -/

section InequalityAndBenchmarks

private noncomputable def restrictedCompositionsAsComp (A : Set ℕ) (n : ℕ) :
    Finset (Composition n) :=
  by classical exact (Finset.univ : Finset (Composition n)).filter fun c ↦ ∀ a ∈ c.blocks, a ∈ A

private theorem card_restrictedCompositionsAsComp (A : Set ℕ) (n : ℕ) :
    (restrictedCompositionsAsComp A n).card = compCount A n := by
  classical
  rw [compCount_def]
  refine Finset.card_nbij'
    (fun c ↦ c.blocks)
    (fun K ↦ if h : K ∈ posCompositions n then
      ⟨K, fun hk ↦ (mem_posCompositions_iff.mp h).1 _ hk, (mem_posCompositions_iff.mp h).2⟩
      else ⟨List.replicate n 1, by simp, by simp⟩)
    (fun c hc ↦ ?_) (fun K hK ↦ ?_) (fun c hc ↦ ?_) (fun K hK ↦ ?_)
  · rw [Finset.mem_coe, restrictedCompositionsAsComp, Finset.mem_filter] at hc
    exact Finset.mem_coe.mpr (mem_restrictedCompositions_iff.mpr
      ⟨fun _ hk ↦ ⟨c.one_le_blocks hk, hc.2 _ hk⟩, c.blocks_sum⟩)
  · rw [Finset.mem_coe, mem_restrictedCompositions_iff] at hK
    have hpos : K ∈ posCompositions n :=
      mem_posCompositions_iff.mpr ⟨fun _ hk ↦ (hK.1 _ hk).1, hK.2⟩
    dsimp only
    rw [dite_eq_left hpos, Finset.mem_coe, restrictedCompositionsAsComp, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun _ hk ↦ (hK.1 _ hk).2⟩
  · have hpos : c.blocks ∈ posCompositions n :=
      mem_posCompositions_iff.mpr ⟨fun _ hk ↦ c.one_le_blocks hk, c.blocks_sum⟩
    dsimp only
    rw [dite_eq_left hpos]
  · rw [Finset.mem_coe, mem_restrictedCompositions_iff] at hK
    have hpos : K ∈ posCompositions n :=
      mem_posCompositions_iff.mpr ⟨fun _ hk ↦ (hK.1 _ hk).1, hK.2⟩
    dsimp only
    rw [dite_eq_left hpos]

private theorem image_ofComposition_restrictedCompositionsAsComp (A : Set ℕ) (n : ℕ) :
    (restrictedCompositionsAsComp A n).image (Nat.Partition.ofComposition n) =
      restrictedPartitions A n := by
  classical
  ext p
  rw [Finset.mem_image, mem_restrictedPartitions_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩ i hi
    rw [restrictedCompositionsAsComp, Finset.mem_filter] at hc
    exact hc.2 i (Multiset.mem_coe.mp hi)
  · intro hp
    rcases Nat.Partition.ofComposition_surj p with ⟨c, rfl⟩
    refine ⟨c, ?_, rfl⟩
    rw [restrictedCompositionsAsComp, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun a ha ↦ hp a (Multiset.mem_coe.mpr ha)⟩

/-- For every `A : Set ℕ` and `n : ℕ`, the number of `A`-partitions of `n` is at most the number
of `A`-compositions of `n`. -/
theorem partCount_le_compCount (A : Set ℕ) (n : ℕ) : partCount A n ≤ compCount A n := by
  rw [partCount_def, ← image_ofComposition_restrictedCompositionsAsComp A n,
    ← card_restrictedCompositionsAsComp A n]
  exact Finset.card_image_le

private theorem posCompositions_four :
    posCompositions 4 =
      {[4], [3, 1], [1, 3], [2, 2], [2, 1, 1], [1, 2, 1], [1, 1, 2], [1, 1, 1, 1]} := by
  rw [posCompositions_eq_biUnion_cons (by decide : 1 ≤ 4)]
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hIcc, Finset.biUnion_insert, Finset.biUnion_insert, Finset.biUnion_insert,
    Finset.singleton_biUnion]
  simp only [Nat.reduceSub, posCompositions_three, posCompositions_two, posCompositions_one,
    posCompositions_zero, Finset.image_insert, Finset.image_singleton]
  ext K
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

private theorem mem_restrictedCompositions_iff_mem_pos {A : Set ℕ} {n : ℕ} {K : List ℕ} :
    K ∈ restrictedCompositions A n ↔ K ∈ posCompositions n ∧ ∀ k ∈ K, k ∈ A := by
  rw [mem_restrictedCompositions_iff, mem_posCompositions_iff]
  exact ⟨fun ⟨hKA, hsum⟩ ↦ ⟨⟨fun k hk ↦ (hKA k hk).1, hsum⟩, fun k hk ↦ (hKA k hk).2⟩,
    fun ⟨⟨hpos, hsum⟩, hA⟩ ↦ ⟨fun k hk ↦ ⟨hpos k hk, hA k hk⟩, hsum⟩⟩

private theorem restrictedCompositions_one_two_three_four :
    restrictedCompositions ({1, 2, 3} : Set ℕ) 4 =
      {[3, 1], [1, 3], [2, 2], [2, 1, 1], [1, 2, 1], [1, 1, 2], [1, 1, 1, 1]} := by
  ext K
  rw [mem_restrictedCompositions_iff_mem_pos, posCompositions_four]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | hK, hA⟩
    · have h4 : (4 : ℕ) ∈ ({1, 2, 3} : Set ℕ) := hA 4 (by simp)
      simp at h4
    · exact hK
  · intro hK
    refine ⟨Or.inr hK, ?_⟩
    rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Benchmark computation: there are `7` `{1, 2, 3}`-compositions of `4`. -/
theorem compCount_example_one_two_three_four : compCount {1, 2, 3} 4 = 7 := by
  rw [compCount_def, restrictedCompositions_one_two_three_four]
  decide

private theorem exists_mem_restrictedCompositions_of_mem_restrictedPartitions
    {A : Set ℕ} {n : ℕ} {p : Nat.Partition n} (hp : p ∈ restrictedPartitions A n) :
    ∃ K ∈ restrictedCompositions A n, (K : Multiset ℕ) = p.parts := by
  rcases Nat.Partition.ofComposition_surj p with ⟨c, rfl⟩
  refine ⟨c.blocks, ?_, rfl⟩
  rw [mem_restrictedPartitions_iff] at hp
  exact mem_restrictedCompositions_iff.mpr
    ⟨fun k hk ↦ ⟨c.one_le_blocks hk, hp k (Multiset.mem_coe.mpr hk)⟩, c.blocks_sum⟩

/-- Benchmark computation: there are `4` `{1, 2, 3}`-partitions of `4`. -/
theorem partCount_example_one_two_three_four : partCount {1, 2, 3} 4 = 4 := by
  let p₁ : Nat.Partition 4 := ⟨([3, 1] : List ℕ), by simp, by simp⟩
  let p₂ : Nat.Partition 4 := ⟨([2, 2] : List ℕ), by simp, by simp⟩
  let p₃ : Nat.Partition 4 := ⟨([2, 1, 1] : List ℕ), by simp, by simp⟩
  let p₄ : Nat.Partition 4 := ⟨([1, 1, 1, 1] : List ℕ), by simp, by simp⟩
  have hpart : restrictedPartitions ({1, 2, 3} : Set ℕ) 4 = {p₁, p₂, p₃, p₄} := by
    ext p
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hp
      rcases exists_mem_restrictedCompositions_of_mem_restrictedPartitions hp with ⟨K, hK, hKp⟩
      rw [restrictedCompositions_one_two_three_four] at hK
      simp only [Finset.mem_insert, Finset.mem_singleton] at hK
      rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · left; exact Nat.Partition.ext hKp.symm
      · left; exact Nat.Partition.ext (hKp.symm.trans (Multiset.coe_eq_coe.mpr (by decide)))
      · right; left; exact Nat.Partition.ext hKp.symm
      · right; right; left; exact Nat.Partition.ext hKp.symm
      · right; right; left
        exact Nat.Partition.ext (hKp.symm.trans (Multiset.coe_eq_coe.mpr (by decide)))
      · right; right; left
        exact Nat.Partition.ext (hKp.symm.trans (Multiset.coe_eq_coe.mpr (by decide)))
      · right; right; right; exact Nat.Partition.ext hKp.symm
    · rintro (rfl | rfl | rfl | rfl) <;> simp [mem_restrictedPartitions_iff, p₁, p₂, p₃, p₄]
  have h12 : p₁ ≠ p₂ := fun h ↦ by
    have := congrArg (fun p : Nat.Partition 4 ↦ Multiset.count 3 p.parts) h
    simp [p₁, p₂] at this
  have h13 : p₁ ≠ p₃ := fun h ↦ by
    have := congrArg (fun p : Nat.Partition 4 ↦ Multiset.count 3 p.parts) h
    simp [p₁, p₃] at this
  have h14 : p₁ ≠ p₄ := fun h ↦ by
    have := congrArg (fun p : Nat.Partition 4 ↦ Multiset.count 3 p.parts) h
    simp [p₁, p₄] at this
  have h23 : p₂ ≠ p₃ := fun h ↦ by
    have := congrArg (fun p : Nat.Partition 4 ↦ Multiset.card p.parts) h
    simp [p₂, p₃] at this
  have h24 : p₂ ≠ p₄ := fun h ↦ by
    have := congrArg (fun p : Nat.Partition 4 ↦ Multiset.card p.parts) h
    simp [p₂, p₄] at this
  have h34 : p₃ ≠ p₄ := fun h ↦ by
    have := congrArg (fun p : Nat.Partition 4 ↦ Multiset.card p.parts) h
    simp [p₃, p₄] at this
  rw [partCount_def, hpart, Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
    Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]

private theorem restrictedCompositions_one_two_three_two :
    restrictedCompositions ({1, 2, 3} : Set ℕ) 2 = {[2], [1, 1]} := by
  ext K
  rw [mem_restrictedCompositions_iff_mem_pos, posCompositions_two]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rcases h with rfl | rfl <;> simp

/-- Counterexample showing that `A ⊆ ℕ₊`, `2 ≤ A.encard`, and `min A < n` do not suffice for
`partCount A n < compCount A n`: for `A = {1, 2, 3}` and `n = 2`, both `p_A(2)` and `c_A(2)`
equal `2`. -/
theorem compCount_not_gt_partCount_counterexample :
    let A : Set ℕ := {1, 2, 3}
    (∀ a ∈ A, 1 ≤ a) ∧ A.encard = 3 ∧ 2 ≤ A.encard ∧ (∃ a ∈ A, a < 2) ∧
      partCount A 2 = 2 ∧ compCount A 2 = 2 ∧ ¬ (partCount A 2 < compCount A 2) := by
  intro A
  have hA_pos : ∀ a ∈ A, 1 ≤ a := by
    intro a ha
    rcases ha with rfl | rfl | rfl <;> omega
  have henc : A.encard = 3 := by
    have hcoe : A = (({1, 2, 3} : Finset ℕ) : Set ℕ) := by
      simp [A]
    rw [hcoe, Set.encard_coe_eq_coe_finsetCard]
    decide
  have hc2 : compCount A 2 = 2 := by
    rw [compCount_def, restrictedCompositions_one_two_three_two]
    decide
  have hp2 : partCount A 2 = 2 := by
    let p₁ : Nat.Partition 2 := ⟨([2] : List ℕ), by simp, by simp⟩
    let p₂ : Nat.Partition 2 := ⟨([1, 1] : List ℕ), by simp, by simp⟩
    have hpart : restrictedPartitions A 2 = {p₁, p₂} := by
      ext p
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hp
        rcases exists_mem_restrictedCompositions_of_mem_restrictedPartitions hp with ⟨K, hK, hKp⟩
        rw [restrictedCompositions_one_two_three_two] at hK
        simp only [Finset.mem_insert, Finset.mem_singleton] at hK
        rcases hK with rfl | rfl
        · left; exact Nat.Partition.ext hKp.symm
        · right; exact Nat.Partition.ext hKp.symm
      · rintro (rfl | rfl) <;> simp [A, mem_restrictedPartitions_iff, p₁, p₂]
    have h12 : p₁ ≠ p₂ := fun h ↦ by
      have := congrArg (fun p : Nat.Partition 2 ↦ Multiset.card p.parts) h
      simp [p₁, p₂] at this
    rw [partCount_def, hpart, Finset.card_pair h12]
  refine ⟨hA_pos, henc, ?_, ⟨1, by simp [A], by omega⟩, hp2, hc2, ?_⟩
  · rw [henc]; norm_num
  · omega

private theorem forall_eq_of_cons_eq_append_singleton {α : Type*} (x : α) :
    ∀ (L : List α), x :: L = L ++ [x] → ∀ y ∈ L, y = x
  | [], _, _, hy => by simp at hy
  | y :: L', h, z, hz => by
    simp only [List.cons_append, List.cons.injEq] at h
    rcases h with ⟨hxy, htail⟩
    have hL' : ∀ w ∈ L', w = x :=
      forall_eq_of_cons_eq_append_singleton x L' (hxy ▸ htail)
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact hxy.symm
    · exact hL' z hz'

/-- Sharp sufficient condition for strict inequality `partCount A n < compCount A n`: if there
exists an `A`-composition of `n` containing two distinct parts, then `p_A(n) < c_A(n)`. -/
theorem partCount_lt_compCount_of_exists_ne {A : Set ℕ} {n : ℕ}
    (h : ∃ K ∈ restrictedCompositions A n, ∃ a ∈ K, ∃ b ∈ K, a ≠ b) :
    partCount A n < compCount A n := by
  classical
  rcases h with ⟨K, hK, a, ha, b, hb, hab⟩
  rcases K with _ | ⟨x, L⟩
  · simp at ha
  have hKA : ∀ k ∈ x :: L, 1 ≤ k ∧ k ∈ A := (mem_restrictedCompositions_iff.mp hK).1
  have hsum : (x :: L).sum = n := (mem_restrictedCompositions_iff.mp hK).2
  let c₁ : Composition n := ⟨x :: L, fun hk ↦ (hKA _ hk).1, hsum⟩
  let K' : List ℕ := L ++ [x]
  have hK'A : ∀ k ∈ K', 1 ≤ k ∧ k ∈ A := fun k hk ↦ by
    simp only [K', List.mem_append, List.mem_singleton] at hk
    exact hKA k (hk.elim (fun hL ↦ List.mem_cons_of_mem x hL) (fun hx ↦ hx ▸ List.mem_cons_self))
  have hK'sum : K'.sum = n := by
    simpa [K', List.sum_append, add_comm] using hsum
  let c₂ : Composition n := ⟨K', fun hk ↦ (hK'A _ hk).1, hK'sum⟩
  have hc₁ : c₁ ∈ restrictedCompositionsAsComp A n := by
    rw [restrictedCompositionsAsComp, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun k hk ↦ (hKA k hk).2⟩
  have hc₂ : c₂ ∈ restrictedCompositionsAsComp A n := by
    rw [restrictedCompositionsAsComp, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun k hk ↦ (hK'A k hk).2⟩
  have hne : c₁ ≠ c₂ := by
    intro heq
    have hblocks : x :: L = L ++ [x] := congrArg Composition.blocks heq
    have hall : ∀ y ∈ x :: L, y = x := fun y hy ↦ by
      rcases List.mem_cons.mp hy with rfl | hyL
      · rfl
      · exact forall_eq_of_cons_eq_append_singleton x L hblocks y hyL
    exact hab ((hall a ha).trans (hall b hb).symm)
  have hpart_eq : Nat.Partition.ofComposition n c₁ = Nat.Partition.ofComposition n c₂ := by
    refine Nat.Partition.ext ?_
    simp only [Nat.Partition.ofComposition, c₁, c₂, K']
    rw [← List.singleton_append]
    exact Multiset.coe_eq_coe.mpr List.perm_append_comm
  have himg_erase :
      ((restrictedCompositionsAsComp A n).erase c₂).image (Nat.Partition.ofComposition n) =
        (restrictedCompositionsAsComp A n).image (Nat.Partition.ofComposition n) := by
    refine Finset.Subset.antisymm (Finset.image_subset_image (Finset.erase_subset _ _)) ?_
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨c, hc, rfl⟩
    by_cases hcc₂ : c = c₂
    · subst hcc₂
      exact Finset.mem_image.mpr ⟨c₁, Finset.mem_erase.mpr ⟨hne, hc₁⟩, hpart_eq⟩
    · exact Finset.mem_image.mpr ⟨c, Finset.mem_erase.mpr ⟨hcc₂, hc⟩, rfl⟩
  rw [partCount_def, ← image_ofComposition_restrictedCompositionsAsComp A n, ← himg_erase,
    ← card_restrictedCompositionsAsComp A n]
  calc
    (((restrictedCompositionsAsComp A n).erase c₂).image
        (Nat.Partition.ofComposition n)).card
      ≤ ((restrictedCompositionsAsComp A n).erase c₂).card := Finset.card_image_le
    _ < (restrictedCompositionsAsComp A n).card := Finset.card_erase_lt_of_mem hc₂

/-- Sharp characterization of strict inequality `partCount A n < compCount A n`: `p_A(n) < c_A(n)`
holds if and only if there exists an `A`-composition of `n` containing two distinct parts. -/
theorem partCount_lt_compCount_iff_exists_ne (A : Set ℕ) (n : ℕ) :
    partCount A n < compCount A n ↔
      ∃ K ∈ restrictedCompositions A n, ∃ a ∈ K, ∃ b ∈ K, a ≠ b := by
  classical
  refine ⟨fun hlt ↦ ?_, partCount_lt_compCount_of_exists_ne⟩
  by_contra hnone
  push Not at hnone
  have hinj : Set.InjOn (Nat.Partition.ofComposition n) (restrictedCompositionsAsComp A n) := by
    intro c₁ hc₁ c₂ hc₂ hpart
    rw [Finset.mem_coe, restrictedCompositionsAsComp, Finset.mem_filter] at hc₁ hc₂
    have hK₁ : c₁.blocks ∈ restrictedCompositions A n :=
      mem_restrictedCompositions_iff.mpr
        ⟨fun _ hk ↦ ⟨c₁.one_le_blocks hk, hc₁.2 _ hk⟩, c₁.blocks_sum⟩
    have hK₂ : c₂.blocks ∈ restrictedCompositions A n :=
      mem_restrictedCompositions_iff.mpr
        ⟨fun _ hk ↦ ⟨c₂.one_le_blocks hk, hc₂.2 _ hk⟩, c₂.blocks_sum⟩
    have hms : (c₁.blocks : Multiset ℕ) = (c₂.blocks : Multiset ℕ) :=
      congrArg Nat.Partition.parts hpart
    have hlen : c₁.blocks.length = c₂.blocks.length := by
      simpa using congrArg Multiset.card hms
    apply Composition.ext
    rcases hc1_nil : c₁.blocks with _ | ⟨x, L₁⟩
    · rw [hc1_nil, List.length_nil] at hlen
      exact (List.length_eq_zero_iff.mp hlen.symm).symm
    · have hrep₁ : c₁.blocks = List.replicate c₁.blocks.length x := by
        rw [List.eq_replicate_iff]
        refine ⟨rfl, fun b hb ↦ ?_⟩
        exact hnone c₁.blocks hK₁ b hb x (hc1_nil ▸ List.mem_cons_self)
      have hx2 : x ∈ c₂.blocks := by
        rw [← Multiset.mem_coe, ← hms, Multiset.mem_coe, hc1_nil]
        exact List.mem_cons_self
      have hrep₂ : c₂.blocks = List.replicate c₂.blocks.length x := by
        rw [List.eq_replicate_iff]
        refine ⟨rfl, fun b hb ↦ ?_⟩
        exact hnone c₂.blocks hK₂ b hb x hx2
      rw [← hc1_nil, hrep₁, hrep₂, hlen]
  have hEq : partCount A n = compCount A n := by
    rw [partCount_def, ← image_ofComposition_restrictedCompositionsAsComp A n,
      Finset.card_image_of_injOn hinj, card_restrictedCompositionsAsComp A n]
  omega

/-- If `a, b ∈ A` are distinct positive integers, then `p_A(a + b) < c_A(a + b)`. -/
theorem partCount_lt_compCount_of_add_mem {A : Set ℕ} {a b : ℕ}
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    partCount A (a + b) < compCount A (a + b) := by
  refine partCount_lt_compCount_of_exists_ne ⟨[a, b], ?_, a, by simp, b, by simp, hab⟩
  rw [mem_restrictedCompositions_iff]
  refine ⟨fun k hk ↦ ?_, by simp⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · exact ⟨ha1, ha⟩
  · exact ⟨hb1, hb⟩

end InequalityAndBenchmarks

end Papers.arxiv_2401_17386.Combinatorics
