module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence Hollom, "A uniform bound on almost
   colour-balanced perfect matchings in colour-balanced cliques", arXiv:2410.07993,
   https://arxiv.org/abs/2410.07993. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.BalancedMatching

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Fin

/-!
# Colour Sorting and Greedy Grouping

Formalization of Hollom (`arXiv:2410.07993`) colour-sorting and greedy grouping: reindexing a
finite colour palette in antitone order of matching edge counts, partitioning `[k]` into contiguous
intervals `A_1, ..., A_t` via greedy adjacent merging, bounding total group width by
`∑ j ∈ Finset.Icc 1 (k - t), 4 ^ (j * k) < 2 * 4 ^ ((k - t) * k)`, establishing the inter-group
separation bound `> 4 ^ ((k - t + 1) * k)`, and resolving the single-group (`t = 1`) case of the
`4 ^ (k ^ 2)` discrepancy bound under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_07993.exists_antitone_reindex`: reindex any `f : K → ℕ` on a `k`-element
  type into an antitone function on `Fin k`.
- `Papers.arxiv_2410_07993.ColorPartition`: contiguous interval partition `A_1, ..., A_t` of
  `Fin k` given by strictly monotone boundaries `bd : Fin (t + 1) → ℕ`.
- `Papers.arxiv_2410_07993.ColorPartition.IsGreedyStable`: stopping predicate asserting either
  `t = 1` or every adjacent gap exceeds `4 ^ ((k - t + 1) * k)`.
- `Papers.arxiv_2410_07993.exists_greedyColorPartition`: existence of a greedy-stable partition
  with total group width at most `∑ j ∈ Finset.Icc 1 (k - P.t), 4 ^ (j * k)`.
- `Papers.arxiv_2410_07993.sum_pow_four_mul_lt`,
  `Papers.arxiv_2410_07993.sum_groupWidth_lt`, `Papers.arxiv_2410_07993.gap_gt_of_lt`,
  `Papers.arxiv_2410_07993.discrepancy_le_of_t_eq_one`.

## Source correspondence

Corresponds to `arXiv:2410.07993`, `subsec:collecting-colours` (`main.tex:223-269`):
- `eq:set-ordering`: `exists_antitone_reindex`.
- `eq:combination-rules`: `ColorPartition.IsGreedyStable`, `exists_greedyColorPartition`.
- `eq:sum-of-widths`: `sum_pow_four_mul_lt`, `sum_groupWidth_lt`.
- `eq:distance-lower-bound`: `gap_gt_of_lt`, `sub_gt_of_mem_groupSet_of_lt`,
  `natAbs_sub_gt_of_mem_groupSet_of_ne`.
- Single-group case (`t = 1`): `discrepancy_le_of_t_eq_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_07993

open Finset

/-! ### 1. Antitone Colour Reindexing -/

/-- Any `ℕ`-valued function on a finite type `K` of cardinality `k` can be reindexed by an
equivalence `Fin k ≃ K` so that `f ∘ e` is antitone. -/
theorem exists_antitone_reindex {K : Type*} [Fintype K] {k : ℕ} (hK : Fintype.card K = k)
    (f : K → ℕ) : ∃ e : Fin k ≃ K, Antitone (f ∘ e) := by
  let e₀ : Fin k ≃ K := (Fintype.equivFinOfCardEq hK).symm
  refine ⟨(Tuple.sortDesc (f ∘ e₀)).trans e₀, ?_⟩
  change Antitone ((f ∘ e₀) ∘ Tuple.sortDesc (f ∘ e₀))
  exact Tuple.antitone_sortDesc (f ∘ e₀)

/-! ### 2. Contiguous Colour Partitions -/

/-- A contiguous partition of `Fin k` into `t` nonempty intervals `A_1, ..., A_t` (`1 ≤ t ≤ k`),
represented by strictly monotone boundaries `0 = bd 0 < bd 1 < ⋯ < bd t = k`. -/
structure ColorPartition (k : ℕ) where
  /-- Number of colour groups `t`. -/
  t : ℕ
  /-- At least one colour group is present. -/
  ht : 1 ≤ t
  /-- At most `k` colour groups exist. -/
  htk : t ≤ k
  /-- Boundary sequence `0 = bd 0 < bd 1 < ⋯ < bd t = k`. -/
  bd : Fin (t + 1) → ℕ
  /-- Lower boundary at `0` equals `0`. -/
  hbd0 : bd 0 = 0
  /-- Upper boundary at `t` equals `k`. -/
  hbd_last : bd (Fin.last t) = k
  /-- Boundaries are strictly increasing. -/
  hbd_mono : StrictMono bd

namespace ColorPartition

section BoundaryAPI

variable {k : ℕ} (P : ColorPartition k)

/-- Every boundary value is at most `k`. -/
theorem bd_le_k (j : Fin (P.t + 1)) : P.bd j ≤ k := by
  calc P.bd j ≤ P.bd (Fin.last P.t) := P.hbd_mono.monotone (Fin.le_last j)
    _ = k := P.hbd_last

/-- Each group has strictly positive boundary span `P.bd i.castSucc < P.bd i.succ`. -/
theorem bd_castSucc_lt_bd_succ (i : Fin P.t) : P.bd i.castSucc < P.bd i.succ :=
  P.hbd_mono (Fin.castSucc_lt_succ (n := P.t) (i := i))

/-- Every lower group boundary is strictly less than `k`. -/
theorem bd_castSucc_lt (i : Fin P.t) : P.bd i.castSucc < k :=
  lt_of_lt_of_le (P.bd_castSucc_lt_bd_succ i) (P.bd_le_k i.succ)

/-- Every upper group boundary is strictly positive. -/
theorem bd_succ_pos (i : Fin P.t) : 0 < P.bd i.succ :=
  lt_of_le_of_lt (Nat.zero_le _) (P.bd_castSucc_lt_bd_succ i)

/-- Every upper group boundary is at most `k`. -/
theorem bd_succ_le (i : Fin P.t) : P.bd i.succ ≤ k :=
  P.bd_le_k i.succ

/-- The largest index `P.bd i.succ - 1` of group `i` is strictly less than `k`. -/
theorem bd_succ_sub_one_lt (i : Fin P.t) : P.bd i.succ - 1 < k := by
  have hpos := P.bd_succ_pos i
  have hle := P.bd_succ_le i
  omega

/-- Within group `i`, the minimum-index position `P.bd i.castSucc` does not exceed the
maximum-index position `P.bd i.succ - 1`. -/
theorem bd_castSucc_le_bd_succ_sub_one (i : Fin P.t) : P.bd i.castSucc ≤ P.bd i.succ - 1 := by
  have hlt := P.bd_castSucc_lt_bd_succ i
  omega

end BoundaryAPI

section GroupAPI

variable {k : ℕ} (P : ColorPartition k)

/-- The finite set of colours in group `i` (`P.bd i.castSucc ≤ x < P.bd i.succ`). -/
def groupSet (i : Fin P.t) : Finset (Fin k) :=
  Finset.univ.filter fun x ↦ P.bd i.castSucc ≤ x.1 ∧ x.1 < P.bd i.succ

/-- Definitional expansion of `ColorPartition.groupSet`. -/
theorem groupSet_def (i : Fin P.t) :
    P.groupSet i = Finset.univ.filter fun x ↦ P.bd i.castSucc ≤ x.1 ∧ x.1 < P.bd i.succ := by
  rfl

/-- Membership characterization for `ColorPartition.groupSet`. -/
@[simp, grind =] theorem mem_groupSet_iff (i : Fin P.t) (x : Fin k) :
    x ∈ P.groupSet i ↔ P.bd i.castSucc ≤ x.1 ∧ x.1 < P.bd i.succ := by
  simp [groupSet_def]

/-- Cardinality `|A_i|` of group `i`. -/
def groupSize (i : Fin P.t) : ℕ := #(P.groupSet i)

/-- Definitional expansion of `ColorPartition.groupSize`. -/
theorem groupSize_def (i : Fin P.t) : P.groupSize i = #(P.groupSet i) := by
  rfl

/-- Every group `P.groupSet i` is nonempty, witnessed by its left endpoint. -/
theorem groupSet_nonempty (i : Fin P.t) : (P.groupSet i).Nonempty :=
  ⟨⟨P.bd i.castSucc, P.bd_castSucc_lt i⟩,
    (P.mem_groupSet_iff i _).mpr ⟨le_rfl, P.bd_castSucc_lt_bd_succ i⟩⟩

/-- Every group has strictly positive cardinality. -/
theorem groupSize_pos (i : Fin P.t) : 0 < P.groupSize i :=
  Finset.card_pos.mpr (P.groupSet_nonempty i)

/-- The cardinality of group `i` equals `P.bd i.succ - P.bd i.castSucc`. -/
theorem groupSize_eq_bd_sub (i : Fin P.t) : P.groupSize i = P.bd i.succ - P.bd i.castSucc := by
  rw [groupSize_def, ← Nat.card_Ico (P.bd i.castSucc) (P.bd i.succ)]
  refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) ?_
  · rw [mem_groupSet_iff] at hx
    exact Finset.mem_Ico.mpr hx
  · intro y hy
    rw [Finset.mem_Ico] at hy
    have hyk : y < k := lt_of_lt_of_le hy.2 (P.bd_succ_le i)
    exact ⟨⟨y, hyk⟩, (P.mem_groupSet_iff i _).mpr hy, rfl⟩

/-- Distinct groups `P.groupSet i` and `P.groupSet j` are pairwise disjoint. -/
theorem groupSet_pairwiseDisjoint :
    ((Finset.univ : Finset (Fin P.t)) : Set (Fin P.t)).PairwiseDisjoint P.groupSet := by
  intro i _ j _ hij
  change Disjoint (P.groupSet i) (P.groupSet j)
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rw [mem_groupSet_iff] at hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have hbd : P.bd i.succ ≤ P.bd j.castSucc :=
      P.hbd_mono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
    omega
  · have hbd : P.bd j.succ ≤ P.bd i.castSucc :=
      P.hbd_mono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
    omega

/-- The union of all groups `P.groupSet i` covers `Finset.univ : Finset (Fin k)`. -/
theorem biUnion_groupSet_eq_univ : Finset.univ.biUnion P.groupSet = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  let S : Finset (Fin P.t) := Finset.univ.filter fun j ↦ P.bd j.castSucc ≤ x.1
  have hS : S.Nonempty := by
    refine ⟨⟨0, P.ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have h0 : (⟨0, P.ht⟩ : Fin P.t).castSucc = 0 := rfl
    rw [h0, P.hbd0]
    exact Nat.zero_le _
  let i : Fin P.t := S.max' hS
  have hi_mem : i ∈ S := S.max'_mem hS
  have hi_le : P.bd i.castSucc ≤ x.1 := (Finset.mem_filter.mp hi_mem).2
  refine ⟨i, (P.mem_groupSet_iff i x).mpr ⟨hi_le, ?_⟩⟩
  by_contra! hnot
  have hlt_t : i.1 + 1 < P.t := by
    by_contra hge
    have heq : i.1 + 1 = P.t := by omega
    have hlast : i.succ = Fin.last P.t := Fin.ext heq
    rw [hlast, P.hbd_last] at hnot
    exact absurd hnot (not_le_of_gt x.isLt)
  let i' : Fin P.t := ⟨i.1 + 1, hlt_t⟩
  have hi'_cast : i'.castSucc = i.succ := rfl
  have hi'_mem : i' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hi'_cast] using hnot⟩
  have hi'_le : i' ≤ i := S.le_max' i' hi'_mem
  change i.1 + 1 ≤ i.1 at hi'_le
  omega

/-- Every colour `x : Fin k` belongs to at least one group `P.groupSet i`. -/
theorem exists_mem_groupSet (x : Fin k) : ∃ i : Fin P.t, x ∈ P.groupSet i := by
  have hx : x ∈ Finset.univ.biUnion P.groupSet := by
    rw [P.biUnion_groupSet_eq_univ]
    exact Finset.mem_univ x
  simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and] using hx

/-- The unique group index `i : Fin P.t` containing colour `x : Fin k`. -/
noncomputable def groupOf (x : Fin k) : Fin P.t :=
  (P.exists_mem_groupSet x).choose

/-- Specification of `ColorPartition.groupOf`: `x` lies between `P.bd (P.groupOf x).castSucc`
and `P.bd (P.groupOf x).succ`. -/
theorem groupOf_spec (x : Fin k) :
    P.bd (P.groupOf x).castSucc ≤ x.1 ∧ x.1 < P.bd (P.groupOf x).succ :=
  (P.mem_groupSet_iff _ x).mp (P.exists_mem_groupSet x).choose_spec

/-- Colour `x` belongs to `P.groupSet (P.groupOf x)`. -/
theorem groupOf_mem (x : Fin k) : x ∈ P.groupSet (P.groupOf x) :=
  (P.exists_mem_groupSet x).choose_spec

/-- Two groups sharing a colour `x` must have the same index. -/
theorem eq_of_mem_groupSet {x : Fin k} {i j : Fin P.t}
    (hi : x ∈ P.groupSet i) (hj : x ∈ P.groupSet j) : i = j := by
  by_contra hij
  exact Finset.disjoint_left.mp
    (P.groupSet_pairwiseDisjoint (Finset.mem_univ i) (Finset.mem_univ j) hij) hi hj

/-- `P.groupOf x = i` holds if and only if `x ∈ P.groupSet i`. -/
@[simp] theorem groupOf_eq_iff (x : Fin k) (i : Fin P.t) :
    P.groupOf x = i ↔ x ∈ P.groupSet i :=
  ⟨fun h ↦ h ▸ P.groupOf_mem x, fun h ↦ P.eq_of_mem_groupSet (P.groupOf_mem x) h⟩

/-- The group sizes sum to `k`. -/
theorem sum_groupSize_eq : ∑ i : Fin P.t, P.groupSize i = k := by
  simp_rw [groupSize_def]
  have hcard := Finset.card_biUnion (s := (Finset.univ : Finset (Fin P.t))) (t := P.groupSet)
    (fun i _ j _ hij ↦ P.groupSet_pairwiseDisjoint (Finset.mem_univ i) (Finset.mem_univ j) hij)
  rw [← hcard, P.biUnion_groupSet_eq_univ, Finset.card_fin]

/-- Summing a function over `Fin k` splits into summing over each group `P.groupSet i`. -/
theorem sum_groupSet_eq_sum {β : Type*} [AddCommMonoid β] (f : Fin k → β) :
    ∑ i : Fin P.t, ∑ x ∈ P.groupSet i, f x = ∑ x : Fin k, f x := by
  rw [← Finset.sum_biUnion (fun i _ j _ hij ↦
    P.groupSet_pairwiseDisjoint (Finset.mem_univ i) (Finset.mem_univ j) hij),
    P.biUnion_groupSet_eq_univ]

/-- The right-endpoint value `m (bd i.succ - 1)`, equal to the minimum of `m` on group `i` when
`m` is antitone. -/
def groupMin (m : Fin k → ℕ) (i : Fin P.t) : ℕ :=
  m ⟨P.bd i.succ - 1, P.bd_succ_sub_one_lt i⟩

/-- Definitional expansion of `ColorPartition.groupMin`. -/
theorem groupMin_def (m : Fin k → ℕ) (i : Fin P.t) :
    P.groupMin m i = m ⟨P.bd i.succ - 1, P.bd_succ_sub_one_lt i⟩ := by
  rfl

/-- The left-endpoint value `m (bd i.castSucc)`, equal to the maximum of `m` on group `i` when
`m` is antitone. -/
def groupMax (m : Fin k → ℕ) (i : Fin P.t) : ℕ :=
  m ⟨P.bd i.castSucc, P.bd_castSucc_lt i⟩

/-- Definitional expansion of `ColorPartition.groupMax`. -/
theorem groupMax_def (m : Fin k → ℕ) (i : Fin P.t) :
    P.groupMax m i = m ⟨P.bd i.castSucc, P.bd_castSucc_lt i⟩ := by
  rfl

/-- The width `P.groupMax m i - P.groupMin m i` of group `i` under `m`. -/
def groupWidth (m : Fin k → ℕ) (i : Fin P.t) : ℕ :=
  P.groupMax m i - P.groupMin m i

/-- Definitional expansion of `ColorPartition.groupWidth`. -/
theorem groupWidth_def (m : Fin k → ℕ) (i : Fin P.t) :
    P.groupWidth m i = P.groupMax m i - P.groupMin m i := by
  rfl

/-- The right-endpoint index `⟨P.bd i.succ - 1, ...⟩` belongs to `P.groupSet i`. -/
theorem groupMin_mem (i : Fin P.t) :
    ⟨P.bd i.succ - 1, P.bd_succ_sub_one_lt i⟩ ∈ P.groupSet i := by
  rw [mem_groupSet_iff]
  have h1 := P.bd_castSucc_le_bd_succ_sub_one i
  have h2 := P.bd_succ_pos i
  change P.bd i.castSucc ≤ P.bd i.succ - 1 ∧ P.bd i.succ - 1 < P.bd i.succ
  omega

/-- The left-endpoint index `⟨P.bd i.castSucc, ...⟩` belongs to `P.groupSet i`. -/
theorem groupMax_mem (i : Fin P.t) :
    ⟨P.bd i.castSucc, P.bd_castSucc_lt i⟩ ∈ P.groupSet i := by
  rw [mem_groupSet_iff]
  exact ⟨le_rfl, P.bd_castSucc_lt_bd_succ i⟩

/-- For antitone `m`, `P.groupMin m i ≤ m x` for every `x ∈ P.groupSet i`. -/
theorem groupMin_le_apply {m : Fin k → ℕ} (hm : Antitone m) {i : Fin P.t} {x : Fin k}
    (hx : x ∈ P.groupSet i) : P.groupMin m i ≤ m x := by
  rw [mem_groupSet_iff] at hx
  rw [groupMin_def]
  exact hm (show x ≤ ⟨P.bd i.succ - 1, P.bd_succ_sub_one_lt i⟩ from Nat.le_pred_of_lt hx.2)

/-- For antitone `m`, `m x ≤ P.groupMax m i` for every `x ∈ P.groupSet i`. -/
theorem apply_le_groupMax {m : Fin k → ℕ} (hm : Antitone m) {i : Fin P.t} {x : Fin k}
    (hx : x ∈ P.groupSet i) : m x ≤ P.groupMax m i := by
  rw [mem_groupSet_iff] at hx
  rw [groupMax_def]
  exact hm hx.1

/-- For antitone `m`, `P.groupMin m i ≤ P.groupMax m i`. -/
theorem groupMin_le_groupMax {m : Fin k → ℕ} (hm : Antitone m) (i : Fin P.t) :
    P.groupMin m i ≤ P.groupMax m i :=
  P.groupMin_le_apply hm (P.groupMax_mem i)

/-- For antitone `m` and `i < j`, the maximum of group `j` does not exceed the minimum of
group `i`. -/
theorem groupMax_le_groupMin_of_lt {m : Fin k → ℕ} (hm : Antitone m) {i j : Fin P.t}
    (hij : i < j) : P.groupMax m j ≤ P.groupMin m i := by
  rw [groupMax_def, groupMin_def]
  have hbd : P.bd i.succ ≤ P.bd j.castSucc :=
    P.hbd_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij)
  have hpos := P.bd_succ_pos i
  exact hm (show (⟨P.bd i.succ - 1, P.bd_succ_sub_one_lt i⟩ : Fin k) ≤
    ⟨P.bd j.castSucc, P.bd_castSucc_lt j⟩ by change P.bd i.succ - 1 ≤ P.bd j.castSucc; omega)

/-- For antitone `m` and any `x, y ∈ P.groupSet i`, `(m x : ℤ) - m y ≤ P.groupWidth m i`. -/
theorem apply_sub_apply_le_groupWidth {m : Fin k → ℕ} (hm : Antitone m) {i : Fin P.t}
    {x y : Fin k} (hx : x ∈ P.groupSet i) (hy : y ∈ P.groupSet i) :
    (m x : ℤ) - m y ≤ P.groupWidth m i := by
  have hx' := P.apply_le_groupMax hm hx
  have hy' := P.groupMin_le_apply hm hy
  have hminmax := P.groupMin_le_groupMax hm i
  rw [groupWidth_def]
  omega

/-- Under antitone `m`, `P.groupWidth m i` is the exact maximum pairwise difference
`max { m x - m y | x, y ∈ A_i }` (`main.tex:L252`). -/
theorem groupWidth_isGreatest_sub {m : Fin k → ℕ} (hm : Antitone m) (i : Fin P.t) :
    (∀ x ∈ P.groupSet i, ∀ y ∈ P.groupSet i, m x - m y ≤ P.groupWidth m i) ∧
      ∃ x ∈ P.groupSet i, ∃ y ∈ P.groupSet i, m x - m y = P.groupWidth m i :=
  ⟨fun _ hx _ hy ↦ by
    have hx' := P.apply_le_groupMax hm hx
    have hy' := P.groupMin_le_apply hm hy
    rw [groupWidth_def]
    omega,
   ⟨_, P.groupMax_mem i, _, P.groupMin_mem i,
    by rw [groupWidth_def, groupMax_def, groupMin_def]⟩⟩

/-- For antitone `m`, `P.groupMax m` is antitone on `Fin P.t`. -/
theorem groupMax_antitone {m : Fin k → ℕ} (hm : Antitone m) : Antitone (P.groupMax m) := by
  intro i j hij
  rw [groupMax_def, groupMax_def]
  exact hm (P.hbd_mono.monotone (Fin.castSucc_le_castSucc_iff.mpr hij))

/-- For antitone `m`, `P.groupMin m` is antitone on `Fin P.t`. -/
theorem groupMin_antitone {m : Fin k → ℕ} (hm : Antitone m) : Antitone (P.groupMin m) := by
  intro i j hij
  rw [groupMin_def, groupMin_def]
  have hbd : P.bd i.succ ≤ P.bd j.succ :=
    P.hbd_mono.monotone (Fin.succ_le_succ_iff.mpr hij)
  exact hm (show P.bd i.succ - 1 ≤ P.bd j.succ - 1 by omega)

end GroupAPI

/-! ### 3. Greedy Stability and Merging Algorithm -/

/-- Stopping condition for the greedy colour-grouping algorithm: either a single group remains
(`P.t = 1`), or every adjacent pair of groups `(i, i + 1)` has gap strictly greater than
`4 ^ ((k - P.t + 1) * k)`. -/
def IsGreedyStable {k : ℕ} (P : ColorPartition k) (m : Fin k → ℕ) : Prop :=
  P.t = 1 ∨ ∀ (i : Fin P.t) (h : i.1 + 1 < P.t),
    4 ^ ((k - P.t + 1) * k) < P.groupMin m i - P.groupMax m ⟨i.1 + 1, h⟩

/-- Definitional equality for `ColorPartition.IsGreedyStable`. -/
theorem isGreedyStable_def {k : ℕ} (P : ColorPartition k) (m : Fin k → ℕ) :
    P.IsGreedyStable m =
      (P.t = 1 ∨ ∀ (i : Fin P.t) (h : i.1 + 1 < P.t),
        4 ^ ((k - P.t + 1) * k) < P.groupMin m i - P.groupMax m ⟨i.1 + 1, h⟩) := by
  rfl

/-- Logical characterization of `ColorPartition.IsGreedyStable`. -/
theorem isGreedyStable_iff {k : ℕ} (P : ColorPartition k) (m : Fin k → ℕ) :
    P.IsGreedyStable m ↔
      (P.t = 1 ∨ ∀ (i : Fin P.t) (h : i.1 + 1 < P.t),
        4 ^ ((k - P.t + 1) * k) < P.groupMin m i - P.groupMax m ⟨i.1 + 1, h⟩) := by
  rw [isGreedyStable_def]

/-- Under antitone `m`, `P.IsGreedyStable m` holds if and only if either `P.t = 1` or every
adjacent pair `(i, i + 1)` has elementwise `ℤ`-distance strictly exceeding
`4 ^ ((k - P.t + 1) * k)` (`eq:combination-rules`, `main.tex:L235`). -/
theorem isGreedyStable_iff_forall_natAbs_gt {k : ℕ} (P : ColorPartition k) {m : Fin k → ℕ}
    (hm : Antitone m) :
    P.IsGreedyStable m ↔
      (P.t = 1 ∨ ∀ (i : Fin P.t) (h : i.1 + 1 < P.t),
        ∀ x ∈ P.groupSet i, ∀ y ∈ P.groupSet ⟨i.1 + 1, h⟩,
          4 ^ ((k - P.t + 1) * k) < Int.natAbs ((m x : ℤ) - m y)) := by
  rw [isGreedyStable_iff]
  refine or_congr Iff.rfl ⟨fun hadj i h x hx y hy ↦ ?_, fun hall i h ↦ ?_⟩
  · have hstep := hadj i h
    have hxmin := P.groupMin_le_apply hm hx
    have hymax := P.apply_le_groupMax hm hy
    omega
  · have hlt : i < ⟨i.1 + 1, h⟩ := Nat.lt_succ_self i.1
    have hord := P.groupMax_le_groupMin_of_lt hm hlt
    have hpt := hall i h _ (P.groupMin_mem i) _ (P.groupMax_mem ⟨i.1 + 1, h⟩)
    change 4 ^ ((k - P.t + 1) * k) <
      Int.natAbs ((P.groupMin m i : ℤ) - P.groupMax m ⟨i.1 + 1, h⟩) at hpt
    omega

end ColorPartition

/-- Initial discrete partition of `Fin k` into `k` singleton groups (`t = k`, `bd i = i`). -/
def discreteColorPartition (k : ℕ) (hk : 1 ≤ k) : ColorPartition k where
  t := k
  ht := hk
  htk := le_rfl
  bd := fun i ↦ i.1
  hbd0 := rfl
  hbd_last := rfl
  hbd_mono := fun _ _ hab ↦ hab

/-- In `discreteColorPartition`, the number of groups is `k`. -/
@[simp] theorem discreteColorPartition_t (k : ℕ) (hk : 1 ≤ k) :
    (discreteColorPartition k hk).t = k := by
  rfl

/-- In `discreteColorPartition`, every group has width `0`. -/
theorem groupWidth_discreteColorPartition (k : ℕ) (hk : 1 ≤ k) (m : Fin k → ℕ)
    (i : Fin (discreteColorPartition k hk).t) :
    (discreteColorPartition k hk).groupWidth m i = 0 := by
  rw [ColorPartition.groupWidth_def, ColorPartition.groupMax_def, ColorPartition.groupMin_def]
  have hbdL : (discreteColorPartition k hk).bd i.castSucc = i.1 := by rfl
  have hbdR : (discreteColorPartition k hk).bd i.succ = i.1 + 1 := by rfl
  have h0 :
      (⟨(discreteColorPartition k hk).bd i.castSucc,
        (discreteColorPartition k hk).bd_castSucc_lt i⟩ : Fin k) =
      ⟨(discreteColorPartition k hk).bd i.succ - 1,
        (discreteColorPartition k hk).bd_succ_sub_one_lt i⟩ := by
    ext
    dsimp only
    rw [hbdL, hbdR]
    omega
  rw [h0, Nat.sub_self]

namespace ColorPartition

private lemma val_succAbove_of_lt {n : ℕ} (p : Fin (n + 1)) (i : Fin n) (h : i.1 < p.1) :
    (p.succAbove i).1 = i.1 := by
  rw [Fin.succAbove_of_castSucc_lt p i h]
  rfl

private lemma val_succAbove_of_le {n : ℕ} (p : Fin (n + 1)) (i : Fin n) (h : p.1 ≤ i.1) :
    (p.succAbove i).1 = i.1 + 1 := by
  rw [Fin.succAbove_of_le_castSucc p i h]
  rfl

/-- Merge adjacent groups `j - 1` and `j` of `P` (where `0 < j.1`) by deleting boundary
`P.bd j.castSucc`, reducing the number of groups by `1`. -/
def mergeAt {k : ℕ} (P : ColorPartition k) (j : Fin P.t) (hj : 0 < j.1) :
    ColorPartition k where
  t := P.t - 1
  ht := by have := j.isLt; omega
  htk := (Nat.sub_le P.t 1).trans P.htk
  bd := fun r ↦ P.bd (j.castSucc.succAbove (r.cast (by have := j.isLt; omega)))
  hbd0 := by
    have hlt : ((0 : Fin (P.t - 1 + 1)).cast (by have := j.isLt; omega : P.t - 1 + 1 = P.t)).1 <
        j.castSucc.1 := hj
    have harg : j.castSucc.succAbove
        ((0 : Fin (P.t - 1 + 1)).cast (by have := j.isLt; omega)) = 0 := by
      ext
      rw [val_succAbove_of_lt _ _ hlt]
      rfl
    rw [harg, P.hbd0]
  hbd_last := by
    have hle : j.castSucc.1 ≤
        ((Fin.last (P.t - 1)).cast (by have := j.isLt; omega : P.t - 1 + 1 = P.t)).1 := by
      change j.1 ≤ P.t - 1
      have := j.isLt
      omega
    have harg : j.castSucc.succAbove
        ((Fin.last (P.t - 1)).cast (by have := j.isLt; omega)) = Fin.last P.t := by
      ext
      rw [val_succAbove_of_le _ _ hle]
      change P.t - 1 + 1 = P.t
      have := j.isLt
      omega
    rw [harg, P.hbd_last]
  hbd_mono := by
    intro a b hab
    exact P.hbd_mono (Fin.strictMono_succAbove j.castSucc hab)

/-- `mergeAt` decreases `t` by `1`. -/
@[simp] theorem mergeAt_t {k : ℕ} (P : ColorPartition k) (j : Fin P.t) (hj : 0 < j.1) :
    (P.mergeAt j hj).t = P.t - 1 := by
  rfl

private lemma mergeAt_bd_castSucc {k : ℕ} (P : ColorPartition k) (j : Fin P.t) (hj : 0 < j.1)
    (r : Fin (P.t - 1)) :
    (P.mergeAt j hj).bd ((r.cast (mergeAt_t P j hj).symm).castSucc) =
      P.bd (j.castSucc.succAbove ⟨r.1, by have := r.isLt; omega⟩) := by
  rfl

private lemma mergeAt_bd_succ {k : ℕ} (P : ColorPartition k) (j : Fin P.t) (hj : 0 < j.1)
    (r : Fin (P.t - 1)) :
    (P.mergeAt j hj).bd ((r.cast (mergeAt_t P j hj).symm).succ) =
      P.bd (j.castSucc.succAbove ⟨r.1 + 1, by have := r.isLt; have := j.isLt; omega⟩) := by
  rfl

private lemma mergeAt_groupWidth_eq_of_ne {k : ℕ} (P : ColorPartition k) (m : Fin k → ℕ)
    (j : Fin P.t) (hj : 0 < j.1) {t' : ℕ} (ht' : t' + 1 = P.t) (hmt : (P.mergeAt j hj).t = t')
    (r : Fin t') (hr : r.1 ≠ j.1 - 1) :
    (P.mergeAt j hj).groupWidth m (r.cast hmt.symm) =
      P.groupWidth m (((j.cast ht'.symm).succAbove r).cast ht') := by
  have hjt : j.1 < P.t := j.isLt
  have ht'_eq : t' = P.t - 1 := hmt.symm.trans (mergeAt_t P j hj)
  have hrt : r.1 < P.t - 1 := ht'_eq ▸ r.isLt
  let r' : Fin (P.t - 1) := r.cast ht'_eq
  have hbdL0 : (P.mergeAt j hj).bd (r.cast hmt.symm).castSucc =
      (P.mergeAt j hj).bd ((r'.cast (mergeAt_t P j hj).symm).castSucc) := by
    congr 1
  have hbdR0 : (P.mergeAt j hj).bd (r.cast hmt.symm).succ =
      (P.mergeAt j hj).bd ((r'.cast (mergeAt_t P j hj).symm).succ) := by
    congr 1
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · have hr_lt_j : r.1 < j.1 := by omega
    have hr1_lt_j : r.1 + 1 < j.1 := by omega
    have hsucc_lt : ((j.cast ht'.symm).succAbove r).1 = r.1 :=
      val_succAbove_of_lt (j.cast ht'.symm) r hr_lt_j
    have hbdL : (P.mergeAt j hj).bd (r.cast hmt.symm).castSucc =
        P.bd (((j.cast ht'.symm).succAbove r).cast ht').castSucc := by
      rw [hbdL0, mergeAt_bd_castSucc]
      congr 1
      ext
      rw [val_succAbove_of_lt _ _ hr_lt_j]
      exact hsucc_lt.symm
    have hbdR : (P.mergeAt j hj).bd (r.cast hmt.symm).succ =
        P.bd (((j.cast ht'.symm).succAbove r).cast ht').succ := by
      rw [hbdR0, mergeAt_bd_succ]
      congr 1
      ext
      rw [val_succAbove_of_lt _ _ hr1_lt_j]
      change r.1 + 1 = ((j.cast ht'.symm).succAbove r).1 + 1
      rw [hsucc_lt]
    rw [groupWidth_def, groupWidth_def, groupMax_def, groupMax_def, groupMin_def, groupMin_def]
    simp only [hbdL, hbdR]
  · have hj_le_r : j.1 ≤ r.1 := by omega
    have hj_le_r1 : j.1 ≤ r.1 + 1 := by omega
    have hsucc_ge : ((j.cast ht'.symm).succAbove r).1 = r.1 + 1 :=
      val_succAbove_of_le (j.cast ht'.symm) r hj_le_r
    have hbdL : (P.mergeAt j hj).bd (r.cast hmt.symm).castSucc =
        P.bd (((j.cast ht'.symm).succAbove r).cast ht').castSucc := by
      rw [hbdL0, mergeAt_bd_castSucc]
      congr 1
      ext
      rw [val_succAbove_of_le _ _ hj_le_r]
      exact hsucc_ge.symm
    have hbdR : (P.mergeAt j hj).bd (r.cast hmt.symm).succ =
        P.bd (((j.cast ht'.symm).succAbove r).cast ht').succ := by
      rw [hbdR0, mergeAt_bd_succ]
      congr 1
      ext
      rw [val_succAbove_of_le _ _ hj_le_r1]
      change r.1 + 1 + 1 = ((j.cast ht'.symm).succAbove r).1 + 1
      rw [hsucc_ge]
    rw [groupWidth_def, groupWidth_def, groupMax_def, groupMax_def, groupMin_def, groupMin_def]
    simp only [hbdL, hbdR]

private lemma mergeAt_groupWidth_eq_of_eq {k : ℕ} (P : ColorPartition k) {m : Fin k → ℕ}
    (hm : Antitone m) (j : Fin P.t) (hj : 0 < j.1) {t' : ℕ} (hmt : (P.mergeAt j hj).t = t')
    (r : Fin t') (hr : r.1 = j.1 - 1) :
    (P.mergeAt j hj).groupWidth m (r.cast hmt.symm) =
      P.groupWidth m ⟨j.1 - 1, by have := j.isLt; omega⟩ + P.groupWidth m j +
        (P.groupMin m ⟨j.1 - 1, by have := j.isLt; omega⟩ - P.groupMax m j) := by
  have hjt : j.1 < P.t := j.isLt
  have ht'_eq : t' = P.t - 1 := hmt.symm.trans (mergeAt_t P j hj)
  have hrt : r.1 < P.t - 1 := ht'_eq ▸ r.isLt
  let r' : Fin (P.t - 1) := r.cast ht'_eq
  have hr_lt_j : r.1 < j.1 := by omega
  have hj_le_r1 : j.1 ≤ r.1 + 1 := by omega
  have hbdL0 : (P.mergeAt j hj).bd (r.cast hmt.symm).castSucc =
      (P.mergeAt j hj).bd ((r'.cast (mergeAt_t P j hj).symm).castSucc) := by
    congr 1
  have hbdR0 : (P.mergeAt j hj).bd (r.cast hmt.symm).succ =
      (P.mergeAt j hj).bd ((r'.cast (mergeAt_t P j hj).symm).succ) := by
    congr 1
  have hbdL : (P.mergeAt j hj).bd (r.cast hmt.symm).castSucc =
      P.bd (⟨j.1 - 1, by omega⟩ : Fin P.t).castSucc := by
    rw [hbdL0, mergeAt_bd_castSucc]
    congr 1
    ext
    rw [val_succAbove_of_lt _ _ hr_lt_j]
    exact hr
  have hbdR : (P.mergeAt j hj).bd (r.cast hmt.symm).succ = P.bd j.succ := by
    rw [hbdR0, mergeAt_bd_succ]
    congr 1
    ext
    rw [val_succAbove_of_le _ _ hj_le_r1]
    change r.1 + 1 + 1 = j.1 + 1
    omega
  have hmax_eq : (P.mergeAt j hj).groupMax m (r.cast hmt.symm) =
      P.groupMax m ⟨j.1 - 1, by omega⟩ := by
    simp only [groupMax_def, hbdL]
  have hmin_eq : (P.mergeAt j hj).groupMin m (r.cast hmt.symm) = P.groupMin m j := by
    simp only [groupMin_def, hbdR]
  have h1 : P.groupMin m j ≤ P.groupMax m j := P.groupMin_le_groupMax hm j
  have h2 : P.groupMax m j ≤ P.groupMin m ⟨j.1 - 1, by omega⟩ :=
    P.groupMax_le_groupMin_of_lt hm
      (show (⟨j.1 - 1, by omega⟩ : Fin P.t) < j by change j.1 - 1 < j.1; omega)
  have h3 : P.groupMin m ⟨j.1 - 1, by omega⟩ ≤ P.groupMax m ⟨j.1 - 1, by omega⟩ :=
    P.groupMin_le_groupMax hm ⟨j.1 - 1, by omega⟩
  rw [groupWidth_def, hmax_eq, hmin_eq, groupWidth_def, groupWidth_def]
  omega

/-- Merging adjacent groups `j - 1` and `j` increases the total group width by exactly the gap
`P.groupMin m ⟨j.1 - 1, ...⟩ - P.groupMax m j`. -/
theorem sum_groupWidth_mergeAt {k : ℕ} (P : ColorPartition k) {m : Fin k → ℕ}
    (hm : Antitone m) (j : Fin P.t) (hj : 0 < j.1) :
    ∑ i : Fin (P.mergeAt j hj).t, (P.mergeAt j hj).groupWidth m i =
      (∑ i : Fin P.t, P.groupWidth m i) +
        (P.groupMin m ⟨j.1 - 1, by have := j.isLt; omega⟩ - P.groupMax m j) := by
  have hjt : j.1 < P.t := j.isLt
  let t' : ℕ := P.t - 1
  have ht' : t' + 1 = P.t := by omega
  have hmt : (P.mergeAt j hj).t = t' := mergeAt_t P j hj
  let j' : Fin (t' + 1) := j.cast ht'.symm
  let r₀ : Fin t' := ⟨j.1 - 1, by omega⟩
  have hsum_term : ∀ r : Fin t', (P.mergeAt j hj).groupWidth m (r.cast hmt.symm) =
      P.groupWidth m ((j'.succAbove r).cast ht') +
        if r = r₀ then P.groupWidth m j +
          (P.groupMin m ⟨j.1 - 1, by omega⟩ - P.groupMax m j) else 0 := by
    intro r
    by_cases hrr : r = r₀
    · subst hrr
      have hsucc : (j'.succAbove r₀).cast ht' = (⟨j.1 - 1, by omega⟩ : Fin P.t) := by
        ext
        have hlt : r₀.1 < j'.1 := by change j.1 - 1 < j.1; omega
        rw [Fin.val_cast, val_succAbove_of_lt _ _ hlt]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hsucc,
        mergeAt_groupWidth_eq_of_eq P hm j hj hmt r₀ rfl, Nat.add_assoc]
    · have hne : r.1 ≠ j.1 - 1 := fun h ↦ hrr (Fin.ext h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrr), add_zero]
      exact mergeAt_groupWidth_eq_of_ne P m j hj ht' hmt r hne
  have hLHS : ∑ r : Fin t', (P.mergeAt j hj).groupWidth m (r.cast hmt.symm) =
      (∑ r : Fin t', P.groupWidth m ((j'.succAbove r).cast ht')) +
        (P.groupWidth m j + (P.groupMin m ⟨j.1 - 1, by omega⟩ - P.groupMax m j)) := by
    simp_rw [hsum_term, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsplit : ∑ i : Fin P.t, P.groupWidth m i =
      P.groupWidth m j + ∑ r : Fin t', P.groupWidth m ((j'.succAbove r).cast ht') := by
    rw [← Fin.sum_congr' (P.groupWidth m) ht']
    simpa [j'] using Fin.sum_univ_succAbove (fun x : Fin (t' + 1) ↦ P.groupWidth m (x.cast ht')) j'
  rw [← Fin.sum_congr' ((P.mergeAt j hj).groupWidth m) hmt.symm, hLHS, hsplit]
  omega

private lemma greedyLoop {k : ℕ} (P : ColorPartition k) (m : Fin k → ℕ) (hm : Antitone m)
    (hsum : ∑ i : Fin P.t, P.groupWidth m i ≤ ∑ j ∈ Finset.Icc 1 (k - P.t), 4 ^ (j * k)) :
    ∃ Q : ColorPartition k, Q.IsGreedyStable m ∧
      ∑ i : Fin Q.t, Q.groupWidth m i ≤ ∑ j ∈ Finset.Icc 1 (k - Q.t), 4 ^ (j * k) := by
  classical
  by_cases hstable : P.IsGreedyStable m
  · exact ⟨P, hstable, hsum⟩
  · rw [isGreedyStable_iff] at hstable
    push Not at hstable
    rcases hstable with ⟨ht_ne_one, i, hi_lt, hgap⟩
    let j : Fin P.t := ⟨i.1 + 1, hi_lt⟩
    have hj_pos : 0 < j.1 := Nat.succ_pos i.1
    let P' : ColorPartition k := P.mergeAt j hj_pos
    have hP't : P'.t < P.t := by
      have := P.ht
      have hmt := mergeAt_t P j hj_pos
      change P'.t = P.t - 1 at hmt
      omega
    have hsum' : ∑ r : Fin P'.t, P'.groupWidth m r ≤
        ∑ r ∈ Finset.Icc 1 (k - P'.t), 4 ^ (r * k) := by
      have hmerge := P.sum_groupWidth_mergeAt hm j hj_pos
      have hi_eq : (⟨j.1 - 1, by have := j.isLt; omega⟩ : Fin P.t) = i :=
        Fin.ext (Nat.succ_sub_one i.1)
      have hmax_eq : P.groupMax m j = P.groupMax m ⟨i.1 + 1, hi_lt⟩ := rfl
      rw [hi_eq, hmax_eq] at hmerge
      have htk := P.htk
      have h2t : 2 ≤ P.t := by omega
      have hkt : k - P'.t = k - P.t + 1 := by
        have hmt := mergeAt_t P j hj_pos
        change P'.t = P.t - 1 at hmt
        omega
      have hIcc : Finset.Icc 1 (k - P'.t) =
          insert (k - P.t + 1) (Finset.Icc 1 (k - P.t)) := by
        rw [hkt]
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : k - P.t + 1 ∉ Finset.Icc 1 (k - P.t) := by
        simp [Finset.mem_Icc]
      change ∑ r : Fin P'.t, P'.groupWidth m r ≤ _
      rw [hIcc, Finset.sum_insert hnot]
      change ∑ r : Fin (P.mergeAt j hj_pos).t, (P.mergeAt j hj_pos).groupWidth m r ≤ _
      rw [hmerge]
      omega
    exact greedyLoop P' m hm hsum'
termination_by P.t

end ColorPartition

/-- For every `k ≥ 1` and antitone `m : Fin k → ℕ`, greedy merging produces a greedy-stable
partition `P : ColorPartition k` with total width at most
`∑ j ∈ Finset.Icc 1 (k - P.t), 4 ^ (j * k)`. -/
theorem exists_greedyColorPartition {k : ℕ} (hk : 1 ≤ k) (m : Fin k → ℕ) (hm : Antitone m) :
    ∃ P : ColorPartition k, P.IsGreedyStable m ∧
      ∑ i : Fin P.t, P.groupWidth m i ≤ ∑ j ∈ Finset.Icc 1 (k - P.t), 4 ^ (j * k) := by
  refine ColorPartition.greedyLoop (discreteColorPartition k hk) m hm ?_
  have hzero : ∑ i : Fin (discreteColorPartition k hk).t,
      (discreteColorPartition k hk).groupWidth m i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ groupWidth_discreteColorPartition k hk m i
  rw [hzero]
  exact Nat.zero_le _

/-! ### 4. Geometric Width, Separation, and the `t = 1` Bound -/

/-- For `k ≥ 1` and any `ℓ : ℕ`, `∑ j ∈ Finset.Icc 1 ℓ, 4 ^ (j * k) < 2 * 4 ^ (ℓ * k)`. -/
theorem sum_pow_four_mul_lt {k : ℕ} (hk : 1 ≤ k) (ℓ : ℕ) :
    ∑ j ∈ Finset.Icc 1 ℓ, 4 ^ (j * k) < 2 * 4 ^ (ℓ * k) := by
  induction ℓ with
  | zero =>
    simp
  | succ ℓ ih =>
    have hIcc : Finset.Icc 1 (ℓ + 1) = insert (ℓ + 1) (Finset.Icc 1 ℓ) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : ℓ + 1 ∉ Finset.Icc 1 ℓ := by simp [Finset.mem_Icc]
    rw [hIcc, Finset.sum_insert hnot]
    have h4k : 4 ≤ 4 ^ k := by
      calc 4 = 4 ^ 1 := (pow_one 4).symm
        _ ≤ 4 ^ k := Nat.pow_le_pow_right (by omega) hk
    have hpow : 4 ^ ((ℓ + 1) * k) = 4 ^ k * 4 ^ (ℓ * k) := by
      rw [add_mul, one_mul, add_comm (ℓ * k) k, pow_add]
    have hstep : 2 * 4 ^ (ℓ * k) ≤ 4 ^ ((ℓ + 1) * k) := by
      rw [hpow]
      exact Nat.mul_le_mul_right _ (by omega)
    omega

/-- Any colour partition satisfying the greedy width bound has total width strictly less than
`2 * 4 ^ ((k - P.t) * k)`. -/
theorem sum_groupWidth_lt {k : ℕ} (P : ColorPartition k) (m : Fin k → ℕ)
    (hwidth : ∑ i : Fin P.t, P.groupWidth m i ≤ ∑ j ∈ Finset.Icc 1 (k - P.t), 4 ^ (j * k)) :
    ∑ i : Fin P.t, P.groupWidth m i < 2 * 4 ^ ((k - P.t) * k) :=
  lt_of_le_of_lt hwidth (sum_pow_four_mul_lt (P.ht.trans P.htk) (k - P.t))

/-- In a greedy-stable partition under antitone `m`, any two groups `i < j` have separation
`P.groupMin m i - P.groupMax m j > 4 ^ ((k - P.t + 1) * k)`. -/
theorem gap_gt_of_lt {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ}
    (hstable : P.IsGreedyStable m) (hm : Antitone m) {i j : Fin P.t} (hij : i < j) :
    4 ^ ((k - P.t + 1) * k) < P.groupMin m i - P.groupMax m j := by
  have ht_ne_one : P.t ≠ 1 := by
    have hi : i.1 < j.1 := hij
    have hj : j.1 < P.t := j.isLt
    omega
  rw [ColorPartition.isGreedyStable_iff] at hstable
  have hadj := hstable.resolve_left ht_ne_one
  have hi1 : i.1 + 1 < P.t := Nat.lt_of_le_of_lt hij j.isLt
  have hstep := hadj i hi1
  have hle : (⟨i.1 + 1, hi1⟩ : Fin P.t) ≤ j := hij
  have hmax : P.groupMax m j ≤ P.groupMax m ⟨i.1 + 1, hi1⟩ :=
    P.groupMax_antitone hm hle
  omega

/-- Elementwise separation between groups `i < j` in a greedy-stable partition under antitone
`m`: every `x ∈ P.groupSet i` and `y ∈ P.groupSet j` satisfy
`4 ^ ((k - P.t + 1) * k) < m x - m y`. -/
theorem sub_gt_of_mem_groupSet_of_lt {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ}
    (hstable : P.IsGreedyStable m) (hm : Antitone m) {i j : Fin P.t} (hij : i < j)
    {x y : Fin k} (hx : x ∈ P.groupSet i) (hy : y ∈ P.groupSet j) :
    4 ^ ((k - P.t + 1) * k) < m x - m y := by
  have hgap := gap_gt_of_lt hstable hm hij
  have hxmin := P.groupMin_le_apply hm hx
  have hymax := P.apply_le_groupMax hm hy
  omega

/-- Symmetric distance lower bound between distinct groups `i ≠ j` in a greedy-stable partition
under antitone `m`: every `x ∈ P.groupSet i` and `y ∈ P.groupSet j` satisfy
`4 ^ ((k - P.t + 1) * k) < Int.natAbs ((m x : ℤ) - m y)`. -/
theorem natAbs_sub_gt_of_mem_groupSet_of_ne {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ}
    (hstable : P.IsGreedyStable m) (hm : Antitone m) {i j : Fin P.t} (hij : i ≠ j)
    {x y : Fin k} (hx : x ∈ P.groupSet i) (hy : y ∈ P.groupSet j) :
    4 ^ ((k - P.t + 1) * k) < Int.natAbs ((m x : ℤ) - m y) := by
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have hsub := sub_gt_of_mem_groupSet_of_lt hstable hm hlt hx hy
    omega
  · have hsub := sub_gt_of_mem_groupSet_of_lt hstable hm hlt hy hx
    omega

private lemma two_mul_le_four_pow (k : ℕ) : 2 * k ≤ 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
    rw [pow_succ']
    omega

/-- When the greedy grouping algorithm terminates with a single group `P.t = 1`, the total
discrepancy `∑ x : Fin k, Int.natAbs ((m x : ℤ) - n)` is at most `4 ^ (k ^ 2)` for all
`k ≥ 1` and `n : ℕ`. -/
theorem discrepancy_le_of_t_eq_one {k n : ℕ} (hk : 1 ≤ k) {m : Fin k → ℕ}
    (hsum : ∑ x : Fin k, m x = n * k) (hm : Antitone m) {P : ColorPartition k}
    (ht : P.t = 1)
    (hwidth : ∑ i : Fin P.t, P.groupWidth m i ≤ ∑ j ∈ Finset.Icc 1 (k - 1), 4 ^ (j * k)) :
    ∑ x : Fin k, Int.natAbs ((m x : ℤ) - n) ≤ 4 ^ (k ^ 2) := by
  let i₀ : Fin P.t := ⟨0, P.ht⟩
  have hmem : ∀ x : Fin k, x ∈ P.groupSet i₀ := by
    intro x
    rw [ColorPartition.mem_groupSet_iff]
    have hbd0 : P.bd i₀.castSucc = 0 := by
      have hi0 : i₀.castSucc = 0 := Fin.ext rfl
      rw [hi0, P.hbd0]
    have hbd1 : P.bd i₀.succ = k := by
      have hi1 : i₀.succ = Fin.last P.t := Fin.ext (by change 0 + 1 = P.t; omega)
      rw [hi1, P.hbd_last]
    rw [hbd0, hbd1]
    exact ⟨Nat.zero_le _, x.isLt⟩
  have hmin_le : ∀ x : Fin k, P.groupMin m i₀ ≤ m x :=
    fun x ↦ P.groupMin_le_apply hm (hmem x)
  have hle_max : ∀ x : Fin k, m x ≤ P.groupMax m i₀ :=
    fun x ↦ P.apply_le_groupMax hm (hmem x)
  have hsum_min : k * P.groupMin m i₀ ≤ n * k := by
    calc k * P.groupMin m i₀
        = ∑ _x : Fin k, P.groupMin m i₀ := by simp [Finset.sum_const]
      _ ≤ ∑ x : Fin k, m x := Finset.sum_le_sum fun x _ ↦ hmin_le x
      _ = n * k := hsum
  have hsum_max : n * k ≤ k * P.groupMax m i₀ := by
    calc n * k
        = ∑ x : Fin k, m x := hsum.symm
      _ ≤ ∑ _x : Fin k, P.groupMax m i₀ := Finset.sum_le_sum fun x _ ↦ hle_max x
      _ = k * P.groupMax m i₀ := by simp [Finset.sum_const]
  have hmin_le_n : P.groupMin m i₀ ≤ n :=
    Nat.le_of_mul_le_mul_left (by simpa [mul_comm] using hsum_min) hk
  have hn_le_max : n ≤ P.groupMax m i₀ :=
    Nat.le_of_mul_le_mul_left (by simpa [mul_comm] using hsum_max) hk
  have hwidth_eq : ∑ i : Fin P.t, P.groupWidth m i = P.groupWidth m i₀ := by
    have h1 : ∀ i : Fin P.t, i = i₀ := fun i ↦ Fin.ext (by have := i.isLt; omega)
    rw [Finset.sum_eq_single i₀]
    · intro i _ hi
      exact absurd (h1 i) hi
    · intro hi
      exact absurd (Finset.mem_univ i₀) hi
  have hbound : P.groupWidth m i₀ ≤ 2 * 4 ^ ((k - 1) * k) := by
    rw [← hwidth_eq]
    exact le_of_lt (lt_of_le_of_lt hwidth (sum_pow_four_mul_lt hk (k - 1)))
  have hterm : ∀ x : Fin k, Int.natAbs ((m x : ℤ) - n) ≤ P.groupWidth m i₀ := by
    intro x
    have hx1 := hmin_le x
    have hx2 := hle_max x
    rw [ColorPartition.groupWidth_def]
    omega
  have hdisc_le : ∑ x : Fin k, Int.natAbs ((m x : ℤ) - n) ≤ k * P.groupWidth m i₀ := by
    calc ∑ x : Fin k, Int.natAbs ((m x : ℤ) - n)
        ≤ ∑ _x : Fin k, P.groupWidth m i₀ := Finset.sum_le_sum fun x _ ↦ hterm x
      _ = k * P.groupWidth m i₀ := by simp [Finset.sum_const]
  have hexp : k + (k - 1) * k = k ^ 2 := by
    calc k + (k - 1) * k = 1 * k + (k - 1) * k := by rw [one_mul]
      _ = (1 + (k - 1)) * k := (add_mul 1 (k - 1) k).symm
      _ = k * k := by rw [show 1 + (k - 1) = k by omega]
      _ = k ^ 2 := (sq k).symm
  calc ∑ x : Fin k, Int.natAbs ((m x : ℤ) - n)
      ≤ k * P.groupWidth m i₀ := hdisc_le
    _ ≤ k * (2 * 4 ^ ((k - 1) * k)) := Nat.mul_le_mul_left k hbound
    _ = 2 * k * 4 ^ ((k - 1) * k) := by rw [Nat.mul_left_comm, Nat.mul_assoc]
    _ ≤ 4 ^ k * 4 ^ ((k - 1) * k) := Nat.mul_le_mul_right _ (two_mul_le_four_pow k)
    _ = 4 ^ (k + (k - 1) * k) := (pow_add 4 k ((k - 1) * k)).symm
    _ = 4 ^ (k ^ 2) := by rw [hexp]

end Papers.arxiv_2410_07993
