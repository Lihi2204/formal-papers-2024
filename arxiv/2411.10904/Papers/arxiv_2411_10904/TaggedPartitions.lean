module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Neuberger, Nándor Sieben, James W.
   Swift, "Invariant Polydiagonal Subspaces of Matrices and Constraint Programming",
   arXiv:2411.10904, https://arxiv.org/abs/2411.10904. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2411_10904.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tagged Partitions, Coloring Vectors, and Polydiagonal Subspaces

This module formalizes the correspondence between coloring vectors in $\mathbb{Z}^n$, tagged
partitions of $\mathrm{Fin}\ n$, and polydiagonal (synchrony and anti-synchrony) subspaces of
$\mathbb{R}^n$ from Section 3 of Neuberger, Sieben, and Swift, *Invariant Polydiagonal Subspaces
of Matrices and Constraint Programming* (`arXiv:2411.10904`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_10904.taggedPartitionOfVec_fixed_point_iff`,
  `Papers.arxiv_2411_10904.taggedPartitionOfVec_not_fixed_of_ne_zero`: fixed-point
  characterization of the partial involution on $\mathcal{P}_c$.
- `Papers.arxiv_2411_10904.blockMin`,
  `Papers.arxiv_2411_10904.TaggedPartition.qSet`,
  `Papers.arxiv_2411_10904.TaggedPartition.posMinFinset`,
  `Papers.arxiv_2411_10904.TaggedPartition.posBlockOrder`,
  `Papers.arxiv_2411_10904.TaggedPartition.posRank`,
  `Papers.arxiv_2411_10904.coloringVecOfTaggedPartition`: inverse map $\mathcal{P} \mapsto c$
  ordering $\mathcal{P} \setminus \mathcal{Q}$ by increasing minimum element.
- `Papers.arxiv_2411_10904.isColoringVec_coloringVecOfTaggedPartition`,
  `Papers.arxiv_2411_10904.taggedPartitionOfVec_coloringVecOfTaggedPartition`,
  `Papers.arxiv_2411_10904.coloringVecOfTaggedPartition_taggedPartitionOfVec`,
  `Papers.arxiv_2411_10904.coloringVecEquivTaggedPartition`,
  `Papers.arxiv_2411_10904.bijective_taggedPartitionOfVec`: bijection between coloring vectors
  and tagged partitions.
- `Papers.arxiv_2411_10904.polydiagonalSubspace_injective`,
  `Papers.arxiv_2411_10904.coloringVecEquivPolydiagonalSubspace`: injectivity of
  $\mathcal{P} \mapsto \Delta_{\mathcal{P}}$ and bijection between coloring vectors and
  polydiagonal subspaces.
- `Papers.arxiv_2411_10904.example3_8_partition`: explicit 5-vertex anti-synchrony tagged
  partition with coloring vector $(1, 0, 2, 1, -1)$.
- `Papers.arxiv_2411_10904.isSynchronyColoringVec_iff_isColoringVec_and_isSynchrony`,
  `Papers.arxiv_2411_10904.isSynchronyColoringVec_iff_all_pos`,
  `Papers.arxiv_2411_10904.isSynchronySubspace_colorPolydiagonalSubspace_iff`,
  `Papers.arxiv_2411_10904.isAntiSynchronySubspace_colorPolydiagonalSubspace_iff`:
  characterizations of synchrony and anti-synchrony coloring vectors and subspaces.
- `Papers.arxiv_2411_10904.example3_10_partition`: explicit 5-vertex synchrony tagged partition
  with coloring vector $(1, 2, 2, 1, 3)$.

## Source correspondence

- Proposition 3.6 (`poly.tex:219-231`): `taggedPartitionOfVec_fixed_point_iff`,
  `taggedPartitionOfVec_not_fixed_of_ne_zero`
- Proposition 3.7 (`\label{prop:c_to_Pc}`, `poly.tex:233-251`): `coloringVecOfTaggedPartition`,
  `isColoringVec_coloringVecOfTaggedPartition`,
  `taggedPartitionOfVec_coloringVecOfTaggedPartition`,
  `coloringVecOfTaggedPartition_taggedPartitionOfVec`,
  `coloringVecEquivTaggedPartition`, `bijective_taggedPartitionOfVec`
- Bijection with polydiagonal subspaces (`poly.tex:253-256`): `polydiagonalSubspace_injective`,
  `coloringVecEquivPolydiagonalSubspace`
- Example 3.8 (`\label{ex:cPbijection}`, `poly.tex:258-271`): `example3_8_partition`,
  `taggedPartitionOfVec_example3_8`, `coloringVecOfTaggedPartition_example3_8`,
  `mem_polydiagonalSubspace_example3_8_iff`
- Proposition 3.9 and synchrony/anti-synchrony prose (`poly.tex:275-283, 297-298`):
  `isSynchronyColoringVec_iff_isColoringVec_and_isSynchrony`,
  `isSynchronyColoringVec_iff_all_pos`,
  `isSynchronySubspace_colorPolydiagonalSubspace_iff`,
  `isAntiSynchronySubspace_colorPolydiagonalSubspace_iff`
- Example 3.10 (`\label{ex:cSynchrony}`, `poly.tex:285-295`): `example3_10_partition`,
  `taggedPartitionOfVec_example3_10`, `coloringVecOfTaggedPartition_example3_10`,
  `isSynchronyColoringVec_example3_10`, `mem_polydiagonalSubspace_example3_10_iff`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_10904

variable {n : ℕ}

/-! ### Fixed points of the induced partial involution -/

/-- If `c i ≠ 0`, then the color class `[i]_c` is not a fixed point of the partial involution on
`taggedPartitionOfVec c`. -/
theorem taggedPartitionOfVec_not_fixed_of_ne_zero (c : Fin n → ℤ) {i : Fin n} (hci : c i ≠ 0) :
    (taggedPartitionOfVec c).star (colorClass c i) ≠ colorClass c i := by
  intro hfix
  rw [taggedPartitionOfVec_star, colorStar_colorClass] at hfix
  have hi : i ∈ colorClassStar c i := hfix.symm ▸ mem_colorClass_self c i
  rw [mem_colorClassStar_iff] at hi
  omega

/-- A block `A` in the involution domain of `taggedPartitionOfVec c` is a fixed point of the
partial involution if and only if `A = {i : Fin n | c i = 0}`. -/
theorem taggedPartitionOfVec_fixed_point_iff (c : Fin n → ℤ) {A : Set (Fin n)}
    (hA : A ∈ (taggedPartitionOfVec c).dom) :
    (taggedPartitionOfVec c).star A = A ↔ A = {i : Fin n | c i = 0} := by
  rw [taggedPartitionOfVec_dom, mem_colorDom_iff, mem_colorParts_iff] at hA
  obtain ⟨⟨i, rfl⟩, _⟩ := hA
  rw [taggedPartitionOfVec_star, colorStar_colorClass]
  constructor
  · intro hfix
    have hi : i ∈ colorClassStar c i := hfix.symm ▸ mem_colorClass_self c i
    rw [mem_colorClassStar_iff] at hi
    have hci : c i = 0 := by omega
    ext j
    simp only [mem_colorClass_iff, Set.mem_ofPred_eq, hci, eq_comm]
  · intro hzero
    have hi : i ∈ ({j : Fin n | c j = 0} : Set (Fin n)) := hzero ▸ mem_colorClass_self c i
    have hci : c i = 0 := hi
    ext j
    simp only [mem_colorClassStar_iff, mem_colorClass_iff, hci, neg_zero, eq_comm]

/-! ### Minimum elements of partition blocks and the inverse map -/

/-- Every block of a tagged partition is nonempty. -/
theorem TaggedPartition.nonempty_of_mem_parts (P : TaggedPartition n) {A : Set (Fin n)}
    (hA : A ∈ P.parts) : A.Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun h ↦ P.isPartition.1 (h ▸ hA)

/-- Every block in the involution domain of a tagged partition is nonempty. -/
theorem TaggedPartition.nonempty_of_mem_dom (P : TaggedPartition n) {A : Set (Fin n)}
    (hA : A ∈ P.dom) : A.Nonempty :=
  P.nonempty_of_mem_parts (P.dom_subset hA)

/-- The minimum element of a nonempty subset of `Fin n`, computed via `Finset.min'`. -/
noncomputable def blockMin (A : Set (Fin n)) (hA : A.Nonempty) : Fin n := by
  classical
  exact (Finset.univ.filter (· ∈ A)).min' (by
    obtain ⟨i, hi⟩ := hA
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)

/-- The minimum element of a nonempty subset of `Fin n` belongs to the subset. -/
theorem blockMin_mem (A : Set (Fin n)) (hA : A.Nonempty) : blockMin A hA ∈ A := by
  classical
  have hmem := Finset.min'_mem (Finset.univ.filter (· ∈ A)) (by
    obtain ⟨i, hi⟩ := hA
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
  exact (Finset.mem_filter.mp hmem).2

/-- The minimum element of a nonempty subset of `Fin n` is at most every element of the subset. -/
theorem blockMin_le {A : Set (Fin n)} (hA : A.Nonempty) {i : Fin n} (hi : i ∈ A) :
    blockMin A hA ≤ i := by
  classical
  exact Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- Characterization of `blockMin A hA` as the unique least element of `A`. -/
theorem eq_blockMin_iff {A : Set (Fin n)} (hA : A.Nonempty) {i : Fin n} :
    i = blockMin A hA ↔ i ∈ A ∧ ∀ j ∈ A, i ≤ j :=
  ⟨fun h ↦ h ▸ ⟨blockMin_mem A hA, fun _ hj ↦ blockMin_le hA hj⟩,
    fun ⟨hi, hle⟩ ↦ le_antisymm (hle _ (blockMin_mem A hA)) (blockMin_le hA hi)⟩

/-- The equivalence class of the minimum element of a block `A ∈ P.parts` is `A`. -/
theorem TaggedPartition.classOf_blockMin (P : TaggedPartition n) {A : Set (Fin n)}
    (hA : A ∈ P.parts) :
    P.classOf (blockMin A (P.nonempty_of_mem_parts hA)) = A :=
  P.classOf_eq_of_mem hA (blockMin_mem A (P.nonempty_of_mem_parts hA))

/-- Distinct blocks of a tagged partition have distinct minimum elements. -/
theorem TaggedPartition.eq_of_blockMin_eq (P : TaggedPartition n) {A B : Set (Fin n)}
    (hA : A ∈ P.parts) (hB : B ∈ P.parts)
    (h : blockMin A (P.nonempty_of_mem_parts hA) = blockMin B (P.nonempty_of_mem_parts hB)) :
    A = B := by
  rw [← P.classOf_blockMin hA, ← P.classOf_blockMin hB, h]

/-- The set $\mathcal{Q} = \{A \in \tilde{\mathcal{P}} \mid \min(A^*) \le \min(A)\}$ of blocks in
the partial involution domain whose image has minimum at most their own minimum. -/
noncomputable def TaggedPartition.qSet (P : TaggedPartition n) : Set (Set (Fin n)) :=
  {A : Set (Fin n) | ∃ hA : A ∈ P.dom,
    blockMin (P.star A) (P.nonempty_of_mem_dom (P.star_mem A hA)) ≤
      blockMin A (P.nonempty_of_mem_dom hA)}

theorem TaggedPartition.qSet_def (P : TaggedPartition n) :
    P.qSet = {A : Set (Fin n) | ∃ hA : A ∈ P.dom,
      blockMin (P.star A) (P.nonempty_of_mem_dom (P.star_mem A hA)) ≤
        blockMin A (P.nonempty_of_mem_dom hA)} := by
  rfl

@[simp]
theorem TaggedPartition.mem_qSet_iff (P : TaggedPartition n) (A : Set (Fin n)) :
    A ∈ P.qSet ↔ ∃ hA : A ∈ P.dom,
      blockMin (P.star A) (P.nonempty_of_mem_dom (P.star_mem A hA)) ≤
        blockMin A (P.nonempty_of_mem_dom hA) :=
  Iff.rfl

/-- Any fixed point of `P.star` in `P.dom` belongs to `P.qSet`. -/
theorem TaggedPartition.mem_qSet_of_star_eq_self (P : TaggedPartition n) {A : Set (Fin n)}
    (hA : A ∈ P.dom) (hfix : P.star A = A) : A ∈ P.qSet :=
  ⟨hA, by simp [hfix]⟩

private theorem TaggedPartition.blockMin_star_lt_of_mem_qSet_of_ne (P : TaggedPartition n)
    {A : Set (Fin n)} (hQ : A ∈ P.qSet) (hne : P.star A ≠ A) :
    blockMin (P.star A) (P.nonempty_of_mem_dom (P.star_mem A hQ.1)) <
      blockMin A (P.nonempty_of_mem_dom hQ.1) :=
  lt_of_le_of_ne hQ.2 fun heq ↦
    hne (P.eq_of_blockMin_eq (P.dom_subset (P.star_mem A hQ.1)) (P.dom_subset hQ.1) heq)

private theorem TaggedPartition.star_not_mem_qSet_of_mem_qSet_of_ne (P : TaggedPartition n)
    {A : Set (Fin n)} (hQ : A ∈ P.qSet) (hne : P.star A ≠ A) :
    P.star A ∉ P.qSet := by
  have hlt := P.blockMin_star_lt_of_mem_qSet_of_ne hQ hne
  rintro ⟨hstarA, hle⟩
  have hinv : P.star (P.star A) = A := P.star_involutive A hQ.1
  have hle' : blockMin A (P.nonempty_of_mem_dom hQ.1) ≤
      blockMin (P.star A) (P.nonempty_of_mem_dom hstarA) := by
    simpa [hinv] using hle
  exact not_lt_of_ge hle' hlt

private theorem TaggedPartition.star_mem_qSet_of_mem_dom_of_not_mem_qSet (P : TaggedPartition n)
    {A : Set (Fin n)} (hA : A ∈ P.dom) (hnotQ : A ∉ P.qSet) :
    P.star A ∈ P.qSet := by
  have hlt : blockMin A (P.nonempty_of_mem_dom hA) <
      blockMin (P.star A) (P.nonempty_of_mem_dom (P.star_mem A hA)) :=
    lt_of_not_ge fun hle ↦ hnotQ ⟨hA, hle⟩
  refine ⟨P.star_mem A hA, ?_⟩
  have hinv : P.star (P.star A) = A := P.star_involutive A hA
  simpa [hinv] using le_of_lt hlt

/-- The finite set of minimum elements of the blocks in $\mathcal{P} \setminus \mathcal{Q}$. -/
noncomputable def TaggedPartition.posMinFinset (P : TaggedPartition n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i : Fin n ↦
    P.classOf i ∉ P.qSet ∧ i = blockMin (P.classOf i) (P.classOf_nonempty i)

@[simp]
theorem TaggedPartition.mem_posMinFinset_iff (P : TaggedPartition n) (i : Fin n) :
    i ∈ P.posMinFinset ↔
      P.classOf i ∉ P.qSet ∧ i = blockMin (P.classOf i) (P.classOf_nonempty i) := by
  classical
  simp [posMinFinset]

private theorem TaggedPartition.blockMin_mem_posMinFinset (P : TaggedPartition n)
    {A : Set (Fin n)} (hA : A ∈ P.parts) (hnotQ : A ∉ P.qSet) :
    blockMin A (P.nonempty_of_mem_parts hA) ∈ P.posMinFinset := by
  rw [mem_posMinFinset_iff]
  have hcls : P.classOf (blockMin A (P.nonempty_of_mem_parts hA)) = A := P.classOf_blockMin hA
  exact ⟨by rwa [hcls], by simp [hcls]⟩

/-- The ordered sequence $(A_1, \ldots, A_d)$ of blocks in $\mathcal{P} \setminus \mathcal{Q}$
listed in strictly increasing order of their minimum elements. -/
noncomputable def TaggedPartition.posBlockOrder (P : TaggedPartition n)
    (k : Fin P.posMinFinset.card) : Set (Fin n) :=
  P.classOf (P.posMinFinset.orderEmbOfFin rfl k)

theorem TaggedPartition.posBlockOrder_def (P : TaggedPartition n) :
    P.posBlockOrder = fun k ↦ P.classOf (P.posMinFinset.orderEmbOfFin rfl k) := by
  rfl

@[simp]
theorem TaggedPartition.posBlockOrder_apply (P : TaggedPartition n)
    (k : Fin P.posMinFinset.card) :
    P.posBlockOrder k = P.classOf (P.posMinFinset.orderEmbOfFin rfl k) := by
  rfl

/-- Every block in `P.posBlockOrder` belongs to `P.parts \ P.qSet`. -/
theorem TaggedPartition.posBlockOrder_mem_sdiff (P : TaggedPartition n)
    (k : Fin P.posMinFinset.card) :
    P.posBlockOrder k ∈ P.parts \ P.qSet := by
  have hm := (P.mem_posMinFinset_iff _).mp (Finset.orderEmbOfFin_mem P.posMinFinset rfl k)
  exact ⟨P.classOf_mem_parts _, hm.1⟩

/-- The minimum element of `P.posBlockOrder k` is `P.posMinFinset.orderEmbOfFin rfl k`. -/
theorem TaggedPartition.blockMin_posBlockOrder (P : TaggedPartition n)
    (k : Fin P.posMinFinset.card) :
    blockMin (P.posBlockOrder k) (P.nonempty_of_mem_parts (P.posBlockOrder_mem_sdiff k).1) =
      P.posMinFinset.orderEmbOfFin rfl k :=
  ((P.mem_posMinFinset_iff _).mp (Finset.orderEmbOfFin_mem P.posMinFinset rfl k)).2.symm

/-- The blocks in `P.posBlockOrder` have strictly increasing minimum elements. -/
theorem TaggedPartition.posBlockOrder_strictMono (P : TaggedPartition n)
    {r s : Fin P.posMinFinset.card} (hrs : r < s) :
    blockMin (P.posBlockOrder r) (P.nonempty_of_mem_parts (P.posBlockOrder_mem_sdiff r).1) <
      blockMin (P.posBlockOrder s) (P.nonempty_of_mem_parts (P.posBlockOrder_mem_sdiff s).1) := by
  rw [P.blockMin_posBlockOrder r, P.blockMin_posBlockOrder s]
  exact (P.posMinFinset.orderEmbOfFin rfl).strictMono hrs

/-- The range of `P.posBlockOrder` is precisely $\mathcal{P} \setminus \mathcal{Q}$. -/
theorem TaggedPartition.range_posBlockOrder (P : TaggedPartition n) :
    Set.range P.posBlockOrder = P.parts \ P.qSet := by
  ext A
  constructor
  · rintro ⟨k, rfl⟩
    exact P.posBlockOrder_mem_sdiff k
  · rintro ⟨hA, hnotQ⟩
    have hm : blockMin A (P.nonempty_of_mem_parts hA) ∈ (P.posMinFinset : Set (Fin n)) :=
      P.blockMin_mem_posMinFinset hA hnotQ
    rw [← Finset.range_orderEmbOfFin P.posMinFinset rfl] at hm
    obtain ⟨k, hk⟩ := hm
    exact ⟨k, by rw [posBlockOrder_apply, hk, P.classOf_blockMin hA]⟩

/-- The 1-based rank of an index `m : Fin n` among the minimum elements of blocks in
$\mathcal{P} \setminus \mathcal{Q}$. -/
noncomputable def TaggedPartition.posRank (P : TaggedPartition n) (m : Fin n) : ℤ :=
  ((P.posMinFinset.filter (· ≤ m)).card : ℤ)

theorem TaggedPartition.posRank_def (P : TaggedPartition n) (m : Fin n) :
    P.posRank m = ((P.posMinFinset.filter (· ≤ m)).card : ℤ) := by
  rfl

private theorem posRank_pos (P : TaggedPartition n) {m : Fin n} (hm : m ∈ P.posMinFinset) :
    1 ≤ P.posRank m := by
  have hcard : 0 < (P.posMinFinset.filter (· ≤ m)).card :=
    Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨hm, le_refl m⟩⟩
  rw [TaggedPartition.posRank_def]
  omega

private theorem posRank_strictMono (P : TaggedPartition n) {m₁ m₂ : Fin n}
    (hm₂ : m₂ ∈ P.posMinFinset) (hlt : m₁ < m₂) :
    P.posRank m₁ < P.posRank m₂ := by
  have hss : P.posMinFinset.filter (· ≤ m₁) ⊂ P.posMinFinset.filter (· ≤ m₂) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
    · rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, le_trans hx.2 (le_of_lt hlt)⟩
    · have h2 : m₂ ∈ P.posMinFinset.filter (· ≤ m₂) := Finset.mem_filter.mpr ⟨hm₂, le_refl m₂⟩
      rw [← heq, Finset.mem_filter] at h2
      exact not_lt_of_ge h2.2 hlt
  have hcard := Finset.card_lt_card hss
  rw [TaggedPartition.posRank_def, TaggedPartition.posRank_def]
  omega

private theorem posRank_injOn (P : TaggedPartition n) {m₁ m₂ : Fin n}
    (hm₁ : m₁ ∈ P.posMinFinset) (hm₂ : m₂ ∈ P.posMinFinset)
    (heq : P.posRank m₁ = P.posRank m₂) : m₁ = m₂ := by
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · exact False.elim ((ne_of_lt (posRank_strictMono P hm₂ hlt)) heq)
  · rfl
  · exact False.elim ((ne_of_gt (posRank_strictMono P hm₁ hgt)) heq)

private theorem posRank_orderEmbOfFin (P : TaggedPartition n) (k : Fin P.posMinFinset.card) :
    P.posRank (P.posMinFinset.orderEmbOfFin rfl k) = (k.val : ℤ) + 1 := by
  let e := P.posMinFinset.orderEmbOfFin rfl
  have hset : P.posMinFinset.filter (· ≤ e k) = (Finset.Iic k).image e := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iic]
    constructor
    · rintro ⟨hx, hle⟩
      have hx' : x ∈ (P.posMinFinset : Set (Fin n)) := hx
      rw [← Finset.range_orderEmbOfFin P.posMinFinset rfl] at hx'
      obtain ⟨j, rfl⟩ := hx'
      exact ⟨j, e.le_iff_le.mp hle, rfl⟩
    · rintro ⟨j, hjk, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem P.posMinFinset rfl j, e.monotone hjk⟩
  rw [TaggedPartition.posRank_def]
  change ((P.posMinFinset.filter (· ≤ e k)).card : ℤ) = (k.val : ℤ) + 1
  rw [hset, Finset.card_image_of_injective _ e.injective, Fin.card_Iic]
  omega

private theorem exists_lt_posRank_eq (P : TaggedPartition n) {m : Fin n}
    (hm : m ∈ P.posMinFinset) {r : ℤ} (hr : 1 ≤ r) (heq : P.posRank m = r + 1) :
    ∃ m' ∈ P.posMinFinset, m' < m ∧ P.posRank m' = r := by
  have hm' : m ∈ (P.posMinFinset : Set (Fin n)) := hm
  rw [← Finset.range_orderEmbOfFin P.posMinFinset rfl] at hm'
  obtain ⟨k, rfl⟩ := hm'
  have hk : P.posRank (P.posMinFinset.orderEmbOfFin rfl k) = (k.val : ℤ) + 1 :=
    posRank_orderEmbOfFin P k
  have hkval : (k.val : ℤ) = r := by omega
  let k' : Fin P.posMinFinset.card := ⟨k.val - 1, by omega⟩
  refine ⟨P.posMinFinset.orderEmbOfFin rfl k', Finset.orderEmbOfFin_mem P.posMinFinset rfl k',
    (P.posMinFinset.orderEmbOfFin rfl).strictMono (show k' < k by change k.val - 1 < k.val; omega),
    ?_⟩
  rw [posRank_orderEmbOfFin P k']
  change ((k.val - 1 : ℕ) : ℤ) + 1 = r
  omega

/-- The inverse map assigning a coloring vector $c \in \mathbb{Z}^n$ to a tagged partition
$\mathcal{P}$ of $\mathrm{Fin}\ n$:
- $c_i = 0$ if $[i] = A_0$ is the fixed point of `P.star`;
- $c_i = k$ if $[i] = A_k \in \mathcal{P} \setminus \mathcal{Q}$ (ordered by increasing minimum);
- $c_i = -k$ if $[i] \in \mathcal{Q} \setminus \{A_0\}$ with $[i]^* = A_k$. -/
noncomputable def coloringVecOfTaggedPartition (P : TaggedPartition n) : Fin n → ℤ := by
  classical
  exact fun i ↦
    if _hfix : P.classOf i ∈ P.dom ∧ P.star (P.classOf i) = P.classOf i then
      0
    else if hQ : P.classOf i ∈ P.qSet then
      -P.posRank (blockMin (P.star (P.classOf i))
        (P.nonempty_of_mem_dom (P.star_mem _ hQ.1)))
    else
      P.posRank (blockMin (P.classOf i) (P.classOf_nonempty i))

private theorem coloringVecOfTaggedPartition_eq_of_classOf_eq (P : TaggedPartition n)
    {i j : Fin n} (hij : P.classOf i = P.classOf j) :
    coloringVecOfTaggedPartition P i = coloringVecOfTaggedPartition P j := by
  classical
  simp only [coloringVecOfTaggedPartition, hij]

private theorem coloringVecOfTaggedPartition_eq_zero_of_fix (P : TaggedPartition n)
    {i : Fin n} (hdom : P.classOf i ∈ P.dom) (hfix : P.star (P.classOf i) = P.classOf i) :
    coloringVecOfTaggedPartition P i = 0 := by
  classical
  simp only [coloringVecOfTaggedPartition, hdom, hfix, and_self, ↓reduceDIte]

private theorem coloringVecOfTaggedPartition_eq_posRank (P : TaggedPartition n)
    {i : Fin n} (hnotQ : P.classOf i ∉ P.qSet) :
    coloringVecOfTaggedPartition P i =
      P.posRank (blockMin (P.classOf i) (P.classOf_nonempty i)) := by
  classical
  have hnotfix : ¬ (P.classOf i ∈ P.dom ∧ P.star (P.classOf i) = P.classOf i) :=
    fun ⟨hdom, hfix⟩ ↦ hnotQ (P.mem_qSet_of_star_eq_self hdom hfix)
  simp only [coloringVecOfTaggedPartition, hnotfix, hnotQ, ↓reduceDIte]

private theorem coloringVecOfTaggedPartition_eq_neg_posRank (P : TaggedPartition n)
    {i : Fin n} (hQ : P.classOf i ∈ P.qSet) (hne : P.star (P.classOf i) ≠ P.classOf i) :
    coloringVecOfTaggedPartition P i =
      -P.posRank (blockMin (P.star (P.classOf i))
        (P.nonempty_of_mem_dom (P.star_mem _ hQ.1))) := by
  classical
  have hnotfix : ¬ (P.classOf i ∈ P.dom ∧ P.star (P.classOf i) = P.classOf i) :=
    fun ⟨_, hfix⟩ ↦ hne hfix
  simp only [coloringVecOfTaggedPartition, hnotfix, hQ, ↓reduceDIte]

/-- For a block $A_k = \mathrm{posBlockOrder}\ P\ r \in \mathcal{P} \setminus \mathcal{Q}$,
every index $i \in A_k$ receives the positive label $r + 1$. -/
theorem coloringVecOfTaggedPartition_of_posBlockOrder (P : TaggedPartition n)
    (r : Fin P.posMinFinset.card) {i : Fin n} (hi : P.classOf i = P.posBlockOrder r) :
    coloringVecOfTaggedPartition P i = (r.val : ℤ) + 1 := by
  have hnotQ : P.classOf i ∉ P.qSet := hi ▸ (P.posBlockOrder_mem_sdiff r).2
  rw [coloringVecOfTaggedPartition_eq_posRank P hnotQ]
  have hmin : blockMin (P.classOf i) (P.classOf_nonempty i) =
      P.posMinFinset.orderEmbOfFin rfl r := by
    simpa [hi] using P.blockMin_posBlockOrder r
  rw [hmin, posRank_orderEmbOfFin]

private theorem coloringVecOfTaggedPartition_eq_zero_iff (P : TaggedPartition n) (i : Fin n) :
    coloringVecOfTaggedPartition P i = 0 ↔
      P.classOf i ∈ P.dom ∧ P.star (P.classOf i) = P.classOf i := by
  refine ⟨fun h0 ↦ ?_, fun ⟨hdom, hfix⟩ ↦ coloringVecOfTaggedPartition_eq_zero_of_fix P hdom hfix⟩
  by_cases hfix : P.classOf i ∈ P.dom ∧ P.star (P.classOf i) = P.classOf i
  · exact hfix
  · by_cases hQ : P.classOf i ∈ P.qSet
    · have hne : P.star (P.classOf i) ≠ P.classOf i := fun h ↦ hfix ⟨hQ.1, h⟩
      rw [coloringVecOfTaggedPartition_eq_neg_posRank P hQ hne] at h0
      have hpos := posRank_pos P (P.blockMin_mem_posMinFinset (P.dom_subset (P.star_mem _ hQ.1))
        (P.star_not_mem_qSet_of_mem_qSet_of_ne hQ hne))
      omega
    · rw [coloringVecOfTaggedPartition_eq_posRank P hQ] at h0
      have hpos := posRank_pos P (P.blockMin_mem_posMinFinset (P.classOf_mem_parts i) hQ)
      omega

private theorem coloringVecOfTaggedPartition_pos_iff (P : TaggedPartition n) (i : Fin n) :
    0 < coloringVecOfTaggedPartition P i ↔ P.classOf i ∉ P.qSet := by
  constructor
  · intro hpos hQ
    by_cases hfix : P.star (P.classOf i) = P.classOf i
    · rw [coloringVecOfTaggedPartition_eq_zero_of_fix P hQ.1 hfix] at hpos; omega
    · rw [coloringVecOfTaggedPartition_eq_neg_posRank P hQ hfix] at hpos
      have hr := posRank_pos P (P.blockMin_mem_posMinFinset (P.dom_subset (P.star_mem _ hQ.1))
        (P.star_not_mem_qSet_of_mem_qSet_of_ne hQ hfix))
      omega
  · intro hnotQ
    rw [coloringVecOfTaggedPartition_eq_posRank P hnotQ]
    have hr := posRank_pos P (P.blockMin_mem_posMinFinset (P.classOf_mem_parts i) hnotQ)
    omega

private theorem coloringVecOfTaggedPartition_neg_iff (P : TaggedPartition n) (i : Fin n) :
    coloringVecOfTaggedPartition P i < 0 ↔
      P.classOf i ∈ P.qSet ∧ P.star (P.classOf i) ≠ P.classOf i := by
  constructor
  · intro hneg
    by_cases hQ : P.classOf i ∈ P.qSet
    · refine ⟨hQ, fun hfix ↦ ?_⟩
      rw [coloringVecOfTaggedPartition_eq_zero_of_fix P hQ.1 hfix] at hneg; omega
    · have hpos := (coloringVecOfTaggedPartition_pos_iff P i).mpr hQ; omega
  · rintro ⟨hQ, hne⟩
    rw [coloringVecOfTaggedPartition_eq_neg_posRank P hQ hne]
    have hr := posRank_pos P (P.blockMin_mem_posMinFinset (P.dom_subset (P.star_mem _ hQ.1))
      (P.star_not_mem_qSet_of_mem_qSet_of_ne hQ hne))
    omega

/-- The vector `coloringVecOfTaggedPartition P` is always a coloring vector. -/
theorem isColoringVec_coloringVecOfTaggedPartition (P : TaggedPartition n) :
    IsColoringVec (coloringVecOfTaggedPartition P) := by
  rw [isColoringVec_iff_first_nonzero_and_preceded]
  refine ⟨?_, ?_, ?_⟩
  · intro i hne hprev
    have hnotQ : P.classOf i ∉ P.qSet := by
      intro hQ
      have hne_star : P.star (P.classOf i) ≠ P.classOf i :=
        fun hfix ↦ hne (coloringVecOfTaggedPartition_eq_zero_of_fix P hQ.1 hfix)
      let j := blockMin (P.star (P.classOf i)) (P.nonempty_of_mem_dom (P.star_mem _ hQ.1))
      have hjlt : j < i := lt_of_lt_of_le (P.blockMin_star_lt_of_mem_qSet_of_ne hQ hne_star)
        (blockMin_le (P.classOf_nonempty i) (P.mem_classOf_self i))
      have hj0 := hprev j hjlt
      have hjpos : 0 < coloringVecOfTaggedPartition P j := by
        rw [coloringVecOfTaggedPartition_pos_iff,
          P.classOf_blockMin (P.dom_subset (P.star_mem _ hQ.1))]
        exact P.star_not_mem_qSet_of_mem_qSet_of_ne hQ hne_star
      omega
    have hmin_eq : blockMin (P.classOf i) (P.classOf_nonempty i) = i := by
      apply le_antisymm (blockMin_le (P.classOf_nonempty i) (P.mem_classOf_self i))
      by_contra hlt
      have h0 := hprev _ (lt_of_not_ge hlt)
      rw [coloringVecOfTaggedPartition_eq_of_classOf_eq P
        (P.classOf_blockMin (P.classOf_mem_parts i))] at h0
      exact hne h0
    rw [coloringVecOfTaggedPartition_eq_posRank P hnotQ, hmin_eq]
    have hfilter : P.posMinFinset.filter (· ≤ i) = {i} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hm, hle⟩
        rcases eq_or_lt_of_le hle with rfl | hmlt
        · rfl
        · have hm0 := hprev m hmlt
          have hmpos : 0 < coloringVecOfTaggedPartition P m :=
            (coloringVecOfTaggedPartition_pos_iff P m).mpr ((P.mem_posMinFinset_iff m).mp hm).1
          omega
      · intro hm
        subst hm
        exact ⟨(P.mem_posMinFinset_iff m).mpr ⟨hnotQ, hmin_eq.symm⟩, le_refl m⟩
    rw [TaggedPartition.posRank_def, hfilter, Finset.card_singleton]
    rfl
  · intro i k hk hci
    obtain ⟨hQ, hne⟩ := (coloringVecOfTaggedPartition_neg_iff P i).mp (by omega)
    let j := blockMin (P.star (P.classOf i)) (P.nonempty_of_mem_dom (P.star_mem _ hQ.1))
    have hjlt : j < i := lt_of_lt_of_le (P.blockMin_star_lt_of_mem_qSet_of_ne hQ hne)
      (blockMin_le (P.classOf_nonempty i) (P.mem_classOf_self i))
    have hjcls : P.classOf j = P.star (P.classOf i) :=
      P.classOf_blockMin (P.dom_subset (P.star_mem _ hQ.1))
    have hjnotQ : P.classOf j ∉ P.qSet := hjcls ▸ P.star_not_mem_qSet_of_mem_qSet_of_ne hQ hne
    refine ⟨j, hjlt, ?_⟩
    rw [coloringVecOfTaggedPartition_eq_posRank P hjnotQ]
    rw [coloringVecOfTaggedPartition_eq_neg_posRank P hQ hne] at hci
    have hminj : blockMin (P.classOf j) (P.classOf_nonempty j) = j := by
      change blockMin (P.classOf j) (P.classOf_nonempty j) =
        blockMin (P.star (P.classOf i)) (P.nonempty_of_mem_dom (P.star_mem _ hQ.1))
      congr 1
    rw [hminj]
    change P.posRank (blockMin (P.star (P.classOf i))
      (P.nonempty_of_mem_dom (P.star_mem _ hQ.1))) = k
    omega
  · intro i k hk hci
    have hnotQ := (coloringVecOfTaggedPartition_pos_iff P i).mp (by omega)
    rw [coloringVecOfTaggedPartition_eq_posRank P hnotQ] at hci
    have hm := P.blockMin_mem_posMinFinset (P.classOf_mem_parts i) hnotQ
    obtain ⟨m', hm', hm'lt, hm'rank⟩ := exists_lt_posRank_eq P hm hk hci
    obtain ⟨hm'notQ, hm'eq⟩ := (P.mem_posMinFinset_iff m').mp hm'
    refine ⟨m', lt_of_lt_of_le hm'lt (blockMin_le (P.classOf_nonempty i) (P.mem_classOf_self i)),
      ?_⟩
    rw [coloringVecOfTaggedPartition_eq_posRank P hm'notQ, ← hm'eq, hm'rank]

private theorem coloringVecOfTaggedPartition_eq_iff (P : TaggedPartition n) (i j : Fin n) :
    coloringVecOfTaggedPartition P i = coloringVecOfTaggedPartition P j ↔
      P.classOf i = P.classOf j := by
  refine ⟨fun heq ↦ ?_, coloringVecOfTaggedPartition_eq_of_classOf_eq P⟩
  rcases lt_trichotomy (coloringVecOfTaggedPartition P i) 0 with hneg | hzero | hpos
  · obtain ⟨hQi, hnei⟩ := (coloringVecOfTaggedPartition_neg_iff P i).mp hneg
    obtain ⟨hQj, hnej⟩ := (coloringVecOfTaggedPartition_neg_iff P j).mp (by omega)
    rw [coloringVecOfTaggedPartition_eq_neg_posRank P hQi hnei,
      coloringVecOfTaggedPartition_eq_neg_posRank P hQj hnej] at heq
    have hmineq := posRank_injOn P
      (P.blockMin_mem_posMinFinset (P.dom_subset (P.star_mem _ hQi.1))
        (P.star_not_mem_qSet_of_mem_qSet_of_ne hQi hnei))
      (P.blockMin_mem_posMinFinset (P.dom_subset (P.star_mem _ hQj.1))
        (P.star_not_mem_qSet_of_mem_qSet_of_ne hQj hnej)) (by omega)
    have hstareq := P.eq_of_blockMin_eq (P.dom_subset (P.star_mem _ hQi.1))
      (P.dom_subset (P.star_mem _ hQj.1)) hmineq
    have := congrArg P.star hstareq
    rwa [P.star_involutive _ hQi.1, P.star_involutive _ hQj.1] at this
  · obtain ⟨hdi, hfi⟩ := (coloringVecOfTaggedPartition_eq_zero_iff P i).mp hzero
    obtain ⟨hdj, hfj⟩ := (coloringVecOfTaggedPartition_eq_zero_iff P j).mp (by omega)
    exact P.at_most_one_fixed _ hdi _ hdj hfi hfj
  · have hnotQi := (coloringVecOfTaggedPartition_pos_iff P i).mp hpos
    have hnotQj := (coloringVecOfTaggedPartition_pos_iff P j).mp (by omega)
    rw [coloringVecOfTaggedPartition_eq_posRank P hnotQi,
      coloringVecOfTaggedPartition_eq_posRank P hnotQj] at heq
    exact P.eq_of_blockMin_eq (P.classOf_mem_parts i) (P.classOf_mem_parts j)
      (posRank_injOn P (P.blockMin_mem_posMinFinset (P.classOf_mem_parts i) hnotQi)
        (P.blockMin_mem_posMinFinset (P.classOf_mem_parts j) hnotQj) heq)

private theorem coloringVecOfTaggedPartition_eq_neg_iff (P : TaggedPartition n) (i j : Fin n) :
    coloringVecOfTaggedPartition P j = -coloringVecOfTaggedPartition P i ↔
      P.star (P.classOf i) = P.classOf j := by
  constructor
  · intro heq
    rcases lt_trichotomy (coloringVecOfTaggedPartition P i) 0 with hneg | hzero | hpos
    · obtain ⟨hQi, hnei⟩ := (coloringVecOfTaggedPartition_neg_iff P i).mp hneg
      have hnotQj := (coloringVecOfTaggedPartition_pos_iff P j).mp (by omega)
      rw [coloringVecOfTaggedPartition_eq_neg_posRank P hQi hnei,
        coloringVecOfTaggedPartition_eq_posRank P hnotQj] at heq
      exact P.eq_of_blockMin_eq (P.dom_subset (P.star_mem _ hQi.1)) (P.classOf_mem_parts j)
        (posRank_injOn P
          (P.blockMin_mem_posMinFinset (P.dom_subset (P.star_mem _ hQi.1))
            (P.star_not_mem_qSet_of_mem_qSet_of_ne hQi hnei))
          (P.blockMin_mem_posMinFinset (P.classOf_mem_parts j) hnotQj) (by omega))
    · obtain ⟨hdi, hfi⟩ := (coloringVecOfTaggedPartition_eq_zero_iff P i).mp hzero
      obtain ⟨hdj, hfj⟩ := (coloringVecOfTaggedPartition_eq_zero_iff P j).mp (by omega)
      rw [hfi]
      exact P.at_most_one_fixed _ hdi _ hdj hfi hfj
    · have hnotQi := (coloringVecOfTaggedPartition_pos_iff P i).mp hpos
      obtain ⟨hQj, hnej⟩ := (coloringVecOfTaggedPartition_neg_iff P j).mp (by omega)
      rw [coloringVecOfTaggedPartition_eq_posRank P hnotQi,
        coloringVecOfTaggedPartition_eq_neg_posRank P hQj hnej] at heq
      have hstareq : P.star (P.classOf j) = P.classOf i :=
        P.eq_of_blockMin_eq (P.dom_subset (P.star_mem _ hQj.1)) (P.classOf_mem_parts i)
          (posRank_injOn P
            (P.blockMin_mem_posMinFinset (P.dom_subset (P.star_mem _ hQj.1))
              (P.star_not_mem_qSet_of_mem_qSet_of_ne hQj hnej))
            (P.blockMin_mem_posMinFinset (P.classOf_mem_parts i) hnotQi) (by omega))
      rw [← hstareq, P.star_involutive _ hQj.1]
  · intro hstar
    have hdomi : P.classOf i ∈ P.dom := P.classOf_mem_dom_of_star_eq hstar
    by_cases hfix : P.star (P.classOf i) = P.classOf i
    · have hci := coloringVecOfTaggedPartition_eq_zero_of_fix P hdomi hfix
      rw [← coloringVecOfTaggedPartition_eq_of_classOf_eq P (hfix.symm.trans hstar), hci, neg_zero]
    · by_cases hQi : P.classOf i ∈ P.qSet
      · have hnotQj : P.classOf j ∉ P.qSet :=
          hstar ▸ P.star_not_mem_qSet_of_mem_qSet_of_ne hQi hfix
        rw [coloringVecOfTaggedPartition_eq_neg_posRank P hQi hfix,
          coloringVecOfTaggedPartition_eq_posRank P hnotQj, neg_neg]
        congr 1; simp only [hstar]
      · have hQj : P.classOf j ∈ P.qSet :=
          hstar ▸ P.star_mem_qSet_of_mem_dom_of_not_mem_qSet hdomi hQi
        have hinv : P.star (P.classOf j) = P.classOf i := by
          rw [← hstar, P.star_involutive _ hdomi]
        have hnej : P.star (P.classOf j) ≠ P.classOf j :=
          fun h ↦ hfix ((hstar.trans h.symm).trans hinv)
        rw [coloringVecOfTaggedPartition_eq_posRank P hQi,
          coloringVecOfTaggedPartition_eq_neg_posRank P hQj hnej]
        congr 2; simp only [hinv]

/-- Applying `taggedPartitionOfVec` to `coloringVecOfTaggedPartition P` recovers `P`. -/
theorem taggedPartitionOfVec_coloringVecOfTaggedPartition (P : TaggedPartition n) :
    taggedPartitionOfVec (coloringVecOfTaggedPartition P) = P := by
  have hcls : ∀ i : Fin n, colorClass (coloringVecOfTaggedPartition P) i = P.classOf i := by
    intro i
    ext j
    rw [mem_colorClass_iff, coloringVecOfTaggedPartition_eq_iff, P.classOf_eq_classOf_iff]
  have hstar_cls : ∀ i : Fin n,
      colorClassStar (coloringVecOfTaggedPartition P) i = P.star (P.classOf i) := by
    intro i
    ext j
    rw [mem_colorClassStar_iff, coloringVecOfTaggedPartition_eq_neg_iff]
    constructor
    · intro h
      exact h ▸ P.mem_classOf_self j
    · intro hj
      by_cases hdom : P.classOf i ∈ P.dom
      · exact (P.classOf_eq_of_mem (P.dom_subset (P.star_mem _ hdom)) hj).symm
      · rw [P.star_outside _ hdom] at hj
        exact False.elim hj
  apply TaggedPartition.ext_on_dom
  · ext A
    simp only [taggedPartitionOfVec_parts, mem_colorParts_iff]
    constructor
    · rintro ⟨i, rfl⟩
      rw [hcls i]
      exact P.classOf_mem_parts i
    · intro hA
      obtain ⟨i, hi⟩ := P.nonempty_of_mem_parts hA
      exact ⟨i, by rw [hcls i, P.classOf_eq_of_mem hA hi]⟩
  · ext A
    simp only [taggedPartitionOfVec_dom, mem_colorDom_iff, mem_colorParts_iff]
    constructor
    · rintro ⟨⟨i, rfl⟩, j, hj⟩
      rw [colorStar_colorClass, hstar_cls i] at hj
      rw [hcls i]
      by_contra hnotdom
      rw [P.star_outside _ hnotdom] at hj
      exact hj
    · intro hA
      obtain ⟨i, hi⟩ := P.nonempty_of_mem_dom hA
      have hAi : P.classOf i = A := P.classOf_eq_of_mem (P.dom_subset hA) hi
      refine ⟨⟨i, by rw [hcls i, hAi]⟩, ?_⟩
      rw [← hAi, ← hcls i, colorStar_colorClass, hstar_cls i, hAi]
      exact P.nonempty_of_mem_dom (P.star_mem A hA)
  · intro A hA
    rw [taggedPartitionOfVec_dom, mem_colorDom_iff, mem_colorParts_iff] at hA
    obtain ⟨⟨i, rfl⟩, _⟩ := hA
    rw [taggedPartitionOfVec_star, colorStar_colorClass, hstar_cls i, hcls i]

/-- Injectivity of `c ↦ taggedPartitionOfVec c` on coloring vectors. -/
theorem taggedPartitionOfVec_injective {c₁ c₂ : Fin n → ℤ}
    (hc₁ : IsColoringVec c₁) (hc₂ : IsColoringVec c₂)
    (h : taggedPartitionOfVec c₁ = taggedPartitionOfVec c₂) : c₁ = c₂ := by
  have heq : ∀ i j : Fin n, c₁ i = c₁ j ↔ c₂ i = c₂ j := by
    intro i j
    have hcls : colorClass c₁ i = colorClass c₂ i := by
      simpa using congrArg (fun P : TaggedPartition n ↦ P.classOf i) h
    simpa [mem_colorClass_iff] using congrArg (fun S : Set (Fin n) ↦ j ∈ S) hcls
  have hneg : ∀ i j : Fin n, c₁ j = -c₁ i ↔ c₂ j = -c₂ i := by
    intro i j
    have hstar : colorClassStar c₁ i = colorClassStar c₂ i := by
      simpa using congrArg (fun P : TaggedPartition n ↦ P.star (P.classOf i)) h
    simpa [mem_colorClassStar_iff] using congrArg (fun S : Set (Fin n) ↦ j ∈ S) hstar
  have hzero : ∀ i : Fin n, c₁ i = 0 ↔ c₂ i = 0 := fun i ↦ by have := hneg i i; omega
  funext i
  induction hi : i.val using Nat.strong_induction_on generalizing i with
  | _ m ih =>
    have hprev : ∀ j : Fin n, j < i → c₁ j = c₂ j := fun j hj ↦ ih j.val (hi ▸ hj) j rfl
    rcases lt_trichotomy (c₁ i) 0 with h1neg | h1zero | h1pos
    · obtain ⟨j, hjlt, hjeq⟩ :=
        hc₁.exists_lt_eq_of_eq_neg (i := i) (k := -c₁ i) (by omega) (by omega)
      have h2 := (hneg i j).mp (by omega)
      have h12 := hprev j hjlt
      omega
    · rw [h1zero, (hzero i).mp h1zero]
    · have h2pos : 0 < c₂ i := by
        by_contra h2le
        rcases eq_or_lt_of_le (le_of_not_gt h2le) with h2zero | h2neg
        · have := (hzero i).mpr h2zero; omega
        · obtain ⟨j, hjlt, hjeq⟩ :=
            hc₂.exists_lt_eq_of_eq_neg (i := i) (k := -c₂ i) (by omega) (by omega)
          have h1 := (hneg i j).mpr (by omega)
          have h12 := hprev j hjlt
          omega
      by_cases hex : ∃ j < i, c₁ i = c₁ j
      · obtain ⟨j, hjlt, hjeq⟩ := hex
        rw [hjeq, hprev j hjlt, ← (heq i j).mp hjeq]
      · push Not at hex
        rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
        · have h1 := hc₁.first_eq_zero_or_one hi0
          have h2 := hc₂.first_eq_zero_or_one hi0
          omega
        · have hpref : prefixMax c₁ i hipos = prefixMax c₂ i hipos := le_antisymm
            (prefixMax_le_iff hipos |>.mpr fun j hj ↦ hprev j hj ▸ le_prefixMax hipos hj)
            (prefixMax_le_iff hipos |>.mpr fun j hj ↦ (hprev j hj).symm ▸ le_prefixMax hipos hj)
          have h1gt : prefixMax c₁ i hipos < c₁ i := lt_of_not_ge fun hle ↦ by
            obtain ⟨j, hjlt, hjeq⟩ := hc₁.exists_lt_eq_of_pos_le_prefixMax i hipos (by omega) hle
            exact hex j hjlt hjeq.symm
          have h2gt : prefixMax c₂ i hipos < c₂ i := lt_of_not_ge fun hle ↦ by
            obtain ⟨j, hjlt, hjeq⟩ := hc₂.exists_lt_eq_of_pos_le_prefixMax i hipos (by omega) hle
            exact hex j hjlt ((heq i j).mpr hjeq.symm)
          have h1le := hc₁.le_one_add_prefixMax i hipos
          have h2le := hc₂.le_one_add_prefixMax i hipos
          omega

/-- Applying `coloringVecOfTaggedPartition` to `taggedPartitionOfVec c` recovers any coloring
vector `c`. -/
theorem coloringVecOfTaggedPartition_taggedPartitionOfVec {c : Fin n → ℤ} (hc : IsColoringVec c) :
    coloringVecOfTaggedPartition (taggedPartitionOfVec c) = c :=
  taggedPartitionOfVec_injective
    (isColoringVec_coloringVecOfTaggedPartition (taggedPartitionOfVec c))
    hc
    (taggedPartitionOfVec_coloringVecOfTaggedPartition (taggedPartitionOfVec c))

/-- Explicit equivalence between coloring vectors in $\mathbb{Z}^n$ and tagged partitions of
$\mathrm{Fin}\ n$. -/
noncomputable def coloringVecEquivTaggedPartition (n : ℕ) :
    {c : Fin n → ℤ // IsColoringVec c} ≃ TaggedPartition n where
  toFun c := taggedPartitionOfVec c.1
  invFun P := ⟨coloringVecOfTaggedPartition P, isColoringVec_coloringVecOfTaggedPartition P⟩
  left_inv c := Subtype.ext (coloringVecOfTaggedPartition_taggedPartitionOfVec c.2)
  right_inv P := taggedPartitionOfVec_coloringVecOfTaggedPartition P

@[simp]
theorem coloringVecEquivTaggedPartition_apply (c : {c : Fin n → ℤ // IsColoringVec c}) :
    coloringVecEquivTaggedPartition n c = taggedPartitionOfVec c.1 := by
  rfl

@[simp]
theorem coloringVecEquivTaggedPartition_symm_apply (P : TaggedPartition n) :
    ((coloringVecEquivTaggedPartition n).symm P).1 = coloringVecOfTaggedPartition P := by
  rfl

/-- The map $c \mapsto \mathcal{P}_c$ is a bijection between coloring vectors in $\mathbb{Z}^n$ and
tagged partitions of $\mathrm{Fin}\ n$. -/
theorem bijective_taggedPartitionOfVec (n : ℕ) :
    Function.Bijective (fun c : {c : Fin n → ℤ // IsColoringVec c} ↦ taggedPartitionOfVec c.1) :=
  (coloringVecEquivTaggedPartition n).bijective

/-! ### Bijection with polydiagonal subspaces -/

private theorem basisVec_mem_colorPolydiagonalSubspace (c : Fin n → ℤ) {k : ℤ} (hk : k ≠ 0) :
    basisVec c k ∈ colorPolydiagonalSubspace c := by
  rw [mem_colorPolydiagonalSubspace_iff]
  refine ⟨fun i j hij ↦ by simp only [basisVec_apply, hij], fun i j hij ↦ ?_⟩
  simp only [basisVec_apply, signedDelta_def]
  split_ifs <;> norm_num <;> omega

private theorem signedDelta_eq_one_iff (k y : ℤ) :
    signedDelta k y = 1 ↔ k = y := by
  rw [signedDelta_def]
  split_ifs with h1 h2
  · simp [h1]
  · norm_num; exact h1
  · norm_num; exact h1

private theorem signedDelta_eq_neg_one_iff {k y : ℤ} (hk : k ≠ 0) :
    signedDelta k y = -1 ↔ k = -y := by
  rw [signedDelta_def]
  split_ifs with h1 h2
  · norm_num; omega
  · simp [h2]
  · norm_num; exact h2

private theorem taggedPartitionOfVec_eq_of_colorPolydiagonalSubspace_eq {c₁ c₂ : Fin n → ℤ}
    (h : colorPolydiagonalSubspace c₁ = colorPolydiagonalSubspace c₂) :
    taggedPartitionOfVec c₁ = taggedPartitionOfVec c₂ := by
  have heq_of_le : ∀ {a b : Fin n → ℤ},
      colorPolydiagonalSubspace b ≤ colorPolydiagonalSubspace a →
      ∀ i j : Fin n, a i = a j → b i = b j := by
    intro a b hle i j hij
    have hx : ∀ x ∈ colorPolydiagonalSubspace b, x i = x j :=
      fun x hx ↦ ((mem_colorPolydiagonalSubspace_iff a x).mp (hle hx)).1 i j hij
    by_cases hbi : b i = 0
    · by_cases hbj : b j = 0
      · omega
      · have h1 := hx _ (basisVec_mem_colorPolydiagonalSubspace b hbj)
        simp only [basisVec_apply, (signedDelta_eq_one_iff (b j) (b j)).mpr rfl] at h1
        have := (signedDelta_eq_one_iff (b j) (b i)).mp h1
        omega
    · have h1 := hx _ (basisVec_mem_colorPolydiagonalSubspace b hbi)
      simp only [basisVec_apply, (signedDelta_eq_one_iff (b i) (b i)).mpr rfl] at h1
      exact (signedDelta_eq_one_iff (b i) (b j)).mp h1.symm
  have hneg_of_le : ∀ {a b : Fin n → ℤ},
      colorPolydiagonalSubspace b ≤ colorPolydiagonalSubspace a →
      ∀ i j : Fin n, a i = -a j → b i = -b j := by
    intro a b hle i j hij
    have hx : ∀ x ∈ colorPolydiagonalSubspace b, x i = -x j :=
      fun x hx ↦ ((mem_colorPolydiagonalSubspace_iff a x).mp (hle hx)).2 i j hij
    by_cases hbi : b i = 0
    · by_cases hbj : b j = 0
      · omega
      · have h1 := hx _ (basisVec_mem_colorPolydiagonalSubspace b hbj)
        simp only [basisVec_apply, (signedDelta_eq_one_iff (b j) (b j)).mpr rfl] at h1
        have := (signedDelta_eq_neg_one_iff hbj).mp h1
        omega
    · have h1 := hx _ (basisVec_mem_colorPolydiagonalSubspace b hbi)
      simp only [basisVec_apply, (signedDelta_eq_one_iff (b i) (b i)).mpr rfl] at h1
      exact (signedDelta_eq_neg_one_iff hbi).mp (by linarith)
  have heq : ∀ i j : Fin n, c₁ i = c₁ j ↔ c₂ i = c₂ j :=
    fun i j ↦ ⟨heq_of_le h.ge i j, heq_of_le h.le i j⟩
  have hneg : ∀ i j : Fin n, c₁ j = -c₁ i ↔ c₂ j = -c₂ i :=
    fun i j ↦ ⟨hneg_of_le h.ge j i, hneg_of_le h.le j i⟩
  have hcls : ∀ i : Fin n, colorClass c₁ i = colorClass c₂ i :=
    fun i ↦ Set.ext fun j ↦ by simp only [mem_colorClass_iff, heq]
  have hstar : ∀ i : Fin n, colorClassStar c₁ i = colorClassStar c₂ i :=
    fun i ↦ Set.ext fun j ↦ by simp only [mem_colorClassStar_iff, hneg]
  apply TaggedPartition.ext_on_dom
  · ext A; simp only [taggedPartitionOfVec_parts, mem_colorParts_iff, hcls]
  · ext A
    simp only [taggedPartitionOfVec_dom, mem_colorDom_iff, mem_colorParts_iff]
    constructor
    · rintro ⟨⟨i, rfl⟩, hne⟩
      rw [colorStar_colorClass, hstar i] at hne
      exact ⟨⟨i, (hcls i).symm⟩, by rw [hcls i, colorStar_colorClass]; exact hne⟩
    · rintro ⟨⟨i, rfl⟩, hne⟩
      rw [colorStar_colorClass, ← hstar i] at hne
      exact ⟨⟨i, hcls i⟩, by rw [← hcls i, colorStar_colorClass]; exact hne⟩
  · intro A hA
    rw [taggedPartitionOfVec_dom, mem_colorDom_iff, mem_colorParts_iff] at hA
    obtain ⟨⟨i, rfl⟩, _⟩ := hA
    rw [taggedPartitionOfVec_star, taggedPartitionOfVec_star, colorStar_colorClass,
      hcls i, colorStar_colorClass, hstar i]

/-- Distinct tagged partitions determine distinct polydiagonal subspaces. -/
theorem polydiagonalSubspace_injective :
    Function.Injective (polydiagonalSubspace (n := n)) := by
  intro P₁ P₂ h
  have hP₁ := taggedPartitionOfVec_coloringVecOfTaggedPartition P₁
  have hP₂ := taggedPartitionOfVec_coloringVecOfTaggedPartition P₂
  rw [← hP₁, ← hP₂, polydiagonalSubspace_taggedPartitionOfVec,
    polydiagonalSubspace_taggedPartitionOfVec] at h
  rw [← hP₁, ← hP₂]
  exact taggedPartitionOfVec_eq_of_colorPolydiagonalSubspace_eq h

/-- Equivalence between coloring vectors in $\mathbb{Z}^n$ and polydiagonal subspaces of
$\mathbb{R}^n$. -/
noncomputable def coloringVecEquivPolydiagonalSubspace (n : ℕ) :
    {c : Fin n → ℤ // IsColoringVec c} ≃
      {Δ : Submodule ℝ (Fin n → ℝ) // IsPolydiagonalSubspace Δ} :=
  (coloringVecEquivTaggedPartition n).trans
    (Equiv.ofBijective
      (fun P : TaggedPartition n ↦
        ⟨polydiagonalSubspace P, (isPolydiagonalSubspace_iff _).mpr ⟨P, rfl⟩⟩)
      ⟨fun _ _ h ↦ polydiagonalSubspace_injective (congrArg Subtype.val h),
        fun ⟨_, hΔ⟩ ↦ by
          obtain ⟨P, hP⟩ := (isPolydiagonalSubspace_iff _).mp hΔ
          exact ⟨P, Subtype.ext hP.symm⟩⟩)

@[simp]
theorem coloringVecEquivPolydiagonalSubspace_apply_val (c : {c : Fin n → ℤ // IsColoringVec c}) :
    (coloringVecEquivPolydiagonalSubspace n c).1 = colorPolydiagonalSubspace c.1 :=
  polydiagonalSubspace_taggedPartitionOfVec c.1

/-! ### Explicit anti-synchrony example on 5 vertices -/

private theorem singleton_ne_of_notMem {α : Type*} {a : α} {S : Set α} (ha : a ∉ S) :
    ({a} : Set α) ≠ S :=
  fun h ↦ ha (h ▸ Set.mem_singleton a)

/-- The tagged partition of $\mathrm{Fin}\ 5$ with blocks $\{\{0, 3\}, \{1\}, \{2\}, \{4\}\}$ and
partial involution $\{0, 3\}^* = \{4\}$, $\{4\}^* = \{0, 3\}$, $\{1\}^* = \{1\}$ (0-indexed version
of $\{\{1, 4\}, \{2\}, \{3\}, \{5\}\}$). -/
noncomputable def example3_8_partition : TaggedPartition 5 where
  parts := {{0, 3}, {1}, {2}, {4}}
  isPartition := by
    refine ⟨?_, fun i ↦ ?_⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (h | h | h | h)
      · exact Set.notMem_empty (0 : Fin 5) (h ▸ Set.mem_insert 0 {3})
      · exact Set.notMem_empty (1 : Fin 5) (h ▸ Set.mem_singleton 1)
      · exact Set.notMem_empty (2 : Fin 5) (h ▸ Set.mem_singleton 2)
      · exact Set.notMem_empty (4 : Fin 5) (h ▸ Set.mem_singleton 4)
    · fin_cases i
      · refine ⟨{0, 3}, ⟨by simp, by simp⟩, fun A ⟨hA, hiA⟩ ↦ ?_⟩
        rcases hA with rfl | rfl | rfl | rfl <;> simp at hiA ⊢
      · refine ⟨{1}, ⟨by simp, by simp⟩, fun A ⟨hA, hiA⟩ ↦ ?_⟩
        rcases hA with rfl | rfl | rfl | rfl <;> simp at hiA ⊢
      · refine ⟨{2}, ⟨by simp, by simp⟩, fun A ⟨hA, hiA⟩ ↦ ?_⟩
        rcases hA with rfl | rfl | rfl | rfl <;> simp at hiA ⊢
      · refine ⟨{0, 3}, ⟨by simp, by simp⟩, fun A ⟨hA, hiA⟩ ↦ ?_⟩
        rcases hA with rfl | rfl | rfl | rfl <;> simp at hiA ⊢
      · refine ⟨{4}, ⟨by simp, by simp⟩, fun A ⟨hA, hiA⟩ ↦ ?_⟩
        rcases hA with rfl | rfl | rfl | rfl <;> simp at hiA ⊢
  dom := {{0, 3}, {1}, {4}}
  dom_subset := by
    intro A hA
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA ⊢
    rcases hA with rfl | rfl | rfl <;> tauto
  star A := by
    classical
    exact if A = {0, 3} then {4}
      else if A = {4} then {0, 3}
      else if A = {1} then {1}
      else ∅
  star_mem := by
    classical
    intro A hA
    have h1 : ({1} : Set (Fin 5)) ≠ {0, 3} := singleton_ne_of_notMem (by simp)
    have h2 : ({1} : Set (Fin 5)) ≠ {4} := singleton_ne_of_notMem (by simp)
    have h3 : ({4} : Set (Fin 5)) ≠ {0, 3} := singleton_ne_of_notMem (by simp)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA ⊢
    rcases hA with rfl | rfl | rfl <;> simp [h1, h2, h3]
  star_involutive := by
    classical
    intro A hA
    have h1 : ({1} : Set (Fin 5)) ≠ {0, 3} := singleton_ne_of_notMem (by simp)
    have h2 : ({1} : Set (Fin 5)) ≠ {4} := singleton_ne_of_notMem (by simp)
    have h3 : ({4} : Set (Fin 5)) ≠ {0, 3} := singleton_ne_of_notMem (by simp)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl <;> simp [h1, h2, h3]
  star_outside := by
    classical
    intro A hA
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hA
    simp [hA.1, hA.2.1, hA.2.2]
  at_most_one_fixed := by
    classical
    intro A hA B hB hAf hBf
    have h1 : ({1} : Set (Fin 5)) ≠ {0, 3} := singleton_ne_of_notMem (by simp)
    have h2 : ({1} : Set (Fin 5)) ≠ {4} := singleton_ne_of_notMem (by simp)
    have h3 : ({4} : Set (Fin 5)) ≠ {0, 3} := singleton_ne_of_notMem (by simp)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
      simp [h1, h2, h3, h3.symm] at hAf hBf ⊢

/-- The coloring vector $(1, 0, 2, 1, -1)$ maps to `example3_8_partition`. -/
theorem taggedPartitionOfVec_example3_8 :
    taggedPartitionOfVec (![1, 0, 2, 1, -1] : Fin 5 → ℤ) = example3_8_partition := by
  set c : Fin 5 → ℤ := ![1, 0, 2, 1, -1]
  have hc0 : colorClass c 0 = {0, 3} := Set.ext fun j ↦ by fin_cases j <;> simp [c]
  have hc1 : colorClass c 1 = {1} := Set.ext fun j ↦ by fin_cases j <;> simp [c]
  have hc2 : colorClass c 2 = {2} := Set.ext fun j ↦ by fin_cases j <;> simp [c]
  have hc3 : colorClass c 3 = {0, 3} := Set.ext fun j ↦ by fin_cases j <;> simp [c]
  have hc4 : colorClass c 4 = {4} := Set.ext fun j ↦ by fin_cases j <;> simp [c]
  have hs0 : colorClassStar c 0 = {4} := Set.ext fun j ↦ by fin_cases j <;> simp [c]
  have hs1 : colorClassStar c 1 = {1} := Set.ext fun j ↦ by fin_cases j <;> simp [c]
  have hs2 : colorClassStar c 2 = ∅ := Set.ext fun j ↦ by fin_cases j <;> simp [c]
  have hs3 : colorClassStar c 3 = {4} := Set.ext fun j ↦ by fin_cases j <;> simp [c]
  have hs4 : colorClassStar c 4 = {0, 3} := Set.ext fun j ↦ by fin_cases j <;> simp [c]
  have h1 : ({1} : Set (Fin 5)) ≠ {0, 3} := singleton_ne_of_notMem (by simp)
  have h2 : ({1} : Set (Fin 5)) ≠ {4} := singleton_ne_of_notMem (by simp)
  have h3 : ({4} : Set (Fin 5)) ≠ {0, 3} := singleton_ne_of_notMem (by simp)
  apply TaggedPartition.ext_on_dom
  · ext A
    simp only [taggedPartitionOfVec_parts, mem_colorParts_iff, example3_8_partition,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl hc0
      · exact Or.inr (Or.inl hc1)
      · exact Or.inr (Or.inr (Or.inl hc2))
      · exact Or.inl hc3
      · exact Or.inr (Or.inr (Or.inr hc4))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, hc0⟩
      · exact ⟨1, hc1⟩
      · exact ⟨2, hc2⟩
      · exact ⟨4, hc4⟩
  · ext A
    simp only [taggedPartitionOfVec_dom, mem_colorDom_iff, mem_colorParts_iff, example3_8_partition,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨i, rfl⟩, hne⟩
      rw [colorStar_colorClass] at hne
      fin_cases i
      · exact Or.inl hc0
      · exact Or.inr (Or.inl hc1)
      · change (colorClassStar c 2).Nonempty at hne
        rw [hs2] at hne; exact False.elim (Set.not_nonempty_empty hne)
      · exact Or.inl hc3
      · exact Or.inr (Or.inr hc4)
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨0, hc0⟩, by rw [← hc0, colorStar_colorClass, hs0]; simp⟩
      · exact ⟨⟨1, hc1⟩, by rw [← hc1, colorStar_colorClass, hs1]; simp⟩
      · exact ⟨⟨4, hc4⟩, by rw [← hc4, colorStar_colorClass, hs4]; simp⟩
  · intro A hA
    rw [taggedPartitionOfVec_dom, mem_colorDom_iff, mem_colorParts_iff] at hA
    obtain ⟨⟨i, rfl⟩, hne⟩ := hA
    rw [colorStar_colorClass] at hne
    rw [taggedPartitionOfVec_star, colorStar_colorClass]
    fin_cases i
    · change colorClassStar c 0 = example3_8_partition.star (colorClass c 0)
      rw [hc0, hs0]; simp [example3_8_partition]
    · change colorClassStar c 1 = example3_8_partition.star (colorClass c 1)
      rw [hc1, hs1]; simp [example3_8_partition, h1, h2]
    · change (colorClassStar c 2).Nonempty at hne
      rw [hs2] at hne; exact False.elim (Set.not_nonempty_empty hne)
    · change colorClassStar c 3 = example3_8_partition.star (colorClass c 3)
      rw [hc3, hs3]; simp [example3_8_partition]
    · change colorClassStar c 4 = example3_8_partition.star (colorClass c 4)
      rw [hc4, hs4]; simp [example3_8_partition, h3]

/-- The inverse map sends `example3_8_partition` to $(1, 0, 2, 1, -1)$. -/
theorem coloringVecOfTaggedPartition_example3_8 :
    coloringVecOfTaggedPartition example3_8_partition = ![1, 0, 2, 1, -1] := by
  rw [← taggedPartitionOfVec_example3_8]
  exact coloringVecOfTaggedPartition_taggedPartitionOfVec (by
    rw [isColoringVec_iff_isColoringVecAlt, isColoringVecAlt_iff]; decide)

/-- The polydiagonal subspace of `example3_8_partition` consists of all vectors of the form
$(a, 0, b, a, -a)$. -/
theorem mem_polydiagonalSubspace_example3_8_iff (x : Fin 5 → ℝ) :
    x ∈ polydiagonalSubspace example3_8_partition ↔ ∃ a b : ℝ, x = ![a, 0, b, a, -a] := by
  rw [← taggedPartitionOfVec_example3_8, polydiagonalSubspace_taggedPartitionOfVec,
    mem_colorPolydiagonalSubspace_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨x 0, x 2, ?_⟩
    have hx3 : x 0 = x 3 := h1 0 3 (by decide)
    have hx1 : x 1 = -x 1 := h2 1 1 (by decide)
    have hx4 : x 0 = -x 4 := h2 0 4 (by decide)
    ext i
    fin_cases i <;> simp <;> linarith
  · rintro ⟨a, b, rfl⟩
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;>
      fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-! ### Synchrony and anti-synchrony coloring vectors and subspaces -/

/-- A vector $c \in \mathbb{Z}^n$ satisfies `IsSynchronyColoringVec c` if and only if it is a
coloring vector whose induced tagged partition has an empty partial involution. -/
theorem isSynchronyColoringVec_iff_isColoringVec_and_isSynchrony (c : Fin n → ℤ) :
    IsSynchronyColoringVec c ↔ IsColoringVec c ∧ (taggedPartitionOfVec c).IsSynchrony := by
  constructor
  · intro hsyn
    rw [isSynchronyColoringVec_iff] at hsyn
    have hpos : ∀ i : Fin n, 1 ≤ c i := by
      intro i
      rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
      · have := hsyn.1 i hi0; omega
      · exact (hsyn.2 i hipos).1
    have hc : IsColoringVec c := by
      rw [isColoringVec_iff]
      refine ⟨fun i hi0 ↦ Or.inr (hsyn.1 i hi0), fun i hipos ↦ ⟨?_, (hsyn.2 i hipos).2⟩⟩
      have hc0 : c ⟨0, by omega⟩ = 1 := hsyn.1 ⟨0, by omega⟩ rfl
      have hpref := le_prefixMax (c := c) hipos (show (⟨0, by omega⟩ : Fin n) < i from hipos)
      have hci := hpos i
      omega
    refine ⟨hc, ?_⟩
    rw [TaggedPartition.isSynchrony_iff, taggedPartitionOfVec_dom]
    ext A
    simp only [mem_colorDom_iff, mem_colorParts_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨i, rfl⟩ ⟨j, hj⟩
    rw [colorStar_colorClass, mem_colorClassStar_iff] at hj
    have := hpos i; have := hpos j; omega
  · rintro ⟨hc, hdom⟩
    rw [TaggedPartition.isSynchrony_iff, taggedPartitionOfVec_dom] at hdom
    have hpos : ∀ i : Fin n, 1 ≤ c i := by
      intro i
      by_contra hle
      rcases eq_or_lt_of_le (show c i ≤ 0 by omega) with h0 | hneg
      · have hmem : colorClass c i ∈ colorDom c :=
          (mem_colorDom_iff c _).mpr ⟨(mem_colorParts_iff c _).mpr ⟨i, rfl⟩, i, by
            rw [colorStar_colorClass, mem_colorClassStar_iff]; omega⟩
        rw [hdom] at hmem; exact hmem
      · obtain ⟨j, _, hjeq⟩ :=
          hc.exists_lt_eq_of_eq_neg (i := i) (k := -c i) (by omega) (by omega)
        have hmem : colorClass c i ∈ colorDom c :=
          (mem_colorDom_iff c _).mpr ⟨(mem_colorParts_iff c _).mpr ⟨i, rfl⟩, j, by
            rw [colorStar_colorClass, mem_colorClassStar_iff]; omega⟩
        rw [hdom] at hmem; exact hmem
    rw [isSynchronyColoringVec_iff]
    refine ⟨fun i hi0 ↦ ?_, fun i hipos ↦ ⟨hpos i, hc.le_one_add_prefixMax i hipos⟩⟩
    have := hc.first_eq_zero_or_one hi0; have := hpos i; omega

/-- A coloring vector is a synchrony coloring vector if and only if all of its components are
strictly positive. -/
theorem isSynchronyColoringVec_iff_all_pos {c : Fin n → ℤ} (hc : IsColoringVec c) :
    IsSynchronyColoringVec c ↔ ∀ i : Fin n, 0 < c i := by
  rw [isSynchronyColoringVec_iff]
  constructor
  · intro hsyn i
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have := hsyn.1 i hi0; omega
    · have := (hsyn.2 i hipos).1; omega
  · intro hpos
    refine ⟨fun i hi0 ↦ ?_,
      fun i hipos ↦ ⟨by have := hpos i; omega, hc.le_one_add_prefixMax i hipos⟩⟩
    have := hc.first_eq_zero_or_one hi0; have := hpos i; omega

/-- For a coloring vector $c$, the polydiagonal subspace $\Delta_{\mathcal{P}_c}$ is a synchrony
subspace if and only if all components of $c$ are strictly positive. -/
theorem isSynchronySubspace_colorPolydiagonalSubspace_iff {c : Fin n → ℤ} (hc : IsColoringVec c) :
    IsSynchronySubspace (colorPolydiagonalSubspace c) ↔ ∀ i : Fin n, 0 < c i := by
  rw [← polydiagonalSubspace_taggedPartitionOfVec, isSynchronySubspace_iff]
  have hiff : (∃ P : TaggedPartition n, P.IsSynchrony ∧
      polydiagonalSubspace (taggedPartitionOfVec c) = polydiagonalSubspace P) ↔
      (taggedPartitionOfVec c).IsSynchrony :=
    ⟨fun ⟨_, hPsyn, hPeq⟩ ↦ polydiagonalSubspace_injective hPeq ▸ hPsyn,
      fun hsyn ↦ ⟨taggedPartitionOfVec c, hsyn, rfl⟩⟩
  rw [hiff, ← isSynchronyColoringVec_iff_all_pos hc,
    isSynchronyColoringVec_iff_isColoringVec_and_isSynchrony]
  exact ⟨fun h ↦ ⟨hc, h⟩, fun h ↦ h.2⟩

/-- For a coloring vector $c$, the polydiagonal subspace $\Delta_{\mathcal{P}_c}$ is an
anti-synchrony subspace if and only if at least one component of $c$ is less than $1$. -/
theorem isAntiSynchronySubspace_colorPolydiagonalSubspace_iff {c : Fin n → ℤ}
    (hc : IsColoringVec c) :
    IsAntiSynchronySubspace (colorPolydiagonalSubspace c) ↔ ∃ i : Fin n, c i < 1 := by
  rw [← polydiagonalSubspace_taggedPartitionOfVec, isAntiSynchronySubspace_iff]
  have hiff : (∃ P : TaggedPartition n, P.IsAntiSynchrony ∧
      polydiagonalSubspace (taggedPartitionOfVec c) = polydiagonalSubspace P) ↔
      ¬ (taggedPartitionOfVec c).IsSynchrony := by
    constructor
    · rintro ⟨P, hPanti, hPeq⟩
      rw [polydiagonalSubspace_injective hPeq, TaggedPartition.isSynchrony_iff]
      exact Set.nonempty_iff_ne_empty.mp ((TaggedPartition.isAntiSynchrony_iff P).mp hPanti)
    · intro hnot
      rw [TaggedPartition.isSynchrony_iff] at hnot
      exact ⟨taggedPartitionOfVec c,
        (TaggedPartition.isAntiSynchrony_iff _).mpr (Set.nonempty_iff_ne_empty.mpr hnot), rfl⟩
  rw [hiff]
  have hsyn : (taggedPartitionOfVec c).IsSynchrony ↔ ∀ i : Fin n, 0 < c i := by
    rw [← isSynchronyColoringVec_iff_all_pos hc,
      isSynchronyColoringVec_iff_isColoringVec_and_isSynchrony]
    exact ⟨fun h ↦ ⟨hc, h⟩, fun h ↦ h.2⟩
  rw [hsyn]
  push Not
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, by omega⟩, fun ⟨i, hi⟩ ↦ ⟨i, by omega⟩⟩

/-! ### Explicit synchrony example on 5 vertices -/

/-- The tagged partition of $\mathrm{Fin}\ 5$ with blocks $\{\{0, 3\}, \{1, 2\}, \{4\}\}$ and empty
partial involution (0-indexed version of $\{\{1, 4\}, \{2, 3\}, \{5\}\}$). -/
def example3_10_partition : TaggedPartition 5 where
  parts := {{0, 3}, {1, 2}, {4}}
  isPartition := by
    refine ⟨?_, fun i ↦ ?_⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (h | h | h)
      · exact Set.notMem_empty (0 : Fin 5) (h ▸ Set.mem_insert 0 {3})
      · exact Set.notMem_empty (1 : Fin 5) (h ▸ Set.mem_insert 1 {2})
      · exact Set.notMem_empty (4 : Fin 5) (h ▸ Set.mem_singleton 4)
    · fin_cases i
      · refine ⟨{0, 3}, ⟨by simp, by simp⟩, fun A ⟨hA, hiA⟩ ↦ ?_⟩
        rcases hA with rfl | rfl | rfl <;> simp at hiA ⊢
      · refine ⟨{1, 2}, ⟨by simp, by simp⟩, fun A ⟨hA, hiA⟩ ↦ ?_⟩
        rcases hA with rfl | rfl | rfl <;> simp at hiA ⊢
      · refine ⟨{1, 2}, ⟨by simp, by simp⟩, fun A ⟨hA, hiA⟩ ↦ ?_⟩
        rcases hA with rfl | rfl | rfl <;> simp at hiA ⊢
      · refine ⟨{0, 3}, ⟨by simp, by simp⟩, fun A ⟨hA, hiA⟩ ↦ ?_⟩
        rcases hA with rfl | rfl | rfl <;> simp at hiA ⊢
      · refine ⟨{4}, ⟨by simp, by simp⟩, fun A ⟨hA, hiA⟩ ↦ ?_⟩
        rcases hA with rfl | rfl | rfl <;> simp at hiA ⊢
  dom := ∅
  dom_subset := Set.empty_subset _
  star _ := ∅
  star_mem _ h := False.elim h
  star_involutive _ h := False.elim h
  star_outside _ _ := rfl
  at_most_one_fixed _ h := False.elim h

/-- The coloring vector $(1, 2, 2, 1, 3)$ maps to `example3_10_partition`. -/
theorem taggedPartitionOfVec_example3_10 :
    taggedPartitionOfVec (![1, 2, 2, 1, 3] : Fin 5 → ℤ) = example3_10_partition := by
  set c : Fin 5 → ℤ := ![1, 2, 2, 1, 3]
  have hc0 : colorClass c 0 = {0, 3} := Set.ext fun j ↦ by fin_cases j <;> simp [c]
  have hc1 : colorClass c 1 = {1, 2} := Set.ext fun j ↦ by fin_cases j <;> simp [c]
  have hc2 : colorClass c 2 = {1, 2} := Set.ext fun j ↦ by fin_cases j <;> simp [c]
  have hc3 : colorClass c 3 = {0, 3} := Set.ext fun j ↦ by fin_cases j <;> simp [c]
  have hc4 : colorClass c 4 = {4} := Set.ext fun j ↦ by fin_cases j <;> simp [c]
  apply TaggedPartition.ext_on_dom
  · ext A
    simp only [taggedPartitionOfVec_parts, mem_colorParts_iff, example3_10_partition,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl hc0
      · exact Or.inr (Or.inl hc1)
      · exact Or.inr (Or.inl hc2)
      · exact Or.inl hc3
      · exact Or.inr (Or.inr hc4)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, hc0⟩
      · exact ⟨1, hc1⟩
      · exact ⟨4, hc4⟩
  · ext A
    simp only [taggedPartitionOfVec_dom, mem_colorDom_iff, mem_colorParts_iff,
      example3_10_partition, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨i, rfl⟩ ⟨j, hj⟩
    rw [colorStar_colorClass, mem_colorClassStar_iff] at hj
    fin_cases i <;> fin_cases j <;> simp [c] at hj
  · intro A hA
    rw [taggedPartitionOfVec_dom, mem_colorDom_iff, mem_colorParts_iff] at hA
    obtain ⟨⟨i, rfl⟩, j, hj⟩ := hA
    rw [colorStar_colorClass, mem_colorClassStar_iff] at hj
    fin_cases i <;> fin_cases j <;> simp [c] at hj

/-- The inverse map sends `example3_10_partition` to $(1, 2, 2, 1, 3)$. -/
theorem coloringVecOfTaggedPartition_example3_10 :
    coloringVecOfTaggedPartition example3_10_partition = ![1, 2, 2, 1, 3] := by
  rw [← taggedPartitionOfVec_example3_10]
  exact coloringVecOfTaggedPartition_taggedPartitionOfVec (by
    rw [isColoringVec_iff_isColoringVecAlt, isColoringVecAlt_iff]; decide)

/-- The vector $(1, 2, 2, 1, 3)$ is a synchrony coloring vector. -/
theorem isSynchronyColoringVec_example3_10 :
    IsSynchronyColoringVec (![1, 2, 2, 1, 3] : Fin 5 → ℤ) := by
  have hc : IsColoringVec (![1, 2, 2, 1, 3] : Fin 5 → ℤ) := by
    rw [isColoringVec_iff_isColoringVecAlt, isColoringVecAlt_iff]; decide
  rw [isSynchronyColoringVec_iff_all_pos hc]
  decide

/-- The polydiagonal subspace of `example3_10_partition` consists of all vectors of the form
$(a, b, b, a, d)$. -/
theorem mem_polydiagonalSubspace_example3_10_iff (x : Fin 5 → ℝ) :
    x ∈ polydiagonalSubspace example3_10_partition ↔ ∃ a b d : ℝ, x = ![a, b, b, a, d] := by
  rw [← taggedPartitionOfVec_example3_10, polydiagonalSubspace_taggedPartitionOfVec,
    mem_colorPolydiagonalSubspace_iff]
  constructor
  · rintro ⟨h1, _⟩
    refine ⟨x 0, x 1, x 4, ?_⟩
    have hx3 : x 0 = x 3 := h1 0 3 (by decide)
    have hx2 : x 1 = x 2 := h1 1 2 (by decide)
    ext i
    fin_cases i <;> simp [hx2, hx3]
  · rintro ⟨a, b, d, rfl⟩
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · fin_cases i <;> fin_cases j <;> simp at hij

end Papers.arxiv_2411_10904
