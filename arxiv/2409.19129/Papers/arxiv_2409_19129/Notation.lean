module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Data.Real.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Order.Partition.Finpartition

/-!
# Clustering Partitions, Refinement Cells, and Hamming Distance (`arXiv:2409.19129`)

This module formalizes the foundational clustering partition combinatorics, refinement cell
decompositions, and permutation-invariant Hamming distance from Yu Zheng, Leo L. Duan, and
Arkaprava Roy, *"Consistency of Graphical Model-based Clustering: Robust Clustering using Bayesian
Spanning Forest"* (`arXiv:2409.19129`, `CC0 1.0`).

## Main declarations

* `LabeledPartition`: an ordered `K`-tuple `(V₁, ..., V_K)` of nonempty pairwise disjoint finsets
  partitioning a finite type `α`.
* `LabeledPartition.labelOf`, `LabeledPartition.mem_parts_labelOf`,
  `LabeledPartition.labelOf_eq_iff`, `LabeledPartition.parts_eq_filter_labelOf`,
  `LabeledPartition.labelOf_injective`: the cluster assignment map `z_i : Fin K`.
* `LabeledPartition.sameCluster`, `sameClusterPartition`,
  `LabeledPartition.sameCluster_toFinpartition_iff`: the within-cluster equivalence relation
  `s ~ t`.
* `LabeledPartition.EquivRel`, `LabeledPartition.toFinpartition`,
  `LabeledPartition.fromFinpartition`, `LabeledPartition.equivRel_iff_toFinpartition`: equivalence
  of labeled partitions up to label permutation, and the canonical bridge to Mathlib's
  `Finpartition`.
* `LabeledPartition.card_labeledPartition_le_pow`, `LabeledPartition.permuteLabels`,
  `LabeledPartition.fiberEquivPerm`, `LabeledPartition.card_fiber_toFinpartition`,
  `LabeledPartition.sum_equivClass_of_permInvariant`,
  `LabeledPartition.factorial_mul_card_finpartition_eq_card_labeledPartition`,
  `LabeledPartition.factorial_mul_card_finpartition_le_pow`: combinatorial cardinality bounds and
  the exact `K!` fiber theorem for relabeling equivalence classes.
* `LabeledPartition.Refines`, `LabeledPartition.refines_iff_toFinpartition_le`: cluster refinement
  matching `Finpartition`'s partial order.
* `card_le_card_inf_left`, `card_le_card_inf_right`, `card_inf_eq_right_iff`,
  `card_inf_eq_left_iff`, `card_inf_eq_right_iff_eq_of_card_eq`,
  `card_parts_add_one_le_card_inf_of_ne`, `parts_inf_eq_biUnion_restrict_left`,
  `parts_inf_eq_biUnion_restrict_right`, `sum_card_restrict_left`, `sum_card_restrict_right`,
  `prod_parts_inf_eq_left`, `prod_parts_inf_eq_right`, `part_restrict_eq_iff_sameCluster`,
  `not_sameCluster_of_part_restrict_ne`: common refinement (`W_ij = V_i ∩ V⁰_j`) fiber
  decompositions and equality/cardinality characterizations.
* `LabeledPartition.hammingDist`, `LabeledPartition.hammingDistPartition`,
  `LabeledPartition.hammingDist_eq_zero_iff`, `LabeledPartition.hammingDistPartition_eq_zero_iff`:
  permutation-invariant Hamming distance `d_H`.
* `LabeledPartition.fig2bWitness`: concrete `Fin 5` example illustrating Figure 2(b) with `K* = 4`
  intersection cells and `hammingDist = 2`.

## Source correspondence

* Section 2.1 (`main_bj.tex` lines 110–113): `LabeledPartition`, `LabeledPartition.labelOf`,
  `LabeledPartition.sameCluster`, `sameClusterPartition`.
* Section 2.3 (`main_bj.tex` lines 261–268): `LabeledPartition.EquivRel`,
  `LabeledPartition.toFinpartition`, `LabeledPartition.fromFinpartition`,
  `LabeledPartition.permuteLabels`, `LabeledPartition.fiberEquivPerm`,
  `LabeledPartition.card_fiber_toFinpartition`, `LabeledPartition.sum_equivClass_of_permInvariant`.
* Section 3.3 (`main_bj.tex` lines 597–599): `LabeledPartition.hammingDist`,
  `LabeledPartition.hammingDistPartition`.
* Section 5.1 (`main_bj.tex` lines 862–878, Figure 2(b) lines 942–1003):
  `LabeledPartition.Refines`, `parts_inf_eq_biUnion_restrict_left`,
  `parts_inf_eq_biUnion_restrict_right`, `prod_parts_inf_eq_left`, `prod_parts_inf_eq_right`,
  `LabeledPartition.fig2bWitness`.
* Supplementary Section S2 (`main_bj.tex` lines 1526, 1542, 1634, 1650, 1657):
  `LabeledPartition.card_labeledPartition_le_pow`,
  `LabeledPartition.factorial_mul_card_finpartition_eq_card_labeledPartition`,
  `LabeledPartition.factorial_mul_card_finpartition_le_pow`, `sum_card_restrict_left`,
  `sum_card_restrict_right`, `card_inf_eq_right_iff_eq_of_card_eq`,
  `not_sameCluster_of_part_restrict_ne`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2409_19129

section SameClusterPartition

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Two elements `s, t : α` belong to the same cluster of a partition `P` of `Finset.univ` if
`P.part s = P.part t`. -/
def sameClusterPartition (P : Finpartition (Finset.univ : Finset α)) (s t : α) : Prop :=
  P.part s = P.part t

lemma sameClusterPartition_def (P : Finpartition (Finset.univ : Finset α)) (s t : α) :
    sameClusterPartition P s t = (P.part s = P.part t) := rfl

@[simp, grind =]
lemma sameClusterPartition_iff {P : Finpartition (Finset.univ : Finset α)} {s t : α} :
    sameClusterPartition P s t ↔ P.part s = P.part t := Iff.rfl

/-- `sameClusterPartition` is reflexive. -/
theorem sameClusterPartition_refl (P : Finpartition (Finset.univ : Finset α)) (s : α) :
    sameClusterPartition P s s := rfl

/-- `sameClusterPartition` is symmetric. -/
theorem sameClusterPartition_symm {P : Finpartition (Finset.univ : Finset α)} {s t : α}
    (h : sameClusterPartition P s t) : sameClusterPartition P t s := h.symm

/-- `sameClusterPartition` is transitive. -/
theorem sameClusterPartition_trans {P : Finpartition (Finset.univ : Finset α)} {s t u : α}
    (hst : sameClusterPartition P s t) (htu : sameClusterPartition P t u) :
    sameClusterPartition P s u := hst.trans htu

lemma sameClusterPartition_comm {P : Finpartition (Finset.univ : Finset α)} {s t : α} :
    sameClusterPartition P s t ↔ sameClusterPartition P t s := eq_comm

/-- Two elements belong to the same cluster of `P` if and only if they share a part of `P`. -/
theorem sameClusterPartition_iff_exists {P : Finpartition (Finset.univ : Finset α)} {s t : α} :
    sameClusterPartition P s t ↔ ∃ A ∈ P.parts, s ∈ A ∧ t ∈ A := by
  refine ⟨fun h ↦ ⟨P.part t, P.part_mem.2 (Finset.mem_univ t), ?_,
      P.mem_part (Finset.mem_univ t)⟩, fun ⟨A, hA, hs, ht⟩ ↦ ?_⟩
  · rw [← h]; exact P.mem_part (Finset.mem_univ s)
  · rw [sameClusterPartition_iff, P.part_eq_of_mem hA hs, P.part_eq_of_mem hA ht]

/-- `sameClusterPartition` on a partition of `Finset.univ` is decidable. -/
instance instDecidableRelSameClusterPartition (P : Finpartition (Finset.univ : Finset α)) :
    DecidableRel (sameClusterPartition P) := fun _ _ ↦ inferInstanceAs (Decidable (_ = _))

end SameClusterPartition

section RefinementCells

section GeneralLattice

variable {α : Type*} [DistribLattice α] [OrderBot α] [DecidableEq α] {a : α}

/-- Refining by `P₀` cannot decrease the number of parts of `P`. -/
theorem card_le_card_inf_left (P P₀ : Finpartition a) :
    P.parts.card ≤ (P ⊓ P₀).parts.card :=
  Finpartition.card_mono inf_le_left

/-- Refining by `P` cannot decrease the number of parts of `P₀`. -/
theorem card_le_card_inf_right (P P₀ : Finpartition a) :
    P₀.parts.card ≤ (P ⊓ P₀).parts.card :=
  Finpartition.card_mono inf_le_right

end GeneralLattice

section FinsetRefinementCells

variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- The common refinement `P ⊓ P₀` has the same number of parts as `P₀` if and only if `P₀`
refines `P`. -/
theorem card_inf_eq_right_iff (P P₀ : Finpartition s) :
    (P ⊓ P₀).parts.card = P₀.parts.card ↔ P₀ ≤ P := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [inf_eq_right.2 h]⟩
  have heq : P ⊓ P₀ = P₀ := Finpartition.eq_of_le_of_card_parts_le inf_le_right h.le
  exact inf_eq_right.1 heq

/-- The common refinement `P ⊓ P₀` has the same number of parts as `P` if and only if `P`
refines `P₀`. -/
theorem card_inf_eq_left_iff (P P₀ : Finpartition s) :
    (P ⊓ P₀).parts.card = P.parts.card ↔ P ≤ P₀ := by
  rw [inf_comm]
  exact card_inf_eq_right_iff P₀ P

/-- When `P` and `P₀` have the same number of parts, their common refinement has that same number
of parts if and only if `P = P₀`. -/
theorem card_inf_eq_right_iff_eq_of_card_eq {P P₀ : Finpartition s}
    (hcard : P.parts.card = P₀.parts.card) :
    (P ⊓ P₀).parts.card = P₀.parts.card ↔ P = P₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, inf_idem]⟩
  have hle : P₀ ≤ P := (card_inf_eq_right_iff P P₀).1 h
  exact (Finpartition.eq_of_le_of_card_parts_le hle hcard.symm.le).symm

/-- When `P` and `P₀` have the same number of parts and `P ≠ P₀`, their common refinement has
strictly more parts than `P₀`. -/
theorem card_parts_add_one_le_card_inf_of_ne {P P₀ : Finpartition s}
    (hcard : P.parts.card = P₀.parts.card) (hne : P ≠ P₀) :
    P₀.parts.card + 1 ≤ (P ⊓ P₀).parts.card := by
  have hle : P₀.parts.card ≤ (P ⊓ P₀).parts.card := card_le_card_inf_right P P₀
  have hne_card : (P ⊓ P₀).parts.card ≠ P₀.parts.card :=
    fun h ↦ hne ((card_inf_eq_right_iff_eq_of_card_eq hcard).1 h)
  omega

private theorem restrict_inf_eq_right (P P₀ : Finpartition s) {A : Finset α}
    (hA : A ∈ P.parts) :
    (P ⊓ P₀).restrict (P.le hA) = P₀.restrict (P.le hA) := by
  ext W
  simp only [Finpartition.parts_restrict, Finpartition.parts_inf, Finset.mem_erase,
    Finset.bot_eq_empty, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨hW, C, ⟨_, B, D, ⟨hB, hD⟩, rfl⟩, rfl⟩
    refine ⟨hW, D, hD, ?_⟩
    rcases eq_or_ne B A with rfl | hBA
    · ext x; simp only [Finset.mem_inter]; tauto
    · have hdisj : Disjoint B A := P.disjoint hB hA hBA
      exfalso; apply hW; ext x
      simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro ⟨hxB, _⟩ hxA; exact Finset.disjoint_left.1 hdisj hxB hxA
  · rintro ⟨hW, D, hD, rfl⟩
    refine ⟨hW, A ∩ D, ⟨(Finset.nonempty_iff_ne_empty.2 hW).elim fun x hx ↦
      Finset.ne_empty_of_mem (a := x) (s := A ∩ D)
        (Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hx).2, (Finset.mem_inter.1 hx).1⟩),
      A, D, ⟨hA, hD⟩, rfl⟩, ?_⟩
    ext x; simp only [Finset.mem_inter]; tauto

private theorem inf_eq_bind_restrict (P P₀ : Finpartition s) :
    P ⊓ P₀ = P.bind (fun _ hA ↦ P₀.restrict (P.le hA)) := by
  have hbind := Finpartition.bind_restrict (P := P) (Q := P ⊓ P₀) inf_le_left
  calc
    P ⊓ P₀ = P.bind (fun _ hA ↦ (P ⊓ P₀).restrict (P.le hA)) := hbind.symm
    _ = P.bind (fun _ hA ↦ P₀.restrict (P.le hA)) := by
      ext W; simp only [Finpartition.mem_bind]
      exact exists_congr fun _ ↦ exists_congr fun hA ↦ by rw [restrict_inf_eq_right P P₀ hA]

/-- The parts of the restrictions `P₀.restrict (P.le A.2)` indexed by `A : P.parts` are
pairwise disjoint finsets of parts. -/
theorem pairwiseDisjoint_parts_restrict_left (P P₀ : Finpartition s) :
    (Set.univ : Set P.parts).PairwiseDisjoint
      (fun A : P.parts ↦ (P₀.restrict (P.le A.2)).parts) := by
  intro A _ B _ hAB
  rw [Function.onFun, Finset.disjoint_left]
  intro W hWA hWB
  have hne : W ≠ ∅ := (P₀.restrict (P.le A.2)).ne_empty hWA
  have hWA_sub : W ⊆ A.1 := (P₀.restrict (P.le A.2)).le hWA
  have hWB_sub : W ⊆ B.1 := (P₀.restrict (P.le B.2)).le hWB
  have hdisj : Disjoint A.1 B.1 := P.disjoint A.2 B.2 (Subtype.coe_injective.ne hAB)
  exact hne (Finset.eq_empty_iff_forall_notMem.2
    fun x hx ↦ Finset.disjoint_left.1 hdisj (hWA_sub hx) (hWB_sub hx))

/-- The parts of the restrictions `P.restrict (P₀.le B.2)` indexed by `B : P₀.parts` are
pairwise disjoint finsets of parts. -/
theorem pairwiseDisjoint_parts_restrict_right (P P₀ : Finpartition s) :
    (Set.univ : Set P₀.parts).PairwiseDisjoint
      (fun B : P₀.parts ↦ (P.restrict (P₀.le B.2)).parts) :=
  pairwiseDisjoint_parts_restrict_left P₀ P

/-- The parts of `P ⊓ P₀` decompose as the disjoint union of the parts of
`P₀.restrict (P.le A.2)` over `A : P.parts`. -/
theorem parts_inf_eq_biUnion_restrict_left (P P₀ : Finpartition s) :
    (P ⊓ P₀).parts =
      (Finset.univ : Finset P.parts).biUnion (fun A ↦ (P₀.restrict (P.le A.2)).parts) := by
  rw [inf_eq_bind_restrict, Finpartition.bind_parts, Finset.univ_eq_attach]

/-- The parts of `P ⊓ P₀` decompose as the disjoint union of the parts of
`P.restrict (P₀.le B.2)` over `B : P₀.parts`. -/
theorem parts_inf_eq_biUnion_restrict_right (P P₀ : Finpartition s) :
    (P ⊓ P₀).parts =
      (Finset.univ : Finset P₀.parts).biUnion (fun B ↦ (P.restrict (P₀.le B.2)).parts) := by
  rw [inf_comm]
  exact parts_inf_eq_biUnion_restrict_left P₀ P

/-- The total number of intersection cells `(P ⊓ P₀).parts.card` equals the sum of the
restricted part counts over `A : P.parts` (`K* = ∑_i a_i`). -/
theorem sum_card_restrict_left (P P₀ : Finpartition s) :
    ∑ A : P.parts, (P₀.restrict (P.le A.2)).parts.card = (P ⊓ P₀).parts.card := by
  rw [inf_eq_bind_restrict, Finpartition.card_bind, Finset.univ_eq_attach]

/-- The total number of intersection cells `(P ⊓ P₀).parts.card` equals the sum of the
restricted part counts over `B : P₀.parts` (`K* = ∑_j b_j`). -/
theorem sum_card_restrict_right (P P₀ : Finpartition s) :
    ∑ B : P₀.parts, (P.restrict (P₀.le B.2)).parts.card = (P ⊓ P₀).parts.card := by
  rw [inf_comm]
  exact sum_card_restrict_left P₀ P

/-- A product over all intersection cells `(P ⊓ P₀).parts` factors across the parts of `P` and
the restricted cells inside each part. -/
@[to_additive]
theorem prod_parts_inf_eq_left {M : Type*} [CommMonoid M] (P P₀ : Finpartition s)
    (g : Finset α → M) :
    ∏ W ∈ (P ⊓ P₀).parts, g W =
      ∏ A : P.parts, ∏ W ∈ (P₀.restrict (P.le A.2)).parts, g W := by
  rw [inf_eq_bind_restrict, Finpartition.prod_parts_bind, Finset.univ_eq_attach]

/-- A product over all intersection cells `(P ⊓ P₀).parts` factors across the parts of `P₀` and
the restricted cells inside each part. -/
@[to_additive]
theorem prod_parts_inf_eq_right {M : Type*} [CommMonoid M] (P P₀ : Finpartition s)
    (g : Finset α → M) :
    ∏ W ∈ (P ⊓ P₀).parts, g W =
      ∏ B : P₀.parts, ∏ W ∈ (P.restrict (P₀.le B.2)).parts, g W := by
  rw [inf_comm]
  exact prod_parts_inf_eq_left P₀ P g

end FinsetRefinementCells

section SameClusterRestrict

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Two points in the same part `A ∈ P.parts` belong to the same part of `P₀.restrict (P.le hA)`
if and only if they belong to the same cluster of `P₀`. -/
theorem part_restrict_eq_iff_sameCluster {P P₀ : Finpartition (Finset.univ : Finset α)}
    {A : Finset α} (hA : A ∈ P.parts) {a b : α} (ha : a ∈ A) (hb : b ∈ A) :
    (P₀.restrict (P.le hA)).part a = (P₀.restrict (P.le hA)).part b ↔
      sameClusterPartition P₀ a b := by
  rw [Finpartition.part_restrict _ _ ha, Finpartition.part_restrict _ _ hb,
    sameClusterPartition_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have ha_mem : a ∈ P₀.part b ∩ A := by
    rw [← h]
    exact Finset.mem_inter.2 ⟨P₀.mem_part (Finset.mem_univ a), ha⟩
  exact P₀.part_eq_of_mem (P₀.part_mem.2 (Finset.mem_univ b)) (Finset.mem_inter.1 ha_mem).1

/-- Points in a common part `A` of `P` that lie in the same cluster of `P₀` stay in the same
part of the restriction `P₀.restrict (P.le hA)`. -/
theorem part_restrict_eq_of_sameCluster {P P₀ : Finpartition (Finset.univ : Finset α)}
    {A : Finset α} (hA : A ∈ P.parts) {a b : α} (ha : a ∈ A) (hb : b ∈ A)
    (h : sameClusterPartition P₀ a b) :
    (P₀.restrict (P.le hA)).part a = (P₀.restrict (P.le hA)).part b :=
  (part_restrict_eq_iff_sameCluster hA ha hb).2 h

/-- Points in a common part `A` of `P` that belong to distinct parts of `P₀.restrict (P.le hA)`
do not belong to the same cluster of `P₀`. -/
theorem not_sameCluster_of_part_restrict_ne {P P₀ : Finpartition (Finset.univ : Finset α)}
    {A : Finset α} (hA : A ∈ P.parts) {a b : α} (ha : a ∈ A) (hb : b ∈ A)
    (h : (P₀.restrict (P.le hA)).part a ≠ (P₀.restrict (P.le hA)).part b) :
    ¬ sameClusterPartition P₀ a b :=
  fun hsc ↦ h (part_restrict_eq_of_sameCluster hA ha hb hsc)

end SameClusterRestrict

end RefinementCells

/-- A `K`-cluster labeled partition of a finite type `α`, representing an ordered tuple
`(V₁, ..., V_K)` of nonempty pairwise disjoint subsets whose union is `Finset.univ`. -/
@[ext]
structure LabeledPartition (α : Type*) [Fintype α] [DecidableEq α] (K : ℕ) where
  /-- The indexed family of cluster subsets `V_k ⊆ Finset.univ`. -/
  parts : Fin K → Finset α
  /-- Every cluster subset is nonempty. -/
  nonempty : ∀ k, (parts k).Nonempty
  /-- Distinct cluster indices map to disjoint subsets. -/
  pairwiseDisjoint : Pairwise (Function.onFun Disjoint parts)
  /-- The union of all cluster subsets covers `Finset.univ`. -/
  biUnion_eq : Finset.univ.biUnion parts = Finset.univ

namespace LabeledPartition

section Basic

variable {α : Type*} [Fintype α] [DecidableEq α] {K : ℕ}

/-- Two labeled partitions with identical parts at every index are equal. -/
theorem ext_parts {V₁ V₂ : LabeledPartition α K} (h : ∀ k, V₁.parts k = V₂.parts k) :
    V₁ = V₂ :=
  LabeledPartition.ext (funext h)

/-- Characterization of equality of labeled partitions by pointwise equality of parts. -/
theorem ext_parts_iff {V₁ V₂ : LabeledPartition α K} :
    V₁ = V₂ ↔ ∀ k, V₁.parts k = V₂.parts k :=
  ⟨fun h k ↦ by rw [h], ext_parts⟩

/-- Equality of `K`-labeled partitions is decidable. -/
instance instDecidableEq : DecidableEq (LabeledPartition α K) :=
  fun V₁ V₂ ↦ decidable_of_iff (∀ k, V₁.parts k = V₂.parts k) ext_parts_iff.symm

/-- Every element `i : α` lies in some cluster `V.parts k`. -/
theorem exists_mem (V : LabeledPartition α K) (i : α) : ∃ k, i ∈ V.parts k := by
  have hi : i ∈ Finset.univ.biUnion V.parts := V.biUnion_eq ▸ Finset.mem_univ i
  simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and] using hi

/-- Membership in two parts of `V` forces their cluster indices to coincide. -/
theorem eq_of_mem_parts (V : LabeledPartition α K) {k₁ k₂ : Fin K} {i : α}
    (h₁ : i ∈ V.parts k₁) (h₂ : i ∈ V.parts k₂) : k₁ = k₂ := by
  by_contra hne
  exact Finset.disjoint_left.1 (V.pairwiseDisjoint hne) h₁ h₂

/-- Every element `i : α` belongs to a unique cluster index `k : Fin K`. -/
theorem existsUnique_mem (V : LabeledPartition α K) (i : α) : ∃! k, i ∈ V.parts k := by
  obtain ⟨k, hk⟩ := V.exists_mem i
  exact ⟨k, hk, fun k' hk' ↦ V.eq_of_mem_parts hk' hk⟩

/-- Every element `i : α` belongs to a unique cluster index `k ∈ Finset.univ`. -/
theorem existsUnique_mem_univ (V : LabeledPartition α K) (i : α) :
    ∃! k, k ∈ (Finset.univ : Finset (Fin K)) ∧ i ∈ V.parts k := by
  obtain ⟨k, hk, huniq⟩ := V.existsUnique_mem i
  exact ⟨k, ⟨Finset.mem_univ k, hk⟩, fun k' ⟨_, hk'⟩ ↦ huniq k' hk'⟩

/-- The cluster label `z_i : Fin K` assigned to `i : α` by unique membership in `V.parts`. -/
def labelOf (V : LabeledPartition α K) (i : α) : Fin K :=
  Finset.univ.choose (fun k ↦ i ∈ V.parts k) (V.existsUnique_mem_univ i)

lemma labelOf_def (V : LabeledPartition α K) (i : α) :
    V.labelOf i = Finset.univ.choose (fun k ↦ i ∈ V.parts k) (V.existsUnique_mem_univ i) :=
  rfl

/-- Every point belongs to the part indexed by its `labelOf` assignment. -/
@[simp]
theorem mem_parts_labelOf (V : LabeledPartition α K) (i : α) :
    i ∈ V.parts (V.labelOf i) :=
  Finset.choose_property (fun k ↦ i ∈ V.parts k) Finset.univ (V.existsUnique_mem_univ i)

grind_pattern mem_parts_labelOf => V.parts (V.labelOf i)

/-- `V.labelOf i = k` if and only if `i ∈ V.parts k`. -/
@[simp]
theorem labelOf_eq_iff {V : LabeledPartition α K} {i : α} {k : Fin K} :
    V.labelOf i = k ↔ i ∈ V.parts k := by
  rw [labelOf_def, Finset.choose_eq_iff]
  simp only [Finset.mem_univ, true_and]

grind_pattern labelOf_eq_iff => i ∈ V.parts k

/-- Each cluster subset `V.parts k` is the fiber `{i : α | V.labelOf i = k}`. -/
theorem parts_eq_filter_labelOf (V : LabeledPartition α K) (k : Fin K) :
    V.parts k = Finset.univ.filter (fun i ↦ V.labelOf i = k) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, labelOf_eq_iff]

/-- The map `V ↦ V.labelOf` is injective on `LabeledPartition α K`. -/
theorem labelOf_injective :
    Function.Injective (fun V : LabeledPartition α K ↦ V.labelOf) := by
  intro V₁ V₂ h
  dsimp only at h
  refine ext_parts fun k ↦ ?_
  rw [parts_eq_filter_labelOf, parts_eq_filter_labelOf, h]

/-- The cluster assignment `V.labelOf : α → Fin K` is surjective because all parts are
nonempty. -/
theorem labelOf_surjective (V : LabeledPartition α K) : Function.Surjective V.labelOf := by
  intro k
  obtain ⟨i, hi⟩ := V.nonempty k
  exact ⟨i, labelOf_eq_iff.2 hi⟩

/-- The map `V.parts : Fin K → Finset α` is injective because all parts are nonempty and
pairwise disjoint. -/
theorem parts_injective (V : LabeledPartition α K) : Function.Injective V.parts := by
  intro k₁ k₂ h
  obtain ⟨i, hi⟩ := V.nonempty k₁
  exact V.eq_of_mem_parts hi (h ▸ hi)

/-- Cast a labeled partition along an equality `hK : K₁ = K₂`. -/
def cast {K₁ K₂ : ℕ} (hK : K₁ = K₂) (V : LabeledPartition α K₁) : LabeledPartition α K₂ where
  parts k := V.parts (Fin.cast hK.symm k)
  nonempty k := V.nonempty (Fin.cast hK.symm k)
  pairwiseDisjoint _ _ hne := V.pairwiseDisjoint (fun h ↦ hne (Fin.cast_injective hK.symm h))
  biUnion_eq := by
    subst hK
    simpa only [Fin.cast_refl, id_eq] using V.biUnion_eq

@[simp]
lemma parts_cast {K₁ K₂ : ℕ} (hK : K₁ = K₂) (V : LabeledPartition α K₁) (k : Fin K₂) :
    (V.cast hK).parts k = V.parts (Fin.cast hK.symm k) := rfl

@[simp]
lemma labelOf_cast {K₁ K₂ : ℕ} (hK : K₁ = K₂) (V : LabeledPartition α K₁) (i : α) :
    (V.cast hK).labelOf i = Fin.cast hK (V.labelOf i) := by
  rw [labelOf_eq_iff, parts_cast, Fin.cast_cast, Fin.cast_refl, id_eq]
  exact V.mem_parts_labelOf i

@[simp]
lemma cast_rfl (V : LabeledPartition α K) : V.cast rfl = V :=
  ext_parts fun _ ↦ rfl

end Basic

section SameCluster

variable {α : Type*} [Fintype α] [DecidableEq α] {K : ℕ}

/-- Two elements `s, t : α` are in the same cluster of `V` (`s ~ t`) if they receive the same
label `V.labelOf s = V.labelOf t`. -/
def sameCluster (V : LabeledPartition α K) (s t : α) : Prop :=
  V.labelOf s = V.labelOf t

lemma sameCluster_def (V : LabeledPartition α K) (s t : α) :
    V.sameCluster s t = (V.labelOf s = V.labelOf t) := rfl

@[simp, grind =]
lemma sameCluster_iff {V : LabeledPartition α K} {s t : α} :
    V.sameCluster s t ↔ V.labelOf s = V.labelOf t := Iff.rfl

/-- `sameCluster` is reflexive. -/
theorem sameCluster_refl (V : LabeledPartition α K) (s : α) : V.sameCluster s s := rfl

/-- `sameCluster` is symmetric. -/
theorem sameCluster_symm {V : LabeledPartition α K} {s t : α}
    (h : V.sameCluster s t) : V.sameCluster t s := h.symm

/-- `sameCluster` is transitive. -/
theorem sameCluster_trans {V : LabeledPartition α K} {s t u : α}
    (hst : V.sameCluster s t) (htu : V.sameCluster t u) : V.sameCluster s u :=
  hst.trans htu

lemma sameCluster_comm {V : LabeledPartition α K} {s t : α} :
    V.sameCluster s t ↔ V.sameCluster t s := eq_comm

/-- Two elements belong to the same cluster of `V` if and only if they belong to a common part
`V.parts k`. -/
theorem sameCluster_iff_exists {V : LabeledPartition α K} {s t : α} :
    V.sameCluster s t ↔ ∃ k, s ∈ V.parts k ∧ t ∈ V.parts k := by
  refine ⟨fun h ↦ ⟨V.labelOf t, ?_, V.mem_parts_labelOf t⟩, fun ⟨k, hs, ht⟩ ↦ ?_⟩
  · rw [← h]
    exact V.mem_parts_labelOf s
  · rw [sameCluster_iff, labelOf_eq_iff.2 hs, labelOf_eq_iff.2 ht]

/-- `sameCluster` on a labeled partition is decidable. -/
instance instDecidableRelSameCluster (V : LabeledPartition α K) : DecidableRel V.sameCluster :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = _))

end SameCluster

section FinpartitionBridge

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Two labeled partitions `V₁` and `V₂` are equivalent (`V₁ ~ V₂`) if they have the same number
of clusters and agree up to a permutation of cluster labels. -/
def EquivRel {K₁ K₂ : ℕ} (V₁ : LabeledPartition α K₁) (V₂ : LabeledPartition α K₂) : Prop :=
  ∃ (hK : K₁ = K₂) (ψ : Equiv.Perm (Fin K₂)),
    ∀ k : Fin K₁, V₁.parts k = V₂.parts (ψ (Fin.cast hK k))

lemma equivRel_def {K₁ K₂ : ℕ} (V₁ : LabeledPartition α K₁) (V₂ : LabeledPartition α K₂) :
    EquivRel V₁ V₂ =
      (∃ (hK : K₁ = K₂) (ψ : Equiv.Perm (Fin K₂)),
        ∀ k : Fin K₁, V₁.parts k = V₂.parts (ψ (Fin.cast hK k))) := rfl

/-- `EquivRel` is reflexive. -/
theorem equivRel_refl {K : ℕ} (V : LabeledPartition α K) : EquivRel V V := ⟨rfl, 1, fun _ ↦ rfl⟩

/-- `EquivRel` is symmetric. -/
theorem EquivRel.symm {K₁ K₂ : ℕ} {V₁ : LabeledPartition α K₁} {V₂ : LabeledPartition α K₂}
    (h : EquivRel V₁ V₂) : EquivRel V₂ V₁ := by
  rcases h with ⟨rfl, ψ, hparts⟩
  refine ⟨rfl, ψ.symm, fun k ↦ ?_⟩
  simpa only [Fin.cast_refl, id_eq, Equiv.apply_symm_apply] using (hparts (ψ.symm k)).symm

/-- `EquivRel` is transitive. -/
theorem EquivRel.trans {K₁ K₂ K₃ : ℕ} {V₁ : LabeledPartition α K₁}
    {V₂ : LabeledPartition α K₂} {V₃ : LabeledPartition α K₃}
    (h₁₂ : EquivRel V₁ V₂) (h₂₃ : EquivRel V₂ V₃) : EquivRel V₁ V₃ := by
  rcases h₁₂ with ⟨rfl, ψ₁, hparts₁⟩; rcases h₂₃ with ⟨rfl, ψ₂, hparts₂⟩
  refine ⟨rfl, ψ₂ * ψ₁, fun k ↦ ?_⟩
  simpa only [Fin.cast_refl, id_eq, Equiv.Perm.coe_mul, Function.comp_apply] using
    (hparts₁ k).trans (hparts₂ (ψ₁ k))

/-- Equivalence of same-size labeled partitions reduces to existence of a permutation of `Fin K`. -/
theorem equivRel_same_iff {K : ℕ} {V₁ V₂ : LabeledPartition α K} :
    EquivRel V₁ V₂ ↔ ∃ ψ : Equiv.Perm (Fin K), ∀ k, V₁.parts k = V₂.parts (ψ k) :=
  ⟨fun ⟨_, ψ, h⟩ ↦ ⟨ψ, h⟩, fun ⟨ψ, h⟩ ↦ ⟨rfl, ψ, h⟩⟩

/-- Equivalence of labeled partitions preserves the `sameCluster` relation. -/
theorem EquivRel.sameCluster_iff {K₁ K₂ : ℕ} {V₁ : LabeledPartition α K₁}
    {V₂ : LabeledPartition α K₂} (h : EquivRel V₁ V₂) {s t : α} :
    V₁.sameCluster s t ↔ V₂.sameCluster s t := by
  rcases h with ⟨rfl, ψ, hparts⟩
  simp only [LabeledPartition.sameCluster_iff_exists]
  exact ⟨fun ⟨k, hs, ht⟩ ↦ ⟨ψ k, hparts k ▸ hs, hparts k ▸ ht⟩, fun ⟨k, hs, ht⟩ ↦
    ⟨ψ.symm k, (hparts (ψ.symm k)).symm ▸ by simpa using hs,
      (hparts (ψ.symm k)).symm ▸ by simpa using ht⟩⟩

/-- Forget the cluster labeling of `V : LabeledPartition α K` to obtain a
`Finpartition (Finset.univ : Finset α)`. -/
def toFinpartition {K : ℕ} (V : LabeledPartition α K) : Finpartition (Finset.univ : Finset α) :=
  Finpartition.ofExistsUnique (Finset.univ.image V.parts)
    (fun _ _ ↦ Finset.subset_univ _)
    (fun a _ ↦ ⟨V.parts (V.labelOf a),
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), V.mem_parts_labelOf a⟩,
      fun _ ⟨hA, ha⟩ ↦ by
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hA; rw [labelOf_eq_iff.2 ha]⟩)
    (fun h ↦ by
      obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h; exact (V.nonempty k).ne_empty hk)

lemma parts_toFinpartition {K : ℕ} (V : LabeledPartition α K) :
    V.toFinpartition.parts = Finset.univ.image V.parts := rfl

/-- Membership in `V.toFinpartition.parts` characterizes the clusters `V.parts k`. -/
@[simp]
theorem mem_toFinpartition_parts {K : ℕ} {V : LabeledPartition α K} {A : Finset α} :
    A ∈ V.toFinpartition.parts ↔ ∃ k, V.parts k = A := by
  simp only [parts_toFinpartition, Finset.mem_image, Finset.mem_univ, true_and]

/-- The underlying `Finpartition` of `V : LabeledPartition α K` has `K` parts. -/
@[simp]
theorem card_toFinpartition_parts {K : ℕ} (V : LabeledPartition α K) :
    V.toFinpartition.parts.card = K := by
  rw [parts_toFinpartition, Finset.card_image_of_injective _ V.parts_injective, Finset.card_fin]

/-- The part of `V.toFinpartition` containing `i` is `V.parts (V.labelOf i)`. -/
@[simp]
theorem part_toFinpartition {K : ℕ} (V : LabeledPartition α K) (i : α) :
    V.toFinpartition.part i = V.parts (V.labelOf i) :=
  Finpartition.part_eq_of_mem _ (mem_toFinpartition_parts.2 ⟨V.labelOf i, rfl⟩)
    (V.mem_parts_labelOf i)

/-- Two points belong to the same cluster of `V.toFinpartition` if and only if they belong to the
same cluster of `V`. -/
theorem sameCluster_toFinpartition_iff {K : ℕ} {V : LabeledPartition α K} {s t : α} :
    sameClusterPartition V.toFinpartition s t ↔ V.sameCluster s t := by
  rw [sameClusterPartition_iff, part_toFinpartition, part_toFinpartition,
    LabeledPartition.sameCluster_iff]
  exact ⟨fun h ↦ V.parts_injective h, fun h ↦ by rw [h]⟩

/-- Casting the cluster count preserves the underlying `Finpartition`. -/
@[simp]
theorem toFinpartition_cast {K₁ K₂ : ℕ} (hK : K₁ = K₂) (V : LabeledPartition α K₁) :
    (V.cast hK).toFinpartition = V.toFinpartition := by subst hK; rfl

/-- Two labeled partitions are equivalent up to relabeling if and only if they induce the same
`Finpartition` of `Finset.univ`. -/
theorem equivRel_iff_toFinpartition {K₁ K₂ : ℕ} {V₁ : LabeledPartition α K₁}
    {V₂ : LabeledPartition α K₂} :
    EquivRel V₁ V₂ ↔ V₁.toFinpartition = V₂.toFinpartition := by
  constructor
  · rintro ⟨hK, ψ, hparts⟩
    subst hK
    have hparts' : ∀ k, V₁.parts k = V₂.parts (ψ k) := by
      simpa only [Fin.cast_refl, id_eq] using hparts
    ext A
    simp only [mem_toFinpartition_parts]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨ψ k, (hparts' k).symm.trans hk⟩,
      fun ⟨k, hk⟩ ↦ ⟨ψ.symm k, (hparts' (ψ.symm k)).trans (by simpa using hk)⟩⟩
  · intro hP
    have hK : K₁ = K₂ := by
      rw [← V₁.card_toFinpartition_parts, hP, V₂.card_toFinpartition_parts]
    subst hK
    have hex : ∀ k : Fin K₁, ∃ j : Fin K₁, V₁.parts k = V₂.parts j := fun k ↦ by
      have hk : V₁.parts k ∈ V₂.toFinpartition.parts :=
        hP ▸ mem_toFinpartition_parts.2 ⟨k, rfl⟩
      obtain ⟨j, hj⟩ := mem_toFinpartition_parts.1 hk
      exact ⟨j, hj.symm⟩
    choose f hf using hex
    have hfinj : Function.Injective f := fun k₁ k₂ hk ↦
      V₁.parts_injective ((hf k₁).trans (by rw [hk, ← hf k₂]))
    have hfbi : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, rfl⟩
    exact ⟨rfl, Equiv.ofBijective f hfbi, hf⟩

/-- Choose a canonical labeling `Fin P.parts.card ≃ P.parts` for an unordered partition
`P : Finpartition (Finset.univ : Finset α)`. -/
noncomputable def fromFinpartition (P : Finpartition (Finset.univ : Finset α)) :
    LabeledPartition α P.parts.card where
  parts k := (P.parts.equivFin.symm k).1
  nonempty k := P.nonempty_of_mem_parts (P.parts.equivFin.symm k).2
  pairwiseDisjoint _ _ hne :=
    P.disjoint (P.parts.equivFin.symm _).2 (P.parts.equivFin.symm _).2
      (Subtype.coe_injective.ne ((P.parts.equivFin.symm).injective.ne hne))
  biUnion_eq := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    obtain ⟨A, hA, hxA⟩ := P.exists_mem (Finset.mem_univ x)
    refine ⟨P.parts.equivFin ⟨A, hA⟩, ?_⟩
    simpa only [Equiv.symm_apply_apply] using hxA

/-- Forgetting the chosen labeling of `fromFinpartition P` recovers `P`. -/
@[simp]
theorem toFinpartition_fromFinpartition (P : Finpartition (Finset.univ : Finset α)) :
    (fromFinpartition P).toFinpartition = P := by
  ext A
  rw [mem_toFinpartition_parts]
  refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ (P.parts.equivFin.symm k).2, fun hA ↦ ?_⟩
  refine ⟨P.parts.equivFin ⟨A, hA⟩, ?_⟩
  simp only [fromFinpartition, Equiv.symm_apply_apply]

/-- A labeled partition is equivalent to `fromFinpartition V.toFinpartition`. -/
theorem equivRel_fromFinpartition_toFinpartition {K : ℕ} (V : LabeledPartition α K) :
    EquivRel (fromFinpartition V.toFinpartition) V :=
  equivRel_iff_toFinpartition.2 (toFinpartition_fromFinpartition V.toFinpartition)

end FinpartitionBridge

section CountingAndPermutations

section CountingInstances

variable {α : Type*} [Fintype α] [DecidableEq α] {K : ℕ}

/-- Finite type instance on `LabeledPartition α K`. -/
noncomputable instance instFintype : Fintype (LabeledPartition α K) := by
  classical
  exact Fintype.ofEquiv
    { p : Fin K → Finset α //
      (∀ k, (p k).Nonempty) ∧ Pairwise (Function.onFun Disjoint p) ∧
        Finset.univ.biUnion p = Finset.univ }
    { toFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
      invFun := fun V ↦ ⟨V.parts, V.nonempty, V.pairwiseDisjoint, V.biUnion_eq⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

end CountingInstances

/-- The number of `K`-labeled partitions of `α` is at most `K ^ Fintype.card α`. -/
theorem card_labeledPartition_le_pow (α : Type*) [Fintype α] [DecidableEq α] (K : ℕ) :
    Fintype.card (LabeledPartition α K) ≤ K ^ Fintype.card α := by
  simpa only [Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective (fun V : LabeledPartition α K ↦ V.labelOf) labelOf_injective

section Permutations

variable {α : Type*} [Fintype α] [DecidableEq α] {K : ℕ}

/-- Permute the cluster labels of `V : LabeledPartition α K` by `ψ : Equiv.Perm (Fin K)` so that
each element's label transforms by `ψ`. -/
def permuteLabels (V : LabeledPartition α K) (ψ : Equiv.Perm (Fin K)) :
    LabeledPartition α K where
  parts k := V.parts (ψ.symm k)
  nonempty k := V.nonempty (ψ.symm k)
  pairwiseDisjoint _ _ hne := V.pairwiseDisjoint (ψ.symm.injective.ne hne)
  biUnion_eq := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    obtain ⟨k, hk⟩ := V.exists_mem x
    exact ⟨ψ k, by simpa using hk⟩

/-- Each cluster part of `V.permuteLabels ψ` at index `k` is `V.parts (ψ.symm k)`. -/
@[simp]
theorem parts_permuteLabels (V : LabeledPartition α K) (ψ : Equiv.Perm (Fin K)) (k : Fin K) :
    (V.permuteLabels ψ).parts k = V.parts (ψ.symm k) := rfl

/-- Permuting the cluster labels transforms `V.labelOf i` by `ψ`. -/
@[simp]
theorem labelOf_permuteLabels (V : LabeledPartition α K) (ψ : Equiv.Perm (Fin K)) (i : α) :
    (V.permuteLabels ψ).labelOf i = ψ (V.labelOf i) := by
  rw [labelOf_eq_iff, parts_permuteLabels, Equiv.symm_apply_apply]
  exact V.mem_parts_labelOf i

/-- Permuting cluster labels does not change the underlying `Finpartition`. -/
@[simp]
theorem toFinpartition_permuteLabels (V : LabeledPartition α K) (ψ : Equiv.Perm (Fin K)) :
    (V.permuteLabels ψ).toFinpartition = V.toFinpartition := by
  ext A
  simp only [mem_toFinpartition_parts, parts_permuteLabels]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨ψ.symm k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨ψ k, by simpa using hk⟩⟩

/-- Permuting cluster labels yields an equivalent labeled partition. -/
theorem equivRel_permuteLabels (V : LabeledPartition α K) (ψ : Equiv.Perm (Fin K)) :
    EquivRel (V.permuteLabels ψ) V :=
  equivRel_iff_toFinpartition.2 (V.toFinpartition_permuteLabels ψ)

/-- Permuting labels by the identity permutation fixes `V`. -/
@[simp]
theorem permuteLabels_one (V : LabeledPartition α K) : V.permuteLabels 1 = V :=
  ext_parts fun _ ↦ rfl

/-- Iterated label permutations compose as multiplication in `Equiv.Perm (Fin K)`. -/
theorem permuteLabels_mul (V : LabeledPartition α K) (ψ₁ ψ₂ : Equiv.Perm (Fin K)) :
    (V.permuteLabels ψ₁).permuteLabels ψ₂ = V.permuteLabels (ψ₂ * ψ₁) :=
  ext_parts fun _ ↦ rfl

/-- Two labeled partitions with the same underlying `Finpartition` differ by a label
permutation. -/
theorem exists_permuteLabels_eq_of_toFinpartition_eq {V₁ V₂ : LabeledPartition α K}
    (h : V₁.toFinpartition = V₂.toFinpartition) :
    ∃ ψ : Equiv.Perm (Fin K), V₁.permuteLabels ψ = V₂ := by
  obtain ⟨ψ, hparts⟩ := equivRel_same_iff.1 (equivRel_iff_toFinpartition.2 h)
  refine ⟨ψ, ext_parts fun k ↦ ?_⟩
  simpa only [parts_permuteLabels, Equiv.apply_symm_apply] using hparts (ψ.symm k)

/-- Explicit bijection between the fiber `{ V : LabeledPartition α K // V.toFinpartition = P }`
over a `K`-part `Finpartition` `P` and the symmetric group `Equiv.Perm (Fin K)`. -/
noncomputable def fiberEquivPerm (P : Finpartition (Finset.univ : Finset α))
    (hP : P.parts.card = K) :
    { V : LabeledPartition α K // V.toFinpartition = P } ≃ Equiv.Perm (Fin K) :=
  let e₀ : P.parts ≃ Fin K := P.parts.equivFinOfCardEq hP
  { toFun := fun V ↦
      let f : Fin K → Fin K := fun k ↦
        e₀ ⟨V.1.parts k,
          (Finset.ext_iff.1 (congrArg Finpartition.parts V.2) _).1
            (mem_toFinpartition_parts.2 ⟨k, rfl⟩)⟩
      have hinj : Function.Injective f := fun k₁ k₂ h ↦
        V.1.parts_injective (congrArg Subtype.val (e₀.injective h))
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, rfl⟩)
    invFun := fun σ ↦
      ⟨{ parts := fun k ↦ (e₀.symm (σ k)).1
         nonempty := fun k ↦ P.nonempty_of_mem_parts (e₀.symm (σ k)).2
         pairwiseDisjoint := fun k₁ k₂ hne ↦
           P.disjoint (e₀.symm (σ k₁)).2 (e₀.symm (σ k₂)).2
             (Subtype.coe_injective.ne (e₀.symm.injective.ne (σ.injective.ne hne)))
         biUnion_eq := by
           ext x
           simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
           obtain ⟨A, hA, hxA⟩ := P.exists_mem (Finset.mem_univ x)
           refine ⟨σ.symm (e₀ ⟨A, hA⟩), ?_⟩
           simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] using hxA },
       by
         ext A
         rw [mem_toFinpartition_parts]
         refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ (e₀.symm (σ k)).2, fun hA ↦ ?_⟩
         refine ⟨σ.symm (e₀ ⟨A, hA⟩), ?_⟩
         simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]⟩
    left_inv := fun V ↦ by
      refine Subtype.ext (ext_parts fun k ↦ ?_)
      change (e₀.symm (e₀ ⟨V.1.parts k, _⟩)).1 = V.1.parts k
      rw [Equiv.symm_apply_apply]
    right_inv := fun σ ↦ by
      ext k
      change (e₀ ⟨(e₀.symm (σ k)).1, _⟩).val = (σ k).val
      simp only [Subtype.coe_eta, Equiv.apply_symm_apply] }

/-- Every `K`-part `Finpartition` has exact fiber cardinality `K!`. -/
theorem card_fiber_toFinpartition (P : Finpartition (Finset.univ : Finset α))
    (hP : P.parts.card = K) :
    Fintype.card { V : LabeledPartition α K // V.toFinpartition = P } = K.factorial := by
  rw [Fintype.card_congr (fiberEquivPerm P hP), Fintype.card_perm, Fintype.card_fin]

/-- Summing a permutation-invariant function over the `toFinpartition = P` equivalence class
equals `K! * f V₀`. -/
theorem sum_equivClass_of_permInvariant {f : LabeledPartition α K → ℝ}
    (hf : ∀ (V : LabeledPartition α K) (ψ : Equiv.Perm (Fin K)), f (V.permuteLabels ψ) = f V)
    {P : Finpartition (Finset.univ : Finset α)} {V₀ : LabeledPartition α K}
    (hV₀ : V₀.toFinpartition = P) :
    ∑ V ∈ Finset.univ.filter (fun V : LabeledPartition α K ↦ V.toFinpartition = P), f V =
      (K.factorial : ℝ) * f V₀ := by
  have hconst : ∀ V ∈ Finset.univ.filter (fun V : LabeledPartition α K ↦ V.toFinpartition = P),
      f V = f V₀ := by
    intro V hV
    have hPV : V.toFinpartition = P := (Finset.mem_filter.1 hV).2
    obtain ⟨ψ, rfl⟩ := exists_permuteLabels_eq_of_toFinpartition_eq (hV₀.trans hPV.symm)
    exact hf V₀ ψ
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hP : P.parts.card = K := by rw [← hV₀, card_toFinpartition_parts]
  have hcard : (Finset.univ.filter (fun V : LabeledPartition α K ↦ V.toFinpartition = P)).card =
      K.factorial := by
    rw [← Fintype.card_subtype, card_fiber_toFinpartition P hP]
  rw [hcard]

/-- Subtype-indexed form of `sum_equivClass_of_permInvariant`. -/
theorem sum_subtype_equivClass_of_permInvariant {f : LabeledPartition α K → ℝ}
    (hf : ∀ (V : LabeledPartition α K) (ψ : Equiv.Perm (Fin K)), f (V.permuteLabels ψ) = f V)
    {P : Finpartition (Finset.univ : Finset α)} {V₀ : LabeledPartition α K}
    (hV₀ : V₀.toFinpartition = P) :
    ∑ V : { V : LabeledPartition α K // V.toFinpartition = P }, f V.1 =
      (K.factorial : ℝ) * f V₀ := by
  have hconst : ∀ V : { V : LabeledPartition α K // V.toFinpartition = P }, f V.1 = f V₀ := by
    intro V
    obtain ⟨ψ, hψ⟩ := exists_permuteLabels_eq_of_toFinpartition_eq (hV₀.trans V.2.symm)
    rw [← hψ, hf V₀ ψ]
  have hP : P.parts.card = K := by rw [← hV₀, card_toFinpartition_parts]
  rw [Finset.sum_congr rfl (fun V _ ↦ hconst V), Finset.sum_const, Finset.card_univ,
    card_fiber_toFinpartition P hP, nsmul_eq_mul]

end Permutations

/-- The number of labeled `K`-partitions equals `K!` times the number of unordered `K`-part
`Finpartition`s of `Finset.univ`. -/
theorem factorial_mul_card_finpartition_eq_card_labeledPartition
    (α : Type*) [Fintype α] [DecidableEq α] (K : ℕ) :
    K.factorial * #{P : Finpartition (Finset.univ : Finset α) | P.parts.card = K} =
      Fintype.card (LabeledPartition α K) := by
  classical
  let T : Finset (Finpartition (Finset.univ : Finset α)) :=
    Finset.univ.filter (fun P ↦ P.parts.card = K)
  have hmaps : ∀ V ∈ (Finset.univ : Finset (LabeledPartition α K)), V.toFinpartition ∈ T :=
    fun V _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, V.card_toFinpartition_parts⟩
  have hsum := Finset.card_eq_sum_card_fiberwise (f := toFinpartition)
    (s := (Finset.univ : Finset (LabeledPartition α K))) (t := T) hmaps
  rw [Finset.card_univ] at hsum
  have hfib : ∀ P ∈ T, #{V ∈ (Finset.univ : Finset (LabeledPartition α K)) |
      V.toFinpartition = P} = K.factorial := by
    intro P hP
    have hPK : P.parts.card = K := (Finset.mem_filter.1 hP).2
    have heq : #{V ∈ (Finset.univ : Finset (LabeledPartition α K)) | V.toFinpartition = P} =
        Fintype.card { V : LabeledPartition α K // V.toFinpartition = P } := by
      rw [Fintype.card_subtype]
    exact heq.trans (card_fiber_toFinpartition P hPK)
  rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

/-- `K!` times the number of unordered `K`-part `Finpartition`s of `Finset.univ` is at most
`K ^ Fintype.card α`. -/
theorem factorial_mul_card_finpartition_le_pow
    (α : Type*) [Fintype α] [DecidableEq α] (K : ℕ) :
    K.factorial * #{P : Finpartition (Finset.univ : Finset α) | P.parts.card = K} ≤
      K ^ Fintype.card α :=
  (factorial_mul_card_finpartition_eq_card_labeledPartition α K).le.trans
    (card_labeledPartition_le_pow α K)

end CountingAndPermutations

section Refinement

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `Refines V₁ V₂` means that every cluster of `V₁` is contained in some cluster of `V₂`. -/
def Refines {K₁ K₂ : ℕ} (V₁ : LabeledPartition α K₁) (V₂ : LabeledPartition α K₂) : Prop :=
  ∀ i, ∃ j, V₁.parts i ⊆ V₂.parts j

lemma refines_def {K₁ K₂ : ℕ} (V₁ : LabeledPartition α K₁) (V₂ : LabeledPartition α K₂) :
    Refines V₁ V₂ = (∀ i, ∃ j, V₁.parts i ⊆ V₂.parts j) := rfl

/-- `V₁` refines `V₂` if and only if `V₁.toFinpartition ≤ V₂.toFinpartition`. -/
theorem refines_iff_toFinpartition_le {K₁ K₂ : ℕ} {V₁ : LabeledPartition α K₁}
    {V₂ : LabeledPartition α K₂} :
    Refines V₁ V₂ ↔ V₁.toFinpartition ≤ V₂.toFinpartition := by
  constructor
  · intro h A hA
    obtain ⟨i, rfl⟩ := mem_toFinpartition_parts.1 hA
    obtain ⟨j, hij⟩ := h i
    exact ⟨V₂.parts j, mem_toFinpartition_parts.2 ⟨j, rfl⟩, hij⟩
  · intro h i
    obtain ⟨B, hB, hiB⟩ := h (mem_toFinpartition_parts.2 ⟨i, rfl⟩)
    obtain ⟨j, rfl⟩ := mem_toFinpartition_parts.1 hB
    exact ⟨j, hiB⟩

/-- Refinement is reflexive. -/
theorem refines_refl {K : ℕ} (V : LabeledPartition α K) : Refines V V :=
  fun i ↦ ⟨i, Finset.Subset.rfl⟩

/-- Refinement is transitive. -/
theorem Refines.trans {K₁ K₂ K₃ : ℕ} {V₁ : LabeledPartition α K₁}
    {V₂ : LabeledPartition α K₂} {V₃ : LabeledPartition α K₃}
    (h₁₂ : Refines V₁ V₂) (h₂₃ : Refines V₂ V₃) : Refines V₁ V₃ :=
  refines_iff_toFinpartition_le.2
    ((refines_iff_toFinpartition_le.1 h₁₂).trans (refines_iff_toFinpartition_le.1 h₂₃))

/-- A refining labeled partition has at least as many clusters as the coarser one. -/
theorem Refines.card_le {K₁ K₂ : ℕ} {V₁ : LabeledPartition α K₁}
    {V₂ : LabeledPartition α K₂} (h : Refines V₁ V₂) : K₂ ≤ K₁ := by
  simpa only [card_toFinpartition_parts] using
    Finpartition.card_mono (refines_iff_toFinpartition_le.1 h)

end Refinement

section HammingDistance

variable {α : Type*} [Fintype α] [DecidableEq α] {K : ℕ}

/-- Permutation-invariant Hamming distance `d_H(V₁, V₂)` between two `K`-labeled partitions,
defined as the minimum number of label disagreements over all label permutations
`ψ : Equiv.Perm (Fin K)`. -/
def hammingDist (V₁ V₂ : LabeledPartition α K) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty
    fun ψ : Equiv.Perm (Fin K) ↦ #{i : α | ψ (V₁.labelOf i) ≠ V₂.labelOf i}

lemma hammingDist_def (V₁ V₂ : LabeledPartition α K) :
    hammingDist V₁ V₂ = Finset.univ.inf' Finset.univ_nonempty
      (fun ψ : Equiv.Perm (Fin K) ↦ #{i : α | ψ (V₁.labelOf i) ≠ V₂.labelOf i}) := rfl

/-- The Hamming distance between two labeled partitions is at most `Fintype.card α`. -/
theorem hammingDist_le_card (V₁ V₂ : LabeledPartition α K) :
    hammingDist V₁ V₂ ≤ Fintype.card α := by
  calc
    hammingDist V₁ V₂ ≤ #{i : α | (1 : Equiv.Perm (Fin K)) (V₁.labelOf i) ≠ V₂.labelOf i} :=
      Finset.inf'_le _ (Finset.mem_univ 1)
    _ ≤ (Finset.univ : Finset α).card := Finset.card_filter_le _ _
    _ = Fintype.card α := Finset.card_univ

private theorem card_filter_perm_ne_symm (V₁ V₂ : LabeledPartition α K)
    (ψ : Equiv.Perm (Fin K)) :
    #{i : α | ψ (V₁.labelOf i) ≠ V₂.labelOf i} =
      #{i : α | ψ.symm (V₂.labelOf i) ≠ V₁.labelOf i} := by
  refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  rw [← Equiv.eq_symm_apply, eq_comm]

/-- The permutation-invariant Hamming distance is symmetric. -/
theorem hammingDist_symm (V₁ V₂ : LabeledPartition α K) :
    hammingDist V₁ V₂ = hammingDist V₂ V₁ := by
  refine le_antisymm (Finset.le_inf' _ _ fun ψ _ ↦ ?_) (Finset.le_inf' _ _ fun ψ _ ↦ ?_)
  · rw [card_filter_perm_ne_symm V₂ V₁ ψ]
    exact Finset.inf'_le _ (Finset.mem_univ ψ.symm)
  · rw [card_filter_perm_ne_symm V₁ V₂ ψ]
    exact Finset.inf'_le _ (Finset.mem_univ ψ.symm)

private theorem forall_perm_labelOf_eq_iff {V₁ V₂ : LabeledPartition α K}
    (ψ : Equiv.Perm (Fin K)) :
    (∀ i : α, ψ (V₁.labelOf i) = V₂.labelOf i) ↔ ∀ k : Fin K, V₁.parts k = V₂.parts (ψ k) := by
  constructor
  · intro h k
    ext i
    rw [← labelOf_eq_iff, ← labelOf_eq_iff, ← h i, ψ.apply_eq_iff_eq]
  · intro h i
    rw [eq_comm, labelOf_eq_iff, ← h (V₁.labelOf i)]
    exact V₁.mem_parts_labelOf i

/-- `hammingDist V₁ V₂ = 0` if and only if `V₁` and `V₂` are equivalent up to label
permutation. -/
theorem hammingDist_eq_zero_iff {V₁ V₂ : LabeledPartition α K} :
    hammingDist V₁ V₂ = 0 ↔ EquivRel V₁ V₂ := by
  rw [equivRel_same_iff]
  constructor
  · intro h
    obtain ⟨ψ, -, hψ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun ψ : Equiv.Perm (Fin K) ↦ #{i : α | ψ (V₁.labelOf i) ≠ V₂.labelOf i})
    have hcard : #{i : α | ψ (V₁.labelOf i) ≠ V₂.labelOf i} = 0 := hψ.symm.trans h
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
    refine ⟨ψ, (forall_perm_labelOf_eq_iff ψ).1 fun i ↦ ?_⟩
    by_contra hne
    exact hcard (Finset.mem_univ i) hne
  · rintro ⟨ψ, hparts⟩
    have hlab := (forall_perm_labelOf_eq_iff ψ).2 hparts
    have hzero : #{i : α | ψ (V₁.labelOf i) ≠ V₂.labelOf i} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hne
      exact hne (hlab i)
    exact Nat.eq_zero_of_le_zero ((Finset.inf'_le _ (Finset.mem_univ ψ)).trans_eq hzero)

/-- `hammingDist V₁ V₂ = 0` if and only if `V₁` and `V₂` induce the same `Finpartition`. -/
theorem hammingDist_eq_zero_iff_toFinpartition {V₁ V₂ : LabeledPartition α K} :
    hammingDist V₁ V₂ = 0 ↔ V₁.toFinpartition = V₂.toFinpartition :=
  hammingDist_eq_zero_iff.trans equivRel_iff_toFinpartition

/-- `hammingDist` is invariant under permuting the labels of the first partition. -/
theorem hammingDist_permuteLabels_left (V₁ V₂ : LabeledPartition α K)
    (σ : Equiv.Perm (Fin K)) :
    hammingDist (V₁.permuteLabels σ) V₂ = hammingDist V₁ V₂ := by
  refine le_antisymm (Finset.le_inf' _ _ fun ψ _ ↦ ?_) (Finset.le_inf' _ _ fun ψ _ ↦ ?_)
  · refine (Finset.inf'_le _ (Finset.mem_univ (ψ * σ.symm))).trans_eq ?_
    refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, labelOf_permuteLabels,
      Equiv.Perm.coe_mul, Function.comp_apply, Equiv.symm_apply_apply]
  · refine (Finset.inf'_le _ (Finset.mem_univ (ψ * σ))).trans_eq ?_
    refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [labelOf_permuteLabels, Equiv.Perm.coe_mul, Function.comp_apply]

/-- `hammingDist` is invariant under permuting the labels of the second partition. -/
theorem hammingDist_permuteLabels_right (V₁ V₂ : LabeledPartition α K)
    (σ : Equiv.Perm (Fin K)) :
    hammingDist V₁ (V₂.permuteLabels σ) = hammingDist V₁ V₂ := by
  rw [hammingDist_symm, hammingDist_permuteLabels_left, hammingDist_symm]

private theorem hammingDist_cast {K₁ K₂ : ℕ} (hK : K₁ = K₂) (V₁ V₂ : LabeledPartition α K₁) :
    hammingDist (V₁.cast hK) (V₂.cast hK) = hammingDist V₁ V₂ := by
  subst hK
  rfl

/-- Permutation-invariant Hamming distance between two unordered `Finpartition`s of `Finset.univ`
having the same number of parts. -/
noncomputable def hammingDistPartition (P₁ P₂ : Finpartition (Finset.univ : Finset α))
    (hcard : P₁.parts.card = P₂.parts.card) : ℕ :=
  hammingDist ((fromFinpartition P₁).cast hcard) (fromFinpartition P₂)

lemma hammingDistPartition_def (P₁ P₂ : Finpartition (Finset.univ : Finset α))
    (hcard : P₁.parts.card = P₂.parts.card) :
    hammingDistPartition P₁ P₂ hcard =
      hammingDist ((fromFinpartition P₁).cast hcard) (fromFinpartition P₂) := rfl

/-- `hammingDistPartition` agrees with `hammingDist` for any compatible labeled representatives
`V₁` and `V₂`. -/
theorem hammingDistPartition_eq_hammingDist
    {P₁ P₂ : Finpartition (Finset.univ : Finset α)}
    (hcard : P₁.parts.card = P₂.parts.card)
    {V₁ V₂ : LabeledPartition α K}
    (h₁ : V₁.toFinpartition = P₁) (h₂ : V₂.toFinpartition = P₂) :
    hammingDistPartition P₁ P₂ hcard = hammingDist V₁ V₂ := by
  have hK₂ : K = P₂.parts.card := by rw [← h₂, card_toFinpartition_parts]
  have h₁' : (V₁.cast hK₂).toFinpartition = ((fromFinpartition P₁).cast hcard).toFinpartition := by
    rw [toFinpartition_cast, toFinpartition_cast, toFinpartition_fromFinpartition, h₁]
  have h₂' : (V₂.cast hK₂).toFinpartition = (fromFinpartition P₂).toFinpartition := by
    rw [toFinpartition_cast, toFinpartition_fromFinpartition, h₂]
  obtain ⟨σ₁, hσ₁⟩ := exists_permuteLabels_eq_of_toFinpartition_eq h₁'
  obtain ⟨σ₂, hσ₂⟩ := exists_permuteLabels_eq_of_toFinpartition_eq h₂'
  rw [hammingDistPartition_def, ← hσ₁, ← hσ₂, hammingDist_permuteLabels_left,
    hammingDist_permuteLabels_right, hammingDist_cast]

/-- `hammingDistPartition` is bounded above by `Fintype.card α`. -/
theorem hammingDistPartition_le_card (P₁ P₂ : Finpartition (Finset.univ : Finset α))
    (hcard : P₁.parts.card = P₂.parts.card) :
    hammingDistPartition P₁ P₂ hcard ≤ Fintype.card α :=
  hammingDist_le_card _ _

/-- `hammingDistPartition P₁ P₂ hcard = 0` if and only if `P₁ = P₂`. -/
theorem hammingDistPartition_eq_zero_iff (P₁ P₂ : Finpartition (Finset.univ : Finset α))
    (hcard : P₁.parts.card = P₂.parts.card) :
    hammingDistPartition P₁ P₂ hcard = 0 ↔ P₁ = P₂ := by
  rw [hammingDistPartition_def, hammingDist_eq_zero_iff_toFinpartition, toFinpartition_cast,
    toFinpartition_fromFinpartition, toFinpartition_fromFinpartition]

/-- `hammingDistPartition` is symmetric. -/
theorem hammingDistPartition_symm (P₁ P₂ : Finpartition (Finset.univ : Finset α))
    (hcard : P₁.parts.card = P₂.parts.card) :
    hammingDistPartition P₁ P₂ hcard = hammingDistPartition P₂ P₁ hcard.symm := by
  have h₁ : ((fromFinpartition P₁).cast hcard).toFinpartition = P₁ := by simp
  have h₂ : (fromFinpartition P₂).toFinpartition = P₂ := by simp
  rw [hammingDistPartition_def, hammingDist_symm,
    ← hammingDistPartition_eq_hammingDist hcard.symm h₂ h₁]

end HammingDistance

section Fig2bWitness

/-- Candidate 2-cluster partition `V = ({0, 1, 2}, {3, 4})` on `Fin 5` from Figure 2(b). -/
def fig2bV : LabeledPartition (Fin 5) 2 where
  parts k := if k = 0 then {0, 1, 2} else {3, 4}
  nonempty k := by fin_cases k <;> simp
  pairwiseDisjoint i j hne := by
    fin_cases i <;> fin_cases j <;> simp_all [Finset.disjoint_left]
  biUnion_eq := by decide

/-- Reference 2-cluster partition `V⁰ = ({0, 1, 3}, {2, 4})` on `Fin 5` from Figure 2(b). -/
def fig2bV₀ : LabeledPartition (Fin 5) 2 where
  parts k := if k = 0 then {0, 1, 3} else {2, 4}
  nonempty k := by fin_cases k <;> simp
  pairwiseDisjoint i j hne := by
    fin_cases i <;> fin_cases j <;> simp_all [Finset.disjoint_left]
  biUnion_eq := by decide

/-- Concrete `Fin 5` witness from Figure 2(b) (`V₁ = {0, 1, 2}`, `V₂ = {3, 4}` vs
`V⁰₁ = {0, 1, 3}`, `V⁰₂ = {2, 4}`): the common refinement has `K* = 4` intersection cells, the
two partitions are inequivalent, and their permutation-invariant Hamming distance is `2`. -/
theorem fig2bWitness :
    (fig2bV.toFinpartition ⊓ fig2bV₀.toFinpartition).parts.card = 4 ∧
      hammingDist fig2bV fig2bV₀ = 2 ∧
      ¬ EquivRel fig2bV fig2bV₀ := by
  have hkstar : (fig2bV.toFinpartition ⊓ fig2bV₀.toFinpartition).parts.card = 4 := by
    have hparts : (fig2bV.toFinpartition ⊓ fig2bV₀.toFinpartition).parts =
        ({({0, 1} : Finset (Fin 5)), {2}, {3}, {4}} : Finset (Finset (Fin 5))) := by
      ext W
      simp only [Finpartition.parts_inf, mem_toFinpartition_parts, Finset.mem_erase,
        Finset.bot_eq_empty, Finset.mem_image, Finset.mem_product, Prod.exists, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hW, A, B, ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩, rfl⟩
        fin_cases i <;> fin_cases j <;> simp [fig2bV, fig2bV₀] at hW ⊢
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨by decide, _, _, ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩, by decide⟩
        · exact ⟨by decide, _, _, ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩, by decide⟩
        · exact ⟨by decide, _, _, ⟨⟨1, rfl⟩, ⟨0, rfl⟩⟩, by decide⟩
        · exact ⟨by decide, _, _, ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩, by decide⟩
    rw [hparts]
    decide
  have hham : hammingDist fig2bV fig2bV₀ = 2 := by
    have hv : ∀ i : Fin 5, fig2bV.labelOf i = if i.val < 3 then 0 else 1 := by
      intro i
      fin_cases i <;> simp [labelOf_eq_iff, fig2bV]
    have hv₀ : ∀ i : Fin 5, fig2bV₀.labelOf i = if i = 0 ∨ i = 1 ∨ i = 3 then 0 else 1 := by
      intro i
      fin_cases i <;> simp [labelOf_eq_iff, fig2bV₀]
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun ψ _ ↦ ?_)
    · refine (Finset.inf'_le _ (Finset.mem_univ (1 : Equiv.Perm (Fin 2)))).trans_eq ?_
      have hs : (Finset.univ.filter fun i : Fin 5 ↦
          (1 : Equiv.Perm (Fin 2)) (fig2bV.labelOf i) ≠ fig2bV₀.labelOf i) =
          ({2, 3} : Finset (Fin 5)) := by
        ext i
        fin_cases i <;> simp [hv, hv₀]
      rw [hs]
      decide
    · have h0 : ψ 0 = 0 ∨ ψ 0 = 1 := by omega
      rcases h0 with hψ0 | hψ0
      · have hψ1 : ψ 1 = 1 := by
          by_contra hne
          have h1 : ψ 1 = 0 := by omega
          exact Fin.zero_ne_one (ψ.injective (hψ0.trans h1.symm))
        have hsub : ({2, 3} : Finset (Fin 5)) ⊆
            Finset.univ.filter (fun i : Fin 5 ↦ ψ (fig2bV.labelOf i) ≠ fig2bV₀.labelOf i) := by
          intro i hi
          fin_cases hi <;> simp [hv, hv₀, hψ0, hψ1]
        exact le_trans (by decide) (Finset.card_le_card hsub)
      · have hψ1 : ψ 1 = 0 := by
          by_contra hne
          have h1 : ψ 1 = 1 := by omega
          exact Fin.zero_ne_one (ψ.injective (hψ0.trans h1.symm))
        have hsub : ({0, 1, 4} : Finset (Fin 5)) ⊆
            Finset.univ.filter (fun i : Fin 5 ↦ ψ (fig2bV.labelOf i) ≠ fig2bV₀.labelOf i) := by
          intro i hi
          fin_cases hi <;> simp [hv, hv₀, hψ0, hψ1]
        exact le_trans (by decide) (Finset.card_le_card hsub)
  refine ⟨hkstar, hham, fun heq ↦ ?_⟩
  have hz : hammingDist fig2bV fig2bV₀ = 0 := hammingDist_eq_zero_iff.2 heq
  omega

end Fig2bWitness

end LabeledPartition

end Papers.arxiv_2409_19129
