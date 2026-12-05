module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "A Schur-Weyl duality
   analogue based on a commutative bilinear operation", arXiv:2406.02478v1,
   https://arxiv.org/abs/2406.02478v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.Nodup

/-!
# Set Partitions, Partition Diagrams, and Relabeling Orbits

This module formalizes set partitions `SP(k, k')`, partition diagrams, the `S_k × S_k` relabeling
equivalence relation `\wasylozenge`, its block-type multiset classification, computable orbit
enumeration, and exact orbit counts for `k = 0, 1, 2, 3` (`1, 2, 9, 31`) from Section 2 of
John M. Campbell's preprint *"A Schur--Weyl duality analogue based on a commutative bilinear
operation"* (`arXiv:2406.02478`, `CommutativeTensorV91.tex`, lines 569--678).

## Main declarations

- `Papers.arxiv_2406_02478.SetPartition`: the type `SP(k, k')` of set partitions of
  `Fin k ⊕ Fin k`, with canonical linear rank `vertexRank` realizing `1 < ⋯ < k < 1' < ⋯ < k'`.
- `Papers.arxiv_2406_02478.PartitionDiagram` and
  `Papers.arxiv_2406_02478.setPartitionEquivPartitionDiagram`: connected-component equivalence
  classes of simple graphs on `Fin k ⊕ Fin k` and their explicit bijection with `SetPartition k`.
- `Papers.arxiv_2406_02478.relabelSetPartition`, `Papers.arxiv_2406_02478.LozengeRel`, and
  `Papers.arxiv_2406_02478.DiagramOrbit`: the `S_k × S_k` relabeling equivalence relation and
  its quotient type of diagram orbits.
- `Papers.arxiv_2406_02478.blockTypeMultiset`,
  `Papers.arxiv_2406_02478.lozengeRel_iff_blockTypeMultiset_eq`,
  `Papers.arxiv_2406_02478.BlockTypeMultiset`, and
  `Papers.arxiv_2406_02478.diagramOrbitEquivBlockType`: the complete multiset invariant of
  diagram orbits, computable enumeration, and exact orbit counts for `k = 0, 1, 2, 3`
  (`1, 2, 9, 31`).

## Source correspondence

- `CommutativeTensorV91.tex`, lines 569--598: `SetPartition`, `vertexEquiv`, `vertexRank`.
- `CommutativeTensorV91.tex`, lines 599--612: `SameComponents`, `PartitionDiagram`,
  `setPartitionEquivPartitionDiagram`.
- `CommutativeTensorV91.tex`, lines 580--592 and 616--678: `relabelSetPartition`, `LozengeRel`,
  `DiagramOrbit`, `blockTypeMultiset`, `lozengeRel_iff_blockTypeMultiset_eq`,
  `diagramOrbitEquivBlockType`, and `card_diagramOrbit_zero` through `card_diagramOrbit_three`.
-/

@[expose] public section

namespace Papers.arxiv_2406_02478

open Finset

/-! ### Set partitions and canonical vertex ordering -/

/-- The type `SP(k, k')` of set partitions of the disjoint union `{1, ..., k} ⊔ {1', ..., k'}`,
modeled as `Finpartition (Finset.univ : Finset (Fin k ⊕ Fin k))`. -/
abbrev SetPartition (k : ℕ) :=
  Finpartition (Finset.univ : Finset (Fin k ⊕ Fin k))

/-- The canonical order equivalence identifying `Fin k ⊕ Fin k` with `Fin (k + k)` according to
`1 < 2 < ⋯ < k < 1' < 2' < ⋯ < k'`. -/
def vertexEquiv (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (k + k) :=
  finSumFinEquiv

/-- The 0-based rank in `{0, ..., 2k - 1}` of a vertex in `Fin k ⊕ Fin k` under the ordering
`1 < 2 < ⋯ < k < 1' < 2' < ⋯ < k'`. -/
def vertexRank {k : ℕ} (v : Fin k ⊕ Fin k) : ℕ :=
  (vertexEquiv k v).1

/-- The canonical rank of a left (upper) vertex `Sum.inl i` is `i.1`. -/
@[simp]
theorem vertexRank_inl {k : ℕ} (i : Fin k) :
    vertexRank (Sum.inl i) = i.1 := by
  simp [vertexRank, vertexEquiv]

/-- The canonical rank of a right (lower) vertex `Sum.inr j` is `k + j.1`. -/
@[simp]
theorem vertexRank_inr {k : ℕ} (j : Fin k) :
    vertexRank (Sum.inr j) = k + j.1 := by
  simp [vertexRank, vertexEquiv]
  omega

/-- Every vertex rank in `Fin k ⊕ Fin k` is strictly less than `k + k`. -/
theorem vertexRank_lt {k : ℕ} (v : Fin k ⊕ Fin k) :
    vertexRank v < k + k :=
  (vertexEquiv k v).2

/-- The canonical vertex rank map on `Fin k ⊕ Fin k` is injective. -/
theorem vertexRank_injective {k : ℕ} :
    Function.Injective (vertexRank (k := k)) := by
  intro u v h
  exact (vertexEquiv k).injective (Fin.ext h)

/-- Two vertices in `Fin k ⊕ Fin k` have equal canonical rank iff they are equal. -/
@[simp]
theorem vertexRank_inj {k : ℕ} {u v : Fin k ⊕ Fin k} :
    vertexRank u = vertexRank v ↔ u = v :=
  vertexRank_injective.eq_iff

/-- Two set partitions of `Fin k ⊕ Fin k` are equal if and only if they assign the same block to
every vertex. -/
theorem setPartition_ext_part {k : ℕ} {S T : SetPartition k}
    (h : ∀ v, S.part v = T.part v) : S = T := by
  ext B
  constructor <;> intro hB
  · obtain ⟨v, hv⟩ := Finpartition.nonempty_of_mem_parts S hB
    rw [← S.part_eq_of_mem hB hv, h v]
    exact T.part_mem.2 (mem_univ v)
  · obtain ⟨v, hv⟩ := Finpartition.nonempty_of_mem_parts T hB
    rw [← T.part_eq_of_mem hB hv, ← h v]
    exact S.part_mem.2 (mem_univ v)

/-- Helper converting a universal pairwise disjointness check on a finite block set into
`Set.PairwiseDisjoint`. -/
theorem finPairwiseDisjointOfForall {k : ℕ} (parts : Finset (Finset (Fin k ⊕ Fin k)))
    (h : ∀ A ∈ parts, ∀ B ∈ parts, A ≠ B → Disjoint A B) :
    (parts : Set (Finset (Fin k ⊕ Fin k))).PairwiseDisjoint id :=
  fun A hA B hB hAB => h A hA B hB hAB

/-- Construct a `SetPartition k` from a finset of nonempty pairwise disjoint blocks whose union
covers `Finset.univ`. -/
def mkSetPartition {k : ℕ} (parts : Finset (Finset (Fin k ⊕ Fin k)))
    (hnonempty : ∀ B ∈ parts, B.Nonempty)
    (hdisj : (parts : Set (Finset (Fin k ⊕ Fin k))).PairwiseDisjoint id)
    (hcover : ∀ v : Fin k ⊕ Fin k, ∃ B ∈ parts, v ∈ B) : SetPartition k where
  parts := parts
  supIndep := hdisj.supIndep
  sup_parts := by
    ext v
    simp only [mem_sup, id_eq, mem_univ, iff_true]
    exact hcover v
  bot_notMem h := (hnonempty ∅ h).ne_empty rfl

/-- The underlying finset of blocks of `mkSetPartition` is the given `parts`. -/
@[simp]
theorem mkSetPartition_parts {k : ℕ} (parts : Finset (Finset (Fin k ⊕ Fin k)))
    (hnonempty hdisj hcover) :
    (mkSetPartition parts hnonempty hdisj hcover).parts = parts :=
  rfl

/-! ### Partition diagrams -/

/-- Two simple graphs on `Fin k ⊕ Fin k` represent the same partition diagram if and only if
they have the same reachability relation (equivalently, the same connected components). -/
def SameComponents {k : ℕ} (G₁ G₂ : SimpleGraph (Fin k ⊕ Fin k)) : Prop :=
  G₁.Reachable = G₂.Reachable

/-- Two simple graphs on `Fin k ⊕ Fin k` have the same components iff they have the same
reachability relation. -/
theorem sameComponents_iff {k : ℕ} (G₁ G₂ : SimpleGraph (Fin k ⊕ Fin k)) :
    SameComponents G₁ G₂ ↔ G₁.Reachable = G₂.Reachable :=
  Iff.rfl

/-- `SameComponents` is an equivalence relation on simple graphs over `Fin k ⊕ Fin k`. -/
theorem sameComponents_equivalence (k : ℕ) :
    Equivalence (SameComponents (k := k)) where
  refl _ := rfl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- The setoid on `SimpleGraph (Fin k ⊕ Fin k)` identifying graphs with the same connected
components. -/
def sameComponentsSetoid (k : ℕ) : Setoid (SimpleGraph (Fin k ⊕ Fin k)) where
  r := SameComponents
  iseqv := sameComponents_equivalence k

/-- A partition diagram of order `k` is an equivalence class of simple graphs on `Fin k ⊕ Fin k`
modulo equality of connected components. -/
abbrev PartitionDiagram (k : ℕ) :=
  Quotient (sameComponentsSetoid k)

/-- The canonical representative graph of a set partition `S`, in which distinct vertices are
adjacent if and only if they belong to the same block of `S`. -/
def partitionGraph {k : ℕ} (S : SetPartition k) : SimpleGraph (Fin k ⊕ Fin k) where
  Adj u v := u ≠ v ∧ S.part u = S.part v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Two vertices are adjacent in `partitionGraph S` iff they are distinct and in the same block. -/
@[simp]
theorem partitionGraph_adj {k : ℕ} (S : SetPartition k) (u v : Fin k ⊕ Fin k) :
    (partitionGraph S).Adj u v ↔ u ≠ v ∧ S.part u = S.part v :=
  Iff.rfl

/-- Two vertices are reachable in `partitionGraph S` iff they lie in the same block of `S`. -/
theorem partitionGraph_reachable_iff {k : ℕ} (S : SetPartition k) (u v : Fin k ⊕ Fin k) :
    (partitionGraph S).Reachable u v ↔ S.part u = S.part v := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact hadj.2.trans ih
  · intro h
    by_cases huv : u = v
    · subst huv; rfl
    · exact SimpleGraph.Adj.reachable ⟨huv, h⟩

/-- The set partition formed by the connected components of a simple graph on `Fin k ⊕ Fin k`. -/
noncomputable def graphToSetPartition {k : ℕ} (G : SimpleGraph (Fin k ⊕ Fin k)) :
    SetPartition k := by
  classical
  exact Finpartition.ofSetoid G.reachableSetoid

/-- A vertex `v` lies in the block of `u` in `graphToSetPartition G` iff `G.Reachable u v`. -/
theorem mem_part_graphToSetPartition_iff {k : ℕ} (G : SimpleGraph (Fin k ⊕ Fin k))
    (u v : Fin k ⊕ Fin k) :
    v ∈ (graphToSetPartition G).part u ↔ G.Reachable u v := by
  classical
  change v ∈ (Finpartition.ofSetoid G.reachableSetoid).part u ↔ G.Reachable u v
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  rfl

/-- Simple graphs with the same connected components induce the same set partition. -/
theorem graphToSetPartition_eq_of_sameComponents {k : ℕ}
    {G₁ G₂ : SimpleGraph (Fin k ⊕ Fin k)} (h : SameComponents G₁ G₂) :
    graphToSetPartition G₁ = graphToSetPartition G₂ := by
  apply setPartition_ext_part
  intro u
  ext v
  rw [mem_part_graphToSetPartition_iff, mem_part_graphToSetPartition_iff]
  exact (congrFun (congrFun h u) v).to_iff

/-- Explicit bijection between set partitions `SetPartition k` and partition diagrams
`PartitionDiagram k`. -/
noncomputable def setPartitionEquivPartitionDiagram (k : ℕ) :
    SetPartition k ≃ PartitionDiagram k where
  toFun S := Quotient.mk (sameComponentsSetoid k) (partitionGraph S)
  invFun := Quotient.lift graphToSetPartition fun _ _ h =>
    graphToSetPartition_eq_of_sameComponents h
  left_inv S := by
    apply setPartition_ext_part
    intro u
    ext v
    change v ∈ (graphToSetPartition (partitionGraph S)).part u ↔ v ∈ S.part u
    rw [mem_part_graphToSetPartition_iff, partitionGraph_reachable_iff]
    rw [S.mem_part_iff_part_eq_part (mem_univ v) (mem_univ u), eq_comm]
  right_inv q := by
    induction q using Quotient.inductionOn with
    | _ G =>
      apply Quotient.sound
      change SameComponents (partitionGraph (graphToSetPartition G)) G
      ext u v
      rw [partitionGraph_reachable_iff]
      rw [← (graphToSetPartition G).mem_part_iff_part_eq_part (mem_univ u) (mem_univ v)]
      rw [mem_part_graphToSetPartition_iff, SimpleGraph.reachable_comm]

/-- Forward evaluation of `setPartitionEquivPartitionDiagram` on a set partition `S`. -/
@[simp]
theorem setPartitionEquivPartitionDiagram_apply (k : ℕ) (S : SetPartition k) :
    setPartitionEquivPartitionDiagram k S =
      Quotient.mk (sameComponentsSetoid k) (partitionGraph S) :=
  rfl

/-- Inverse evaluation of `setPartitionEquivPartitionDiagram` on a graph's diagram class. -/
@[simp]
theorem setPartitionEquivPartitionDiagram_symm_apply (k : ℕ)
    (G : SimpleGraph (Fin k ⊕ Fin k)) :
    (setPartitionEquivPartitionDiagram k).symm (Quotient.mk (sameComponentsSetoid k) G) =
      graphToSetPartition G :=
  rfl

/-! ### The `\wasylozenge` relabeling equivalence relation -/

/-- Order isomorphism on `Finset (Fin k ⊕ Fin k)` induced by permuting upper vertices by `α` and
lower vertices by `β`. -/
def relabelFinsetOrderIso {k : ℕ} (α β : Equiv.Perm (Fin k)) :
    Finset (Fin k ⊕ Fin k) ≃o Finset (Fin k ⊕ Fin k) where
  toEquiv := Equiv.finsetCongr (Equiv.sumCongr α β)
  map_rel_iff' := by
    intro A B
    simp [Equiv.finsetCongr_apply]

/-- Relabel a set partition `S : SetPartition k` by applying `α` to the unprimed (left) vertices
and `β` to the primed (right) vertices. -/
def relabelSetPartition {k : ℕ} (α β : Equiv.Perm (Fin k)) (S : SetPartition k) :
    SetPartition k :=
  (S.map (relabelFinsetOrderIso α β)).copy <| by
    ext v
    simp [relabelFinsetOrderIso, Equiv.finsetCongr_apply]

/-- The blocks of `relabelSetPartition α β S` are images of blocks of `S` under `α ⊕ β`. -/
@[simp]
theorem relabelSetPartition_parts {k : ℕ} (α β : Equiv.Perm (Fin k))
    (S : SetPartition k) (B : Finset (Fin k ⊕ Fin k)) :
    B ∈ (relabelSetPartition α β S).parts ↔
      ∃ A ∈ S.parts, A.map (Equiv.sumCongr α β).toEmbedding = B := by
  change B ∈ S.parts.map (relabelFinsetOrderIso α β).toEmbedding ↔ _
  simp only [Finset.mem_map]
  rfl

/-- Relabeling a set partition by the identity permutations leaves it unchanged. -/
@[simp]
theorem relabelSetPartition_one_one {k : ℕ} (S : SetPartition k) :
    relabelSetPartition (1 : Equiv.Perm (Fin k)) 1 S = S := by
  ext B
  rw [relabelSetPartition_parts]
  have hid : (Equiv.sumCongr (1 : Equiv.Perm (Fin k)) 1 : Equiv.Perm (Fin k ⊕ Fin k)) =
      Equiv.refl _ := by
    ext v; rcases v with i | j <;> rfl
  constructor
  · rintro ⟨A, hA, rfl⟩
    have hmap : A.map (Equiv.sumCongr (1 : Equiv.Perm (Fin k)) 1).toEmbedding = A := by
      ext v
      rw [Finset.mem_map_equiv, hid]
      rfl
    rwa [hmap]
  · intro hB
    refine ⟨B, hB, ?_⟩
    ext v
    rw [Finset.mem_map_equiv, hid]
    rfl

/-- Sequential relabeling by `(α₁, β₁)` and then `(α₂, β₂)` equals relabeling by
`(α₂ * α₁, β₂ * β₁)`. -/
theorem relabelSetPartition_mul {k : ℕ} (α₁ α₂ β₁ β₂ : Equiv.Perm (Fin k))
    (S : SetPartition k) :
    relabelSetPartition α₂ β₂ (relabelSetPartition α₁ β₁ S) =
      relabelSetPartition (α₂ * α₁) (β₂ * β₁) S := by
  ext B
  simp only [relabelSetPartition_parts]
  constructor
  · rintro ⟨C, ⟨A, hA, rfl⟩, rfl⟩
    refine ⟨A, hA, ?_⟩
    ext v
    rcases v with i | j
    · simp [Finset.mem_map_equiv]; rfl
    · simp [Finset.mem_map_equiv]; rfl
  · rintro ⟨A, hA, rfl⟩
    refine ⟨A.map (Equiv.sumCongr α₁ β₁).toEmbedding, ⟨A, hA, rfl⟩, ?_⟩
    ext v
    rcases v with i | j
    · simp [Finset.mem_map_equiv]; rfl
    · simp [Finset.mem_map_equiv]; rfl

/-- The block of `(α ⊕ β) v` in `relabelSetPartition α β S` is the image of `S.part v`. -/
theorem relabelSetPartition_part {k : ℕ} (α β : Equiv.Perm (Fin k))
    (S : SetPartition k) (v : Fin k ⊕ Fin k) :
    (relabelSetPartition α β S).part (Equiv.sumCongr α β v) =
      (S.part v).map (Equiv.sumCongr α β).toEmbedding := by
  apply Finpartition.part_eq_of_mem
  · rw [relabelSetPartition_parts]
    exact ⟨S.part v, S.part_mem.2 (mem_univ v), rfl⟩
  · exact Finset.mem_map_of_mem _ (S.mem_part (mem_univ v))

/-- The equivalence relation `\wasylozenge` on `SetPartition k`: `S` and `T` are related if `T`
is obtained from `S` by separately permuting the upper and lower vertices. -/
def LozengeRel (k : ℕ) (S T : SetPartition k) : Prop :=
  ∃ α β : Equiv.Perm (Fin k), relabelSetPartition α β S = T

/-- Two set partitions are `\wasylozenge`-related iff one is obtained from the other by
permuting the upper and lower vertices separately. -/
theorem lozengeRel_iff {k : ℕ} (S T : SetPartition k) :
    LozengeRel k S T ↔ ∃ α β : Equiv.Perm (Fin k), relabelSetPartition α β S = T :=
  Iff.rfl

/-- `LozengeRel k` is an equivalence relation on `SetPartition k`. -/
theorem lozengeRel_equivalence (k : ℕ) : Equivalence (LozengeRel k) where
  refl S := ⟨1, 1, relabelSetPartition_one_one S⟩
  symm := by
    rintro S T ⟨α, β, rfl⟩
    refine ⟨α⁻¹, β⁻¹, ?_⟩
    rw [relabelSetPartition_mul, inv_mul_cancel, inv_mul_cancel,
      relabelSetPartition_one_one]
  trans := by
    rintro S T U ⟨α₁, β₁, rfl⟩ ⟨α₂, β₂, rfl⟩
    exact ⟨α₂ * α₁, β₂ * β₁, (relabelSetPartition_mul α₁ α₂ β₁ β₂ S).symm⟩

/-- The setoid of `LozengeRel k` on `SetPartition k`. -/
def lozengeSetoid (k : ℕ) : Setoid (SetPartition k) where
  r := LozengeRel k
  iseqv := lozengeRel_equivalence k

/-- Equivalence classes of set partitions in `SP(k, k')` under the relabeling relation
`\wasylozenge`. -/
abbrev DiagramOrbit (k : ℕ) :=
  Quotient (lozengeSetoid k)

/-! ### Block-type multiset characterization and classification -/

/-- Number of upper (unprimed) vertices in a block `B : Finset (Fin k ⊕ Fin k)`. -/
def upperCount {k : ℕ} (B : Finset (Fin k ⊕ Fin k)) : ℕ :=
  (B.filter fun v : Fin k ⊕ Fin k => v.isLeft).card

/-- Number of lower (primed) vertices in a block `B : Finset (Fin k ⊕ Fin k)`. -/
def lowerCount {k : ℕ} (B : Finset (Fin k ⊕ Fin k)) : ℕ :=
  (B.filter fun v : Fin k ⊕ Fin k => v.isRight).card

/-- The `(upperCount, lowerCount)` signature of a block. -/
def blockType {k : ℕ} (B : Finset (Fin k ⊕ Fin k)) : ℕ × ℕ :=
  (upperCount B, lowerCount B)

/-- The multiset of `(upperCount, lowerCount)` pairs of all blocks of a set partition `S`. -/
def blockTypeMultiset {k : ℕ} (S : SetPartition k) : Multiset (ℕ × ℕ) :=
  S.parts.val.map blockType

/-- Unfolding lemma for `blockTypeMultiset` as the mapped multiset of block types. -/
theorem blockTypeMultiset_def {k : ℕ} (S : SetPartition k) :
    blockTypeMultiset S = S.parts.val.map blockType :=
  rfl

/-- Upper vertices in a block `B` viewed as a `Finset (Fin k)`. -/
def upperSlice {k : ℕ} (B : Finset (Fin k ⊕ Fin k)) : Finset (Fin k) :=
  Finset.univ.filter fun i => Sum.inl i ∈ B

/-- Lower vertices in a block `B` viewed as a `Finset (Fin k)`. -/
def lowerSlice {k : ℕ} (B : Finset (Fin k ⊕ Fin k)) : Finset (Fin k) :=
  Finset.univ.filter fun j => Sum.inr j ∈ B

/-- The cardinality of `upperSlice B` equals `upperCount B`. -/
theorem card_upperSlice {k : ℕ} (B : Finset (Fin k ⊕ Fin k)) :
    (upperSlice B).card = upperCount B := by
  unfold upperSlice upperCount
  symm
  refine Finset.card_bij
    (fun (v : Fin k ⊕ Fin k) (hv : v ∈ B.filter fun x => x.isLeft) =>
      match v with
      | Sum.inl i => i
      | Sum.inr _ => False.elim (by simp at hv))
    ?_ ?_ ?_
  · intro v hv
    rcases v with i | j
    · simp only [Finset.mem_filter, mem_univ, true_and] at hv ⊢
      exact hv.1
    · simp at hv
  · intro v₁ hv₁ v₂ hv₂ h
    rcases v₁ with i₁ | j₁ <;> rcases v₂ with i₂ | j₂
    · exact congrArg Sum.inl h
    · simp at hv₂
    · simp at hv₁
    · simp at hv₁
  · intro i hi
    simp only [Finset.mem_filter, mem_univ, true_and] at hi
    exact ⟨Sum.inl i, Finset.mem_filter.2 ⟨hi, rfl⟩, rfl⟩

/-- The cardinality of `lowerSlice B` equals `lowerCount B`. -/
theorem card_lowerSlice {k : ℕ} (B : Finset (Fin k ⊕ Fin k)) :
    (lowerSlice B).card = lowerCount B := by
  unfold lowerSlice lowerCount
  symm
  refine Finset.card_bij
    (fun (v : Fin k ⊕ Fin k) (hv : v ∈ B.filter fun x => x.isRight) =>
      match v with
      | Sum.inl _ => False.elim (by simp at hv)
      | Sum.inr j => j)
    ?_ ?_ ?_
  · intro v hv
    rcases v with i | j
    · simp at hv
    · simp only [Finset.mem_filter, mem_univ, true_and] at hv ⊢
      exact hv.1
  · intro v₁ hv₁ v₂ hv₂ h
    rcases v₁ with i₁ | j₁ <;> rcases v₂ with i₂ | j₂
    · simp at hv₁
    · simp at hv₁
    · simp at hv₂
    · exact congrArg Sum.inr h
  · intro j hj
    simp only [Finset.mem_filter, mem_univ, true_and] at hj
    exact ⟨Sum.inr j, Finset.mem_filter.2 ⟨hj, rfl⟩, rfl⟩

/-- Relabeling vertices by `α ⊕ β` preserves `upperCount`. -/
@[simp]
theorem upperCount_map_sumCongr {k : ℕ} (α β : Equiv.Perm (Fin k))
    (B : Finset (Fin k ⊕ Fin k)) :
    upperCount (B.map (Equiv.sumCongr α β).toEmbedding) = upperCount B := by
  unfold upperCount
  rw [Finset.filter_map, Finset.card_map]
  congr 1
  ext v
  rcases v with i | j <;> simp

/-- Relabeling vertices by `α ⊕ β` preserves `lowerCount`. -/
@[simp]
theorem lowerCount_map_sumCongr {k : ℕ} (α β : Equiv.Perm (Fin k))
    (B : Finset (Fin k ⊕ Fin k)) :
    lowerCount (B.map (Equiv.sumCongr α β).toEmbedding) = lowerCount B := by
  unfold lowerCount
  rw [Finset.filter_map, Finset.card_map]
  congr 1
  ext v
  rcases v with i | j <;> simp

/-- Relabeling vertices by `α ⊕ β` preserves `blockType`. -/
@[simp]
theorem blockType_map_sumCongr {k : ℕ} (α β : Equiv.Perm (Fin k))
    (B : Finset (Fin k ⊕ Fin k)) :
    blockType (B.map (Equiv.sumCongr α β).toEmbedding) = blockType B := by
  simp [blockType]

/-- Relabeling a set partition `S` by `α ⊕ β` preserves `blockTypeMultiset S`. -/
@[simp]
theorem blockTypeMultiset_relabel {k : ℕ} (α β : Equiv.Perm (Fin k))
    (S : SetPartition k) :
    blockTypeMultiset (relabelSetPartition α β S) = blockTypeMultiset S := by
  unfold blockTypeMultiset
  have hparts : (relabelSetPartition α β S).parts =
      S.parts.map (relabelFinsetOrderIso α β).toEmbedding := rfl
  rw [hparts, Finset.map_val, Multiset.map_map]
  congr 1
  funext B
  exact blockType_map_sumCongr α β B

/-- The sum of `upperCount B` and `lowerCount B` equals `B.card`. -/
theorem upperCount_add_lowerCount {k : ℕ} (B : Finset (Fin k ⊕ Fin k)) :
    upperCount B + lowerCount B = B.card := by
  unfold upperCount lowerCount
  have h := Finset.card_filter_add_card_filter_not (s := B)
    (p := fun v : Fin k ⊕ Fin k => v.isLeft = true)
  have hnot : (B.filter fun v : Fin k ⊕ Fin k => ¬(v.isLeft = true)) =
      B.filter fun v : Fin k ⊕ Fin k => v.isRight = true := by
    ext v
    rcases v with i | j <;> simp
  rw [← hnot]
  exact h

/-- Every block of a set partition `S` has nonzero `blockType`. -/
theorem blockType_ne_zero_of_mem_parts {k : ℕ} {S : SetPartition k}
    {B : Finset (Fin k ⊕ Fin k)} (hB : B ∈ S.parts) :
    blockType B ≠ (0, 0) := by
  intro h
  have hcard : B.card = 0 := by
    rw [← upperCount_add_lowerCount]
    have hu : upperCount B = 0 := congrArg Prod.fst h
    have hl : lowerCount B = 0 := congrArg Prod.snd h
    omega
  exact (S.nonempty_of_mem_parts hB).ne_empty (Finset.card_eq_zero.1 hcard)

/-- The first coordinates of `blockTypeMultiset S` sum to `k`. -/
theorem blockTypeMultiset_sum_fst {k : ℕ} (S : SetPartition k) :
    ((blockTypeMultiset S).map Prod.fst).sum = k := by
  unfold blockTypeMultiset blockType
  rw [Multiset.map_map]
  have hsum : (S.parts.val.map (Prod.fst ∘ fun B => (upperCount B, lowerCount B))).sum =
      ∑ B ∈ S.parts, (upperSlice B).card := by
    change ∑ B ∈ S.parts, upperCount B = ∑ B ∈ S.parts, (upperSlice B).card
    refine Finset.sum_congr rfl fun B _ => (card_upperSlice B).symm
  rw [hsum, ← Finset.card_biUnion]
  · have hcov : S.parts.biUnion upperSlice = Finset.univ := by
      ext i
      simp only [mem_biUnion, upperSlice, mem_filter, mem_univ, true_and, iff_true]
      exact ⟨S.part (Sum.inl i), S.part_mem.2 (mem_univ _), S.mem_part (mem_univ _)⟩
    rw [hcov, Finset.card_univ, Fintype.card_fin]
  · intro A hA B hB hAB
    change Disjoint (upperSlice A) (upperSlice B)
    rw [Finset.disjoint_left]
    intro i hiA hiB
    simp only [upperSlice, mem_filter, mem_univ, true_and] at hiA hiB
    exact hAB (S.eq_of_mem_parts hA hB hiA hiB)

/-- The second coordinates of `blockTypeMultiset S` sum to `k`. -/
theorem blockTypeMultiset_sum_snd {k : ℕ} (S : SetPartition k) :
    ((blockTypeMultiset S).map Prod.snd).sum = k := by
  unfold blockTypeMultiset blockType
  rw [Multiset.map_map]
  have hsum : (S.parts.val.map (Prod.snd ∘ fun B => (upperCount B, lowerCount B))).sum =
      ∑ B ∈ S.parts, (lowerSlice B).card := by
    change ∑ B ∈ S.parts, lowerCount B = ∑ B ∈ S.parts, (lowerSlice B).card
    refine Finset.sum_congr rfl fun B _ => (card_lowerSlice B).symm
  rw [hsum, ← Finset.card_biUnion]
  · have hcov : S.parts.biUnion lowerSlice = Finset.univ := by
      ext j
      simp only [mem_biUnion, lowerSlice, mem_filter, mem_univ, true_and, iff_true]
      exact ⟨S.part (Sum.inr j), S.part_mem.2 (mem_univ _), S.mem_part (mem_univ _)⟩
    rw [hcov, Finset.card_univ, Fintype.card_fin]
  · intro A hA B hB hAB
    change Disjoint (lowerSlice A) (lowerSlice B)
    rw [Finset.disjoint_left]
    intro j hjA hjB
    simp only [lowerSlice, mem_filter, mem_univ, true_and] at hjA hjB
    exact hAB (S.eq_of_mem_parts hA hB hjA hjB)

private def partsFiberEquiv {k : ℕ} (S : SetPartition k) :
    S.parts ≃ Σ p : ℕ × ℕ, {B : Finset (Fin k ⊕ Fin k) // B ∈ S.parts ∧ blockType B = p} where
  toFun B := ⟨blockType B.1, ⟨B.1, B.2, rfl⟩⟩
  invFun x := ⟨x.2.1, x.2.2.1⟩
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨p, ⟨B, hB, hp⟩⟩
    subst hp
    rfl

private def upperPartitionEquiv {k : ℕ} (S : SetPartition k) :
    Fin k ≃ Σ B : S.parts, upperSlice B.1 where
  toFun i :=
    ⟨⟨S.part (Sum.inl i), S.part_mem.2 (mem_univ _)⟩,
      ⟨i, mem_filter.2 ⟨mem_univ _, S.mem_part (mem_univ _)⟩⟩⟩
  invFun x := x.2.1
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨⟨B, hB⟩, ⟨i, hi⟩⟩
    simp only [upperSlice, mem_filter, mem_univ, true_and] at hi
    have hpart : S.part (Sum.inl i) = B := S.part_eq_of_mem hB hi
    apply Sigma.ext
    · exact Subtype.ext hpart
    · cases hpart; rfl

private def lowerPartitionEquiv {k : ℕ} (S : SetPartition k) :
    Fin k ≃ Σ B : S.parts, lowerSlice B.1 where
  toFun j :=
    ⟨⟨S.part (Sum.inr j), S.part_mem.2 (mem_univ _)⟩,
      ⟨j, mem_filter.2 ⟨mem_univ _, S.mem_part (mem_univ _)⟩⟩⟩
  invFun x := x.2.1
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨⟨B, hB⟩, ⟨j, hj⟩⟩
    simp only [lowerSlice, mem_filter, mem_univ, true_and] at hj
    have hpart : S.part (Sum.inr j) = B := S.part_eq_of_mem hB hj
    apply Sigma.ext
    · exact Subtype.ext hpart
    · cases hpart; rfl

/-- Fundamental characterization of the relabeling equivalence `\wasylozenge`: two set partitions
`S, T : SetPartition k` lie in the same orbit if and only if their block-type multisets are
equal. -/
theorem lozengeRel_iff_blockTypeMultiset_eq {k : ℕ} (S T : SetPartition k) :
    LozengeRel k S T ↔ blockTypeMultiset S = blockTypeMultiset T := by
  constructor
  · rintro ⟨α, β, rfl⟩
    exact (blockTypeMultiset_relabel α β S).symm
  · intro h
    have hcard : ∀ p : ℕ × ℕ,
        Fintype.card {B : Finset (Fin k ⊕ Fin k) // B ∈ S.parts ∧ blockType B = p} =
        Fintype.card {B : Finset (Fin k ⊕ Fin k) // B ∈ T.parts ∧ blockType B = p} := by
      intro p
      have hS : Fintype.card {B : Finset (Fin k ⊕ Fin k) // B ∈ S.parts ∧ blockType B = p} =
          (blockTypeMultiset S).count p := by
        rw [Fintype.card_subtype (fun B => B ∈ S.parts ∧ blockType B = p)]
        have hflt : (Finset.univ.filter fun B : Finset (Fin k ⊕ Fin k) =>
            B ∈ S.parts ∧ blockType B = p) = S.parts.filter fun B => blockType B = p := by
          ext B; simp
        rw [hflt]
        change Multiset.card (Multiset.filter (fun B => blockType B = p) S.parts.val) =
          (S.parts.val.map blockType).count p
        rw [Multiset.count_map]
        congr 1; ext B; simp [eq_comm]
      have hT : Fintype.card {B : Finset (Fin k ⊕ Fin k) // B ∈ T.parts ∧ blockType B = p} =
          (blockTypeMultiset T).count p := by
        rw [Fintype.card_subtype (fun B => B ∈ T.parts ∧ blockType B = p)]
        have hflt : (Finset.univ.filter fun B : Finset (Fin k ⊕ Fin k) =>
            B ∈ T.parts ∧ blockType B = p) = T.parts.filter fun B => blockType B = p := by
          ext B; simp
        rw [hflt]
        change Multiset.card (Multiset.filter (fun B => blockType B = p) T.parts.val) =
          (T.parts.val.map blockType).count p
        rw [Multiset.count_map]
        congr 1; ext B; simp [eq_comm]
      rw [hS, hT, h]
    let eFib :
        (Σ p : ℕ × ℕ, {B : Finset (Fin k ⊕ Fin k) // B ∈ S.parts ∧ blockType B = p}) ≃
        (Σ p : ℕ × ℕ, {B : Finset (Fin k ⊕ Fin k) // B ∈ T.parts ∧ blockType B = p}) :=
      Equiv.sigmaCongrRight fun p => Fintype.equivOfCardEq (hcard p)
    let e : S.parts ≃ T.parts :=
      (partsFiberEquiv S).trans (eFib.trans (partsFiberEquiv T).symm)
    have heType : ∀ B : S.parts, blockType (e B).1 = blockType B.1 := by
      intro B
      exact (eFib ⟨blockType B.1, ⟨B.1, B.2, rfl⟩⟩).2.2.2
    have heUpper : ∀ B : S.parts, Fintype.card (upperSlice B.1) =
        Fintype.card (upperSlice (e B).1) := by
      intro B
      rw [Fintype.card_coe, Fintype.card_coe, card_upperSlice, card_upperSlice]
      exact (congrArg Prod.fst (heType B)).symm
    have heLower : ∀ B : S.parts, Fintype.card (lowerSlice B.1) =
        Fintype.card (lowerSlice (e B).1) := by
      intro B
      rw [Fintype.card_coe, Fintype.card_coe, card_lowerSlice, card_lowerSlice]
      exact (congrArg Prod.snd (heType B)).symm
    let eU : (Σ B : S.parts, upperSlice B.1) ≃ (Σ B : T.parts, upperSlice B.1) :=
      Equiv.sigmaCongr e fun B => Fintype.equivOfCardEq (heUpper B)
    let eL : (Σ B : S.parts, lowerSlice B.1) ≃ (Σ B : T.parts, lowerSlice B.1) :=
      Equiv.sigmaCongr e fun B => Fintype.equivOfCardEq (heLower B)
    let α : Equiv.Perm (Fin k) :=
      (upperPartitionEquiv S).trans (eU.trans (upperPartitionEquiv T).symm)
    let β : Equiv.Perm (Fin k) :=
      (lowerPartitionEquiv S).trans (eL.trans (lowerPartitionEquiv T).symm)
    refine ⟨α, β, ?_⟩
    ext B
    rw [relabelSetPartition_parts]
    have hα_fst : ∀ i : Fin k, ((upperPartitionEquiv T) (α i)).1 =
        e ((upperPartitionEquiv S) i).1 := by
      intro i; dsimp [α]; rw [Equiv.apply_symm_apply]; rfl
    have hβ_fst : ∀ j : Fin k, ((lowerPartitionEquiv T) (β j)).1 =
        e ((lowerPartitionEquiv S) j).1 := by
      intro j; dsimp [β]; rw [Equiv.apply_symm_apply]; rfl
    have hmap : ∀ B₀ : S.parts,
        B₀.1.map (Equiv.sumCongr α β).toEmbedding = (e B₀).1 := by
      intro B₀
      ext v
      rw [Finset.mem_map_equiv]
      rcases v with i | j
      · change Sum.inl (α.symm i) ∈ B₀.1 ↔ Sum.inl i ∈ (e B₀).1
        have h1 : (upperPartitionEquiv T i).1 = e ((upperPartitionEquiv S) (α.symm i)).1 := by
          simpa using hα_fst (α.symm i)
        have hSmem : S.part (Sum.inl (α.symm i)) = ((upperPartitionEquiv S) (α.symm i)).1.1 := rfl
        have hTmem : T.part (Sum.inl i) = (upperPartitionEquiv T i).1.1 := rfl
        constructor
        · intro hi
          have hpartS : ((upperPartitionEquiv S) (α.symm i)).1 = B₀ :=
            Subtype.ext (S.part_eq_of_mem B₀.2 hi)
          rw [hpartS] at h1
          have hpartT : T.part (Sum.inl i) = (e B₀).1 := hTmem.trans (congrArg Subtype.val h1)
          rw [← hpartT]; exact T.mem_part (mem_univ _)
        · intro hi
          have hpartT : (upperPartitionEquiv T i).1 = e B₀ :=
            Subtype.ext (T.part_eq_of_mem (e B₀).2 hi)
          have hpartS : ((upperPartitionEquiv S) (α.symm i)).1 = B₀ :=
            e.injective (h1.symm.trans hpartT)
          have hpartS' : S.part (Sum.inl (α.symm i)) = B₀.1 :=
            hSmem.trans (congrArg Subtype.val hpartS)
          rw [← hpartS']; exact S.mem_part (mem_univ _)
      · change Sum.inr (β.symm j) ∈ B₀.1 ↔ Sum.inr j ∈ (e B₀).1
        have h1 : (lowerPartitionEquiv T j).1 = e ((lowerPartitionEquiv S) (β.symm j)).1 := by
          simpa using hβ_fst (β.symm j)
        have hSmem : S.part (Sum.inr (β.symm j)) = ((lowerPartitionEquiv S) (β.symm j)).1.1 := rfl
        have hTmem : T.part (Sum.inr j) = (lowerPartitionEquiv T j).1.1 := rfl
        constructor
        · intro hj
          have hpartS : ((lowerPartitionEquiv S) (β.symm j)).1 = B₀ :=
            Subtype.ext (S.part_eq_of_mem B₀.2 hj)
          rw [hpartS] at h1
          have hpartT : T.part (Sum.inr j) = (e B₀).1 := hTmem.trans (congrArg Subtype.val h1)
          rw [← hpartT]; exact T.mem_part (mem_univ _)
        · intro hj
          have hpartT : (lowerPartitionEquiv T j).1 = e B₀ :=
            Subtype.ext (T.part_eq_of_mem (e B₀).2 hj)
          have hpartS : ((lowerPartitionEquiv S) (β.symm j)).1 = B₀ :=
            e.injective (h1.symm.trans hpartT)
          have hpartS' : S.part (Sum.inr (β.symm j)) = B₀.1 :=
            hSmem.trans (congrArg Subtype.val hpartS)
          rw [← hpartS']; exact S.mem_part (mem_univ _)
    constructor
    · rintro ⟨A, hA, rfl⟩
      rw [hmap ⟨A, hA⟩]; exact (e ⟨A, hA⟩).2
    · intro hB
      refine ⟨(e.symm ⟨B, hB⟩).1, (e.symm ⟨B, hB⟩).2, ?_⟩
      rw [hmap (e.symm ⟨B, hB⟩)]; simp

/-- Decidability of the quotient relation `(lozengeSetoid k).r` via block-type multisets. -/
instance instDecidableRelLozengeSetoid (k : ℕ) : DecidableRel (lozengeSetoid k).r :=
  fun S T => decidable_of_iff' _ (lozengeRel_iff_blockTypeMultiset_eq S T)

/-- Decidability of `LozengeRel k` via block-type multisets. -/
instance instDecidableRelLozengeRel (k : ℕ) : DecidableRel (LozengeRel k) :=
  fun S T => decidable_of_iff' _ (lozengeRel_iff_blockTypeMultiset_eq S T)

/-- Decidable equality on `DiagramOrbit k` induced by `instDecidableRelLozengeSetoid`. -/
instance instDecidableEqDiagramOrbit (k : ℕ) : DecidableEq (DiagramOrbit k) :=
  Quotient.decidableEq

/-- The subtype of valid block-type multisets of order `k`: multisets of nonzero pairs `(u, l)`
whose first coordinates sum to `k` and whose second coordinates sum to `k`. -/
abbrev BlockTypeMultiset (k : ℕ) :=
  {m : Multiset (ℕ × ℕ) //
    (∀ p ∈ m, p ≠ (0, 0)) ∧ (m.map Prod.fst).sum = k ∧ (m.map Prod.snd).sum = k}

/-- Auxiliary list-level construction of a `SetPartition k` realizing a given list `l` of
block types `(u, l)` summing to `(k, k)`. -/
def setPartitionOfBlockList :
    (k : ℕ) → (l : List (ℕ × ℕ)) →
    (∀ p ∈ l, p ≠ (0, 0)) →
    (l.map Prod.fst).sum = k →
    (l.map Prod.snd).sum = k →
    {S : SetPartition k // blockTypeMultiset S = ↑l} := by
  intro k l hnz hsumU hsumL
  let uPrefix (i : ℕ) : ℕ := ((l.take i).map Prod.fst).sum
  let lPrefix (i : ℕ) : ℕ := ((l.take i).map Prod.snd).sum
  have hu_mono : ∀ {i j : ℕ}, i ≤ j → uPrefix i ≤ uPrefix j := by
    intro i j hij
    dsimp [uPrefix]
    have hpref : l.take i <+: l.take j := List.take_isPrefix_take.2 (Or.inl hij)
    obtain ⟨t, ht⟩ := hpref
    rw [← ht, List.map_append, List.sum_append]
    exact Nat.le_add_right _ _
  have hl_mono : ∀ {i j : ℕ}, i ≤ j → lPrefix i ≤ lPrefix j := by
    intro i j hij
    dsimp [lPrefix]
    have hpref : l.take i <+: l.take j := List.take_isPrefix_take.2 (Or.inl hij)
    obtain ⟨t, ht⟩ := hpref
    rw [← ht, List.map_append, List.sum_append]
    exact Nat.le_add_right _ _
  have hu_step : ∀ (i : Fin l.length), uPrefix i.1 + l[i].1 = uPrefix (i.1 + 1) := by
    intro i
    dsimp [uPrefix]
    rw [List.take_add_one, List.getElem?_eq_getElem i.2, Option.toList_some,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  have hl_step : ∀ (i : Fin l.length), lPrefix i.1 + l[i].2 = lPrefix (i.1 + 1) := by
    intro i
    dsimp [lPrefix]
    rw [List.take_add_one, List.getElem?_eq_getElem i.2, Option.toList_some,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  have hu_end : uPrefix l.length = k := by
    dsimp [uPrefix]; rw [List.take_length, hsumU]
  have hl_end : lPrefix l.length = k := by
    dsimp [lPrefix]; rw [List.take_length, hsumL]
  let blockOf (i : Fin l.length) : Finset (Fin k ⊕ Fin k) :=
    (Finset.univ.filter fun a : Fin k => uPrefix i.1 ≤ a.1 ∧ a.1 < uPrefix (i.1 + 1)).map
      ⟨Sum.inl, Sum.inl_injective⟩ ∪
    (Finset.univ.filter fun b : Fin k => lPrefix i.1 ≤ b.1 ∧ b.1 < lPrefix (i.1 + 1)).map
      ⟨Sum.inr, Sum.inr_injective⟩
  have hblock_nonempty : ∀ i : Fin l.length, (blockOf i).Nonempty := by
    intro i
    have hp : l[i] ≠ (0, 0) := hnz _ (List.getElem_mem i.2)
    rcases Nat.eq_zero_or_pos l[i].1 with hu0 | hu_pos
    · have hl_pos : 0 < l[i].2 := by
        rcases Nat.eq_zero_or_pos l[i].2 with hl0 | hl_pos
        · exact False.elim (hp (Prod.ext hu0 hl0))
        · exact hl_pos
      have hlt_k : lPrefix i.1 < k := by
        have : lPrefix (i.1 + 1) ≤ lPrefix l.length := hl_mono i.2
        rw [← hl_step i, hl_end] at this; omega
      refine ⟨Sum.inr ⟨lPrefix i.1, hlt_k⟩, ?_⟩
      simp only [blockOf, mem_union, mem_map, mem_filter, mem_univ, true_and,
        Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, Sum.inr.injEq,
        exists_eq_right, false_or]
      rw [← hl_step i]
      exact ⟨le_rfl, Nat.lt_add_of_pos_right hl_pos⟩
    · have hlt_k : uPrefix i.1 < k := by
        have : uPrefix (i.1 + 1) ≤ uPrefix l.length := hu_mono i.2
        rw [← hu_step i, hu_end] at this; omega
      refine ⟨Sum.inl ⟨uPrefix i.1, hlt_k⟩, ?_⟩
      simp only [blockOf, mem_union, mem_map, mem_filter, mem_univ, true_and,
        Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right, reduceCtorEq, and_false,
        exists_false, or_false]
      rw [← hu_step i]
      exact ⟨le_rfl, Nat.lt_add_of_pos_right hu_pos⟩
  have hblock_disj : ∀ {i j : Fin l.length}, i ≠ j → Disjoint (blockOf i) (blockOf j) := by
    intro i j hij
    have hlt : i.1 < j.1 ∨ j.1 < i.1 := Nat.lt_or_gt.1 (Fin.val_ne_of_ne hij)
    rw [Finset.disjoint_left]
    intro v hvi hvj
    rcases v with a | b
    · simp only [blockOf, mem_union, mem_map, mem_filter, mem_univ, true_and,
        Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right, reduceCtorEq, and_false,
        exists_false, or_false] at hvi hvj
      rcases hlt with hlt | hlt
      · have hle : uPrefix (i.1 + 1) ≤ uPrefix j.1 := hu_mono hlt; omega
      · have hle : uPrefix (j.1 + 1) ≤ uPrefix i.1 := hu_mono hlt; omega
    · simp only [blockOf, mem_union, mem_map, mem_filter, mem_univ, true_and,
        Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, Sum.inr.injEq,
        exists_eq_right, false_or] at hvi hvj
      rcases hlt with hlt | hlt
      · have hle : lPrefix (i.1 + 1) ≤ lPrefix j.1 := hl_mono hlt; omega
      · have hle : lPrefix (j.1 + 1) ≤ lPrefix i.1 := hl_mono hlt; omega
  have hblock_inj : Function.Injective blockOf := by
    intro i j hij
    by_contra hne
    have hdisj := hblock_disj hne
    rw [hij] at hdisj
    exact (hblock_nonempty j).ne_empty (disjoint_self.1 hdisj)
  let parts : Finset (Finset (Fin k ⊕ Fin k)) := Finset.univ.image blockOf
  have hnonempty : ∀ B ∈ parts, B.Nonempty := by
    rintro B hB; obtain ⟨i, _, rfl⟩ := mem_image.1 hB; exact hblock_nonempty i
  have hdisj : (parts : Set (Finset (Fin k ⊕ Fin k))).PairwiseDisjoint id := by
    intro A hA B hB hAB
    obtain ⟨i, _, rfl⟩ := mem_image.1 hA
    obtain ⟨j, _, rfl⟩ := mem_image.1 hB
    exact hblock_disj fun h => hAB (congrArg blockOf h)
  have hcover : ∀ v : Fin k ⊕ Fin k, ∃ B ∈ parts, v ∈ B := by
    have hsplit : ∀ (proj : ℕ × ℕ → ℕ) (m : ℕ) (xs : List (ℕ × ℕ)),
        (xs.map proj).sum = m → ∀ x, x < m →
        ∃ i, i < xs.length ∧ ((xs.take i).map proj).sum ≤ x ∧
          x < ((xs.take (i + 1)).map proj).sum := by
      intro proj m xs
      induction xs generalizing m with
      | nil => intro hm x hx; simp at hm; omega
      | cons p ps ih =>
        intro hm x hx
        by_cases hxp : x < proj p
        · exact ⟨0, Nat.zero_lt_succ _, by simp, by simp [hxp]⟩
        · have hxp' : proj p ≤ x := Nat.le_of_not_lt hxp
          have hm' : (ps.map proj).sum = m - proj p := by
            simp only [List.map_cons, List.sum_cons] at hm; omega
          obtain ⟨i, hi_len, hi_lo, hi_hi⟩ := ih (m - proj p) hm' (x - proj p) (by omega)
          refine ⟨i + 1, Nat.succ_lt_succ hi_len, ?_, ?_⟩
          · simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; omega
          · simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; omega
    intro v
    rcases v with a | b
    · obtain ⟨i, hi_len, hi_lo, hi_hi⟩ := hsplit Prod.fst k l hsumU a.1 a.2
      refine ⟨blockOf ⟨i, hi_len⟩, mem_image.2 ⟨⟨i, hi_len⟩, mem_univ _, rfl⟩, ?_⟩
      simp only [blockOf, mem_union, mem_map, mem_filter, mem_univ, true_and,
        Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right, reduceCtorEq, and_false,
        exists_false, or_false]
      exact ⟨hi_lo, hi_hi⟩
    · obtain ⟨i, hi_len, hi_lo, hi_hi⟩ := hsplit Prod.snd k l hsumL b.1 b.2
      refine ⟨blockOf ⟨i, hi_len⟩, mem_image.2 ⟨⟨i, hi_len⟩, mem_univ _, rfl⟩, ?_⟩
      simp only [blockOf, mem_union, mem_map, mem_filter, mem_univ, true_and,
        Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, Sum.inr.injEq,
        exists_eq_right, false_or]
      exact ⟨hi_lo, hi_hi⟩
  let S := mkSetPartition parts hnonempty hdisj hcover
  have hinterval : ∀ (lo hi len : ℕ), lo + len = hi → hi ≤ k →
      (Finset.univ.filter fun a : Fin k => lo ≤ a.1 ∧ a.1 < hi).card = len := by
    intro lo hi len hstep hle
    have hinj_t : Function.Injective (fun t : Finset.range len =>
        (⟨lo + t.1, by have := Finset.mem_range.1 t.2; omega⟩ : Fin k)) := by
      intro t₁ t₂ h; ext; have h' := congrArg Fin.val h; dsimp at h'; omega
    have hfin : (Finset.univ.filter fun a : Fin k => lo ≤ a.1 ∧ a.1 < hi) =
        (Finset.range len).attach.map ⟨_, hinj_t⟩ := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_map, mem_attach, Subtype.exists, mem_range]
      constructor
      · rintro ⟨ha1, ha2⟩
        refine ⟨a.1 - lo, by omega, ?_⟩
        ext
        exact Nat.add_sub_of_le ha1
      · rintro ⟨t, ht, hta⟩
        have ha' : a.1 = lo + t := congrArg Fin.val hta.symm
        omega
    rw [hfin, Finset.card_map, Finset.card_attach, Finset.card_range]
  have hbt : ∀ i : Fin l.length, blockType (blockOf i) = l[i] := by
    intro i
    have hu_le : uPrefix (i.1 + 1) ≤ k := by rw [← hu_end]; exact hu_mono i.2
    have hl_le : lPrefix (i.1 + 1) ≤ k := by rw [← hl_end]; exact hl_mono i.2
    have hu_card : upperCount (blockOf i) = l[i].1 := by
      rw [← card_upperSlice]
      have hslice : upperSlice (blockOf i) =
          Finset.univ.filter fun a : Fin k => uPrefix i.1 ≤ a.1 ∧ a.1 < uPrefix (i.1 + 1) := by
        ext a; simp [upperSlice, blockOf]
      rw [hslice]
      exact hinterval (uPrefix i.1) (uPrefix (i.1 + 1)) l[i].1 (hu_step i) hu_le
    have hl_card : lowerCount (blockOf i) = l[i].2 := by
      rw [← card_lowerSlice]
      have hslice : lowerSlice (blockOf i) =
          Finset.univ.filter fun b : Fin k => lPrefix i.1 ≤ b.1 ∧ b.1 < lPrefix (i.1 + 1) := by
        ext b; simp [lowerSlice, blockOf]
      rw [hslice]
      exact hinterval (lPrefix i.1) (lPrefix (i.1 + 1)) l[i].2 (hl_step i) hl_le
    exact Prod.ext hu_card hl_card
  refine ⟨S, ?_⟩
  unfold blockTypeMultiset
  change (Finset.univ.image blockOf).val.map blockType = ↑l
  have himg : Finset.univ.image blockOf =
      (Finset.univ : Finset (Fin l.length)).map ⟨blockOf, hblock_inj⟩ := by
    rw [Finset.map_eq_image]; rfl
  rw [himg, Finset.map_val, Multiset.map_map]
  have hfun : (blockType ∘ (⟨blockOf, hblock_inj⟩ : Fin l.length ↪ Finset (Fin k ⊕ Fin k))) =
      fun x : Fin l.length => l[x] := by
    funext x; exact hbt x
  rw [hfun]
  have huniv : (Finset.univ : Finset (Fin l.length)).val = ↑(List.finRange l.length) := by
    simp [Fin.univ_def]
  rw [huniv]
  change (↑((List.finRange l.length).map fun x : Fin l.length => l[x]) : Multiset (ℕ × ℕ)) = ↑l
  have hmap : ((List.finRange l.length).map fun x : Fin l.length => l[x]) = l := by
    simp
  rw [hmap]

/-- Convert multiset-level block-type validity conditions on a list `l` to list-level
conditions. -/
theorem setPartitionOfBlockList_mem_quot {k : ℕ}
    (l : List (ℕ × ℕ))
    (hm : (∀ p ∈ (l : Multiset (ℕ × ℕ)), p ≠ (0, 0)) ∧
      ((l : Multiset (ℕ × ℕ)).map Prod.fst).sum = k ∧
      ((l : Multiset (ℕ × ℕ)).map Prod.snd).sum = k) :
    (∀ p ∈ l, p ≠ (0, 0)) ∧ (l.map Prod.fst).sum = k ∧ (l.map Prod.snd).sum = k := by
  refine ⟨fun p hp => hm.1 p (Multiset.mem_coe.2 hp), ?_, ?_⟩
  · simpa using hm.2.1
  · simpa using hm.2.2

/-- Map a diagram relabeling orbit `DiagramOrbit k` to its invariant `BlockTypeMultiset k`. -/
noncomputable def diagramOrbitToBlockType (k : ℕ) (q : DiagramOrbit k) :
    BlockTypeMultiset k :=
  Quotient.lift
    (fun S => ⟨blockTypeMultiset S,
      fun _ hp => by
        obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.1 hp
        exact blockType_ne_zero_of_mem_parts hB,
      blockTypeMultiset_sum_fst S,
      blockTypeMultiset_sum_snd S⟩)
    (fun S T (hST : LozengeRel k S T) =>
      Subtype.ext ((lozengeRel_iff_blockTypeMultiset_eq S T).1 hST))
    q

/-- Construct a `DiagramOrbit k` from a valid `BlockTypeMultiset k`. -/
noncomputable def blockTypeToDiagramOrbit (k : ℕ) (m : BlockTypeMultiset k) :
    DiagramOrbit k :=
  Quot.liftOn m.1
    (fun l => Quotient.mk (lozengeSetoid k)
      (if h : (∀ p ∈ l, p ≠ (0, 0)) ∧ (l.map Prod.fst).sum = k ∧ (l.map Prod.snd).sum = k
       then (setPartitionOfBlockList k l h.1 h.2.1 h.2.2).1
       else (⊥ : SetPartition k)))
    (fun l₁ l₂ hperm => by
      by_cases h₁ : (∀ p ∈ l₁, p ≠ (0, 0)) ∧ (l₁.map Prod.fst).sum = k ∧
          (l₁.map Prod.snd).sum = k
      · have h₂ : (∀ p ∈ l₂, p ≠ (0, 0)) ∧ (l₂.map Prod.fst).sum = k ∧
            (l₂.map Prod.snd).sum = k := by
          have hcoe : (l₁ : Multiset (ℕ × ℕ)) = ↑l₂ := Quot.sound hperm
          have hm1 : (∀ p ∈ (l₁ : Multiset (ℕ × ℕ)), p ≠ (0, 0)) ∧
              ((l₁ : Multiset (ℕ × ℕ)).map Prod.fst).sum = k ∧
              ((l₁ : Multiset (ℕ × ℕ)).map Prod.snd).sum = k :=
            ⟨fun p hp => h₁.1 p (Multiset.mem_coe.1 hp),
              by simpa using h₁.2.1, by simpa using h₁.2.2⟩
          rw [hcoe] at hm1
          exact setPartitionOfBlockList_mem_quot l₂ hm1
        rw [dite_eq_left h₁, dite_eq_left h₂]
        apply Quotient.sound
        change LozengeRel k _ _
        rw [lozengeRel_iff_blockTypeMultiset_eq]
        rw [(setPartitionOfBlockList k l₁ h₁.1 h₁.2.1 h₁.2.2).2,
          (setPartitionOfBlockList k l₂ h₂.1 h₂.2.1 h₂.2.2).2]
        exact Quot.sound hperm
      · have h₂ : ¬((∀ p ∈ l₂, p ≠ (0, 0)) ∧ (l₂.map Prod.fst).sum = k ∧
            (l₂.map Prod.snd).sum = k) := by
          intro h₂
          apply h₁
          have hcoe : (l₁ : Multiset (ℕ × ℕ)) = ↑l₂ := Quot.sound hperm
          have hm2 : (∀ p ∈ (l₂ : Multiset (ℕ × ℕ)), p ≠ (0, 0)) ∧
              ((l₂ : Multiset (ℕ × ℕ)).map Prod.fst).sum = k ∧
              ((l₂ : Multiset (ℕ × ℕ)).map Prod.snd).sum = k :=
            ⟨fun p hp => h₂.1 p (Multiset.mem_coe.1 hp),
              by simpa using h₂.2.1, by simpa using h₂.2.2⟩
          rw [← hcoe] at hm2
          exact setPartitionOfBlockList_mem_quot l₁ hm2
        rw [dite_eq_right h₁, dite_eq_right h₂])

/-- Explicit bijection between `DiagramOrbit k` and `BlockTypeMultiset k`. -/
noncomputable def diagramOrbitEquivBlockType (k : ℕ) :
    DiagramOrbit k ≃ BlockTypeMultiset k where
  toFun := diagramOrbitToBlockType k
  invFun := blockTypeToDiagramOrbit k
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ S =>
      have hmS : (∀ p ∈ blockTypeMultiset S, p ≠ (0, 0)) ∧
          ((blockTypeMultiset S).map Prod.fst).sum = k ∧
          ((blockTypeMultiset S).map Prod.snd).sum = k :=
        ⟨fun _ hp => by
            obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.1 hp
            exact blockType_ne_zero_of_mem_parts hB,
          blockTypeMultiset_sum_fst S,
          blockTypeMultiset_sum_snd S⟩
      change blockTypeToDiagramOrbit k ⟨blockTypeMultiset S, hmS⟩ =
        Quotient.mk (lozengeSetoid k) S
      unfold blockTypeToDiagramOrbit
      revert hmS
      induction h : blockTypeMultiset S using Quot.inductionOn with
      | _ l =>
        intro hmS
        have hl' := setPartitionOfBlockList_mem_quot l hmS
        change Quotient.mk (lozengeSetoid k)
            (if h : (∀ p ∈ l, p ≠ (0, 0)) ∧ (l.map Prod.fst).sum = k ∧
                (l.map Prod.snd).sum = k
             then (setPartitionOfBlockList k l h.1 h.2.1 h.2.2).1
             else (⊥ : SetPartition k)) =
          Quotient.mk (lozengeSetoid k) S
        rw [dite_eq_left hl']
        apply Quotient.sound
        change LozengeRel k _ _
        rw [lozengeRel_iff_blockTypeMultiset_eq]
        exact (setPartitionOfBlockList k l hl'.1 hl'.2.1 hl'.2.2).2.trans h.symm
  right_inv m := by
    rcases m with ⟨m, hm⟩
    revert hm
    induction m using Quot.inductionOn with
    | _ l =>
      intro hm
      have hl' := setPartitionOfBlockList_mem_quot l hm
      apply Subtype.ext
      change (diagramOrbitToBlockType k (blockTypeToDiagramOrbit k ⟨Quot.mk _ l, hm⟩)).1 =
        Quot.mk _ l
      have h1 : blockTypeToDiagramOrbit k ⟨Quot.mk _ l, hm⟩ =
          Quotient.mk (lozengeSetoid k) (setPartitionOfBlockList k l hl'.1 hl'.2.1 hl'.2.2).1 := by
        unfold blockTypeToDiagramOrbit
        change Quotient.mk (lozengeSetoid k)
            (if h : (∀ p ∈ l, p ≠ (0, 0)) ∧ (l.map Prod.fst).sum = k ∧
                (l.map Prod.snd).sum = k
             then (setPartitionOfBlockList k l h.1 h.2.1 h.2.2).1
             else (⊥ : SetPartition k)) = _
        rw [dite_eq_left hl']
      rw [h1]
      exact (setPartitionOfBlockList k l hl'.1 hl'.2.1 hl'.2.2).2

/-- Forward evaluation of `diagramOrbitEquivBlockType` on a diagram orbit `q`. -/
@[simp]
theorem diagramOrbitEquivBlockType_apply (k : ℕ) (q : DiagramOrbit k) :
    diagramOrbitEquivBlockType k q = diagramOrbitToBlockType k q :=
  rfl

/-- Inverse evaluation of `diagramOrbitEquivBlockType` on a block-type multiset `m`. -/
@[simp]
theorem diagramOrbitEquivBlockType_symm_apply (k : ℕ) (m : BlockTypeMultiset k) :
    (diagramOrbitEquivBlockType k).symm m = blockTypeToDiagramOrbit k m :=
  rfl

/-! ### Fast enumeration and orbit counts for small `k` -/

/-- All nonzero pairs `(u, l)` with `u ≤ k` and `l ≤ k`. -/
def allNonzeroPairs (k : ℕ) : List (ℕ × ℕ) :=
  ((List.range (k + 1)).flatMap fun u =>
    (List.range (k + 1)).map fun l => (u, l)).filter (fun p => p ≠ (0, 0))

/-- A pair `p : ℕ × ℕ` belongs to `allNonzeroPairs k` iff `p ≠ (0, 0)` and `p.1, p.2 ≤ k`. -/
theorem mem_allNonzeroPairs_iff {k : ℕ} {p : ℕ × ℕ} :
    p ∈ allNonzeroPairs k ↔ p ≠ (0, 0) ∧ p.1 ≤ k ∧ p.2 ≤ k := by
  rcases p with ⟨u, l⟩
  simp only [allNonzeroPairs, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
    decide_eq_true_eq, Prod.mk.injEq, ne_eq]
  constructor
  · rintro ⟨⟨u', hu', l', hl', rfl, rfl⟩, hnz⟩
    exact ⟨hnz, Nat.lt_succ_iff.1 hu', Nat.lt_succ_iff.1 hl'⟩
  · rintro ⟨hnz, hu, hl⟩
    exact ⟨⟨u, Nat.lt_succ_iff.2 hu, l, Nat.lt_succ_iff.2 hl, rfl, rfl⟩, hnz⟩

/-- The list `allNonzeroPairs k` has no duplicate entries. -/
theorem allNonzeroPairs_nodup (k : ℕ) : (allNonzeroPairs k).Nodup := by
  apply List.Nodup.filter
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro u _
    exact (List.nodup_range (n := k + 1)).map fun _ _ h => (Prod.mk.inj h).2
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [Function.onFun, List.disjoint_left]
    intro p hp₁ hp₂
    simp only [List.mem_map] at hp₁ hp₂
    obtain ⟨l₁, _, rfl⟩ := hp₁
    obtain ⟨l₂, _, h⟩ := hp₂
    simp only [List.getElem_range] at h
    exact Nat.ne_of_lt hij (Prod.mk.inj h).1.symm

/-- Recursively enumerate all weakly ordered lists of block types drawn from `ps` whose
first coordinates sum to `remU` and whose second coordinates sum to `remL`. -/
def enumBlockLists : List (ℕ × ℕ) → ℕ → ℕ → List (List (ℕ × ℕ))
  | [], 0, 0 => [[]]
  | [], _, _ => []
  | p :: ps, remU, remL =>
    (if _h : p ≠ (0, 0) ∧ p.1 ≤ remU ∧ p.2 ≤ remL then
      (enumBlockLists (p :: ps) (remU - p.1) (remL - p.2)).map (p :: ·)
    else []) ++ enumBlockLists ps remU remL
termination_by ps remU remL => (remU + remL, ps.length)
decreasing_by
  · rcases p with ⟨u, l⟩
    have hpos : 0 < u + l := by
      rcases Nat.eq_zero_or_pos u with rfl | hu
      · have hl : l ≠ 0 := fun hl => _h.1 (by simp [hl])
        omega
      · omega
    exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (by simp)

private theorem enumBlockLists_nil_of_ne (remU remL : ℕ)
    (h : remU = 0 → remL = 0 → False) :
    enumBlockLists [] remU remL = [] := by
  cases remU with
  | zero =>
    cases remL with
    | zero => exact False.elim (h rfl rfl)
    | succ => simp [enumBlockLists]
  | succ => simp [enumBlockLists]

/-- Every list produced by `enumBlockLists ps remU remL` uses elements of `ps` and sums to
`(remU, remL)`. -/
theorem enumBlockLists_spec (ps : List (ℕ × ℕ)) (remU remL : ℕ)
    (l : List (ℕ × ℕ)) (hl : l ∈ enumBlockLists ps remU remL) :
    (∀ q ∈ l, q ∈ ps) ∧ (l.map Prod.fst).sum = remU ∧ (l.map Prod.snd).sum = remL := by
  induction ps, remU, remL using enumBlockLists.induct generalizing l with
  | case1 =>
    simp only [enumBlockLists, List.mem_singleton] at hl
    subst hl; simp
  | case2 remU remL h =>
    rw [enumBlockLists_nil_of_ne remU remL h] at hl
    cases hl
  | case3 p ps remU remL ih1 ih2 =>
    rw [enumBlockLists] at hl
    simp only [List.mem_append] at hl
    rcases hl with hl | hl
    · split_ifs at hl with h
      · rw [List.mem_map] at hl
        obtain ⟨l', hl', rfl⟩ := hl
        obtain ⟨h1, h2, h3⟩ := ih1 h l' hl'
        refine ⟨?_, ?_, ?_⟩
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact List.mem_cons_self
          · exact h1 q hq
        · simp [h2, h.2.1]
        · simp [h3, h.2.2]
      · simp at hl
    · obtain ⟨h1, h2, h3⟩ := ih2 l hl
      exact ⟨fun q hq => List.mem_cons_of_mem p (h1 q hq), h2, h3⟩

private theorem enumBlockLists_nodup_coe (ps : List (ℕ × ℕ)) (hps : ps.Nodup)
    (remU remL : ℕ) :
    ((enumBlockLists ps remU remL).map (fun l : List (ℕ × ℕ) => (l : Multiset (ℕ × ℕ)))).Nodup := by
  induction ps, remU, remL using enumBlockLists.induct with
  | case1 => simp [enumBlockLists]
  | case2 remU remL h =>
    rw [enumBlockLists_nil_of_ne remU remL h]; simp
  | case3 p ps remU remL ih1 ih2 =>
    rw [enumBlockLists]
    simp only [List.map_append, List.nodup_append]
    refine ⟨?_, ih2 hps.of_cons, ?_⟩
    · split_ifs with h
      · rw [List.map_map]
        have := (ih1 h hps).map (f := fun m : Multiset (ℕ × ℕ) => p ::ₘ m)
          (fun _ _ h => (Multiset.cons_inj_right p).1 h)
        simpa [List.map_map, Function.comp_def] using this
      · simp
    · intro m hm₁ m' hm₂ heq
      subst heq
      rw [List.mem_map] at hm₁ hm₂
      obtain ⟨l₁, hl₁, hm₁⟩ := hm₁
      obtain ⟨l₂, hl₂, hm₂⟩ := hm₂
      split_ifs at hl₁ with h
      · rw [List.mem_map] at hl₁
        obtain ⟨l₁', _, rfl⟩ := hl₁
        have hp_mem : p ∈ m := by rw [← hm₁]; simp
        rw [← hm₂, Multiset.mem_coe] at hp_mem
        have hmem_ps := (enumBlockLists_spec ps remU remL l₂ hl₂).1 p hp_mem
        exact (List.nodup_cons.1 hps).1 hmem_ps
      · simp at hl₁

private theorem enumBlockLists_complete (ps : List (ℕ × ℕ))
    (hnz : ∀ p ∈ ps, p ≠ (0, 0)) (remU remL : ℕ) (m : Multiset (ℕ × ℕ))
    (hm_mem : ∀ q ∈ m, q ∈ ps)
    (hmU : (m.map Prod.fst).sum = remU)
    (hmL : (m.map Prod.snd).sum = remL) :
    ∃ l ∈ enumBlockLists ps remU remL, (l : Multiset (ℕ × ℕ)) = m := by
  induction ps, remU, remL using enumBlockLists.induct generalizing m with
  | case1 =>
    have hm0 : m = 0 := Multiset.eq_zero_of_forall_notMem fun q hq => by
      simpa using hm_mem q hq
    subst hm0
    exact ⟨[], by simp [enumBlockLists], rfl⟩
  | case2 remU remL h =>
    have hm0 : m = 0 := Multiset.eq_zero_of_forall_notMem fun q hq => by
      simpa using hm_mem q hq
    subst hm0
    simp only [Multiset.map_zero, Multiset.sum_zero] at hmU hmL
    exact False.elim (h hmU.symm hmL.symm)
  | case3 p ps remU remL ih1 ih2 =>
    by_cases hpm : p ∈ m
    · have hp_nz : p ≠ (0, 0) := hnz p List.mem_cons_self
      have hpU : p.1 ≤ remU := by
        rw [← hmU]; exact Multiset.le_sum_of_mem (Multiset.mem_map.2 ⟨p, hpm, rfl⟩)
      have hpL : p.2 ≤ remL := by
        rw [← hmL]; exact Multiset.le_sum_of_mem (Multiset.mem_map.2 ⟨p, hpm, rfl⟩)
      have hcond : p ≠ (0, 0) ∧ p.1 ≤ remU ∧ p.2 ≤ remL := ⟨hp_nz, hpU, hpL⟩
      let m' := m.erase p
      have hm'_cons : p ::ₘ m' = m := Multiset.cons_erase hpm
      have hm'_mem : ∀ q ∈ m', q ∈ p :: ps := fun q hq =>
        hm_mem q (Multiset.erase_subset p m hq)
      have hm'U : (m'.map Prod.fst).sum = remU - p.1 := by
        have h1 := congrArg (fun s : Multiset (ℕ × ℕ) => (s.map Prod.fst).sum) hm'_cons
        simp only [Multiset.map_cons, Multiset.sum_cons, hmU] at h1; omega
      have hm'L : (m'.map Prod.snd).sum = remL - p.2 := by
        have h1 := congrArg (fun s : Multiset (ℕ × ℕ) => (s.map Prod.snd).sum) hm'_cons
        simp only [Multiset.map_cons, Multiset.sum_cons, hmL] at h1; omega
      obtain ⟨l', hl', heq'⟩ := ih1 hcond hnz m' hm'_mem hm'U hm'L
      refine ⟨p :: l', ?_, ?_⟩
      · rw [enumBlockLists]
        simp only [List.mem_append]
        left
        rw [dite_eq_left hcond]
        exact List.mem_map.2 ⟨l', hl', rfl⟩
      · change p ::ₘ (l' : Multiset (ℕ × ℕ)) = m
        rw [heq', hm'_cons]
    · have hm'_mem : ∀ q ∈ m, q ∈ ps := fun q hq => by
        rcases List.mem_cons.1 (hm_mem q hq) with rfl | hq'
        · exact False.elim (hpm hq)
        · exact hq'
      obtain ⟨l, hl, heq⟩ :=
        ih2 (fun q hq => hnz q (List.mem_cons_of_mem p hq)) m hm'_mem hmU hmL
      refine ⟨l, ?_, heq⟩
      rw [enumBlockLists]
      exact List.mem_append.2 (Or.inr hl)

/-- Complete list of all elements of `BlockTypeMultiset k`, used to build its `Fintype`
instance. -/
def blockTypeMultisetElems (k : ℕ) : List (BlockTypeMultiset k) :=
  (enumBlockLists (allNonzeroPairs k) k k).pmap
    (fun l hl =>
      let hspec := enumBlockLists_spec (allNonzeroPairs k) k k l hl
      ⟨(l : Multiset (ℕ × ℕ)),
        fun p hp => (mem_allNonzeroPairs_iff.1 (hspec.1 p hp)).1,
        by simpa using hspec.2.1,
        by simpa using hspec.2.2⟩)
    (fun _ hl => hl)

/-- Computable `Fintype` instance on `BlockTypeMultiset k` backed by
`blockTypeMultisetElems`. -/
instance instFintypeBlockTypeMultiset (k : ℕ) : Fintype (BlockTypeMultiset k) where
  elems := ⟨↑(blockTypeMultisetElems k), by
    have hcoe : ((enumBlockLists (allNonzeroPairs k) k k).map
        (fun l : List (ℕ × ℕ) => (l : Multiset (ℕ × ℕ)))).Nodup :=
      enumBlockLists_nodup_coe (allNonzeroPairs k) (allNonzeroPairs_nodup k) k k
    have hmap : (blockTypeMultisetElems k).map Subtype.val =
        (enumBlockLists (allNonzeroPairs k) k k).map
          (fun l : List (ℕ × ℕ) => (l : Multiset (ℕ × ℕ))) := by
      dsimp [blockTypeMultisetElems]
      rw [List.map_pmap]
      simp
    exact List.Nodup.of_map Subtype.val (hmap ▸ hcoe)⟩
  complete m := by
    rcases m with ⟨m, hnz, hmU, hmL⟩
    have hm_mem : ∀ q ∈ m, q ∈ allNonzeroPairs k := by
      intro q hq
      rw [mem_allNonzeroPairs_iff]
      refine ⟨hnz q hq, ?_, ?_⟩
      · rw [← hmU]; exact Multiset.le_sum_of_mem (Multiset.mem_map.2 ⟨q, hq, rfl⟩)
      · rw [← hmL]; exact Multiset.le_sum_of_mem (Multiset.mem_map.2 ⟨q, hq, rfl⟩)
    obtain ⟨l, hl, heq⟩ := enumBlockLists_complete (allNonzeroPairs k)
      (fun q hq => (mem_allNonzeroPairs_iff.1 hq).1) k k m hm_mem hmU hmL
    change ⟨m, hnz, hmU, hmL⟩ ∈ blockTypeMultisetElems k
    rw [blockTypeMultisetElems, List.mem_pmap]
    exact ⟨l, hl, Subtype.ext heq⟩

/-- The cardinality of `BlockTypeMultiset k` equals
`(enumBlockLists (allNonzeroPairs k) k k).length`. -/
theorem card_blockTypeMultiset_eq (k : ℕ) :
    Fintype.card (BlockTypeMultiset k) = (enumBlockLists (allNonzeroPairs k) k k).length := by
  have h1 : Fintype.card (BlockTypeMultiset k) = (blockTypeMultisetElems k).length := rfl
  rw [h1, blockTypeMultisetElems, List.length_pmap]

/-- `Fintype` instance on `DiagramOrbit k` transported along `diagramOrbitEquivBlockType`. -/
noncomputable instance instFintypeDiagramOrbit (k : ℕ) : Fintype (DiagramOrbit k) :=
  Fintype.ofEquiv (BlockTypeMultiset k) (diagramOrbitEquivBlockType k).symm

/-- The cardinality of `DiagramOrbit k` equals
`(enumBlockLists (allNonzeroPairs k) k k).length`. -/
theorem card_diagramOrbit_eq (k : ℕ) :
    Fintype.card (DiagramOrbit k) = (enumBlockLists (allNonzeroPairs k) k k).length := by
  rw [Fintype.card_congr (diagramOrbitEquivBlockType k), card_blockTypeMultiset_eq]

/-- Structurally recursive step helper for fast kernel-reducible enumeration of block counts
with fuel bound `remU + remL`. -/
def enumCountStep (u l : ℕ) (stepSelf stepRest : ℕ → ℕ → ℕ) (remU remL : ℕ) : ℕ :=
  (if (u != 0 || l != 0) && u ≤ remU && l ≤ remL then
    stepSelf (remU - u) (remL - l)
  else 0) + stepRest remU remL

/-- Fuel-bounded structurally recursive counter for block-type multisets. -/
def enumCountFuel : ℕ → List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | _, [], 0, 0 => 1
  | _, [], _, _ => 0
  | 0, _ :: _, _, _ => 0
  | fuel + 1, (u, l) :: ps, remU, remL =>
    enumCountStep u l
      (fun rU rL => enumCountFuel fuel ((u, l) :: ps) rU rL)
      (fun rU rL => enumCountFuel fuel ps rU rL)
      remU remL

private theorem enumCountFuel_eq_length (fuel : ℕ) (ps : List (ℕ × ℕ)) (remU remL : ℕ)
    (hfuel : remU + remL + ps.length ≤ fuel) :
    (enumBlockLists ps remU remL).length = enumCountFuel fuel ps remU remL := by
  induction ps, remU, remL using enumBlockLists.induct generalizing fuel with
  | case1 =>
    cases fuel <;> simp [enumBlockLists, enumCountFuel]
  | case2 remU remL h =>
    rw [enumBlockLists_nil_of_ne remU remL h]
    cases fuel <;> cases remU <;> cases remL
    · exact False.elim (h rfl rfl)
    · simp [enumCountFuel]
    · simp [enumCountFuel]
    · simp [enumCountFuel]
    · exact False.elim (h rfl rfl)
    · simp [enumCountFuel]
    · simp [enumCountFuel]
    · simp [enumCountFuel]
  | case3 p ps remU remL ih1 ih2 =>
    rcases p with ⟨u, l⟩
    cases fuel with
    | zero => simp at hfuel
    | succ fuel' =>
      rw [enumBlockLists, enumCountFuel, enumCountStep, List.length_append]
      have hcond : ((u, l) ≠ (0, 0) ∧ u ≤ remU ∧ l ≤ remL) ↔
          (((u != 0 || l != 0) && decide (u ≤ remU) && decide (l ≤ remL)) = true) := by
        simp [Prod.ext_iff, Bool.and_eq_true, Bool.or_eq_true]
        tauto
      by_cases h : (u, l) ≠ (0, 0) ∧ u ≤ remU ∧ l ≤ remL
      · have hpos : 0 < u + l := by
          rcases Nat.eq_zero_or_pos u with hu0 | hu_pos
          · have hl0 : l ≠ 0 := fun hl0 => h.1 (Prod.ext hu0 hl0)
            omega
          · omega
        have hf1 : (remU - u) + (remL - l) + ((u, l) :: ps).length ≤ fuel' := by
          simp only [List.length_cons] at hfuel ⊢; omega
        have hf2 : remU + remL + ps.length ≤ fuel' := by
          simp only [List.length_cons] at hfuel ⊢; omega
        have h' := hcond.1 h
        rw [dite_eq_left h, ite_eq_left h', List.length_map, ih1 h fuel' hf1, ih2 fuel' hf2]
      · have h' : ¬(((u != 0 || l != 0) && decide (u ≤ remU) && decide (l ≤ remL)) = true) :=
          fun h1 => h (hcond.2 h1)
        have hf2 : remU + remL + ps.length ≤ fuel' := by
          simp only [List.length_cons] at hfuel ⊢; omega
        rw [dite_eq_right h, ite_eq_right h', List.length_nil, ih2 fuel' hf2]

/-- For `k = 0`, there is exactly `1` diagram orbit. -/
theorem card_diagramOrbit_zero : Fintype.card (DiagramOrbit 0) = 1 := by
  rw [card_diagramOrbit_eq, enumCountFuel_eq_length 3 (allNonzeroPairs 0) 0 0 (by decide)]
  decide

/-- For `k = 1`, there are exactly `2` diagram orbits. -/
theorem card_diagramOrbit_one : Fintype.card (DiagramOrbit 1) = 2 := by
  rw [card_diagramOrbit_eq, enumCountFuel_eq_length 5 (allNonzeroPairs 1) 1 1 (by decide)]
  decide

/-- For `k = 2`, there are exactly `9` diagram orbits. -/
theorem card_diagramOrbit_two : Fintype.card (DiagramOrbit 2) = 9 := by
  rw [card_diagramOrbit_eq, enumCountFuel_eq_length 12 (allNonzeroPairs 2) 2 2 (by decide)]
  decide

/-- For `k = 3`, there are exactly `31` diagram orbits. -/
theorem card_diagramOrbit_three : Fintype.card (DiagramOrbit 3) = 31 := by
  rw [card_diagramOrbit_eq, enumCountFuel_eq_length 21 (allNonzeroPairs 3) 3 3 (by decide)]
  decide

end Papers.arxiv_2406_02478
