module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheela Orgler, Mark Blacher, "Optimizing
   Tensor Contraction Paths: A Greedy Algorithm Approach With Improved Cost Functions",
   arXiv:2405.09644, https://arxiv.org/abs/2405.09644. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Tensors, Einsum Hypernetworks, Contraction Paths, and Contraction Trees

This module defines the core mathematical objects of Sheela Orgler and Mark Blacher,
"Optimizing Tensor Contraction Paths: A Greedy Algorithm Approach With Improved Cost Functions"
(`arXiv:2405.09644`, `main.tex`):

- Multidimensional-array tensors `Tensor dim R S`, tensor rank `tensorRank`, and tensor size
  `tensorSize` (Section 2.1, `main.tex:99-110`).
- Index-assignment restriction and disjoint splitting equivalences `restrictAssignment`,
  `mergeAssignment`, and `splitAssignmentEquiv`.
- Pairwise tensor contraction `contractPair` and full Einstein summation evaluation `evalEinsum`
  (Sections 2.2 and 2.4, `main.tex:118-160`).
- Symbolic tensor hypernetworks `ContractionNetwork` together with their incidence
  `MultiHypergraph` representation and hyperedge predicates (Section 2.3, `main.tex:137-147`).
- Pairwise contraction steps, valid contraction paths `IsValidPath`, binary contraction trees
  `ContractionTree`, balanced/skewed tree predicates (Figure 3, `main.tex:232-247`), and the
  pairwise FLOP and peak-intermediate-size objectives (Section 4.2, `main.tex:222, 270-274`).
-/

public section

namespace Papers.arxiv_2405_09644

/-! ### Tensors, Rank, Size, and Index Assignments (Section 2.1) -/

section Tensors

variable {ι : Type*}

/-- An index assignment on a finite index set `S`, mapping each index `a ∈ S` to a value in
`Fin (dim a)` (Section 2.1, `main.tex:106-109`). -/
abbrev IndexAssignment (dim : ι → ℕ) (S : Finset ι) : Type _ :=
  (a : S) → Fin (dim a)

/-- A tensor over a scalar type `R` on index set `S` with index ranges `dim` is a
multidimensional array mapping each index assignment on `S` to an entry in `R`
(Section 2.1, `main.tex:101-109`). -/
abbrev Tensor (dim : ι → ℕ) (R : Type*) (S : Finset ι) : Type _ :=
  IndexAssignment dim S → R

/-- The rank of a tensor with index set `S` is its number of indices `S.card`
(Section 2.1, `main.tex:105`). -/
@[expose]
def tensorRank (S : Finset ι) : ℕ :=
  S.card

/-- The size of a tensor with index set `S` and index ranges `dim` is the product of the ranges
of its indices `∏ a ∈ S, dim a` (Section 2.1, `main.tex:108-109`). -/
@[expose]
def tensorSize (dim : ι → ℕ) (S : Finset ι) : ℕ :=
  ∏ a ∈ S, dim a

/-- The empty index set has rank `0`. -/
@[simp]
theorem tensorRank_empty : tensorRank (∅ : Finset ι) = 0 :=
  Finset.card_empty

/-- A singleton index set has rank `1`. -/
@[simp]
theorem tensorRank_singleton (a : ι) : tensorRank ({a} : Finset ι) = 1 :=
  Finset.card_singleton a

/-- The empty (scalar) tensor has size `1`. -/
@[simp]
theorem tensorSize_empty (dim : ι → ℕ) : tensorSize dim ∅ = 1 :=
  Finset.prod_empty

/-- A rank-1 tensor with index `a` has size `dim a`. -/
@[simp]
theorem tensorSize_singleton (dim : ι → ℕ) (a : ι) : tensorSize dim {a} = dim a :=
  Finset.prod_singleton dim a

/-- Inserting a fresh index multiplies the tensor size by its dimension. -/
theorem tensorSize_insert_of_notMem [DecidableEq ι] (dim : ι → ℕ) {S : Finset ι} {a : ι}
    (ha : a ∉ S) : tensorSize dim (insert a S) = dim a * tensorSize dim S :=
  Finset.prod_insert ha

/-- Inclusion-exclusion multiplicative identity for tensor sizes on union and intersection. -/
theorem tensorSize_union_mul_inter [DecidableEq ι] (dim : ι → ℕ) (S₁ S₂ : Finset ι) :
    tensorSize dim (S₁ ∪ S₂) * tensorSize dim (S₁ ∩ S₂) =
      tensorSize dim S₁ * tensorSize dim S₂ :=
  Finset.prod_union_inter

/-- The size of a disjoint union of index sets is the product of the individual sizes. -/
theorem tensorSize_union_of_disjoint [DecidableEq ι] (dim : ι → ℕ) {S₁ S₂ : Finset ι}
    (h : Disjoint S₁ S₂) : tensorSize dim (S₁ ∪ S₂) = tensorSize dim S₁ * tensorSize dim S₂ :=
  Finset.prod_union h

/-- The size of a tensor with all positive index ranges is positive. -/
theorem tensorSize_pos {dim : ι → ℕ} {S : Finset ι} (h : ∀ a ∈ S, 0 < dim a) :
    0 < tensorSize dim S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [tensorSize_insert_of_notMem dim ha]
    exact Nat.mul_pos (h a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

/-- A tensor whose indices all share the same range `d` has size `d ^ S.card`. -/
theorem tensorSize_const (d : ℕ) (S : Finset ι) :
    tensorSize (fun _ ↦ d) S = d ^ S.card := by
  simp [tensorSize]

/-- Tensor size is monotone under inclusion when all index ranges are at least `1`. -/
theorem tensorSize_le_of_subset {dim : ι → ℕ} {S T : Finset ι} (hST : S ⊆ T)
    (hpos : ∀ a ∈ T, 1 ≤ dim a) : tensorSize dim S ≤ tensorSize dim T := by
  classical
  have hsplit : T = S ∪ (T \ S) := (Finset.union_sdiff_of_subset hST).symm
  rw [hsplit, tensorSize_union_of_disjoint dim Finset.disjoint_sdiff]
  have h1 : 1 ≤ tensorSize dim (T \ S) := by
    have hp : 0 < tensorSize dim (T \ S) :=
      tensorSize_pos fun a ha ↦ hpos a (Finset.sdiff_subset ha)
    omega
  exact Nat.le_mul_of_pos_right _ h1

/-- The number of valid index assignments on `S` equals `tensorSize dim S`. -/
theorem card_indexAssignment_eq_tensorSize [DecidableEq ι] (dim : ι → ℕ) (S : Finset ι) :
    Fintype.card (IndexAssignment dim S) = tensorSize dim S := by
  simp only [IndexAssignment, tensorSize, Fintype.card_pi, Fintype.card_fin]
  exact Finset.prod_attach S dim

/-- Restrict an index assignment on `T` to a subset `S ⊆ T`. -/
@[expose]
def restrictAssignment {dim : ι → ℕ} {S T : Finset ι} (h : S ⊆ T)
    (σ : IndexAssignment dim T) : IndexAssignment dim S :=
  fun a ↦ σ ⟨a.1, h a.2⟩

/-- Pointwise evaluation of a restricted index assignment. -/
theorem restrictAssignment_apply {dim : ι → ℕ} {S T : Finset ι} (h : S ⊆ T)
    (σ : IndexAssignment dim T) (a : S) :
    restrictAssignment h σ a = σ ⟨a.1, h a.2⟩ := by
  rfl

/-- Restriction to the same set is the identity. -/
@[simp]
theorem restrictAssignment_refl {dim : ι → ℕ} {S : Finset ι} (σ : IndexAssignment dim S) :
    restrictAssignment Finset.Subset.rfl σ = σ :=
  rfl

/-- Composition of two index-assignment restrictions. -/
@[simp]
theorem restrictAssignment_comp {dim : ι → ℕ} {S T U : Finset ι}
    (h₁ : S ⊆ T) (h₂ : T ⊆ U) (σ : IndexAssignment dim U) :
    restrictAssignment h₁ (restrictAssignment h₂ σ) =
      restrictAssignment (h₁.trans h₂) σ :=
  rfl

/-- Merge an assignment on `S` and an assignment on `T \ S` into an assignment on `T` when
`S ⊆ T`. -/
@[expose]
def mergeAssignment [DecidableEq ι] {dim : ι → ℕ} {S T : Finset ι}
    (σ : IndexAssignment dim S) (τ : IndexAssignment dim (T \ S)) :
    IndexAssignment dim T :=
  fun a ↦
    if ha : a.1 ∈ S then
      σ ⟨a.1, ha⟩
    else
      τ ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, ha⟩⟩

/-- Value of a merged assignment at an index belonging to `S`. -/
@[simp]
theorem mergeAssignment_apply_of_mem [DecidableEq ι] {dim : ι → ℕ} {S T : Finset ι}
    (σ : IndexAssignment dim S) (τ : IndexAssignment dim (T \ S)) {a : T} (ha : a.1 ∈ S) :
    mergeAssignment σ τ a = σ ⟨a.1, ha⟩ := by
  simp [mergeAssignment, ha]

/-- Value of a merged assignment at an index outside `S`. -/
@[simp]
theorem mergeAssignment_apply_of_notMem [DecidableEq ι] {dim : ι → ℕ} {S T : Finset ι}
    (σ : IndexAssignment dim S) (τ : IndexAssignment dim (T \ S)) {a : T} (ha : a.1 ∉ S) :
    mergeAssignment σ τ a = τ ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, ha⟩⟩ := by
  simp [mergeAssignment, ha]

/-- Restricting a merged assignment back to `S` recovers the first component. -/
@[simp]
theorem restrictAssignment_merge_left [DecidableEq ι] {dim : ι → ℕ} {S T : Finset ι} (h : S ⊆ T)
    (σ : IndexAssignment dim S) (τ : IndexAssignment dim (T \ S)) :
    restrictAssignment h (mergeAssignment σ τ) = σ := by
  funext ⟨a, ha⟩
  simp [restrictAssignment, mergeAssignment, ha]

/-- Restricting a merged assignment to `T \ S` recovers the second component. -/
@[simp]
theorem restrictAssignment_merge_right [DecidableEq ι] {dim : ι → ℕ} {S T : Finset ι}
    (σ : IndexAssignment dim S) (τ : IndexAssignment dim (T \ S)) :
    restrictAssignment Finset.sdiff_subset (mergeAssignment σ τ) = τ := by
  funext ⟨a, ha⟩
  have hnot : a ∉ S := (Finset.mem_sdiff.mp ha).2
  simp [restrictAssignment, mergeAssignment, hnot]

/-- Merging the restrictions of `σ` to `S` and `T \ S` recovers `σ`. -/
@[simp]
theorem mergeAssignment_restrict [DecidableEq ι] {dim : ι → ℕ} {S T : Finset ι} (h : S ⊆ T)
    (σ : IndexAssignment dim T) :
    mergeAssignment (restrictAssignment h σ) (restrictAssignment Finset.sdiff_subset σ) = σ := by
  funext ⟨a, ha⟩
  by_cases hmem : a ∈ S <;> simp [mergeAssignment, restrictAssignment, hmem]

/-- Canonical equivalence splitting index assignments on `T` into assignments on `S` and on
`T \ S` whenever `S ⊆ T`. -/
def splitAssignmentEquiv [DecidableEq ι] (dim : ι → ℕ) {S T : Finset ι} (h : S ⊆ T) :
    IndexAssignment dim T ≃ IndexAssignment dim S × IndexAssignment dim (T \ S) where
  toFun σ := (restrictAssignment h σ, restrictAssignment Finset.sdiff_subset σ)
  invFun p := mergeAssignment p.1 p.2
  left_inv σ := mergeAssignment_restrict h σ
  right_inv p := Prod.ext (restrictAssignment_merge_left h p.1 p.2)
    (restrictAssignment_merge_right p.1 p.2)

/-- Forward action of `splitAssignmentEquiv`. -/
@[simp]
theorem splitAssignmentEquiv_apply [DecidableEq ι] (dim : ι → ℕ) {S T : Finset ι} (h : S ⊆ T)
    (σ : IndexAssignment dim T) :
    splitAssignmentEquiv dim h σ =
      (restrictAssignment h σ, restrictAssignment Finset.sdiff_subset σ) := by
  rfl

/-- Inverse action of `splitAssignmentEquiv`. -/
@[simp]
theorem splitAssignmentEquiv_symm_apply [DecidableEq ι] (dim : ι → ℕ) {S T : Finset ι} (h : S ⊆ T)
    (p : IndexAssignment dim S × IndexAssignment dim (T \ S)) :
    (splitAssignmentEquiv dim h).symm p = mergeAssignment p.1 p.2 := by
  rfl

/-- Canonical transfer of index assignments along an equality of index sets. -/
@[expose]
def castAssignment {dim : ι → ℕ} {S T : Finset ι} (h : S = T) (σ : IndexAssignment dim S) :
    IndexAssignment dim T :=
  restrictAssignment (le_of_eq h.symm) σ

/-- Pointwise evaluation of a cast index assignment. -/
theorem castAssignment_apply {dim : ι → ℕ} {S T : Finset ι} (h : S = T)
    (σ : IndexAssignment dim S) (a : T) :
    castAssignment h σ a = σ ⟨a.1, (le_of_eq h.symm) a.2⟩ := by
  rfl

/-- Casting along `rfl` is the identity. -/
@[simp]
theorem castAssignment_rfl {dim : ι → ℕ} {S : Finset ι} (σ : IndexAssignment dim S) :
    castAssignment rfl σ = σ :=
  rfl

/-- Canonical equivalence between index assignments on equal index sets. -/
def castAssignmentEquiv (dim : ι → ℕ) {S T : Finset ι} (h : S = T) :
    IndexAssignment dim S ≃ IndexAssignment dim T where
  toFun := castAssignment h
  invFun := castAssignment h.symm
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward action of `castAssignmentEquiv`. -/
@[simp]
theorem castAssignmentEquiv_apply (dim : ι → ℕ) {S T : Finset ι} (h : S = T)
    (σ : IndexAssignment dim S) :
    castAssignmentEquiv dim h σ = castAssignment h σ := by
  rfl

/-- Inverse action of `castAssignmentEquiv`. -/
@[simp]
theorem castAssignmentEquiv_symm_apply (dim : ι → ℕ) {S T : Finset ι} (h : S = T)
    (σ : IndexAssignment dim T) :
    (castAssignmentEquiv dim h).symm σ = castAssignment h.symm σ := by
  rfl

end Tensors

/-! ### Pairwise Contraction and Einsum Hypernetworks (Sections 2.2–2.4) -/

/-- Symbolic specification of an Einsum tensor hypernetwork: a list of input tensor index sets,
the target output index set, and the range (dimension) of each index
(Sections 2.2–2.4, `main.tex:118-160`). -/
@[ext]
structure ContractionNetwork (ι : Type*) where
  /-- The list of index sets of the tensors in the network. -/
  tensors : List (Finset ι)
  /-- The output index set specified after the arrow in modern Einsum notation. -/
  output : Finset ι
  /-- The range size of each index. -/
  dim : ι → ℕ

section Contraction

variable {ι : Type*} [DecidableEq ι] {R : Type*} [CommSemiring R]

/-- Pairwise contraction of two tensors `A` (on `S₁`) and `B` (on `S₂`) into output index set
`S_out ⊆ S₁ ∪ S₂`, summing over all contracted indices in `(S₁ ∪ S₂) \ S_out`
(Sections 2.2 and 2.4, `main.tex:118-160`). -/
def contractPair {dim : ι → ℕ} {S₁ S₂ S_out : Finset ι}
    (_h : S_out ⊆ S₁ ∪ S₂) (A : Tensor dim R S₁) (B : Tensor dim R S₂) :
    Tensor dim R S_out :=
  fun σ ↦
    ∑ τ : IndexAssignment dim ((S₁ ∪ S₂) \ S_out),
      A (restrictAssignment Finset.subset_union_left (mergeAssignment σ τ)) *
        B (restrictAssignment Finset.subset_union_right (mergeAssignment σ τ))

/-- Entry formula for `contractPair`. -/
theorem contractPair_apply {dim : ι → ℕ} {S₁ S₂ S_out : Finset ι}
    (h : S_out ⊆ S₁ ∪ S₂) (A : Tensor dim R S₁) (B : Tensor dim R S₂)
    (σ : IndexAssignment dim S_out) :
    contractPair h A B σ =
      ∑ τ : IndexAssignment dim ((S₁ ∪ S₂) \ S_out),
        A (restrictAssignment Finset.subset_union_left (mergeAssignment σ τ)) *
          B (restrictAssignment Finset.subset_union_right (mergeAssignment σ τ)) := by
  rfl

namespace ContractionNetwork

/-- The union of all index sets appearing in the input tensors of a `ContractionNetwork`. -/
@[expose]
def allIndices (net : ContractionNetwork ι) : Finset ι :=
  net.tensors.foldr (· ∪ ·) ∅

/-- Membership in `allIndices` holds iff the index belongs to some input tensor. -/
theorem mem_allIndices_iff (net : ContractionNetwork ι) {a : ι} :
    a ∈ net.allIndices ↔ ∃ k : Fin net.tensors.length, a ∈ net.tensors[k] := by
  rcases net with ⟨ts, out, dim⟩
  unfold allIndices
  dsimp only
  induction ts with
  | nil => simp
  | cons S ts ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih]
    constructor
    · rintro (h | ⟨k, hk⟩)
      · exact ⟨⟨0, Nat.zero_lt_succ _⟩, h⟩
      · exact ⟨k.succ, hk⟩
    · rintro ⟨k, hk⟩
      cases k using Fin.cases with
      | zero => exact Or.inl hk
      | succ j => exact Or.inr ⟨j, hk⟩

/-- Every input tensor's index set is a subset of `allIndices`. -/
theorem tensor_subset_allIndices (net : ContractionNetwork ι) (k : Fin net.tensors.length) :
    net.tensors[k] ⊆ net.allIndices :=
  fun _ ha ↦ (net.mem_allIndices_iff).mpr ⟨k, ha⟩

/-- A single-tensor network has `allIndices` equal to its unique tensor's index set. -/
theorem allIndices_eq_getElem_zero (net : ContractionNetwork ι)
    (h1 : net.tensors.length = 1) :
    net.allIndices = net.tensors[0]'(by omega) := by
  rcases net with ⟨ts, out, dim⟩
  cases ts with
  | nil => simp at h1
  | cons S rest =>
    cases rest with
    | nil => simp [ContractionNetwork.allIndices]
    | cons _ _ => simp at h1

/-- The set of contracted (summed-over) indices of a network: those appearing in the input
tensors but not in the output index set (`main.tex:133`). -/
@[expose]
def contractedIndices (net : ContractionNetwork ι) : Finset ι :=
  net.allIndices \ net.output

/-- Representation of a tensor hypernetwork as an edge-indexed `MultiHypergraph` whose vertices
are the tensors `Fin net.tensors.length` and whose hyperedges are the active indices
(Section 2.3, `main.tex:137-147`). -/
def toMultiHypergraph (net : ContractionNetwork ι) :
    MultiHypergraph (Fin net.tensors.length) ι where
  verts := Finset.univ
  edges := net.allIndices
  inc a := if a ∈ net.allIndices then Finset.univ.filter (fun k ↦ a ∈ net.tensors[k]) else ∅
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem _ ha := by simp [ha]

/-- Incidence set of an active index in `toMultiHypergraph`. -/
theorem toMultiHypergraph_inc_of_mem (net : ContractionNetwork ι) {a : ι}
    (ha : a ∈ net.allIndices) :
    net.toMultiHypergraph.inc a = Finset.univ.filter (fun k ↦ a ∈ net.tensors[k]) := by
  simp [toMultiHypergraph, ha]

/-- Membership in an incidence set of `toMultiHypergraph`. -/
@[simp]
theorem mem_toMultiHypergraph_inc_iff (net : ContractionNetwork ι) (a : ι)
    (k : Fin net.tensors.length) :
    k ∈ net.toMultiHypergraph.inc a ↔ a ∈ net.tensors[k] := by
  by_cases ha : a ∈ net.allIndices
  · rw [net.toMultiHypergraph_inc_of_mem ha]
    simp
  · have hnot : a ∉ net.tensors[k] := fun hk ↦ ha (net.tensor_subset_allIndices k hk)
    rw [net.toMultiHypergraph.inc_eq_empty_of_notMem ha]
    simp only [Finset.notMem_empty, false_iff]
    exact hnot

/-- An index forms a hyperedge when three or more tensors share it
(Section 2.3, `main.tex:140`). -/
def IsHyperedge (net : ContractionNetwork ι) (a : ι) : Prop :=
  3 ≤ (net.toMultiHypergraph.inc a).card

/-- Characterization of `IsHyperedge`. -/
theorem isHyperedge_iff (net : ContractionNetwork ι) (a : ι) :
    net.IsHyperedge a ↔ 3 ≤ (net.toMultiHypergraph.inc a).card := by
  rfl

/-- A network is a tensor hypernetwork when at least one index is a hyperedge
(Section 2.3, `main.tex:139-140`). -/
def IsHypernetwork (net : ContractionNetwork ι) : Prop :=
  ∃ a, net.IsHyperedge a

/-- Characterization of `IsHypernetwork`. -/
theorem isHypernetwork_iff (net : ContractionNetwork ι) :
    net.IsHypernetwork ↔ ∃ a, net.IsHyperedge a := by
  rfl

/-- The degree of a tensor vertex in `toMultiHypergraph` equals its rank `tensorRank`. -/
theorem toMultiHypergraph_degree_eq_tensorRank (net : ContractionNetwork ι)
    (k : Fin net.tensors.length) :
    net.toMultiHypergraph.degree k = tensorRank (net.tensors[k]) := by
  rw [MultiHypergraph.degree_def, tensorRank]
  congr 1
  ext a
  simp only [MultiHypergraph.mem_incEdges_iff, mem_toMultiHypergraph_inc_iff]
  constructor
  · exact And.right
  · intro ha
    exact ⟨net.tensor_subset_allIndices k ha, ha⟩

/-- Flag handshaking identity for tensor hypernetworks: the sum of all tensor ranks equals the
sum of index-incidence cardinalities across all active indices. -/
theorem sum_tensorRank_eq_sum_indexIncidence (net : ContractionNetwork ι) :
    ∑ k : Fin net.tensors.length, tensorRank (net.tensors[k]) =
      ∑ a ∈ net.allIndices, (net.toMultiHypergraph.inc a).card := by
  have h := net.toMultiHypergraph.sum_degree_eq_sum_card_inc
  simp only [toMultiHypergraph_degree_eq_tensorRank] at h
  exact h

/-- A network is closed when every target output index appears in at least one input tensor. -/
def IsClosed (net : ContractionNetwork ι) : Prop :=
  net.output ⊆ net.allIndices

/-- Characterization of `IsClosed`. -/
theorem isClosed_iff (net : ContractionNetwork ι) :
    net.IsClosed ↔ net.output ⊆ net.allIndices := by
  rfl

/-- Concrete tensor values populating each input tensor slot of a `ContractionNetwork`. -/
abbrev TensorValues (net : ContractionNetwork ι) (R : Type*) : Type _ :=
  (k : Fin net.tensors.length) → Tensor net.dim R (net.tensors[k])

/-- Exact Einstein summation semantics of a closed tensor hypernetwork: for each output index
assignment `σ`, sum the product of all input tensor entries over all assignments to the
contracted indices `net.allIndices \ net.output` (Sections 2.2 and 2.4, `main.tex:123, 152`). -/
def evalEinsum (net : ContractionNetwork ι) (_hclosed : net.IsClosed)
    (vals : net.TensorValues R) : Tensor net.dim R net.output :=
  fun σ ↦
    ∑ τ : IndexAssignment net.dim (net.allIndices \ net.output),
      ∏ k : Fin net.tensors.length,
        vals k (restrictAssignment (net.tensor_subset_allIndices k) (mergeAssignment σ τ))

/-- Entrywise expansion of `evalEinsum`. -/
theorem evalEinsum_apply (net : ContractionNetwork ι) (hclosed : net.IsClosed)
    (vals : net.TensorValues R) (σ : IndexAssignment net.dim net.output) :
    evalEinsum net hclosed vals σ =
      ∑ τ : IndexAssignment net.dim (net.allIndices \ net.output),
        ∏ k : Fin net.tensors.length,
          vals k (restrictAssignment (net.tensor_subset_allIndices k) (mergeAssignment σ τ)) := by
  rfl

end ContractionNetwork

end Contraction

/-! ### Pairwise Contraction Steps, Paths, Trees, and Cost Metrics (Sections 2.4 & 4) -/

section PathsAndTrees

variable {ι : Type*} [DecidableEq ι]

/-- Remove elements at positions `p` and `q` (with `p < q`) from a list, preserving the relative
order of the remaining elements. -/
@[expose]
def removeTwo {α : Type*} (l : List α) (p q : ℕ) : List α :=
  (l.eraseIdx q).eraseIdx p

/-- Length of `removeTwo l p q` when `p < q < l.length`. -/
@[simp]
theorem length_removeTwo {α : Type*} (l : List α) {p q : ℕ} (hpq : p < q) (hq : q < l.length) :
    (removeTwo l p q).length = l.length - 2 := by
  unfold removeTwo
  have h1 : (l.eraseIdx q).length = l.length - 1 := List.length_eraseIdx_of_lt hq
  have hp : p < (l.eraseIdx q).length := by omega
  rw [List.length_eraseIdx_of_lt hp, h1]
  omega

/-- Membership in `removeTwo l p q` for `p < q < l.length` corresponds to indices other than
`p` and `q`. -/
theorem mem_removeTwo_iff {α : Type*} (l : List α) {p q : ℕ} (hpq : p < q) (hq : q < l.length)
    (x : α) :
    x ∈ removeTwo l p q ↔ ∃ k : Fin l.length, k.1 ≠ p ∧ k.1 ≠ q ∧ l[k] = x := by
  have hlen1 : (l.eraseIdx q).length = l.length - 1 := List.length_eraseIdx_of_lt hq
  have hp1 : p < (l.eraseIdx q).length := by omega
  have hlen2 : ((l.eraseIdx q).eraseIdx p).length = l.length - 2 := by
    rw [List.length_eraseIdx_of_lt hp1, hlen1]; omega
  unfold removeTwo
  constructor
  · intro hx
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨i, hi, rfl⟩
    rw [List.getElem_eraseIdx]
    split_ifs with hip
    · rw [List.getElem_eraseIdx]
      split_ifs with hiq
      · exact ⟨⟨i, by omega⟩, by dsimp; omega, by dsimp; omega, rfl⟩
      · omega
    · rw [List.getElem_eraseIdx]
      split_ifs with hi1q
      · exact ⟨⟨i + 1, by omega⟩, by dsimp; omega, by dsimp; omega, rfl⟩
      · exact ⟨⟨i + 2, by omega⟩, by dsimp; omega, by dsimp; omega, rfl⟩
  · rintro ⟨⟨k, hk⟩, hkp, hkq, rfl⟩
    dsimp only at hkp hkq
    rw [List.mem_iff_getElem]
    by_cases h1 : k < p
    · refine ⟨k, by omega, ?_⟩
      rw [List.getElem_eraseIdx]
      split_ifs
      rw [List.getElem_eraseIdx]
      split_ifs <;> first | rfl | omega
    · by_cases h2 : k < q
      · refine ⟨k - 1, by omega, ?_⟩
        rw [List.getElem_eraseIdx]
        split_ifs
        · omega
        · rw [List.getElem_eraseIdx]
          split_ifs
          · congr 1; dsimp; omega
          · omega
      · refine ⟨k - 2, by omega, ?_⟩
        rw [List.getElem_eraseIdx]
        split_ifs
        · omega
        · rw [List.getElem_eraseIdx]
          split_ifs
          · omega
          · congr 1; dsimp; omega

/-- The union of index sets of the remaining tensors after removing positions `p` and `q`. -/
@[expose]
def remainingIndices (tensors : List (Finset ι)) (p q : ℕ) : Finset ι :=
  (removeTwo tensors p q).foldr (· ∪ ·) ∅

/-- Membership in `remainingIndices` holds iff the index belongs to some input tensor other than
positions `p` and `q`. -/
theorem mem_remainingIndices_iff (tensors : List (Finset ι)) {p q : ℕ}
    (hpq : p < q) (hq : q < tensors.length) {a : ι} :
    a ∈ remainingIndices tensors p q ↔
      ∃ k : Fin tensors.length, k.1 ≠ p ∧ k.1 ≠ q ∧ a ∈ tensors[k] := by
  unfold remainingIndices
  have hfold : ∀ (l : List (Finset ι)), a ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ S ∈ l, a ∈ S := by
    intro l
    induction l with
    | nil => simp
    | cons S ts ih => simp [ih]
  rw [hfold]
  constructor
  · rintro ⟨S, hS, ha⟩
    rcases (mem_removeTwo_iff tensors hpq hq S).mp hS with ⟨k, hkp, hkq, rfl⟩
    exact ⟨k, hkp, hkq, ha⟩
  · rintro ⟨k, hkp, hkq, ha⟩
    exact ⟨tensors[k], (mem_removeTwo_iff tensors hpq hq _).mpr ⟨k, hkp, hkq, rfl⟩, ha⟩

/-- Output index set produced by contracting the tensors at positions `p < q` in a list of tensor
index sets with final target output `output`: all indices in `S_p ∪ S_q` still needed either by
`output` or by any remaining tensor (`main.tex:133, 156-160`). -/
@[expose]
def stepOutputIndices (tensors : List (Finset ι)) (output : Finset ι)
    (p q : ℕ) (hp : p < tensors.length) (hq : q < tensors.length) : Finset ι :=
  (tensors[p] ∪ tensors[q]) ∩ (output ∪ remainingIndices tensors p q)

/-- The output index set of a contraction step is always a subset of `S_p ∪ S_q`. -/
theorem stepOutputIndices_subset_union (tensors : List (Finset ι)) (output : Finset ι)
    (p q : ℕ) (hp : p < tensors.length) (hq : q < tensors.length) :
    stepOutputIndices tensors output p q hp hq ⊆ tensors[p] ∪ tensors[q] :=
  Finset.inter_subset_left

/-- Update a `ContractionNetwork` by contracting the pair `(p, q)` (`p < q < tensors.length`),
removing positions `p` and `q` and appending the contracted result tensor at the end of the
tensor list. -/
@[expose]
def ContractionNetwork.step (net : ContractionNetwork ι) (p q : ℕ)
    (hp : p < net.tensors.length) (hq : q < net.tensors.length) : ContractionNetwork ι where
  tensors := removeTwo net.tensors p q ++ [stepOutputIndices net.tensors net.output p q hp hq]
  output := net.output
  dim := net.dim

/-- Tensor list produced by one contraction step. -/
theorem ContractionNetwork.step_tensors (net : ContractionNetwork ι) (p q : ℕ)
    (hp : p < net.tensors.length) (hq : q < net.tensors.length) :
    (net.step p q hp hq).tensors =
      removeTwo net.tensors p q ++ [stepOutputIndices net.tensors net.output p q hp hq] := by
  rfl

/-- Target output index set is preserved by one contraction step. -/
@[simp]
theorem ContractionNetwork.step_output (net : ContractionNetwork ι) (p q : ℕ)
    (hp : p < net.tensors.length) (hq : q < net.tensors.length) :
    (net.step p q hp hq).output = net.output := by
  rfl

/-- Index dimensions are preserved by one contraction step. -/
@[simp]
theorem ContractionNetwork.step_dim (net : ContractionNetwork ι) (p q : ℕ)
    (hp : p < net.tensors.length) (hq : q < net.tensors.length) :
    (net.step p q hp hq).dim = net.dim := by
  rfl

/-- One contraction step reduces the number of tensors by `1`. -/
@[simp]
theorem ContractionNetwork.length_step (net : ContractionNetwork ι) {p q : ℕ}
    (hpq : p < q) (hq : q < net.tensors.length) :
    (net.step p q (Nat.lt_trans hpq hq) hq).tensors.length = net.tensors.length - 1 := by
  simp only [ContractionNetwork.step, List.length_append, List.length_singleton,
    length_removeTwo net.tensors hpq hq]
  omega

/-- The union of all indices after one contraction step is a subset of the original union. -/
theorem ContractionNetwork.allIndices_step_subset (net : ContractionNetwork ι) {p q : ℕ}
    (hpq : p < q) (hq : q < net.tensors.length) :
    (net.step p q (Nat.lt_trans hpq hq) hq).allIndices ⊆ net.allIndices := by
  intro a ha
  rw [ContractionNetwork.mem_allIndices_iff] at ha
  rcases ha with ⟨k, hk⟩
  have hmem : (net.step p q (Nat.lt_trans hpq hq) hq).tensors[k] ∈
      removeTwo net.tensors p q ++
        [stepOutputIndices net.tensors net.output p q (Nat.lt_trans hpq hq) hq] :=
    List.getElem_mem k.2
  rw [List.mem_append, List.mem_singleton] at hmem
  rcases hmem with hrem | hnew
  · rw [mem_removeTwo_iff net.tensors hpq hq] at hrem
    rcases hrem with ⟨j, _, _, hj⟩
    rw [← hj] at hk
    exact net.tensor_subset_allIndices j hk
  · rw [hnew] at hk
    have hu := stepOutputIndices_subset_union net.tensors net.output p q
      (Nat.lt_trans hpq hq) hq hk
    rw [Finset.mem_union] at hu
    rcases hu with h1 | h2
    · exact net.tensor_subset_allIndices ⟨p, Nat.lt_trans hpq hq⟩ h1
    · exact net.tensor_subset_allIndices ⟨q, hq⟩ h2

/-- One contraction step preserves closedness (`output ⊆ allIndices`). -/
theorem ContractionNetwork.isClosed_step (net : ContractionNetwork ι) {p q : ℕ}
    (hpq : p < q) (hq : q < net.tensors.length) (hclosed : net.IsClosed) :
    (net.step p q (Nat.lt_trans hpq hq) hq).IsClosed := by
  intro a ha
  have hall : a ∈ net.allIndices := hclosed ha
  rw [ContractionNetwork.mem_allIndices_iff] at hall
  rcases hall with ⟨k, hk⟩
  have hnew_idx :
      stepOutputIndices net.tensors net.output p q (Nat.lt_trans hpq hq) hq ∈
        (net.step p q (Nat.lt_trans hpq hq) hq).tensors := by
    simp [ContractionNetwork.step]
  by_cases hkp : k.1 = p
  · subst hkp
    have hmem : a ∈ stepOutputIndices net.tensors net.output k.1 q (Nat.lt_trans hpq hq) hq :=
      Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hk, Finset.mem_union_left _ ha⟩
    rcases List.mem_iff_getElem.mp hnew_idx with ⟨idx, hidx, heq⟩
    rw [ContractionNetwork.mem_allIndices_iff]
    exact ⟨⟨idx, hidx⟩, heq ▸ hmem⟩
  · by_cases hkq : k.1 = q
    · subst hkq
      have hmem : a ∈ stepOutputIndices net.tensors net.output p k.1 (Nat.lt_trans hpq hq) hq :=
        Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hk, Finset.mem_union_left _ ha⟩
      rcases List.mem_iff_getElem.mp hnew_idx with ⟨idx, hidx, heq⟩
      rw [ContractionNetwork.mem_allIndices_iff]
      exact ⟨⟨idx, hidx⟩, heq ▸ hmem⟩
    · have hrem : net.tensors[k] ∈ removeTwo net.tensors p q :=
        (mem_removeTwo_iff net.tensors hpq hq _).mpr ⟨k, hkp, hkq, rfl⟩
      have hmem : net.tensors[k] ∈ (net.step p q (Nat.lt_trans hpq hq) hq).tensors :=
        List.mem_append_left _ hrem
      rcases List.mem_iff_getElem.mp hmem with ⟨idx, hidx, heq⟩
      rw [ContractionNetwork.mem_allIndices_iff]
      exact ⟨⟨idx, hidx⟩, heq ▸ hk⟩

/-- Pairwise FLOP count for contracting tensors on `S₁` and `S₂` into `S_out ⊆ S₁ ∪ S₂`,
matching `opt_einsum` and Section 4.2 (`main.tex:273`): `tensorSize dim (S₁ ∪ S₂)` when no index
is summed out (Hadamard/outer/broadcast product) and `2 * tensorSize dim (S₁ ∪ S₂)` when at least
one index is contracted (multiply-add per inner term). -/
@[expose]
def pairFlops (dim : ι → ℕ) (S₁ S₂ S_out : Finset ι) : ℕ :=
  if S_out = S₁ ∪ S₂ then tensorSize dim (S₁ ∪ S₂) else 2 * tensorSize dim (S₁ ∪ S₂)

/-- `pairFlops` is symmetric in the two input index sets. -/
theorem pairFlops_comm (dim : ι → ℕ) (S₁ S₂ S_out : Finset ι) :
    pairFlops dim S₁ S₂ S_out = pairFlops dim S₂ S₁ S_out := by
  simp only [pairFlops, Finset.union_comm]

/-- Pairwise FLOPs when no index is summed out (`S_out = S₁ ∪ S₂`). -/
theorem pairFlops_of_eq (dim : ι → ℕ) {S₁ S₂ S_out : Finset ι} (h : S_out = S₁ ∪ S₂) :
    pairFlops dim S₁ S₂ S_out = tensorSize dim (S₁ ∪ S₂) := by
  simp [pairFlops, h]

/-- Pairwise FLOPs when at least one index is contracted (`S_out ≠ S₁ ∪ S₂`). -/
theorem pairFlops_of_ne (dim : ι → ℕ) {S₁ S₂ S_out : Finset ι} (h : S_out ≠ S₁ ∪ S₂) :
    pairFlops dim S₁ S₂ S_out = 2 * tensorSize dim (S₁ ∪ S₂) := by
  simp [pairFlops, h]

/-- A list of index pairs `(p, q)` is a valid contraction path for `n` tensors when it reduces
`n ≥ 1` tensors down to `1` tensor by `n - 1` pairwise contractions with `p < q < currentLen`. -/
@[expose]
def IsValidPath : ℕ → List (ℕ × ℕ) → Prop
  | 0, _ => False
  | 1, [] => True
  | 1, _ :: _ => False
  | _ + 2, [] => False
  | n + 2, (p, q) :: rest => p < q ∧ q < n + 2 ∧ IsValidPath (n + 1) rest

/-- The empty contraction path is valid for a single-tensor network. -/
@[simp]
theorem isValidPath_one_nil : IsValidPath 1 [] :=
  trivial

/-- Recursive step characterization of `IsValidPath (n + 2) ((p, q) :: rest)`. -/
theorem isValidPath_cons_iff {n p q : ℕ} {rest : List (ℕ × ℕ)} :
    IsValidPath (n + 2) ((p, q) :: rest) ↔ p < q ∧ q < n + 2 ∧ IsValidPath (n + 1) rest :=
  Iff.rfl

/-- Every valid contraction path for `n` tensors has length `n - 1` (and requires `1 ≤ n`). -/
theorem IsValidPath.length_eq : ∀ {n : ℕ} {path : List (ℕ × ℕ)},
    IsValidPath n path → path.length = n - 1
  | 0, _, h => False.elim h
  | 1, [], _ => rfl
  | 1, _ :: _, h => False.elim h
  | _ + 2, [], h => False.elim h
  | n + 2, (_, _) :: rest, ⟨_, _, hrest⟩ => by
    simp only [List.length_cons, hrest.length_eq]
    omega

/-- A valid contraction path requires at least one tensor. -/
theorem IsValidPath.one_le : ∀ {n : ℕ} {path : List (ℕ × ℕ)},
    IsValidPath n path → 1 ≤ n
  | 0, _, h => False.elim h
  | _ + 1, _, _ => Nat.succ_le_succ (Nat.zero_le _)

/-- Total FLOP count of executing a contraction path on a `ContractionNetwork`. -/
@[expose]
def pathFlops (net : ContractionNetwork ι) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (p, q) :: rest =>
    if h : p < q ∧ q < net.tensors.length then
      let hp : p < net.tensors.length := Nat.lt_trans h.1 h.2
      let S_out := stepOutputIndices net.tensors net.output p q hp h.2
      pairFlops net.dim net.tensors[p] net.tensors[q] S_out +
        pathFlops (net.step p q hp h.2) rest
    else 0

/-- The empty contraction path incurs `0` FLOPs. -/
@[simp]
theorem pathFlops_nil (net : ContractionNetwork ι) : pathFlops net [] = 0 := by
  rfl

/-- Recursive step formula for `pathFlops` along a valid contraction pair `(p, q)`. -/
theorem pathFlops_cons_of_valid (net : ContractionNetwork ι) {p q : ℕ}
    (hpq : p < q) (hq : q < net.tensors.length) (rest : List (ℕ × ℕ)) :
    pathFlops net ((p, q) :: rest) =
      pairFlops net.dim net.tensors[p] net.tensors[q]
        (stepOutputIndices net.tensors net.output p q (Nat.lt_trans hpq hq) hq) +
        pathFlops (net.step p q (Nat.lt_trans hpq hq) hq) rest := by
  simp only [pathFlops, hpq, hq, and_self, ↓reduceDIte]

/-- Peak intermediate tensor size produced along a contraction path on a `ContractionNetwork`
(Section 4.2, `main.tex:222`). -/
@[expose]
def pathMaxSize (net : ContractionNetwork ι) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (p, q) :: rest =>
    if h : p < q ∧ q < net.tensors.length then
      let hp : p < net.tensors.length := Nat.lt_trans h.1 h.2
      let S_out := stepOutputIndices net.tensors net.output p q hp h.2
      max (tensorSize net.dim S_out) (pathMaxSize (net.step p q hp h.2) rest)
    else 0

/-- The empty contraction path has peak intermediate size `0`. -/
@[simp]
theorem pathMaxSize_nil (net : ContractionNetwork ι) : pathMaxSize net [] = 0 := by
  rfl

/-- Recursive step formula for `pathMaxSize` along a valid contraction pair `(p, q)`. -/
theorem pathMaxSize_cons_of_valid (net : ContractionNetwork ι) {p q : ℕ}
    (hpq : p < q) (hq : q < net.tensors.length) (rest : List (ℕ × ℕ)) :
    pathMaxSize net ((p, q) :: rest) =
      max (tensorSize net.dim
            (stepOutputIndices net.tensors net.output p q (Nat.lt_trans hpq hq) hq))
        (pathMaxSize (net.step p q (Nat.lt_trans hpq hq) hq) rest) := by
  simp only [pathMaxSize, hpq, hq, and_self, ↓reduceDIte]

/-- The optimization objectives considered in Section 4.2 (`main.tex:222`): minimizing total FLOPs
or minimizing the largest intermediate tensor size. -/
inductive PathObjective
  | flops
  | maxIntermediateSize
  deriving DecidableEq, Repr

/-- Evaluate a `PathObjective` on a network and contraction path. -/
@[expose]
def PathObjective.eval (obj : PathObjective) (net : ContractionNetwork ι)
    (path : List (ℕ × ℕ)) : ℕ :=
  match obj with
  | .flops => pathFlops net path
  | .maxIntermediateSize => pathMaxSize net path

/-- Evaluating `.flops` computes `pathFlops`. -/
@[simp]
theorem PathObjective.eval_flops (net : ContractionNetwork ι) (path : List (ℕ × ℕ)) :
    PathObjective.flops.eval net path = pathFlops net path := by
  rfl

/-- Evaluating `.maxIntermediateSize` computes `pathMaxSize`. -/
@[simp]
theorem PathObjective.eval_maxIntermediateSize (net : ContractionNetwork ι)
    (path : List (ℕ × ℕ)) :
    PathObjective.maxIntermediateSize.eval net path = pathMaxSize net path := by
  rfl

/-- Full binary contraction tree whose leaves carry input tensor identifiers
(Figure 3, `main.tex:233-247`). -/
inductive ContractionTree (α : Type*)
  | leaf (val : α) : ContractionTree α
  | node (left right : ContractionTree α) : ContractionTree α
  deriving DecidableEq, Repr

namespace ContractionTree

/-- Left-to-right list of leaf labels of a `ContractionTree`. -/
@[expose]
def leaves {α : Type*} : ContractionTree α → List α
  | .leaf a => [a]
  | .node l r => l.leaves ++ r.leaves

/-- Every `ContractionTree` has at least one leaf. -/
theorem zero_lt_leaves_length {α : Type*} : ∀ t : ContractionTree α, 0 < t.leaves.length
  | .leaf _ => Nat.zero_lt_one
  | .node l _ => by
    simp only [leaves, List.length_append]
    have := zero_lt_leaves_length l
    omega

/-- Height of a binary contraction tree (`0` for a single leaf). -/
@[expose]
def height {α : Type*} : ContractionTree α → ℕ
  | .leaf _ => 0
  | .node l r => 1 + max l.height r.height

/-- Whether a `ContractionTree` is a single leaf. -/
@[expose]
def isLeaf {α : Type*} : ContractionTree α → Bool
  | .leaf _ => true
  | .node _ _ => false

/-- A contraction tree is height-balanced when every internal node has children whose heights
differ by at most `1` (Figure 3 left, `main.tex:233-247`). -/
@[expose]
def IsBalanced {α : Type*} : ContractionTree α → Prop
  | .leaf _ => True
  | .node l r =>
    l.IsBalanced ∧ r.IsBalanced ∧ l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1

/-- Decidability of `ContractionTree.IsBalanced`. -/
instance instDecidableIsBalanced {α : Type*} : (t : ContractionTree α) → Decidable t.IsBalanced
  | .leaf _ => isTrue trivial
  | .node l r =>
    have := instDecidableIsBalanced l
    have := instDecidableIsBalanced r
    inferInstanceAs (Decidable (l.IsBalanced ∧ r.IsBalanced ∧
      l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1))

/-- A contraction tree is skewed (caterpillar/linear) when every internal node pairs at least one
leaf with the remaining subtree (Figure 3 right, `main.tex:233-247`). -/
@[expose]
def IsSkewed {α : Type*} : ContractionTree α → Prop
  | .leaf _ => True
  | .node l r =>
    (l.isLeaf = true ∨ r.isLeaf = true) ∧ l.IsSkewed ∧ r.IsSkewed

/-- Decidability of `ContractionTree.IsSkewed`. -/
instance instDecidableIsSkewed {α : Type*} : (t : ContractionTree α) → Decidable t.IsSkewed
  | .leaf _ => isTrue trivial
  | .node l r =>
    have := instDecidableIsSkewed l
    have := instDecidableIsSkewed r
    inferInstanceAs (Decidable ((l.isLeaf = true ∨ r.isLeaf = true) ∧ l.IsSkewed ∧ r.IsSkewed))

/-- A skewed binary contraction tree has height equal to `leaves.length - 1`. -/
theorem height_eq_of_isSkewed {α : Type*} {t : ContractionTree α} (hs : t.IsSkewed) :
    t.height = t.leaves.length - 1 := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr =>
    rcases hs with ⟨hlr, hsl, hsr⟩
    have hll := ihl hsl
    have hrr := ihr hsr
    rcases hlr with hl | hr
    · cases l with
      | leaf _ =>
        simp only [height, leaves, List.length_append, List.length_singleton, Nat.zero_max]
        have hpos : 0 < r.leaves.length := r.zero_lt_leaves_length
        omega
      | node _ _ => simp [isLeaf] at hl
    · cases r with
      | leaf _ =>
        simp only [height, leaves, List.length_append, List.length_singleton, Nat.max_zero]
        have hpos : 0 < l.leaves.length := l.zero_lt_leaves_length
        omega
      | node _ _ => simp [isLeaf] at hr

/-- No binary contraction tree with `4` or more leaves is simultaneously balanced and skewed. -/
theorem not_isBalanced_and_isSkewed_of_four_le {α : Type*} {t : ContractionTree α}
    (h4 : 4 ≤ t.leaves.length) (hb : t.IsBalanced) (hs : t.IsSkewed) : False := by
  cases t with
  | leaf _ => simp [leaves] at h4
  | node l r =>
    rcases hb with ⟨_, _, hlr_le, hrl_le⟩
    rcases hs with ⟨hleaf, hsl, hsr⟩
    have hl := height_eq_of_isSkewed hsl
    have hr := height_eq_of_isSkewed hsr
    simp only [leaves, List.length_append] at h4
    rcases hleaf with hll | hrr
    · cases l with
      | leaf _ =>
        simp only [height, leaves, List.length_singleton] at h4 hrl_le
        omega
      | node _ _ => simp [isLeaf] at hll
    · cases r with
      | leaf _ =>
        simp only [height, leaves, List.length_singleton] at h4 hlr_le
        omega
      | node _ _ => simp [isLeaf] at hrr

end ContractionTree

/-- Fold contraction steps over a forest of `ContractionTree`s. -/
@[expose]
def applyStepsToForest {α : Type*} (forest : List (ContractionTree α)) :
    List (ℕ × ℕ) → List (ContractionTree α)
  | [] => forest
  | (p, q) :: rest =>
    if h : p < q ∧ q < forest.length then
      let hp : p < forest.length := Nat.lt_trans h.1 h.2
      let merged := ContractionTree.node forest[p] forest[q]
      applyStepsToForest (removeTwo forest p q ++ [merged]) rest
    else forest

/-- Build the binary contraction tree associated to a contraction path on `n` tensors
(Figure 3, `main.tex:233-247`), returning `none` if the path does not reduce to a single tree. -/
@[expose]
def pathToTree (n : ℕ) (path : List (ℕ × ℕ)) : Option (ContractionTree (Fin n)) :=
  let init := (List.finRange n).map ContractionTree.leaf
  match applyStepsToForest init path with
  | [t] => some t
  | _ => none

/-- Every valid contraction path reduces a forest of matching length to a single tree. -/
theorem applyStepsToForest_length {α : Type*} :
    ∀ {path : List (ℕ × ℕ)} {forest : List (ContractionTree α)},
      IsValidPath forest.length path → (applyStepsToForest forest path).length = 1
  | [], forest, h => by
    cases hf : forest.length with
    | zero => rw [hf] at h; exact False.elim h
    | succ m =>
      cases m with
      | zero => exact hf
      | succ k => rw [hf] at h; exact False.elim h
  | (p, q) :: rest, forest, h => by
    cases hf : forest.length with
    | zero => rw [hf] at h; exact False.elim h
    | succ m =>
      cases m with
      | zero => rw [hf] at h; exact False.elim h
      | succ k =>
        rw [hf] at h
        rcases h with ⟨hpq, hq, hrest⟩
        have hq' : q < forest.length := by omega
        simp only [applyStepsToForest, hpq, hq', and_self, ↓reduceDIte]
        apply applyStepsToForest_length
        have hlen : (removeTwo forest p q ++
            [ContractionTree.node forest[p] forest[q]]).length = k + 1 := by
          simp only [List.length_append, List.length_singleton, length_removeTwo forest hpq hq']
          omega
        rw [hlen]
        exact hrest

/-- Every valid contraction path yields a `some` contraction tree via `pathToTree`. -/
theorem pathToTree_isSome_of_isValidPath {n : ℕ} {path : List (ℕ × ℕ)} (h : IsValidPath n path) :
    (pathToTree n path).isSome := by
  unfold pathToTree
  dsimp only
  set init := (List.finRange n).map ContractionTree.leaf
  have hlen : init.length = n := by simp [init]
  have h1 : (applyStepsToForest init path).length = 1 :=
    applyStepsToForest_length (hlen.symm ▸ h)
  cases hres : applyStepsToForest init path with
  | nil => rw [hres] at h1; simp at h1
  | cons t ts =>
    cases ts with
    | nil => simp
    | cons _ _ => rw [hres] at h1; simp at h1

end PathsAndTrees

end Papers.arxiv_2405_09644
