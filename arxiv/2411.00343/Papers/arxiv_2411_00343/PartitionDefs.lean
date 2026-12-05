module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Distel, Kevin Hendrey, Nikolai Karol,
   David R. Wood, Jung Hon Yip, "Treewidth 2 in the Planar Graph Product Structure Theorem",
   arXiv:2411.00343 (arXiv:2411.00343v3), https://arxiv.org/abs/2411.00343v3, DOI:
   https://doi.org/10.46298/dmtcs.14785. Original paper copyright (c) 2025 Marc Distel, Kevin
   Hendrey, Nikolai Karol, David R. Wood, Jung Hon Yip, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Setoid.Partition
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarProductStructure
public import Papers.arxiv_2411_00343.MatchingApex

/-!
# Graph Partitions, Strong-Product Characterisation, Fans, and Distensions

This module develops the partition-quotient framework, strong-product partition characterisation,
and fan/double-fan/distension constructions for the lower-bound and width-bound arguments in
`arXiv:2411.00343v3`:

1. **Graph partitions and quotient graphs $G / \mathcal{P}$**: vertex part lookup `partOf`,
   quotient graph `partitionQuotient` on non-empty parts, and part-vertex projection `partVertex`.
2. **Tree-partitions, star-partitions, and induced restrictions**: `IsTreePartition` (and its
   equivalence with acyclicity of $G / \mathcal{P}$), `IsStarPartition`, star-partition collapse
   under a universal vertex, and induced partition restrictions `inducePartition`.
3. **Strong-product partition characterisation**: equivalence between containment
   $G \subsetsim H_1 \boxtimes H_2 \boxtimes K_c$ and existence of partitions $\mathcal{P}_1,
   \mathcal{P}_2$ with $G / \mathcal{P}_i \subsetsim H_i$ and pairwise part intersections of
   cardinality at most $c$.
4. **Fans, double-fans, and distensions**: `IsFanWithCenter`, `IsFan`, `fanGraph`,
   `IsDoubleFanWithCenters`, `IsDoubleFan`, explicit edge-distensions `distension` and
   `tDistension` with induced edge double-fans $\widehat{G}_{vw}$, and the intrinsic predicate
   `IsDistension` together with its isomorphism equivalence to `distension`.

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source correspondence

* Section 4 (`main.tex:228-284`):
  - Graph partitions, part lookup, and $G / \mathcal{P}$ (`main.tex:230, 261`): `partOf`,
    `partitionQuotient`, `partVertex`, `inducePartition`.
  - Tree-partitions and star-partitions (`main.tex:230, 270`): `IsTreePartition`,
    `isTreePartition_iff_isAcyclic`, `IsStarPartition`,
    `IsTreePartition.isStarPartition_of_isUniversal`,
    `IsTreePartition.partOf_eq_of_adj_of_notMem_of_isUniversal`,
    `IsTreePartition.partOf_eq_of_preconnected_induce_of_disjoint_of_isUniversal`.
  - `\label{PartitionProduct}` (Observation 1, `main.tex:235-247`):
    `contained_strongProd_completeGraph_iff_exists_partitions`.
  - Fans and double-fans (`main.tex:250`): `IsFanWithCenter`, `IsFan`, `fanGraph`,
    `natCard_fanGraph`, `IsDoubleFanWithCenters`, `IsDoubleFan`.
  - Distensions and $t$-distensions (`main.tex:283`): `distension`, `tDistension`,
    `edgePathSet`, `edgeDoubleFanSet`, `isDoubleFanWithCenters_distension_edgeDoubleFanSet`,
    `IsDistension`, `isDistension_distension`, `isDistension_iff_exists_iso_distension`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_00343

open SimpleGraph

universe u

/-! ### 1. Graph Partitions, `partOf`, and Quotient Graph $G / \mathcal{P}$ -/

/-- The unique part of a partition `PP` of `V` containing a given vertex `v`. -/
noncomputable def partOf {V : Type*} {PP : Set (Set V)} (hPP : Setoid.IsPartition PP)
    (v : V) : Set V :=
  (hPP.2 v).choose

/-- Definitional expansion of `partOf`. -/
theorem partOf_def {V : Type*} {PP : Set (Set V)} (hPP : Setoid.IsPartition PP) (v : V) :
    partOf hPP v = (hPP.2 v).choose := by rfl

/-- The part `partOf hPP v` belongs to `PP`. -/
@[simp]
theorem partOf_mem {V : Type*} {PP : Set (Set V)} (hPP : Setoid.IsPartition PP) (v : V) :
    partOf hPP v ∈ PP :=
  ((hPP.2 v).choose_spec).1.1

/-- Every vertex belongs to its own part `partOf hPP v`. -/
@[simp]
theorem mem_partOf {V : Type*} {PP : Set (Set V)} (hPP : Setoid.IsPartition PP) (v : V) :
    v ∈ partOf hPP v :=
  ((hPP.2 v).choose_spec).1.2

/-- The part `partOf hPP v` containing `v` is nonempty. -/
theorem partOf_nonempty {V : Type*} {PP : Set (Set V)} (hPP : Setoid.IsPartition PP) (v : V) :
    (partOf hPP v).Nonempty :=
  ⟨v, mem_partOf hPP v⟩

/-- Any part `P ∈ PP` containing `v` coincides with `partOf hPP v`. -/
theorem eq_partOf_of_mem {V : Type*} {PP : Set (Set V)} (hPP : Setoid.IsPartition PP)
    {P : Set V} {v : V} (hP : P ∈ PP) (hv : v ∈ P) : P = partOf hPP v :=
  ((hPP.2 v).choose_spec).2 P ⟨hP, hv⟩

/-- Two vertices have the same part in `PP` if and only if one lies in the other's part. -/
theorem partOf_eq_iff_mem {V : Type*} {PP : Set (Set V)} (hPP : Setoid.IsPartition PP)
    {u v : V} : partOf hPP u = partOf hPP v ↔ u ∈ partOf hPP v :=
  ⟨fun h ↦ h ▸ mem_partOf hPP u, fun hu ↦ (eq_partOf_of_mem hPP (partOf_mem hPP v) hu).symm⟩

/-- Distinct parts of a partition `PP` are disjoint. -/
theorem disjoint_of_mem_partition_of_ne {V : Type*} {PP : Set (Set V)}
    (hPP : Setoid.IsPartition PP) {P₁ P₂ : Set V} (h₁ : P₁ ∈ PP) (h₂ : P₂ ∈ PP)
    (hne : P₁ ≠ P₂) : Disjoint P₁ P₂ :=
  hPP.pairwiseDisjoint h₁ h₂ hne

/-- The quotient graph $G / \mathcal{P}$ whose vertices are the nonempty parts in `PP`, with two
distinct parts adjacent if and only if `G` has an edge between them. -/
def partitionQuotient {V : Type*} (G : SimpleGraph V) (PP : Set (Set V)) :
    SimpleGraph {P : Set V // P ∈ PP ∧ P.Nonempty} where
  Adj P₁ P₂ := P₁ ≠ P₂ ∧ ∃ v₁ ∈ P₁.1, ∃ v₂ ∈ P₂.1, G.Adj v₁ v₂
  symm := ⟨fun _ _ ⟨hne, v₁, hv₁, v₂, hv₂, hadj⟩ ↦ ⟨hne.symm, v₂, hv₂, v₁, hv₁, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of adjacency in `partitionQuotient G PP`. -/
theorem partitionQuotient_def {V : Type*} (G : SimpleGraph V) (PP : Set (Set V))
    (P₁ P₂ : {P : Set V // P ∈ PP ∧ P.Nonempty}) :
    (partitionQuotient G PP).Adj P₁ P₂ =
      (P₁ ≠ P₂ ∧ ∃ v₁ ∈ P₁.1, ∃ v₂ ∈ P₂.1, G.Adj v₁ v₂) := by rfl

/-- Adjacency characterization in `partitionQuotient G PP`. -/
@[simp, grind =]
theorem partitionQuotient_adj_iff {V : Type*} {G : SimpleGraph V} {PP : Set (Set V)}
    {P₁ P₂ : {P : Set V // P ∈ PP ∧ P.Nonempty}} :
    (partitionQuotient G PP).Adj P₁ P₂ ↔
      P₁ ≠ P₂ ∧ ∃ v₁ ∈ P₁.1, ∃ v₂ ∈ P₂.1, G.Adj v₁ v₂ := Iff.rfl

/-- The vertex of `partitionQuotient G PP` corresponding to the part of `v` in a partition
`PP`. -/
noncomputable def partVertex {V : Type*} {PP : Set (Set V)} (hPP : Setoid.IsPartition PP)
    (v : V) : {P : Set V // P ∈ PP ∧ P.Nonempty} :=
  ⟨partOf hPP v, partOf_mem hPP v, partOf_nonempty hPP v⟩

/-- Definitional expansion of `partVertex`. -/
theorem partVertex_def {V : Type*} {PP : Set (Set V)} (hPP : Setoid.IsPartition PP) (v : V) :
    partVertex hPP v = ⟨partOf hPP v, partOf_mem hPP v, partOf_nonempty hPP v⟩ := by rfl

/-- Underlying set of `partVertex hPP v`. -/
@[simp, grind =]
theorem partVertex_val {V : Type*} {PP : Set (Set V)} (hPP : Setoid.IsPartition PP) (v : V) :
    (partVertex hPP v).1 = partOf hPP v := by rfl

/-- Two vertices map to equal quotient vertices if and only if their parts coincide. -/
@[simp, grind =]
theorem partVertex_eq_iff {V : Type*} {PP : Set (Set V)} (hPP : Setoid.IsPartition PP)
    {u v : V} : partVertex hPP u = partVertex hPP v ↔ partOf hPP u = partOf hPP v :=
  Subtype.ext_iff

/-- Adjacent vertices in `G` either lie in the same part of `PP` or project to adjacent parts in
`partitionQuotient G PP`. -/
theorem partitionQuotient_adj_or_eq {V : Type*} {G : SimpleGraph V} {PP : Set (Set V)}
    (hPP : Setoid.IsPartition PP) {u v : V} (hadj : G.Adj u v) :
    partOf hPP u = partOf hPP v ∨
      (partitionQuotient G PP).Adj (partVertex hPP u) (partVertex hPP v) := by
  by_cases h : partOf hPP u = partOf hPP v
  · exact Or.inl h
  · exact Or.inr ⟨fun heq ↦ h (Subtype.ext_iff.mp heq), u, mem_partOf hPP u, v, mem_partOf hPP v,
      hadj⟩

/-! ### 2. Tree-Partitions, Star-Partitions, and Induced Restrictions -/

/-- A set of vertex subsets `PP` is a *tree-partition* of `G` if `PP` is a partition of `V` and
`partitionQuotient G PP` is contained in a tree. -/
def IsTreePartition {V : Type u} (G : SimpleGraph V) (PP : Set (Set V)) : Prop :=
  Setoid.IsPartition PP ∧
    ∃ (I : Type u) (T : SimpleGraph I), T.IsTree ∧ (partitionQuotient G PP ⊑ T)

/-- Definitional expansion of `IsTreePartition`. -/
theorem isTreePartition_def {V : Type u} (G : SimpleGraph V) (PP : Set (Set V)) :
    IsTreePartition G PP =
      (Setoid.IsPartition PP ∧
        ∃ (I : Type u) (T : SimpleGraph I), T.IsTree ∧ (partitionQuotient G PP ⊑ T)) := by rfl

/-- Characterization of `IsTreePartition`. -/
@[simp, grind =]
theorem isTreePartition_iff {V : Type u} {G : SimpleGraph V} {PP : Set (Set V)} :
    IsTreePartition G PP ↔
      Setoid.IsPartition PP ∧
        ∃ (I : Type u) (T : SimpleGraph I), T.IsTree ∧ (partitionQuotient G PP ⊑ T) := Iff.rfl

/-- Every tree-partition is a partition of the vertex set. -/
theorem IsTreePartition.isPartition {V : Type u} {G : SimpleGraph V} {PP : Set (Set V)}
    (h : IsTreePartition G PP) : Setoid.IsPartition PP :=
  h.1

/-- A partition `PP` of `G` is a tree-partition if and only if `partitionQuotient G PP` is
acyclic (a forest). -/
theorem isTreePartition_iff_isAcyclic {V : Type u} {G : SimpleGraph V} {PP : Set (Set V)} :
    IsTreePartition G PP ↔ Setoid.IsPartition PP ∧ (partitionQuotient G PP).IsAcyclic := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hPP, _, T, hT, hcont⟩
    exact ⟨hPP, isAcyclic_of_isContained hcont hT.isAcyclic⟩
  · rintro ⟨hPP, hacyc⟩
    refine ⟨hPP, ?_⟩
    let Q := {P : Set V // P ∈ PP ∧ P.Nonempty}
    by_cases hQ : Nonempty Q
    · obtain ⟨T, hle, _, hT⟩ :=
        (connected_top (V := Q)).exists_isTree_le_of_le_of_isAcyclic le_top hacyc
      exact ⟨Q, T, hT, IsContained.of_le hle⟩
    · have : IsEmpty Q := not_nonempty_iff.mp hQ
      exact ⟨ULift.{u} Unit, ⊥, IsTree.of_subsingleton, IsContained.of_isEmpty⟩

/-- For any tree-partition `PP` of `G`, the quotient graph `partitionQuotient G PP` is acyclic. -/
theorem IsTreePartition.isAcyclic {V : Type u} {G : SimpleGraph V} {PP : Set (Set V)}
    (h : IsTreePartition G PP) : (partitionQuotient G PP).IsAcyclic :=
  (isTreePartition_iff_isAcyclic.mp h).2

/-- For any tree-partition `PP` of `G`, the quotient graph `partitionQuotient G PP` is
triangle-free (`CliqueFree 3`). -/
theorem IsTreePartition.cliqueFree_three {V : Type u} {G : SimpleGraph V} {PP : Set (Set V)}
    (h : IsTreePartition G PP) : (partitionQuotient G PP).CliqueFree 3 :=
  h.isAcyclic.cliqueFree_three

/-- Universe-polymorphic tree-containment criterion: if `PP` is a partition of `V` and
`partitionQuotient G PP` is contained in any tree `T : SimpleGraph I` (in any universe), then
`IsTreePartition G PP` holds. -/
theorem isTreePartition_of_contained_isTree {V : Type u} {I : Type*} {G : SimpleGraph V}
    {PP : Set (Set V)} {T : SimpleGraph I} (hPP : Setoid.IsPartition PP) (hT : T.IsTree)
    (hcont : partitionQuotient G PP ⊑ T) : IsTreePartition G PP :=
  isTreePartition_iff_isAcyclic.mpr ⟨hPP, isAcyclic_of_isContained hcont hT.isAcyclic⟩

/-- A set of vertex subsets `PP` is a *star-partition* of `G` if `PP` is a partition of `V` and
`partitionQuotient G PP` is contained in a star graph `starGraph r`. -/
def IsStarPartition {V : Type u} (G : SimpleGraph V) (PP : Set (Set V)) : Prop :=
  Setoid.IsPartition PP ∧
    ∃ (I : Type u) (r : I), partitionQuotient G PP ⊑ starGraph r

/-- Definitional expansion of `IsStarPartition`. -/
theorem isStarPartition_def {V : Type u} (G : SimpleGraph V) (PP : Set (Set V)) :
    IsStarPartition G PP =
      (Setoid.IsPartition PP ∧
        ∃ (I : Type u) (r : I), partitionQuotient G PP ⊑ starGraph r) := by rfl

/-- Characterization of `IsStarPartition`. -/
@[simp, grind =]
theorem isStarPartition_iff {V : Type u} {G : SimpleGraph V} {PP : Set (Set V)} :
    IsStarPartition G PP ↔
      Setoid.IsPartition PP ∧
        ∃ (I : Type u) (r : I), partitionQuotient G PP ⊑ starGraph r := Iff.rfl

/-- Every star-partition is a tree-partition. -/
theorem IsStarPartition.isTreePartition {V : Type u} {G : SimpleGraph V} {PP : Set (Set V)}
    (h : IsStarPartition G PP) : IsTreePartition G PP := by
  obtain ⟨hPP, _, r, hcont⟩ := h
  exact isTreePartition_of_contained_isTree hPP (isTree_starGraph r) hcont

/-- If `v₁` is universal (dominant) in `G`, then its part vertex `partVertex hPP v₁` is universal
in `partitionQuotient G PP`. -/
theorem isUniversal_partitionQuotient_partVertex {V : Type*} {G : SimpleGraph V}
    {PP : Set (Set V)} (hPP : Setoid.IsPartition PP) {v₁ : V} (hv₁ : G.IsUniversal v₁) :
    (partitionQuotient G PP).IsUniversal (partVertex hPP v₁) := by
  intro P hne
  obtain ⟨w, hw⟩ := P.2.2
  have hv₁w : v₁ ≠ w := by
    rintro rfl
    exact hne (Subtype.ext (eq_partOf_of_mem hPP P.2.1 hw).symm)
  exact ⟨hne, v₁, mem_partOf hPP v₁, w, hw, hv₁ hv₁w⟩

/-- If `PP` is a tree-partition of `G` and `v₁` is universal in `G`, then
`partitionQuotient G PP` equals `starGraph (partVertex h.isPartition v₁)`. -/
theorem partitionQuotient_eq_starGraph_of_isTreePartition_of_isUniversal {V : Type u}
    {G : SimpleGraph V} {PP : Set (Set V)} (h : IsTreePartition G PP) {v₁ : V}
    (hv₁ : G.IsUniversal v₁) :
    partitionQuotient G PP = starGraph (partVertex h.isPartition v₁) :=
  eq_starGraph_of_isUniversal_of_cliqueFree_three
    (isUniversal_partitionQuotient_partVertex h.isPartition hv₁) h.cliqueFree_three

/-- Every tree-partition of a graph with a universal vertex `v₁` is a star-partition centred at
the part of `v₁`. -/
theorem IsTreePartition.isStarPartition_of_isUniversal {V : Type u} {G : SimpleGraph V}
    {PP : Set (Set V)} (h : IsTreePartition G PP) {v₁ : V} (hv₁ : G.IsUniversal v₁) :
    IsStarPartition G PP :=
  ⟨h.isPartition, _, partVertex h.isPartition v₁,
    IsContained.of_le (le_of_eq
      (partitionQuotient_eq_starGraph_of_isTreePartition_of_isUniversal h hv₁))⟩

/-- In a tree-partition `PP` of `G` with universal vertex `v₁`, any two adjacent vertices outside
`partOf h.isPartition v₁` belong to the same part of `PP`. -/
theorem IsTreePartition.partOf_eq_of_adj_of_notMem_of_isUniversal {V : Type u}
    {G : SimpleGraph V} {PP : Set (Set V)} (h : IsTreePartition G PP) {v₁ u w : V}
    (hv₁ : G.IsUniversal v₁) (hadj : G.Adj u w) (hu : u ∉ partOf h.isPartition v₁)
    (hw : w ∉ partOf h.isPartition v₁) :
    partOf h.isPartition u = partOf h.isPartition w := by
  rcases partitionQuotient_adj_or_eq h.isPartition hadj with heq | hadjQ
  · exact heq
  · rw [partitionQuotient_eq_starGraph_of_isTreePartition_of_isUniversal h hv₁,
      starGraph_adj] at hadjQ
    rcases hadjQ.2 with hu₁ | hw₁
    · exact False.elim (hu ((partOf_eq_iff_mem h.isPartition).mp (Subtype.ext_iff.mp hu₁)))
    · exact False.elim (hw ((partOf_eq_iff_mem h.isPartition).mp (Subtype.ext_iff.mp hw₁)))

/-- In a tree-partition `PP` of `G` with universal vertex `v₁`, any preconnected induced subgraph
`G.induce S` disjoint from `partOf h.isPartition v₁` is contained in a single part of `PP`. -/
theorem IsTreePartition.partOf_eq_of_preconnected_induce_of_disjoint_of_isUniversal
    {V : Type u} {G : SimpleGraph V} {PP : Set (Set V)} (h : IsTreePartition G PP) {v₁ : V}
    (hv₁ : G.IsUniversal v₁) {S : Set V} (hconn : (G.induce S).Preconnected)
    (hdisj : Disjoint S (partOf h.isPartition v₁)) {u w : S} :
    partOf h.isPartition u.1 = partOf h.isPartition w.1 := by
  obtain ⟨p⟩ := hconn u w
  induction p with
  | nil => rfl
  | @cons a b c hab _ ih =>
    exact (h.partOf_eq_of_adj_of_notMem_of_isUniversal hv₁ hab
      (Set.disjoint_left.mp hdisj a.2) (Set.disjoint_left.mp hdisj b.2)).trans ih

/-- The induced partition of a subset `S : Set V` formed by the nonempty intersections of parts
in `PP` with `S`. -/
def inducePartition {V : Type*} (PP : Set (Set V)) (S : Set V) : Set (Set S) :=
  {A : Set S | A.Nonempty ∧ ∃ P ∈ PP, A = Subtype.val ⁻¹' P}

/-- Definitional expansion of `inducePartition`. -/
theorem inducePartition_def {V : Type*} (PP : Set (Set V)) (S : Set V) :
    inducePartition PP S = {A : Set S | A.Nonempty ∧ ∃ P ∈ PP, A = Subtype.val ⁻¹' P} := by rfl

/-- Membership characterization for `inducePartition PP S`. -/
@[simp, grind =]
theorem mem_inducePartition_iff {V : Type*} {PP : Set (Set V)} {S : Set V} {A : Set S} :
    A ∈ inducePartition PP S ↔ A.Nonempty ∧ ∃ P ∈ PP, A = Subtype.val ⁻¹' P := Iff.rfl

/-- Restricting a partition `PP` of `V` to `S : Set V` yields a partition of `S`. -/
theorem isPartition_inducePartition {V : Type*} {PP : Set (Set V)} (hPP : Setoid.IsPartition PP)
    (S : Set V) : Setoid.IsPartition (inducePartition PP S) := by
  refine ⟨fun ⟨hne, _⟩ ↦ Set.not_nonempty_empty hne, fun x ↦ ?_⟩
  refine ⟨Subtype.val ⁻¹' partOf hPP x.1,
    ⟨⟨⟨x, mem_partOf hPP x.1⟩, partOf hPP x.1, partOf_mem hPP x.1, rfl⟩, mem_partOf hPP x.1⟩, ?_⟩
  rintro A ⟨⟨_, P, hP, rfl⟩, hxP⟩
  exact congrArg (Subtype.val ⁻¹' ·) (eq_partOf_of_mem hPP hP hxP)

/-- The part of `x : S` in `inducePartition PP S` is the preimage of `partOf hPP x.1`. -/
@[simp]
theorem partOf_inducePartition {V : Type*} {PP : Set (Set V)} (hPP : Setoid.IsPartition PP)
    (S : Set V) (x : S) :
    partOf (isPartition_inducePartition hPP S) x = Subtype.val ⁻¹' partOf hPP x.1 :=
  (eq_partOf_of_mem (isPartition_inducePartition hPP S)
    ⟨⟨x, mem_partOf hPP x.1⟩, partOf hPP x.1, partOf_mem hPP x.1, rfl⟩ (mem_partOf hPP x.1)).symm

/-- Two vertices in `S` lie in the same part of `inducePartition PP S` if and only if they lie in
the same part of `PP`. -/
theorem partOf_inducePartition_eq_iff {V : Type*} {PP : Set (Set V)}
    (hPP : Setoid.IsPartition PP) (S : Set V) {x y : S} :
    partOf (isPartition_inducePartition hPP S) x =
      partOf (isPartition_inducePartition hPP S) y ↔
      partOf hPP x.1 = partOf hPP y.1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [partOf_inducePartition hPP S, partOf_inducePartition hPP S, h]⟩
  have hx : x ∈ partOf (isPartition_inducePartition hPP S) y :=
    h ▸ mem_partOf (isPartition_inducePartition hPP S) x
  rw [partOf_inducePartition hPP S] at hx
  exact (partOf_eq_iff_mem hPP).mpr hx

/-- The quotient graph of an induced subgraph with respect to `inducePartition PP S` is contained
in `partitionQuotient G PP`. -/
theorem partitionQuotient_inducePartition_contained {V : Type*} (G : SimpleGraph V)
    (PP : Set (Set V)) (S : Set V) :
    partitionQuotient (G.induce S) (inducePartition PP S) ⊑ partitionQuotient G PP := by
  classical
  let f : {A : Set S // A ∈ inducePartition PP S ∧ A.Nonempty} →
      {P : Set V // P ∈ PP ∧ P.Nonempty} := fun A ↦ by
    let P := A.2.1.2.choose
    have hP : P ∈ PP ∧ A.1 = Subtype.val ⁻¹' P := A.2.1.2.choose_spec
    refine ⟨P, hP.1, ?_⟩
    obtain ⟨x, hx⟩ := A.2.2
    have hx' : x ∈ Subtype.val ⁻¹' P := hP.2 ▸ hx
    exact ⟨x.1, hx'⟩
  have hf_pre : ∀ A, Subtype.val ⁻¹' (f A).1 = A.1 := fun A ↦
    (A.2.1.2.choose_spec.2).symm
  have hf_inj : Function.Injective f := fun A₁ A₂ h ↦
    Subtype.ext ((hf_pre A₁).symm.trans ((congrArg (Subtype.val ⁻¹' ·)
      (congrArg Subtype.val h)).trans (hf_pre A₂)))
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  rintro A₁ A₂ ⟨hne, x₁, hx₁, x₂, hx₂, hadj⟩
  have hx₁' : x₁ ∈ Subtype.val ⁻¹' (f A₁).1 := (hf_pre A₁).symm ▸ hx₁
  have hx₂' : x₂ ∈ Subtype.val ⁻¹' (f A₂).1 := (hf_pre A₂).symm ▸ hx₂
  exact ⟨hf_inj.ne hne, x₁.1, hx₁', x₂.1, hx₂', hadj⟩

/-- Tree-partitions restrict to tree-partitions on induced subgraphs. -/
theorem IsTreePartition.induce {V : Type u} {G : SimpleGraph V} {PP : Set (Set V)}
    (h : IsTreePartition G PP) (S : Set V) :
    IsTreePartition (G.induce S) (inducePartition PP S) :=
  isTreePartition_iff_isAcyclic.mpr
    ⟨isPartition_inducePartition h.isPartition S,
      isAcyclic_of_isContained (partitionQuotient_inducePartition_contained G PP S) h.isAcyclic⟩

/-- Pairwise intersection cardinality bounds between two partitions are preserved under induced
partition restriction. -/
theorem ncard_inter_inducePartition_le {V : Type*} [Finite V] {PP QQ : Set (Set V)} {c : ℕ}
    (S : Set V) (h : ∀ P ∈ PP, ∀ Q ∈ QQ, (P ∩ Q).ncard ≤ c) :
    ∀ A ∈ inducePartition PP S, ∀ B ∈ inducePartition QQ S, (A ∩ B).ncard ≤ c := by
  rintro A ⟨_, P, hP, rfl⟩ B ⟨_, Q, hQ, rfl⟩
  have hsub : Subtype.val '' ((Subtype.val ⁻¹' P : Set S) ∩ Subtype.val ⁻¹' Q) ⊆ P ∩ Q := by
    rintro _ ⟨x, ⟨hxP, hxQ⟩, rfl⟩
    exact ⟨hxP, hxQ⟩
  calc
    ((Subtype.val ⁻¹' P : Set S) ∩ Subtype.val ⁻¹' Q).ncard
      = (Subtype.val '' ((Subtype.val ⁻¹' P : Set S) ∩ Subtype.val ⁻¹' Q)).ncard :=
          (Set.ncard_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (P ∩ Q).ncard := Set.ncard_le_ncard hsub (Set.toFinite (P ∩ Q))
    _ ≤ c := h P hP Q hQ

/-! ### 3. Strong-Product Partition Characterisation -/

/-- A finite graph `G` is contained in `H₁ ⊠ H₂ ⊠ completeGraph (Fin c)` if and only if `G`
admits vertex partitions `PP₁` and `PP₂` such that `partitionQuotient G PP₁ ⊑ H₁`,
`partitionQuotient G PP₂ ⊑ H₂`, and `|A₁ ∩ A₂| ≤ c` for all `A₁ ∈ PP₁` and `A₂ ∈ PP₂`. -/
theorem contained_strongProd_completeGraph_iff_exists_partitions
    {V : Type*} [Finite V] {W₁ W₂ : Type*}
    (G : SimpleGraph V) (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (c : ℕ) :
    (G ⊑ H₁ ⊠ H₂ ⊠ completeGraph (Fin c)) ↔
      ∃ PP₁ PP₂ : Set (Set V),
        Setoid.IsPartition PP₁ ∧ Setoid.IsPartition PP₂ ∧
        (partitionQuotient G PP₁ ⊑ H₁) ∧ (partitionQuotient G PP₂ ⊑ H₂) ∧
        ∀ A₁ ∈ PP₁, ∀ A₂ ∈ PP₂, (A₁ ∩ A₂).ncard ≤ c := by
  classical
  constructor
  · rintro ⟨φ⟩
    let A : W₁ → Set V := fun x ↦ {v : V | (φ v).1.1 = x}
    let B : W₂ → Set V := fun y ↦ {v : V | (φ v).1.2 = y}
    let PP₁ : Set (Set V) := {S : Set V | S.Nonempty ∧ ∃ x : W₁, S = A x}
    let PP₂ : Set (Set V) := {S : Set V | S.Nonempty ∧ ∃ y : W₂, S = B y}
    have hPP₁ : Setoid.IsPartition PP₁ := by
      refine ⟨fun ⟨hne, _⟩ ↦ Set.not_nonempty_empty hne, fun v ↦ ?_⟩
      refine ⟨A (φ v).1.1, ⟨⟨⟨v, rfl⟩, (φ v).1.1, rfl⟩, rfl⟩, ?_⟩
      rintro S ⟨⟨_, x, rfl⟩, hvx⟩
      exact congrArg A hvx.symm
    have hPP₂ : Setoid.IsPartition PP₂ := by
      refine ⟨fun ⟨hne, _⟩ ↦ Set.not_nonempty_empty hne, fun v ↦ ?_⟩
      refine ⟨B (φ v).1.2, ⟨⟨⟨v, rfl⟩, (φ v).1.2, rfl⟩, rfl⟩, ?_⟩
      rintro S ⟨⟨_, y, rfl⟩, hvy⟩
      exact congrArg B hvy.symm
    have hcont₁ : partitionQuotient G PP₁ ⊑ H₁ := by
      let ψ₁ : {P : Set V // P ∈ PP₁ ∧ P.Nonempty} → W₁ := fun P ↦ P.2.1.2.choose
      have hψ₁_eq : ∀ P, P.1 = A (ψ₁ P) := fun P ↦ P.2.1.2.choose_spec
      have hψ₁_inj : Function.Injective ψ₁ := fun P₁ P₂ h ↦
        Subtype.ext ((hψ₁_eq P₁).trans ((congrArg A h).trans (hψ₁_eq P₂).symm))
      refine ⟨⟨⟨ψ₁, ?_⟩, hψ₁_inj⟩⟩
      rintro P₁ P₂ ⟨hne, v₁, hv₁, v₂, hv₂, hadj⟩
      have hv₁' : v₁ ∈ A (ψ₁ P₁) := hψ₁_eq P₁ ▸ hv₁
      have hv₂' : v₂ ∈ A (ψ₁ P₂) := hψ₁_eq P₂ ▸ hv₂
      have hv₁_eq : (φ v₁).1.1 = ψ₁ P₁ := hv₁'
      have hv₂_eq : (φ v₂).1.1 = ψ₁ P₂ := hv₂'
      have hadj_prod := (strongProd_adj.mp (φ.toHom.map_adj hadj)).2.1
      rcases hadj_prod with heq12 | hadj12
      · exact False.elim (hψ₁_inj.ne hne (hv₁_eq.symm.trans
          ((congrArg Prod.fst heq12).trans hv₂_eq)))
      · rcases (strongProd_adj.mp hadj12).2.1 with heq1 | hadj1
        · exact False.elim (hψ₁_inj.ne hne (hv₁_eq.symm.trans (heq1.trans hv₂_eq)))
        · exact hv₁_eq ▸ hv₂_eq ▸ hadj1
    have hcont₂ : partitionQuotient G PP₂ ⊑ H₂ := by
      let ψ₂ : {P : Set V // P ∈ PP₂ ∧ P.Nonempty} → W₂ := fun P ↦ P.2.1.2.choose
      have hψ₂_eq : ∀ P, P.1 = B (ψ₂ P) := fun P ↦ P.2.1.2.choose_spec
      have hψ₂_inj : Function.Injective ψ₂ := fun P₁ P₂ h ↦
        Subtype.ext ((hψ₂_eq P₁).trans ((congrArg B h).trans (hψ₂_eq P₂).symm))
      refine ⟨⟨⟨ψ₂, ?_⟩, hψ₂_inj⟩⟩
      rintro P₁ P₂ ⟨hne, v₁, hv₁, v₂, hv₂, hadj⟩
      have hv₁' : v₁ ∈ B (ψ₂ P₁) := hψ₂_eq P₁ ▸ hv₁
      have hv₂' : v₂ ∈ B (ψ₂ P₂) := hψ₂_eq P₂ ▸ hv₂
      have hv₁_eq : (φ v₁).1.2 = ψ₂ P₁ := hv₁'
      have hv₂_eq : (φ v₂).1.2 = ψ₂ P₂ := hv₂'
      have hadj_prod := (strongProd_adj.mp (φ.toHom.map_adj hadj)).2.1
      rcases hadj_prod with heq12 | hadj12
      · exact False.elim (hψ₂_inj.ne hne (hv₁_eq.symm.trans
          ((congrArg Prod.snd heq12).trans hv₂_eq)))
      · rcases (strongProd_adj.mp hadj12).2.2 with heq2 | hadj2
        · exact False.elim (hψ₂_inj.ne hne (hv₁_eq.symm.trans (heq2.trans hv₂_eq)))
        · exact hv₁_eq ▸ hv₂_eq ▸ hadj2
    refine ⟨PP₁, PP₂, hPP₁, hPP₂, hcont₁, hcont₂, ?_⟩
    rintro A₁ ⟨_, x, rfl⟩ A₂ ⟨_, y, rfl⟩
    let g : ↥(A x ∩ B y) → Fin c := fun v ↦ (φ v.1).2
    have hg_inj : Function.Injective g := by
      intro v w hvw
      apply Subtype.ext
      apply φ.injective
      refine Prod.ext (Prod.ext ?_ ?_) hvw
      · exact v.2.1.trans w.2.1.symm
      · exact v.2.2.trans w.2.2.symm
    rw [← Nat.card_coe_set_eq]
    exact (Nat.card_le_card_of_injective g hg_inj).trans (by simp)
  · rintro ⟨PP₁, PP₂, hPP₁, hPP₂, ⟨φ₁⟩, ⟨φ₂⟩, hcard⟩
    let enum : ∀ S₁ S₂ : Set V, ↥(S₁ ∩ S₂) ≃ Fin (Nat.card ↥(S₁ ∩ S₂)) :=
      fun S₁ S₂ ↦ Finite.equivFin ↥(S₁ ∩ S₂)
    let idx : Set V → Set V → V → ℕ := fun S₁ S₂ x ↦
      if hx : x ∈ S₁ ∩ S₂ then (enum S₁ S₂ ⟨x, hx⟩).val else 0
    have hidx_lt : ∀ v : V, idx (partOf hPP₁ v) (partOf hPP₂ v) v < c := by
      intro v
      have hv : v ∈ partOf hPP₁ v ∩ partOf hPP₂ v := ⟨mem_partOf hPP₁ v, mem_partOf hPP₂ v⟩
      have hle : Nat.card ↥(partOf hPP₁ v ∩ partOf hPP₂ v) ≤ c :=
        hcard _ (partOf_mem hPP₁ v) _ (partOf_mem hPP₂ v)
      simp only [idx, hv, ↓reduceDIte]
      exact (enum _ _ ⟨v, hv⟩).isLt.trans_le hle
    let ψ : V → (W₁ × W₂) × Fin c := fun v ↦
      ((φ₁ (partVertex hPP₁ v), φ₂ (partVertex hPP₂ v)),
        ⟨idx (partOf hPP₁ v) (partOf hPP₂ v) v, hidx_lt v⟩)
    have hψ_inj : Function.Injective ψ := by
      intro u v heq
      have h₁ : partOf hPP₁ u = partOf hPP₁ v :=
        (partVertex_eq_iff hPP₁).mp (φ₁.injective (congrArg (Prod.fst ∘ Prod.fst) heq))
      have h₂ : partOf hPP₂ u = partOf hPP₂ v :=
        (partVertex_eq_iff hPP₂).mp (φ₂.injective (congrArg (Prod.snd ∘ Prod.fst) heq))
      have hidx : idx (partOf hPP₁ u) (partOf hPP₂ u) u =
          idx (partOf hPP₁ v) (partOf hPP₂ v) v :=
        congrArg (Fin.val ∘ Prod.snd) heq
      rw [h₁, h₂] at hidx
      have hu : u ∈ partOf hPP₁ v ∩ partOf hPP₂ v :=
        ⟨h₁ ▸ mem_partOf hPP₁ u, h₂ ▸ mem_partOf hPP₂ u⟩
      have hv : v ∈ partOf hPP₁ v ∩ partOf hPP₂ v :=
        ⟨mem_partOf hPP₁ v, mem_partOf hPP₂ v⟩
      simp only [idx, hu, hv, ↓reduceDIte] at hidx
      exact congrArg Subtype.val ((enum _ _).injective (Fin.ext hidx))
    refine ⟨⟨⟨ψ, ?_⟩, hψ_inj⟩⟩
    intro u v hadj
    refine strongProd_adj.mpr ⟨hψ_inj.ne (G.ne_of_adj hadj), ?_, ?_⟩
    · by_cases h12 : (ψ u).1 = (ψ v).1
      · exact Or.inl h12
      · refine Or.inr (strongProd_adj.mpr ⟨h12, ?_, ?_⟩)
        · rcases partitionQuotient_adj_or_eq hPP₁ hadj with heq₁ | hadj₁
          · exact Or.inl (congrArg φ₁ ((partVertex_eq_iff hPP₁).mpr heq₁))
          · exact Or.inr (φ₁.toHom.map_adj hadj₁)
        · rcases partitionQuotient_adj_or_eq hPP₂ hadj with heq₂ | hadj₂
          · exact Or.inl (congrArg φ₂ ((partVertex_eq_iff hPP₂).mpr heq₂))
          · exact Or.inr (φ₂.toHom.map_adj hadj₂)
    · exact eq_or_ne (ψ u).2 (ψ v).2

/-! ### 4. Fans, Double-Fans, and Distensions -/

/-- A simple graph `F` is a *fan* with centre `v` if `v` is universal (dominant) in `F` and
`F - v` (`F.induce {v}ᶜ`) is a path graph. -/
def IsFanWithCenter {V : Type*} (F : SimpleGraph V) (v : V) : Prop :=
  F.IsUniversal v ∧ (F.induce ({v}ᶜ : Set V)).IsPathGraph

/-- Definitional expansion of `IsFanWithCenter`. -/
theorem isFanWithCenter_def {V : Type*} (F : SimpleGraph V) (v : V) :
    IsFanWithCenter F v = (F.IsUniversal v ∧ (F.induce ({v}ᶜ : Set V)).IsPathGraph) := by rfl

/-- Characterization of `IsFanWithCenter`. -/
@[simp, grind =]
theorem isFanWithCenter_iff {V : Type*} {F : SimpleGraph V} {v : V} :
    IsFanWithCenter F v ↔ F.IsUniversal v ∧ (F.induce ({v}ᶜ : Set V)).IsPathGraph := Iff.rfl

/-- A simple graph `F` is a *fan* if it has a universal centre whose deletion leaves a path. -/
def IsFan {V : Type*} (F : SimpleGraph V) : Prop :=
  ∃ v : V, IsFanWithCenter F v

/-- Definitional expansion of `IsFan`. -/
theorem isFan_def {V : Type*} (F : SimpleGraph V) :
    IsFan F = ∃ v : V, IsFanWithCenter F v := by rfl

/-- Characterization of `IsFan`. -/
@[simp, grind =]
theorem isFan_iff {V : Type*} {F : SimpleGraph V} :
    IsFan F ↔ ∃ v : V, IsFanWithCenter F v := Iff.rfl

private theorem iso_isUniversal_iff {V W : Type*} {F : SimpleGraph V} {H : SimpleGraph W}
    (e : F ≃g H) {v : V} : F.IsUniversal v ↔ H.IsUniversal (e v) := by
  refine ⟨fun hv w hne ↦ ?_, fun hv u hne ↦ ?_⟩
  · have hvu : v ≠ e.symm w := fun h ↦ hne ((congrArg e h).trans (e.apply_symm_apply w))
    simpa using e.map_adj_iff.mpr (hv hvu)
  · exact e.map_adj_iff.mp (hv (e.injective.ne hne))

private def isoInduceComplSingleton {V W : Type*} {F : SimpleGraph V} {H : SimpleGraph W}
    (e : F ≃g H) (v : V) :
    F.induce ({v}ᶜ : Set V) ≃g H.induce ({e v}ᶜ : Set W) where
  toFun x := ⟨e x.1, fun h ↦ x.2 (Set.mem_singleton_iff.mpr
    (e.injective (Set.mem_singleton_iff.mp h)))⟩
  invFun y := ⟨e.symm y.1, fun h ↦ y.2 (Set.mem_singleton_iff.mpr
    ((e.apply_symm_apply y.1).symm.trans (congrArg e (Set.mem_singleton_iff.mp h))))⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := e.map_adj_iff

/-- Graph isomorphisms preserve `IsFanWithCenter`. -/
theorem Iso.isFanWithCenter_iff {V W : Type*} {F : SimpleGraph V} {H : SimpleGraph W}
    (e : F ≃g H) {v : V} : IsFanWithCenter F v ↔ IsFanWithCenter H (e v) := by
  rw [Papers.arxiv_2411_00343.isFanWithCenter_iff,
    Papers.arxiv_2411_00343.isFanWithCenter_iff, iso_isUniversal_iff e,
    (isoInduceComplSingleton e v).isPathGraph_iff]

/-- Graph isomorphisms preserve `IsFan`. -/
theorem Iso.isFan_iff {V W : Type*} {F : SimpleGraph V} {H : SimpleGraph W} (e : F ≃g H) :
    IsFan F ↔ IsFan H :=
  ⟨fun ⟨v, hv⟩ ↦ ⟨e v, (Iso.isFanWithCenter_iff e).mp hv⟩,
    fun ⟨w, hw⟩ ↦ ⟨e.symm w, (Iso.isFanWithCenter_iff e.symm).mp hw⟩⟩

/-- Concrete fan graph on `m + 1` vertices obtained by adding an apex `none` over
`pathGraph m`. -/
def fanGraph (m : ℕ) : SimpleGraph (Option (Fin m)) :=
  coneGraph (pathGraph m)

/-- Definitional expansion of `fanGraph`. -/
theorem fanGraph_def (m : ℕ) : fanGraph m = coneGraph (pathGraph m) := by rfl

/-- For every `m ≥ 1`, `fanGraph m` is a fan with centre `none`. -/
theorem isFanWithCenter_fanGraph {m : ℕ} (hm : 1 ≤ m) :
    IsFanWithCenter (fanGraph m) none :=
  ⟨isUniversal_coneGraph_none (pathGraph m),
    (coneGraph_induce_some_iso (pathGraph m)).isPathGraph_iff.mpr (isPathGraph_pathGraph hm)⟩

/-- For every `m ≥ 1`, `fanGraph m` is a fan. -/
theorem isFan_fanGraph {m : ℕ} (hm : 1 ≤ m) : IsFan (fanGraph m) :=
  ⟨none, isFanWithCenter_fanGraph hm⟩

/-- The vertex type of `fanGraph m` has cardinality `m + 1`. -/
theorem natCard_fanGraph (m : ℕ) : Nat.card (Option (Fin m)) = m + 1 := by
  simp

/-- A simple graph `F` is a *double-fan* with centres `v` and `w` if `v ≠ w`, both `v` and `w`
are universal in `F`, and `F - v - w` (`F.induce {v, w}ᶜ`) is a path graph. -/
def IsDoubleFanWithCenters {V : Type*} (F : SimpleGraph V) (v w : V) : Prop :=
  v ≠ w ∧ F.IsUniversal v ∧ F.IsUniversal w ∧ (F.induce ({v, w}ᶜ : Set V)).IsPathGraph

/-- Definitional expansion of `IsDoubleFanWithCenters`. -/
theorem isDoubleFanWithCenters_def {V : Type*} (F : SimpleGraph V) (v w : V) :
    IsDoubleFanWithCenters F v w =
      (v ≠ w ∧ F.IsUniversal v ∧ F.IsUniversal w ∧
        (F.induce ({v, w}ᶜ : Set V)).IsPathGraph) := by rfl

/-- Characterization of `IsDoubleFanWithCenters`. -/
@[simp, grind =]
theorem isDoubleFanWithCenters_iff {V : Type*} {F : SimpleGraph V} {v w : V} :
    IsDoubleFanWithCenters F v w ↔
      v ≠ w ∧ F.IsUniversal v ∧ F.IsUniversal w ∧
        (F.induce ({v, w}ᶜ : Set V)).IsPathGraph := Iff.rfl

/-- Symmetry of the two centres in `IsDoubleFanWithCenters`. -/
theorem IsDoubleFanWithCenters.symm {V : Type*} {F : SimpleGraph V} {v w : V}
    (h : IsDoubleFanWithCenters F v w) : IsDoubleFanWithCenters F w v := by
  obtain ⟨hne, hv, hw, hpath⟩ := h
  rw [isDoubleFanWithCenters_iff, Set.pair_comm w v]
  exact ⟨hne.symm, hw, hv, hpath⟩

/-- A simple graph `F` is a *double-fan* if it has two distinct universal centres whose deletion
leaves a path graph. -/
def IsDoubleFan {V : Type*} (F : SimpleGraph V) : Prop :=
  ∃ v w : V, IsDoubleFanWithCenters F v w

/-- Definitional expansion of `IsDoubleFan`. -/
theorem isDoubleFan_def {V : Type*} (F : SimpleGraph V) :
    IsDoubleFan F = ∃ v w : V, IsDoubleFanWithCenters F v w := by rfl

/-- Characterization of `IsDoubleFan`. -/
@[simp, grind =]
theorem isDoubleFan_iff {V : Type*} {F : SimpleGraph V} :
    IsDoubleFan F ↔ ∃ v w : V, IsDoubleFanWithCenters F v w := Iff.rfl

private def isoInduceComplPair {V W : Type*} {F : SimpleGraph V} {H : SimpleGraph W}
    (e : F ≃g H) (v w : V) :
    F.induce ({v, w}ᶜ : Set V) ≃g H.induce ({e v, e w}ᶜ : Set W) where
  toFun x := ⟨e x.1, by
    rintro (h | h)
    · exact x.2 (Or.inl (e.injective h))
    · exact x.2 (Or.inr (e.injective h))⟩
  invFun y := ⟨e.symm y.1, by
    rintro (h | h)
    · exact y.2 (Or.inl ((e.apply_symm_apply y.1).symm.trans (congrArg e h)))
    · exact y.2 (Or.inr ((e.apply_symm_apply y.1).symm.trans (congrArg e h)))⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := e.map_adj_iff

/-- Graph isomorphisms preserve `IsDoubleFanWithCenters`. -/
theorem Iso.isDoubleFanWithCenters_iff {V W : Type*} {F : SimpleGraph V} {H : SimpleGraph W}
    (e : F ≃g H) {v w : V} :
    IsDoubleFanWithCenters F v w ↔ IsDoubleFanWithCenters H (e v) (e w) := by
  rw [Papers.arxiv_2411_00343.isDoubleFanWithCenters_iff,
    Papers.arxiv_2411_00343.isDoubleFanWithCenters_iff, e.injective.ne_iff,
    iso_isUniversal_iff e, iso_isUniversal_iff e, (isoInduceComplPair e v w).isPathGraph_iff]

/-- Graph isomorphisms preserve `IsDoubleFan`. -/
theorem Iso.isDoubleFan_iff {V W : Type*} {F : SimpleGraph V} {H : SimpleGraph W}
    (e : F ≃g H) : IsDoubleFan F ↔ IsDoubleFan H :=
  ⟨fun ⟨v, w, h⟩ ↦ ⟨e v, e w, (Iso.isDoubleFanWithCenters_iff e).mp h⟩,
    fun ⟨v, w, h⟩ ↦ ⟨e.symm v, e.symm w, (Iso.isDoubleFanWithCenters_iff e.symm).mp h⟩⟩

/-- Explicit distension of `G` with edge-path lengths `t : G.edgeSet → ℕ`, obtained by adding for
each edge `e` of `G` a disjoint path on `t e` vertices complete to the two endpoints of `e`. -/
def distension {V : Type*} (G : SimpleGraph V) (t : G.edgeSet → ℕ) :
    SimpleGraph (V ⊕ (Σ e : G.edgeSet, Fin (t e))) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inr ⟨e, i⟩, .inr ⟨e', j⟩ => e = e' ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)
    | .inl v, .inr ⟨e, _⟩ => v ∈ (e : Sym2 V)
    | .inr ⟨e, _⟩, .inl v => v ∈ (e : Sym2 V)
  symm := ⟨by
    rintro (u | ⟨e, i⟩) (v | ⟨e', j⟩) h
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (u | ⟨e, i⟩) h
    · exact G.loopless.irrefl u h
    · omega⟩

/-- Definitional expansion of adjacency in `distension G t`. -/
theorem distension_def {V : Type*} (G : SimpleGraph V) (t : G.edgeSet → ℕ)
    (a b : V ⊕ (Σ e : G.edgeSet, Fin (t e))) :
    (distension G t).Adj a b =
      match a, b with
      | .inl u, .inl v => G.Adj u v
      | .inr ⟨e, i⟩, .inr ⟨e', j⟩ => e = e' ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)
      | .inl v, .inr ⟨e, _⟩ => v ∈ (e : Sym2 V)
      | .inr ⟨e, _⟩, .inl v => v ∈ (e : Sym2 V) := by
  cases a <;> cases b <;> rfl

/-- Adjacency between two base vertices in `distension G t`. -/
@[simp, grind =]
theorem distension_adj_inl_inl {V : Type*} {G : SimpleGraph V} {t : G.edgeSet → ℕ} {u v : V} :
    (distension G t).Adj (.inl u) (.inl v) ↔ G.Adj u v := Iff.rfl

/-- Adjacency between two added path vertices in `distension G t`. -/
@[simp, grind =]
theorem distension_adj_inr_inr {V : Type*} {G : SimpleGraph V} {t : G.edgeSet → ℕ}
    {e e' : G.edgeSet} {i : Fin (t e)} {j : Fin (t e')} :
    (distension G t).Adj (.inr ⟨e, i⟩) (.inr ⟨e', j⟩) ↔
      e = e' ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := Iff.rfl

/-- Adjacency between two path vertices on the same edge `e` matches `pathGraph (t e)`. -/
theorem distension_adj_inr_same {V : Type*} {G : SimpleGraph V} {t : G.edgeSet → ℕ}
    {e : G.edgeSet} {i j : Fin (t e)} :
    (distension G t).Adj (.inr ⟨e, i⟩) (.inr ⟨e, j⟩) ↔ (pathGraph (t e)).Adj i j := by
  simp [pathGraph_adj]

/-- Adjacency between a base vertex and an added path vertex in `distension G t`. -/
@[simp, grind =]
theorem distension_adj_inl_inr {V : Type*} {G : SimpleGraph V} {t : G.edgeSet → ℕ}
    {v : V} {e : G.edgeSet} {i : Fin (t e)} :
    (distension G t).Adj (.inl v) (.inr ⟨e, i⟩) ↔ v ∈ (e : Sym2 V) := Iff.rfl

/-- Adjacency between an added path vertex and a base vertex in `distension G t`. -/
@[simp, grind =]
theorem distension_adj_inr_inl {V : Type*} {G : SimpleGraph V} {t : G.edgeSet → ℕ}
    {v : V} {e : G.edgeSet} {i : Fin (t e)} :
    (distension G t).Adj (.inr ⟨e, i⟩) (.inl v) ↔ v ∈ (e : Sym2 V) := Iff.rfl

/-- The uniform `t`-distension of `G` in which every edge path has `t` vertices. -/
abbrev tDistension {V : Type*} (G : SimpleGraph V) (t : ℕ) :
    SimpleGraph (V ⊕ (Σ _ : G.edgeSet, Fin t)) :=
  distension G (fun _ ↦ t)

/-- Induced embedding of `G` into `distension G t` on the base vertices `Sum.inl`. -/
def distensionBaseEmbedding {V : Type*} (G : SimpleGraph V) (t : G.edgeSet → ℕ) :
    G ↪g distension G t where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := distension_adj_inl_inl

/-- Evaluation of `distensionBaseEmbedding` at `v : V`. -/
@[simp, grind =]
theorem distensionBaseEmbedding_apply {V : Type*} (G : SimpleGraph V) (t : G.edgeSet → ℕ)
    (v : V) : distensionBaseEmbedding G t v = .inl v := by rfl

/-- Vertex set of the added path $P_{vw}$ for an edge `hvw : G.Adj v w` in `distension G t`. -/
def edgePathSet {V : Type*} (G : SimpleGraph V) (t : G.edgeSet → ℕ) {v w : V}
    (hvw : G.Adj v w) : Set (V ⊕ (Σ e : G.edgeSet, Fin (t e))) :=
  {x | ∃ i : Fin (t ⟨s(v, w), G.mem_edgeSet.mpr hvw⟩),
    x = .inr ⟨⟨s(v, w), G.mem_edgeSet.mpr hvw⟩, i⟩}

/-- Definitional expansion of `edgePathSet`. -/
theorem edgePathSet_def {V : Type*} (G : SimpleGraph V) (t : G.edgeSet → ℕ) {v w : V}
    (hvw : G.Adj v w) :
    edgePathSet G t hvw =
      {x | ∃ i : Fin (t ⟨s(v, w), G.mem_edgeSet.mpr hvw⟩),
        x = .inr ⟨⟨s(v, w), G.mem_edgeSet.mpr hvw⟩, i⟩} := by rfl

/-- Membership characterization for `edgePathSet G t hvw`. -/
@[simp, grind =]
theorem mem_edgePathSet_iff {V : Type*} {G : SimpleGraph V} {t : G.edgeSet → ℕ} {v w : V}
    {hvw : G.Adj v w} {x : V ⊕ (Σ e : G.edgeSet, Fin (t e))} :
    x ∈ edgePathSet G t hvw ↔
      ∃ i : Fin (t ⟨s(v, w), G.mem_edgeSet.mpr hvw⟩),
        x = .inr ⟨⟨s(v, w), G.mem_edgeSet.mpr hvw⟩, i⟩ := Iff.rfl

/-- Vertex set of the induced double-fan $\widehat{G}_{vw} = \widehat{G}[V(P_{vw}) \cup \{v, w\}]$
associated to an edge `hvw : G.Adj v w` in `distension G t`. -/
def edgeDoubleFanSet {V : Type*} (G : SimpleGraph V) (t : G.edgeSet → ℕ) {v w : V}
    (hvw : G.Adj v w) : Set (V ⊕ (Σ e : G.edgeSet, Fin (t e))) :=
  {.inl v, .inl w} ∪ edgePathSet G t hvw

/-- Definitional expansion of `edgeDoubleFanSet`. -/
theorem edgeDoubleFanSet_def {V : Type*} (G : SimpleGraph V) (t : G.edgeSet → ℕ) {v w : V}
    (hvw : G.Adj v w) :
    edgeDoubleFanSet G t hvw = {.inl v, .inl w} ∪ edgePathSet G t hvw := by rfl

/-- Membership characterization for `edgeDoubleFanSet G t hvw`. -/
@[simp, grind =]
theorem mem_edgeDoubleFanSet_iff {V : Type*} {G : SimpleGraph V} {t : G.edgeSet → ℕ}
    {v w : V} {hvw : G.Adj v w} {x : V ⊕ (Σ e : G.edgeSet, Fin (t e))} :
    x ∈ edgeDoubleFanSet G t hvw ↔
      (x = .inl v ∨ x = .inl w) ∨ x ∈ edgePathSet G t hvw := Iff.rfl

/-- The left endpoint `.inl v` belongs to `edgeDoubleFanSet G t hvw`. -/
theorem inl_left_mem_edgeDoubleFanSet {V : Type*} (G : SimpleGraph V) (t : G.edgeSet → ℕ)
    {v w : V} (hvw : G.Adj v w) : Sum.inl v ∈ edgeDoubleFanSet G t hvw :=
  Or.inl (Or.inl rfl)

/-- The right endpoint `.inl w` belongs to `edgeDoubleFanSet G t hvw`. -/
theorem inl_right_mem_edgeDoubleFanSet {V : Type*} (G : SimpleGraph V) (t : G.edgeSet → ℕ)
    {v w : V} (hvw : G.Adj v w) : Sum.inl w ∈ edgeDoubleFanSet G t hvw :=
  Or.inl (Or.inr rfl)

/-- The added path `edgePathSet G t hvw` is a subset of `edgeDoubleFanSet G t hvw`. -/
theorem edgePathSet_subset_edgeDoubleFanSet {V : Type*} (G : SimpleGraph V) (t : G.edgeSet → ℕ)
    {v w : V} (hvw : G.Adj v w) : edgePathSet G t hvw ⊆ edgeDoubleFanSet G t hvw :=
  Set.subset_union_right

/-- Isomorphism between the subgraph induced by `edgePathSet G t hvw` in `distension G t` and
`pathGraph (t ⟨s(v, w), ...⟩)`. -/
noncomputable def distensionInduceEdgePathIso {V : Type*} (G : SimpleGraph V)
    (t : G.edgeSet → ℕ) {v w : V} (hvw : G.Adj v w) :
    (distension G t).induce (edgePathSet G t hvw) ≃g
      pathGraph (t ⟨s(v, w), G.mem_edgeSet.mpr hvw⟩) := by
  let e₀ : G.edgeSet := ⟨s(v, w), G.mem_edgeSet.mpr hvw⟩
  let g : Fin (t e₀) → ↥(edgePathSet G t hvw) := fun i ↦ ⟨.inr ⟨e₀, i⟩, ⟨i, rfl⟩⟩
  have hg_bij : Function.Bijective g := by
    refine ⟨fun i j h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · have hsig : (⟨e₀, i⟩ : Σ e : G.edgeSet, Fin (t e)) = ⟨e₀, j⟩ :=
        Sum.inr.inj (congrArg Subtype.val h)
      exact eq_of_heq (Sigma.mk.inj hsig).2
    · obtain ⟨i, rfl⟩ := hx
      exact ⟨i, rfl⟩
  let eqv := (Equiv.ofBijective g hg_bij).symm
  refine ⟨eqv, ?_⟩
  intro x y
  obtain ⟨i, rfl⟩ : ∃ i, g i = x := hg_bij.2 x
  obtain ⟨j, rfl⟩ : ∃ j, g j = y := hg_bij.2 y
  have hi : eqv (g i) = i := (Equiv.ofBijective g hg_bij).symm_apply_apply i
  have hj : eqv (g j) = j := (Equiv.ofBijective g hg_bij).symm_apply_apply j
  rw [hi, hj]
  exact distension_adj_inr_same.symm

/-- Cardinality of `edgePathSet G t hvw` as a subtype. -/
theorem natCard_edgePathSet {V : Type*} (G : SimpleGraph V) (t : G.edgeSet → ℕ) {v w : V}
    (hvw : G.Adj v w) :
    Nat.card ↥(edgePathSet G t hvw) = t ⟨s(v, w), G.mem_edgeSet.mpr hvw⟩ := by
  simpa using Nat.card_congr (distensionInduceEdgePathIso G t hvw).toEquiv

/-- Set cardinality `ncard` of `edgePathSet G t hvw`. -/
@[simp]
theorem ncard_edgePathSet {V : Type*} (G : SimpleGraph V) (t : G.edgeSet → ℕ) {v w : V}
    (hvw : G.Adj v w) :
    (edgePathSet G t hvw).ncard = t ⟨s(v, w), G.mem_edgeSet.mpr hvw⟩ :=
  natCard_edgePathSet G t hvw

/-- For each edge `hvw : G.Adj v w` with `1 ≤ t ⟨s(v, w), ...⟩`, the subgraph induced on
`edgeDoubleFanSet G t hvw` in `distension G t` is a double-fan with centres `.inl v` and
`.inl w`. -/
theorem isDoubleFanWithCenters_distension_edgeDoubleFanSet {V : Type*} (G : SimpleGraph V)
    (t : G.edgeSet → ℕ) {v w : V} (hvw : G.Adj v w)
    (ht : 1 ≤ t ⟨s(v, w), G.mem_edgeSet.mpr hvw⟩) :
    IsDoubleFanWithCenters ((distension G t).induce (edgeDoubleFanSet G t hvw))
      ⟨.inl v, inl_left_mem_edgeDoubleFanSet G t hvw⟩
      ⟨.inl w, inl_right_mem_edgeDoubleFanSet G t hvw⟩ := by
  let S := edgeDoubleFanSet G t hvw
  let v' : ↥S := ⟨.inl v, inl_left_mem_edgeDoubleFanSet G t hvw⟩
  let w' : ↥S := ⟨.inl w, inl_right_mem_edgeDoubleFanSet G t hvw⟩
  refine ⟨fun h ↦ G.ne_of_adj hvw (Sum.inl.inj (congrArg Subtype.val h)), ?_, ?_, ?_⟩
  · rintro ⟨x, (rfl | rfl) | ⟨i, rfl⟩⟩ hne
    · exact False.elim (hne rfl)
    · exact hvw
    · exact Sym2.mem_mk_left v w
  · rintro ⟨x, (rfl | rfl) | ⟨i, rfl⟩⟩ hne
    · exact hvw.symm
    · exact False.elim (hne rfl)
    · exact Sym2.mem_mk_right v w
  · let φ : ((distension G t).induce S).induce ({v', w'}ᶜ : Set ↥S) ≃g
        (distension G t).induce (edgePathSet G t hvw) :=
      { toFun := fun x ↦ ⟨x.1.1, by
          rcases x.1.2 with (h | h) | hp
          · have hxv : x.1 = v' := Subtype.ext h
            exact False.elim (x.2 (by simp [hxv]))
          · have hxw : x.1 = w' := Subtype.ext h
            exact False.elim (x.2 (by simp [hxw]))
          · exact hp⟩
        invFun := fun y ↦ ⟨⟨y.1, Or.inr y.2⟩, by
          intro hmem
          obtain ⟨i, hy⟩ := y.2
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff, v', w'] at hmem
          rcases hmem with h | h <;> cases hy.symm.trans h⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact (SimpleGraph.Iso.isPathGraph_iff
      (φ.trans (distensionInduceEdgePathIso G t hvw))).mpr (isPathGraph_pathGraph ht)

/-- Cardinality of `edgeDoubleFanSet G t hvw`: `t ⟨s(v, w), ...⟩ + 2`. -/
theorem natCard_edgeDoubleFanSet {V : Type*} (G : SimpleGraph V) (t : G.edgeSet → ℕ)
    {v w : V} (hvw : G.Adj v w) :
    Nat.card ↥(edgeDoubleFanSet G t hvw) = t ⟨s(v, w), G.mem_edgeSet.mpr hvw⟩ + 2 := by
  let e₀ : G.edgeSet := ⟨s(v, w), G.mem_edgeSet.mpr hvw⟩
  let g : Bool ⊕ Fin (t e₀) → ↥(edgeDoubleFanSet G t hvw)
    | .inl false => ⟨.inl v, inl_left_mem_edgeDoubleFanSet G t hvw⟩
    | .inl true => ⟨.inl w, inl_right_mem_edgeDoubleFanSet G t hvw⟩
    | .inr i => ⟨.inr ⟨e₀, i⟩, Or.inr ⟨i, rfl⟩⟩
  have hg_bij : Function.Bijective g := by
    refine ⟨?_, ?_⟩
    · rintro ((_ | _) | i) ((_ | _) | j) h
      · rfl
      · exact False.elim (G.ne_of_adj hvw (Sum.inl.inj (congrArg Subtype.val h)))
      · cases congrArg Subtype.val h
      · exact False.elim (G.ne_of_adj hvw (Sum.inl.inj (congrArg Subtype.val h)).symm)
      · rfl
      · cases congrArg Subtype.val h
      · cases congrArg Subtype.val h
      · cases congrArg Subtype.val h
      · have hsig : (⟨e₀, i⟩ : Σ e : G.edgeSet, Fin (t e)) = ⟨e₀, j⟩ :=
          Sum.inr.inj (congrArg Subtype.val h)
        exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj hsig).2)
    · rintro ⟨x, (rfl | rfl) | ⟨i, rfl⟩⟩
      · exact ⟨.inl false, rfl⟩
      · exact ⟨.inl true, rfl⟩
      · exact ⟨.inr i, rfl⟩
  calc
    Nat.card ↥(edgeDoubleFanSet G t hvw)
      = Nat.card (Bool ⊕ Fin (t e₀)) := (Nat.card_congr (Equiv.ofBijective g hg_bij)).symm
    _ = t e₀ + 2 := by simp [Nat.add_comm]

/-- Set cardinality `ncard` of `edgeDoubleFanSet G t hvw`. -/
@[simp]
theorem ncard_edgeDoubleFanSet {V : Type*} (G : SimpleGraph V) (t : G.edgeSet → ℕ)
    {v w : V} (hvw : G.Adj v w) :
    (edgeDoubleFanSet G t hvw).ncard = t ⟨s(v, w), G.mem_edgeSet.mpr hvw⟩ + 2 :=
  natCard_edgeDoubleFanSet G t hvw

/-- Intrinsic predicate stating that `G_hat` is a *distension* of `G`: `W` decomposes disjointly
into an embedded copy `Set.range ι` of `G` and pairwise disjoint induced paths `P e` (`e ∈ E(G)`),
each complete to the two endpoints of `e` and having no other incident edges. -/
def IsDistension {V W : Type*} (G : SimpleGraph V) (G_hat : SimpleGraph W) : Prop :=
  ∃ (ι : V ↪ W) (P : G.edgeSet → Set W),
    Disjoint (Set.range ι) (⋃ e, P e) ∧
    Pairwise (fun e₁ e₂ ↦ Disjoint (P e₁) (P e₂)) ∧
    Set.range ι ∪ (⋃ e, P e) = Set.univ ∧
    (∀ e : G.edgeSet, (G_hat.induce (P e)).IsPathGraph) ∧
    (∀ u v : V, G_hat.Adj (ι u) (ι v) ↔ G.Adj u v) ∧
    (∀ (v : V) (e : G.edgeSet) (x : W), x ∈ P e → (G_hat.Adj (ι v) x ↔ v ∈ (e : Sym2 V))) ∧
    (∀ (e₁ e₂ : G.edgeSet) (x y : W), x ∈ P e₁ → y ∈ P e₂ → G_hat.Adj x y → e₁ = e₂)

/-- Definitional expansion of `IsDistension`. -/
theorem isDistension_def {V W : Type*} (G : SimpleGraph V) (G_hat : SimpleGraph W) :
    IsDistension G G_hat =
      (∃ (ι : V ↪ W) (P : G.edgeSet → Set W),
        Disjoint (Set.range ι) (⋃ e, P e) ∧
        Pairwise (fun e₁ e₂ ↦ Disjoint (P e₁) (P e₂)) ∧
        Set.range ι ∪ (⋃ e, P e) = Set.univ ∧
        (∀ e : G.edgeSet, (G_hat.induce (P e)).IsPathGraph) ∧
        (∀ u v : V, G_hat.Adj (ι u) (ι v) ↔ G.Adj u v) ∧
        (∀ (v : V) (e : G.edgeSet) (x : W), x ∈ P e → (G_hat.Adj (ι v) x ↔ v ∈ (e : Sym2 V))) ∧
        (∀ (e₁ e₂ : G.edgeSet) (x y : W), x ∈ P e₁ → y ∈ P e₂ → G_hat.Adj x y → e₁ = e₂)) := by
  rfl

/-- Characterization of `IsDistension`. -/
@[simp, grind =]
theorem isDistension_iff {V W : Type*} {G : SimpleGraph V} {G_hat : SimpleGraph W} :
    IsDistension G G_hat ↔
      ∃ (ι : V ↪ W) (P : G.edgeSet → Set W),
        Disjoint (Set.range ι) (⋃ e, P e) ∧
        Pairwise (fun e₁ e₂ ↦ Disjoint (P e₁) (P e₂)) ∧
        Set.range ι ∪ (⋃ e, P e) = Set.univ ∧
        (∀ e : G.edgeSet, (G_hat.induce (P e)).IsPathGraph) ∧
        (∀ u v : V, G_hat.Adj (ι u) (ι v) ↔ G.Adj u v) ∧
        (∀ (v : V) (e : G.edgeSet) (x : W), x ∈ P e → (G_hat.Adj (ι v) x ↔ v ∈ (e : Sym2 V))) ∧
        (∀ (e₁ e₂ : G.edgeSet) (x y : W), x ∈ P e₁ → y ∈ P e₂ → G_hat.Adj x y → e₁ = e₂) :=
  Iff.rfl

/-- Whenever `1 ≤ t e` for every edge `e` of `G`, the explicit graph `distension G t` satisfies
`IsDistension G (distension G t)`. -/
theorem isDistension_distension {V : Type*} (G : SimpleGraph V) (t : G.edgeSet → ℕ)
    (ht : ∀ e, 1 ≤ t e) : IsDistension G (distension G t) := by
  let ι : V ↪ V ⊕ (Σ e : G.edgeSet, Fin (t e)) := ⟨Sum.inl, Sum.inl_injective⟩
  let P : G.edgeSet → Set (V ⊕ (Σ e : G.edgeSet, Fin (t e))) :=
    fun e ↦ {x | ∃ i : Fin (t e), x = .inr ⟨e, i⟩}
  refine ⟨ι, P, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨v, rfl⟩ hmem
    obtain ⟨e, ⟨i, heq⟩⟩ := Set.mem_iUnion.mp hmem
    cases heq
  · intro e₁ e₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, heq⟩
    exact hne (Sigma.mk.inj (Sum.inr.inj heq)).1
  · ext (v | ⟨e, i⟩)
    · exact iff_of_true (Or.inl ⟨v, rfl⟩) trivial
    · exact iff_of_true (Or.inr (Set.mem_iUnion.mpr ⟨e, i, rfl⟩)) trivial
  · intro e
    let g : Fin (t e) → ↥(P e) := fun i ↦ ⟨.inr ⟨e, i⟩, i, rfl⟩
    have hg_bij : Function.Bijective g := by
      refine ⟨fun i j h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
      · have hsig : (⟨e, i⟩ : Σ e' : G.edgeSet, Fin (t e')) = ⟨e, j⟩ :=
          Sum.inr.inj (congrArg Subtype.val h)
        exact eq_of_heq (Sigma.mk.inj hsig).2
      · obtain ⟨i, rfl⟩ := hx
        exact ⟨i, rfl⟩
    let eqv := Equiv.ofBijective g hg_bij
    have hiso : pathGraph (t e) ≃g (distension G t).induce (P e) :=
      { toEquiv := eqv
        map_rel_iff' := fun {i j} ↦ distension_adj_inr_same }
    exact hiso.isPathGraph_iff.mp (isPathGraph_pathGraph (ht e))
  · intro u v
    exact distension_adj_inl_inl
  · rintro v e _ ⟨i, rfl⟩
    exact distension_adj_inl_inr
  · rintro e₁ e₂ _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ hadj
    exact (distension_adj_inr_inr.mp hadj).1

private theorem iso_isDistension_right {V W₁ W₂ : Type*} {G : SimpleGraph V}
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (φ : G₁ ≃g G₂) (h : IsDistension G G₁) :
    IsDistension G G₂ := by
  obtain ⟨ι, P, hdisj, hpair, hcov, hpath, hadj_base, hadj_cross, hadj_paths⟩ := h
  refine ⟨ι.trans φ.toEquiv.toEmbedding, fun e ↦ φ '' P e, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨v, rfl⟩ hmem
    obtain ⟨e, x, hx, heq⟩ := Set.mem_iUnion.mp hmem
    have hxv : ι v = x := φ.injective heq.symm
    exact Set.disjoint_left.mp hdisj ⟨v, rfl⟩ (Set.mem_iUnion.mpr ⟨e, hxv ▸ hx⟩)
  · intro e₁ e₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    exact Set.disjoint_left.mp (hpair hne) hx (φ.injective hxy ▸ hy)
  · ext y
    simp only [Set.mem_union, Set.mem_range, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv, Set.mem_iUnion, Set.mem_image,
      Set.mem_univ, iff_true]
    have hy : φ.symm y ∈ Set.range ι ∪ ⋃ e, P e := hcov.symm ▸ Set.mem_univ _
    rcases hy with ⟨v, hv⟩ | hmem
    · exact Or.inl ⟨v, (congrArg φ hv).trans (φ.apply_symm_apply y)⟩
    · obtain ⟨e, hx⟩ := Set.mem_iUnion.mp hmem
      exact Or.inr ⟨e, φ.symm y, hx, φ.apply_symm_apply y⟩
  · intro e
    let ψ : G₁.induce (P e) ≃g G₂.induce (φ '' P e) :=
      { toFun := fun x ↦ ⟨φ x.1, x.1, x.2, rfl⟩
        invFun := fun y ↦ ⟨φ.symm y.1, by
          obtain ⟨x, hx, hxy⟩ := y.2
          rw [← hxy]
          simpa using hx⟩
        left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.1)
        map_rel_iff' := φ.map_adj_iff }
    exact ψ.isPathGraph_iff.mp (hpath e)
  · intro u v
    exact φ.map_adj_iff.trans (hadj_base u v)
  · rintro v e _ ⟨x, hx, rfl⟩
    exact φ.map_adj_iff.trans (hadj_cross v e x hx)
  · rintro e₁ e₂ _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hadj
    exact hadj_paths e₁ e₂ x y hx hy (φ.map_adj_iff.mp hadj)

/-- A graph `G_hat` is a distension of `G` if and only if it is isomorphic to `distension G t`
for some edge-path length assignment `t : G.edgeSet → ℕ` with `∀ e, 1 ≤ t e`. -/
theorem isDistension_iff_exists_iso_distension {V W : Type*} {G : SimpleGraph V}
    {G_hat : SimpleGraph W} :
    IsDistension G G_hat ↔
      ∃ t : G.edgeSet → ℕ, (∀ e, 1 ≤ t e) ∧ Nonempty (G_hat ≃g distension G t) := by
  refine ⟨?_, fun ⟨t, ht, ⟨φ⟩⟩ ↦ iso_isDistension_right φ.symm (isDistension_distension G t ht)⟩
  rintro ⟨ι, P, hdisj, hpair, hcov, hpath, hadj_base, hadj_cross, hadj_paths⟩
  have hex : ∀ e : G.edgeSet, ∃ n : ℕ, 1 ≤ n ∧ Nonempty (G_hat.induce (P e) ≃g pathGraph n) :=
    fun e ↦ isPathGraph_iff.mp (hpath e)
  let t : G.edgeSet → ℕ := fun e ↦ (hex e).choose
  have ht : ∀ e, 1 ≤ t e := fun e ↦ (hex e).choose_spec.1
  let isoP : ∀ e : G.edgeSet, pathGraph (t e) ≃g G_hat.induce (P e) :=
    fun e ↦ (hex e).choose_spec.2.some.symm
  let f : V ⊕ (Σ e : G.edgeSet, Fin (t e)) → W
    | .inl v => ι v
    | .inr ⟨e, i⟩ => (isoP e i).1
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro (u | ⟨e₁, i⟩) (v | ⟨e₂, j⟩) heq
      · exact congrArg Sum.inl (ι.injective heq)
      · dsimp only [f] at heq
        exact False.elim (Set.disjoint_left.mp hdisj ⟨u, rfl⟩
          (Set.mem_iUnion.mpr ⟨e₂, heq.symm ▸ (isoP e₂ j).2⟩))
      · dsimp only [f] at heq
        exact False.elim (Set.disjoint_left.mp hdisj ⟨v, rfl⟩
          (Set.mem_iUnion.mpr ⟨e₁, heq ▸ (isoP e₁ i).2⟩))
      · dsimp only [f] at heq
        have he : e₁ = e₂ := by
          by_contra hne
          exact Set.disjoint_left.mp (hpair hne) (isoP e₁ i).2 (heq.symm ▸ (isoP e₂ j).2)
        subst he
        have hij : i = j := (isoP e₁).injective (Subtype.ext heq)
        subst hij
        rfl
    · intro w
      have hw : w ∈ Set.range ι ∪ ⋃ e, P e := hcov.symm ▸ Set.mem_univ w
      rcases hw with ⟨v, rfl⟩ | hmem
      · exact ⟨.inl v, rfl⟩
      · obtain ⟨e, hwe⟩ := Set.mem_iUnion.mp hmem
        refine ⟨.inr ⟨e, (isoP e).symm ⟨w, hwe⟩⟩, ?_⟩
        exact congrArg Subtype.val ((isoP e).apply_symm_apply ⟨w, hwe⟩)
  let eqv := (Equiv.ofBijective f hf_bij).symm
  refine ⟨t, ht, ⟨⟨eqv, ?_⟩⟩⟩
  intro x y
  obtain ⟨a, rfl⟩ : ∃ a, f a = x := hf_bij.2 x
  obtain ⟨b, rfl⟩ : ∃ b, f b = y := hf_bij.2 y
  have ha : eqv (f a) = a := (Equiv.ofBijective f hf_bij).symm_apply_apply a
  have hb : eqv (f b) = b := (Equiv.ofBijective f hf_bij).symm_apply_apply b
  rw [ha, hb]
  rcases a with u | ⟨e₁, i⟩ <;> rcases b with v | ⟨e₂, j⟩
  · exact (hadj_base u v).symm
  · exact (hadj_cross u e₂ (isoP e₂ j).1 (isoP e₂ j).2).symm
  · exact (hadj_cross v e₁ (isoP e₁ i).1 (isoP e₁ i).2).symm.trans (G_hat.adj_comm _ _)
  · refine ⟨?_, ?_⟩
    · rintro ⟨rfl, hij⟩
      exact (isoP e₁).map_adj_iff.mpr (pathGraph_adj.mpr hij)
    · intro hadj
      have he : e₁ = e₂ := hadj_paths e₁ e₂ _ _ (isoP e₁ i).2 (isoP e₂ j).2 hadj
      subst he
      exact ⟨rfl, pathGraph_adj.mp ((isoP e₁).map_adj_iff.mp hadj)⟩

end Papers.arxiv_2411_00343
