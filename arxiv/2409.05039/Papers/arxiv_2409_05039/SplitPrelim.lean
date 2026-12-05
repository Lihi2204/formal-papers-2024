module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung Nguyen, Alex Scott, Paul Seymour,
   "Distant digraph domination", arXiv:2409.05039v1, https://arxiv.org/abs/2409.05039v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Kernel
public import PaperLib.Combinatorics.Digraph.Tournament

/-!
# Split Digraphs, Strong `2`-Kernels, Split Problems, and Contraction Lifting

This module formalizes the foundational definitions, structural lemmas, repaired good-vertex
existence theorem, vertex-contraction `2`-kernel lifting theorem, minimal-counterexample
non-domination theorem, and boundary sharpness / errata counterexamples from the opening half of
Section 2 (*Split digraphs*) of Tung Nguyen, Alex Scott, and Paul Seymour, *"Distant digraph
domination"* (`main.tex`, lines 124–136 and 227–317):

1. **Split partitions, split digraphs, strong `2`-kernels, problems, and pure-up vertices**:
   - `Digraph.IsSplit` and `Digraph.IsSplitDigraph`, modeling oriented digraphs partitioned into a
     stable set `S` and an induced tournament `T`, with set-complement, adjacency, induced-king,
     covering, cardinality, converse, and isomorphism-invariance APIs;
   - `Digraph.IsStrongTwoKernel`, modeling `2`-kernels `K` in which every vertex of `T` is either
     `1`-covered by `K` or `2`-covered by `K ∩ T`;
   - `Digraph.IsSplitProblem`, modeling problems `s ∈ S` for tournament vertices `v ∈ T`, together
     with the exclusion theorem `Digraph.IsSplit.not_mem_of_isStepKernel_two_of_isSplitProblem`
     (and `Digraph.not_isStrongTwoKernel_of_mem_of_isSplitProblem`) and in-neighborhood inclusion
     `Digraph.IsSplit.inNeighborSet_subset_of_isSplitProblem`;
   - `Digraph.IsPureUp`, modeling vertices with no in-neighbor in `S`.
2. **Good-vertex existence (`\label{goodvert}`) and Erratum 1 disproof**:
   - `Digraph.IsSplit.exists_adj_inNeighborSet_subset_of_not_isStrongTwoKernel` proves on arbitrary
     vertex types `V` that if `v ∈ T` belongs to no strong `2`-kernel, some `w ≠ v` adjacent to `v`
     satisfies `D.inNeighborSet w ⊆ D.inNeighborSet v` and either `w ∈ S ∧ D.IsSplitProblem S v w`
     or `w ∈ T`;
   - `Digraph.goodvertCounterexampleDigraph` and
     `Digraph.erratum_goodvert_not_exists_mem_tournament` refute the literal `w ∈ V(T) \ {v}`
     misprint on a globally sourceless `4`-vertex split digraph.
3. **Contraction lifting and minimal-counterexample non-domination (`\label{nondom}`)**:
   - `Digraph.IsSplit.exists_contracted_split_lifting_twoKernel` constructs the non-vacuous
     contraction `D'` on `{x : V // x ≠ v}` (deleting `v` and making `w` complete to
     `D.outNeighborSet v`) on arbitrary vertex types `V` and proves that `D'` inherits the split
     partition, nonemptiness of `S`, absence of sources in `S`, and lifting of every `2`-kernel of
     `D'` back to `D`, accompanied by a joint intended-domain witness on `Fin 5`;
   - `Digraph.IsSmallestSplitCounterexample` and
     `Digraph.IsSmallestSplitCounterexample.not_isSplitProblem` deduce that in a smallest
     counterexample, no tournament vertex `w ∈ T` dominating `v ∈ T` with
     `D.inNeighborSet w ⊆ D.inNeighborSet v` admits a split problem.
4. **Sharpness of `S ≠ ∅` in `\label{mainthm2}`**:
   - `Digraph.split_empty_left_fin_one_counterexample` exhibits the `1`-vertex split `(∅, univ)` on
     `Fin 1` where `S` vacuously has no sources yet every `2`-kernel has size `1 > 1 / 2`.

## Main declarations

- `Digraph.IsSplit`, `Digraph.Iso.isSplit_image_iff`, `Digraph.IsSplitDigraph`,
  `Digraph.Iso.isSplitDigraph_iff`
- `Digraph.IsStrongTwoKernel`, `Digraph.IsSplitProblem`,
  `Digraph.IsSplit.not_mem_of_isStepKernel_two_of_isSplitProblem`,
  `Digraph.not_isStrongTwoKernel_of_mem_of_isSplitProblem`, `Digraph.IsPureUp`
- `Digraph.IsSplit.exists_adj_inNeighborSet_subset_of_not_isStrongTwoKernel`,
  `Digraph.goodvertCounterexampleDigraph`, `Digraph.erratum_goodvert_not_exists_mem_tournament`
- `Digraph.IsSplit.exists_contracted_split_lifting_twoKernel`,
  `Digraph.IsSmallestSplitCounterexample`,
  `Digraph.IsSmallestSplitCounterexample.not_isSplitProblem`
- `Digraph.split_empty_left_fin_one_counterexample`

## Source correspondence

- `main.tex`:
  - Lines 128–129, 235–236 (split digraphs and splits `(S, T)`): `Digraph.IsSplit`,
    `Digraph.IsSplitDigraph`.
  - Lines 239–241 (`1`-vertex `S = ∅` exception to `\label{mainthm2}`):
    `Digraph.split_empty_left_fin_one_counterexample`.
  - Lines 248–252 (strong `2`-kernels, split problems, kernel exclusion):
    `Digraph.IsStrongTwoKernel`, `Digraph.IsSplitProblem`,
    `Digraph.IsSplit.not_mem_of_isStepKernel_two_of_isSplitProblem`,
    `Digraph.not_isStrongTwoKernel_of_mem_of_isSplitProblem`.
  - Line 434 (pure-up vertices): `Digraph.IsPureUp`.
  - `\label{goodvert}` (lines 254–268):
    `Digraph.IsSplit.exists_adj_inNeighborSet_subset_of_not_isStrongTwoKernel`.
  - `\label{nondom}` (lines 272–315):
    `Digraph.IsSplit.exists_contracted_split_lifting_twoKernel`,
    `Digraph.IsSmallestSplitCounterexample`,
    `Digraph.IsSmallestSplitCounterexample.not_isSplitProblem`.
-/

@[expose] public section

open Function Relation Digraph

namespace Papers.arxiv_2409_05039

/-! ### 1. Split Partitions, Split Digraphs, Strong `2`-Kernels, Problems, and Pure-Up Vertices -/

section SplitAndKernels
variable {V W : Type*}

/-- A pair `(S, T)` of vertex sets is a split of `D` if `D` is oriented (asymmetric), `S` and `T`
partition `Set.univ`, `S` is a stable set of `D`, and `D.induce T` is a tournament. -/
def IsSplit (D : Digraph V) (S T : Set V) : Prop :=
  D.IsOriented ∧ S ∪ T = Set.univ ∧ Disjoint S T ∧ D.IsStableSet S ∧ (D.induce T).IsTournament

lemma isSplit_def (D : Digraph V) (S T : Set V) :
    IsSplit D S T =
      (D.IsOriented ∧ S ∪ T = Set.univ ∧ Disjoint S T ∧ D.IsStableSet S ∧
        (D.induce T).IsTournament) := rfl

@[grind =] theorem isSplit_iff {D : Digraph V} {S T : Set V} :
    IsSplit D S T ↔
      D.IsOriented ∧ S ∪ T = Set.univ ∧ Disjoint S T ∧ D.IsStableSet S ∧
        (D.induce T).IsTournament := .rfl

/-- Every digraph admitting a split `(S, T)` is oriented (asymmetric). -/
theorem IsSplit.isOriented {D : Digraph V} {S T : Set V} (h : IsSplit D S T) : D.IsOriented := h.1

/-- Every digraph admitting a split `(S, T)` is loopless. -/
theorem IsSplit.isLoopless {D : Digraph V} {S T : Set V} (h : IsSplit D S T) : D.IsLoopless :=
  h.1.isLoopless

/-- The parts `S` and `T` of a split cover `Set.univ`. -/
theorem IsSplit.union_eq_univ {D : Digraph V} {S T : Set V} (h : IsSplit D S T) :
    S ∪ T = Set.univ := h.2.1

/-- The parts `S` and `T` of a split are disjoint. -/
theorem IsSplit.disjoint {D : Digraph V} {S T : Set V} (h : IsSplit D S T) : Disjoint S T :=
  h.2.2.1

/-- The left part `S` of a split `(S, T)` is a stable set of `D`. -/
theorem IsSplit.isStableSet {D : Digraph V} {S T : Set V} (h : IsSplit D S T) :
    D.IsStableSet S := h.2.2.2.1

/-- The right part `T` of a split `(S, T)` induces a tournament in `D`. -/
theorem IsSplit.isTournament_induce {D : Digraph V} {S T : Set V} (h : IsSplit D S T) :
    (D.induce T).IsTournament := h.2.2.2.2

/-- Every vertex belongs to either `S` or `T` in a split `(S, T)`. -/
theorem IsSplit.mem_or_mem {D : Digraph V} {S T : Set V} (h : IsSplit D S T) (v : V) :
    v ∈ S ∨ v ∈ T :=
  (h.union_eq_univ ▸ Set.mem_univ v : v ∈ S ∪ T)

/-- No vertex of `S` belongs to `T` in a split `(S, T)`. -/
theorem IsSplit.notMem_of_mem_left {D : Digraph V} {S T : Set V} (h : IsSplit D S T) {v : V}
    (hv : v ∈ S) : v ∉ T :=
  Set.disjoint_left.mp h.disjoint hv

/-- No vertex of `T` belongs to `S` in a split `(S, T)`. -/
theorem IsSplit.notMem_of_mem_right {D : Digraph V} {S T : Set V} (h : IsSplit D S T) {v : V}
    (hv : v ∈ T) : v ∉ S :=
  Set.disjoint_right.mp h.disjoint hv

/-- The parts `S` and `T` of a split `(S, T)` are set-theoretic complements. -/
theorem IsSplit.isCompl {D : Digraph V} {S T : Set V} (h : IsSplit D S T) : IsCompl S T :=
  ⟨h.disjoint, codisjoint_iff.mpr h.union_eq_univ⟩

/-- In a split `(S, T)`, a vertex belongs to `S` if and only if it does not belong to `T`. -/
theorem IsSplit.mem_left_iff_notMem_right {D : Digraph V} {S T : Set V} (h : IsSplit D S T)
    {v : V} : v ∈ S ↔ v ∉ T :=
  ⟨h.notMem_of_mem_left, fun hvT ↦ (h.mem_or_mem v).resolve_right hvT⟩

/-- In a split `(S, T)`, a vertex belongs to `T` if and only if it does not belong to `S`. -/
theorem IsSplit.mem_right_iff_notMem_left {D : Digraph V} {S T : Set V} (h : IsSplit D S T)
    {v : V} : v ∈ T ↔ v ∉ S :=
  ⟨h.notMem_of_mem_right, fun hvS ↦ (h.mem_or_mem v).resolve_left hvS⟩

/-- Any vertex in `S` and any vertex in `T` of a split `(S, T)` are distinct. -/
theorem IsSplit.ne_of_mem_left_of_mem_right {D : Digraph V} {S T : Set V} (h : IsSplit D S T)
    {u v : V} (hu : u ∈ S) (hv : v ∈ T) : u ≠ v :=
  fun heq ↦ h.notMem_of_mem_left hu (heq ▸ hv)

/-- Between any two distinct vertices of `T` in a split `(S, T)`, at least one directed arc is
present in `D`. -/
theorem IsSplit.adj_or_adj_of_mem_right {D : Digraph V} {S T : Set V} (h : IsSplit D S T)
    {u v : V} (hu : u ∈ T) (hv : v ∈ T) (hne : u ≠ v) : D.Adj u v ∨ D.Adj v u := by
  have hadj := h.isTournament_induce.adj_or_adj (u := ⟨u, hu⟩) (v := ⟨v, hv⟩)
    (fun heq ↦ hne (congrArg Subtype.val heq))
  exact hadj.imp induce_adj.mp induce_adj.mp

/-- Between any two distinct vertices of `T` in a split `(S, T)`, `(u, v)` is an arc of `D` if and
only if `(v, u)` is not an arc of `D`. -/
theorem IsSplit.adj_iff_not_adj_of_mem_right {D : Digraph V} {S T : Set V} (h : IsSplit D S T)
    {u v : V} (hu : u ∈ T) (hv : v ∈ T) (hne : u ≠ v) : D.Adj u v ↔ ¬ D.Adj v u :=
  ⟨h.isOriented.not_adj_symm, fun hn ↦ (h.adj_or_adj_of_mem_right hu hv hne).resolve_right hn⟩

/-- Every in-neighbor of a vertex `s ∈ S` in a split `(S, T)` lies in `T`. -/
theorem IsSplit.mem_right_of_adj_of_mem_left {D : Digraph V} {S T : Set V} (h : IsSplit D S T)
    {u s : V} (hs : s ∈ S) (hus : D.Adj u s) : u ∈ T :=
  h.mem_right_iff_notMem_left.mpr fun huS ↦ h.isStableSet huS hs hus

/-- Every out-neighbor of a vertex `s ∈ S` in a split `(S, T)` lies in `T`. -/
theorem IsSplit.mem_right_of_adj_left_of_mem_left {D : Digraph V} {S T : Set V}
    (h : IsSplit D S T) {s u : V} (hs : s ∈ S) (hsu : D.Adj s u) : u ∈ T :=
  h.mem_right_iff_notMem_left.mpr fun huS ↦ h.isStableSet hs huS hsu

/-- In a split `(S, T)`, a set `X` `k`-covers `Set.univ` if and only if it `k`-covers both `S` and
`T`. -/
theorem IsSplit.stepCovers_univ_iff {D : Digraph V} {S T X : Set V} (h : IsSplit D S T) {k : ℕ} :
    D.StepCovers k X Set.univ ↔ D.StepCovers k X S ∧ D.StepCovers k X T :=
  ⟨fun hcov ↦ ⟨hcov.mono_right (Set.subset_univ S), hcov.mono_right (Set.subset_univ T)⟩,
    fun ⟨hS, hT⟩ ↦ h.union_eq_univ ▸ hS.union hT⟩

/-- On a finite vertex type `V`, the part sizes of a split `(S, T)` sum to `Nat.card V`. -/
theorem IsSplit.ncard_add_ncard [Finite V] {D : Digraph V} {S T : Set V} (h : IsSplit D S T) :
    S.ncard + T.ncard = Nat.card V := by
  rw [← Set.ncard_union_eq h.disjoint (Set.toFinite S) (Set.toFinite T), h.union_eq_univ,
    Set.ncard_univ]

/-- Arc reversal preserves and reflects splits `(S, T)`. -/
@[simp] theorem isSplit_reverse_iff {D : Digraph V} {S T : Set V} :
    IsSplit D.reverse S T ↔ IsSplit D S T := by
  rw [isSplit_iff, isSplit_iff, isOriented_reverse_iff, isStableSet_reverse_iff,
    ← reverse_induce, isTournament_reverse_iff]

/-- Digraph isomorphisms preserve and reflect splits under set image. -/
theorem Iso.isSplit_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {S T : Set V} :
    IsSplit E (φ '' S) (φ '' T) ↔ IsSplit D S T := by
  rw [isSplit_iff, isSplit_iff, φ.isOriented_iff.symm, φ.isStableSet_image_iff,
    Set.disjoint_image_iff φ.injective, ← Set.image_union,
    (φ.induce (S := T) (T := φ '' T) rfl).isTournament_iff.symm]
  have huniv : φ '' (S ∪ T) = Set.univ ↔ S ∪ T = Set.univ := by
    refine ⟨fun h ↦ Set.eq_univ_iff_forall.mpr fun x ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨y, hy, hyx⟩ := Set.eq_univ_iff_forall.mp h (φ x)
      exact φ.injective hyx ▸ hy
    · rw [h, Set.image_univ_of_surjective φ.surjective]
  rw [huniv]

/-- A digraph `D` is a split digraph if its vertex set admits a split `(S, T)` into a stable set
and an induced tournament (with `D` oriented). -/
def IsSplitDigraph (D : Digraph V) : Prop := ∃ S T : Set V, IsSplit D S T

lemma isSplitDigraph_def (D : Digraph V) :
    IsSplitDigraph D = ∃ S T : Set V, IsSplit D S T := rfl

@[grind =] theorem isSplitDigraph_iff {D : Digraph V} :
    IsSplitDigraph D ↔ ∃ S T : Set V, IsSplit D S T := .rfl

/-- Any explicit split `(S, T)` witnesses that `D` is a split digraph. -/
theorem IsSplit.isSplitDigraph {D : Digraph V} {S T : Set V} (h : IsSplit D S T) :
    IsSplitDigraph D := ⟨S, T, h⟩

/-- Every split digraph is oriented (asymmetric). -/
theorem IsSplitDigraph.isOriented {D : Digraph V} (h : IsSplitDigraph D) : D.IsOriented :=
  let ⟨_, _, hST⟩ := h; hST.isOriented

/-- Every split digraph is loopless. -/
theorem IsSplitDigraph.isLoopless {D : Digraph V} (h : IsSplitDigraph D) : D.IsLoopless :=
  h.isOriented.isLoopless

/-- The empty digraph `⊥` is a split digraph, witnessed by `(Set.univ, ∅)`. -/
@[simp] theorem isSplitDigraph_bot : IsSplitDigraph (⊥ : Digraph V) := by
  refine ⟨Set.univ, ∅, isOriented_bot, Set.univ_union ∅, Set.disjoint_empty Set.univ,
    isStableSet_bot Set.univ, isTournament_iff_isLoopless_and_forall_ne.mpr
      ⟨isLoopless_bot.induce ∅, fun u ↦ u.2.elim⟩⟩

/-- Arc reversal preserves and reflects split digraphs. -/
@[simp] theorem isSplitDigraph_reverse_iff {D : Digraph V} :
    IsSplitDigraph D.reverse ↔ IsSplitDigraph D := by
  simp only [isSplitDigraph_iff, isSplit_reverse_iff]

/-- Digraph isomorphisms preserve and reflect the split-digraph property. -/
theorem Iso.isSplitDigraph_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    IsSplitDigraph D ↔ IsSplitDigraph E :=
  ⟨fun ⟨S, T, h⟩ ↦ ⟨φ '' S, φ '' T, (Iso.isSplit_image_iff φ).mpr h⟩,
    fun ⟨S, T, h⟩ ↦ ⟨φ.symm '' S, φ.symm '' T, (Iso.isSplit_image_iff φ.symm).mpr h⟩⟩

/-- A `2`-kernel `K` of `D` is strong with respect to `T` if every vertex `v ∈ T` is either
`1`-covered by `K` or `2`-covered by `K ∩ T`. -/
def IsStrongTwoKernel (D : Digraph V) (T K : Set V) : Prop :=
  D.IsStepKernel 2 K ∧ ∀ ⦃v⦄, v ∈ T → D.StepCovers 1 K {v} ∨ D.StepCovers 2 (K ∩ T) {v}

lemma isStrongTwoKernel_def (D : Digraph V) (T K : Set V) :
    IsStrongTwoKernel D T K =
      (D.IsStepKernel 2 K ∧
        ∀ ⦃v⦄, v ∈ T → D.StepCovers 1 K {v} ∨ D.StepCovers 2 (K ∩ T) {v}) := rfl

@[grind =] theorem isStrongTwoKernel_iff {D : Digraph V} {T K : Set V} :
    IsStrongTwoKernel D T K ↔
      D.IsStepKernel 2 K ∧
        ∀ ⦃v⦄, v ∈ T → D.StepCovers 1 K {v} ∨ D.StepCovers 2 (K ∩ T) {v} := .rfl

/-- Every strong `2`-kernel with respect to `T` is a `2`-kernel of `D`. -/
theorem IsStrongTwoKernel.isStepKernel {D : Digraph V} {T K : Set V}
    (h : IsStrongTwoKernel D T K) : D.IsStepKernel 2 K := h.1

/-- Every strong `2`-kernel with respect to `T` is a stable set of `D`. -/
theorem IsStrongTwoKernel.isStableSet {D : Digraph V} {T K : Set V}
    (h : IsStrongTwoKernel D T K) : D.IsStableSet K := h.1.isStableSet

/-- Every strong `2`-kernel with respect to `T` `2`-step covers `Set.univ`. -/
theorem IsStrongTwoKernel.stepCovers {D : Digraph V} {T K : Set V}
    (h : IsStrongTwoKernel D T K) : D.StepCovers 2 K Set.univ := h.1.stepCovers

/-- In a split `(S, T)`, any stable set `K` containing `v ∈ T` meets `T` exclusively at `v`. -/
theorem IsSplit.inter_right_eq_singleton_of_isStableSet {D : Digraph V} {S T K : Set V}
    (hST : IsSplit D S T) (hst : D.IsStableSet K) {v : V} (hvT : v ∈ T) (hvK : v ∈ K) :
    K ∩ T = {v} := by
  refine Set.Subset.antisymm (fun x ⟨hxK, hxT⟩ ↦ Set.mem_singleton_iff.mpr ?_)
    (Set.singleton_subset_iff.mpr ⟨hvK, hvT⟩)
  by_contra hne
  rcases hST.adj_or_adj_of_mem_right hxT hvT hne with hxv | hvx
  exacts [hst hxK hvK hxv, hst hvK hxK hvx]

/-- In a split `(S, T)`, every vertex `x ≠ v` of a stable set `K` containing `v ∈ T` lies in `S`
and is non-adjacent to `v` in both directions. -/
theorem IsSplit.mem_left_and_not_adj_of_mem_isStableSet_of_ne {D : Digraph V} {S T K : Set V}
    (hST : IsSplit D S T) (hst : D.IsStableSet K) {v x : V} (hvT : v ∈ T) (hvK : v ∈ K)
    (hxK : x ∈ K) (hxv : x ≠ v) : x ∈ S ∧ ¬ D.Adj v x ∧ ¬ D.Adj x v := by
  have hxT : x ∉ T := fun hxT ↦ hxv <| Set.mem_singleton_iff.mp <|
    hST.inter_right_eq_singleton_of_isStableSet hst hvT hvK ▸ ⟨hxK, hxT⟩
  exact ⟨hST.mem_left_iff_notMem_right.mpr hxT, hst hvK hxK, hst hxK hvK⟩

/-- A vertex `s` is a split problem for `v` with respect to `S` in `D` if `s ∈ S`, `D.Adj s v`
(`v` is adjacent from `s`), `{v}` does not `2`-cover `{s}`, and no non-neighbor of `v` in `S`
`2`-covers `{s}`. -/
def IsSplitProblem (D : Digraph V) (S : Set V) (v s : V) : Prop :=
  s ∈ S ∧ D.Adj s v ∧ ¬ D.StepCovers 2 {v} {s} ∧
    ∀ ⦃u⦄, u ∈ S → ¬ D.Adj v u → ¬ D.Adj u v → ¬ D.StepCovers 2 {u} {s}

lemma isSplitProblem_def (D : Digraph V) (S : Set V) (v s : V) :
    IsSplitProblem D S v s =
      (s ∈ S ∧ D.Adj s v ∧ ¬ D.StepCovers 2 {v} {s} ∧
        ∀ ⦃u⦄, u ∈ S → ¬ D.Adj v u → ¬ D.Adj u v → ¬ D.StepCovers 2 {u} {s}) := rfl

@[grind =] theorem isSplitProblem_iff {D : Digraph V} {S : Set V} {v s : V} :
    IsSplitProblem D S v s ↔
      s ∈ S ∧ D.Adj s v ∧ ¬ D.StepCovers 2 {v} {s} ∧
        ∀ ⦃u⦄, u ∈ S → ¬ D.Adj v u → ¬ D.Adj u v → ¬ D.StepCovers 2 {u} {s} := .rfl

/-- Every split problem `s` for `v` belongs to `S`. -/
theorem IsSplitProblem.mem {D : Digraph V} {S : Set V} {v s : V}
    (h : IsSplitProblem D S v s) : s ∈ S := h.1

/-- Every split problem `s` for `v` has a directed arc `(s, v)` to `v`. -/
theorem IsSplitProblem.adj {D : Digraph V} {S : Set V} {v s : V}
    (h : IsSplitProblem D S v s) : D.Adj s v := h.2.1

/-- If `s` is a split problem for `v`, then `{v}` does not `2`-step cover `{s}`. -/
theorem IsSplitProblem.not_stepCovers_singleton {D : Digraph V} {S : Set V} {v s : V}
    (h : IsSplitProblem D S v s) : ¬ D.StepCovers 2 {v} {s} := h.2.2.1

/-- If `s` is a split problem for `v`, then no non-neighbor `u ∈ S` of `v` `2`-step covers `{s}`.
-/
theorem IsSplitProblem.not_stepCovers_of_mem_of_not_adj {D : Digraph V} {S : Set V} {v s u : V}
    (h : IsSplitProblem D S v s) (hu : u ∈ S) (hvu : ¬ D.Adj v u) (huv : ¬ D.Adj u v) :
    ¬ D.StepCovers 2 {u} {s} :=
  h.2.2.2 hu hvu huv

/-- In a split `(S, T)`, if `s` is a split problem for `v ∈ T`, then every in-neighbor of `s` is
also an in-neighbor of `v`. -/
theorem IsSplit.inNeighborSet_subset_of_isSplitProblem {D : Digraph V} {S T : Set V}
    (hST : IsSplit D S T) {v s : V} (hv : v ∈ T) (hprob : IsSplitProblem D S v s) :
    D.inNeighborSet s ⊆ D.inNeighborSet v := by
  intro u hus
  rw [mem_inNeighborSet_iff] at hus ⊢
  have huT : u ∈ T := hST.mem_right_of_adj_of_mem_left hprob.mem hus
  have huv_ne : u ≠ v := fun heq ↦ hprob.not_stepCovers_singleton <|
    stepCovers_two_iff.mpr fun _ hy ↦
      (Set.mem_singleton_iff.mp hy) ▸ .inr (.inl ⟨v, Set.mem_singleton v, heq ▸ hus⟩)
  exact (hST.adj_or_adj_of_mem_right huT hv huv_ne).resolve_right fun hvu ↦
    hprob.not_stepCovers_singleton <| stepCovers_two_iff.mpr fun _ hy ↦
      (Set.mem_singleton_iff.mp hy) ▸ .inr (.inr ⟨v, Set.mem_singleton v, u, hvu, hus⟩)

/-- In a split `(S, T)`, if `v ∈ T` has a split problem `s`, then `v` belongs to no `2`-kernel of
`D`. -/
theorem IsSplit.not_mem_of_isStepKernel_two_of_isSplitProblem {D : Digraph V} {S T K : Set V}
    (hST : IsSplit D S T) {v s : V} (hv : v ∈ T) (hprob : IsSplitProblem D S v s)
    (hK : D.IsStepKernel 2 K) : v ∉ K := by
  intro hvK
  obtain ⟨x, hxK, hxs⟩ := hK.stepCovers (Set.mem_univ s)
  have hx_cov : D.StepCovers 2 {x} {s} :=
    stepCovers_iff.mpr fun _ hy ↦ ⟨x, Set.mem_singleton x, (Set.mem_singleton_iff.mp hy) ▸ hxs⟩
  by_cases hxv : x = v
  · exact hprob.not_stepCovers_singleton (hxv ▸ hx_cov)
  · obtain ⟨hxS, hvx, hxv_adj⟩ :=
      hST.mem_left_and_not_adj_of_mem_isStableSet_of_ne hK.isStableSet hv hvK hxK hxv
    exact hprob.not_stepCovers_of_mem_of_not_adj hxS hvx hxv_adj hx_cov

/-- In a split `(S, T)`, if `v ∈ T` belongs to `K` and has a split problem `s`, then `K` is not a
strong `2`-kernel with respect to `T`. -/
theorem not_isStrongTwoKernel_of_mem_of_isSplitProblem {D : Digraph V} {S T K : Set V}
    (hST : IsSplit D S T) {v s : V} (hv : v ∈ T) (hvK : v ∈ K) (hprob : IsSplitProblem D S v s) :
    ¬ IsStrongTwoKernel D T K :=
  fun hstrong ↦ hST.not_mem_of_isStepKernel_two_of_isSplitProblem hv hprob hstrong.isStepKernel hvK

/-- A vertex `v` is pure-up with respect to `S` in `D` if `v` has no in-neighbor in `S`. -/
def IsPureUp (D : Digraph V) (S : Set V) (v : V) : Prop := ∀ ⦃s⦄, s ∈ S → ¬ D.Adj s v

lemma isPureUp_def (D : Digraph V) (S : Set V) (v : V) :
    IsPureUp D S v = ∀ ⦃s⦄, s ∈ S → ¬ D.Adj s v := rfl

@[simp, grind =] theorem isPureUp_iff {D : Digraph V} {S : Set V} {v : V} :
    IsPureUp D S v ↔ ∀ ⦃s⦄, s ∈ S → ¬ D.Adj s v := .rfl

/-- No vertex admitting a split problem with respect to `S` is pure-up with respect to `S`. -/
theorem IsSplitProblem.not_isPureUp {D : Digraph V} {S : Set V} {v s : V}
    (h : IsSplitProblem D S v s) : ¬ IsPureUp D S v :=
  fun hp ↦ hp h.mem h.adj

/-- A vertex `v` is pure-up with respect to `S` if and only if `S` is disjoint from
`D.inNeighborSet v`. -/
theorem isPureUp_iff_disjoint_inNeighborSet {D : Digraph V} {S : Set V} {v : V} :
    IsPureUp D S v ↔ Disjoint S (D.inNeighborSet v) := by
  rw [isPureUp_iff, Set.disjoint_left]
  simp only [mem_inNeighborSet_iff]

/-- Every finite nonempty subset `P ⊆ T` of the tournament part of a split `(S, T)` contains a
vertex `p ∈ P` that `2`-step covers `P` in `D` (via Maurer's king theorem on `D.induce P`). -/
theorem IsSplit.exists_mem_stepCovers_two_of_subset_right [Finite V] {D : Digraph V} {S T P : Set V}
    (hST : IsSplit D S T) (hPT : P ⊆ T) (hP : P.Nonempty) :
    ∃ p ∈ P, D.StepCovers 2 {p} P := by
  have : Nonempty P := hP.to_subtype
  have hsub_iso : (D.induce P).Iso ((D.induce T).induce {x : T | x.1 ∈ P}) :=
    { toFun := fun x ↦ ⟨⟨x.1, hPT x.2⟩, x.2⟩
      invFun := fun y ↦ ⟨y.1.1, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by intro a b; simp only [induce_adj]; rfl }
  have hP_tourn : (D.induce P).IsTournament :=
    hsub_iso.isTournament_iff.mpr (hST.isTournament_induce.induce _)
  obtain ⟨p, hp⟩ := hP_tourn.exists_isKing
  refine ⟨p.1, p.2, stepCovers_two_iff.mpr fun w hw ↦ ?_⟩
  rcases isKing_iff.mp hp ⟨w, hw⟩ with heq | hadj | ⟨u, hpu, huw⟩
  exacts [.inl (congrArg Subtype.val heq),
    .inr (.inl ⟨p.1, Set.mem_singleton p.1, induce_adj.mp hadj⟩),
    .inr (.inr ⟨p.1, Set.mem_singleton p.1, u.1, induce_adj.mp hpu, induce_adj.mp huw⟩)]

end SplitAndKernels

/-! ### 2. Good-Vertex Existence (`\label{goodvert}`) and Erratum 1 Disproof -/

section GoodVertex
variable {V : Type*}

/-- If `(S, T)` is a split of `D`, `v ∈ T`, and `v` belongs to no strong `2`-kernel with respect to
`T`, then there exists `w ≠ v` adjacent to `v` (`D.Adj w v`) such that
`D.inNeighborSet w ⊆ D.inNeighborSet v` and either `w ∈ S` is a split problem for `v` or `w ∈ T`. -/
theorem IsSplit.exists_adj_inNeighborSet_subset_of_not_isStrongTwoKernel {D : Digraph V}
    {S T : Set V} (hST : IsSplit D S T) {v : V} (hv : v ∈ T)
    (hno : ∀ K : Set V, v ∈ K → ¬ IsStrongTwoKernel D T K) :
    ∃ w : V, w ≠ v ∧ D.Adj w v ∧ D.inNeighborSet w ⊆ D.inNeighborSet v ∧
      ((w ∈ S ∧ IsSplitProblem D S v w) ∨ w ∈ T) := by
  let S₀ : Set V := {u ∈ S | ¬ D.Adj v u ∧ ¬ D.Adj u v}
  let K₀ : Set V := insert v S₀
  have hvK₀ : v ∈ K₀ := Set.mem_insert v S₀
  have hstK₀ : D.IsStableSet K₀ := by
    intro a ha b hb hab
    rcases ha with rfl | ⟨haS, -, hav⟩ <;> rcases hb with rfl | ⟨hbS, hvb, -⟩
    exacts [hST.isLoopless.not_adj_self _ hab, hvb hab, hav hab, hST.isStableSet haS hbS hab]
  have hinter : K₀ ∩ T = {v} := hST.inter_right_eq_singleton_of_isStableSet hstK₀ hv hvK₀
  have hnot_strong := hno K₀ hvK₀
  have hv_one_le : ∀ {x : V}, D.Adj v x → D.StepCovers 2 {v} {x} := fun hvx ↦
    stepCovers_two_iff.mpr fun _ hy ↦
      (Set.mem_singleton_iff.mp hy) ▸ .inr (.inl ⟨v, Set.mem_singleton v, hvx⟩)
  have hv_two_le : ∀ {u x : V}, D.Adj v u → D.Adj u x → D.StepCovers 2 {v} {x} :=
    fun {u _} hvu hux ↦ stepCovers_two_iff.mpr fun _ hy ↦
      (Set.mem_singleton_iff.mp hy) ▸ .inr (.inr ⟨v, Set.mem_singleton v, u, hvu, hux⟩)
  by_cases hT_strong : ∀ ⦃x⦄, x ∈ T → D.StepCovers 1 K₀ {x} ∨ D.StepCovers 2 (K₀ ∩ T) {x}
  · have hcovT : D.StepCovers 2 K₀ T := by
      intro x hxT
      rcases hT_strong hxT with h1 | h2
      · exact (h1.mono_deg (by omega : 1 ≤ 2)) (Set.mem_singleton x)
      · exact (h2.mono_left Set.inter_subset_left) (Set.mem_singleton x)
    have hnot_cov_S : ¬ D.StepCovers 2 K₀ S := fun hcovS ↦
      hnot_strong ⟨⟨hstK₀, (hST.stepCovers_univ_iff).mpr ⟨hcovS, hcovT⟩⟩, hT_strong⟩
    rw [stepCovers_iff] at hnot_cov_S
    push Not at hnot_cov_S
    obtain ⟨w, hwS, hnw⟩ := hnot_cov_S
    have hnw_K₀ : ¬ D.StepCovers 2 K₀ {w} := fun hcov ↦
      let ⟨x, hx, hle⟩ := hcov (Set.mem_singleton w); lt_irrefl _ ((hnw x hx).trans_le' hle)
    have hnw_v : ¬ D.StepCovers 2 {v} {w} := fun hcov ↦
      hnw_K₀ (hcov.mono_left (Set.singleton_subset_iff.mpr hvK₀))
    have hnvw : ¬ D.Adj v w := fun hvw ↦ hnw_v (hv_one_le hvw)
    have hwv : D.Adj w v := by
      by_contra hnwv
      have hwK₀ : w ∈ K₀ := .inr ⟨hwS, hnvw, hnwv⟩
      exact hnw_K₀ ((stepCovers_self D 2 {w}).mono_left (Set.singleton_subset_iff.mpr hwK₀))
    have hprob : IsSplitProblem D S v w :=
      ⟨hwS, hwv, hnw_v, fun u huS hvu huv hcov ↦
        hnw_K₀ (hcov.mono_left (Set.singleton_subset_iff.mpr (.inr ⟨huS, hvu, huv⟩)))⟩
    exact ⟨w, hST.ne_of_mem_left_of_mem_right hwS hv, hwv,
      hST.inNeighborSet_subset_of_isSplitProblem hv hprob, .inl ⟨hwS, hprob⟩⟩
  · push Not at hT_strong
    obtain ⟨w, hwT, hnw1, hnw2⟩ := hT_strong
    rw [hinter] at hnw2
    have hwv_ne : w ≠ v := fun heq ↦ hnw2 (heq ▸ stepCovers_self D 2 {w})
    have hnvw : ¬ D.Adj v w := fun hvw ↦ hnw2 (hv_one_le hvw)
    have hwv : D.Adj w v := (hST.adj_or_adj_of_mem_right hwT hv hwv_ne).resolve_right hnvw
    refine ⟨w, hwv_ne, hwv, fun u huw ↦ ?_, .inr hwT⟩
    rw [mem_inNeighborSet_iff] at huw ⊢
    rcases hST.mem_or_mem u with huS | huT
    · have hu_not_K₀ : u ∉ K₀ := fun huK₀ ↦ hnw1 <| stepCovers_one_iff.mpr fun _ hy ↦
        (Set.mem_singleton_iff.mp hy) ▸ mem_closedOutImage_iff.mpr (.inr ⟨u, huK₀, huw⟩)
      have hnvu : ¬ D.Adj v u := fun hvu ↦ hnw2 (hv_two_le hvu huw)
      by_contra hnuv
      exact hu_not_K₀ (.inr ⟨huS, hnvu, hnuv⟩)
    · have huv_ne : u ≠ v := fun heq ↦ hnvw (heq ▸ huw)
      exact (hST.adj_or_adj_of_mem_right huT hv huv_ne).resolve_right fun hvu ↦
        hnw2 (hv_two_le hvu huw)

/-- The `4`-vertex sourceless split digraph on `Fin 4` with arcs `(1, 0)`, `(0, 3)`, `(3, 1)`,
`(1, 2)`, and `(2, 0)`, partitioning `Fin 4` into `S = {2, 3}` and `T = {0, 1}` and refuting the
literal `w ∈ V(T) \ {v}` misprint in the source's good-vertex statement. -/
def goodvertCounterexampleDigraph : Digraph (Fin 4) where
  Adj u v :=
    (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)

lemma goodvertCounterexampleDigraph_def :
    goodvertCounterexampleDigraph =
      ⟨fun u v ↦
        (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨
          (u = 2 ∧ v = 0)⟩ := rfl

@[simp, grind =] theorem goodvertCounterexampleDigraph_adj (u v : Fin 4) :
    goodvertCounterexampleDigraph.Adj u v ↔
      (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨
        (u = 2 ∧ v = 0) := .rfl

private lemma isSplit_goodvertCounterexampleDigraph :
    IsSplit goodvertCounterexampleDigraph ({2, 3} : Set (Fin 4)) ({0, 1} : Set (Fin 4)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [isOriented_iff]
    intro u v
    fin_cases u <;> fin_cases v <;> simp [goodvertCounterexampleDigraph_adj]
  · ext x; fin_cases x <;> simp
  · rw [Set.disjoint_left]; intro x; fin_cases x <;> simp
  · rw [isStableSet_iff]
    intro u hu v hv
    fin_cases u <;> fin_cases v <;> simp_all [goodvertCounterexampleDigraph_adj]
  · rw [isTournament_iff_isLoopless_and_forall_ne]
    refine ⟨?_, ?_⟩
    · rw [isLoopless_iff]
      rintro ⟨u, hu⟩
      fin_cases u <;> simp [induce_adj, goodvertCounterexampleDigraph_adj]
    · rintro ⟨u, hu | hu⟩ ⟨v, hv | hv⟩ hne <;> subst u <;> subst v <;>
        simp_all [Subtype.ext_iff, induce_adj, goodvertCounterexampleDigraph_adj]

private lemma isSplitProblem_goodvertCounterexampleDigraph :
    IsSplitProblem goodvertCounterexampleDigraph ({2, 3} : Set (Fin 4)) 0 2 := by
  refine ⟨by simp, by simp, ?_, ?_⟩
  · rw [stepCovers_two_iff]
    rintro h
    rcases h 2 (Set.mem_singleton 2) with h0 | ⟨x, hx, hx2⟩ | ⟨x, hx, u, hxu, hu2⟩
    · simp at h0
    · rw [Set.mem_singleton_iff] at hx; subst hx; simp at hx2
    · rw [Set.mem_singleton_iff] at hx; subst hx
      fin_cases u <;> simp_all [goodvertCounterexampleDigraph_adj]
  · intro u hu h0u hu0
    fin_cases u <;> simp_all [goodvertCounterexampleDigraph_adj]

/-- Disproof of the literal `w ∈ V(T) \ {v}` misprint in the source's good-vertex statement:
`goodvertCounterexampleDigraph` has split `({2, 3}, {0, 1})` with `{2, 3}` nonempty, has no sources
anywhere in `Fin 4`, satisfies `0 ∈ {0, 1}`, admits neither a `2`-kernel nor a strong `2`-kernel
containing `0`, yet has no `w ∈ {0, 1} \ {0}` adjacent to `0` with
`inNeighborSet w ⊆ inNeighborSet 0`. -/
theorem erratum_goodvert_not_exists_mem_tournament :
    IsSplit goodvertCounterexampleDigraph ({2, 3} : Set (Fin 4)) ({0, 1} : Set (Fin 4)) ∧
      ({2, 3} : Set (Fin 4)).Nonempty ∧
      (∀ x : Fin 4, ¬ goodvertCounterexampleDigraph.IsSource x) ∧
      (0 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) ∧
      (∀ K : Set (Fin 4), (0 : Fin 4) ∈ K →
        ¬ goodvertCounterexampleDigraph.IsStepKernel 2 K ∧
          ¬ IsStrongTwoKernel goodvertCounterexampleDigraph {0, 1} K) ∧
      ¬ ∃ w ∈ ({0, 1} : Set (Fin 4)) \ {0},
          goodvertCounterexampleDigraph.Adj w 0 ∧
            goodvertCounterexampleDigraph.inNeighborSet w ⊆
              goodvertCounterexampleDigraph.inNeighborSet 0 := by
  have hST := isSplit_goodvertCounterexampleDigraph
  have hprob := isSplitProblem_goodvertCounterexampleDigraph
  refine ⟨hST, ⟨2, by simp⟩, ?_, by simp, ?_, ?_⟩
  · intro x hx
    rw [isSource_iff] at hx
    fin_cases x
    exacts [hx 1 (by simp), hx 3 (by simp), hx 1 (by simp), hx 0 (by simp)]
  · intro K h0K
    exact ⟨fun hK ↦ hST.not_mem_of_isStepKernel_two_of_isSplitProblem (by simp) hprob hK h0K,
      not_isStrongTwoKernel_of_mem_of_isSplitProblem hST (by simp) h0K hprob⟩
  · rintro ⟨w, ⟨hwT, hw0⟩, -, hsub⟩
    have hw1 : w = 1 := by fin_cases w <;> simp_all
    subst hw1
    have h3 : (3 : Fin 4) ∈ goodvertCounterexampleDigraph.inNeighborSet 0 :=
      hsub (show (3 : Fin 4) ∈ goodvertCounterexampleDigraph.inNeighborSet 1 by simp)
    simp at h3

end GoodVertex

/-! ### 3. Contraction Lifting and Minimal-Counterexample Non-Domination (`\label{nondom}`) -/

section ContractionAndNonDom
universe u

/-- Vertex-deletion and out-neighborhood contraction digraph on `{x : V // x ≠ v}`, deleting `v`
and adding all arcs from `w` to `D.outNeighborSet v`. -/
private def contractedSplitDigraph {V : Type*} (D : Digraph V) (v w : V) :
    Digraph {x : V // x ≠ v} where
  Adj x y := D.Adj x.1 y.1 ∨ (x.1 = w ∧ D.Adj v y.1)

private lemma contractedSplitDigraph_adj_eq_of_mem_right {V : Type*} {D : Digraph V}
    {S T : Set V} (hST : IsSplit D S T) {v w : V} (hw : w ∈ T) (hwv : D.Adj w v)
    (hin : D.inNeighborSet w ⊆ D.inNeighborSet v)
    {x y : {x : V // x ≠ v}} (hyT : y.1 ∈ T) :
    (contractedSplitDigraph D v w).Adj x y ↔ D.Adj x.1 y.1 := by
  refine ⟨fun hadj ↦ hadj.elim id fun ⟨hxw, hvy⟩ ↦ ?_, Or.inl⟩
  have hnyv : ¬ D.Adj y.1 v := hST.isOriented.not_adj_symm hvy
  have hnyw : ¬ D.Adj y.1 w := fun hyw ↦ hnyv (hin hyw)
  have hwy_ne : w ≠ y.1 := fun heq ↦ hnyv (heq ▸ hwv)
  exact hxw.symm ▸ (hST.adj_or_adj_of_mem_right hw hyT hwy_ne).resolve_right hnyw

private lemma isSplit_contractedSplitDigraph {V : Type*} {D : Digraph V} {S T : Set V}
    (hST : IsSplit D S T) {v w : V} (hw : w ∈ T) (hwv : D.Adj w v)
    (hin : D.inNeighborSet w ⊆ D.inNeighborSet v) :
    IsSplit (contractedSplitDigraph D v w) (Subtype.val ⁻¹' S) (Subtype.val ⁻¹' T) := by
  have hnvw : ¬ D.Adj v w := hST.isOriented.not_adj_symm hwv
  have hnot_in_w_of_out_v : ∀ {z : V}, D.Adj v z → ¬ D.Adj z w :=
    fun hvz hzw ↦ hST.isOriented.not_adj_symm hvz (hin hzw)
  have hor : (contractedSplitDigraph D v w).IsOriented := by
    rw [isOriented_iff]
    rintro x y (hxy | ⟨hxw, hvy⟩) (hyx | ⟨hyw, hvx⟩)
    exacts [hST.isOriented.not_adj_symm hxy hyx,
      hnot_in_w_of_out_v hvx (hyw ▸ hxy),
      hnot_in_w_of_out_v hvy (hxw ▸ hyx),
      hnvw (hyw ▸ hvy)]
  refine ⟨hor, ?_, hST.disjoint.preimage Subtype.val, ?_, ?_⟩
  · ext x; exact ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ hST.mem_or_mem x.1⟩
  · rw [isStableSet_iff]
    rintro x hxS y hyS (hxy | ⟨hxw, -⟩)
    exacts [hST.isStableSet hxS hyS hxy, hST.notMem_of_mem_right hw (hxw ▸ hxS)]
  · rw [isTournament_iff_isLoopless_and_forall_ne]
    refine ⟨hor.isLoopless.induce _, fun a b hne ↦ ?_⟩
    rw [induce_adj, induce_adj,
      contractedSplitDigraph_adj_eq_of_mem_right hST hw hwv hin a.2,
      contractedSplitDigraph_adj_eq_of_mem_right hST hw hwv hin b.2]
    exact hST.adj_iff_not_adj_of_mem_right a.2 b.2 fun heq ↦
      hne (Subtype.ext (Subtype.ext heq))

/-- **Non-vacuous contraction and `2`-kernel lifting theorem**: given a split `(S, T)` of `D` on an
arbitrary vertex type `V` with `S` nonempty and sourceless in `D`, tournament vertices `v, w ∈ T`
with `D.Adj w v` and `D.inNeighborSet w ⊆ D.inNeighborSet v`, and a split problem `s` for `w`, the
digraph `D'` on `{x : V // x ≠ v}` obtained by deleting `v` and making `w` complete to
`D.outNeighborSet v` satisfies:
1. `(Subtype.val ⁻¹' S, Subtype.val ⁻¹' T)` is a split of `D'`;
2. `Subtype.val ⁻¹' S` is nonempty;
3. no vertex of `Subtype.val ⁻¹' S` is a source in `D'`;
4. every `2`-kernel `K'` of `D'` lifts via `Subtype.val '' K'` to a `2`-kernel of `D`. -/
theorem IsSplit.exists_contracted_split_lifting_twoKernel {V : Type*} {D : Digraph V}
    {S T : Set V} (hST : IsSplit D S T) (hS : S.Nonempty) (hnsrc : ∀ s ∈ S, ¬ D.IsSource s)
    {v w s : V} (hv : v ∈ T) (hw : w ∈ T) (hwv : D.Adj w v)
    (hin : D.inNeighborSet w ⊆ D.inNeighborSet v) (hprob : IsSplitProblem D S w s) :
    ∃ D' : Digraph {x : V // x ≠ v},
      (∀ x y : {x : V // x ≠ v}, D'.Adj x y ↔ D.Adj x.1 y.1 ∨ (x.1 = w ∧ D.Adj v y.1)) ∧
        IsSplit D' (Subtype.val ⁻¹' S) (Subtype.val ⁻¹' T) ∧
        (Subtype.val ⁻¹' S : Set {x : V // x ≠ v}).Nonempty ∧
        (∀ x ∈ (Subtype.val ⁻¹' S : Set {x : V // x ≠ v}), ¬ D'.IsSource x) ∧
        ∀ K' : Set {x : V // x ≠ v},
          D'.IsStepKernel 2 K' → D.IsStepKernel 2 (Subtype.val '' K') := by
  let U := {x : V // x ≠ v}
  let D' : Digraph U := contractedSplitDigraph D v w
  have hw_ne_v : w ≠ v := hST.isLoopless.ne_of_adj hwv
  let w' : U := ⟨w, hw_ne_v⟩
  have hD'_split : IsSplit D' (Subtype.val ⁻¹' S) (Subtype.val ⁻¹' T) :=
    isSplit_contractedSplitDigraph hST hw hwv hin
  have hS'_ne : (Subtype.val ⁻¹' S : Set U).Nonempty := by
    obtain ⟨s₀, hs₀⟩ := hS
    exact ⟨⟨s₀, hST.ne_of_mem_left_of_mem_right hs₀ hv⟩, hs₀⟩
  have hnsrc' : ∀ x ∈ (Subtype.val ⁻¹' S : Set U), ¬ D'.IsSource x := by
    intro x hxS hx_src
    have hnot := hnsrc x.1 hxS
    rw [isSource_iff] at hnot
    push Not at hnot
    obtain ⟨u, hux⟩ := hnot
    by_cases huv : u = v
    · exact hx_src w' (.inr ⟨rfl, huv ▸ hux⟩)
    · exact hx_src ⟨u, huv⟩ (.inl hux)
  refine ⟨D', fun _ _ ↦ .rfl, hD'_split, hS'_ne, hnsrc', fun K' hK' ↦ ?_⟩
  have hstK : D.IsStableSet (Subtype.val '' K') := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    exact hK'.isStableSet hx hy (.inl hxy)
  have hnvs : ¬ D.Adj v s := hST.isOriented.not_adj_symm (hin hprob.adj)
  let s' : U := ⟨s, hST.ne_of_mem_left_of_mem_right hprob.mem hv⟩
  have hs'_adj_iff : ∀ {z : U}, D'.Adj z s' ↔ D.Adj z.1 s :=
    ⟨fun h ↦ h.elim id fun ⟨_, hvs⟩ ↦ (hnvs hvs).elim, Or.inl⟩
  have hw'_adj_in : ∀ {z : U}, D'.Adj z w' → D.Adj z.1 w :=
    fun h ↦ h.elim id fun ⟨_, hvw⟩ ↦ (hST.isOriented.not_adj_symm hwv hvw).elim
  have hw'_not_K' : w' ∉ K' := by
    intro hwK'
    have hs_cov : ∃ x ∈ K', D.StepCovers 2 {x.1} {s} := by
      rcases (stepCovers_two_iff.mp hK'.stepCovers) s' (Set.mem_univ s') with
        hsK' | ⟨x, hxK', hxs'⟩ | ⟨x, hxK', b, hxb, hbs'⟩
      · exact ⟨s', hsK', stepCovers_self D 2 {s}⟩
      · exact ⟨x, hxK', stepCovers_two_iff.mpr fun _ hy ↦
          (Set.mem_singleton_iff.mp hy) ▸ .inr (.inl ⟨x.1, Set.mem_singleton x.1,
            hs'_adj_iff.mp hxs'⟩)⟩
      · have hbs : D.Adj b.1 s := hs'_adj_iff.mp hbs'
        have hbT : b.1 ∈ T := hST.mem_right_of_adj_of_mem_left hprob.mem hbs
        have hxbD : D.Adj x.1 b.1 :=
          (contractedSplitDigraph_adj_eq_of_mem_right hST hw hwv hin hbT).mp hxb
        exact ⟨x, hxK', stepCovers_two_iff.mpr fun _ hy ↦
          (Set.mem_singleton_iff.mp hy) ▸ .inr (.inr ⟨x.1, Set.mem_singleton x.1, b.1,
            hxbD, hbs⟩)⟩
    obtain ⟨x, hxK', hx_cov⟩ := hs_cov
    by_cases hxw : x.1 = w
    · exact hprob.not_stepCovers_singleton (hxw ▸ hx_cov)
    · have ⟨hxS', hwx, hxw_adj⟩ :=
        hD'_split.mem_left_and_not_adj_of_mem_isStableSet_of_ne hK'.isStableSet hw hwK' hxK'
          fun heq ↦ hxw (congrArg Subtype.val heq)
      exact hprob.not_stepCovers_of_mem_of_not_adj hxS'
        (fun hwxD ↦ hwx (.inl hwxD)) (fun hxwD ↦ hxw_adj (.inl hxwD)) hx_cov
  have hadj_of_mem_K' : ∀ {x y : U}, x ∈ K' → D'.Adj x y → D.Adj x.1 y.1 :=
    fun hxK' hxy ↦ hxy.elim id fun ⟨hxw, _⟩ ↦
      (hw'_not_K' ((Subtype.ext hxw : _ = w') ▸ hxK')).elim
  refine ⟨hstK, stepCovers_two_iff.mpr fun z _ ↦ ?_⟩
  by_cases hzv : z = v
  · subst hzv
    rcases (stepCovers_two_iff.mp hK'.stepCovers) w' (Set.mem_univ w') with
      hwK' | ⟨x, hxK', hxw'⟩ | ⟨x, hxK', b, hxb, hbw'⟩
    · exact (hw'_not_K' hwK').elim
    · exact .inr (.inl ⟨x.1, ⟨x, hxK', rfl⟩, hin (hw'_adj_in hxw')⟩)
    · exact .inr (.inr ⟨x.1, ⟨x, hxK', rfl⟩, b.1, hadj_of_mem_K' hxK' hxb,
        hin (hw'_adj_in hbw')⟩)
  · let z' : U := ⟨z, hzv⟩
    rcases (stepCovers_two_iff.mp hK'.stepCovers) z' (Set.mem_univ z') with
      hzK' | ⟨x, hxK', hxz'⟩ | ⟨x, hxK', b, hxb, hbz'⟩
    · exact .inl ⟨z', hzK', rfl⟩
    · exact .inr (.inl ⟨x.1, ⟨x, hxK', rfl⟩, hadj_of_mem_K' hxK' hxz'⟩)
    · have hxbD : D.Adj x.1 b.1 := hadj_of_mem_K' hxK' hxb
      rcases hbz' with hbzD | ⟨hbw, hvz⟩
      · exact .inr (.inr ⟨x.1, ⟨x, hxK', rfl⟩, b.1, hxbD, hbzD⟩)
      · exact .inr (.inr ⟨x.1, ⟨x, hxK', rfl⟩, v, hin (hbw ▸ hxbD), hvz⟩)

/-- `(D, S, T)` is a smallest split counterexample if `(S, T)` is a split of `D` on a vertex type
`V`, `S` is nonempty, no vertex in `S` is a source of `D`, `D` admits no `2`-kernel of size at most
`|V| / 2`, and every finite digraph of strictly smaller `Nat.card` admitting such a split possesses
a `2`-kernel of size at most half its order. -/
def IsSmallestSplitCounterexample {V : Type u} (D : Digraph V) (S T : Set V) : Prop :=
  IsSplit D S T ∧ S.Nonempty ∧ (∀ s ∈ S, ¬ D.IsSource s) ∧
    (¬ ∃ K : Set V, D.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2) ∧
    ∀ (W : Type u) [Finite W] (G' : Digraph W) (S' T' : Set W),
      Nat.card W < Nat.card V → IsSplit G' S' T' → S'.Nonempty → (∀ s ∈ S', ¬ G'.IsSource s) →
        ∃ K' : Set W, G'.IsStepKernel 2 K' ∧ (K'.ncard : ℝ) ≤ (Nat.card W : ℝ) / 2

lemma isSmallestSplitCounterexample_def {V : Type u} (D : Digraph V) (S T : Set V) :
    IsSmallestSplitCounterexample D S T =
      (IsSplit D S T ∧ S.Nonempty ∧ (∀ s ∈ S, ¬ D.IsSource s) ∧
        (¬ ∃ K : Set V, D.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2) ∧
        ∀ (W : Type u) [Finite W] (G' : Digraph W) (S' T' : Set W),
          Nat.card W < Nat.card V → IsSplit G' S' T' → S'.Nonempty →
            (∀ s ∈ S', ¬ G'.IsSource s) →
            ∃ K' : Set W, G'.IsStepKernel 2 K' ∧ (K'.ncard : ℝ) ≤ (Nat.card W : ℝ) / 2) := rfl

@[grind =] theorem isSmallestSplitCounterexample_iff {V : Type u} {D : Digraph V} {S T : Set V} :
    IsSmallestSplitCounterexample D S T ↔
      IsSplit D S T ∧ S.Nonempty ∧ (∀ s ∈ S, ¬ D.IsSource s) ∧
        (¬ ∃ K : Set V, D.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2) ∧
        ∀ (W : Type u) [Finite W] (G' : Digraph W) (S' T' : Set W),
          Nat.card W < Nat.card V → IsSplit G' S' T' → S'.Nonempty →
            (∀ s ∈ S', ¬ G'.IsSource s) →
            ∃ K' : Set W, G'.IsStepKernel 2 K' ∧ (K'.ncard : ℝ) ≤ (Nat.card W : ℝ) / 2 := .rfl

/-- Extract the underlying split `IsSplit D S T` from `IsSmallestSplitCounterexample`. -/
theorem IsSmallestSplitCounterexample.isSplit {V : Type u} {D : Digraph V}
    {S T : Set V} (h : IsSmallestSplitCounterexample D S T) : IsSplit D S T := h.1

/-- Extract `S.Nonempty` from `IsSmallestSplitCounterexample`. -/
theorem IsSmallestSplitCounterexample.nonempty_left {V : Type u} {D : Digraph V}
    {S T : Set V} (h : IsSmallestSplitCounterexample D S T) : S.Nonempty := h.2.1

/-- Extract absence of sources in `S` from `IsSmallestSplitCounterexample`. -/
theorem IsSmallestSplitCounterexample.not_isSource_of_mem_left {V : Type u}
    {D : Digraph V} {S T : Set V} (h : IsSmallestSplitCounterexample D S T) {s : V}
    (hs : s ∈ S) : ¬ D.IsSource s := h.2.2.1 s hs

/-- Extract nonexistence of a small `2`-kernel of `D` from `IsSmallestSplitCounterexample`. -/
theorem IsSmallestSplitCounterexample.not_exists_isStepKernel_two_ncard_le_half {V : Type u}
    {D : Digraph V} {S T : Set V} (h : IsSmallestSplitCounterexample D S T) :
    ¬ ∃ K : Set V, D.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2 := h.2.2.2.1

/-- Extract the inductive small `2`-kernel property on strictly smaller split digraphs from
`IsSmallestSplitCounterexample`. -/
theorem IsSmallestSplitCounterexample.exists_isStepKernel_two_of_card_lt {V : Type u}
    {D : Digraph V} {S T : Set V} (h : IsSmallestSplitCounterexample D S T)
    {W : Type u} [Finite W] {G' : Digraph W} {S' T' : Set W}
    (hlt : Nat.card W < Nat.card V) (hsplit : IsSplit G' S' T') (hS' : S'.Nonempty)
    (hnsrc' : ∀ s ∈ S', ¬ G'.IsSource s) :
    ∃ K' : Set W, G'.IsStepKernel 2 K' ∧ (K'.ncard : ℝ) ≤ (Nat.card W : ℝ) / 2 :=
  h.2.2.2.2 W G' S' T' hlt hsplit hS' hnsrc'

/-- **Non-domination in a smallest split counterexample**: if `(D, S, T)` is a smallest split
counterexample and `v, w ∈ T` satisfy `D.Adj w v` and `D.inNeighborSet w ⊆ D.inNeighborSet v`, then
`w` has no split problem in `S`. -/
theorem IsSmallestSplitCounterexample.not_isSplitProblem {V : Type u} [Finite V] {D : Digraph V}
    {S T : Set V} (hmin : IsSmallestSplitCounterexample D S T) {v w : V}
    (hv : v ∈ T) (hw : w ∈ T) (hwv : D.Adj w v) (hin : D.inNeighborSet w ⊆ D.inNeighborSet v) :
    ∀ s ∈ S, ¬ IsSplitProblem D S w s := by
  rintro s - hprob
  obtain ⟨D', -, hD'_split, hS'_ne, hnsrc', hlift⟩ :=
    hmin.isSplit.exists_contracted_split_lifting_twoKernel hmin.nonempty_left
      (fun _ hs ↦ hmin.not_isSource_of_mem_left hs) hv hw hwv hin hprob
  have hcard_lt : Nat.card {x : V // x ≠ v} < Nat.card V := by
    have heq : Nat.card {x : V // x ≠ v} = ({v}ᶜ : Set V).ncard :=
      (Nat.card_congr (Equiv.refl _)).trans (Nat.card_coe_set_eq ({v}ᶜ : Set V))
    rw [heq, ← Set.ncard_univ]
    exact Set.ncard_lt_ncard
      (Set.ssubset_univ_iff.mpr fun hsub ↦ (hsub ▸ Set.mem_univ v : v ∈ ({v}ᶜ : Set V)) rfl)
      Set.finite_univ
  obtain ⟨K', hK', hcardK'⟩ :=
    hmin.exists_isStepKernel_two_of_card_lt hcard_lt hD'_split hS'_ne hnsrc'
  have hK_ncard : ((Subtype.val '' K').ncard : ℝ) ≤ (Nat.card V : ℝ) / 2 := by
    rw [Set.ncard_image_of_injective _ Subtype.val_injective]
    have hle_V : (Nat.card {x : V // x ≠ v} : ℝ) ≤ (Nat.card V : ℝ) := by
      exact_mod_cast hcard_lt.le
    linarith
  exact hmin.not_exists_isStepKernel_two_ncard_le_half ⟨Subtype.val '' K', hlift K' hK', hK_ncard⟩

end ContractionAndNonDom

/-! ### 4. Hypothesis Sharpness (`S ≠ ∅`) and Joint Non-Vacuity Witnesses -/

section SharpnessAndWitnesses

/-- **Sharpness of `S.Nonempty`**: on `Fin 1`, the empty digraph `⊥` admits the split
`(∅, Set.univ)` with no vertex of `∅` being a source, yet every `2`-kernel `K` of `⊥` satisfies
`1 / 2 < K.ncard`. -/
theorem split_empty_left_fin_one_counterexample :
    IsSplit (⊥ : Digraph (Fin 1)) ∅ Set.univ ∧
      (∀ s ∈ (∅ : Set (Fin 1)), ¬ (⊥ : Digraph (Fin 1)).IsSource s) ∧
      ∀ K : Set (Fin 1), (⊥ : Digraph (Fin 1)).IsStepKernel 2 K → (1 : ℝ) / 2 < (K.ncard : ℝ) := by
  refine ⟨⟨isOriented_bot, Set.empty_union Set.univ, Set.empty_disjoint Set.univ,
    isStableSet_empty _, isTournament_iff_isLoopless_and_forall_ne.mpr
      ⟨isLoopless_bot.induce Set.univ, fun u v hne ↦ (hne (Subsingleton.elim u v)).elim⟩⟩,
    fun _ hs ↦ hs.elim, half_lt_ncard_of_isStepKernel_two_bot_fin_one.2.2⟩

/-- Joint intended-domain non-vacuity witness on `Fin 5` satisfying all hypotheses of
`IsSplit.exists_contracted_split_lifting_twoKernel` simultaneously on a globally sourceless split
digraph (`S = {2, 3}`, `T = {0, 1, 4}`, `v = 4`, `w = 0`, `s = 2`). -/
theorem exists_fin_five_joint_witness_contracted_split_lifting :
    ∃ (D : Digraph (Fin 5)) (S T : Set (Fin 5)) (v w s : Fin 5),
      IsSplit D S T ∧ S.Nonempty ∧ (∀ x : Fin 5, ¬ D.IsSource x) ∧
        v ∈ T ∧ w ∈ T ∧ D.Adj w v ∧ D.inNeighborSet w ⊆ D.inNeighborSet v ∧
        IsSplitProblem D S w s := by
  let D : Digraph (Fin 5) :=
    ⟨fun u x ↦
      (u = 1 ∧ x = 0) ∨ (u = 0 ∧ x = 3) ∨ (u = 3 ∧ x = 1) ∨ (u = 1 ∧ x = 2) ∨
        (u = 2 ∧ x = 0) ∨ (u = 0 ∧ x = 4) ∨ (u = 1 ∧ x = 4) ∨ (u = 2 ∧ x = 4)⟩
  refine ⟨D, {2, 3}, {0, 1, 4}, 4, 0, 2, ?_, ⟨2, by simp⟩, ?_, by simp, by simp, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [isOriented_iff]
      intro u x; fin_cases u <;> fin_cases x <;> decide
    · ext x; fin_cases x <;> simp
    · rw [Set.disjoint_left]; intro x; fin_cases x <;> simp
    · rw [isStableSet_iff]
      intro u hu x hx; fin_cases u <;> fin_cases x <;> simp_all [D]
    · rw [isTournament_iff_isLoopless_and_forall_ne]
      refine ⟨?_, ?_⟩
      · rw [isLoopless_iff]
        rintro ⟨u, hu⟩; fin_cases u <;> simp [induce_adj, D]
      · rintro ⟨u, hu | hu | hu⟩ ⟨x, hx | hx | hx⟩ hne <;> subst u <;> subst x <;>
          simp_all [Subtype.ext_iff, induce_adj, D]
  · intro x hx
    rw [isSource_iff] at hx
    fin_cases x
    exacts [hx 1 (by decide), hx 3 (by decide), hx 1 (by decide), hx 0 (by decide),
      hx 0 (by decide)]
  · decide
  · intro x hx
    rw [mem_inNeighborSet_iff] at hx ⊢
    fin_cases x <;> simp_all [D]
  · refine ⟨by simp, by decide, ?_, ?_⟩
    · rw [stepCovers_two_iff]
      intro h
      rcases h 2 (Set.mem_singleton 2) with h0 | ⟨x, hx, hx2⟩ | ⟨x, hx, u, hxu, hu2⟩
      · simp at h0
      · rw [Set.mem_singleton_iff] at hx; subst hx; exact absurd hx2 (by decide)
      · rw [Set.mem_singleton_iff] at hx; subst hx
        fin_cases u <;> simp_all [D]
    · intro u hu h0u hu0
      fin_cases u <;> simp_all [D]

end SharpnessAndWitnesses

end Papers.arxiv_2409_05039
