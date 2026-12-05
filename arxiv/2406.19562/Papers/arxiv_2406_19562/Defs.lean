module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chassidy Bozeman, Christine Cheng, Pamela
   E. Harris, Stephen Lasinis, Shanise Walker, "The Pinnacle Sets of a Graph", arXiv:2406.19562,
   https://arxiv.org/abs/2406.19562v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort

import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Pinnacle Sets of Graphs: Core Definitions and Basic Infrastructure

This module formalizes the foundational definitions and structural lemmas from Bozeman, Cheng,
Harris, Lasinis, and Walker, *The Pinnacle Sets of a Graph* (`arXiv:2406.19562`), under standard
Lean axioms:

1. **Vertex labelings and pinnacles**: `VertexLabeling`, `labelVal`, `vertexOfLabel`,
   `relabelEquiv`, `IsPinnacle`, `preimagePinnacleSet`, `pinnacleSet`, `IsPinnacleSet`,
   `pinnacleSets`, `pinnacleSetsOfCard`, `pinn`, `pinnK`, and `topPinnacleSet`, together with
   membership, cardinality, and graph-isomorphism invariance lemmas.
2. **Basic properties of pinnacle sets**: the maximum label `Fintype.card V` always lies in every
   pinnacle set of a nonempty finite graph, the pinnacle preimage `preimagePinnacleSet G lam` is an
   independent set, and the `i`-th smallest element of a size-`k` pinnacle set is bounded above by
   `Fintype.card V - k + i + 1`.
3. **BFS distance layering and basic labelings**: the recursive distance layers `bfsLayer` and
   `bfsCumul`, walk-length characterizations, `topSubset`, `UsesTopLabels`, `IsBasicLabeling`,
   existence of basic labelings (`exists_isBasicLabeling`), and the characterization of the
   pinnacle set of a basic labeling (`pinnacleSet_of_isBasicLabeling`).
4. **Ordered tree partitions**: the `OrderedTreePartition` structure of rooted tree subgraphs
   partitioning a graph, its `SimpleGraph.IsTree.IsChild` bridge `OrderedTreePartition.IsChildIn`,
   and the root-adjacency restrictions for children and non-children of the tree roots.

## Main declarations

- `Papers.arxiv_2406_19562.VertexLabeling`, `Papers.arxiv_2406_19562.labelVal`,
  `Papers.arxiv_2406_19562.vertexOfLabel`, `Papers.arxiv_2406_19562.IsPinnacle`,
  `Papers.arxiv_2406_19562.preimagePinnacleSet`, `Papers.arxiv_2406_19562.pinnacleSet`,
  `Papers.arxiv_2406_19562.IsPinnacleSet`, `Papers.arxiv_2406_19562.pinnacleSets`,
  `Papers.arxiv_2406_19562.pinnacleSetsOfCard`, `Papers.arxiv_2406_19562.pinn`,
  `Papers.arxiv_2406_19562.pinnK`, `Papers.arxiv_2406_19562.topPinnacleSet`
- `Papers.arxiv_2406_19562.card_mem_pinnacleSet`,
  `Papers.arxiv_2406_19562.isIndepSet_preimagePinnacleSet`,
  `Papers.arxiv_2406_19562.le_topPinnacleSet_nth`
- `Papers.arxiv_2406_19562.bfsLayer`, `Papers.arxiv_2406_19562.bfsCumul`,
  `Papers.arxiv_2406_19562.IsBasicLabeling`,
  `Papers.arxiv_2406_19562.exists_isBasicLabeling`,
  `Papers.arxiv_2406_19562.pinnacleSet_of_isBasicLabeling`,
  `Papers.arxiv_2406_19562.exists_basic_vertexLabeling`
- `Papers.arxiv_2406_19562.OrderedTreePartition`,
  `Papers.arxiv_2406_19562.OrderedTreePartition.IsChildIn`,
  `Papers.arxiv_2406_19562.orderedTreePartition_child_not_adj_lt`,
  `Papers.arxiv_2406_19562.orderedTreePartition_not_child_not_adj`

## Source correspondence

Corresponds to `mainarxiv.tex` (`arXiv:2406.19562v1`):
- Section 1 (lines 186–205): `VertexLabeling`, `labelVal`, `IsPinnacle`, `pinnacleSet`,
  `IsPinnacleSet`, `pinnacleSets`, `pinnacleSetsOfCard`, `pinn`, `pinnK`.
- Section 2, Proposition `observe1` (lines 308–322): `card_mem_pinnacleSet`,
  `card_mem_of_isPinnacleSet`, `isIndepSet_preimagePinnacleSet`.
- Section 2, Definition `def:basiclabeling` and Lemma `basiclabelinglemma` (lines 325–345):
  `bfsLayer`, `IsBasicLabeling`, `exists_isBasicLabeling`, `pinnacleSet_of_isBasicLabeling`,
  `exists_basic_vertexLabeling`.
- Section 4.2, Definition `def:ordered tree partition` and its Proposition (lines 1194–1211):
  `OrderedTreePartition`, `OrderedTreePartition.IsChildIn`,
  `orderedTreePartition_child_not_adj_lt`, `orderedTreePartition_not_child_not_adj`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_19562

/-! ### Vertex Labelings and Pinnacle Sets -/

section VertexLabelings

/-- A bijective vertex labeling of a finite vertex type `V` by `Fin (Fintype.card V)`. -/
abbrev VertexLabeling (V : Type*) [Fintype V] : Type _ :=
  V ≃ Fin (Fintype.card V)

/-- The `1`-based integer label in `{1, ..., Fintype.card V}` assigned to vertex `v` by `lam`. -/
def labelVal {V : Type*} [Fintype V] (lam : VertexLabeling V) (v : V) : ℕ :=
  (lam v).1 + 1

theorem labelVal_def {V : Type*} [Fintype V] (lam : VertexLabeling V) (v : V) :
    labelVal lam v = (lam v).1 + 1 := rfl

theorem labelVal_pos {V : Type*} [Fintype V] (lam : VertexLabeling V) (v : V) :
    1 ≤ labelVal lam v :=
  Nat.succ_pos _

theorem labelVal_le {V : Type*} [Fintype V] (lam : VertexLabeling V) (v : V) :
    labelVal lam v ≤ Fintype.card V :=
  (lam v).isLt

theorem labelVal_mem_Icc {V : Type*} [Fintype V] (lam : VertexLabeling V) (v : V) :
    labelVal lam v ∈ Finset.Icc 1 (Fintype.card V) :=
  Finset.mem_Icc.mpr ⟨labelVal_pos lam v, labelVal_le lam v⟩

theorem labelVal_injective {V : Type*} [Fintype V] (lam : VertexLabeling V) :
    Function.Injective (labelVal lam) := by
  intro u v huv
  apply lam.injective
  ext
  simp only [labelVal_def] at huv
  omega

@[simp, grind =]
theorem labelVal_inj {V : Type*} [Fintype V] (lam : VertexLabeling V) {u v : V} :
    labelVal lam u = labelVal lam v ↔ u = v :=
  (labelVal_injective lam).eq_iff

@[simp, grind =]
theorem labelVal_lt_iff {V : Type*} [Fintype V] (lam : VertexLabeling V) {u v : V} :
    labelVal lam u < labelVal lam v ↔ lam u < lam v := by
  simp only [labelVal_def, Fin.lt_def]
  omega

@[simp, grind =]
theorem labelVal_le_iff {V : Type*} [Fintype V] (lam : VertexLabeling V) {u v : V} :
    labelVal lam u ≤ labelVal lam v ↔ lam u ≤ lam v := by
  simp only [labelVal_def, Fin.le_def]
  omega

/-- The unique vertex receiving `1`-based label `k ∈ {1, ..., Fintype.card V}` under `lam`. -/
def vertexOfLabel {V : Type*} [Fintype V] (lam : VertexLabeling V) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V) : V :=
  lam.symm ⟨k - 1, by omega⟩

@[simp]
theorem labelVal_vertexOfLabel {V : Type*} [Fintype V] (lam : VertexLabeling V) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    labelVal lam (vertexOfLabel lam hk1 hkn) = k := by
  simp only [labelVal, vertexOfLabel, Equiv.apply_symm_apply]
  omega

@[simp]
theorem vertexOfLabel_labelVal {V : Type*} [Fintype V] (lam : VertexLabeling V) (v : V) :
    vertexOfLabel lam (labelVal_pos lam v) (labelVal_le lam v) = v := by
  apply labelVal_injective lam
  simp

theorem vertexOfLabel_eq_iff {V : Type*} [Fintype V] (lam : VertexLabeling V) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V) {v : V} :
    vertexOfLabel lam hk1 hkn = v ↔ labelVal lam v = k := by
  constructor
  · rintro rfl
    exact labelVal_vertexOfLabel lam hk1 hkn
  · intro hv
    apply labelVal_injective lam
    rw [labelVal_vertexOfLabel, hv]

theorem existsUnique_labelVal {V : Type*} [Fintype V] (lam : VertexLabeling V) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V) : ∃! v : V, labelVal lam v = k :=
  ⟨vertexOfLabel lam hk1 hkn, labelVal_vertexOfLabel lam hk1 hkn,
    fun _ hv ↦ (vertexOfLabel_eq_iff lam hk1 hkn).mpr hv |>.symm⟩

theorem image_labelVal_univ {V : Type*} [Fintype V] (lam : VertexLabeling V) :
    Finset.univ.image (labelVal lam) = Finset.Icc 1 (Fintype.card V) := by
  ext k
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨labelVal_pos lam v, labelVal_le lam v⟩
  · rintro ⟨hk1, hkn⟩
    exact ⟨vertexOfLabel lam hk1 hkn, labelVal_vertexOfLabel lam hk1 hkn⟩

/-- Transfer a vertex labeling along a vertex bijection `e : V ≃ W`. -/
def relabelEquiv {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    (lam : VertexLabeling W) : VertexLabeling V :=
  (e.trans lam).trans (Fin.castOrderIso (Fintype.card_congr e).symm).toEquiv

@[simp]
theorem labelVal_relabelEquiv {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    (lam : VertexLabeling W) (v : V) :
    labelVal (relabelEquiv e lam) v = labelVal lam (e v) := rfl

/-- Vertex `v` (or its label) is a pinnacle of `(G, lam)` if `v` has strictly larger label than
every neighbor of `v` in `G`. -/
def IsPinnacle {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : VertexLabeling V) (v : V) :
    Prop :=
  ∀ w, G.Adj v w → labelVal lam w < labelVal lam v

theorem isPinnacle_def {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : VertexLabeling V)
    (v : V) :
    IsPinnacle G lam v ↔ ∀ w, G.Adj v w → labelVal lam w < labelVal lam v :=
  Iff.rfl

theorem isPinnacle_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : VertexLabeling V)
    (v : V) :
    IsPinnacle G lam v ↔ ∀ w ∈ G.neighborSet v, labelVal lam w < labelVal lam v :=
  Iff.rfl

theorem isPinnacle_iff_lt {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : VertexLabeling V)
    (v : V) :
    IsPinnacle G lam v ↔ ∀ w, G.Adj v w → lam w < lam v := by
  simp only [isPinnacle_def, labelVal_lt_iff]

instance instDecidablePredIsPinnacle {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (lam : VertexLabeling V) : DecidablePred (IsPinnacle G lam) :=
  fun _ ↦ Fintype.decidableForallFintype

theorem IsPinnacle.lt_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V} {lam : VertexLabeling V}
    {v w : V} (hv : IsPinnacle G lam v) (hadj : G.Adj v w) :
    labelVal lam w < labelVal lam v :=
  hv w hadj

theorem isPinnacle_of_no_adj {V : Type*} [Fintype V] {G : SimpleGraph V} (lam : VertexLabeling V)
    {v : V} (hiso : ∀ w, ¬G.Adj v w) : IsPinnacle G lam v :=
  fun w hadj ↦ absurd hadj (hiso w)

theorem isPinnacle_relabelEquiv {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (lam : VertexLabeling W) (v : V) :
    IsPinnacle G (relabelEquiv e.toEquiv lam) v ↔ IsPinnacle H lam (e v) := by
  simp only [isPinnacle_def, labelVal_relabelEquiv]
  constructor
  · intro h w hw
    have hw' := h (e.symm w) (e.map_rel_iff.mp (by simpa using hw))
    simpa using hw'
  · intro h w hw
    exact h (e w) (e.map_rel_iff.mpr hw)

/-- The finite set of vertices whose labels are pinnacles of `(G, lam)`. -/
noncomputable def preimagePinnacleSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lam : VertexLabeling V) : Finset V := by
  classical
  exact Finset.univ.filter (IsPinnacle G lam)

theorem preimagePinnacleSet_eq_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (lam : VertexLabeling V) :
    preimagePinnacleSet G lam = Finset.univ.filter (IsPinnacle G lam) := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  classical
  simp [preimagePinnacleSet]

theorem coe_preimagePinnacleSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lam : VertexLabeling V) :
    (preimagePinnacleSet G lam : Set V) = {v | IsPinnacle G lam v} := by
  ext v
  classical
  simp [preimagePinnacleSet]

@[simp, grind =]
theorem mem_preimagePinnacleSet_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {lam : VertexLabeling V} {v : V} :
    v ∈ preimagePinnacleSet G lam ↔ IsPinnacle G lam v := by
  classical
  simp [preimagePinnacleSet]

/-- The pinnacle set `Pin(G, lam)` of all pinnacle labels of `(G, lam)`. -/
noncomputable def pinnacleSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lam : VertexLabeling V) : Finset ℕ :=
  (preimagePinnacleSet G lam).image (labelVal lam)

theorem pinnacleSet_def {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : VertexLabeling V) :
    pinnacleSet G lam = (preimagePinnacleSet G lam).image (labelVal lam) := rfl

theorem pinnacleSet_subset_Icc {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lam : VertexLabeling V) :
    pinnacleSet G lam ⊆ Finset.Icc 1 (Fintype.card V) := by
  intro k hk
  rcases Finset.mem_image.mp hk with ⟨v, _, rfl⟩
  exact labelVal_mem_Icc lam v

@[simp, grind =]
theorem mem_pinnacleSet_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {lam : VertexLabeling V} {k : ℕ} :
    k ∈ pinnacleSet G lam ↔ ∃ v, labelVal lam v = k ∧ IsPinnacle G lam v := by
  simp only [pinnacleSet_def, Finset.mem_image, mem_preimagePinnacleSet_iff]
  exact ⟨fun ⟨v, hp, hl⟩ ↦ ⟨v, hl, hp⟩, fun ⟨v, hl, hp⟩ ↦ ⟨v, hp, hl⟩⟩

@[grind =]
theorem labelVal_mem_pinnacleSet_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {lam : VertexLabeling V} {v : V} :
    labelVal lam v ∈ pinnacleSet G lam ↔ IsPinnacle G lam v := by
  simp [mem_pinnacleSet_iff]

theorem pinnacleSet_card_eq_preimage_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lam : VertexLabeling V) :
    (pinnacleSet G lam).card = (preimagePinnacleSet G lam).card :=
  Finset.card_image_of_injective _ (labelVal_injective lam)

theorem card_pinnacleSet {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : VertexLabeling V) :
    (pinnacleSet G lam).card = (Finset.univ.filter (fun v ↦ IsPinnacle G lam v)).card := by
  rw [pinnacleSet_card_eq_preimage_card, preimagePinnacleSet_eq_filter]

theorem mem_preimagePinnacleSet_iff_mem_pinnacleSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    {lam : VertexLabeling V} {v : V} :
    v ∈ preimagePinnacleSet G lam ↔ labelVal lam v ∈ pinnacleSet G lam := by
  simp

theorem pinnacleSet_relabelEquiv {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (lam : VertexLabeling W) :
    pinnacleSet G (relabelEquiv e.toEquiv lam) = pinnacleSet H lam := by
  ext k
  simp only [mem_pinnacleSet_iff, labelVal_relabelEquiv, isPinnacle_relabelEquiv]
  constructor
  · rintro ⟨v, h1, h2⟩
    exact ⟨e v, h1, h2⟩
  · rintro ⟨w, h1, h2⟩
    exact ⟨e.symm w, by simpa using h1, by simpa using h2⟩

/-- `S` is a pinnacle set of `G` if `S = pinnacleSet G lam` for some vertex labeling `lam`. -/
def IsPinnacleSet {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset ℕ) : Prop :=
  ∃ lam : VertexLabeling V, pinnacleSet G lam = S

theorem isPinnacleSet_def {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset ℕ) :
    IsPinnacleSet G S ↔ ∃ lam : VertexLabeling V, pinnacleSet G lam = S :=
  Iff.rfl

theorem isPinnacleSet_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset ℕ) :
    IsPinnacleSet G S ↔ ∃ lam : VertexLabeling V, pinnacleSet G lam = S :=
  Iff.rfl

theorem isPinnacleSet_subset_Icc {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset ℕ}
    (hS : IsPinnacleSet G S) : S ⊆ Finset.Icc 1 (Fintype.card V) := by
  rcases hS with ⟨lam, rfl⟩
  exact pinnacleSet_subset_Icc G lam

theorem isPinnacleSet_map_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (S : Finset ℕ) :
    IsPinnacleSet H S ↔ IsPinnacleSet G S := by
  constructor
  · rintro ⟨lam, rfl⟩
    exact ⟨relabelEquiv e.toEquiv lam, pinnacleSet_relabelEquiv e lam⟩
  · rintro ⟨lam, rfl⟩
    exact ⟨relabelEquiv e.symm.toEquiv lam, pinnacleSet_relabelEquiv e.symm lam⟩

/-- The finite collection of all pinnacle sets of `G`. -/
noncomputable def pinnacleSets {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset (Finset ℕ) := by
  classical
  exact (Finset.Icc 1 (Fintype.card V)).powerset.filter (IsPinnacleSet G)

theorem pinnacleSets_subset_powerset {V : Type*} [Fintype V] (G : SimpleGraph V) :
    pinnacleSets G ⊆ (Finset.Icc 1 (Fintype.card V)).powerset := by
  classical
  exact Finset.filter_subset _ _

@[simp, grind =]
theorem mem_pinnacleSets_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset ℕ} :
    S ∈ pinnacleSets G ↔ IsPinnacleSet G S := by
  classical
  simp only [pinnacleSets, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨isPinnacleSet_subset_Icc h, h⟩⟩

/-- The finite collection of all size-`k` pinnacle sets of `G`. -/
noncomputable def pinnacleSetsOfCard {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Finset (Finset ℕ) :=
  (pinnacleSets G).filter (fun S ↦ S.card = k)

theorem pinnacleSetsOfCard_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    pinnacleSetsOfCard G k = (pinnacleSets G).filter (fun S ↦ S.card = k) := rfl

@[simp, grind =]
theorem mem_pinnacleSetsOfCard_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {S : Finset ℕ} :
    S ∈ pinnacleSetsOfCard G k ↔ IsPinnacleSet G S ∧ S.card = k := by
  simp [pinnacleSetsOfCard]

/-- The total number of pinnacle sets of `G`. -/
noncomputable def pinn {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  (pinnacleSets G).card

/-- The number of size-`k` pinnacle sets of `G`. -/
noncomputable def pinnK {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  (pinnacleSetsOfCard G k).card

theorem pinn_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    pinn G = (pinnacleSets G).card := rfl

theorem pinnK_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    pinnK G k = (pinnacleSetsOfCard G k).card := rfl

theorem pinn_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : pinn G = pinn H := by
  simp only [pinn_def]
  congr 1
  ext S
  simp [isPinnacleSet_map_iso e]

theorem pinnK_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : pinnK G k = pinnK H k := by
  simp only [pinnK_def]
  congr 1
  ext S
  simp [isPinnacleSet_map_iso e]

/-- The top `k`-element subset `{n - k + 1, ..., n}` of `[n]`, and `∅` when `k = 0`. -/
def topPinnacleSet (n k : ℕ) : Finset ℕ :=
  Finset.Icc (n - k + 1) n

theorem topPinnacleSet_def (n k : ℕ) :
    topPinnacleSet n k = Finset.Icc (n - k + 1) n := rfl

@[simp, grind =]
theorem mem_topPinnacleSet_iff {n k x : ℕ} :
    x ∈ topPinnacleSet n k ↔ n - k + 1 ≤ x ∧ x ≤ n :=
  Finset.mem_Icc

@[simp]
theorem topPinnacleSet_zero (n : ℕ) : topPinnacleSet n 0 = ∅ := by
  ext x
  simp only [mem_topPinnacleSet_iff, Nat.sub_zero, Finset.notMem_empty, iff_false]
  omega

theorem topPinnacleSet_subset_Icc (n k : ℕ) :
    topPinnacleSet n k ⊆ Finset.Icc 1 n := by
  intro x hx
  rw [mem_topPinnacleSet_iff] at hx
  exact Finset.mem_Icc.mpr ⟨by omega, hx.2⟩

theorem card_topPinnacleSet {n k : ℕ} (hk : k ≤ n) :
    (topPinnacleSet n k).card = k := by
  rw [topPinnacleSet_def, Nat.card_Icc]
  omega

end VertexLabelings

/-! ### Basic Properties of Pinnacle Sets -/

section BasicProperties

/-- In any labeling of a nonempty finite graph on `n` vertices, `n` is always a pinnacle. -/
theorem card_mem_pinnacleSet {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (lam : VertexLabeling V) :
    Fintype.card V ∈ pinnacleSet G lam := by
  rw [mem_pinnacleSet_iff]
  let z := vertexOfLabel lam Fintype.card_pos le_rfl
  refine ⟨z, labelVal_vertexOfLabel lam Fintype.card_pos le_rfl, fun w hadj ↦ ?_⟩
  have hle : labelVal lam w ≤ Fintype.card V := labelVal_le lam w
  have hne : w ≠ z := (G.ne_of_adj hadj).symm
  have hval_ne : labelVal lam w ≠ Fintype.card V := by
    intro heq
    apply hne
    apply labelVal_injective lam
    rw [heq, labelVal_vertexOfLabel]
  rw [labelVal_vertexOfLabel]
  omega

/-- Every pinnacle set of a nonempty finite graph on `n` vertices contains `n`. -/
theorem card_mem_of_isPinnacleSet {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {S : Finset ℕ} (hS : IsPinnacleSet G S) :
    Fintype.card V ∈ S := by
  rcases hS with ⟨lam, rfl⟩
  exact card_mem_pinnacleSet G lam

theorem nonempty_pinnacleSet {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (lam : VertexLabeling V) :
    (pinnacleSet G lam).Nonempty :=
  ⟨Fintype.card V, card_mem_pinnacleSet G lam⟩

theorem card_pinnacleSet_pos {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (lam : VertexLabeling V) :
    0 < (pinnacleSet G lam).card :=
  Finset.card_pos.mpr (nonempty_pinnacleSet G lam)

/-- The vertices whose labels belong to the pinnacle set of `(G, lam)` form an independent set. -/
theorem isIndepSet_preimagePinnacleSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lam : VertexLabeling V) :
    G.IsIndepSet (preimagePinnacleSet G lam : Set V) := by
  intro u hu v hv _ hadj
  rw [Finset.mem_coe, mem_preimagePinnacleSet_iff] at hu hv
  have h1 : labelVal lam v < labelVal lam u := hu.lt_of_adj hadj
  have h2 : labelVal lam u < labelVal lam v := hv.lt_of_adj hadj.symm
  omega

theorem orderEmbOfFin_le_of_subset_Icc {n k : ℕ} {S : Finset ℕ}
    (hsub : S ⊆ Finset.Icc 1 n) (hcard : S.card = k) (i : Fin k) :
    S.orderEmbOfFin hcard i ≤ n - k + i.1 + 1 := by
  let f := S.orderEmbOfFin hcard
  have hstep : ∀ d : ℕ, ∀ a b : Fin k, a.1 + d = b.1 → f a + d ≤ f b := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      have heq : a = b := Fin.ext (by omega)
      subst heq
      simp
    | succ d ih =>
      intro a b hab
      let b' : Fin k := ⟨b.1 - 1, by omega⟩
      have hb' : b' < b := by
        change b.1 - 1 < b.1
        omega
      have h1 : f a + d ≤ f b' := ih a b' (by change a.1 + d = b.1 - 1; omega)
      have h2 : f b' < f b := f.strictMono hb'
      omega
  have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  let last : Fin k := ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩
  have hlast_le : f i + (k - 1 - i.1) ≤ f last :=
    hstep (k - 1 - i.1) i last (by change i.1 + (k - 1 - i.1) = k - 1; omega)
  have hlast_mem : f last ∈ Finset.Icc 1 n := hsub (Finset.orderEmbOfFin_mem S hcard last)
  have hlast_n : f last ≤ n := (Finset.mem_Icc.mp hlast_mem).2
  have hk_le_n : k ≤ n := by
    calc k = S.card := hcard.symm
      _ ≤ (Finset.Icc 1 n).card := Finset.card_le_card hsub
      _ = n := by rw [Nat.card_Icc]; omega
  change f i ≤ n - k + i.1 + 1
  omega

theorem topPinnacleSet_orderEmbOfFin {n k : ℕ} (hk : k ≤ n) (i : Fin k) :
    (topPinnacleSet n k).orderEmbOfFin (card_topPinnacleSet hk) i = n - k + i.1 + 1 := by
  let g : Fin k → ℕ := fun j ↦ n - k + j.1 + 1
  have hg_mem : ∀ j : Fin k, g j ∈ topPinnacleSet n k := by
    intro j
    have hj : j.1 < k := j.isLt
    rw [mem_topPinnacleSet_iff]
    dsimp [g]
    omega
  have hg_mono : StrictMono g := by
    intro a b hab
    dsimp [g]
    omega
  have heq := Finset.orderEmbOfFin_unique (card_topPinnacleSet hk) hg_mem hg_mono
  exact congrFun heq.symm i

/-- Every element of a size-`k` pinnacle set is bounded above by the corresponding element of
`topPinnacleSet (Fintype.card V) k`. -/
theorem le_topPinnacleSet_nth {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {S : Finset ℕ} (hS : S ∈ pinnacleSetsOfCard G k) (hcard : S.card = k) (i : Fin k) :
    S.orderEmbOfFin hcard i ≤ Fintype.card V - k + i.1 + 1 := by
  rw [mem_pinnacleSetsOfCard_iff] at hS
  exact orderEmbOfFin_le_of_subset_Icc (isPinnacleSet_subset_Icc hS.1) hcard i

theorem orderEmbOfFin_le_topPinnacleSet {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {S : Finset ℕ} (hS : S ∈ pinnacleSetsOfCard G k) (hcard : S.card = k) (i : Fin k) :
    S.orderEmbOfFin hcard i ≤
      (topPinnacleSet (Fintype.card V) k).orderEmbOfFin
        (card_topPinnacleSet (by
          rw [mem_pinnacleSetsOfCard_iff] at hS
          calc k = S.card := hcard.symm
            _ ≤ (Finset.Icc 1 (Fintype.card V)).card :=
              Finset.card_le_card (isPinnacleSet_subset_Icc hS.1)
            _ = Fintype.card V := by rw [Nat.card_Icc]; omega)) i := by
  rw [mem_pinnacleSetsOfCard_iff] at hS
  have hk_le : k ≤ Fintype.card V := by
    calc k = S.card := hcard.symm
      _ ≤ (Finset.Icc 1 (Fintype.card V)).card :=
        Finset.card_le_card (isPinnacleSet_subset_Icc hS.1)
      _ = Fintype.card V := by rw [Nat.card_Icc]; omega
  rw [topPinnacleSet_orderEmbOfFin hk_le]
  exact orderEmbOfFin_le_of_subset_Icc (isPinnacleSet_subset_Icc hS.1) hcard i

end BasicProperties

/-! ### Distance Layers and Basic Labelings -/

section BasicLabeling

/-- Helper pair `(D_n, ⋃_{j ≤ n} D_j)` computing BFS distance layers from a vertex subset `I`. -/
noncomputable def bfsAux {W : Type*} [Fintype W] (G' : SimpleGraph W) (I : Finset W) :
    ℕ → Finset W × Finset W
  | 0 => (I, I)
  | n + 1 => by
    classical
    let prev := bfsAux G' I n
    let next := (prev.1.biUnion fun u ↦ Finset.univ.filter (G'.Adj u)) \ prev.2
    exact (next, prev.2 ∪ next)

/-- The `n`-th distance layer `D_n` from `I` in `G'`. -/
noncomputable def bfsLayer {W : Type*} [Fintype W] (G' : SimpleGraph W) (I : Finset W)
    (n : ℕ) : Finset W :=
  (bfsAux G' I n).1

/-- The cumulative union `⋃_{j ≤ n} D_j` of the first `n + 1` BFS layers from `I` in `G'`. -/
noncomputable def bfsCumul {W : Type*} [Fintype W] (G' : SimpleGraph W) (I : Finset W)
    (n : ℕ) : Finset W :=
  (bfsAux G' I n).2

@[simp]
theorem bfsLayer_zero {W : Type*} [Fintype W] (G' : SimpleGraph W) (I : Finset W) :
    bfsLayer G' I 0 = I := rfl

@[simp]
theorem bfsCumul_zero {W : Type*} [Fintype W] (G' : SimpleGraph W) (I : Finset W) :
    bfsCumul G' I 0 = I := rfl

theorem mem_bfsCumul_succ_iff {W : Type*} [Fintype W] (G' : SimpleGraph W) (I : Finset W)
    (n : ℕ) {v : W} :
    v ∈ bfsCumul G' I (n + 1) ↔ v ∈ bfsCumul G' I n ∨ v ∈ bfsLayer G' I (n + 1) := by
  classical
  change v ∈ bfsCumul G' I n ∪ bfsLayer G' I (n + 1) ↔ _
  exact Finset.mem_union

theorem bfsCumul_succ {W : Type*} [Fintype W] [DecidableEq W] (G' : SimpleGraph W)
    (I : Finset W) (n : ℕ) :
    bfsCumul G' I (n + 1) = bfsCumul G' I n ∪ bfsLayer G' I (n + 1) := by
  ext v
  rw [Finset.mem_union, mem_bfsCumul_succ_iff]

theorem mem_bfsLayer_succ_iff {W : Type*} [Fintype W] (G' : SimpleGraph W) (I : Finset W)
    (n : ℕ) {v : W} :
    v ∈ bfsLayer G' I (n + 1) ↔
      (∃ u ∈ bfsLayer G' I n, G'.Adj u v) ∧ v ∉ bfsCumul G' I n := by
  classical
  change v ∈
    ((bfsLayer G' I n).biUnion fun u ↦ Finset.univ.filter (G'.Adj u)) \ bfsCumul G' I n ↔ _
  simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]

theorem bfsLayer_subset_bfsCumul {W : Type*} [Fintype W] (G' : SimpleGraph W) (I : Finset W)
    (n : ℕ) :
    bfsLayer G' I n ⊆ bfsCumul G' I n := by
  cases n with
  | zero => exact Finset.Subset.rfl
  | succ n =>
    intro v hv
    exact (mem_bfsCumul_succ_iff G' I n).mpr (Or.inr hv)

theorem bfsCumul_mono {W : Type*} [Fintype W] (G' : SimpleGraph W) (I : Finset W)
    {i j : ℕ} (hij : i ≤ j) :
    bfsCumul G' I i ⊆ bfsCumul G' I j := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi
    exact Finset.Subset.rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact Finset.Subset.rfl
    · intro v hv
      exact (mem_bfsCumul_succ_iff G' I j).mpr (Or.inl (ih (Nat.lt_succ_iff.mp hlt) hv))

theorem mem_bfsCumul_iff {W : Type*} [Fintype W] (G' : SimpleGraph W) (I : Finset W)
    (n : ℕ) {v : W} :
    v ∈ bfsCumul G' I n ↔ ∃ j ≤ n, v ∈ bfsLayer G' I j := by
  induction n with
  | zero =>
    simp [bfsCumul_zero, bfsLayer_zero]
  | succ n ih =>
    rw [mem_bfsCumul_succ_iff, ih]
    constructor
    · rintro (⟨j, hj, hv⟩ | hv)
      · exact ⟨j, Nat.le_succ_of_le hj, hv⟩
      · exact ⟨n + 1, le_rfl, hv⟩
    · rintro ⟨j, hj, hv⟩
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact Or.inr hv
      · exact Or.inl ⟨j, Nat.lt_succ_iff.mp hlt, hv⟩

theorem bfsLayer_disjoint {W : Type*} [Fintype W] (G' : SimpleGraph W) (I : Finset W)
    {i j : ℕ} (hij : i ≠ j) :
    Disjoint (bfsLayer G' I i) (bfsLayer G' I j) := by
  wlog hlt : i < j
  · exact (this G' I hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_le i |>.trans_lt hlt))
  rw [Finset.disjoint_left]
  intro v hvi hvk
  have hcum : v ∈ bfsCumul G' I k := (mem_bfsCumul_iff G' I k).mpr ⟨i, Nat.lt_succ_iff.mp hlt, hvi⟩
  exact ((mem_bfsLayer_succ_iff G' I k).mp hvk).2 hcum

theorem mem_bfsCumul_iff_exists_walk {W : Type*} [Fintype W] (G' : SimpleGraph W) (I : Finset W)
    (n : ℕ) {v : W} :
    v ∈ bfsCumul G' I n ↔ ∃ u ∈ I, ∃ p : G'.Walk u v, p.length ≤ n := by
  constructor
  · intro hv
    induction n generalizing v with
    | zero =>
      rw [bfsCumul_zero] at hv
      exact ⟨v, hv, .nil, le_rfl⟩
    | succ n ih =>
      rw [mem_bfsCumul_succ_iff] at hv
      rcases hv with hv | hv
      · obtain ⟨u, hu, p, hp⟩ := ih hv
        exact ⟨u, hu, p, Nat.le_succ_of_le hp⟩
      · obtain ⟨⟨w, hw, hadj⟩, _⟩ := (mem_bfsLayer_succ_iff G' I n).mp hv
        obtain ⟨u, hu, p, hp⟩ := ih (bfsLayer_subset_bfsCumul G' I n hw)
        exact ⟨u, hu, p.concat hadj, by simpa using Nat.succ_le_succ hp⟩
  · rintro ⟨u, hu, p, hp⟩
    induction n generalizing v with
    | zero =>
      have hp0 : p.length = 0 := Nat.eq_zero_of_le_zero hp
      have huv : u = v := SimpleGraph.Walk.eq_of_length_eq_zero hp0
      subst huv
      simpa [bfsCumul_zero] using hu
    | succ n ih =>
      rcases Nat.lt_or_eq_of_le hp with hlt | hlen
      · exact bfsCumul_mono G' I (Nat.le_succ n) (ih p (Nat.lt_succ_iff.mp hlt))
      · have hnotnil : ¬p.reverse.Nil :=
          SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by simp [hlen])
        let w := p.reverse.snd
        have hw_adj : G'.Adj w v := (p.reverse.adj_snd hnotnil).symm
        let q_rev := p.reverse.tail
        have hq_len : q_rev.reverse.length = n := by
          simp only [q_rev, SimpleGraph.Walk.length_reverse]
          have htail : p.reverse.tail.length + 1 = p.reverse.length :=
            SimpleGraph.Walk.length_tail_add_one hnotnil
          rw [SimpleGraph.Walk.length_reverse, hlen] at htail
          omega
        have hw_mem : w ∈ bfsCumul G' I n :=
          ih q_rev.reverse (le_of_eq hq_len)
        obtain ⟨j, hj, hw_layer⟩ := (mem_bfsCumul_iff G' I n).mp hw_mem
        by_cases hvc : v ∈ bfsCumul G' I j
        · exact bfsCumul_mono G' I (Nat.le_succ_of_le hj) hvc
        · have hv_succ : v ∈ bfsLayer G' I (j + 1) :=
            (mem_bfsLayer_succ_iff G' I j).mpr ⟨⟨w, hw_layer, hw_adj⟩, hvc⟩
          have hv_cum : v ∈ bfsCumul G' I (j + 1) :=
            bfsLayer_subset_bfsCumul G' I (j + 1) hv_succ
          exact bfsCumul_mono G' I (Nat.succ_le_succ hj) hv_cum

theorem exists_bfsLayer_of_reachable {W : Type*} [Fintype W] (G' : SimpleGraph W) (I : Finset W)
    (hreach : ∀ v : W, ∃ u ∈ I, G'.Reachable u v) (v : W) :
    ∃ i : ℕ, v ∈ bfsLayer G' I i := by
  obtain ⟨u, hu, ⟨p⟩⟩ := hreach v
  have hcum : v ∈ bfsCumul G' I p.length :=
    (mem_bfsCumul_iff_exists_walk G' I p.length).mpr ⟨u, hu, p, le_rfl⟩
  obtain ⟨i, _, hi⟩ := (mem_bfsCumul_iff G' I p.length).mp hcum
  exact ⟨i, hi⟩

theorem existsUnique_bfsLayer_of_reachable {W : Type*} [Fintype W] (G' : SimpleGraph W)
    (I : Finset W) (hreach : ∀ v : W, ∃ u ∈ I, G'.Reachable u v) (v : W) :
    ∃! i : ℕ, v ∈ bfsLayer G' I i := by
  obtain ⟨i, hi⟩ := exists_bfsLayer_of_reachable G' I hreach v
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (bfsLayer_disjoint G' I hne) hj hi

theorem bfsLayer_adj_le_succ {W : Type*} [Fintype W] (G' : SimpleGraph W) (I : Finset W)
    {u v : W} {i j : ℕ} (hu : u ∈ bfsLayer G' I i) (hv : v ∈ bfsLayer G' I j)
    (hadj : G'.Adj u v) : j ≤ i + 1 := by
  by_cases hvc : v ∈ bfsCumul G' I i
  · obtain ⟨k, hk, hvk⟩ := (mem_bfsCumul_iff G' I i).mp hvc
    have hjk : j = k := by
      by_contra hne
      exact Finset.disjoint_left.mp (bfsLayer_disjoint G' I hne) hv hvk
    omega
  · have hv1 : v ∈ bfsLayer G' I (i + 1) :=
      (mem_bfsLayer_succ_iff G' I i).mpr ⟨⟨u, hu, hadj⟩, hvc⟩
    have hj1 : j = i + 1 := by
      by_contra hne
      exact Finset.disjoint_left.mp (bfsLayer_disjoint G' I hne) hv hv1
    omega

theorem bfsLayer_empty_of_prev_empty {W : Type*} [Fintype W] (G' : SimpleGraph W) (I : Finset W)
    {n : ℕ} (hn : bfsLayer G' I n = ∅) :
    bfsLayer G' I (n + 1) = ∅ := by
  ext v
  simp only [mem_bfsLayer_succ_iff, hn, Finset.notMem_empty, false_and, exists_false]

theorem bfsCumul_card_eq_univ_of_reachable {W : Type*} [Fintype W] (G' : SimpleGraph W)
    (I : Finset W) (hreach : ∀ v : W, ∃ u ∈ I, G'.Reachable u v) :
    bfsCumul G' I (Fintype.card W) = Finset.univ := by
  ext v
  simp only [Finset.mem_univ, iff_true]
  obtain ⟨u, hu, hr⟩ := hreach v
  obtain ⟨p, hp⟩ := hr.exists_isPath
  have hlen : p.length ≤ Fintype.card W := by
    have hnodup := hp.support_nodup
    have hcard : p.support.length ≤ Fintype.card W := by
      simpa using hnodup.length_le_card
    have hsup : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
    omega
  exact (mem_bfsCumul_iff_exists_walk G' I (Fintype.card W)).mpr ⟨u, hu, p, hlen⟩

/-- The `m` largest elements of a finite set `L ⊆ ℕ`. -/
def topSubset (L : Finset ℕ) (m : ℕ) : Finset ℕ :=
  L.filter fun x ↦ (L.filter fun y ↦ x < y).card < m

theorem topSubset_def (L : Finset ℕ) (m : ℕ) :
    topSubset L m = L.filter (fun x ↦ (L.filter fun y ↦ x < y).card < m) := rfl

theorem topSubset_subset (L : Finset ℕ) (m : ℕ) : topSubset L m ⊆ L :=
  Finset.filter_subset _ _

@[simp]
theorem topSubset_zero (L : Finset ℕ) : topSubset L 0 = ∅ := by
  ext x
  simp [topSubset]

theorem lt_of_notMem_topSubset {L : Finset ℕ} {m x y : ℕ} (hx : x ∈ L)
    (hx_not : x ∉ topSubset L m) (hy : y ∈ topSubset L m) : x < y := by
  by_contra hle
  have hyx : y ≤ x := not_lt.mp hle
  have hsub : L.filter (fun z ↦ x < z) ⊆ L.filter (fun z ↦ y < z) := by
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, lt_of_le_of_lt hyx hz.2⟩
  have hhy := (Finset.mem_filter.mp hy).2
  have hcard : (L.filter fun z ↦ x < z).card < m :=
    lt_of_le_of_lt (Finset.card_le_card hsub) hhy
  exact hx_not (Finset.mem_filter.mpr ⟨hx, hcard⟩)

theorem card_topSubset (L : Finset ℕ) {m : ℕ} (hm : m ≤ L.card) :
    (topSubset L m).card = m := by
  let e := L.orderEmbOfFin rfl
  have himg : Finset.univ.image e = L := Finset.image_orderEmbOfFin_univ L rfl
  have hfilt_gt : ∀ i : Fin L.card, (L.filter fun y ↦ e i < y).card = L.card - (i.1 + 1) := by
    intro i
    have heq : L.filter (fun y ↦ e i < y) =
        (Finset.univ.filter fun j : Fin L.card ↦ i < j).image e := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hyL, hlt⟩
        have hy_img : y ∈ Finset.univ.image e := himg.symm ▸ hyL
        rcases Finset.mem_image.mp hy_img with ⟨j, _, rfl⟩
        exact ⟨j, e.lt_iff_lt.mp hlt, rfl⟩
      · rintro ⟨j, hij, rfl⟩
        exact ⟨Finset.orderEmbOfFin_mem L rfl j, e.strictMono hij⟩
    rw [heq, Finset.card_image_of_injective _ e.injective]
    have hval : (Finset.univ.filter fun j : Fin L.card ↦ i < j).image Fin.val =
        Finset.Ico (i.1 + 1) L.card := by
      ext a
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      constructor
      · rintro ⟨j, hij, rfl⟩
        change i.1 < j.1 at hij
        exact ⟨hij, j.isLt⟩
      · rintro ⟨ha1, ha2⟩
        exact ⟨⟨a, ha2⟩, ha1, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hval, Nat.card_Ico]
  have htop_eq : topSubset L m =
      (Finset.univ.filter fun i : Fin L.card ↦ L.card - m ≤ i.1).image e := by
    ext x
    simp only [topSubset, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hxL, hcard⟩
      have hx_img : x ∈ Finset.univ.image e := himg.symm ▸ hxL
      rcases Finset.mem_image.mp hx_img with ⟨i, _, rfl⟩
      rw [hfilt_gt i] at hcard
      exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨Finset.orderEmbOfFin_mem L rfl i, ?_⟩
      rw [hfilt_gt i]
      omega
  rw [htop_eq, Finset.card_image_of_injective _ e.injective]
  have hval : (Finset.univ.filter fun i : Fin L.card ↦ L.card - m ≤ i.1).image Fin.val =
      Finset.Ico (L.card - m) L.card := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, i.isLt⟩
    · rintro ⟨ha1, ha2⟩
      exact ⟨⟨a, ha2⟩, ha1, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hval, Nat.card_Ico]
  omega

theorem topSubset_Icc_eq_topPinnacleSet (n m : ℕ) :
    topSubset (Finset.Icc 1 n) m = topPinnacleSet n m := by
  ext x
  have hgt : (Finset.Icc 1 n).filter (fun y ↦ x < y) = Finset.Icc (x + 1) n := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  simp only [topSubset, Finset.mem_filter, Finset.mem_Icc, mem_topPinnacleSet_iff, hgt,
    Nat.card_Icc]
  omega

/-- An injective labeling `f : W ↪ L` uses the top labels of `L` if every element of `L`
not in the image of `f` is strictly smaller than every label assigned by `f`. -/
def UsesTopLabels {W : Type*} (L : Finset ℕ) (f : W ↪ L) : Prop :=
  ∀ w ∈ L, (∃ u, (f u : ℕ) = w) ∨ ∀ u, w < (f u : ℕ)

/-- The pinnacle set of a graph `G'` under an injective integer labeling `f : W ↪ ℕ`. -/
noncomputable def pinnacleSetOfEmbedding {W : Type*} [Fintype W] (G' : SimpleGraph W)
    (f : W ↪ ℕ) : Finset ℕ := by
  classical
  exact (Finset.univ.filter fun v ↦ ∀ w, G'.Adj v w → f w < f v).image f

@[simp, grind =]
theorem mem_pinnacleSetOfEmbedding_iff {W : Type*} [Fintype W] {G' : SimpleGraph W}
    {f : W ↪ ℕ} {k : ℕ} :
    k ∈ pinnacleSetOfEmbedding G' f ↔ ∃ v, f v = k ∧ ∀ w, G'.Adj v w → f w < f v := by
  classical
  simp only [pinnacleSetOfEmbedding, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact ⟨fun ⟨v, hv, hfv⟩ ↦ ⟨v, hfv, hv⟩, fun ⟨v, hfv, hv⟩ ↦ ⟨v, hv, hfv⟩⟩

theorem image_eq_topSubset_of_usesTopLabels {W : Type*} [Fintype W] {L : Finset ℕ}
    {f : W ↪ L} (htop : UsesTopLabels L f) (hcard : Fintype.card W ≤ L.card) :
    Finset.univ.image (fun w ↦ (f w : ℕ)) = topSubset L (Fintype.card W) := by
  classical
  have hinj : Function.Injective (fun w ↦ (f w : ℕ)) :=
    Subtype.val_injective.comp f.injective
  have hsub : Finset.univ.image (fun w ↦ (f w : ℕ)) ⊆ topSubset L (Fintype.card W) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨(f u).2, ?_⟩
    have hgt : L.filter (fun y ↦ (f u : ℕ) < y) ⊆
        (Finset.univ.erase u).image (fun w ↦ (f w : ℕ)) := by
      intro y hy
      rw [Finset.mem_filter] at hy
      rcases htop y hy.1 with ⟨v, hv⟩ | hlt
      · refine Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ v⟩, hv⟩
        intro huv
        subst huv
        omega
      · exact False.elim (lt_asymm (hlt u) hy.2)
    calc (L.filter (fun y ↦ (f u : ℕ) < y)).card
        ≤ ((Finset.univ.erase u).image (fun w ↦ (f w : ℕ))).card := Finset.card_le_card hgt
      _ = (Finset.univ.erase u).card := Finset.card_image_of_injective _ hinj
      _ = Fintype.card W - 1 := by simp
      _ < Fintype.card W := Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨u⟩) Nat.one_pos
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, card_topSubset L hcard]

/-- An injective labeling `f : W ↪ L` is a basic labeling of `(G', L, I)` if it uses the
largest `Fintype.card W` labels of `L` and assigns strictly larger labels to vertices in earlier
BFS layers from `I` than to vertices in later layers. -/
def IsBasicLabeling {W : Type*} [Fintype W] (G' : SimpleGraph W) (L : Finset ℕ) (I : Finset W)
    (f : W ↪ L) : Prop :=
  UsesTopLabels L f ∧
    ∀ ⦃u v : W⦄ ⦃i j : ℕ⦄,
      u ∈ bfsLayer G' I i → v ∈ bfsLayer G' I j → i < j → (f v : ℕ) < (f u : ℕ)

theorem isBasicLabeling_def {W : Type*} [Fintype W] (G' : SimpleGraph W) (L : Finset ℕ)
    (I : Finset W) (f : W ↪ L) :
    IsBasicLabeling G' L I f ↔
      UsesTopLabels L f ∧
        ∀ ⦃u v : W⦄ ⦃i j : ℕ⦄,
          u ∈ bfsLayer G' I i → v ∈ bfsLayer G' I j → i < j → (f v : ℕ) < (f u : ℕ) :=
  Iff.rfl

/-- Whenever every vertex of `G'` is reachable from `I` and `Fintype.card W ≤ L.card`, there
exists a basic labeling of `(G', L, I)`. -/
theorem exists_isBasicLabeling {W : Type*} [Fintype W] (G' : SimpleGraph W) (L : Finset ℕ)
    (I : Finset W) (hreach : ∀ v : W, ∃ u ∈ I, G'.Reachable u v)
    (hcard : Fintype.card W ≤ L.card) :
    ∃ f : W ↪ L, IsBasicLabeling G' L I f := by
  classical
  let d : W → ℕ := fun v ↦ Nat.find (exists_bfsLayer_of_reachable G' I hreach v)
  have hd_mem : ∀ v : W, v ∈ bfsLayer G' I (d v) :=
    fun v ↦ Nat.find_spec (exists_bfsLayer_of_reachable G' I hreach v)
  have hd_eq : ∀ {v : W} {i : ℕ}, v ∈ bfsLayer G' I i → d v = i := by
    intro v i hvi
    by_contra hne
    exact Finset.disjoint_left.mp (bfsLayer_disjoint G' I hne) (hd_mem v) hvi
  let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let N : ℕ := Fintype.card W + 1
  let key : W → ℕ := fun v ↦ d v * N + (eW v).1
  have hkey_lt_of_d_lt : ∀ {u v : W}, d u < d v → key u < key v := by
    intro u v huv
    have hu_lt : (eW u).1 < N := Nat.lt_succ_of_lt (eW u).isLt
    have hmul : (d u + 1) * N ≤ d v * N := Nat.mul_le_mul_right N huv
    dsimp [key]
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have hkey_inj : Function.Injective key := by
    intro u v huv
    rcases lt_trichotomy (d u) (d v) with hlt | heq | hgt
    · exact False.elim (lt_irrefl _ (huv ▸ hkey_lt_of_d_lt hlt))
    · have hfin : eW u = eW v := by
        ext
        dsimp [key] at huv
        rw [heq] at huv
        omega
      exact eW.injective hfin
    · exact False.elim (lt_irrefl _ (huv.symm ▸ hkey_lt_of_d_lt hgt))
  let S : Finset ℕ := Finset.univ.image key
  have hS : S.card = Fintype.card W := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ]
  let isoS := S.orderIsoOfFin hS
  let idx : W → Fin (Fintype.card W) :=
    fun w ↦ isoS.symm ⟨key w, Finset.mem_image_of_mem _ (Finset.mem_univ w)⟩
  have hidx_inj : Function.Injective idx := by
    intro u v huv
    have hsub := isoS.symm.injective huv
    exact hkey_inj (congrArg Subtype.val hsub)
  have hidx_bij : Function.Bijective idx :=
    (Fintype.bijective_iff_injective_and_card idx).mpr ⟨hidx_inj, by simp⟩
  let M : Finset ℕ := topSubset L (Fintype.card W)
  have hM : M.card = Fintype.card W := card_topSubset L hcard
  let embM := M.orderEmbOfFin hM
  let fFun : W → L := fun w ↦
    ⟨embM (Fin.rev (idx w)), topSubset_subset L _ (Finset.orderEmbOfFin_mem M hM _)⟩
  have hf_inj : Function.Injective fFun := by
    intro u v huv
    have h1 : embM (Fin.rev (idx u)) = embM (Fin.rev (idx v)) :=
      congrArg (fun x : L ↦ (x : ℕ)) huv
    exact hidx_inj (Fin.rev_inj.mp (embM.injective h1))
  refine ⟨⟨fFun, hf_inj⟩, ?_, ?_⟩
  · intro w hwL
    by_cases hwM : w ∈ M
    · left
      have hw_img : w ∈ Finset.univ.image embM :=
        (Finset.image_orderEmbOfFin_univ M hM).symm ▸ hwM
      rcases Finset.mem_image.mp hw_img with ⟨j, _, hj⟩
      obtain ⟨u, hu⟩ := hidx_bij.2 (Fin.rev j)
      refine ⟨u, ?_⟩
      change embM (Fin.rev (idx u)) = w
      rw [hu, Fin.rev_rev, hj]
    · right
      intro u
      exact lt_of_notMem_topSubset hwL hwM (Finset.orderEmbOfFin_mem M hM _)
  · intro u v i j hui hvj hij
    have hduv : d u < d v := by rw [hd_eq hui, hd_eq hvj]; exact hij
    have hk_lt : key u < key v := hkey_lt_of_d_lt hduv
    have hidx_lt : idx u < idx v := by
      change isoS.symm ⟨key u, _⟩ < isoS.symm ⟨key v, _⟩
      exact isoS.symm.strictMono (Subtype.mk_lt_mk.mpr hk_lt)
    have hrev_lt : Fin.rev (idx v) < Fin.rev (idx u) := Fin.rev_lt_rev.mpr hidx_lt
    exact embM.strictMono hrev_lt

/-- The pinnacle set of `(G', f)` for any basic labeling `f` of `(G', L, I)` consists precisely of
the `I.card` largest labels in `L`. -/
theorem pinnacleSet_of_isBasicLabeling {W : Type*} [Fintype W] {G' : SimpleGraph W}
    {L : Finset ℕ} {I : Finset W} {f : W ↪ L}
    (hI_indep : G'.IsIndepSet (I : Set W))
    (hreach : ∀ v : W, ∃ u ∈ I, G'.Reachable u v)
    (hcard : Fintype.card W ≤ L.card)
    (hf : IsBasicLabeling G' L I f) :
    pinnacleSetOfEmbedding G' (f.trans (Function.Embedding.subtype (· ∈ L))) =
      topSubset L I.card := by
  classical
  have hpinn_iff : ∀ v : W,
      (∀ w, G'.Adj v w → (f w : ℕ) < (f v : ℕ)) ↔ v ∈ I := by
    intro v
    constructor
    · intro hv
      by_contra hvI
      obtain ⟨i, hvi⟩ := exists_bfsLayer_of_reachable G' I hreach v
      cases i with
      | zero =>
        rw [bfsLayer_zero] at hvi
        exact hvI hvi
      | succ m =>
        obtain ⟨⟨u, hu, hadj⟩, _⟩ := (mem_bfsLayer_succ_iff G' I m).mp hvi
        have hlt := hf.2 hu hvi (Nat.lt_succ_self m)
        have hlt' := hv u hadj.symm
        omega
    · intro hvI w hadj
      have hv0 : v ∈ bfsLayer G' I 0 := by simpa [bfsLayer_zero] using hvI
      obtain ⟨j, hwj⟩ := exists_bfsLayer_of_reachable G' I hreach w
      have hj_pos : 0 < j := by
        rcases Nat.eq_zero_or_pos j with rfl | hpos
        · rw [bfsLayer_zero] at hwj
          have hne : v ≠ w := hadj.ne
          exact False.elim (hI_indep hvI hwj hne hadj)
        · exact hpos
      exact hf.2 hv0 hwj hj_pos
  have himg : pinnacleSetOfEmbedding G' (f.trans (Function.Embedding.subtype (· ∈ L))) =
      I.image (fun v ↦ (f v : ℕ)) := by
    ext k
    simp only [mem_pinnacleSetOfEmbedding_iff, Function.Embedding.trans_apply,
      Function.Embedding.coe_subtype, Finset.mem_image]
    constructor
    · rintro ⟨v, hfv, hv⟩
      exact ⟨v, (hpinn_iff v).mp hv, hfv⟩
    · rintro ⟨v, hvI, hfv⟩
      exact ⟨v, hfv, (hpinn_iff v).mpr hvI⟩
  rw [himg]
  have hinj : Function.Injective (fun v ↦ (f v : ℕ)) := Subtype.val_injective.comp f.injective
  have hsub : I.image (fun v ↦ (f v : ℕ)) ⊆ topSubset L I.card := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨v, hvI, rfl⟩
    refine Finset.mem_filter.mpr ⟨(f v).2, ?_⟩
    have hv0 : v ∈ bfsLayer G' I 0 := by simpa [bfsLayer_zero] using hvI
    have hgt : L.filter (fun y ↦ (f v : ℕ) < y) ⊆
        (I.erase v).image (fun u ↦ (f u : ℕ)) := by
      intro y hy
      rw [Finset.mem_filter] at hy
      rcases hf.1 y hy.1 with ⟨u, hu⟩ | hlt
      · have huI : u ∈ I := by
          by_contra hu_not
          obtain ⟨j, huj⟩ := exists_bfsLayer_of_reachable G' I hreach u
          have hj_pos : 0 < j := by
            rcases Nat.eq_zero_or_pos j with rfl | hpos
            · rw [bfsLayer_zero] at huj
              exact False.elim (hu_not huj)
            · exact hpos
          have hlt_uv := hf.2 hv0 huj hj_pos
          omega
        refine Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨?_, huI⟩, hu⟩
        intro huv
        subst huv
        omega
      · exact False.elim (lt_asymm (hlt v) hy.2)
    calc (L.filter (fun y ↦ (f v : ℕ) < y)).card
        ≤ ((I.erase v).image (fun u ↦ (f u : ℕ))).card := Finset.card_le_card hgt
      _ = (I.erase v).card := Finset.card_image_of_injective _ hinj
      _ = I.card - 1 := Finset.card_erase_of_mem hvI
      _ < I.card := Nat.sub_lt (Finset.card_pos.mpr ⟨v, hvI⟩) Nat.one_pos
  apply Finset.eq_of_subset_of_card_le hsub
  have hI_le : I.card ≤ L.card := (Finset.card_le_univ I).trans hcard
  rw [Finset.card_image_of_injective _ hinj, card_topSubset L hI_le]

/-- Specialization of basic labelings to `L = Finset.Icc 1 (Fintype.card W)`: if `I` is an
independent set from which every vertex of `G'` is reachable, then `topPinnacleSet |W| |I|`
is a pinnacle set of `G'`. -/
theorem exists_basic_vertexLabeling {W : Type*} [Fintype W] (G' : SimpleGraph W)
    (I : Finset W) (hI_indep : G'.IsIndepSet (I : Set W))
    (hreach : ∀ v : W, ∃ u ∈ I, G'.Reachable u v) :
    ∃ lam : VertexLabeling W,
      pinnacleSet G' lam = topPinnacleSet (Fintype.card W) I.card := by
  let L := Finset.Icc 1 (Fintype.card W)
  have hcardL : Fintype.card W ≤ L.card := by
    simp [L, Nat.card_Icc]
  obtain ⟨f, hf⟩ := exists_isBasicLabeling G' L I hreach hcardL
  have hcard_eq : L.card = Fintype.card W := by simp [L, Nat.card_Icc]
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨f.injective, by rw [Fintype.card_coe, hcard_eq]⟩
  let eL : W ≃ L := Equiv.ofBijective f hf_bij
  let eFin : L ≃ Fin (Fintype.card W) :=
    { toFun := fun x ↦ ⟨x.1 - 1, by
        have hx := Finset.mem_Icc.mp x.2
        omega⟩
      invFun := fun i ↦ ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.isLt⟩⟩
      left_inv := fun x ↦ by
        ext
        have hx := Finset.mem_Icc.mp x.2
        simp only
        omega
      right_inv := fun i ↦ by
        ext
        simp }
  let lam : VertexLabeling W := eL.trans eFin
  have hlabel : ∀ w : W, labelVal lam w = (f w : ℕ) := by
    intro w
    have hw := Finset.mem_Icc.mp (f w).2
    change ((f w).1 - 1) + 1 = (f w).1
    omega
  refine ⟨lam, ?_⟩
  have hpinn_eq : pinnacleSet G' lam =
      pinnacleSetOfEmbedding G' (f.trans (Function.Embedding.subtype (· ∈ L))) := by
    ext k
    simp only [mem_pinnacleSet_iff, mem_pinnacleSetOfEmbedding_iff, isPinnacle_def,
      Function.Embedding.trans_apply, Function.Embedding.coe_subtype, hlabel]
  rw [hpinn_eq, pinnacleSet_of_isBasicLabeling hI_indep hreach hcardL hf,
    topSubset_Icc_eq_topPinnacleSet]

theorem topSubset_self (L : Finset ℕ) : topSubset L L.card = L :=
  Finset.eq_of_subset_of_card_le (topSubset_subset L L.card) (by rw [card_topSubset L le_rfl])

theorem IsBasicLabeling.bijective_of_card_eq {W : Type*} [Fintype W] {L : Finset ℕ}
    {f : W ↪ L} (hcard : L.card = Fintype.card W) : Function.Bijective f :=
  (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨f.injective, by rw [Fintype.card_coe, hcard]⟩

theorem IsBasicLabeling.exists_adj_gt_of_notMem {W : Type*} [Fintype W] {G' : SimpleGraph W}
    {L : Finset ℕ} {I : Finset W} {f : W ↪ L}
    (hreach : ∀ v : W, ∃ u ∈ I, G'.Reachable u v) (hf : IsBasicLabeling G' L I f)
    {v : W} (hv : v ∉ I) : ∃ u : W, G'.Adj v u ∧ (f v : ℕ) < (f u : ℕ) := by
  obtain ⟨i, hvi⟩ := exists_bfsLayer_of_reachable G' I hreach v
  cases i with
  | zero =>
    rw [bfsLayer_zero] at hvi
    exact False.elim (hv hvi)
  | succ m =>
    obtain ⟨⟨u, hu, hadj⟩, _⟩ := (mem_bfsLayer_succ_iff G' I m).mp hvi
    exact ⟨u, hadj.symm, hf.2 hu hvi (Nat.lt_succ_self m)⟩

theorem IsBasicLabeling.lt_of_ne_singleton {W : Type*} [Fintype W] {G' : SimpleGraph W}
    {L : Finset ℕ} {r : W} {f : W ↪ L}
    (hreach : ∀ v : W, ∃ u ∈ ({r} : Finset W), G'.Reachable u v)
    (hf : IsBasicLabeling G' L {r} f) {v : W} (hne : v ≠ r) :
    (f v : ℕ) < (f r : ℕ) := by
  have hr0 : r ∈ bfsLayer G' {r} 0 := by simp [bfsLayer_zero]
  obtain ⟨j, hvj⟩ := exists_bfsLayer_of_reachable G' {r} hreach v
  have hj_pos : 0 < j := by
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · rw [bfsLayer_zero, Finset.mem_singleton] at hvj
      exact False.elim (hne hvj)
    · exact hpos
  exact hf.2 hr0 hvj hj_pos

theorem IsBasicLabeling.apply_eq_max'_of_singleton {W : Type*} [Fintype W] {G' : SimpleGraph W}
    {L : Finset ℕ} {r : W} {f : W ↪ L}
    (hreach : ∀ v : W, ∃ u ∈ ({r} : Finset W), G'.Reachable u v)
    (hf : IsBasicLabeling G' L {r} f) :
    (f r : ℕ) = L.max' ⟨(f r : ℕ), (f r).2⟩ := by
  apply le_antisymm (Finset.le_max' L _ (f r).2)
  apply Finset.max'_le
  intro y hyL
  rcases hf.1 y hyL with ⟨u, hu⟩ | hlt
  · rw [← hu]
    by_cases hur : u = r
    · subst hur; exact le_rfl
    · exact le_of_lt (hf.lt_of_ne_singleton hreach hur)
  · exact le_of_lt (hlt r)

end BasicLabeling

/-! ### Ordered Tree Partitions -/

section OrderedTreePartitions

/-- An ordered tree partition `(T_1, ..., T_k)` of a graph `G`, where each `T_i` is a tree
subgraph rooted at `r_i` satisfying the independence, partition, and minimum-root-index child
conditions. -/
@[ext]
structure OrderedTreePartition {V : Type*} (G : SimpleGraph V) (k : ℕ) where
  /-- The component tree subgraphs `T_0, ..., T_{k-1}`. -/
  tree : Fin k → G.Subgraph
  /-- The designated root `r_i` of `T_i`. -/
  root : Fin k → V
  /-- Each subgraph `T_i` is a tree. -/
  isTree : ∀ i, (tree i).coe.IsTree
  /-- Each root `r_i` belongs to `V(T_i)`. -/
  root_mem : ∀ i, root i ∈ (tree i).verts
  /-- The roots form an independent set in `G`. -/
  roots_indep : G.IsIndepSet (Set.range root)
  /-- Distinct trees in the partition are vertex-disjoint. -/
  pairwise_disjoint : Pairwise fun i j ↦ Disjoint (tree i).verts (tree j).verts
  /-- The tree vertex sets cover `V`. -/
  iUnion_eq_univ : ⋃ i, (tree i).verts = Set.univ
  /-- Any vertex adjacent in `G` to at least one root is a child of `r_h` in `T_h` for the
  minimum index `h` of an adjacent root. -/
  adj_root_spec : ∀ u : V, (∃ i, G.Adj u (root i)) →
    ∃ h : Fin k, G.Adj u (root h) ∧ (∀ j, G.Adj u (root j) → h ≤ j) ∧ (tree h).Adj (root h) u

namespace OrderedTreePartition

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- `v` is a child of `u` in the `i`-th rooted tree `(tree i, root i)` of `P`. -/
def IsChildIn (P : OrderedTreePartition G k) (i : Fin k) (u v : V) : Prop :=
  ∃ hu : u ∈ (P.tree i).verts, ∃ hv : v ∈ (P.tree i).verts,
    (P.isTree i).IsChild ⟨P.root i, P.root_mem i⟩ ⟨u, hu⟩ ⟨v, hv⟩

theorem isChildIn_def (P : OrderedTreePartition G k) (i : Fin k) (u v : V) :
    P.IsChildIn i u v ↔
      ∃ hu : u ∈ (P.tree i).verts, ∃ hv : v ∈ (P.tree i).verts,
        (P.isTree i).IsChild ⟨P.root i, P.root_mem i⟩ ⟨u, hu⟩ ⟨v, hv⟩ :=
  Iff.rfl

@[simp]
theorem isChildIn_root_iff (P : OrderedTreePartition G k) (i : Fin k) (v : V) :
    P.IsChildIn i (P.root i) v ↔ (P.tree i).Adj (P.root i) v := by
  constructor
  · rintro ⟨_, _, hc⟩
    exact hc.adj
  · intro hadj
    refine ⟨P.root_mem i, hadj.snd_mem, ?_⟩
    rw [SimpleGraph.IsTree.isChild_def]
    exact ⟨hadj, (P.isTree i).isAncestor_root _ _⟩

theorem IsChildIn.fst_mem {P : OrderedTreePartition G k} {i : Fin k} {u v : V}
    (h : P.IsChildIn i u v) : u ∈ (P.tree i).verts :=
  h.1

theorem IsChildIn.snd_mem {P : OrderedTreePartition G k} {i : Fin k} {u v : V}
    (h : P.IsChildIn i u v) : v ∈ (P.tree i).verts :=
  h.2.1

theorem IsChildIn.tree_adj {P : OrderedTreePartition G k} {i : Fin k} {u v : V}
    (h : P.IsChildIn i u v) : (P.tree i).Adj u v :=
  h.2.2.adj

theorem IsChildIn.adj {P : OrderedTreePartition G k} {i : Fin k} {u v : V}
    (h : P.IsChildIn i u v) : G.Adj u v :=
  h.tree_adj.adj_sub

theorem IsChildIn.ne {P : OrderedTreePartition G k} {i : Fin k} {u v : V}
    (h : P.IsChildIn i u v) : u ≠ v :=
  h.adj.ne

theorem IsChildIn.ne_root {P : OrderedTreePartition G k} {i : Fin k} {u v : V}
    (h : P.IsChildIn i u v) : v ≠ P.root i := by
  intro hv
  apply h.2.2.ne_root
  ext
  exact hv

/-- The finite vertex set of the `i`-th tree in an ordered tree partition. -/
noncomputable def partFinset (P : OrderedTreePartition G k) [Fintype V] (i : Fin k) : Finset V := by
  classical
  exact (P.tree i).verts.toFinset

@[simp, grind =]
theorem mem_partFinset_iff (P : OrderedTreePartition G k) [Fintype V] {i : Fin k} {v : V} :
    v ∈ P.partFinset i ↔ v ∈ (P.tree i).verts := by
  classical
  simp [partFinset]

theorem root_mem_partFinset (P : OrderedTreePartition G k) [Fintype V] (i : Fin k) :
    P.root i ∈ P.partFinset i :=
  (P.mem_partFinset_iff).mpr (P.root_mem i)

theorem nonempty_partFinset (P : OrderedTreePartition G k) [Fintype V] (i : Fin k) :
    (P.partFinset i).Nonempty :=
  ⟨P.root i, P.root_mem_partFinset i⟩

theorem pairwise_disjoint_partFinset (P : OrderedTreePartition G k) [Fintype V] :
    Pairwise fun i j ↦ Disjoint (P.partFinset i) (P.partFinset j) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro v hvi hvj
  exact Set.disjoint_left.mp (P.pairwise_disjoint hij)
    ((P.mem_partFinset_iff).mp hvi) ((P.mem_partFinset_iff).mp hvj)

theorem biUnion_partFinset (P : OrderedTreePartition G k) [Fintype V] [DecidableEq V] :
    Finset.univ.biUnion P.partFinset = Finset.univ := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_partFinset_iff, iff_true]
  exact Set.mem_iUnion.mp (P.iUnion_eq_univ ▸ Set.mem_univ v)

theorem sum_card_partFinset (P : OrderedTreePartition G k) [Fintype V] :
    ∑ i : Fin k, (P.partFinset i).card = Fintype.card V := by
  classical
  rw [← Finset.card_biUnion (fun i _ j _ hij ↦ P.pairwise_disjoint_partFinset hij),
    P.biUnion_partFinset, Finset.card_univ]

/-- The unique tree index containing vertex `v`. -/
noncomputable def partOf (P : OrderedTreePartition G k) (v : V) : Fin k := by
  classical
  exact Classical.choose (Set.mem_iUnion.mp (P.iUnion_eq_univ ▸ Set.mem_univ v))

theorem mem_tree_partOf (P : OrderedTreePartition G k) (v : V) :
    v ∈ (P.tree (P.partOf v)).verts := by
  classical
  exact Classical.choose_spec (Set.mem_iUnion.mp (P.iUnion_eq_univ ▸ Set.mem_univ v))

theorem partOf_eq_iff (P : OrderedTreePartition G k) {v : V} {i : Fin k} :
    P.partOf v = i ↔ v ∈ (P.tree i).verts := by
  constructor
  · rintro rfl
    exact P.mem_tree_partOf v
  · intro hv
    by_contra hne
    exact Set.disjoint_left.mp (P.pairwise_disjoint hne) (P.mem_tree_partOf v) hv

@[simp]
theorem partOf_root (P : OrderedTreePartition G k) (i : Fin k) :
    P.partOf (P.root i) = i :=
  (P.partOf_eq_iff).mpr (P.root_mem i)

theorem root_injective (P : OrderedTreePartition G k) :
    Function.Injective P.root := by
  intro i j hij
  have := congrArg P.partOf hij
  simpa using this

end OrderedTreePartition

/-- If `v` is a child of `r_i` in `T_i`, then `v` is not adjacent in `G` to any root `r_j`
with `j < i`. -/
theorem orderedTreePartition_child_not_adj_lt {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (P : OrderedTreePartition G k) {i j : Fin k} {v : V}
    (hchild : P.IsChildIn i (P.root i) v) (hij : j < i) :
    ¬G.Adj v (P.root j) := by
  intro hadj
  obtain ⟨h, _, hmin, hadj_h⟩ := P.adj_root_spec v ⟨j, hadj⟩
  have hle : h ≤ j := hmin j hadj
  have hne : h ≠ i := Fin.ne_of_lt (lt_of_le_of_lt hle hij)
  exact Set.disjoint_left.mp (P.pairwise_disjoint hne) hadj_h.snd_mem hchild.snd_mem

/-- If `v ∈ V(T_i)` is not a child of `r_i` in `T_i`, then `v` is not adjacent in `G` to any
root `r_j`. -/
theorem orderedTreePartition_not_child_not_adj {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (P : OrderedTreePartition G k) {i : Fin k} {v : V} (hv : v ∈ (P.tree i).verts)
    (hnot : ¬P.IsChildIn i (P.root i) v) (j : Fin k) :
    ¬G.Adj v (P.root j) := by
  intro hadj
  obtain ⟨h, _, _, hadj_h⟩ := P.adj_root_spec v ⟨j, hadj⟩
  have heq : h = i := by
    by_contra hne
    exact Set.disjoint_left.mp (P.pairwise_disjoint hne) hadj_h.snd_mem hv
  subst heq
  exact hnot ((P.isChildIn_root_iff h v).mpr hadj_h)

/-- Conversely, if `v ∈ V(T_i)` is adjacent in `G` to `r_i`, then `v` is a child of `r_i` in
`T_i`. -/
theorem orderedTreePartition_isChildIn_root_of_mem_of_adj_root {V : Type*} {G : SimpleGraph V}
    {k : ℕ} (P : OrderedTreePartition G k) {i : Fin k} {v : V} (hv : v ∈ (P.tree i).verts)
    (hadj : G.Adj v (P.root i)) :
    P.IsChildIn i (P.root i) v := by
  by_contra hnot
  exact orderedTreePartition_not_child_not_adj P hv hnot i hadj

/-- Every tree `G` with chosen root `r` forms a `1`-part ordered tree partition `(⊤)` of `G`. -/
def OrderedTreePartition.ofIsTree {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (r : V) :
    OrderedTreePartition G 1 where
  tree := fun _ ↦ ⊤
  root := fun _ ↦ r
  isTree := fun _ ↦ (SimpleGraph.Subgraph.topIso.isTree_iff).mpr hG
  root_mem := fun _ ↦ Set.mem_univ r
  roots_indep := by
    intro x hx y hy hne _
    rcases hx with ⟨_, rfl⟩
    rcases hy with ⟨_, rfl⟩
    exact hne rfl
  pairwise_disjoint := fun i j hij ↦ False.elim (hij (Subsingleton.elim i j))
  iUnion_eq_univ := Set.iUnion_const Set.univ
  adj_root_spec := fun u ⟨i, hadj⟩ ↦
    ⟨0, by simpa [Fin.eq_zero i] using hadj, fun j _ ↦ Fin.zero_le j,
      by simpa [Fin.eq_zero i] using hadj.symm⟩

/-- Non-vacuity witness: a connected 4-vertex graph admits a nontrivial 2-part ordered tree
partition whose two trees each have 2 vertices and where vertex `1` is adjacent to both roots
`r₀ = 0` and `r₁ = 3` (selecting `h = 0`). -/
theorem exists_nontrivial_orderedTreePartition :
    ∃ (G : SimpleGraph (Fin 4)) (P : OrderedTreePartition G 2),
      (P.partFinset 0).card = 2 ∧ (P.partFinset 1).card = 2 := by
  let G : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 1), s(1, 3), s(2, 3)}
  have h01 : G.Adj 0 1 := by simp [G]
  have h32 : G.Adj 3 2 := by simp [G, Sym2.eq_swap]
  let T0 : G.Subgraph := G.subgraphOfAdj h01
  let T1 : G.Subgraph := G.subgraphOfAdj h32
  let P : OrderedTreePartition G 2 :=
    { tree := fun i ↦ if i = 0 then T0 else T1
      root := fun i ↦ if i = 0 then 0 else 3
      isTree := fun i ↦ by
        fin_cases i
        · exact SimpleGraph.IsTree.coe_subgraphOfAdj h01
        · exact SimpleGraph.IsTree.coe_subgraphOfAdj h32
      root_mem := fun i ↦ by fin_cases i <;> simp [T0, T1]
      roots_indep := by
        intro x hx y hy _ hadj
        rcases hx with ⟨i, rfl⟩
        rcases hy with ⟨j, rfl⟩
        fin_cases i <;> fin_cases j <;> simp [G] at hadj
      pairwise_disjoint := by
        intro i j hij
        rw [Set.disjoint_left]
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · intro x hx0 hx1; fin_cases x <;> simp [T0, T1] at hx0 hx1
        · intro x hx1 hx0; fin_cases x <;> simp [T0, T1] at hx0 hx1
        · exact absurd rfl hij
      iUnion_eq_univ := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        fin_cases x
        · exact ⟨0, by simp [T0]⟩
        · exact ⟨0, by simp [T0]⟩
        · exact ⟨1, by simp [T1]⟩
        · exact ⟨1, by simp [T1]⟩
      adj_root_spec := by
        intro u ⟨i, hadj⟩
        fin_cases u <;> fin_cases i <;> simp [G] at hadj
        · exact ⟨0, h01.symm, fun j _ ↦ Fin.zero_le j, by simp [T0]⟩
        · exact ⟨0, h01.symm, fun j _ ↦ Fin.zero_le j, by simp [T0]⟩
        · refine ⟨1, h32.symm, fun j hj ↦ ?_, by simp [T1]⟩
          fin_cases j
          · simp [G] at hj
          · exact le_rfl }
  refine ⟨G, P, ?_, ?_⟩
  · have hverts : P.partFinset 0 = {0, 1} := by ext x; simp [P, T0]
    rw [hverts]; decide
  · have hverts : P.partFinset 1 = {2, 3} := by ext x; simp [P, T1, or_comm]
    rw [hverts]; decide

end OrderedTreePartitions

end Papers.arxiv_2406_19562
