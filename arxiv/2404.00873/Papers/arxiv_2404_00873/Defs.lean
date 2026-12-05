module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Zhao, Xiao-Dong Zhang, "Localized
   version of hypergraph Erdős-Gallai Theorem", arXiv:2404.00873,
   https://arxiv.org/abs/2404.00873v1, DOI: https://doi.org/10.1016/j.disc.2024.114293. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Berge
public import PaperLib.Combinatorics.Hypergraph.BergePath
public import PaperLib.Combinatorics.Hypergraph.Component
public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Foundational Hypergraph Operations, Walk Segments, and Berge Path Equivalence

This module formalizes the foundational hypergraph operations, walk segment truncations/suffixes,
complete uniform hypergraph characterizations, and the exact equivalence between `BergeCopy` of
`SimpleGraph.pathGraph (k + 1)` and Berge paths of length $k$ (`Hypergraph.Walk.IsPath`) for
Kai Zhao and Xiao-Dong Zhang, *Localized version of hypergraph Erdős-Gallai Theorem*
(`arXiv:2404.00873`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_00873.setIncEdges`, `Papers.arxiv_2404_00873.incEdgesSet`,
  `Papers.arxiv_2404_00873.deleteVerts`: incident hyperedge families $N_{\mathcal{F}}(S)$ and
  $N(S)$, vertex-deleted subhypergraphs $\mathcal{H} \setminus S$, and the edge-set partition
  $\{E(\mathcal{H} \setminus S), N(S)\}$.
- `Papers.arxiv_2404_00873.IsCompleteUniform`,
  `Papers.arxiv_2404_00873.isCompleteUniform_iff_size_eq_choose`,
  `Papers.arxiv_2404_00873.isCompleteUniform_toHypergraph_iff`: complete $r$-uniform hypergraphs
  on `Hypergraph V` and equivalence with `TauCeti.UniformHypergraph.complete`.
- `Papers.arxiv_2404_00873.walkDrop`, `Papers.arxiv_2404_00873.walkSubsegment`: suffix and
  subsegment extraction $P_{v_i \sim v_j}$ on `Hypergraph.Walk`.
- `Papers.arxiv_2404_00873.containsBerge_pathGraph_iff_exists_isPath`,
  `Papers.arxiv_2404_00873.isBergeFree_pathGraph_iff_isBergePathFree`: exact equivalence between
  `TauCeti.UniformHypergraph.ContainsBerge (SimpleGraph.pathGraph (k + 1))` and Berge paths of
  length $k$.

## Source correspondence

- `main.tex`, Section 1 (L87–100): Berge paths, segments
  $P_{v_i \sim v_j}$, Berge cycles, and Berge-path extremal number bridge.
- `main.tex`, Section 2 (L149–155): `setIncEdges`, `incEdgesSet`,
  `deleteVerts`, and `{E(H \ S), N(S)}` partition.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2404_00873

open Finset Hypergraph
open scoped Finset

/-! ### Incident hyperedge families and vertex deletion -/

section HypergraphOps

variable {V : Type*}

/-- For a hyperedge family `F` and a vertex subset `S`, `setIncEdges F S` is the subfamily
`{e ∈ F | (e ∩ S).Nonempty}` of hyperedges in `F` meeting `S`. -/
def setIncEdges (F : Set (Set V)) (S : Set V) : Set (Set V) :=
  {e ∈ F | (e ∩ S).Nonempty}

lemma setIncEdges_def (F : Set (Set V)) (S : Set V) :
    setIncEdges F S = {e ∈ F | (e ∩ S).Nonempty} := by rfl

@[simp, grind =]
theorem mem_setIncEdges_iff {F : Set (Set V)} {S e : Set V} :
    e ∈ setIncEdges F S ↔ e ∈ F ∧ (e ∩ S).Nonempty := by rfl

theorem setIncEdges_subset (F : Set (Set V)) (S : Set V) :
    setIncEdges F S ⊆ F := fun _ h ↦ h.1

@[simp]
theorem setIncEdges_empty (F : Set (Set V)) :
    setIncEdges F ∅ = ∅ := by
  ext e; simp [setIncEdges_def]

@[simp]
theorem setIncEdges_union (F : Set (Set V)) (A B : Set V) :
    setIncEdges F (A ∪ B) = setIncEdges F A ∪ setIncEdges F B := by
  ext e
  simp only [mem_setIncEdges_iff, Set.mem_union, Set.inter_union_distrib_left, Set.union_nonempty]
  tauto

theorem setIncEdges_iUnion {ι : Type*} (F : Set (Set V)) (A : ι → Set V) :
    setIncEdges F (⋃ i, A i) = ⋃ i, setIncEdges F (A i) := by
  ext e
  simp only [mem_setIncEdges_iff, Set.Nonempty, Set.mem_inter_iff, Set.mem_iUnion]
  exact ⟨fun ⟨he, x, hxe, i, hxi⟩ ↦ ⟨i, he, x, hxe, hxi⟩,
    fun ⟨i, he, x, hxe, hxi⟩ ↦ ⟨he, x, hxe, i, hxi⟩⟩

theorem setIncEdges_biUnion {ι : Type*} (F : Set (Set V)) (s : Set ι) (A : ι → Set V) :
    setIncEdges F (⋃ i ∈ s, A i) = ⋃ i ∈ s, setIncEdges F (A i) := by
  ext e
  simp only [mem_setIncEdges_iff, Set.Nonempty, Set.mem_inter_iff, Set.mem_iUnion]
  exact ⟨fun ⟨he, x, hxe, i, hi, hxi⟩ ↦ ⟨i, hi, he, x, hxe, hxi⟩,
    fun ⟨i, hi, he, x, hxe, hxi⟩ ↦ ⟨he, x, hxe, i, hi, hxi⟩⟩

theorem setIncEdges_mono_left {F₁ F₂ : Set (Set V)} (hF : F₁ ⊆ F₂) (S : Set V) :
    setIncEdges F₁ S ⊆ setIncEdges F₂ S :=
  fun _ h ↦ ⟨hF h.1, h.2⟩

theorem setIncEdges_mono_right (F : Set (Set V)) {S₁ S₂ : Set V} (hS : S₁ ⊆ S₂) :
    setIncEdges F S₁ ⊆ setIncEdges F S₂ :=
  fun _ h ↦ ⟨h.1, h.2.mono (Set.inter_subset_inter_right _ hS)⟩

theorem finite_setIncEdges {F : Set (Set V)} (hF : F.Finite) (S : Set V) :
    (setIncEdges F S).Finite :=
  hF.subset (setIncEdges_subset F S)

/-- The set `N(S)` of hyperedges of `H` having nonempty intersection with `S`. -/
def incEdgesSet (H : Hypergraph V) (S : Set V) : Set (Set V) :=
  setIncEdges E(H) S

lemma incEdgesSet_def (H : Hypergraph V) (S : Set V) :
    incEdgesSet H S = setIncEdges E(H) S := by rfl

@[simp, grind =]
theorem mem_incEdgesSet_iff {H : Hypergraph V} {S e : Set V} :
    e ∈ incEdgesSet H S ↔ e ∈ E(H) ∧ (e ∩ S).Nonempty := by rfl

@[simp]
theorem incEdgesSet_singleton (H : Hypergraph V) (v : V) :
    incEdgesSet H {v} = H.incEdges v := by
  ext e; simp [incEdgesSet_def, setIncEdges_def]

@[simp]
theorem incEdgesSet_empty (H : Hypergraph V) :
    incEdgesSet H ∅ = ∅ :=
  setIncEdges_empty E(H)

@[simp]
theorem incEdgesSet_union (H : Hypergraph V) (A B : Set V) :
    incEdgesSet H (A ∪ B) = incEdgesSet H A ∪ incEdgesSet H B :=
  setIncEdges_union E(H) A B

theorem incEdgesSet_subset_edgeSet (H : Hypergraph V) (S : Set V) :
    incEdgesSet H S ⊆ E(H) :=
  setIncEdges_subset E(H) S

theorem incEdgesSet_mono {H : Hypergraph V} {S₁ S₂ : Set V} (hS : S₁ ⊆ S₂) :
    incEdgesSet H S₁ ⊆ incEdgesSet H S₂ :=
  setIncEdges_mono_right E(H) hS

theorem incEdgesSet_vertexSet {H : Hypergraph V} (hne : H.HasNonemptyEdges) :
    incEdgesSet H V(H) = E(H) := by
  ext e
  simp only [mem_incEdgesSet_iff, and_iff_left_iff_imp]
  intro he
  rw [Set.inter_eq_left.mpr (H.subset_vertexSet_of_mem_edgeSet he)]
  exact hne e he

theorem finite_incEdgesSet {H : Hypergraph V} (hV : V(H).Finite) (S : Set V) :
    (incEdgesSet H S).Finite :=
  finite_setIncEdges (H.finite_edgeSet_of_finite_vertexSet hV) S

/-- The vertex-deleted subhypergraph `H \ S`, induced on `V(H) \ S` with hyperedge set
`{e ∈ E(H) | Disjoint e S}`. -/
def deleteVerts (H : Hypergraph V) (S : Set V) : Hypergraph V :=
  H.induce (V(H) \ S)

lemma deleteVerts_def (H : Hypergraph V) (S : Set V) :
    deleteVerts H S = H.induce (V(H) \ S) := by rfl

@[simp]
theorem deleteVerts_vertexSet (H : Hypergraph V) (S : Set V) :
    V(deleteVerts H S) = V(H) \ S := by
  rw [deleteVerts_def, induce_vertexSet, Set.inter_eq_right.mpr Set.sdiff_subset]

theorem deleteVerts_edgeSet (H : Hypergraph V) (S : Set V) :
    E(deleteVerts H S) = {e ∈ E(H) | Disjoint e S} := by
  ext e
  rw [deleteVerts_def, mem_induce_edgeSet_iff, Set.subset_sdiff]
  exact ⟨fun ⟨he, _, hdisj⟩ ↦ ⟨he, hdisj⟩,
    fun ⟨he, hdisj⟩ ↦ ⟨he, H.subset_vertexSet_of_mem_edgeSet he, hdisj⟩⟩

@[simp, grind =]
theorem mem_deleteVerts_edgeSet_iff {H : Hypergraph V} {S e : Set V} :
    e ∈ E(deleteVerts H S) ↔ e ∈ E(H) ∧ Disjoint e S := by
  rw [deleteVerts_edgeSet]; rfl

theorem isSubhypergraph_deleteVerts (H : Hypergraph V) (S : Set V) :
    (deleteVerts H S).IsSubhypergraph H :=
  H.isSubhypergraph_induce (V(H) \ S)

theorem isUniform_deleteVerts {H : Hypergraph V} {r : ℕ} (hu : H.IsUniform r) (S : Set V) :
    (deleteVerts H S).IsUniform r :=
  fun e he ↦ hu e (mem_deleteVerts_edgeSet_iff.mp he).1

theorem finite_vertexSet_deleteVerts {H : Hypergraph V} (hV : V(H).Finite) (S : Set V) :
    V(deleteVerts H S).Finite := by
  rw [deleteVerts_vertexSet]; exact hV.sdiff

theorem order_deleteVerts {H : Hypergraph V} (hV : V(H).Finite) {S : Set V} (hS : S ⊆ V(H)) :
    (deleteVerts H S).order = H.order - S.ncard := by
  rw [order_def, order_def, deleteVerts_vertexSet, Set.ncard_sdiff hS (hV.subset hS)]

theorem edgeSet_eq_deleteVerts_union_incEdgesSet (H : Hypergraph V) (S : Set V) :
    E(deleteVerts H S) ∪ incEdgesSet H S = E(H) := by
  ext e
  simp only [Set.mem_union, mem_deleteVerts_edgeSet_iff, mem_incEdgesSet_iff,
    Set.disjoint_iff_inter_eq_empty, Set.nonempty_iff_ne_empty]
  by_cases h : e ∩ S = ∅ <;> simp [h]

theorem disjoint_deleteVerts_edgeSet_incEdgesSet (H : Hypergraph V) (S : Set V) :
    Disjoint (E(deleteVerts H S)) (incEdgesSet H S) := by
  rw [Set.disjoint_left]
  intro e he₁ he₂
  rw [mem_deleteVerts_edgeSet_iff] at he₁
  rw [mem_incEdgesSet_iff] at he₂
  exact he₂.2.ne_empty (Set.disjoint_iff_inter_eq_empty.mp he₁.2)

end HypergraphOps

/-! ### Complete uniform hypergraphs -/

section CompleteUniform

variable {V : Type*}

/-- A hypergraph `H` is a *complete `r`-uniform hypergraph* on `V(H)` if `H` is `r`-uniform and
every finite `r`-element subset of `V(H)` belongs to `E(H)`. -/
def IsCompleteUniform (H : Hypergraph V) (r : ℕ) : Prop :=
  H.IsUniform r ∧ ∀ e ⊆ V(H), e.Finite → e.ncard = r → e ∈ E(H)

lemma isCompleteUniform_def (H : Hypergraph V) (r : ℕ) :
    IsCompleteUniform H r ↔
      H.IsUniform r ∧ ∀ e ⊆ V(H), e.Finite → e.ncard = r → e ∈ E(H) := by rfl

@[simp, grind =]
theorem isCompleteUniform_iff {H : Hypergraph V} {r : ℕ} :
    IsCompleteUniform H r ↔
      H.IsUniform r ∧ ∀ e ⊆ V(H), e.Finite → e.ncard = r → e ∈ E(H) := by rfl

theorem IsCompleteUniform.isUniform {H : Hypergraph V} {r : ℕ} (hc : IsCompleteUniform H r) :
    H.IsUniform r := hc.1

/-- Every finite `r`-uniform hypergraph `H` has at most `H.order.choose r` hyperedges. -/
theorem size_le_choose_order {H : Hypergraph V} {r : ℕ} (hV : V(H).Finite)
    (hu : H.IsUniform r) : H.size ≤ H.order.choose r := by
  classical
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  rw [size_def, order_def, Set.ncard_eq_toFinset_card E(H) hE, Set.ncard_eq_toFinset_card V(H) hV,
    ← Finset.card_powersetCard r hV.toFinset]
  refine Finset.card_le_card_of_injOn
    (fun e ↦ hV.toFinset.filter (· ∈ e))
    (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ hEq ↦ ?_)
  · have heE : e ∈ E(H) := hE.mem_toFinset.mp (Finset.mem_coe.mp he)
    have hsub : e ⊆ V(H) := H.subset_vertexSet_of_mem_edgeSet heE
    have hcoe : ((hV.toFinset.filter (· ∈ e) : Finset V) : Set V) = e := by
      ext x
      simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨hsub hx, hx⟩⟩
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    rw [← Set.ncard_coe_finset, hcoe, hu.ncard_eq heE]
  · have he₁E : e₁ ∈ E(H) := hE.mem_toFinset.mp (Finset.mem_coe.mp he₁)
    have he₂E : e₂ ∈ E(H) := hE.mem_toFinset.mp (Finset.mem_coe.mp he₂)
    ext x
    have h := Finset.ext_iff.mp hEq x
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at h
    exact ⟨fun hx ↦ (h.mp ⟨H.subset_vertexSet_of_mem_edgeSet he₁E hx, hx⟩).2,
      fun hx ↦ (h.mpr ⟨H.subset_vertexSet_of_mem_edgeSet he₂E hx, hx⟩).2⟩

/-- A finite `r`-uniform hypergraph `H` is complete if and only if `H.size = H.order.choose r`. -/
theorem isCompleteUniform_iff_size_eq_choose {H : Hypergraph V} {r : ℕ} (hV : V(H).Finite)
    (hu : H.IsUniform r) : IsCompleteUniform H r ↔ H.size = H.order.choose r := by
  classical
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  let P : Finset (Finset V) := hV.toFinset.powersetCard r
  let Efin : Finset (Finset V) := P.filter (fun s : Finset V ↦ (s : Set V) ∈ E(H))
  have hcardE : Efin.card = H.size := by
    rw [size_def, Set.ncard_eq_toFinset_card E(H) hE]
    refine Finset.card_bij (fun (s : Finset V) _ ↦ (s : Set V))
      (fun s hs ↦ hE.mem_toFinset.mpr (Finset.mem_filter.mp hs).2)
      (fun _ _ _ _ h ↦ Finset.coe_injective h) (fun e he ↦ ?_)
    have heE : e ∈ E(H) := hE.mem_toFinset.mp he
    have hefin : e.Finite := hu.finite_of_mem heE
    refine ⟨hefin.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩,
      hefin.coe_toFinset⟩
    · intro x hx
      exact hV.mem_toFinset.mpr (H.subset_vertexSet_of_mem_edgeSet heE (hefin.mem_toFinset.mp hx))
    · rw [← Set.ncard_eq_toFinset_card e hefin, hu.ncard_eq heE]
    · rwa [hefin.coe_toFinset]
  have hcardP : P.card = H.order.choose r := by
    rw [Finset.card_powersetCard, order_def, Set.ncard_eq_toFinset_card V(H) hV]
  constructor
  · intro hc
    rw [← hcardE, ← hcardP]
    refine congrArg Finset.card (Finset.filter_true_of_mem fun s hs ↦ ?_)
    rw [Finset.mem_powersetCard] at hs
    refine hc.2 (s : Set V) (fun x hx ↦ hV.mem_toFinset.mp (hs.1 hx)) s.finite_toSet ?_
    rw [Set.ncard_coe_finset, hs.2]
  · intro hsize
    have hEq : Efin = P := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      (by rw [hcardE, hcardP, hsize])
    refine ⟨hu, fun e heV hefin hecard ↦ ?_⟩
    have hmemP : hefin.toFinset ∈ P := by
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx ↦ hV.mem_toFinset.mpr (heV (hefin.mem_toFinset.mp hx)), ?_⟩
      rw [← Set.ncard_eq_toFinset_card e hefin, hecard]
    rw [← hEq, Finset.mem_filter] at hmemP
    simpa [hefin.coe_toFinset] using hmemP.2

/-- On a finite vertex type `V`, `H.toHypergraph` is complete `r`-uniform if and only if
`H = TauCeti.UniformHypergraph.complete r V`. -/
theorem isCompleteUniform_toHypergraph_iff {r : ℕ} {V : Type*} [Fintype V]
    {H : TauCeti.UniformHypergraph r V} :
    IsCompleteUniform H.toHypergraph r ↔ H = TauCeti.UniformHypergraph.complete r V := by
  constructor
  · intro hc
    ext e
    simp only [TauCeti.UniformHypergraph.mem_edges_complete]
    refine ⟨fun he ↦ H.edge_card e he, fun hcard ↦ ?_⟩
    rw [← TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet]
    refine hc.2 (e : Set V) (by simp) e.finite_toSet ?_
    rwa [Set.ncard_coe_finset]
  · rintro rfl
    refine ⟨(TauCeti.UniformHypergraph.complete r V).isUniform_toHypergraph,
      fun e _ hefin hecard ↦ ?_⟩
    have hmem : hefin.toFinset ∈ (TauCeti.UniformHypergraph.complete r V).edges := by
      rw [TauCeti.UniformHypergraph.mem_edges_complete, ← Set.ncard_eq_toFinset_card e hefin,
        hecard]
    rw [← TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet, hefin.coe_toFinset] at hmem
    exact hmem

end CompleteUniform

/-! ### Walk indexing, suffix `walkDrop`, and subsegments -/

section WalkSegments

variable {V : Type*} {H : Hypergraph V}

/-- Every `m < w.vertices.length` entry of `w.vertices` equals `w.getVert m`. -/
theorem walk_vertices_getElem_eq_getVert :
    ∀ {u v : V} (w : H.Walk u v) (m : ℕ) (hm : m < w.vertices.length),
      w.vertices[m] = w.getVert m
  | _, _, Walk.nil _, 0, _ => rfl
  | _, _, Walk.nil _, _ + 1, hm => by simp at hm
  | _, _, Walk.cons _ _ _ _ _ _, 0, _ => rfl
  | _, _, Walk.cons _ _ _ _ _ p, m + 1, hm => by
    simp only [Walk.vertices_cons, List.getElem_cons_succ, Walk.getVert_cons_succ]
    exact walk_vertices_getElem_eq_getVert p m (Nat.lt_of_succ_lt_succ hm)

/-- At `m = w.length`, `w.getVert w.length = v`. -/
@[scoped simp]
theorem walk_getVert_length : ∀ {u v : V} (w : H.Walk u v), w.getVert w.length = v
  | _, _, Walk.nil _ => rfl
  | _, _, Walk.cons _ _ _ _ _ p => by
    simp [Walk.length_cons, Walk.getVert_cons_succ, walk_getVert_length p]

/-- For every step `i < w.length`, both `w.getVert i` and `w.getVert (i + 1)` lie in `w.edges[i]`
and are distinct. -/
theorem walk_getVert_adj_getEdge :
    ∀ {u v : V} (w : H.Walk u v) (i : Fin w.length),
      w.getVert i.val ∈ w.edges[i.val]'(by rw [w.length_edges]; exact i.isLt) ∧
      w.getVert (i.val + 1) ∈ w.edges[i.val]'(by rw [w.length_edges]; exact i.isLt) ∧
      w.getVert i.val ≠ w.getVert (i.val + 1)
  | _, _, Walk.nil _, i => Fin.elim0 i
  | _, _, Walk.cons _ _ hu hv hne _, ⟨0, _⟩ => by
    simp only [Walk.edges_cons, List.getElem_cons_zero, Walk.getVert_zero,
      Walk.getVert_cons_succ]
    exact ⟨hu, hv, hne⟩
  | _, _, Walk.cons _ _ _ _ _ p, ⟨i + 1, hi⟩ => by
    have hi' : i < p.length := Nat.lt_of_succ_lt_succ hi
    have ih := walk_getVert_adj_getEdge p ⟨i, hi'⟩
    simpa [Walk.edges_cons, Walk.getVert_cons_succ] using ih

/-- Drops the first `m ≤ w.length` steps of `w : H.Walk u v`, yielding the suffix walk from
`w.getVert m` to `v`. -/
def walkDrop : ∀ {u v : V} (w : H.Walk u v) (m : ℕ), m ≤ w.length → H.Walk (w.getVert m) v
  | _, _, Walk.nil hu, 0, _ => Walk.nil hu
  | _, _, Walk.nil _, _ + 1, hm => absurd hm (by simp)
  | _, _, Walk.cons e he hu hv hne p, 0, _ => Walk.cons e he hu hv hne p
  | _, _, Walk.cons _ _ _ _ _ p, m + 1, hm => walkDrop p m (Nat.le_of_succ_le_succ hm)

@[simp]
theorem length_walkDrop {u v : V} (w : H.Walk u v) (m : ℕ) (hm : m ≤ w.length) :
    (walkDrop w m hm).length = w.length - m := by
  induction w generalizing m with
  | nil _ => cases m with | zero => rfl | succ _ => simp at hm
  | cons _ _ _ _ _ p ih =>
    cases m with
    | zero => rfl
    | succ m => simp [walkDrop, ih m (Nat.le_of_succ_le_succ hm)]

@[simp]
theorem vertices_walkDrop {u v : V} (w : H.Walk u v) (m : ℕ) (hm : m ≤ w.length) :
    (walkDrop w m hm).vertices = w.vertices.drop m := by
  induction w generalizing m with
  | nil _ => cases m with | zero => rfl | succ _ => simp at hm
  | cons _ _ _ _ _ p ih =>
    cases m with
    | zero => rfl
    | succ m => simp [walkDrop, ih m (Nat.le_of_succ_le_succ hm)]

@[simp]
theorem edges_walkDrop {u v : V} (w : H.Walk u v) (m : ℕ) (hm : m ≤ w.length) :
    (walkDrop w m hm).edges = w.edges.drop m := by
  induction w generalizing m with
  | nil _ => cases m with | zero => rfl | succ _ => simp at hm
  | cons _ _ _ _ _ p ih =>
    cases m with
    | zero => rfl
    | succ m => simp [walkDrop, ih m (Nat.le_of_succ_le_succ hm)]

theorem isPath_walkDrop {u v : V} {w : H.Walk u v} (hw : w.IsPath) (m : ℕ) (hm : m ≤ w.length) :
    (walkDrop w m hm).IsPath := by
  rw [Walk.isPath_iff, vertices_walkDrop, edges_walkDrop]
  exact ⟨hw.1.drop, hw.2.drop⟩

/-- Extracts the subsegment `P_{v_i ~ v_j}` (`i ≤ j ≤ w.length`) of a Berge walk `w`, from
`w.getVert i` to `w.getVert j`. -/
def walkSubsegment :
    ∀ {u v : V} (w : H.Walk u v) (i j : ℕ), i ≤ j → j ≤ w.length →
      H.Walk (w.getVert i) (w.getVert j)
  | _, _, Walk.nil hu, 0, 0, _, _ => Walk.nil hu
  | _, _, Walk.nil _, 0, _ + 1, _, hj => absurd hj (by simp)
  | _, _, Walk.nil _, _ + 1, _, hij, hj => absurd (hij.trans hj) (by simp)
  | _, _, Walk.cons e he hu hv hne p, 0, j, _, hj =>
    (Walk.cons e he hu hv hne p).take j hj
  | _, _, Walk.cons _ _ _ _ _ _, _ + 1, 0, hij, _ => absurd hij (by simp)
  | _, _, Walk.cons _ _ _ _ _ p, i + 1, j + 1, hij, hj =>
    walkSubsegment p i j (Nat.le_of_succ_le_succ hij) (Nat.le_of_succ_le_succ hj)

private lemma walkSubsegment_spec {u v : V} (w : H.Walk u v) (i j : ℕ) (hij : i ≤ j)
    (hj : j ≤ w.length) :
    (walkSubsegment w i j hij hj).length = j - i ∧
    (walkSubsegment w i j hij hj).vertices = (w.vertices.take (j + 1)).drop i ∧
    (walkSubsegment w i j hij hj).edges = (w.edges.take j).drop i := by
  induction w generalizing i j with
  | nil _ =>
    cases i with
    | zero => cases j with | zero => exact ⟨rfl, rfl, rfl⟩ | succ _ => simp at hj
    | succ _ => have := hij.trans hj; simp at this
  | cons _ _ _ _ _ p ih =>
    cases i with
    | zero =>
      exact ⟨Walk.length_take _ j hj, Walk.vertices_take _ j hj, Walk.edges_take _ j hj⟩
    | succ i =>
      cases j with
      | zero => simp at hij
      | succ j =>
        obtain ⟨hl, hv, he⟩ := ih i j (Nat.le_of_succ_le_succ hij) (Nat.le_of_succ_le_succ hj)
        exact ⟨by simp [walkSubsegment, hl], by simp [walkSubsegment, hv],
          by simp [walkSubsegment, he]⟩

@[simp]
theorem length_walkSubsegment {u v : V} (w : H.Walk u v) (i j : ℕ) (hij : i ≤ j)
    (hj : j ≤ w.length) :
    (walkSubsegment w i j hij hj).length = j - i :=
  (walkSubsegment_spec w i j hij hj).1

@[simp]
theorem vertices_walkSubsegment {u v : V} (w : H.Walk u v) (i j : ℕ) (hij : i ≤ j)
    (hj : j ≤ w.length) :
    (walkSubsegment w i j hij hj).vertices = (w.vertices.take (j + 1)).drop i :=
  (walkSubsegment_spec w i j hij hj).2.1

@[simp]
theorem edges_walkSubsegment {u v : V} (w : H.Walk u v) (i j : ℕ) (hij : i ≤ j)
    (hj : j ≤ w.length) :
    (walkSubsegment w i j hij hj).edges = (w.edges.take j).drop i :=
  (walkSubsegment_spec w i j hij hj).2.2

theorem isPath_walkSubsegment {u v : V} {w : H.Walk u v} (hw : w.IsPath) (i j : ℕ)
    (hij : i ≤ j) (hj : j ≤ w.length) :
    (walkSubsegment w i j hij hj).IsPath := by
  rw [Walk.isPath_iff, vertices_walkSubsegment, edges_walkSubsegment]
  exact ⟨(hw.1.take).drop, (hw.2.take).drop⟩

end WalkSegments

/-! ### Equivalence between `BergeCopy (pathGraph (k + 1))` and Berge `Walk.IsPath` -/

section BergePathBridge

private lemma hinc_shift {k : ℕ} {V : Type*} {r : ℕ} {H : TauCeti.UniformHypergraph r V}
    (f : Fin (k + 2) ↪ V) (g : Fin (k + 1) ↪ H.edges)
    (hinc : ∀ i : Fin (k + 1), f i.castSucc ∈ (g i).1 ∧ f i.succ ∈ (g i).1) :
    ∀ i : Fin k, f i.succ.castSucc ∈ (g i.succ).1 ∧ f i.succ.succ ∈ (g i.succ).1 := by
  intro i
  rw [← Fin.succ_castSucc]
  exact hinc i.succ

private def walkOfPathGraphBergeCopyAux {r : ℕ} {V : Type*} (H : TauCeti.UniformHypergraph r V) :
    ∀ (k : ℕ) (f : Fin (k + 1) ↪ V) (g : Fin k ↪ H.edges)
      (_hinc : ∀ i : Fin k, f i.castSucc ∈ (g i).1 ∧ f i.succ ∈ (g i).1),
      H.toHypergraph.Walk (f 0) (f (Fin.last k))
  | 0, f, _, _ => Walk.nil (by simp)
  | k + 1, f, g, hinc =>
    let f' : Fin (k + 1) ↪ V :=
      ⟨fun i ↦ f i.succ, fun _ _ h ↦ Fin.succ_injective _ (f.injective h)⟩
    let g' : Fin k ↪ H.edges :=
      ⟨fun i ↦ g i.succ, fun _ _ h ↦ Fin.succ_injective _ (g.injective h)⟩
    have he : ((g 0).1 : Set V) ∈ E(H.toHypergraph) :=
      TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr (g 0).2
    have h0 : f 0 ∈ ((g 0).1 : Set V) := by simpa [Fin.castSucc_zero] using (hinc 0).1
    have h1 : f (Fin.succ 0) ∈ ((g 0).1 : Set V) := (hinc 0).2
    have hne : f 0 ≠ f (Fin.succ 0) := fun h ↦ Fin.succ_ne_zero 0 (f.injective h).symm
    Walk.cons ((g 0).1 : Set V) he h0 h1 hne
      (walkOfPathGraphBergeCopyAux H k f' g' (hinc_shift f g hinc))

private lemma walkOfPathGraphBergeCopyAux_vertices_edges {r : ℕ} {V : Type*}
    (H : TauCeti.UniformHypergraph r V) :
    ∀ (k : ℕ) (f : Fin (k + 1) ↪ V) (g : Fin k ↪ H.edges)
      (hinc : ∀ i : Fin k, f i.castSucc ∈ (g i).1 ∧ f i.succ ∈ (g i).1),
      (walkOfPathGraphBergeCopyAux H k f g hinc).vertices = List.ofFn f ∧
      (walkOfPathGraphBergeCopyAux H k f g hinc).edges =
        List.ofFn (fun i : Fin k ↦ ((g i).1 : Set V)) ∧
      (walkOfPathGraphBergeCopyAux H k f g hinc).length = k
  | 0, f, _, _ => by simp [walkOfPathGraphBergeCopyAux]
  | k + 1, f, g, hinc => by
    let f' : Fin (k + 1) ↪ V :=
      ⟨fun i ↦ f i.succ, fun _ _ h ↦ Fin.succ_injective _ (f.injective h)⟩
    let g' : Fin k ↪ H.edges :=
      ⟨fun i ↦ g i.succ, fun _ _ h ↦ Fin.succ_injective _ (g.injective h)⟩
    obtain ⟨hv, he, hl⟩ :=
      walkOfPathGraphBergeCopyAux_vertices_edges H k f' g' (hinc_shift f g hinc)
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [walkOfPathGraphBergeCopyAux]
      rw [Walk.vertices_cons, hv, List.ofFn_succ (f := ⇑f)]
      rfl
    · dsimp only [walkOfPathGraphBergeCopyAux]
      rw [Walk.edges_cons, he, List.ofFn_succ]
      rfl
    · dsimp only [walkOfPathGraphBergeCopyAux]
      rw [Walk.length_cons, hl]

private def pathGraphEdgeMinVal {n : ℕ} (e : Sym2 (Fin n)) : ℕ :=
  Sym2.lift ⟨fun a b ↦ min a.val b.val, fun a b ↦ Nat.min_comm a.val b.val⟩ e

private lemma pathGraphEdgeMinVal_lt {k : ℕ}
    (e : (SimpleGraph.pathGraph (k + 1)).edgeSet) :
    pathGraphEdgeMinVal e.1 < k := by
  rcases e with ⟨e₀, he₀⟩
  refine Sym2.ind (fun a b hab ↦ ?_) e₀ he₀
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] at hab
  change min a.val b.val < k
  omega

private def pathGraphEdgeIndex {k : ℕ}
    (e : (SimpleGraph.pathGraph (k + 1)).edgeSet) : Fin k :=
  ⟨pathGraphEdgeMinVal e.1, pathGraphEdgeMinVal_lt e⟩

private lemma pathGraphEdgeIndex_spec {k : ℕ}
    (e : (SimpleGraph.pathGraph (k + 1)).edgeSet) :
    e.1 = s((pathGraphEdgeIndex e).castSucc, (pathGraphEdgeIndex e).succ) := by
  rcases e with ⟨e₀, he₀⟩
  revert he₀
  refine Sym2.ind (fun a b hab ↦ ?_) e₀
  change s(a, b) =
    s((pathGraphEdgeIndex ⟨s(a, b), hab⟩).castSucc, (pathGraphEdgeIndex ⟨s(a, b), hab⟩).succ)
  have hadj := (SimpleGraph.mem_edgeSet _).mp hab
  rw [SimpleGraph.pathGraph_adj] at hadj
  rcases hadj with h | h
  · have hmin : min a.val b.val = a.val := by omega
    have hc : (pathGraphEdgeIndex ⟨s(a, b), hab⟩).castSucc = a :=
      Fin.ext (by simp [pathGraphEdgeIndex, pathGraphEdgeMinVal, hmin])
    have hs : (pathGraphEdgeIndex ⟨s(a, b), hab⟩).succ = b :=
      Fin.ext (by simp [pathGraphEdgeIndex, pathGraphEdgeMinVal, hmin, h])
    rw [hc, hs]
  · have hmin : min a.val b.val = b.val := by omega
    have hc : (pathGraphEdgeIndex ⟨s(a, b), hab⟩).castSucc = b :=
      Fin.ext (by simp [pathGraphEdgeIndex, pathGraphEdgeMinVal, hmin])
    have hs : (pathGraphEdgeIndex ⟨s(a, b), hab⟩).succ = a :=
      Fin.ext (by simp [pathGraphEdgeIndex, pathGraphEdgeMinVal, hmin, h])
    rw [hc, hs, Sym2.eq_swap]

/-- An `r`-uniform hypergraph `H` contains a Berge copy of `SimpleGraph.pathGraph (k + 1)` if and
only if `H.toHypergraph` contains a Berge path of length `k`. -/
theorem containsBerge_pathGraph_iff_exists_isPath {r k : ℕ} {V : Type*}
    {H : TauCeti.UniformHypergraph r V} :
    H.ContainsBerge (SimpleGraph.pathGraph (k + 1)) ↔
      ∃ (u v : V) (w : H.toHypergraph.Walk u v), w.IsPath ∧ w.length = k := by
  classical
  rw [TauCeti.UniformHypergraph.containsBerge_iff]
  constructor
  · rintro ⟨b⟩
    let edgeEmb : Fin k ↪ (SimpleGraph.pathGraph (k + 1)).edgeSet :=
      ⟨fun i ↦ ⟨s(i.castSucc, i.succ), by
          rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]
          exact Or.inl rfl⟩,
       fun i j h ↦ by
          have hEq : (s(i.castSucc, i.succ) : Sym2 (Fin (k + 1))) = s(j.castSucc, j.succ) :=
            Subtype.mk.inj h
          rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact Fin.castSucc_injective _ h1
          · exfalso
            have v1 := congrArg Fin.val h1
            have v2 := congrArg Fin.val h2
            simp only [Fin.val_castSucc, Fin.val_succ] at v1 v2
            omega⟩
    let g : Fin k ↪ H.edges := edgeEmb.trans b.toEdge
    have hinc : ∀ i : Fin k, b.toVert i.castSucc ∈ (g i).1 ∧ b.toVert i.succ ∈ (g i).1 :=
      fun i ↦ ⟨b.mem_toEdge (edgeEmb i) (Sym2.mem_mk_left _ _),
        b.mem_toEdge (edgeEmb i) (Sym2.mem_mk_right _ _)⟩
    let w := walkOfPathGraphBergeCopyAux H k b.toVert g hinc
    obtain ⟨hv, he, hl⟩ := walkOfPathGraphBergeCopyAux_vertices_edges H k b.toVert g hinc
    refine ⟨b.toVert 0, b.toVert (Fin.last k), w, ⟨?_, ?_⟩, hl⟩
    · rw [hv, List.nodup_ofFn]; exact b.toVert.injective
    · rw [he, List.nodup_ofFn]
      intro i j hij
      exact g.injective (Subtype.ext (Finset.coe_injective hij))
  · rintro ⟨u, v, w, hw, hlen⟩
    have hvlen : w.vertices.length = k + 1 := by rw [w.length_vertices, hlen]
    have helen : w.edges.length = k := by rw [w.length_edges, hlen]
    let toVert : Fin (k + 1) ↪ V :=
      ⟨fun i ↦ w.getVert i.val,
       fun i j hij ↦ by
          dsimp only at hij
          have hi : i.val < w.vertices.length := by omega
          have hj : j.val < w.vertices.length := by omega
          rw [← walk_vertices_getElem_eq_getVert w i.val hi,
            ← walk_vertices_getElem_eq_getVert w j.val hj] at hij
          exact Fin.ext ((List.Nodup.getElem_inj_iff hw.1).mp hij)⟩
    have hedgeMem : ∀ m (hm : m < w.edges.length),
        ∃ f ∈ H.edges, (f : Set V) = w.edges[m] := fun m hm ↦ by
      have hmem : w.edges[m] ∈ E(H.toHypergraph) :=
        w.mem_edgeSet_of_mem_edges (List.getElem_mem hm)
      rwa [H.toHypergraph_edgeSet] at hmem
    let edgeFin : Fin k → H.edges := fun i ↦
      ⟨(hedgeMem i.val (helen ▸ i.isLt)).choose,
        (hedgeMem i.val (helen ▸ i.isLt)).choose_spec.1⟩
    have hedgeFin_coe : ∀ i : Fin k, ((edgeFin i).1 : Set V) = w.edges[i.val]'(helen ▸ i.isLt) :=
      fun i ↦ (hedgeMem i.val (helen ▸ i.isLt)).choose_spec.2
    have hedgeInj : Function.Injective edgeFin := fun i j hij ↦ by
      have hset : w.edges[i.val]'(helen ▸ i.isLt) = w.edges[j.val]'(helen ▸ j.isLt) := by
        rw [← hedgeFin_coe i, ← hedgeFin_coe j, hij]
      exact Fin.ext ((List.Nodup.getElem_inj_iff hw.2).mp hset)
    let edgeIdx : (SimpleGraph.pathGraph (k + 1)).edgeSet ↪ Fin k :=
      ⟨pathGraphEdgeIndex, fun e₁ e₂ hEq ↦
        Subtype.ext (by rw [pathGraphEdgeIndex_spec e₁, pathGraphEdgeIndex_spec e₂, hEq])⟩
    refine ⟨⟨toVert, edgeIdx.trans ⟨edgeFin, hedgeInj⟩, fun e x hx ↦ ?_⟩⟩
    let i : Fin k := pathGraphEdgeIndex e
    have hadj := walk_getVert_adj_getEdge w ⟨i.val, hlen ▸ i.isLt⟩
    rw [pathGraphEdgeIndex_spec e, Sym2.mem_iff] at hx
    change toVert x ∈ ((edgeFin i).1 : Set V)
    rw [hedgeFin_coe i]
    rcases hx with rfl | rfl
    · exact hadj.1
    · exact hadj.2.1

/-- An `r`-uniform hypergraph `H` is Berge-`P_k`-free (`SimpleGraph.pathGraph (k + 1)`) if and only
if `H.toHypergraph` contains no Berge path of length `k`. -/
theorem isBergeFree_pathGraph_iff_isBergePathFree {r k : ℕ} {V : Type*}
    {H : TauCeti.UniformHypergraph r V} :
    H.IsBergeFree (SimpleGraph.pathGraph (k + 1)) ↔ H.toHypergraph.IsBergePathFree k := by
  rw [TauCeti.UniformHypergraph.isBergeFree_def, containsBerge_pathGraph_iff_exists_isPath,
    Hypergraph.isBergePathFree_iff_not_exists_length_eq]

end BergePathBridge

end Papers.arxiv_2404_00873
