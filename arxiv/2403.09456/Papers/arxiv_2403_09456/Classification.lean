module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jagdeep Singh, Vaidy Sivaraman,
   "Edge-apexing in hereditary classes of graphs", arXiv:2403.09456,
   https://arxiv.org/abs/2403.09456, DOI: https://doi.org/10.1016/j.disc.2024.114234. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09456.EightVertex
public import Papers.arxiv_2403_09456.SevenClassification
public import Papers.arxiv_2403_09456.EightCertificates1
public import Papers.arxiv_2403_09456.EightCertificates2
public import Papers.arxiv_2403_09456.EightCertificates3
public import Papers.arxiv_2403_09456.EightCertificates4
public import Papers.arxiv_2403_09456.EightCertificates5
public import Papers.arxiv_2403_09456.EightCertificates6
public import Papers.arxiv_2403_09456.EightCertificates7

/-!
# Complete Classification of Minimal Forbidden Induced Subgraphs for Edge-Apex Cographs

Assembly of the order-8 certificate proofs (`eightCerts1_ok`–`eightCerts7_ok`) with
Proposition `\ref{8_vtx}` (`iso_figEight_of_disjoint_p4`) and the small-order completeness results
(`n = 5, 6, 7`) to establish Theorem `\ref{cograph_extension}` in full, together with the exact
32-graph minimal forbidden induced subgraph characterization of `IsEdgeApexCograph` and pairwise
non-isomorphism of all 32 obstructions (Figures `\ref{cograph_5}`–`\ref{cograph_8_3}`), under
standard Lean axioms.

## Main declarations

- **Order-8 completeness**: `exists_disjoint_p4_of_isForbiddenInducedSubgraph_eight`,
  `IsCatalog8Graph`, `isCatalog8Graph_def`, `isCatalog8Graph_iso_iff`,
  `IsCatalog8Graph.isForbiddenInducedSubgraph`, `isCatalog8Graph_of_isForbiddenInducedSubgraph`.
- **Full 32-graph catalog**: `IsCatalogGraph`, `isCatalogGraph_def`, `isCatalogGraph_iso_iff`,
  `IsCatalogGraph.isForbiddenInducedSubgraph`, `catalog8Graphs`, `catalog8Masks`,
  `allCatalogGraphs`, `allCatalogGraphs_length`, `allCatalogGraphs_pairwise_not_iso`,
  `isCatalogGraph_iff_exists_mem_allCatalogGraphs`.
- **Theorem `\ref{cograph_extension}` & characterizations**:
  `natCard_and_isCatalogGraph_of_isForbiddenInducedSubgraph`,
  `isForbiddenInducedSubgraph_edgeApexCograph_iff`,
  `isEdgeApexCograph_iff_forall_mem_allCatalogGraphs_isInducedSubgraphFree`,
  `isEdgeApexCograph_iff_forall_isCatalogGraph_isInducedSubgraphFree`,
  `forbiddenInducedIsoClasses_edgeApexCograph_eq`,
  `ncard_forbiddenInducedIsoClasses_edgeApexCograph`.
- **Algorithm 1 (`n = 8`) & explicit witnesses**: `findEdgeApexCographObstructions_eight_eq`,
  `figFive2_iso_c5PlusEdgeGraph`, `figSix5_iso_k3CoronaK2Graph`, and non-vacuity checks.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.09456`):
- Theorem `\ref{cograph_extension}` (Section 1, lines 134–137):
  `natCard_and_isCatalogGraph_of_isForbiddenInducedSubgraph`,
  `isForbiddenInducedSubgraph_edgeApexCograph_iff`,
  `isEdgeApexCograph_iff_forall_isCatalogGraph_isInducedSubgraphFree`.
- Textual graph identifications (Section 1, line 140):
  `figFive2_iso_c5PlusEdgeGraph` ($C_5 + e$), `figSix5_iso_k3CoronaK2Graph` ($K_3 \circ K_2$).
- Algorithm `\ref{pseudocode2}` at `n = 8` (Section 3, lines 333–374):
  `findEdgeApexCographObstructions_eight_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_09456

open SimpleGraph

/-! ### 1. Order-8 Certificate Assembly and Completeness -/

section OrderEightClassification

private lemma mem_seeds7_split7 {s : ℕ} (hs : s ∈ seeds7) :
    s ∈ seeds7.take 63 ∨
      s ∈ (seeds7.drop 63).take 32 ∨
      s ∈ (seeds7.drop 95).take 34 ∨
      s ∈ (seeds7.drop 129).take 27 ∨
      s ∈ (seeds7.drop 156).take 26 ∨
      s ∈ (seeds7.drop 182).take 23 ∨
      s ∈ seeds7.drop 205 := by
  rw [← List.take_append_drop 63 seeds7, List.mem_append] at hs
  rcases hs with h1 | hrest
  · exact Or.inl h1
  · rw [← List.take_append_drop 32 (seeds7.drop 63), List.drop_drop, List.mem_append] at hrest
    rcases hrest with h2 | hrest
    · exact Or.inr (Or.inl h2)
    · rw [← List.take_append_drop 34 (seeds7.drop 95), List.drop_drop, List.mem_append] at hrest
      rcases hrest with h3 | hrest
      · exact Or.inr (Or.inr (Or.inl h3))
      · rw [← List.take_append_drop 27 (seeds7.drop 129), List.drop_drop,
          List.mem_append] at hrest
        rcases hrest with h4 | hrest
        · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        · rw [← List.take_append_drop 26 (seeds7.drop 156), List.drop_drop,
            List.mem_append] at hrest
          rcases hrest with h5 | hrest
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
          · rw [← List.take_append_drop 23 (seeds7.drop 182), List.drop_drop,
              List.mem_append] at hrest
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hrest))))

private lemma eightCerts_all_ok :
    ∀ s ∈ seeds7, ∀ w < 128, maskEightFilter (fastBaseMask 7 s) w = true →
      ∃ c, verifyEightNoDisjointStep (fastExtendMask 7 s w) c = true := by
  intro s hs w hw hfilt
  rcases mem_seeds7_split7 hs with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact eightCerts1_ok s h1 w hw hfilt
  · exact eightCerts2_ok s h2 w hw hfilt
  · exact eightCerts3_ok s h3 w hw hfilt
  · exact eightCerts4_ok s h4 w hw hfilt
  · exact eightCerts5_ok s h5 w hw hfilt
  · exact eightCerts6_ok s h6 w hw hfilt
  · exact eightCerts7_ok s h7 w hw hfilt

/-- Every 8-vertex minimal forbidden induced subgraph for `EdgeApexClass CographClass` contains
two vertex-disjoint induced `P₄`s. -/
theorem exists_disjoint_p4_of_isForbiddenInducedSubgraph_eight {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G) (hcard : Nat.card V = 8) :
    ∃ p q : pathGraph 4 ↪g G, Disjoint (Set.range p) (Set.range q) :=
  exists_disjoint_p4_of_eight_certs eightCerts_all_ok hG hcard

/-- Disjunction identifying any simple graph isomorphic to one of the three 8-vertex catalog graphs
of Figure `\ref{cograph_8_3}` (`figEightA`, `figEightB`, `figEightC`). -/
def IsCatalog8Graph {V : Type} (G : SimpleGraph V) : Prop :=
  Nonempty (G ≃g figEightA) ∨ Nonempty (G ≃g figEightB) ∨ Nonempty (G ≃g figEightC)

lemma isCatalog8Graph_def {V : Type} (G : SimpleGraph V) :
    IsCatalog8Graph G ↔
      Nonempty (G ≃g figEightA) ∨ Nonempty (G ≃g figEightB) ∨ Nonempty (G ≃g figEightC) :=
  Iff.rfl

/-- Graph isomorphisms preserve and reflect `IsCatalog8Graph`. -/
theorem isCatalog8Graph_iso_iff {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsCatalog8Graph G ↔ IsCatalog8Graph H := by
  have h {n : ℕ} (K : SimpleGraph (Fin n)) : Nonempty (G ≃g K) ↔ Nonempty (H ≃g K) :=
    ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩
  simp only [isCatalog8Graph_def, h]

/-- Every graph satisfying `IsCatalog8Graph` is a minimal forbidden induced subgraph for
`EdgeApexClass CographClass`. -/
theorem IsCatalog8Graph.isForbiddenInducedSubgraph {V : Type} {G : SimpleGraph V}
    (hG : IsCatalog8Graph G) : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G := by
  have tr (H : SimpleGraph (Fin 8))
      (hH : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) H) (h : Nonempty (G ≃g H)) :
      IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G :=
    let ⟨e⟩ := h
    (isHereditaryGraphClass_edgeApexClass_cographClass.isGraphClass
      |>.isForbiddenInducedSubgraph_iff e).mpr hH
  rcases hG with hA | hB | hC
  · exact tr figEightA isForbiddenInducedSubgraph_figEightA hA
  · exact tr figEightB isForbiddenInducedSubgraph_figEightB hB
  · exact tr figEightC isForbiddenInducedSubgraph_figEightC hC

/-- Every 8-vertex minimal forbidden induced subgraph for edge-apex cographs is isomorphic to
`figEightA`, `figEightB`, or `figEightC` (Figure `\ref{cograph_8_3}`). -/
theorem isCatalog8Graph_of_isForbiddenInducedSubgraph {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G) (hcard : Nat.card V = 8) :
    IsCatalog8Graph G :=
  iso_figEight_of_disjoint_p4 hG (exists_disjoint_p4_of_isForbiddenInducedSubgraph_eight hG hcard)

end OrderEightClassification

/-! ### 2. The Complete 32-Graph Catalog and Pairwise Non-Isomorphism -/

section FullCatalog

/-- Disjunction identifying any simple graph isomorphic to one of the 32 catalog graphs in
Figures `\ref{cograph_5}`, `\ref{cograph_6}`, `\ref{cograph_7}`, and `\ref{cograph_8_3}`. -/
def IsCatalogGraph {V : Type} (G : SimpleGraph V) : Prop :=
  IsCatalog567Graph G ∨ IsCatalog8Graph G

lemma isCatalogGraph_iff {V : Type} (G : SimpleGraph V) :
    IsCatalogGraph G ↔ IsCatalog567Graph G ∨ IsCatalog8Graph G := Iff.rfl

lemma isCatalogGraph_def {V : Type} (G : SimpleGraph V) :
    IsCatalogGraph G ↔
      Nonempty (G ≃g figFive1) ∨ Nonempty (G ≃g figFive2) ∨ Nonempty (G ≃g figSix1) ∨
      Nonempty (G ≃g figSix2) ∨ Nonempty (G ≃g figSix3) ∨ Nonempty (G ≃g figSix4) ∨
      Nonempty (G ≃g figSix5) ∨ Nonempty (G ≃g figSix6) ∨ Nonempty (G ≃g figSix7) ∨
      Nonempty (G ≃g figSix8) ∨ Nonempty (G ≃g figSix9) ∨ Nonempty (G ≃g figSix10) ∨
      Nonempty (G ≃g figSix11) ∨ Nonempty (G ≃g figSix12) ∨ Nonempty (G ≃g figSix13) ∨
      Nonempty (G ≃g figSix14) ∨ Nonempty (G ≃g figSix15) ∨ Nonempty (G ≃g figSix16) ∨
      Nonempty (G ≃g figSix17) ∨ Nonempty (G ≃g figSix18) ∨ Nonempty (G ≃g figSeven1) ∨
      Nonempty (G ≃g figSeven2) ∨ Nonempty (G ≃g figSeven3) ∨ Nonempty (G ≃g figSeven4) ∨
      Nonempty (G ≃g figSeven5) ∨ Nonempty (G ≃g figSeven6) ∨ Nonempty (G ≃g figSeven7) ∨
      Nonempty (G ≃g figSeven8) ∨ Nonempty (G ≃g figSeven9) ∨ Nonempty (G ≃g figEightA) ∨
      Nonempty (G ≃g figEightB) ∨ Nonempty (G ≃g figEightC) := by
  simp only [isCatalogGraph_iff, isCatalog567Graph_def, isCatalog8Graph_def, or_assoc]

/-- Graph isomorphisms preserve and reflect `IsCatalogGraph`. -/
theorem isCatalogGraph_iso_iff {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsCatalogGraph G ↔ IsCatalogGraph H :=
  or_congr (isCatalog567Graph_iso_iff e) (isCatalog8Graph_iso_iff e)

/-- Every graph satisfying `IsCatalogGraph` is a minimal forbidden induced subgraph for
`EdgeApexClass CographClass`. -/
theorem IsCatalogGraph.isForbiddenInducedSubgraph {V : Type} {G : SimpleGraph V}
    (hG : IsCatalogGraph G) : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G :=
  hG.elim IsCatalog567Graph.isForbiddenInducedSubgraph IsCatalog8Graph.isForbiddenInducedSubgraph

/-- Ordered list of the three 8-vertex catalog graphs (Figure `\ref{cograph_8_3}`). -/
@[expose] def catalog8Graphs : List (SimpleGraph (Fin 8)) := [figEightA, figEightB, figEightC]

private abbrev figEightAGraph : SimpleGraph (Fin 8) :=
  graphOfEdges 8 [(0,1), (1,2), (2,3), (4,5), (5,6), (6,7)]

private abbrev figEightBGraph : SimpleGraph (Fin 8) :=
  graphOfEdges 8 [(0,1), (1,2), (2,3), (4,5), (5,6), (6,7),
    (1,4), (1,5), (1,6), (1,7), (2,4), (2,5), (2,6), (2,7)]

private abbrev figEightCGraph : SimpleGraph (Fin 8) :=
  graphOfEdges 8 [(0,1), (1,2), (2,3), (4,5), (5,6), (6,7),
    (0,4), (0,5), (0,6), (0,7), (1,4), (1,5), (1,6), (1,7),
    (2,4), (2,5), (2,6), (2,7), (3,4), (3,5), (3,6), (3,7)]

private lemma figEightAGraph_eq : figEightAGraph = figEightA := by
  ext i j
  rw [graphOfEdges_adj, figEightA_adj]
  revert i j; decide

private lemma figEightBGraph_eq : figEightBGraph = figEightB := by
  ext i j
  rw [graphOfEdges_adj, figEightB_adj]
  revert i j; decide

private lemma figEightCGraph_eq : figEightCGraph = figEightC := by
  ext i j
  rw [graphOfEdges_adj, figEightC_adj]
  revert i j; decide

/-- Bitmasks of the three 8-vertex catalog obstructions (`figEightA`–`figEightC`). -/
@[expose] def catalog8Masks : List ℕ :=
  [graphToMask (graphOfEdges 8 [(0,1), (1,2), (2,3), (4,5), (5,6), (6,7)]),
   graphToMask (graphOfEdges 8 [(0,1), (1,2), (2,3), (4,5), (5,6), (6,7),
     (1,4), (1,5), (1,6), (1,7), (2,4), (2,5), (2,6), (2,7)]),
   graphToMask (graphOfEdges 8 [(0,1), (1,2), (2,3), (4,5), (5,6), (6,7),
     (0,4), (0,5), (0,6), (0,7), (1,4), (1,5), (1,6), (1,7),
     (2,4), (2,5), (2,6), (2,7), (3,4), (3,5), (3,6), (3,7)])]

/-- Ordered list of all 32 minimal forbidden induced subgraphs across orders 5, 6, 7, and 8 as
elements of `Σ n : ℕ, SimpleGraph (Fin n)`. -/
@[expose] def allCatalogGraphs : List (Σ n : ℕ, SimpleGraph (Fin n)) :=
  catalog5Graphs.map (fun G ↦ ⟨5, G⟩) ++ catalog6Graphs.map (fun G ↦ ⟨6, G⟩) ++
    catalog7Graphs.map (fun G ↦ ⟨7, G⟩) ++ catalog8Graphs.map (fun G ↦ ⟨8, G⟩)

/-- There are `32` graphs in the complete catalog `allCatalogGraphs`. -/
theorem allCatalogGraphs_length : allCatalogGraphs.length = 32 := by decide

/-- The three 8-vertex catalog graphs of Figure `\ref{cograph_8_3}` are pairwise non-isomorphic. -/
theorem catalog8Graphs_pairwise_not_iso :
    catalog8Graphs.Pairwise (fun G H ↦ IsEmpty (G ≃g H)) := by
  refine List.pairwise_cons.mpr ⟨fun H hH ↦ ?_, List.pairwise_cons.mpr ⟨fun H hH ↦ ?_,
    List.pairwise_singleton _ _⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with rfl | rfl
    · exact isEmpty_iso_figEightA_figEightB
    · exact isEmpty_iso_figEightA_figEightC
  · simp only [List.mem_singleton] at hH; subst hH; exact isEmpty_iso_figEightB_figEightC

private lemma pairwise_map_sigmaFinGraph {n : ℕ} {L : List (SimpleGraph (Fin n))}
    (hL : L.Pairwise (fun G H ↦ IsEmpty (G ≃g H))) :
    (L.map (fun G : SimpleGraph (Fin n) ↦ (⟨n, G⟩ : Σ m : ℕ, SimpleGraph (Fin m)))).Pairwise
      (fun A B ↦ IsEmpty (A.2 ≃g B.2)) :=
  List.pairwise_map.mpr hL

private lemma pairwise_append_of_diff_order {m n : ℕ} (hne : m ≠ n)
    {L₁ L₂ : List (Σ k : ℕ, SimpleGraph (Fin k))}
    (h1 : ∀ A ∈ L₁, A.1 = m) (h2 : ∀ B ∈ L₂, B.1 = n)
    (hp1 : L₁.Pairwise (fun A B ↦ IsEmpty (A.2 ≃g B.2)))
    (hp2 : L₂.Pairwise (fun A B ↦ IsEmpty (A.2 ≃g B.2))) :
    (L₁ ++ L₂).Pairwise (fun A B ↦ IsEmpty (A.2 ≃g B.2)) :=
  List.pairwise_append.mpr ⟨hp1, hp2, fun A hA B hB ↦ ⟨fun e ↦ by
    have hc : Nat.card (Fin A.1) = Nat.card (Fin B.1) := Nat.card_congr e.toEquiv
    simp only [Nat.card_fin] at hc
    exact hne ((h1 A hA).symm.trans (hc.trans (h2 B hB)))⟩⟩

/-- All 32 catalog graphs in `allCatalogGraphs` are pairwise non-isomorphic. -/
theorem allCatalogGraphs_pairwise_not_iso :
    allCatalogGraphs.Pairwise (fun A B ↦ IsEmpty (A.2 ≃g B.2)) := by
  let L5 := catalog5Graphs.map (fun G ↦ (⟨5, G⟩ : Σ n : ℕ, SimpleGraph (Fin n)))
  let L6 := catalog6Graphs.map (fun G ↦ (⟨6, G⟩ : Σ n : ℕ, SimpleGraph (Fin n)))
  let L7 := catalog7Graphs.map (fun G ↦ (⟨7, G⟩ : Σ n : ℕ, SimpleGraph (Fin n)))
  let L8 := catalog8Graphs.map (fun G ↦ (⟨8, G⟩ : Σ n : ℕ, SimpleGraph (Fin n)))
  have h56 : (L5 ++ L6).Pairwise (fun A B ↦ IsEmpty (A.2 ≃g B.2)) :=
    pairwise_append_of_diff_order (m := 5) (n := 6) (by decide)
      (fun A hA ↦ by rcases List.mem_map.mp hA with ⟨_, _, rfl⟩; rfl)
      (fun B hB ↦ by rcases List.mem_map.mp hB with ⟨_, _, rfl⟩; rfl)
      (pairwise_map_sigmaFinGraph catalog5Graphs_pairwise_not_iso)
      (pairwise_map_sigmaFinGraph catalog6Graphs_pairwise_not_iso)
  have h567 : ((L5 ++ L6) ++ L7).Pairwise (fun A B ↦ IsEmpty (A.2 ≃g B.2)) := by
    refine List.pairwise_append.mpr ⟨h56,
      pairwise_map_sigmaFinGraph catalog7Graphs_pairwise_not_iso, fun A hA B hB ↦ ⟨fun e ↦ ?_⟩⟩
    have hc : Nat.card (Fin A.1) = Nat.card (Fin B.1) := Nat.card_congr e.toEquiv
    simp only [Nat.card_fin] at hc
    rcases List.mem_map.mp hB with ⟨_, _, rfl⟩
    rcases List.mem_append.mp hA with hA5 | hA6
    · rcases List.mem_map.mp hA5 with ⟨_, _, rfl⟩; simp at hc
    · rcases List.mem_map.mp hA6 with ⟨_, _, rfl⟩; simp at hc
  refine List.pairwise_append.mpr ⟨h567,
    pairwise_map_sigmaFinGraph catalog8Graphs_pairwise_not_iso, fun A hA B hB ↦ ⟨fun e ↦ ?_⟩⟩
  have hc : Nat.card (Fin A.1) = Nat.card (Fin B.1) := Nat.card_congr e.toEquiv
  simp only [Nat.card_fin] at hc
  rcases List.mem_map.mp hB with ⟨_, _, rfl⟩
  rcases List.mem_append.mp hA with hA56 | hA7
  · rcases List.mem_append.mp hA56 with hA5 | hA6
    · rcases List.mem_map.mp hA5 with ⟨_, _, rfl⟩; simp at hc
    · rcases List.mem_map.mp hA6 with ⟨_, _, rfl⟩; simp at hc
  · rcases List.mem_map.mp hA7 with ⟨_, _, rfl⟩; simp at hc

/-- A graph satisfies `IsCatalogGraph` iff it is isomorphic to an entry of `allCatalogGraphs`. -/
theorem isCatalogGraph_iff_exists_mem_allCatalogGraphs {V : Type} (G : SimpleGraph V) :
    IsCatalogGraph G ↔ ∃ A ∈ allCatalogGraphs, Nonempty (G ≃g A.2) := by
  have hall : allCatalogGraphs =
      [⟨5, figFive1⟩, ⟨5, figFive2⟩, ⟨6, figSix1⟩, ⟨6, figSix2⟩, ⟨6, figSix3⟩, ⟨6, figSix4⟩,
       ⟨6, figSix5⟩, ⟨6, figSix6⟩, ⟨6, figSix7⟩, ⟨6, figSix8⟩, ⟨6, figSix9⟩, ⟨6, figSix10⟩,
       ⟨6, figSix11⟩, ⟨6, figSix12⟩, ⟨6, figSix13⟩, ⟨6, figSix14⟩, ⟨6, figSix15⟩,
       ⟨6, figSix16⟩, ⟨6, figSix17⟩, ⟨6, figSix18⟩, ⟨7, figSeven1⟩, ⟨7, figSeven2⟩,
       ⟨7, figSeven3⟩, ⟨7, figSeven4⟩, ⟨7, figSeven5⟩, ⟨7, figSeven6⟩, ⟨7, figSeven7⟩,
       ⟨7, figSeven8⟩, ⟨7, figSeven9⟩, ⟨8, figEightA⟩, ⟨8, figEightB⟩, ⟨8, figEightC⟩] := rfl
  rw [hall]
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    isCatalogGraph_def]

/-- Every graph in `allCatalogGraphs` is a minimal forbidden induced subgraph for
`EdgeApexClass CographClass`. -/
theorem allCatalogGraphs_isForbiddenInducedSubgraph :
    ∀ A ∈ allCatalogGraphs, IsForbiddenInducedSubgraph (EdgeApexClass CographClass) A.2 := by
  intro A hA
  exact IsCatalogGraph.isForbiddenInducedSubgraph
    ((isCatalogGraph_iff_exists_mem_allCatalogGraphs A.2).mpr ⟨A, hA, ⟨Iso.refl⟩⟩)

end FullCatalog

/-! ### 3. Main Theorem (`\ref{cograph_extension}`) and Exact Characterizations -/

section MainTheorems

/-- **Theorem `\ref{cograph_extension}`** (forward classification): every minimal forbidden induced
subgraph `G` for the class of edge-apex cographs satisfies `5 ≤ |V(G)| ≤ 8` and is isomorphic to
one of the 32 catalog graphs in Figures `\ref{cograph_5}`–`\ref{cograph_8_3}`. -/
theorem natCard_and_isCatalogGraph_of_isForbiddenInducedSubgraph {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G) :
    (5 ≤ Nat.card V ∧ Nat.card V ≤ 8) ∧ IsCatalogGraph G := by
  have hbnd := natCard_mem_Icc_five_eight_of_isForbiddenInducedSubgraph_edgeApexCograph hG
  refine ⟨hbnd, ?_⟩
  rcases hbnd with ⟨h5, h8⟩
  have hcases : Nat.card V = 5 ∨ Nat.card V = 6 ∨ Nat.card V = 7 ∨ Nat.card V = 8 := by omega
  rcases hcases with h | h | h | h
  · exact Or.inl (isCatalog5Graph_of_isForbiddenInducedSubgraph hG h)
  · exact Or.inl (isCatalog6Graph_of_isForbiddenInducedSubgraph hG h)
  · exact Or.inl (isCatalog7Graph_of_isForbiddenInducedSubgraph hG h)
  · exact Or.inr (isCatalog8Graph_of_isForbiddenInducedSubgraph hG h)

/-- Exact classification of minimal forbidden induced subgraphs for edge-apex cographs: `G` is a
minimal forbidden induced subgraph for `EdgeApexClass CographClass` if and only if `G` satisfies
`IsCatalogGraph`. -/
theorem isForbiddenInducedSubgraph_edgeApexCograph_iff {V : Type} (G : SimpleGraph V) :
    IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G ↔ IsCatalogGraph G :=
  ⟨fun hG ↦ (natCard_and_isCatalogGraph_of_isForbiddenInducedSubgraph hG).2,
    IsCatalogGraph.isForbiddenInducedSubgraph⟩

/-- Forbidden induced subgraph characterization of edge-apex cographs via `allCatalogGraphs`:
a finite graph `G` is an edge-apex cograph iff it is induced-`A`-free for all 32 catalog graphs
`A ∈ allCatalogGraphs`. -/
theorem isEdgeApexCograph_iff_forall_mem_allCatalogGraphs_isInducedSubgraphFree
    {V : Type} [Finite V] (G : SimpleGraph V) :
    IsEdgeApexCograph G ↔ ∀ A ∈ allCatalogGraphs, G.IsInducedSubgraphFree A.2 := by
  rw [← edgeApexClass_cographClass_iff G,
    mem_iff_forall_isForbiddenInducedSubgraph_free
      isHereditaryGraphClass_edgeApexClass_cographClass G]
  refine ⟨fun h A hA ↦ h A.2 (allCatalogGraphs_isForbiddenInducedSubgraph A hA),
    fun h W _ H hH hcont ↦ ?_⟩
  obtain ⟨A, hA, ⟨e⟩⟩ :=
    (isCatalogGraph_iff_exists_mem_allCatalogGraphs H).mp
      ((isForbiddenInducedSubgraph_edgeApexCograph_iff H).mp hH)
  obtain ⟨f⟩ := hcont
  exact h A hA ⟨f.comp e.symm.toEmbedding⟩

/-- Forbidden induced subgraph characterization of edge-apex cographs via `IsCatalogGraph`:
a finite graph `G` is an edge-apex cograph iff it contains no induced copy of any graph in the
32-graph catalog of Figures `\ref{cograph_5}`–`\ref{cograph_8_3}`. -/
theorem isEdgeApexCograph_iff_forall_isCatalogGraph_isInducedSubgraphFree
    {V : Type} [Finite V] (G : SimpleGraph V) :
    IsEdgeApexCograph G ↔ ∀ ⦃W : Type⦄ (H : SimpleGraph W), IsCatalogGraph H →
      G.IsInducedSubgraphFree H := by
  rw [← edgeApexClass_cographClass_iff G,
    mem_iff_forall_isForbiddenInducedSubgraph_free
      isHereditaryGraphClass_edgeApexClass_cographClass G]
  refine ⟨fun h W H hH ↦ ?_, fun h W _ H hH ↦
    h H ((isForbiddenInducedSubgraph_edgeApexCograph_iff H).mp hH)⟩
  have _ : Finite W :=
    finite_of_isForbiddenInducedSubgraph_edgeApexCograph hH.isForbiddenInducedSubgraph
  exact h H hH.isForbiddenInducedSubgraph

/-- The set of isomorphism classes of minimal forbidden induced subgraphs for
`EdgeApexClass CographClass` is precisely the range of `allCatalogGraphs` in `FinGraphIso`. -/
theorem forbiddenInducedIsoClasses_edgeApexCograph_eq :
    forbiddenInducedIsoClasses (EdgeApexClass CographClass) =
      Set.range (fun i : Fin allCatalogGraphs.length ↦
        FinGraphIso.mk allCatalogGraphs[i]) := by
  ext C
  simp only [mem_forbiddenInducedIsoClasses_iff, Set.mem_range]
  refine ⟨fun ⟨B, hB, hforb⟩ ↦ ?_, fun ⟨i, hi⟩ ↦
    ⟨allCatalogGraphs[i], hi, allCatalogGraphs_isForbiddenInducedSubgraph _ (List.getElem_mem _)⟩⟩
  obtain ⟨A, hA, ⟨e⟩⟩ :=
    (isCatalogGraph_iff_exists_mem_allCatalogGraphs B.2).mp
      ((isForbiddenInducedSubgraph_edgeApexCograph_iff B.2).mp hforb)
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hA
  exact ⟨⟨i, hi⟩, hB ▸ mk_eq_mk_finGraphIso_iff.mpr ⟨e.symm⟩⟩

/-- There are exactly `32` pairwise non-isomorphic minimal forbidden induced subgraphs for the
class of edge-apex cographs. -/
theorem ncard_forbiddenInducedIsoClasses_edgeApexCograph :
    (forbiddenInducedIsoClasses (EdgeApexClass CographClass)).ncard = 32 := by
  rw [forbiddenInducedIsoClasses_edgeApexCograph_eq]
  have hinj : Function.Injective (fun i : Fin allCatalogGraphs.length ↦
      FinGraphIso.mk allCatalogGraphs[i]) := by
    intro i j hij
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · rcases mk_eq_mk_finGraphIso_iff.mp hij with ⟨e⟩
      exact False.elim ((List.pairwise_iff_getElem.mp
        allCatalogGraphs_pairwise_not_iso i.1 j.1 i.2 j.2 hlt).false e)
    · exact Fin.ext heq
    · rcases mk_eq_mk_finGraphIso_iff.mp hij.symm with ⟨e⟩
      exact False.elim ((List.pairwise_iff_getElem.mp
        allCatalogGraphs_pairwise_not_iso j.1 i.1 j.2 i.2 hgt).false e)
  rw [Set.ncard_range_of_injective hinj, Nat.card_fin, allCatalogGraphs_length]

end MainTheorems

/-! ### 4. Algorithm 1 (`n = 8`), Explicit Named Graphs, and Witnesses -/

section Witnesses

/-- Algorithm 1 confirms all three 8-vertex catalog obstructions. -/
theorem findEdgeApexCographObstructions_eight_eq :
    findEdgeApexCographObstructions 8 catalog8Masks = catalog8Masks := by
  have hfilt : findEdgeApexCographObstructions 8 catalog8Masks =
      catalog8Masks.filter (isAlgOneObstructionMask 8) := rfl
  have hspec := findEdgeApexCographObstructions_spec 8 catalog8Masks
  rw [hfilt] at hspec ⊢
  rw [List.filter_eq_self]
  intro m hm
  have hforb : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) (maskToGraph 8 m) := by
    simp only [catalog8Masks, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · change IsForbiddenInducedSubgraph (EdgeApexClass CographClass)
        (maskToGraph 8 (graphToMask figEightAGraph))
      rw [maskToGraph_graphToMask, figEightAGraph_eq]
      exact isForbiddenInducedSubgraph_figEightA
    · change IsForbiddenInducedSubgraph (EdgeApexClass CographClass)
        (maskToGraph 8 (graphToMask figEightBGraph))
      rw [maskToGraph_graphToMask, figEightBGraph_eq]
      exact isForbiddenInducedSubgraph_figEightB
    · change IsForbiddenInducedSubgraph (EdgeApexClass CographClass)
        (maskToGraph 8 (graphToMask figEightCGraph))
      rw [maskToGraph_graphToMask, figEightCGraph_eq]
      exact isForbiddenInducedSubgraph_figEightC
  exact (List.mem_filter.mp ((hspec m).mpr ⟨hm, hforb⟩)).2

/-- The second 5-vertex catalog graph `figFive2` (Figure `\ref{cograph_5}`) is isomorphic to
`c5PlusEdgeGraph` ($C_5 + e$). -/
theorem figFive2_iso_c5PlusEdgeGraph : Nonempty (figFive2 ≃g c5PlusEdgeGraph) :=
  ⟨⟨Equiv.refl (Fin 5), fun {u v} ↦ by revert u v; decide⟩⟩

/-- The fifth 6-vertex catalog graph `figSix5` (Figure `\ref{cograph_6}`, row 2 col 1) is
isomorphic to `k3CoronaK2Graph` ($K_3 \circ K_2$). -/
theorem figSix5_iso_k3CoronaK2Graph : Nonempty (figSix5 ≃g k3CoronaK2Graph) := by
  let f : Fin 6 → Fin 6 := ![3, 0, 1, 4, 2, 5]
  let g : Fin 6 → Fin 6 := ![1, 2, 4, 0, 3, 5]
  refine ⟨⟨⟨f, g, fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩,
    fun {u v} ↦ ?_⟩⟩
  revert u v; decide

/-- Non-vacuity witness: `pathGraph 4` is an edge-apex cograph (though not a cograph). -/
theorem isEdgeApexCograph_pathGraph_four :
    IsEdgeApexCograph (pathGraph 4) ∧ ¬ (pathGraph 4).IsCograph :=
  ⟨by decide, not_isCograph_pathGraph_four⟩

/-- Witness for `figEightA`: disconnected `figEightA` and complement-disconnected `figEightC` are
both minimal forbidden induced subgraphs for edge-apex cographs. -/
theorem disconnected_eight_vertex_witnesses :
    (¬ figEightA.Connected ∧
      IsForbiddenInducedSubgraph (EdgeApexClass CographClass) figEightA) ∧
    (¬ figEightCᶜ.Connected ∧
      IsForbiddenInducedSubgraph (EdgeApexClass CographClass) figEightC) := by
  refine ⟨⟨fun h ↦ ?_, isForbiddenInducedSubgraph_figEightA⟩,
    ⟨fun h ↦ ?_, isForbiddenInducedSubgraph_figEightC⟩⟩
  · obtain ⟨w⟩ := h 0 4
    have hcomp : ∀ u v : Fin 8, figEightA.Adj u v → (u.1 < 4 ↔ v.1 < 4) := fun u v huv ↦ by
      rw [figEightA_adj] at huv; omega
    have hreach : ∀ {u v : Fin 8}, figEightA.Walk u v → (u.1 < 4 ↔ v.1 < 4) := fun p ↦ by
      induction p with
      | nil => exact Iff.rfl
      | cons huv _ ih => exact (hcomp _ _ huv).trans ih
    have := (hreach w).mp (by decide)
    omega
  · obtain ⟨w⟩ := h 0 4
    have hcomp : ∀ u v : Fin 8, figEightCᶜ.Adj u v → (u.1 < 4 ↔ v.1 < 4) := fun u v huv ↦ by
      rw [compl_adj, figEightC_adj] at huv; omega
    have hreach : ∀ {u v : Fin 8}, figEightCᶜ.Walk u v → (u.1 < 4 ↔ v.1 < 4) := fun p ↦ by
      induction p with
      | nil => exact Iff.rfl
      | cons huv _ ih => exact (hcomp _ _ huv).trans ih
    have := (hreach w).mp (by decide)
    omega

end Witnesses

end Papers.arxiv_2403_09456
