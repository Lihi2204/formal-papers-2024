module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saman Bazargani, Therese Biedl, Prosenjit
   Bose, Anil Maheshwari, Babak Miraftab, "The basis number of 1-planar graphs",
   arXiv:2412.18595, https://arxiv.org/abs/2412.18595. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.18595/README.md.
-/

public import PaperLib.Combinatorics.Graph.Tree
public import Papers.arxiv_2412_18595.BlockDecomposition
public import Papers.arxiv_2412_18595.LocallyMaximalRedraw
public import Papers.arxiv_2412_18595.MacLanePlanarity
public import Papers.arxiv_2412_18595.Operations

/-!
# Connected-Skeleton 4-Bases, Locally Maximal / Poppy 1-Planar Graphs, and Auxiliary 3-Tree Bounds

This module formalizes Section 4.1 (`Proposition 4.4`, `Theorem 4.5`, `Definition 4.6`, and
`Proposition 4.7`) of `arXiv:2412.18595v1` (*The basis number of 1-planar graphs*) under standard
Lean axioms:

* **Proposition 4.4 (`\label{connected_skeleton}`, `ml1p.tex` L847–859)**:
  - `IsOnePlaneDrawing.basisNumber_le_four_of_connected_skeleton` and
    `IsOnePlaneDrawing.exists_four_basis_of_connected_skeleton`: any finite $1$-plane drawing whose
    skeleton `skeleton G ν γ` is connected satisfies `basisNumber G ≤ 4`.
* **Theorem 4.5 (`\label{thm:localmaxB4}`, `ml1p.tex` L861–872)**:
  - Without connectivity assumptions on `G` (reducing to connected components via
    `basisNumber_eq_sup_connectedComponent`):
    `IsPoppyOnePlaneDrawing.basisNumber_le_four`, `IsPoppyOnePlanar.basisNumber_le_four`,
    `IsLocallyMaximalOnePlaneDrawing.basisNumber_le_four`, and
    `IsLocallyMaximalOnePlanar.basisNumber_le_four` (together with full-crossing and optimal
    $1$-planar corollaries `IsFullCrossingOnePlaneDrawing.basisNumber_le_four`,
    `IsFullCrossingOnePlanar.basisNumber_le_four`, and `IsOptimalOnePlanar.basisNumber_le_four`).
* **Definition 4.6 & Proposition 4.7 (`\label{def:Q}`, `\label{firstmain}`, `\label{lem:3tree}`,
  `ml1p.tex` L891–959)**:
  - `skeletonComponentPair`, `SkeletonAuxEdge`, `skeletonAuxCorrespondingEdge`,
    `skeletonAuxCorrespondingEdge_injective`, `skeletonAuxGraph`, and
    `exists_parallel_twin_skeletonAuxEdge`.
  - `IsOnePlaneDrawing.basisNumber_le_eight_of_three_disjoint_spanning_trees` and
    `IsOnePlaneDrawing.exists_eight_basis_of_three_disjoint_spanning_trees`: if the auxiliary
    multigraph `skeletonAuxGraph G ν γ` contains three edge-disjoint spanning trees, then
    `basisNumber G ≤ 8` (`G` admits an `8`-basis).

## Source correspondence

Source file: `ml1p.tex` (`arXiv:2412.18595v1`, Section 4.1
L847–959).
-/

public section

open Complex Function Set SimpleGraph Topology
open scoped Graph Sym2 unitInterval

namespace Papers.arxiv_2412_18595

/-! ### 1. Proposition 4.4: Connected Skeletons Yield Basis Number at Most `4` -/

section ConnectedSkeletonBound

variable {V : Type*}

/-- Connected-skeleton upper bound: if `(G, ν, γ)` is a finite `1`-plane drawing whose skeleton
`skeleton G ν γ` is connected, then `basisNumber G ≤ 4`. -/
theorem IsOnePlaneDrawing.basisNumber_le_four_of_connected_skeleton [Finite V]
    {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : IsOnePlaneDrawing G ν γ) (hsk : (skeleton G ν γ).Connected) :
    basisNumber G ≤ 4 := by
  obtain ⟨G₁, G₂, _, _, hsup, hinf, hP₁, hP₂⟩ := hD.exists_planar_decomposition
  have hb₁ : basisNumber G₁ ≤ 2 :=
    (isTopologicallyPlanar_iff_basisNumber_le_two G₁).mp
      (SimpleGraph.isTopologicallyPlanar_iff.mpr ⟨ν, _, hP₁⟩)
  have hb₂ : basisNumber G₂ ≤ 2 :=
    (isTopologicallyPlanar_iff_basisNumber_le_two G₂).mp
      (SimpleGraph.isTopologicallyPlanar_iff.mpr ⟨ν, _, hP₂⟩)
  have hconn : (G₁ ⊓ G₂).Connected := hinf.symm ▸ hsk
  have hadd := basisNumber_le_add_of_sup_eq_of_inf_connected hsup hconn
  omega

/-- Every finite `1`-plane drawing with a connected skeleton admits a `4`-basis. -/
theorem IsOnePlaneDrawing.exists_four_basis_of_connected_skeleton [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : IsOnePlaneDrawing G ν γ) (hsk : (skeleton G ν γ).Connected) :
    ∃ B : Finset G.cycleSpace, IsKBasis G 4 B :=
  basisNumber_le_iff_exists_isKBasis.mp (hD.basisNumber_le_four_of_connected_skeleton hsk)

end ConnectedSkeletonBound

/-! ### 2. Theorem 4.5: Basis Number at Most `4` for Locally Maximal and Poppy $1$-Planar Graphs -/

section LocallyMaximalAndPoppyBounds

variable {V : Type*}

private lemma connected_induce_connectedComponent (G : SimpleGraph V)
    (K : G.ConnectedComponent) : (G.induce K.supp).Connected := by
  classical
  induction K using SimpleGraph.ConnectedComponent.ind with | h v₀ =>
  let x₀ : (G.connectedComponentMk v₀).supp :=
    ⟨v₀, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩
  have _ : Nonempty (G.connectedComponentMk v₀).supp := ⟨x₀⟩
  refine SimpleGraph.Connected.mk fun a b ↦ ?_
  have ha : G.connectedComponentMk a.1 = G.connectedComponentMk v₀ :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp a.2
  have hb : G.connectedComponentMk b.1 = G.connectedComponentMk v₀ :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp b.2
  have hab : G.Reachable a.1 b.1 :=
    SimpleGraph.ConnectedComponent.exact (ha.trans hb.symm)
  obtain ⟨p⟩ := hab
  refine ⟨p.induce _ fun z hz ↦ (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr ?_⟩
  have haz : G.Reachable z a.1 := (p.takeUntil z hz).reachable.symm
  exact (SimpleGraph.ConnectedComponent.sound haz).trans ha

private lemma edgePairCrosses_of_induce {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {s : Set V}
    {p : Sym2 (Sym2 s)}
    (hp : (G.induce s).EdgePairCrosses (ν ∘ Subtype.val) (fun _ _ h ↦ γ h) p) :
    G.EdgePairCrosses ν γ (Sym2.map (Sym2.map Subtype.val) p) := by
  obtain ⟨a, b, c, d, hab, hcd, rfl, hne, z, hz⟩ := hp
  have hne' : s(a.1, b.1) ≠ s(c.1, d.1) := fun hEq ↦
    hne (Sym2.map.injective Subtype.val_injective (by simpa using hEq))
  exact ⟨a.1, b.1, c.1, d.1, hab, hcd, rfl, hne', z, hz⟩

private lemma induce_skeleton_le_skeleton_induce {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (s : Set V) :
    (skeleton G ν γ).induce s ≤
      skeleton (G.induce s) (ν ∘ Subtype.val) (fun _ _ h ↦ γ h) := by
  intro a b hab
  refine ⟨hab.1, fun ⟨e', hp⟩ ↦ hab.2 ?_⟩
  exact ⟨Sym2.map Subtype.val e', edgePairCrosses_of_induce hp⟩

/-- Inducing a locally maximal $1$-plane drawing on any vertex subset `s : Set V` preserves local
maximality. -/
theorem IsLocallyMaximalOnePlaneDrawing.induce {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hLM : IsLocallyMaximalOnePlaneDrawing G ν γ) (s : Set V) :
    IsLocallyMaximalOnePlaneDrawing (G.induce s) (ν ∘ Subtype.val) (fun _ _ h ↦ γ h) :=
  ⟨hLM.1.induce s, fun _ _ _ _ huv hwy hp ↦ hLM.2 huv hwy (edgePairCrosses_of_induce hp)⟩

/-- Every induced subgraph of a locally maximal $1$-planar graph is locally maximal $1$-planar. -/
theorem IsLocallyMaximalOnePlanar.induce {G : SimpleGraph V}
    (hLM : IsLocallyMaximalOnePlanar G) (s : Set V) :
    IsLocallyMaximalOnePlanar (G.induce s) := by
  obtain ⟨ν, γ, hD⟩ := hLM
  exact ⟨ν ∘ Subtype.val, fun _ _ h ↦ γ h, hD.induce s⟩

/-- In any poppy $1$-plane drawing `(G, ν, γ)` (connected or disconnected), reachability in
`skeleton G ν γ` coincides with reachability in `G`. -/
theorem IsPoppyOnePlaneDrawing.reachable_skeleton_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hPop : IsPoppyOnePlaneDrawing G ν γ) {u v : V} :
    (skeleton G ν γ).Reachable u v ↔ G.Reachable u v := by
  refine ⟨fun h ↦ h.mono skeleton_le, fun h ↦ ?_⟩
  obtain ⟨hD, hP⟩ := hPop
  have hstep : ∀ ⦃a b : V⦄, G.Adj a b → (skeleton G ν γ).Reachable a b := by
    intro a b hab
    by_cases hc : IsCrossedEdge G ν γ s(a, b)
    · obtain ⟨e', hp⟩ := hc
      let x : Crossing G ν γ := ⟨s(s(a, b), e'), hp⟩
      obtain ⟨P⟩ := hP x
      have hcyc := P.isSimpleCycle_surroundingCycle
      have hmem_x : s(a, b) ∈ x.1 := Sym2.mem_mk_left _ _
      rw [P.crossing_eq, Sym2.mem_iff] at hmem_x
      have hab_C : a ∈ P.surroundingCycle ∧ b ∈ P.surroundingCycle := by
        rcases hmem_x with h' | h' <;> rcases Sym2.eq_iff.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1 ▸ P.u_mem_surroundingCycle 0, h2 ▸ P.u_mem_surroundingCycle 2⟩
        · exact ⟨h1 ▸ P.u_mem_surroundingCycle 2, h2 ▸ P.u_mem_surroundingCycle 0⟩
        · exact ⟨h1 ▸ P.u_mem_surroundingCycle 1, h2 ▸ P.u_mem_surroundingCycle 3⟩
        · exact ⟨h1 ▸ P.u_mem_surroundingCycle 3, h2 ▸ P.u_mem_surroundingCycle 1⟩
      obtain ⟨p₁, _, _, _, _, _, _, _⟩ := hcyc.split_at hab_C.1 hab_C.2 hab.ne
      exact ⟨p₁⟩
    · exact SimpleGraph.Adj.reachable ⟨hab, hc⟩
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact .rfl
  | cons hab _ ih => exact (hstep hab).trans ih

/-- Every finite poppy `1`-plane drawing `(G, ν, γ)` satisfies `basisNumber G ≤ 4`. -/
theorem IsPoppyOnePlaneDrawing.basisNumber_le_four [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hPop : IsPoppyOnePlaneDrawing G ν γ) :
    basisNumber G ≤ 4 := by
  classical
  have _ : Finite G.ConnectedComponent := Quot.finite _
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  rw [basisNumber_eq_sup_connectedComponent G]
  refine Finset.sup_le fun K _ ↦ ?_
  have hD_K : IsOnePlaneDrawing (G.induce K.supp) (ν ∘ Subtype.val) (fun _ _ h ↦ γ h) :=
    hPop.1.induce K.supp
  have hsk_ind_conn : ((skeleton G ν γ).induce K.supp).Connected := by
    induction K using SimpleGraph.ConnectedComponent.ind with | h v₀ =>
    let x₀ : (G.connectedComponentMk v₀).supp :=
      ⟨v₀, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩
    have _ : Nonempty (G.connectedComponentMk v₀).supp := ⟨x₀⟩
    refine SimpleGraph.Connected.mk fun a b ↦ ?_
    have ha : G.connectedComponentMk a.1 = G.connectedComponentMk v₀ :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp a.2
    have hb : G.connectedComponentMk b.1 = G.connectedComponentMk v₀ :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp b.2
    have hab_G : G.Reachable a.1 b.1 :=
      SimpleGraph.ConnectedComponent.exact (ha.trans hb.symm)
    obtain ⟨w⟩ := hPop.reachable_skeleton_iff.mpr hab_G
    refine ⟨w.induce _ fun z hz ↦ (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr ?_⟩
    have haz_G : G.Reachable z a.1 := ((w.takeUntil z hz).reachable.symm).mono skeleton_le
    exact (SimpleGraph.ConnectedComponent.sound haz_G).trans ha
  have hsk_K_conn :
      (skeleton (G.induce K.supp) (ν ∘ Subtype.val) (fun _ _ h ↦ γ h)).Connected :=
    hsk_ind_conn.mono (induce_skeleton_le_skeleton_induce K.supp)
  exact hD_K.basisNumber_le_four_of_connected_skeleton hsk_K_conn

/-- Every finite poppy `1`-planar graph `G` satisfies `basisNumber G ≤ 4`. -/
theorem IsPoppyOnePlanar.basisNumber_le_four [Finite V] {G : SimpleGraph V}
    (hPop : IsPoppyOnePlanar G) :
    basisNumber G ≤ 4 := by
  obtain ⟨ν, γ, hD⟩ := hPop
  exact hD.basisNumber_le_four

/-- Every finite locally maximal `1`-plane drawing `(G, ν, γ)` satisfies `basisNumber G ≤ 4`. -/
theorem IsLocallyMaximalOnePlaneDrawing.basisNumber_le_four [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hLM : IsLocallyMaximalOnePlaneDrawing G ν γ) :
    basisNumber G ≤ 4 := by
  classical
  have _ : Finite G.ConnectedComponent := Quot.finite _
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  rw [basisNumber_eq_sup_connectedComponent G]
  refine Finset.sup_le fun K _ ↦ ?_
  have hconn_K : (G.induce K.supp).Connected := connected_induce_connectedComponent G K
  have hLM_K := hLM.induce K.supp
  obtain ⟨γ', hLM', -, hsk'⟩ := hLM_K.exists_connected_skeleton hconn_K
  exact hLM'.1.basisNumber_le_four_of_connected_skeleton hsk'

/-- Every finite locally maximal `1`-planar graph `G` satisfies `basisNumber G ≤ 4`. -/
theorem IsLocallyMaximalOnePlanar.basisNumber_le_four [Finite V] {G : SimpleGraph V}
    (hLM : IsLocallyMaximalOnePlanar G) :
    basisNumber G ≤ 4 := by
  obtain ⟨ν, γ, hD⟩ := hLM
  exact hD.basisNumber_le_four

/-- Every finite full-crossing $1$-plane drawing satisfies `basisNumber G ≤ 4`. -/
theorem IsFullCrossingOnePlaneDrawing.basisNumber_le_four [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hF : IsFullCrossingOnePlaneDrawing G ν γ) :
    basisNumber G ≤ 4 :=
  hF.isPoppyOnePlaneDrawing.basisNumber_le_four

/-- Every finite full-crossing $1$-planar graph satisfies `basisNumber G ≤ 4`. -/
theorem IsFullCrossingOnePlanar.basisNumber_le_four [Finite V] {G : SimpleGraph V}
    (hF : IsFullCrossingOnePlanar G) :
    basisNumber G ≤ 4 :=
  hF.isPoppyOnePlanar.basisNumber_le_four

/-- Every finite optimal $1$-planar graph satisfies `basisNumber G ≤ 4`. -/
theorem IsOptimalOnePlanar.basisNumber_le_four [Finite V] {G : SimpleGraph V}
    (hOpt : IsOptimalOnePlanar G) :
    basisNumber G ≤ 4 :=
  hOpt.isPoppyOnePlanar.basisNumber_le_four

end LocallyMaximalAndPoppyBounds

/-! ### 3. Definition 4.6 & Proposition 4.7: Auxiliary Multigraph $Q$ and Three Spanning Trees -/

section AuxiliaryGraphAndThreeTrees

variable {V : Type*}

/-- Unordered pair of connected components of `skeleton G ν γ` containing the endpoints of an
undirected vertex pair `e : Sym2 V`. -/
def skeletonComponentPair (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (e : Sym2 V) :
    Sym2 (skeleton G ν γ).ConnectedComponent :=
  Sym2.map (skeleton G ν γ).connectedComponentMk e

/-- Definitional expansion of `skeletonComponentPair`. -/
theorem skeletonComponentPair_def (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (e : Sym2 V) :
    skeletonComponentPair G ν γ e = Sym2.map (skeleton G ν γ).connectedComponentMk e := by
  unfold skeletonComponentPair
  rfl

/-- Evaluation of `skeletonComponentPair` on an explicit vertex pair `s(u, v)`. -/
@[simp]
theorem skeletonComponentPair_mk (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (u v : V) :
    skeletonComponentPair G ν γ s(u, v) =
      s((skeleton G ν γ).connectedComponentMk u,
        (skeleton G ν γ).connectedComponentMk v) := by
  unfold skeletonComponentPair
  rfl

/-- Edge type of the auxiliary multigraph `skeletonAuxGraph G ν γ`: pairs `(x, e)` where
`x : Crossing G ν γ` is a crossing whose two crossed edges connect the same unordered pair of
connected components of `skeleton G ν γ`, and `e ∈ x.1` is one of the two crossed edges of `x`. -/
abbrev SkeletonAuxEdge (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Type _ :=
  {q : Crossing G ν γ × Sym2 V //
    q.2 ∈ q.1.1 ∧
      ∀ e₁ ∈ q.1.1, ∀ e₂ ∈ q.1.1,
        skeletonComponentPair G ν γ e₁ = skeletonComponentPair G ν γ e₂}

/-- Finiteness of `SkeletonAuxEdge G ν γ` when `V` is finite. -/
instance instFiniteSkeletonAuxEdge [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} :
    Finite (SkeletonAuxEdge G ν γ) := by
  have _ : Finite (Sym2 V) := Quot.finite _
  exact Subtype.finite

/-- The crossed edge in `G.edgeSet` corresponding to an auxiliary edge
`q : SkeletonAuxEdge G ν γ`. -/
def skeletonAuxCorrespondingEdge {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (q : SkeletonAuxEdge G ν γ) : G.edgeSet :=
  ⟨q.1.2, by
    obtain ⟨e', hx⟩ := Sym2.mem_iff_exists.mp q.2.1
    exact IsCrossedEdge.mem_edgeSet ⟨e', hx ▸ q.1.1.2⟩⟩

/-- Underlying undirected edge of `skeletonAuxCorrespondingEdge q`. -/
@[simp]
theorem coe_skeletonAuxCorrespondingEdge {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (q : SkeletonAuxEdge G ν γ) :
    (skeletonAuxCorrespondingEdge q : Sym2 V) = q.1.2 := by
  unfold skeletonAuxCorrespondingEdge
  rfl

/-- In a $1$-plane drawing, distinct auxiliary edges correspond to distinct crossed edges of `G`
(since each edge of `G` participates in at most one crossing). -/
theorem skeletonAuxCorrespondingEdge_injective {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : IsOnePlaneDrawing G ν γ) :
    Injective (skeletonAuxCorrespondingEdge (G := G) (ν := ν) (γ := γ)) := by
  intro q₁ q₂ hEq
  have he : q₁.1.2 = q₂.1.2 := by
    simpa only [Subtype.ext_iff, coe_skeletonAuxCorrespondingEdge] using hEq
  have hx : q₁.1.1 = q₂.1.1 := crossing_eq_of_mem hD q₁.2.1 (he ▸ q₂.2.1)
  exact Subtype.ext (Prod.ext hx he)

/-- Auxiliary multigraph of `(G, ν, γ)`: vertices are the connected components of `skeleton G ν γ`,
and each crossing `x = {e, f}` whose two crossed edges connect the same unordered pair of skeleton
components `(X, Y)` contributes a double-edge between `X` and `Y` corresponding to `e` and `f`. -/
def skeletonAuxGraph (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    Graph (skeleton G ν γ).ConnectedComponent (SkeletonAuxEdge G ν γ) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink q X Y := skeletonComponentPair G ν γ q.1.2 = s(X, Y)
  isLink_symm _ _ := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 :=
    (Sym2.eq_iff.mp (h1.symm.trans h2)).imp And.left And.left
  edge_mem_iff_exists_isLink q := by
    refine ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
    obtain ⟨X, Y, hXY⟩ : ∃ X Y : (skeleton G ν γ).ConnectedComponent,
        skeletonComponentPair G ν γ q.1.2 = s(X, Y) := by
      induction skeletonComponentPair G ν γ q.1.2 using Sym2.ind with | _ X Y =>
      exact ⟨X, Y, rfl⟩
    exact ⟨X, Y, hXY⟩
  left_mem_of_isLink _ _ _ _ := trivial

/-- Vertex set of `skeletonAuxGraph G ν γ`. -/
@[simp]
theorem vertexSet_skeletonAuxGraph (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    V(skeletonAuxGraph G ν γ) = Set.univ := by
  unfold skeletonAuxGraph
  rfl

/-- Edge set of `skeletonAuxGraph G ν γ`. -/
@[simp]
theorem edgeSet_skeletonAuxGraph (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    E(skeletonAuxGraph G ν γ) = Set.univ := by
  unfold skeletonAuxGraph
  rfl

/-- Link incidence predicate of `skeletonAuxGraph G ν γ`. -/
@[simp]
theorem skeletonAuxGraph_isLink (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v))
    (q : SkeletonAuxEdge G ν γ) (X Y : (skeleton G ν γ).ConnectedComponent) :
    (skeletonAuxGraph G ν γ).IsLink q X Y ↔
      skeletonComponentPair G ν γ q.1.2 = s(X, Y) := by
  unfold skeletonAuxGraph
  rfl

/-- Every edge `q` of `skeletonAuxGraph G ν γ` has a distinct parallel twin edge `q'` from the same
crossing `q.1.1` linking the exact same pair of skeleton components, with
`q.1.1.1 = s(q.1.2, q'.1.2)`. -/
theorem exists_parallel_twin_skeletonAuxEdge {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (q : SkeletonAuxEdge G ν γ) :
    ∃ q' : SkeletonAuxEdge G ν γ,
      q' ≠ q ∧ q'.1.1 = q.1.1 ∧ q.1.1.1 = s(q.1.2, q'.1.2) ∧
        ∀ X Y : (skeleton G ν γ).ConnectedComponent,
          (skeletonAuxGraph G ν γ).IsLink q' X Y ↔
            (skeletonAuxGraph G ν γ).IsLink q X Y := by
  obtain ⟨u, v, u', v', _, _, hx_eq, hne_e, _⟩ := q.1.1.2
  have hmem : q.1.2 ∈ s(s(u, v), s(u', v')) := hx_eq ▸ q.2.1
  rcases Sym2.mem_iff.mp hmem with h1 | h2
  · let q' : SkeletonAuxEdge G ν γ :=
      ⟨(q.1.1, s(u', v')), hx_eq ▸ Sym2.mem_mk_right _ _, q.2.2⟩
    refine ⟨q', fun hEq ↦ hne_e ((congrArg (fun r : SkeletonAuxEdge G ν γ ↦ r.1.2) hEq).trans
        h1).symm, rfl, by rw [hx_eq, h1], fun X Y ↦ ?_⟩
    simp only [skeletonAuxGraph_isLink]
    rw [q.2.2 q'.1.2 q'.2.1 q.1.2 q.2.1]
  · let q' : SkeletonAuxEdge G ν γ :=
      ⟨(q.1.1, s(u, v)), hx_eq ▸ Sym2.mem_mk_left _ _, q.2.2⟩
    refine ⟨q', fun hEq ↦ hne_e ((congrArg (fun r : SkeletonAuxEdge G ν γ ↦ r.1.2) hEq).trans h2),
      rfl, by rw [hx_eq, h2, Sym2.eq_swap], fun X Y ↦ ?_⟩
    simp only [skeletonAuxGraph_isLink]
    rw [q.2.2 q'.1.2 q'.2.1 q.1.2 q.2.1]

private def auxCorrespondingEdgeSet {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (F : Set (SkeletonAuxEdge G ν γ)) : Set (Sym2 V) :=
  (fun q : SkeletonAuxEdge G ν γ ↦ q.1.2) '' F

private lemma notMem_auxCorrespondingEdgeSet_of_uncrossed {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {F : Set (SkeletonAuxEdge G ν γ)} {e : Sym2 V} (hnc : ¬ IsCrossedEdge G ν γ e) :
    e ∉ auxCorrespondingEdgeSet F := by
  rintro ⟨q, _, rfl⟩
  obtain ⟨e', hx⟩ := Sym2.mem_iff_exists.mp q.2.1
  exact hnc ⟨e', hx ▸ q.1.1.2⟩

private lemma connected_of_skeleton_le_of_isSpanningTree {G H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hsk_le : skeleton G ν γ ≤ H)
    {T : Graph (skeleton G ν γ).ConnectedComponent (SkeletonAuxEdge G ν γ)}
    (hT : T.IsSpanningTree (skeletonAuxGraph G ν γ))
    (hbridge : ∀ ⦃q : SkeletonAuxEdge G ν γ⦄
      ⦃X Y : (skeleton G ν γ).ConnectedComponent⦄,
      T.IsLink q X Y →
        ∃ a b : V, H.Adj a b ∧ skeletonComponentPair G ν γ s(a, b) = s(X, Y)) :
    H.Connected := by
  obtain ⟨X₀, _⟩ := hT.isTree.nonempty
  induction X₀ using SimpleGraph.ConnectedComponent.ind with | h v₀ =>
  have _ : Nonempty V := ⟨v₀⟩
  have hwalk : ∀ {X Y : (skeleton G ν γ).ConnectedComponent}, T.Walk X Y →
      ∀ {u v : V}, (skeleton G ν γ).connectedComponentMk u = X →
        (skeleton G ν γ).connectedComponentMk v = Y → H.Reachable u v := by
    intro X Y w
    induction w with
    | nil =>
      intro u v hu hv
      exact (SimpleGraph.ConnectedComponent.exact (hu.trans hv.symm)).mono hsk_le
    | @cons _ Z _ q hlink _ ih =>
      intro u v hu hv
      obtain ⟨a, b, hab, hpair⟩ := hbridge hlink
      rw [skeletonComponentPair_mk] at hpair
      rcases Sym2.eq_iff.mp hpair with ⟨haX, hbZ⟩ | ⟨haZ, hbX⟩
      · have hua : H.Reachable u a :=
          (SimpleGraph.ConnectedComponent.exact (hu.trans haX.symm)).mono hsk_le
        exact hua.trans (hab.reachable.trans (ih hbZ hv))
      · have hub : H.Reachable u b :=
          (SimpleGraph.ConnectedComponent.exact (hu.trans hbX.symm)).mono hsk_le
        exact hub.trans (hab.symm.reachable.trans (ih haZ hv))
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have hVT : V(T) = Set.univ := hT.vertexSet_eq.trans (vertexSet_skeletonAuxGraph G ν γ)
  have huT : (skeleton G ν γ).connectedComponentMk u ∈ V(T) := hVT ▸ trivial
  have hvT : (skeleton G ν γ).connectedComponentMk v ∈ V(T) := hVT ▸ trivial
  exact (hT.isTree.connected.reachable huT hvT).elim fun w ↦ hwalk w rfl rfl

private lemma connected_skeleton_deleteEdges_of_isSpanningTree {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : IsOnePlaneDrawing G ν γ)
    {T : Graph (skeleton G ν γ).ConnectedComponent (SkeletonAuxEdge G ν γ)}
    (hT : T.IsSpanningTree (skeletonAuxGraph G ν γ)) :
    (skeleton (G.deleteEdges (auxCorrespondingEdgeSet E(T))) ν
      (fun _ _ h ↦ γ (SimpleGraph.deleteEdges_le _ h))).Connected := by
  let E_T := auxCorrespondingEdgeSet E(T)
  let G_T := G.deleteEdges E_T
  let γ_T : ∀ ⦃u v : V⦄, G_T.Adj u v → _root_.Path (ν u) (ν v) :=
    fun _ _ h ↦ γ (SimpleGraph.deleteEdges_le _ h)
  have hinj : Injective (fun q : SkeletonAuxEdge G ν γ ↦ q.1.2) := fun q₁ q₂ h ↦
    skeletonAuxCorrespondingEdge_injective hD
      (Subtype.ext (by simpa only [coe_skeletonAuxCorrespondingEdge] using h))
  have hsk_le : skeleton G ν γ ≤ skeleton G_T ν γ_T := by
    intro a b hab
    refine ⟨SimpleGraph.deleteEdges_adj.mpr
      ⟨hab.1, notMem_auxCorrespondingEdgeSet_of_uncrossed hab.2⟩, ?_⟩
    rintro ⟨g, c, d, c', d', hcd, hc'd', hp_eq, hne, z, hz⟩
    exact hab.2 ⟨g, c, d, c', d', hcd.1, hc'd'.1, hp_eq, hne, z, hz⟩
  refine connected_of_skeleton_le_of_isSpanningTree hsk_le hT fun q X Y hlink ↦ ?_
  obtain ⟨q', hne_q, _, hx_pair, hlink_iff⟩ := exists_parallel_twin_skeletonAuxEdge q
  have hq'_notMem : q' ∉ E(T) := by
    intro hq'
    obtain ⟨X', Y', hlink'⟩ := (T.edge_mem_iff_exists_isLink q').mp hq'
    have hQ_q' : (skeletonAuxGraph G ν γ).IsLink q' X' Y' := hlink'.mono hT.le
    have hQ_q_XY' : (skeletonAuxGraph G ν γ).IsLink q X' Y' := (hlink_iff X' Y').mp hQ_q'
    have hQ_q_XY : (skeletonAuxGraph G ν γ).IsLink q X Y := hlink.mono hT.le
    have hpair_eq : s(X', Y') = s(X, Y) :=
      ((skeletonAuxGraph_isLink G ν γ q X' Y').mp hQ_q_XY').symm.trans
        ((skeletonAuxGraph_isLink G ν γ q X Y).mp hQ_q_XY)
    have hlink'_XY : T.IsLink q' X Y := by
      rcases Sym2.eq_iff.mp hpair_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hlink'
      · exact hlink'.symm
    have hSimple : T.Simple := hT.isTree.simple
    exact hne_q (hSimple.eq_of_isLink hlink'_XY hlink)
  have hf_notMem : q'.1.2 ∉ E_T := by
    rintro ⟨r, hrT, hrEq⟩
    exact hq'_notMem (hinj hrEq ▸ hrT)
  have he_mem : q.1.2 ∈ E_T := ⟨q, hlink.edge_mem, rfl⟩
  have hf_edge : q'.1.2 ∈ G.edgeSet := (skeletonAuxCorrespondingEdge q').2
  have hQ_q' : (skeletonAuxGraph G ν γ).IsLink q' X Y :=
    (hlink_iff X Y).mpr (hlink.mono hT.le)
  have hpair_q' : skeletonComponentPair G ν γ q'.1.2 = s(X, Y) :=
    (skeletonAuxGraph_isLink G ν γ q' X Y).mp hQ_q'
  obtain ⟨a, b, hq'_eq⟩ : ∃ a b : V, q'.1.2 = s(a, b) := by
    induction q'.1.2 using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩
  have hab_G : G.Adj a b := by
    rw [hq'_eq] at hf_edge
    exact hf_edge
  have hab_GT : G_T.Adj a b := SimpleGraph.deleteEdges_adj.mpr ⟨hab_G, by
    rw [← hq'_eq]; exact hf_notMem⟩
  have hnc_GT : ¬ IsCrossedEdge G_T ν γ_T s(a, b) := by
    rintro ⟨g, c, d, c', d', hcd, hc'd', hp_eq, hne_fg, z, hz⟩
    have hcross_G : G.EdgePairCrosses ν γ s(s(a, b), g) :=
      ⟨c, d, c', d', hcd.1, hc'd'.1, hp_eq, hne_fg, z, hz⟩
    let y : Crossing G ν γ := ⟨s(s(a, b), g), hcross_G⟩
    have hmem_x : s(a, b) ∈ q.1.1.1 := by
      rw [hx_pair, ← hq'_eq]
      exact Sym2.mem_mk_right _ _
    have hy_eq : y = q.1.1 := crossing_eq_of_mem hD (Sym2.mem_mk_left _ _) hmem_x
    have hq_in_y : q.1.2 ∈ s(s(a, b), g) := by
      change q.1.2 ∈ y.1
      rw [hy_eq, hx_pair]
      exact Sym2.mem_mk_left _ _
    have hg_notMem : g ∉ E_T := by
      rcases Sym2.eq_iff.mp hp_eq with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact (SimpleGraph.deleteEdges_adj.mp hc'd').2
      · exact (SimpleGraph.deleteEdges_adj.mp hcd).2
    rcases Sym2.mem_iff.mp hq_in_y with hEq | hEq
    · exact hf_notMem (by rw [hq'_eq, ← hEq]; exact he_mem)
    · exact hg_notMem (hEq ▸ he_mem)
  exact ⟨a, b, ⟨hab_GT, hnc_GT⟩, by rw [← hq'_eq]; exact hpair_q'⟩

/-- If `(G, ν, γ)` is a finite `1`-plane drawing whose auxiliary multigraph `skeletonAuxGraph G ν γ`
contains three pairwise edge-disjoint spanning trees `T₁, T₂, T₃`, then `basisNumber G ≤ 8`. -/
theorem IsOnePlaneDrawing.basisNumber_le_eight_of_three_disjoint_spanning_trees [Finite V]
    {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : IsOnePlaneDrawing G ν γ)
    {T₁ T₂ T₃ : Graph (skeleton G ν γ).ConnectedComponent (SkeletonAuxEdge G ν γ)}
    (hT₁ : T₁.IsSpanningTree (skeletonAuxGraph G ν γ))
    (hT₂ : T₂.IsSpanningTree (skeletonAuxGraph G ν γ))
    (hT₃ : T₃.IsSpanningTree (skeletonAuxGraph G ν γ))
    (h12 : Disjoint E(T₁) E(T₂))
    (h13 : Disjoint E(T₁) E(T₃))
    (h23 : Disjoint E(T₂) E(T₃)) :
    basisNumber G ≤ 8 := by
  have hinj : Injective (fun q : SkeletonAuxEdge G ν γ ↦ q.1.2) := fun q₁ q₂ h ↦
    skeletonAuxCorrespondingEdge_injective hD
      (Subtype.ext (by simpa only [coe_skeletonAuxCorrespondingEdge] using h))
  let E₁ := auxCorrespondingEdgeSet E(T₁)
  let E₂ := auxCorrespondingEdgeSet E(T₂)
  let G₁ := G.deleteEdges E₁
  let G₂ := G.deleteEdges E₂
  have hdisj12 : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun _ ⟨q₁, hq₁, hEq₁⟩ ⟨q₂, hq₂, hEq₂⟩ ↦
    Set.disjoint_left.mp h12 hq₁ (hinj (hEq₁.trans hEq₂.symm) ▸ hq₂)
  have hsup : G₁ ⊔ G₂ = G := by
    ext u v
    simp only [G₁, G₂, SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj]
    refine ⟨fun h ↦ h.elim And.left And.left, fun huv ↦ ?_⟩
    by_cases h1 : s(u, v) ∈ E₁
    · exact Or.inr ⟨huv, Set.disjoint_left.mp hdisj12 h1⟩
    · exact Or.inl ⟨huv, h1⟩
  have hsk_le_inf : skeleton G ν γ ≤ G₁ ⊓ G₂ := by
    intro a b hab
    exact ⟨SimpleGraph.deleteEdges_adj.mpr
        ⟨hab.1, notMem_auxCorrespondingEdgeSet_of_uncrossed hab.2⟩,
      SimpleGraph.deleteEdges_adj.mpr
        ⟨hab.1, notMem_auxCorrespondingEdgeSet_of_uncrossed hab.2⟩⟩
  have hinf_conn : (G₁ ⊓ G₂).Connected := by
    refine connected_of_skeleton_le_of_isSpanningTree hsk_le_inf hT₃ fun q X Y hlink ↦ ?_
    have hq3 : q ∈ E(T₃) := hlink.edge_mem
    have hnot1 : q.1.2 ∉ E₁ := by
      rintro ⟨r, hr1, hrEq⟩
      exact Set.disjoint_left.mp h13 hr1 (hinj hrEq ▸ hq3)
    have hnot2 : q.1.2 ∉ E₂ := by
      rintro ⟨r, hr2, hrEq⟩
      exact Set.disjoint_left.mp h23 hr2 (hinj hrEq ▸ hq3)
    have hpair : skeletonComponentPair G ν γ q.1.2 = s(X, Y) :=
      (skeletonAuxGraph_isLink G ν γ q X Y).mp (hlink.mono hT₃.le)
    have hedge : q.1.2 ∈ G.edgeSet := (skeletonAuxCorrespondingEdge q).2
    obtain ⟨a, b, hq_eq⟩ : ∃ a b : V, q.1.2 = s(a, b) := by
      induction q.1.2 using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩
    have hab : G.Adj a b := by
      rw [hq_eq] at hedge
      exact hedge
    exact ⟨a, b, ⟨SimpleGraph.deleteEdges_adj.mpr ⟨hab, by rw [← hq_eq]; exact hnot1⟩,
      SimpleGraph.deleteEdges_adj.mpr ⟨hab, by rw [← hq_eq]; exact hnot2⟩⟩,
      by rw [← hq_eq]; exact hpair⟩
  have hb₁ : basisNumber G₁ ≤ 4 :=
    (hD.mono (SimpleGraph.deleteEdges_le E₁)).basisNumber_le_four_of_connected_skeleton
      (connected_skeleton_deleteEdges_of_isSpanningTree hD hT₁)
  have hb₂ : basisNumber G₂ ≤ 4 :=
    (hD.mono (SimpleGraph.deleteEdges_le E₂)).basisNumber_le_four_of_connected_skeleton
      (connected_skeleton_deleteEdges_of_isSpanningTree hD hT₂)
  have hadd := basisNumber_le_add_of_sup_eq_of_inf_connected hsup hinf_conn
  omega

/-- If the auxiliary multigraph `skeletonAuxGraph G ν γ` of a finite `1`-plane drawing `(G, ν, γ)`
contains three pairwise edge-disjoint spanning trees, then `G` admits an `8`-basis. -/
theorem IsOnePlaneDrawing.exists_eight_basis_of_three_disjoint_spanning_trees [Finite V]
    [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet] {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : IsOnePlaneDrawing G ν γ)
    {T₁ T₂ T₃ : Graph (skeleton G ν γ).ConnectedComponent (SkeletonAuxEdge G ν γ)}
    (hT₁ : T₁.IsSpanningTree (skeletonAuxGraph G ν γ))
    (hT₂ : T₂.IsSpanningTree (skeletonAuxGraph G ν γ))
    (hT₃ : T₃.IsSpanningTree (skeletonAuxGraph G ν γ))
    (h12 : Disjoint E(T₁) E(T₂))
    (h13 : Disjoint E(T₁) E(T₃))
    (h23 : Disjoint E(T₂) E(T₃)) :
    ∃ B : Finset G.cycleSpace, IsKBasis G 8 B :=
  basisNumber_le_iff_exists_isKBasis.mp
    (hD.basisNumber_le_eight_of_three_disjoint_spanning_trees hT₁ hT₂ hT₃ h12 h13 h23)

end AuxiliaryGraphAndThreeTrees

end Papers.arxiv_2412_18595
