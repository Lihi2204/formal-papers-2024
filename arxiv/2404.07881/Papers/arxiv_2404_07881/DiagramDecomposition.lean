module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881v2, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07881.NonNegligibleDiagrams

/-!
# Root/Floating Decomposition and Iterated Hanging-Double-Edge Reduction

Formalizes Corollary `cor:classify-full` (`app-scalars.tex:127-134`) and the iterated
hanging-double-edge reduction of connected order-1 vector diagrams to trees
(`results-statement.tex:191-193`) of Jones and Pesenti, *"Fourier Analysis of Iterative
Algorithms"* (`arXiv:2404.07881v2`), together with the canonical definitions of forests $\calF$,
$\calF_\scalar$, trees $\calT$, $\calT_\scalar$, and single-edge-from-root trees $\calS$.
-/

public section

noncomputable section

open Finset Set
open scoped BigOperators

namespace Papers.arxiv_2404_07881

/-! ### Section 1: Root/Floating Decomposition and Corollary `cor:classify-full` -/

namespace VectorDiagram

/-- Vertex set of the connected component containing the root `0`. -/
@[expose] def rootComponentSet (α : VectorDiagram) : Finset (Fin (α.numNonRoot + 1)) :=
  compOf α.allEdges 0

theorem rootComponentSet_eq (α : VectorDiagram) :
    α.rootComponentSet = compOf α.allEdges 0 := rfl

/-- Vertex set of all floating components (not connected to `0`). -/
@[expose] def floatingVertsSet (α : VectorDiagram) : Finset (Fin (α.numNonRoot + 1)) :=
  Finset.univ \ α.rootComponentSet

theorem floatingVertsSet_eq (α : VectorDiagram) :
    α.floatingVertsSet = Finset.univ \ α.rootComponentSet := rfl

/-- Equivalence indexing the root component vertices by `Fin ((card - 1) + 1)` with root `0`. -/
@[expose] def rootCompEquiv (α : VectorDiagram) :
    { v : Fin (α.numNonRoot + 1) // v ∈ α.rootComponentSet } ≃
      Fin ((α.rootComponentSet.card - 1) + 1) := by
  have h0 : (0 : Fin (α.numNonRoot + 1)) ∈ α.rootComponentSet := mem_compOf_self α.allEdges 0
  have hpos : 0 < α.rootComponentSet.card := Finset.card_pos.mpr ⟨0, h0⟩
  have hcard : Fintype.card { v // v ∈ α.rootComponentSet } =
      (α.rootComponentSet.card - 1) + 1 := by
    rw [Fintype.card_coe]; omega
  let e₀ := Fintype.equivFinOfCardEq hcard
  exact e₀.trans (Equiv.swap (e₀ ⟨0, h0⟩) 0)

theorem rootCompEquiv_zero (α : VectorDiagram) :
    α.rootCompEquiv ⟨0, mem_compOf_self α.allEdges 0⟩ = 0 := by
  dsimp only [rootCompEquiv]; simp

/-- Equivalence indexing the floating vertices by `Fin α.floatingVertsSet.card`. -/
@[expose] def floatVertsEquiv (α : VectorDiagram) :
    { v : Fin (α.numNonRoot + 1) // v ∈ α.floatingVertsSet } ≃ Fin α.floatingVertsSet.card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe α.floatingVertsSet)

/-- The root component $\alpha_{\smallrootpic}$ of a vector diagram, viewed as a connected
vector diagram. -/
@[expose] def rootComponent (α : VectorDiagram) : VectorDiagram :=
  let mapR (v : Fin (α.numNonRoot + 1)) : Fin ((α.rootComponentSet.card - 1) + 1) :=
    if hv : v ∈ α.rootComponentSet then α.rootCompEquiv ⟨v, hv⟩ else 0
  { numNonRoot := α.rootComponentSet.card - 1
    edges1 := (edgesIn α.rootComponentSet α.edges1).map (Sym2.map mapR)
    edges2 := (edgesIn α.rootComponentSet α.edges2).map (Sym2.map mapR)
    no_isolated_nonroot := by
      intro x hx
      obtain ⟨⟨v, hvR⟩, hvx⟩ := α.rootCompEquiv.surjective x
      have hv0 : v ≠ 0 := by
        intro h0; subst h0
        exact hx (by rw [← hvx, α.rootCompEquiv_zero])
      obtain ⟨e, he, hve⟩ := α.no_isolated_nonroot v hv0
      have hS_mem : α.rootComponentSet ∈ componentsFinset α.allEdges :=
        Finset.mem_image_of_mem _ (Finset.mem_univ 0)
      have hall : ∀ y ∈ e, y ∈ α.rootComponentSet :=
        all_mem_of_mem_component (compOf_closed hS_mem) he hvR hve
      have hmapv : mapR v = x := by dsimp only [mapR]; simp only [hvR, ↓reduceDIte, hvx]
      refine ⟨e.map mapR, ?_, Sym2.mem_map.mpr ⟨v, hve, hmapv⟩⟩
      rcases Multiset.mem_add.mp he with h1 | h2
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _
          (mem_edgesIn_iff.mpr ⟨h1, hall⟩)))
      · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _
          (mem_edgesIn_iff.mpr ⟨h2, hall⟩))) }

theorem rootComponent_numNonRoot (α : VectorDiagram) :
    α.rootComponent.numNonRoot = α.rootComponentSet.card - 1 := rfl

theorem rootComponent_edges1 (α : VectorDiagram) :
    α.rootComponent.edges1 =
      (edgesIn α.rootComponentSet α.edges1).map (Sym2.map fun v ↦
        if hv : v ∈ α.rootComponentSet then α.rootCompEquiv ⟨v, hv⟩ else 0) := rfl

theorem rootComponent_edges2 (α : VectorDiagram) :
    α.rootComponent.edges2 =
      (edgesIn α.rootComponentSet α.edges2).map (Sym2.map fun v ↦
        if hv : v ∈ α.rootComponentSet then α.rootCompEquiv ⟨v, hv⟩ else 0) := rfl

/-- The floating part $\alpha_{\textnormal{float}}$ of a vector diagram, viewed as a scalar
diagram. -/
@[expose] def floatingPart (α : VectorDiagram) : ScalarDiagram :=
  { numVerts := α.floatingVertsSet.card
    edges1 :=
      if hne : α.floatingVertsSet.Nonempty then
        let mapF (v : Fin (α.numNonRoot + 1)) : Fin α.floatingVertsSet.card :=
          if hv : v ∈ α.floatingVertsSet then α.floatVertsEquiv ⟨v, hv⟩
          else α.floatVertsEquiv ⟨hne.choose, hne.choose_spec⟩
        (edgesIn α.floatingVertsSet α.edges1).map (Sym2.map mapF)
      else 0
    edges2 :=
      if hne : α.floatingVertsSet.Nonempty then
        let mapF (v : Fin (α.numNonRoot + 1)) : Fin α.floatingVertsSet.card :=
          if hv : v ∈ α.floatingVertsSet then α.floatVertsEquiv ⟨v, hv⟩
          else α.floatVertsEquiv ⟨hne.choose, hne.choose_spec⟩
        (edgesIn α.floatingVertsSet α.edges2).map (Sym2.map mapF)
      else 0
    no_isolated := by
      intro x
      obtain ⟨⟨v, hvF⟩, hvx⟩ := α.floatVertsEquiv.surjective x
      have hne : α.floatingVertsSet.Nonempty := ⟨v, hvF⟩
      have hv0 : v ≠ 0 := by
        intro h0; subst h0
        exact (Finset.mem_sdiff.mp hvF).2 (mem_compOf_self α.allEdges 0)
      obtain ⟨e, he, hve⟩ := α.no_isolated_nonroot v hv0
      have hallF : ∀ y ∈ e, y ∈ α.floatingVertsSet := by
        intro y hy
        rw [floatingVertsSet, Finset.mem_sdiff]
        refine ⟨Finset.mem_univ y, fun hyR ↦ ?_⟩
        have hS_mem : α.rootComponentSet ∈ componentsFinset α.allEdges :=
          Finset.mem_image_of_mem _ (Finset.mem_univ 0)
        have hvR : v ∈ α.rootComponentSet :=
          all_mem_of_mem_component (compOf_closed hS_mem) he hyR hy v hve
        exact (Finset.mem_sdiff.mp hvF).2 hvR
      let mapF (u : Fin (α.numNonRoot + 1)) : Fin α.floatingVertsSet.card :=
        if hu : u ∈ α.floatingVertsSet then α.floatVertsEquiv ⟨u, hu⟩
        else α.floatVertsEquiv ⟨hne.choose, hne.choose_spec⟩
      have hmapv : mapF v = x := by
        dsimp only [mapF]
        simp only [hvF, ↓reduceDIte, hvx]
      refine ⟨e.map mapF, ?_, Sym2.mem_map.mpr ⟨v, hve, hmapv⟩⟩
      rcases Multiset.mem_add.mp he with h1 | h2
      · refine Multiset.mem_add.mpr (Or.inl ?_)
        simp only [hne, ↓reduceDIte]
        exact Multiset.mem_map_of_mem _ (mem_edgesIn_iff.mpr ⟨h1, hallF⟩)
      · refine Multiset.mem_add.mpr (Or.inr ?_)
        simp only [hne, ↓reduceDIte]
        exact Multiset.mem_map_of_mem _ (mem_edgesIn_iff.mpr ⟨h2, hallF⟩) }

theorem floatingPart_numVerts (α : VectorDiagram) :
    α.floatingPart.numVerts = α.floatingVertsSet.card := rfl

theorem floatingPart_edges1 (α : VectorDiagram) :
    α.floatingPart.edges1 =
      if hne : α.floatingVertsSet.Nonempty then
        let mapF (v : Fin (α.numNonRoot + 1)) : Fin α.floatingVertsSet.card :=
          if hv : v ∈ α.floatingVertsSet then α.floatVertsEquiv ⟨v, hv⟩
          else α.floatVertsEquiv ⟨hne.choose, hne.choose_spec⟩
        (edgesIn α.floatingVertsSet α.edges1).map (Sym2.map mapF)
      else 0 := rfl

theorem floatingPart_edges2 (α : VectorDiagram) :
    α.floatingPart.edges2 =
      if hne : α.floatingVertsSet.Nonempty then
        let mapF (v : Fin (α.numNonRoot + 1)) : Fin α.floatingVertsSet.card :=
          if hv : v ∈ α.floatingVertsSet then α.floatVertsEquiv ⟨v, hv⟩
          else α.floatVertsEquiv ⟨hne.choose, hne.choose_spec⟩
        (edgesIn α.floatingVertsSet α.edges2).map (Sym2.map mapF)
      else 0 := rfl

/-- Number of floating connected components $c$ of a vector diagram. -/
@[expose] def numFloatingComponents (α : VectorDiagram) : ℕ :=
  α.floatingPart.numComponents

theorem numFloatingComponents_eq (α : VectorDiagram) :
    α.numFloatingComponents = α.floatingPart.numComponents := rfl

/-- Number $c_I$ of floating components consisting solely of vertices in $I(\alpha)$. -/
@[expose] def numFloatingIsolatedComponents (α : VectorDiagram) : ℕ :=
  α.floatingPart.numIsolatedComponents

theorem numFloatingIsolatedComponents_eq (α : VectorDiagram) :
    α.numFloatingIsolatedComponents = α.floatingPart.numIsolatedComponents := rfl

theorem rootComponent_isConnected (α : VectorDiagram) : α.rootComponent.IsConnected := by
  refine SimpleGraph.Connected.mk fun x y ↦ ?_
  have hreach0 : ∀ z : Fin ((α.rootComponentSet.card - 1) + 1),
      α.rootComponent.underlyingGraph.Reachable 0 z := by
    intro z
    obtain ⟨⟨v, hvR⟩, hvz⟩ := α.rootCompEquiv.surjective z
    have hreach : α.underlyingGraph.Reachable 0 v := mem_compOf_iff.mp hvR
    obtain ⟨p⟩ := hreach
    have hS_mem : α.rootComponentSet ∈ componentsFinset α.allEdges :=
      Finset.mem_image_of_mem _ (Finset.mem_univ 0)
    have hwalk : ∀ {a b : Fin (α.numNonRoot + 1)} (q : α.underlyingGraph.Walk a b)
        (ha : a ∈ α.rootComponentSet) (hb : b ∈ α.rootComponentSet),
        α.rootComponent.underlyingGraph.Reachable (α.rootCompEquiv ⟨a, ha⟩)
          (α.rootCompEquiv ⟨b, hb⟩) := by
      intro a b q ha hb
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hadj q ih =>
        have hb' : b ∈ α.rootComponentSet := compOf_closed hS_mem a b ha hadj
        have hadjR : α.rootComponent.underlyingGraph.Adj (α.rootCompEquiv ⟨a, ha⟩)
            (α.rootCompEquiv ⟨b, hb'⟩) := by
          refine ⟨fun hEq ↦ hadj.1 (congrArg Subtype.val (α.rootCompEquiv.injective hEq)), ?_⟩
          have hall : ∀ u ∈ s(a, b), u ∈ α.rootComponentSet := fun u hu ↦ by
            rcases Sym2.mem_iff.mp hu with rfl | rfl
            · exact ha
            · exact hb'
          let mapR (u : Fin (α.numNonRoot + 1)) : Fin (α.rootComponent.numNonRoot + 1) :=
            if hu : u ∈ α.rootComponentSet then α.rootCompEquiv ⟨u, hu⟩ else 0
          have hmk : s(a, b).map mapR =
              s(α.rootCompEquiv ⟨a, ha⟩, α.rootCompEquiv ⟨b, hb'⟩) := by
            simp only [Sym2.map_mk, mapR, ha, hb', ↓reduceDIte]
            rfl
          have hmem_map : s(a, b).map mapR ∈ α.rootComponent.allEdges := by
            rcases Multiset.mem_add.mp hadj.2 with h1 | h2
            · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _
                (mem_edgesIn_iff.mpr ⟨h1, hall⟩)))
            · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _
                (mem_edgesIn_iff.mpr ⟨h2, hall⟩)))
          exact Eq.mp (congrArg (· ∈ α.rootComponent.allEdges) hmk) hmem_map
        exact hadjR.reachable.trans (ih hb' hb)
    have h0R : (0 : Fin (α.numNonRoot + 1)) ∈ α.rootComponentSet := mem_compOf_self α.allEdges 0
    have hr := hwalk p h0R hvR
    rw [α.rootCompEquiv_zero, hvz] at hr
    exact hr
  exact (hreach0 x).symm.trans (hreach0 y)

theorem combExponent_eq_root_add_floating (α : VectorDiagram) :
    α.combExponent = α.rootComponent.combExponent + α.floatingPart.combExponent := by
  have hS_mem : α.rootComponentSet ∈ componentsFinset α.allEdges :=
    Finset.mem_image_of_mem _ (Finset.mem_univ 0)
  have h0R : (0 : Fin (α.numNonRoot + 1)) ∈ α.rootComponentSet := mem_compOf_self α.allEdges 0
  have hV_split : α.numNonRoot = (α.rootComponentSet.card - 1) + α.floatingVertsSet.card := by
    have h1 : α.rootComponentSet.card + α.floatingVertsSet.card = α.numNonRoot + 1 := by
      have hdisj : Disjoint α.rootComponentSet α.floatingVertsSet := by
        rw [floatingVertsSet]; exact disjoint_sdiff_self_right
      have hunion : α.rootComponentSet ∪ α.floatingVertsSet = Finset.univ := by
        rw [floatingVertsSet, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hpos : 1 ≤ α.rootComponentSet.card := Finset.card_pos.mpr ⟨0, h0R⟩
    omega
  have hedge_split : ∀ M : Multiset (Sym2 (Fin (α.numNonRoot + 1))), M ≤ α.allEdges →
      M.card = (edgesIn α.rootComponentSet M).card + (edgesIn α.floatingVertsSet M).card := by
    intro M hM
    have hdisj_pred : ∀ e ∈ M,
        (∀ x ∈ e, x ∈ α.rootComponentSet) ↔ ¬ (∀ x ∈ e, x ∈ α.floatingVertsSet) := by
      intro e heM
      have heE : e ∈ α.allEdges := Multiset.mem_of_le hM heM
      induction e using Sym2.ind with
      | _ a b =>
        constructor
        · intro hR hF
          exact (Finset.mem_sdiff.mp (hF a (Sym2.mem_mk_left a b))).2
            (hR a (Sym2.mem_mk_left a b))
        · intro hnF
          by_cases haR : a ∈ α.rootComponentSet
          · exact all_mem_of_mem_component (compOf_closed hS_mem) heE haR (Sym2.mem_mk_left a b)
          · exfalso; apply hnF; intro x hx
            rw [floatingVertsSet, Finset.mem_sdiff]
            refine ⟨Finset.mem_univ x, fun hxR ↦ haR ?_⟩
            exact all_mem_of_mem_component (compOf_closed hS_mem) heE hxR hx a
              (Sym2.mem_mk_left a b)
    have hM_eq : M = edgesIn α.rootComponentSet M + edgesIn α.floatingVertsSet M := by
      rw [Multiset.ext]
      intro e
      rw [Multiset.count_add]
      by_cases hR : ∀ x ∈ e, x ∈ α.rootComponentSet
      · have hnotF : ¬ (∀ x ∈ e, x ∈ α.floatingVertsSet) := by
          intro hF
          by_cases heM : e ∈ M
          · exact (hdisj_pred e heM).mp hR hF
          · induction e using Sym2.ind with
            | _ a _ =>
              exact (Finset.mem_sdiff.mp (hF a (Sym2.mem_mk_left a _))).2
                (hR a (Sym2.mem_mk_left a _))
        have hcF : (edgesIn α.floatingVertsSet M).count e = 0 :=
          Multiset.count_eq_zero.mpr (fun hm ↦ hnotF (mem_edgesIn_iff.mp hm).2)
        rw [count_edgesIn_of_mem hR, hcF, add_zero]
      · have hcR : (edgesIn α.rootComponentSet M).count e = 0 :=
          Multiset.count_eq_zero.mpr (fun hm ↦ hR (mem_edgesIn_iff.mp hm).2)
        by_cases heM : e ∈ M
        · have hF : ∀ x ∈ e, x ∈ α.floatingVertsSet := by
            by_contra hnF; exact hR ((hdisj_pred e heM).mpr hnF)
          rw [hcR, zero_add, count_edgesIn_of_mem hF]
        · have hcM : M.count e = 0 := Multiset.count_eq_zero.mpr heM
          have hcF : (edgesIn α.floatingVertsSet M).count e = 0 :=
            Multiset.count_eq_zero.mpr (fun hm ↦ heM (mem_edgesIn_iff.mp hm).1)
          rw [hcM, hcR, hcF]
    conv_lhs => rw [hM_eq]
    rw [Multiset.card_add]
  have hE1_split := hedge_split α.edges1 (Multiset.le_add_right _ _)
  have hE2_split := hedge_split α.edges2 (Multiset.le_add_left _ _)
  have hE_root : α.rootComponent.edgeWeight =
      (edgesIn α.rootComponentSet α.edges1).card +
        2 * (edgesIn α.rootComponentSet α.edges2).card := by
    simp [edgeWeight_eq, rootComponent]
  have hE_float : α.floatingPart.edgeWeight =
      (edgesIn α.floatingVertsSet α.edges1).card +
        2 * (edgesIn α.floatingVertsSet α.edges2).card := by
    dsimp only [ScalarDiagram.edgeWeight_eq, floatingPart]
    split_ifs with hne
    · simp only [Multiset.card_map]
    · have hempty : ∀ M : Multiset (Sym2 (Fin (α.numNonRoot + 1))),
          edgesIn α.floatingVertsSet M = 0 := fun M ↦ by
        rw [Multiset.eq_zero_iff_forall_notMem]
        intro e he
        obtain ⟨_, hall⟩ := mem_edgesIn_iff.mp he
        induction e using Sym2.ind with
        | _ a _ => exact hne ⟨a, hall a (Sym2.mem_mk_left a _)⟩
      rw [hempty α.edges1, hempty α.edges2]; simp
  have hI_root : α.rootComponent.isolatedSet.card =
      (α.isolatedSet ∩ α.rootComponentSet).card := by
    let mapR (u : Fin (α.numNonRoot + 1)) : Fin (α.rootComponent.numNonRoot + 1) :=
      if hu : u ∈ α.rootComponentSet then α.rootCompEquiv ⟨u, hu⟩ else 0
    have hmapR_inj : Set.InjOn mapR (α.rootComponentSet : Set _) := by
      intro a ha b hb hEq
      simp only [Finset.mem_coe] at ha hb
      dsimp only [mapR] at hEq
      simp only [ha, hb, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (α.rootCompEquiv.injective hEq)
    have hE_eq : α.rootComponent.allEdges =
        (edgesIn α.rootComponentSet α.allEdges).map (Sym2.map mapR) := by
      dsimp only [allEdges_eq, rootComponent]
      rw [edgesIn_add, Multiset.map_add]
      rfl
    have hcnt_mapR : ∀ e ∈ edgesIn α.rootComponentSet α.allEdges,
        α.rootComponent.allEdges.count (e.map mapR) = α.allEdges.count e := by
      intro e he
      have hall : ∀ u ∈ e, u ∈ α.rootComponentSet := (mem_edgesIn_iff.mp he).2
      rw [hE_eq, ← count_edgesIn_of_mem hall, Multiset.count_map]
      have hcongr : (edgesIn α.rootComponentSet α.allEdges).filter
          (fun e' ↦ e.map mapR = e'.map mapR) =
          (edgesIn α.rootComponentSet α.allEdges).filter (fun e' ↦ e = e') := by
        refine Multiset.filter_congr fun e' he' ↦ ?_
        have hall' : ∀ u ∈ e', u ∈ α.rootComponentSet := (mem_edgesIn_iff.mp he').2
        constructor
        · intro hEq
          induction e using Sym2.ind with
          | _ a b =>
            induction e' using Sym2.ind with
            | _ c d =>
              simp only [Sym2.map_mk, Sym2.eq_iff] at hEq ⊢
              rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · left
                exact ⟨hmapR_inj (hall a (Sym2.mem_mk_left a b))
                    (hall' c (Sym2.mem_mk_left c d)) h1,
                  hmapR_inj (hall b (Sym2.mem_mk_right a b))
                    (hall' d (Sym2.mem_mk_right c d)) h2⟩
              · right
                exact ⟨hmapR_inj (hall a (Sym2.mem_mk_left a b))
                    (hall' d (Sym2.mem_mk_right c d)) h1,
                  hmapR_inj (hall b (Sym2.mem_mk_right a b))
                    (hall' c (Sym2.mem_mk_left c d)) h2⟩
        · rintro rfl; rfl
      rw [hcongr, ← Multiset.countP_eq_card_filter]; rfl
    have hmap : α.rootComponent.isolatedSet =
        ((α.isolatedSet ∩ α.rootComponentSet).attach.image
          fun ⟨v, hv⟩ ↦ (α.rootCompEquiv ⟨v, (Finset.mem_inter.mp hv).2⟩ :
            Fin (α.rootComponent.numNonRoot + 1))) := by
      refine Finset.ext fun x ↦ ?_
      rw [isolatedSet_eq, Finset.mem_filter, Finset.mem_image]
      simp only [Finset.mem_univ, true_and]
      obtain ⟨⟨v, hvR⟩, rfl⟩ := α.rootCompEquiv.surjective x
      have hv0_iff : α.rootCompEquiv ⟨v, hvR⟩ ≠ 0 ↔ v ≠ 0 := by
        rw [← α.rootCompEquiv_zero]; constructor
        · intro h h0; subst h0; exact h rfl
        · intro h hEq; exact h (congrArg Subtype.val (α.rootCompEquiv.injective hEq))
      constructor
      · rintro ⟨hx0, hx_cond⟩
        refine ⟨⟨v, Finset.mem_inter.mpr ⟨?_, hvR⟩⟩, Finset.mem_attach _ _, rfl⟩
        rw [isolatedSet_eq, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hv0_iff.mp hx0, fun e he hve ↦ ?_⟩
        have hall : ∀ u ∈ e, u ∈ α.rootComponentSet :=
          all_mem_of_mem_component (compOf_closed hS_mem) he hvR hve
        have heIn : e ∈ edgesIn α.rootComponentSet α.allEdges := mem_edgesIn_iff.mpr ⟨he, hall⟩
        have he_img : e.map mapR ∈ α.rootComponent.allEdges := by
          rw [hE_eq]; exact Multiset.mem_map_of_mem _ heIn
        have hv_img : α.rootCompEquiv ⟨v, hvR⟩ ∈ e.map mapR :=
          Sym2.mem_map.mpr ⟨v, hve, by simp [mapR, hvR]⟩
        rcases hx_cond (e.map mapR) he_img hv_img with hd | hc
        · left
          induction e using Sym2.ind with
          | _ a b =>
            simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd ⊢
            exact hmapR_inj (hall a (Sym2.mem_mk_left a b))
              (hall b (Sym2.mem_mk_right a b)) hd
        · right; rwa [hcnt_mapR e heIn] at hc
      · rintro ⟨⟨u, hu⟩, _, hEq⟩
        obtain ⟨huI, huR⟩ := Finset.mem_inter.mp hu
        rw [isolatedSet_eq, Finset.mem_filter] at huI
        obtain ⟨_, hu0, hu_cond⟩ := huI
        have huv : u = v := congrArg Subtype.val (α.rootCompEquiv.injective hEq)
        subst huv
        refine ⟨hv0_iff.mpr hu0, fun e' he' hve' ↦ ?_⟩
        rw [hE_eq] at he'
        obtain ⟨e, heIn, rfl⟩ := Multiset.mem_map.mp he'
        have hall : ∀ y ∈ e, y ∈ α.rootComponentSet := (mem_edgesIn_iff.mp heIn).2
        have hue : u ∈ e := by
          obtain ⟨y, hye, hyEq⟩ := Sym2.mem_map.mp hve'
          have hyR : y ∈ α.rootComponentSet := hall y hye
          have hyu : y = u := by
            dsimp only [mapR] at hyEq; simp only [hyR, ↓reduceDIte] at hyEq
            exact congrArg Subtype.val (α.rootCompEquiv.injective hyEq)
          exact hyu ▸ hye
        rcases hu_cond e (mem_edgesIn_iff.mp heIn).1 hue with hd | hc
        · left
          induction e using Sym2.ind with
          | _ a b =>
            simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd ⊢; rw [hd]
        · right; rwa [hcnt_mapR e heIn]
    rw [hmap, Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro ⟨a, ha⟩ ⟨b, hb⟩ hEq
      exact Subtype.ext
        (congrArg (fun p : { v // v ∈ α.rootComponentSet } ↦ p.1)
          (α.rootCompEquiv.injective hEq))
  have hI_float : α.floatingPart.isolatedSet.card =
      (α.isolatedSet ∩ α.floatingVertsSet).card := by
    by_cases hne : α.floatingVertsSet.Nonempty
    · let mapF (u : Fin (α.numNonRoot + 1)) : Fin α.floatingPart.numVerts :=
        if hu : u ∈ α.floatingVertsSet then α.floatVertsEquiv ⟨u, hu⟩
        else α.floatVertsEquiv ⟨hne.choose, hne.choose_spec⟩
      have hmapF_inj : Set.InjOn mapF (α.floatingVertsSet : Set _) := by
        intro a ha b hb hEq
        simp only [Finset.mem_coe] at ha hb
        dsimp only [mapF] at hEq
        simp only [ha, hb, ↓reduceDIte] at hEq
        exact congrArg Subtype.val (α.floatVertsEquiv.injective hEq)
      have hE_float_eq : α.floatingPart.allEdges =
          (edgesIn α.floatingVertsSet α.allEdges).map (Sym2.map mapF) := by
        dsimp only [ScalarDiagram.allEdges_eq, floatingPart]
        simp only [hne, ↓reduceDIte]
        rw [allEdges_eq, edgesIn_add, Multiset.map_add]
        rfl
      have hcnt_float : ∀ e ∈ edgesIn α.floatingVertsSet α.allEdges,
          α.floatingPart.allEdges.count (e.map mapF) = α.allEdges.count e := by
        intro e he
        have hall : ∀ u ∈ e, u ∈ α.floatingVertsSet := (mem_edgesIn_iff.mp he).2
        rw [hE_float_eq, ← count_edgesIn_of_mem hall, Multiset.count_map]
        have hcongr : (edgesIn α.floatingVertsSet α.allEdges).filter
            (fun e' ↦ e.map mapF = e'.map mapF) =
            (edgesIn α.floatingVertsSet α.allEdges).filter (fun e' ↦ e = e') := by
          refine Multiset.filter_congr fun e' he' ↦ ?_
          have hall' : ∀ u ∈ e', u ∈ α.floatingVertsSet := (mem_edgesIn_iff.mp he').2
          constructor
          · intro hEq
            induction e using Sym2.ind with
            | _ a b =>
              induction e' using Sym2.ind with
              | _ c d =>
                simp only [Sym2.map_mk, Sym2.eq_iff] at hEq ⊢
                rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · left
                  exact ⟨hmapF_inj (hall a (Sym2.mem_mk_left a b))
                      (hall' c (Sym2.mem_mk_left c d)) h1,
                    hmapF_inj (hall b (Sym2.mem_mk_right a b))
                      (hall' d (Sym2.mem_mk_right c d)) h2⟩
                · right
                  exact ⟨hmapF_inj (hall a (Sym2.mem_mk_left a b))
                      (hall' d (Sym2.mem_mk_right c d)) h1,
                    hmapF_inj (hall b (Sym2.mem_mk_right a b))
                      (hall' c (Sym2.mem_mk_left c d)) h2⟩
          · rintro rfl; rfl
        rw [hcongr, ← Multiset.countP_eq_card_filter]; rfl
      have hmap : α.floatingPart.isolatedSet =
          ((α.isolatedSet ∩ α.floatingVertsSet).attach.image
            fun ⟨v, hv⟩ ↦ (α.floatVertsEquiv ⟨v, (Finset.mem_inter.mp hv).2⟩ :
              Fin α.floatingPart.numVerts)) := by
        refine Finset.ext fun x ↦ ?_
        rw [ScalarDiagram.isolatedSet_eq, Finset.mem_filter, Finset.mem_image]
        simp only [Finset.mem_univ, true_and]
        obtain ⟨⟨v, hvF⟩, rfl⟩ := α.floatVertsEquiv.surjective x
        have hv0 : v ≠ 0 := by
          intro h0; subst h0; exact (Finset.mem_sdiff.mp hvF).2 h0R
        constructor
        · intro hx_cond
          refine ⟨⟨v, Finset.mem_inter.mpr ⟨?_, hvF⟩⟩, Finset.mem_attach _ _, rfl⟩
          rw [isolatedSet_eq, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, hv0, fun e he hve ↦ ?_⟩
          have hallF : ∀ y ∈ e, y ∈ α.floatingVertsSet := by
            intro y hy
            rw [floatingVertsSet, Finset.mem_sdiff]
            refine ⟨Finset.mem_univ y, fun hyR ↦ (Finset.mem_sdiff.mp hvF).2
              (all_mem_of_mem_component (compOf_closed hS_mem) he hyR hy v hve)⟩
          have heIn : e ∈ edgesIn α.floatingVertsSet α.allEdges :=
            mem_edgesIn_iff.mpr ⟨he, hallF⟩
          have he_img : e.map mapF ∈ α.floatingPart.allEdges := by
            rw [hE_float_eq]; exact Multiset.mem_map_of_mem _ heIn
          have hv_img : α.floatVertsEquiv ⟨v, hvF⟩ ∈ e.map mapF :=
            Sym2.mem_map.mpr ⟨v, hve, by simp [mapF, hvF]⟩
          rcases hx_cond (e.map mapF) he_img hv_img with hd | hc
          · left
            induction e using Sym2.ind with
            | _ a b =>
              simp only [Sym2.mk_isDiag_iff] at hd ⊢
              exact hmapF_inj (hallF a (Sym2.mem_mk_left a b))
                (hallF b (Sym2.mem_mk_right a b)) hd
          · right; rwa [hcnt_float e heIn] at hc
        · rintro ⟨⟨u, hu⟩, _, hEq⟩
          obtain ⟨huI, _⟩ := Finset.mem_inter.mp hu
          rw [isolatedSet_eq, Finset.mem_filter] at huI
          obtain ⟨_, _, hu_cond⟩ := huI
          have huv : u = v := congrArg Subtype.val (α.floatVertsEquiv.injective hEq)
          subst huv
          intro e' he' hve'
          rw [hE_float_eq] at he'
          obtain ⟨e, heIn, rfl⟩ := Multiset.mem_map.mp he'
          have hallF : ∀ y ∈ e, y ∈ α.floatingVertsSet := (mem_edgesIn_iff.mp heIn).2
          have hue : u ∈ e := by
            obtain ⟨y, hye, hyEq⟩ := Sym2.mem_map.mp hve'
            have hyF : y ∈ α.floatingVertsSet := hallF y hye
            have hyu : y = u := by
              dsimp only [mapF] at hyEq; simp only [hyF, ↓reduceDIte] at hyEq
              exact congrArg Subtype.val (α.floatVertsEquiv.injective hyEq)
            exact hyu ▸ hye
          rcases hu_cond e (mem_edgesIn_iff.mp heIn).1 hue with hd | hc
          · left
            induction e using Sym2.ind with
            | _ a b =>
              simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd ⊢; rw [hd]
          · right; rwa [hcnt_float e heIn]
      rw [hmap, Finset.card_image_of_injective]
      · exact Finset.card_attach
      · intro ⟨a, ha⟩ ⟨b, hb⟩ hEq
        exact Subtype.ext
          (congrArg (fun p : { v // v ∈ α.floatingVertsSet } ↦ p.1)
            (α.floatVertsEquiv.injective hEq))
    · have hempty : α.floatingVertsSet = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hnum0 : α.floatingPart.numVerts = 0 := by
        dsimp only [floatingPart]; rw [hempty, Finset.card_empty]
      have hcard0 : α.floatingPart.isolatedSet.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x _
        have : x.1 < 0 := by rw [← hnum0]; exact x.2
        omega
      rw [hcard0, hempty, Finset.inter_empty, Finset.card_empty]
  have hI_split : α.isolatedSet.card =
      (α.isolatedSet ∩ α.rootComponentSet).card + (α.isolatedSet ∩ α.floatingVertsSet).card := by
    have hdisj : Disjoint (α.isolatedSet ∩ α.rootComponentSet)
        (α.isolatedSet ∩ α.floatingVertsSet) := by
      rw [floatingVertsSet]
      exact disjoint_sdiff_self_right.mono Finset.inter_subset_right Finset.inter_subset_right
    have hunion : (α.isolatedSet ∩ α.rootComponentSet) ∪ (α.isolatedSet ∩ α.floatingVertsSet) =
        α.isolatedSet := by
      rw [← Finset.inter_union_distrib_left, floatingVertsSet,
        Finset.union_sdiff_of_subset (Finset.subset_univ _), Finset.inter_univ]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  dsimp only [combExponent_eq, ScalarDiagram.combExponent_eq]
  rw [hE_root, hE_float, hI_root, hI_float]
  dsimp only [edgeWeight_eq]
  have hnum_root : α.rootComponent.numNonRoot = α.rootComponentSet.card - 1 := rfl
  have hnum_float : α.floatingPart.numVerts = α.floatingVertsSet.card := rfl
  rw [hnum_root, hnum_float]
  omega

/-- **Corollary `cor:classify-full`** (`app-scalars.tex:127-134`):
a vector diagram $\alpha$ with $c$ floating components ($c_I$ of which are isolated) scaled by
$n^{-(c+c_I)/2}$ has combinatorial exponent $\le c + c_I$, and it is combinatorially order 1 if
and only if both its root component $\alpha_{\smallrootpic}$ and its floating part
$\alpha_{\textnormal{float}}$ (scaled by $n^{-(c+c_I)/2}$) are combinatorially order 1. -/
theorem classify_full (α : VectorDiagram) :
    let m := α.numFloatingComponents + α.numFloatingIsolatedComponents
    α.combExponent ≤ (m : ℤ) ∧
    (α.combExponent = (m : ℤ) ↔
      α.rootComponent.combExponent = 0 ∧ α.floatingPart.combExponent = (m : ℤ)) := by
  intro m
  dsimp only [m, numFloatingComponents, numFloatingIsolatedComponents] at *
  have hsplit := α.combExponent_eq_root_add_floating
  have hroot := connected_combExponent_le_zero α.rootComponent_isConnected
  have hfloat := α.floatingPart.combExponent_le_components
  refine ⟨by omega, ?_⟩
  constructor
  · intro heq; omega
  · rintro ⟨hr, hf⟩; omega

/-! ### Section 2: Iterated Hanging-Double-Edge Reduction to Trees -/

theorem exists_hangingDoubleEdge_of_connected_orderOne {α : VectorDiagram}
    (hconn : α.IsConnected) (hord : α.IsOrderOneConditions)
    (hnot_tree : ¬ α.IsTree) :
    ∃ u w, α.HasHangingDoubleEdge u w := by
  classical
  obtain ⟨hmult2, hacyc, hmult1, hE2_zero, hnodiag⟩ := hord
  have hE_eq : α.allEdges = α.edges1 := by simp [allEdges_eq, hE2_zero]
  have hex_dbl : ∃ e ∈ α.edges1, α.edges1.count e = 2 := by
    by_contra hall
    push Not at hall
    apply hnot_tree
    have hnd : α.edges1.Nodup := Multiset.nodup_iff_count_le_one.mpr fun e ↦ by
      by_cases he : e ∈ α.edges1
      · have heA : e ∈ α.allEdges := by rw [hE_eq]; exact he
        have hle := hmult2 e heA
        rw [hE_eq] at hle
        have hne2 := hall e he
        omega
      · rw [Multiset.count_eq_zero.mpr he]; omega
    exact ⟨⟨hE2_zero, hnd, fun e he ↦ hnodiag e (by rw [hE_eq]; exact he)⟩, ⟨hconn, hacyc⟩⟩
  let dist (v : Fin (α.numNonRoot + 1)) : ℕ := graphDist 0 v (hconn.preconnected 0 v)
  have hnotI_path_mult1 : ∀ v, v ∉ α.isolatedSet → v ≠ 0 →
      ∃ p : α.underlyingGraph.Path 0 v, ∀ e ∈ p.1.edges, α.edges1.count e = 1 := by
    intro v hvI hv0
    simp only [isolatedSet_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hvI
    push Not at hvI
    obtain ⟨e, he, hve, hnd, hlt2⟩ := hvI hv0
    have hpos : 0 < α.allEdges.count e := Multiset.count_pos.mpr he
    have hcnt1 : α.allEdges.count e = 1 := by omega
    have hM1_adj : ∃ z, α.multOneGraph.Adj v z := by
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · exact ⟨b, hab, hcnt1⟩
        · exact ⟨a, hab.symm, by rwa [Sym2.eq_swap]⟩
    obtain ⟨z, hadj_vz⟩ := hM1_adj
    have hM1_reach : α.multOneGraph.Reachable 0 v := hmult1 v z hadj_vz
    let pM1 : (multOneGraphOfEdges α.allEdges).Path 0 v := hM1_reach.some.toPath
    let pG : α.underlyingGraph.Walk 0 v :=
      pM1.1.map (SimpleGraph.Hom.ofLE (multOneGraphOfEdges_le α.allEdges))
    have hpG_path : pG.IsPath := pM1.2.map Function.injective_id
    refine ⟨⟨pG, hpG_path⟩, fun e' he' ↦ ?_⟩
    have hedg : pG.edges = pM1.1.edges := by
      change (pM1.1.map (SimpleGraph.Hom.ofLE (multOneGraphOfEdges_le α.allEdges))).edges =
        pM1.1.edges
      rw [SimpleGraph.Walk.edges_map]
      simp [Sym2.map_id]
    rw [hedg] at he'
    have hc := multOneWalk_edges_count_eq_one pM1.1 e' he'
    rwa [hE_eq] at hc
  have hiso_ne : α.isolatedSet.Nonempty := by
    obtain ⟨e, he1, hcnt2⟩ := hex_dbl
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by
        have hnd := hnodiag s(a, b) (by rw [hE_eq]; exact he1)
        simpa [Sym2.mk_isDiag_iff] using hnd
      have hadj : α.underlyingGraph.Adj a b := ⟨hab, by rw [hE_eq]; exact he1⟩
      by_cases hle : dist a ≤ dist b
      · have hb0 : b ≠ 0 := by
          intro h0; subst h0
          have hdb : dist 0 = 0 := (graphDist_eq_zero_iff (hconn.preconnected 0 0)).mpr rfl
          have hda : dist a = 0 := by omega
          exact hab ((graphDist_eq_zero_iff (hconn.preconnected 0 a)).mp hda).symm
        refine ⟨b, ?_⟩
        by_contra hb_notI
        obtain ⟨p₁, hp₁_edg⟩ := hnotI_path_mult1 b hb_notI hb0
        obtain ⟨qa, hqa⟩ := graphDist_spec 0 a (hconn.preconnected 0 a)
        have hqa_path : qa.IsPath := isPath_of_shortest_walk (hconn.preconnected 0 a) qa hqa
        have hb_notin_qa : b ∉ qa.support := by
          intro hmem
          have hlen_app := congrArg SimpleGraph.Walk.length
            (SimpleGraph.Walk.take_spec qa hmem)
          rw [SimpleGraph.Walk.length_append, hqa] at hlen_app
          have hle_take : dist b ≤ (qa.takeUntil b hmem).length :=
            graphDist_le_length (hconn.preconnected 0 b) (qa.takeUntil b hmem)
          dsimp only [dist] at hle hle_take hlen_app
          have hq2_zero : (qa.dropUntil b hmem).length = 0 := by omega
          have hba : b = a := SimpleGraph.Walk.eq_of_length_eq_zero hq2_zero
          exact hab hba.symm
        have hp₂_path : (qa.concat hadj).IsPath :=
          SimpleGraph.Walk.IsPath.concat hqa_path hb_notin_qa hadj
        have heq_p : p₁ = ⟨qa.concat hadj, hp₂_path⟩ :=
          (hacyc.subsingleton_path 0 b).elim _ _
        have hmem_edg : s(a, b) ∈ p₁.1.edges := by
          rw [heq_p]; simp [SimpleGraph.Walk.edges_concat]
        have := hp₁_edg s(a, b) hmem_edg
        omega
      · have ha0 : a ≠ 0 := by
          intro h0; subst h0
          have hda : dist 0 = 0 := (graphDist_eq_zero_iff (hconn.preconnected 0 0)).mpr rfl
          omega
        refine ⟨a, ?_⟩
        by_contra ha_notI
        obtain ⟨p₁, hp₁_edg⟩ := hnotI_path_mult1 a ha_notI ha0
        obtain ⟨qb, hqb⟩ := graphDist_spec 0 b (hconn.preconnected 0 b)
        have hqb_path : qb.IsPath := isPath_of_shortest_walk (hconn.preconnected 0 b) qb hqb
        have ha_notin_qb : a ∉ qb.support := by
          intro hmem
          have hlen_app := congrArg SimpleGraph.Walk.length
            (SimpleGraph.Walk.take_spec qb hmem)
          rw [SimpleGraph.Walk.length_append, hqb] at hlen_app
          have hda_le : dist a ≤ (qb.takeUntil a hmem).length :=
            graphDist_le_length (hconn.preconnected 0 a) (qb.takeUntil a hmem)
          dsimp only [dist] at hle hda_le hlen_app
          omega
        have hp₂_path : (qb.concat hadj.symm).IsPath :=
          SimpleGraph.Walk.IsPath.concat hqb_path ha_notin_qb hadj.symm
        have heq_p : p₁ = ⟨qb.concat hadj.symm, hp₂_path⟩ :=
          (hacyc.subsingleton_path 0 a).elim _ _
        have hmem_edg : s(b, a) ∈ p₁.1.edges := by
          rw [heq_p]; simp [SimpleGraph.Walk.edges_concat]
        have := hp₁_edg s(b, a) hmem_edg
        rw [Sym2.eq_swap] at this
        omega
  obtain ⟨w, hwI, hw_max⟩ := Finset.exists_max_image α.isolatedSet dist hiso_ne
  have hw0 : w ≠ 0 := (Finset.mem_filter.mp hwI).2.1
  obtain ⟨pw, hpw_len⟩ := graphDist_spec 0 w (hconn.preconnected 0 w)
  cases hrev : pw.reverse with
  | nil => exact False.elim (hw0 rfl)
  | @cons _ u _ hadj_wu q =>
    have hq_len : q.length + 1 = pw.length := by
      have := congrArg SimpleGraph.Walk.length hrev
      simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this
      exact this.symm
    have hdu : dist u + 1 = dist w := by
      have h1 : dist u ≤ q.length := by
        have := graphDist_le_length (hconn.preconnected 0 u) q.reverse
        simpa [dist, SimpleGraph.Walk.length_reverse] using this
      have h2 : dist w ≤ dist u + 1 := by
        obtain ⟨pu, hpu⟩ := graphDist_spec 0 u (hconn.preconnected 0 u)
        have := graphDist_le_length (hconn.preconnected 0 w) (pu.concat hadj_wu.symm)
        simpa [dist, SimpleGraph.Walk.length_concat, hpu] using this
      dsimp only [dist] at h1 h2 ⊢; omega
    have huw : u ≠ w := hadj_wu.1.symm
    have hw_leaf : ∀ z, α.underlyingGraph.Adj w z → z = u := by
      intro z hadj_wz
      by_contra hzu
      have hz_notin : z ∉ pw.support := by
        intro hmem
        have hpw_path : pw.IsPath := isPath_of_shortest_walk (hconn.preconnected 0 w) pw hpw_len
        let sub := pw.dropUntil z hmem
        have hsub_path : sub.IsPath := hpw_path.dropUntil hmem
        let p_edge : α.underlyingGraph.Path z w :=
          ⟨SimpleGraph.Walk.cons hadj_wz.symm SimpleGraph.Walk.nil,
            SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj_wz.1.symm])⟩
        have heq_sub : (⟨sub, hsub_path⟩ : α.underlyingGraph.Path z w) = p_edge :=
          (hacyc.subsingleton_path z w).elim _ _
        have hrev_eq : pw.reverse = sub.reverse.append (pw.takeUntil z hmem).reverse := by
          rw [← SimpleGraph.Walk.reverse_append, SimpleGraph.Walk.take_spec]
        have hsub_rev : sub.reverse = SimpleGraph.Walk.cons hadj_wz SimpleGraph.Walk.nil := by
          have h1 : sub = p_edge.1 := congrArg Subtype.val heq_sub
          rw [h1]; rfl
        rw [hsub_rev, SimpleGraph.Walk.cons_append, SimpleGraph.Walk.nil_append] at hrev_eq
        rw [hrev] at hrev_eq
        have hsup_eq := congrArg (fun l ↦ l.tail.head?) (congrArg SimpleGraph.Walk.support hrev_eq)
        have hhead : ∀ {a b : Fin (α.numNonRoot + 1)} (w : α.underlyingGraph.Walk a b),
            w.support.head? = some a := fun w ↦ by cases w <;> rfl
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons, hhead,
          Option.some.injEq] at hsup_eq
        exact hzu hsup_eq.symm
      have hpw_path : pw.IsPath := isPath_of_shortest_walk (hconn.preconnected 0 w) pw hpw_len
      have hcat_path : (pw.concat hadj_wz).IsPath :=
        SimpleGraph.Walk.IsPath.concat hpw_path hz_notin hadj_wz
      have hcnt_wz : α.edges1.count s(w, z) = 2 := by
        have hmemE : s(w, z) ∈ α.allEdges := hadj_wz.2
        have hle := hmult2 s(w, z) hmemE
        rcases (Finset.mem_filter.mp hwI).2.2 s(w, z) hmemE (Sym2.mem_mk_left w z) with hd | hc
        · exact False.elim (hadj_wz.1 (Sym2.mk_isDiag_iff.mp hd))
        · rw [hE_eq] at hle hc; omega
      have hz0 : z ≠ 0 := by
        intro h0; subst h0; exact hz_notin (SimpleGraph.Walk.start_mem_support pw)
      have hzI : z ∈ α.isolatedSet := by
        by_contra hz_notI
        obtain ⟨pz, hpz_edg⟩ := hnotI_path_mult1 z hz_notI hz0
        have heq_pz : pz = ⟨pw.concat hadj_wz, hcat_path⟩ :=
          (hacyc.subsingleton_path 0 z).elim _ _
        have hmem_edg : s(w, z) ∈ pz.1.edges := by
          rw [heq_pz]; simp [SimpleGraph.Walk.edges_concat]
        have := hpz_edg s(w, z) hmem_edg
        omega
      have hdz : dist z = dist w + 1 := by
        obtain ⟨pz_min, hpz_min⟩ := graphDist_spec 0 z (hconn.preconnected 0 z)
        have hpz_path : pz_min.IsPath :=
          isPath_of_shortest_walk (hconn.preconnected 0 z) pz_min hpz_min
        have heq_p : (⟨pz_min, hpz_path⟩ : α.underlyingGraph.Path 0 z) =
            ⟨pw.concat hadj_wz, hcat_path⟩ := (hacyc.subsingleton_path 0 z).elim _ _
        have hlen := congrArg (fun p : α.underlyingGraph.Path 0 z ↦ p.1.length) heq_p
        dsimp only [dist] at hpw_len ⊢
        rw [← hpz_min, hlen, SimpleGraph.Walk.length_concat, hpw_len]
      have hle_max := hw_max z hzI
      omega
    refine ⟨u, w, hw0, huw, ?_, ?_, ?_, ?_⟩
    · have hmemE : s(u, w) ∈ α.allEdges := hadj_wu.symm.2
      have hle := hmult2 s(u, w) hmemE
      rcases (Finset.mem_filter.mp hwI).2.2 s(u, w) hmemE (Sym2.mem_mk_right u w) with hd | hc
      · exact False.elim (huw (Sym2.mk_isDiag_iff.mp hd))
      · rw [hE_eq] at hle hc; omega
    · intro e he1 hwe
      have heA : e ∈ α.allEdges := by rw [hE_eq]; exact he1
      have hnd := hnodiag e heA
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
        rcases Sym2.mem_iff.mp hwe with rfl | rfl
        · have hbu : b = u := hw_leaf b ⟨hab, heA⟩
          rw [hbu, Sym2.eq_swap]
        · have hau : a = u := hw_leaf a ⟨hab.symm, by rwa [Sym2.eq_swap]⟩
          rw [hau]
    · intro e he2; rw [hE2_zero] at he2; exact False.elim (Multiset.notMem_zero e he2)
    · intro hu0
      obtain ⟨pu, hpu⟩ := graphDist_spec 0 u (hconn.preconnected 0 u)
      cases hrevu : pu.reverse with
      | nil => exact False.elim (hu0 rfl)
      | @cons _ p _ hadj_up qu =>
        have hpu_dist : dist p + 1 = dist u := by
          have hqu_len : qu.length + 1 = pu.length := by
            have := congrArg SimpleGraph.Walk.length hrevu
            simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this
            exact this.symm
          have h1 : dist p ≤ qu.length := by
            have := graphDist_le_length (hconn.preconnected 0 p) qu.reverse
            simpa [dist, SimpleGraph.Walk.length_reverse] using this
          have h2 : dist u ≤ dist p + 1 := by
            obtain ⟨pp, hpp⟩ := graphDist_spec 0 p (hconn.preconnected 0 p)
            have := graphDist_le_length (hconn.preconnected 0 u) (pp.concat hadj_up.symm)
            simpa [dist, SimpleGraph.Walk.length_concat, hpp] using this
          dsimp only [dist] at h1 h2 ⊢; omega
        refine ⟨s(u, p), hadj_up.2, Sym2.mem_mk_left u p, fun hEq ↦ ?_⟩
        rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨h1, _⟩
        · omega
        · exact huw h1

theorem removeHangingDoubleEdge_isConnected {α : VectorDiagram} (hconn : α.IsConnected)
    {u w : Fin (α.numNonRoot + 1)} (h : α.HasHangingDoubleEdge u w) :
    (α.removeHangingDoubleEdge u w h).IsConnected := by
  have hpos : 0 < α.numNonRoot := by
    by_contra h0; have : w = 0 := by ext; omega
    exact h.1 this
  let eDel : { v : Fin (α.numNonRoot + 1) // v ≠ w } ≃ Fin ((α.numNonRoot - 1) + 1) :=
    (deleteNonZeroEquiv w h.1).trans (finCongr (by omega))
  let mapV : Fin (α.numNonRoot + 1) → Fin ((α.numNonRoot - 1) + 1) :=
    fun v ↦ if hv : v = w then 0 else eDel ⟨v, hv⟩
  have hmapV_zero : mapV 0 = 0 := by
    dsimp only [mapV]
    simp only [h.1.symm, ↓reduceDIte]
    ext
    exact deleteNonZeroEquiv_zero w h.1
  have hreach0 : ∀ x, (α.removeHangingDoubleEdge u w h).underlyingGraph.Reachable 0 x := by
    intro x
    obtain ⟨⟨v, hvw⟩, hvx⟩ := eDel.surjective x
    obtain ⟨p⟩ := hconn.preconnected 0 v
    let p' := p.toPath
    have hw_notin : w ∉ p'.1.support := by
      intro hmem
      have hmid : ∀ {a b : Fin (α.numNonRoot + 1)} (q : α.underlyingGraph.Walk a b),
          q.IsPath → a ≠ w → b ≠ w → w ∉ q.support := by
        intro a b q hqp ha hb
        induction q with
        | nil => simp [ha.symm]
        | @cons a b c hadj q ih =>
          by_cases hbw : b = w
          · rcases hbw with rfl
            cases q with
            | nil => exact False.elim (hb rfl)
            | @cons _ d _ hadj2 q2 =>
              have hau : a = u := by
                rcases Multiset.mem_add.mp hadj.2 with h1 | h2
                · have hEq := h.2.2.2.1 s(a, b) h1 (Sym2.mem_mk_right a b)
                  rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨hab', _⟩
                  · rfl
                  · exact False.elim (hadj.1 hab')
                · exact False.elim (h.2.2.2.2.1 s(a, b) h2 (Sym2.mem_mk_right a b))
              have hdu : d = u := by
                rcases Multiset.mem_add.mp hadj2.2 with h1 | h2
                · have hEq := h.2.2.2.1 s(b, d) h1 (Sym2.mem_mk_left b d)
                  rcases Sym2.eq_iff.mp hEq with ⟨hwu, _⟩ | ⟨_, rfl⟩
                  · exact False.elim (h.2.1 hwu.symm)
                  · rfl
                · exact False.elim (h.2.2.2.2.1 s(b, d) h2 (Sym2.mem_mk_left b d))
              have hnd := hqp.support_nodup
              simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
              exact False.elim (hnd.1 (Or.inr (by
                rw [hau, ← hdu]; exact SimpleGraph.Walk.start_mem_support q2)))
          · simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
            exact ⟨ha.symm, ih hqp.of_cons hbw hb⟩
      exact hmid p'.1 p'.2 h.1.symm hvw hmem
    have hmap_walk : ∀ {a b : Fin (α.numNonRoot + 1)} (q : α.underlyingGraph.Walk a b),
        w ∉ q.support →
        (α.removeHangingDoubleEdge u w h).underlyingGraph.Reachable (mapV a) (mapV b) := by
      intro a b q hnw
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hadj q ih =>
        have haw : a ≠ w := fun hEq ↦
          hnw (hEq ▸ SimpleGraph.Walk.start_mem_support (SimpleGraph.Walk.cons hadj q))
        have hnw' : w ∉ q.support := fun hm ↦
          hnw (by simp [SimpleGraph.Walk.support_cons, hm])
        have hbw : b ≠ w := fun hEq ↦ hnw' (hEq ▸ SimpleGraph.Walk.start_mem_support q)
        have hadj' : (α.removeHangingDoubleEdge u w h).underlyingGraph.Adj (mapV a) (mapV b) := by
          refine ⟨fun hEq ↦ ?_, ?_⟩
          · dsimp only [mapV] at hEq
            simp only [haw, hbw, ↓reduceDIte] at hEq
            exact hadj.1 (congrArg Subtype.val (eDel.injective hEq))
          · have hne : s(a, b) ≠ s(u, w) := by
              intro hEq
              rcases Sym2.eq_iff.mp hEq with ⟨_, hbw'⟩ | ⟨haw', _⟩
              · exact hbw hbw'
              · exact haw haw'
            have hmk : s(a, b).map mapV = s(mapV a, mapV b) := rfl
            rw [← hmk]
            rcases Multiset.mem_add.mp hadj.2 with h1 | h2
            · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _
                ((Multiset.mem_erase_of_ne hne).mpr ((Multiset.mem_erase_of_ne hne).mpr h1))))
            · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h2))
        exact hadj'.reachable.trans (ih hnw')
    have hr := hmap_walk p'.1 hw_notin
    have hmapv : mapV v = x := by dsimp only [mapV]; simp only [hvw, ↓reduceDIte, hvx]
    rwa [hmapV_zero, hmapv] at hr
  exact SimpleGraph.Connected.mk fun x y ↦ (hreach0 x).symm.trans (hreach0 y)

/-- **Iterated double-edge reduction for connected order-1 vector diagrams**
(`results-statement.tex:191-193`): every connected vector diagram of combinatorial order 1 is
asymptotically equivalent ($\eqinf$) to a tree $\tau \in \calT$. -/
theorem eqInf_tree_of_connected_orderOne (α : VectorDiagram) (hconn : α.IsConnected)
    (hord : α.combExponent = 0) :
    ∃ τ : VectorDiagram, τ.IsTree ∧
      VectorDiagramEqInf (fun _ A i ↦ α.evalVector A i) (fun _ A i ↦ τ.evalVector A i) := by
  suffices h : ∀ k : ℕ, ∀ β : VectorDiagram, β.numNonRoot = k → β.IsConnected →
      β.combExponent = 0 →
      ∃ τ : VectorDiagram, τ.IsTree ∧
        VectorDiagramEqInf (fun _ A i ↦ β.evalVector A i) (fun _ A i ↦ τ.evalVector A i) from
    h α.numNonRoot α rfl hconn hord
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro β hk hβ_conn hβ_exp
    by_cases htree : β.IsTree
    · exact ⟨β, htree, VectorDiagramEqInf.refl _⟩
    · have hcond : β.IsOrderOneConditions :=
        (connected_combExponent_eq_zero_iff hβ_conn).mp hβ_exp
      obtain ⟨u, w, hhang⟩ := exists_hangingDoubleEdge_of_connected_orderOne hβ_conn hcond htree
      let β₀ := β.removeHangingDoubleEdge u w hhang
      have hnum : β₀.numNonRoot < k := by
        dsimp only [β₀]; have := β.removeHangingDoubleEdge_numNonRoot hhang; omega
      have hβ₀_conn : β₀.IsConnected := removeHangingDoubleEdge_isConnected hβ_conn hhang
      have hβ₀_exp : β₀.combExponent = 0 := by
        dsimp only [combExponent_eq, β₀]
        have hV := β.removeHangingDoubleEdge_numNonRoot hhang
        have hE := β.removeHangingDoubleEdge_edgeWeight hhang
        have hI := β.removeHangingDoubleEdge_isolatedSet_card hhang
        dsimp only [combExponent_eq] at hβ_exp
        omega
      obtain ⟨τ, hτ_tree, hτ_eq⟩ := ih β₀.numNonRoot hnum β₀ rfl hβ₀_conn hβ₀_exp
      have hstep : VectorDiagramEqInf (fun _ A i ↦ β.evalVector A i)
          (fun _ A i ↦ β₀.evalVector A i) := by
        have hord1 : IsCombOrderAtMostOneTerm (fun _ ↦ 1) β :=
          ⟨0, coeffDecayHalf_const 1, by omega⟩
        simpa only [one_mul] using β.remove_double_edge_eqInf hord1 hhang
      exact ⟨τ, hτ_tree, VectorDiagramEqInf.trans hstep hτ_eq⟩

end VectorDiagram

end Papers.arxiv_2404_07881
