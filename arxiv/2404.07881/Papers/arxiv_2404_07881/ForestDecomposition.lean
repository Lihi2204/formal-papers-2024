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

public import Papers.arxiv_2404_07881.TreeDecomposition

/-!
# Scalar Forest Decomposition and Component-Count Invariants

Provides the quotient-level component-count invariants and the connected-component decomposition
of unlabeled scalar forests needed for the Hermite classification (`lem:Ztau-hermite`) and the
full joint-moments theorem (`all-moments`, `thm:classification`):

- Quotient-level invariants `FourierDiagram.numFloatingComponents` and
  `ScalarFourierDiagram.numComponents`.
- Connected-component decomposition of unlabeled scalar forests:
  `disjointUnionTreeMultiset : Multiset UnlabeledTree → UnlabeledForest` and
  `UnlabeledForest.components : UnlabeledForest → Multiset UnlabeledTree`, mutually inverse.
-/

public section

noncomputable section

open Finset Set
open scoped BigOperators

namespace Papers.arxiv_2404_07881

/-! ### Section 1: Quotient Invariants and Single-Branch / Single-Tree Coercions -/

private lemma simpleGraph_reachable_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf : ∀ a b, G.Adj a b → H.Adj (f a) (f b)) {x y : V}
    (h : G.Reachable x y) : H.Reachable (f x) (f y) := by
  obtain ⟨p⟩ := h
  exact ⟨p.map ⟨f, fun hab ↦ hf _ _ hab⟩⟩

theorem FourierDiagram.IsOneBranchTree.isTree {α : FourierDiagram} (h : α.IsOneBranchTree) :
    α.IsTree := by
  induction α using Quotient.ind with
  | _ a => exact h.1

theorem ScalarFourierDiagram.IsTree.isForest {α : ScalarFourierDiagram} (h : α.IsTree) :
    α.IsForest := by
  induction α using Quotient.ind with
  | _ a => exact ⟨h.1, h.2.isAcyclic⟩

theorem RootedTree.branches_single (σ : OneBranchTree) :
    RootedTree.branches ⟨σ.1, σ.2.isTree⟩ = {σ} := by
  have h1 : graftOneBranchMultiset ({σ} : Multiset OneBranchTree) = ⟨σ.1, σ.2.isTree⟩ := by
    have hcoe : ({σ} : Multiset OneBranchTree) = ([σ] : List OneBranchTree) := rfl
    rw [hcoe, graftOneBranchMultiset_coe]
    refine Subtype.ext ?_
    rw [graftOneBranchFamily_val, ← Quotient.out_eq σ.1]
    refine Quotient.sound ?_
    let a := Quotient.out σ.1
    have hfun : (fun r : Fin 1 ↦ Quotient.out (([σ] : List OneBranchTree).get r).1) =
        fun _ : Fin 1 ↦ a := funext fun r ↦ by rw [Fin.eq_zero r]; rfl
    change Nonempty (VectorDiagram.Iso
      (VectorDiagram.graftFamily
        (fun r : Fin 1 ↦ Quotient.out (([σ] : List OneBranchTree).get r).1))
      a)
    rw [hfun]
    let eVert : (Σ _ : Fin 1, Fin a.numNonRoot) ≃ Fin (∑ _ : Fin 1, a.numNonRoot) :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
    let eNR : Fin a.numNonRoot ≃ Fin (∑ _ : Fin 1, a.numNonRoot) :=
      { toFun := fun x ↦ eVert ⟨0, x⟩
        invFun := fun y ↦ (eVert.symm y).2
        left_inv := fun x ↦ by simp
        right_inv := fun y ↦ by
          dsimp only
          have hpair : (⟨0, (eVert.symm y).2⟩ : Σ _ : Fin 1, Fin a.numNonRoot) = eVert.symm y := by
            cases h : eVert.symm y with | mk i u =>
            have hi : i = 0 := Subsingleton.elim _ _
            subst hi; rfl
          rw [hpair, eVert.apply_symm_apply] }
    let eTot : Fin ((∑ _ : Fin 1, a.numNonRoot) + 1) ≃ Fin (a.numNonRoot + 1) :=
      { toFun := Fin.cases 0 (fun y ↦ (eNR.symm y).succ)
        invFun := Fin.cases 0 (fun x ↦ (eNR x).succ)
        left_inv := Fin.cases rfl (fun y ↦ by simp)
        right_inv := Fin.cases rfl (fun x ↦ by simp) }
    have hcomp : ∀ u : Fin (a.numNonRoot + 1),
        eTot (graftFamilyIncl (fun _ : Fin 1 ↦ a) 0 u) = u :=
      Fin.cases rfl (fun x ↦ by
        change (eNR.symm (eVert ⟨0, x⟩)).succ = x.succ
        simp [eNR])
    refine ⟨{
      toEquiv := eTot
      map_root := rfl
      map_edges1 := by
        change (∑ s : Fin 1, a.edges1.map (Sym2.map (graftFamilyIncl (fun _ : Fin 1 ↦ a) s))).map
          (Sym2.map eTot) = a.edges1
        have hsum : (∑ s : Fin 1,
            a.edges1.map (Sym2.map (graftFamilyIncl (fun _ : Fin 1 ↦ a) s))) =
            a.edges1.map (Sym2.map (graftFamilyIncl (fun _ : Fin 1 ↦ a) 0)) :=
          Fintype.sum_unique _
        rw [hsum, Multiset.map_map]
        refine (Multiset.map_congr rfl fun ed _ ↦ ?_).trans (Multiset.map_id' _)
        induction ed using Sym2.ind with | _ u v =>
        simp only [Function.comp_apply, Sym2.map_mk, hcomp]
      map_edges2 := by
        change (∑ s : Fin 1, a.edges2.map (Sym2.map (graftFamilyIncl (fun _ : Fin 1 ↦ a) s))).map
          (Sym2.map eTot) = a.edges2
        have hsum : (∑ s : Fin 1,
            a.edges2.map (Sym2.map (graftFamilyIncl (fun _ : Fin 1 ↦ a) s))) =
            a.edges2.map (Sym2.map (graftFamilyIncl (fun _ : Fin 1 ↦ a) 0)) :=
          Fintype.sum_unique _
        rw [hsum, Multiset.map_map]
        refine (Multiset.map_congr rfl fun ed _ ↦ ?_).trans (Multiset.map_id' _)
        induction ed using Sym2.ind with | _ u v =>
        simp only [Function.comp_apply, Sym2.map_mk, hcomp] }⟩
  rw [← h1, branches_graftOneBranchMultiset]

theorem componentsFinset_map_card {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (e : V ≃ W) (E : Multiset (Sym2 V)) :
    (componentsFinset (E.map (Sym2.map e))).card = (componentsFinset E).card := by
  classical
  have hcomp_eq : ∀ v : V, compOf (E.map (Sym2.map e)) (e v) = (compOf E v).image e := by
    intro v
    ext w
    rw [mem_compOf_iff, Finset.mem_image]
    constructor
    · intro hr
      refine ⟨e.symm w, mem_compOf_iff.mpr ?_, e.apply_symm_apply w⟩
      have hback : (simpleGraphOfEdges E).Reachable (e.symm (e v)) (e.symm w) :=
        simpleGraph_reachable_map (G := simpleGraphOfEdges (E.map (Sym2.map e)))
          (H := simpleGraphOfEdges E) e.symm (fun a b hbc ↦ by
            refine ⟨fun hEq ↦ hbc.1 (e.symm.injective hEq), ?_⟩
            obtain ⟨ed, hed, heq⟩ := Multiset.mem_map.mp hbc.2
            have hsym : ed = s(e.symm a, e.symm b) := by
              apply Sym2.map.injective e.injective
              rw [heq, Sym2.map_mk, e.apply_symm_apply, e.apply_symm_apply]
            rwa [← hsym]) hr
      simpa using hback
    · rintro ⟨u, hu, rfl⟩
      exact simpleGraph_reachable_map (G := simpleGraphOfEdges E)
        (H := simpleGraphOfEdges (E.map (Sym2.map e))) e
        (fun a b hab ↦
          ⟨fun hEq ↦ hab.1 (e.injective hEq), Multiset.mem_map.mpr ⟨s(a, b), hab.2, rfl⟩⟩)
        (mem_compOf_iff.mp hu)
  refine Finset.card_nbij' (fun S ↦ S.image e.symm) (fun S ↦ S.image e) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hS
    refine Finset.mem_image.mpr ⟨e.symm w, Finset.mem_univ _, ?_⟩
    have h1 := hcomp_eq (e.symm w)
    rw [e.apply_symm_apply] at h1
    dsimp only
    rw [h1, Finset.image_image]
    ext u; simp
  · intro S hS
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hS
    exact Finset.mem_image.mpr ⟨e v, Finset.mem_univ _, hcomp_eq v⟩
  · intro S _; ext w; simp
  · intro S _; ext v; simp

theorem ScalarDiagram.Iso.numComponents_eq {α β : ScalarDiagram} (f : ScalarDiagram.Iso α β) :
    α.numComponents = β.numComponents := by
  dsimp only [ScalarDiagram.numComponents_eq, ScalarDiagram.allEdges_eq]
  rw [← f.map_edges1, ← f.map_edges2, ← Multiset.map_add]
  exact (componentsFinset_map_card f.toEquiv (α.edges1 + α.edges2)).symm

theorem VectorDiagram.Iso.floatingPart_iso {α β : VectorDiagram} (f : VectorDiagram.Iso α β) :
    Nonempty (ScalarDiagram.Iso α.floatingPart β.floatingPart) := by
  classical
  have hR_iff : ∀ v : Fin (α.numNonRoot + 1),
      v ∈ α.rootComponentSet ↔ f.toEquiv v ∈ β.rootComponentSet := by
    intro v
    dsimp only [VectorDiagram.rootComponentSet_eq]
    rw [mem_compOf_iff, mem_compOf_iff]
    let giso := f.toSimpleGraphIso
    have hgiso_eq : ∀ u, giso u = f.toEquiv u := fun _ ↦ rfl
    constructor
    · intro h
      have h' : β.underlyingGraph.Reachable (giso 0) (giso v) :=
        simpleGraph_reachable_map giso (fun _ _ hab ↦ giso.map_rel_iff.mpr hab) h
      rw [hgiso_eq 0, hgiso_eq v, f.map_root] at h'
      exact h'
    · intro h
      have h' : α.underlyingGraph.Reachable (giso.symm 0) (giso.symm (f.toEquiv v)) :=
        simpleGraph_reachable_map giso.symm (fun _ _ hab ↦ giso.symm.map_rel_iff.mpr hab) h
      have h0 : giso.symm 0 = 0 := giso.injective (by
        rw [giso.apply_symm_apply, hgiso_eq 0, f.map_root])
      have hv : giso.symm (f.toEquiv v) = v := by rw [← hgiso_eq v]; exact giso.symm_apply_apply v
      rw [h0, hv] at h'
      exact h'
  have hF_iff : ∀ v : Fin (α.numNonRoot + 1),
      v ∈ α.floatingVertsSet ↔ f.toEquiv v ∈ β.floatingVertsSet := by
    intro v
    simp only [VectorDiagram.floatingVertsSet_eq, Finset.mem_sdiff, Finset.mem_univ, true_and,
      hR_iff]
  let eF : { v // v ∈ α.floatingVertsSet } ≃ { w // w ∈ β.floatingVertsSet } :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨f.toEquiv v, (hF_iff v).mp hv⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨f.toEquiv.symm w, (hF_iff _).mpr (by simpa using hw)⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (f.toEquiv.symm_apply_apply v)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (f.toEquiv.apply_symm_apply w) }
  let eTot : Fin α.floatingPart.numVerts ≃ Fin β.floatingPart.numVerts :=
    (α.floatVertsEquiv.symm.trans eF).trans β.floatVertsEquiv
  have heTot_apply : ∀ (x : Fin (α.numNonRoot + 1)) (hx : x ∈ α.floatingVertsSet),
      eTot (α.floatVertsEquiv ⟨x, hx⟩) = β.floatVertsEquiv ⟨f.toEquiv x, (hF_iff x).mp hx⟩ := by
    intro x hx
    change β.floatVertsEquiv (eF (α.floatVertsEquiv.symm (α.floatVertsEquiv ⟨x, hx⟩))) = _
    rw [α.floatVertsEquiv.symm_apply_apply]; rfl
  have hne_iff : α.floatingVertsSet.Nonempty ↔ β.floatingVertsSet.Nonempty :=
    ⟨fun ⟨v, hv⟩ ↦ ⟨f.toEquiv v, (hF_iff v).mp hv⟩,
     fun ⟨w, hw⟩ ↦ ⟨f.toEquiv.symm w, (hF_iff _).mpr (by simpa using hw)⟩⟩
  have hmap_edges : ∀ (E₁ : Multiset (Sym2 (Fin (α.numNonRoot + 1))))
      (E₂ : Multiset (Sym2 (Fin (β.numNonRoot + 1)))),
      E₁.map (Sym2.map f.toEquiv) = E₂ →
      (if hne : α.floatingVertsSet.Nonempty then
        (edgesIn α.floatingVertsSet E₁).map (Sym2.map fun v ↦
          if hv : v ∈ α.floatingVertsSet then α.floatVertsEquiv ⟨v, hv⟩
          else α.floatVertsEquiv ⟨hne.choose, hne.choose_spec⟩)
      else 0).map (Sym2.map eTot) =
      if hne : β.floatingVertsSet.Nonempty then
        (edgesIn β.floatingVertsSet E₂).map (Sym2.map fun v ↦
          if hv : v ∈ β.floatingVertsSet then β.floatVertsEquiv ⟨v, hv⟩
          else β.floatVertsEquiv ⟨hne.choose, hne.choose_spec⟩)
      else 0 := by
    intro E₁ E₂ hE
    by_cases hneα : α.floatingVertsSet.Nonempty
    · have hneβ : β.floatingVertsSet.Nonempty := hne_iff.mp hneα
      rw [dite_eq_left hneα, dite_eq_left hneβ, ← hE, ← edgesIn_map_equiv f.toEquiv hF_iff E₁]
      refine (Multiset.map_map _ _ _).trans
        ((Multiset.map_congr rfl fun e he ↦ ?_).trans (Multiset.map_map _ _ _).symm)
      have heF := (mem_edgesIn_iff.mp he).2
      induction e using Sym2.ind with | _ x y =>
      have hpt : ∀ (v : Fin (α.numNonRoot + 1)) (hv : v ∈ α.floatingVertsSet),
          eTot (if h : v ∈ α.floatingVertsSet then α.floatVertsEquiv ⟨v, h⟩
            else α.floatVertsEquiv ⟨hneα.choose, hneα.choose_spec⟩) =
          (if h : f.toEquiv v ∈ β.floatingVertsSet then β.floatVertsEquiv ⟨f.toEquiv v, h⟩
            else β.floatVertsEquiv ⟨hneβ.choose, hneβ.choose_spec⟩) := by
        intro v hv
        have h1 : (if h : v ∈ α.floatingVertsSet then α.floatVertsEquiv ⟨v, h⟩
            else α.floatVertsEquiv ⟨hneα.choose, hneα.choose_spec⟩) =
            α.floatVertsEquiv ⟨v, hv⟩ := dite_eq_left hv
        have h2 : (if h : f.toEquiv v ∈ β.floatingVertsSet then β.floatVertsEquiv ⟨f.toEquiv v, h⟩
            else β.floatVertsEquiv ⟨hneβ.choose, hneβ.choose_spec⟩) =
            β.floatVertsEquiv ⟨f.toEquiv v, (hF_iff v).mp hv⟩ := dite_eq_left ((hF_iff v).mp hv)
        exact (congrArg eTot h1).trans ((heTot_apply v hv).trans h2.symm)
      exact congrArg₂ (fun a b ↦ s(a, b))
        (hpt x (heF x (Sym2.mem_mk_left _ _))) (hpt y (heF y (Sym2.mem_mk_right _ _)))
    · have hneβ : ¬ β.floatingVertsSet.Nonempty := fun h ↦ hneα (hne_iff.mpr h)
      rw [dite_eq_right hneα, dite_eq_right hneβ]
      exact Multiset.map_zero _
  refine ⟨{
    toEquiv := eTot
    map_edges1 := by
      rw [VectorDiagram.floatingPart_edges1, VectorDiagram.floatingPart_edges1]
      exact hmap_edges α.edges1 β.edges1 f.map_edges1
    map_edges2 := by
      rw [VectorDiagram.floatingPart_edges2, VectorDiagram.floatingPart_edges2]
      exact hmap_edges α.edges2 β.edges2 f.map_edges2 }⟩

theorem VectorDiagram.Iso.numFloatingComponents_eq {α β : VectorDiagram}
    (f : VectorDiagram.Iso α β) :
    α.numFloatingComponents = β.numFloatingComponents :=
  (Classical.choice f.floatingPart_iso).numComponents_eq

/-- Number of floating connected components $C(\alpha)$ of a vector Fourier diagram. -/
@[expose] def FourierDiagram.numFloatingComponents : FourierDiagram → ℕ :=
  Quotient.lift VectorDiagram.numFloatingComponents fun _ _ ⟨f⟩ ↦ f.numFloatingComponents_eq

/-- Number of connected components $C(\beta)$ of a scalar Fourier diagram. -/
@[expose] def ScalarFourierDiagram.numComponents : ScalarFourierDiagram → ℕ :=
  Quotient.lift ScalarDiagram.numComponents fun _ _ ⟨f⟩ ↦ f.numComponents_eq

/-! ### Section 2: Connected-Component Decomposition of Unlabeled Scalar Forests -/

section ScalarForestDecomp

private theorem scalarDiagram_disjointUnion_reindex {k₁ k₂ : ℕ} (e : Fin k₁ ≃ Fin k₂)
    {α : Fin k₁ → ScalarDiagram} {β : Fin k₂ → ScalarDiagram}
    (h : ∀ r : Fin k₁, ScalarDiagram.Iso (α r) (β (e r))) :
    Nonempty (ScalarDiagram.Iso (ScalarDiagram.disjointUnion α)
      (ScalarDiagram.disjointUnion β)) := by
  classical
  let eA : (Σ r : Fin k₁, Fin (α r).numVerts) ≃ Fin (∑ r : Fin k₁, (α r).numVerts) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  let eB : (Σ r : Fin k₂, Fin (β r).numVerts) ≃ Fin (∑ r : Fin k₂, (β r).numVerts) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  let eFib : (Σ r : Fin k₁, Fin (α r).numVerts) ≃ (Σ r : Fin k₁, Fin (β (e r)).numVerts) :=
    { toFun := fun ⟨r, u⟩ ↦ ⟨r, (h r).toEquiv u⟩
      invFun := fun ⟨r, v⟩ ↦ ⟨r, (h r).toEquiv.symm v⟩
      left_inv := fun ⟨r, u⟩ ↦ by ext <;> simp
      right_inv := fun ⟨r, v⟩ ↦ by ext <;> simp }
  let eIdx : (Σ r : Fin k₁, Fin (β (e r)).numVerts) ≃ (Σ s : Fin k₂, Fin (β s).numVerts) :=
    { toFun := fun ⟨r, v⟩ ↦ ⟨e r, v⟩
      invFun := fun ⟨s, v⟩ ↦ ⟨e.symm s, cast (by simp) v⟩
      left_inv := fun ⟨r, v⟩ ↦ by ext <;> simp
      right_inv := fun ⟨s, v⟩ ↦ by ext <;> simp }
  let eTot : Fin (∑ r : Fin k₁, (α r).numVerts) ≃ Fin (∑ s : Fin k₂, (β s).numVerts) :=
    (eA.symm.trans (eFib.trans eIdx)).trans eB
  have hcomp : ∀ (r : Fin k₁) (u : Fin (α r).numVerts),
      eTot (scalarDisjointUnionIncl α r u) =
        scalarDisjointUnionIncl β (e r) ((h r).toEquiv u) := by
    intro r u
    change eB (eIdx (eFib (eA.symm (eA ⟨r, u⟩)))) = eB ⟨e r, (h r).toEquiv u⟩
    rw [eA.symm_apply_apply]
    rfl
  refine ⟨{
    toEquiv := eTot
    map_edges1 := by
      dsimp only [ScalarDiagram.disjointUnion_edges1]
      rw [multiset_map_finset_sum]
      refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans
        (Fintype.sum_equiv e _
          (fun s ↦ (β s).edges1.map (Sym2.map (scalarDisjointUnionIncl β s)))
          (fun _ ↦ rfl))
      rw [← (h r).map_edges1, Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr rfl fun ed _ ↦ ?_
      induction ed using Sym2.ind with | _ u v =>
      simp only [Function.comp_apply, Sym2.map_mk, hcomp r u, hcomp r v]
    map_edges2 := by
      dsimp only [ScalarDiagram.disjointUnion_edges2]
      rw [multiset_map_finset_sum]
      refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans
        (Fintype.sum_equiv e _
          (fun s ↦ (β s).edges2.map (Sym2.map (scalarDisjointUnionIncl β s)))
          (fun _ ↦ rfl))
      rw [← (h r).map_edges2, Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr rfl fun ed _ ↦ ?_
      induction ed using Sym2.ind with | _ u v =>
      simp only [Function.comp_apply, Sym2.map_mk, hcomp r u, hcomp r v] }⟩

private theorem scalarDiagram_isForest_edges1_iff {a : ScalarDiagram} (ha : a.IsForest)
    {u v : Fin a.numVerts} :
    a.underlyingGraph.Adj u v ↔ s(u, v) ∈ a.edges1 := by
  constructor
  · intro h
    rcases Multiset.mem_add.mp h.2 with h1 | h2
    · exact h1
    · rw [ha.1.1] at h2; exact False.elim (Multiset.notMem_zero _ h2)
  · intro h
    have hne : u ≠ v := fun hEq ↦
      ha.1.2.2 s(u, v) h (by rw [hEq]; exact Sym2.mk_isDiag_iff.mpr rfl)
    exact ⟨hne, Multiset.mem_add.mpr (Or.inl h)⟩

theorem disjointUnion_trees_isForest {k : ℕ} (a : Fin k → ScalarDiagram)
    (ha : ∀ r, (a r).IsTree) :
    (ScalarDiagram.disjointUnion a).IsForest := by
  classical
  let G := ScalarDiagram.disjointUnion a
  let eVert : (Σ r : Fin k, Fin (a r).numVerts) ≃ Fin (∑ r : Fin k, (a r).numVerts) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  have hp : G.IsProper := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [G, ScalarDiagram.disjointUnion_edges2]
      exact Finset.sum_eq_zero fun r _ ↦ by rw [(ha r).1.1, Multiset.map_zero]
    · dsimp only [G, ScalarDiagram.disjointUnion_edges1]
      have hdisj : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ →
          ∀ e ∈ (a r₁).edges1.map (Sym2.map (scalarDisjointUnionIncl a r₁)),
            e ∉ (a r₂).edges1.map (Sym2.map (scalarDisjointUnionIncl a r₂)) := by
        intro r₁ r₂ hne e he₁ he₂
        obtain ⟨e₁, _, rfl⟩ := Multiset.mem_map.mp he₁
        obtain ⟨e₂, _, heq⟩ := Multiset.mem_map.mp he₂
        induction e₁ using Sym2.ind with | _ x₁ y₁ =>
        induction e₂ using Sym2.ind with | _ x₂ y₂ =>
        simp only [Sym2.map_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hne (congrArg Sigma.fst (eVert.injective h1)).symm
        · exact hne (congrArg Sigma.fst (eVert.injective h1)).symm
      have hnodup_s : ∀ s : Finset (Fin k),
          (∑ r ∈ s, (a r).edges1.map (Sym2.map (scalarDisjointUnionIncl a r))).Nodup := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert r s hrs ih =>
          rw [Finset.sum_insert hrs, Multiset.nodup_add]
          refine ⟨?_, ih, ?_⟩
          · exact (multiset_nodup_map_iff
              (Sym2.map.injective (scalarDisjointUnionIncl a r).injective) _).mpr (ha r).1.2.1
          · intro m hm₁ hm₂
            refine le_bot_iff.mpr (Multiset.eq_zero_iff_forall_notMem.mpr fun e he ↦ ?_)
            have h1 := Multiset.mem_of_le hm₁ he
            have h2 := Multiset.mem_of_le hm₂ he
            obtain ⟨r', hr's, h2'⟩ := Multiset.mem_sum.mp h2
            exact hdisj r r' (fun hEq ↦ hrs (hEq ▸ hr's)) e h1 h2'
      exact hnodup_s Finset.univ
    · intro e he hdiag
      dsimp only [G, ScalarDiagram.disjointUnion_edges1] at he
      obtain ⟨r, _, hr⟩ := Multiset.mem_sum.mp he
      obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp hr
      rw [sym2_isDiag_map_iff (scalarDisjointUnionIncl a r).injective] at hdiag
      exact (ha r).1.2.2 e₀ he₀ hdiag
  have hacyc : G.underlyingGraph.IsAcyclic := by
    intro v c hc
    let r₀ := (eVert.symm v).1
    let u₀ : Fin (a r₀).numVerts := Classical.choice (ha r₀).2.connected.nonempty
    let projV (x : Fin G.numVerts) : Fin (a r₀).numVerts :=
      if hx : (eVert.symm x).1 = r₀ then hx ▸ (eVert.symm x).2 else u₀
    have hproj_mk : ∀ u : Fin (a r₀).numVerts, projV (eVert ⟨r₀, u⟩) = u := fun u ↦ by
      dsimp only [projV]
      rw [eVert.symm_apply_apply]
      simp only [↓reduceDIte]
    have hproj_inj : ∀ {x y : Fin G.numVerts},
        (eVert.symm x).1 = r₀ → (eVert.symm y).1 = r₀ → projV x = projV y → x = y := by
      intro x y hx hy hEq
      cases h1 : eVert.symm x with | mk r1 u1 =>
      cases h2 : eVert.symm y with | mk r2 u2 =>
      rw [h1] at hx; rw [h2] at hy
      dsimp only at hx hy
      subst hx; subst hy
      have hx' : x = eVert ⟨r₀, u1⟩ := by rw [← h1, eVert.apply_symm_apply]
      have hy' : y = eVert ⟨r₀, u2⟩ := by rw [← h2, eVert.apply_symm_apply]
      rw [hx', hy', hproj_mk, hproj_mk] at hEq
      rw [hx', hy', hEq]
    have hstep : ∀ {x y : Fin G.numVerts}, G.underlyingGraph.Adj x y →
        (eVert.symm x).1 = r₀ →
        (eVert.symm y).1 = r₀ ∧ (a r₀).underlyingGraph.Adj (projV x) (projV y) := by
      intro x y hadj hx
      have he1 : s(x, y) ∈ G.edges1 := by
        rcases Multiset.mem_add.mp hadj.2 with h1 | h2
        · exact h1
        · rw [hp.1] at h2; exact False.elim (Multiset.notMem_zero _ h2)
      dsimp only [G, ScalarDiagram.disjointUnion_edges1] at he1
      obtain ⟨r, _, hr⟩ := Multiset.mem_sum.mp he1
      obtain ⟨ed, hed, heq⟩ := Multiset.mem_map.mp hr
      induction ed using Sym2.ind with | _ u w =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at heq
      have hsub : ∀ {u' w' : Fin (a r).numVerts},
          scalarDisjointUnionIncl a r u' = x → scalarDisjointUnionIncl a r w' = y →
          s(u', w') ∈ (a r).edges1 →
          (eVert.symm y).1 = r₀ ∧ (a r₀).underlyingGraph.Adj (projV x) (projV y) := by
        intro u' w' hux hwy hed'
        have hx_pair : eVert.symm x = ⟨r, u'⟩ := by rw [← hux]; exact eVert.symm_apply_apply _
        have hy_pair : eVert.symm y = ⟨r, w'⟩ := by rw [← hwy]; exact eVert.symm_apply_apply _
        have hrr₀ : r = r₀ := by rw [← hx, hx_pair]
        subst hrr₀
        have hy : (eVert.symm y).1 = r₀ := by rw [hy_pair]
        refine ⟨hy, ?_⟩
        have hpx : projV x = u' := by rw [← hux]; exact hproj_mk u'
        have hpy : projV y = w' := by rw [← hwy]; exact hproj_mk w'
        rw [hpx, hpy]
        exact (scalarDiagram_isForest_edges1_iff ⟨(ha r₀).1, (ha r₀).2.isAcyclic⟩).mpr hed'
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hsub h1 h2 hed
      · exact hsub h2 h1 (by rwa [Sym2.eq_swap])
    have hlift : ∀ {x y : Fin G.numVerts} (p : G.underlyingGraph.Walk x y),
        (eVert.symm x).1 = r₀ →
        ∃ q : (a r₀).underlyingGraph.Walk (projV x) (projV y),
          (∀ z ∈ p.support, (eVert.symm z).1 = r₀) ∧
          q.support = p.support.map projV ∧
          q.edges = p.edges.map (Sym2.map projV) := by
      intro x y p
      induction p with
      | nil =>
        intro hx
        refine ⟨SimpleGraph.Walk.nil, fun z hz ↦ ?_, by simp, by simp⟩
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        rwa [hz]
      | @cons x₁ x₂ x₃ hadj tail ih =>
        intro hx
        obtain ⟨hx₂, hadj_r⟩ := hstep hadj hx
        obtain ⟨q_tail, hsupp_r, hsupp_eq, hedges_eq⟩ := ih hx₂
        refine ⟨SimpleGraph.Walk.cons hadj_r q_tail, fun z hz ↦ ?_, ?_, ?_⟩
        · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact hx
          · exact hsupp_r z hz
        · simp [SimpleGraph.Walk.support_cons, hsupp_eq]
        · simp [SimpleGraph.Walk.edges_cons, hedges_eq]
    obtain ⟨q, hsupp_r, hsupp_eq, hedges_eq⟩ := hlift c rfl
    have hq_cyc : q.IsCycle := by
      refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
      · rw [hedges_eq]
        refine hc.edges_nodup.map_on fun e₁ he₁ e₂ he₂ hEq ↦ ?_
        have hmem_v : ∀ e ∈ c.edges, ∀ z ∈ e, (eVert.symm z).1 = r₀ := fun e he z hz ↦ by
          induction e using Sym2.ind with | _ a₁ b₁ =>
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact hsupp_r _ (SimpleGraph.Walk.fst_mem_support_of_mem_edges c he)
          · exact hsupp_r _ (SimpleGraph.Walk.snd_mem_support_of_mem_edges c he)
        induction e₁ using Sym2.ind with | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with | _ a₂ b₂ =>
        simp only [Sym2.map_mk, Sym2.eq_iff] at hEq ⊢
        rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨hproj_inj (hmem_v _ he₁ _ (Sym2.mem_mk_left _ _))
              (hmem_v _ he₂ _ (Sym2.mem_mk_left _ _)) h1,
            hproj_inj (hmem_v _ he₁ _ (Sym2.mem_mk_right _ _))
              (hmem_v _ he₂ _ (Sym2.mem_mk_right _ _)) h2⟩
        · exact Or.inr ⟨hproj_inj (hmem_v _ he₁ _ (Sym2.mem_mk_left _ _))
              (hmem_v _ he₂ _ (Sym2.mem_mk_right _ _)) h1,
            hproj_inj (hmem_v _ he₁ _ (Sym2.mem_mk_right _ _))
              (hmem_v _ he₂ _ (Sym2.mem_mk_left _ _)) h2⟩
      · intro hnil
        have hlen : q.support.length = c.support.length := by rw [hsupp_eq, List.length_map]
        rw [hnil, SimpleGraph.Walk.support_nil, List.length_singleton] at hlen
        cases c with
        | nil => exact hc.ne_nil rfl
        | cons _ _ => simp at hlen
      · have htail : q.support.tail = c.support.tail.map projV := by
          rw [hsupp_eq, List.map_tail]
        rw [htail]
        refine hc.support_nodup.map_on fun x hx y hy hEq ↦
          hproj_inj (hsupp_r x (List.mem_of_mem_tail hx)) (hsupp_r y (List.mem_of_mem_tail hy)) hEq
    exact (ha r₀).2.isAcyclic q hq_cyc
  exact ⟨hp, hacyc⟩

/-- Disjoint union of a finite family of unlabeled trees as an unlabeled forest. -/
noncomputable def disjointUnionTreeFamily {k : ℕ} (t : Fin k → UnlabeledTree) : UnlabeledForest :=
  ⟨ScalarFourierDiagram.mk (ScalarDiagram.disjointUnion (fun r ↦ Quotient.out (t r).1)),
   disjointUnion_trees_isForest (fun r ↦ Quotient.out (t r).1) fun r ↦ by
     have h := (t r).2
     rwa [← Quotient.out_eq (t r).1] at h⟩

theorem disjointUnionTreeFamily_val {k : ℕ} (t : Fin k → UnlabeledTree) :
    (disjointUnionTreeFamily t).1 =
      ScalarFourierDiagram.mk (ScalarDiagram.disjointUnion (fun r ↦ Quotient.out (t r).1)) := by
  rfl

private theorem list_perm_exists_equiv_tree {α : Type*} {L₁ L₂ : List α} (h : L₁.Perm L₂) :
    ∃ e : Fin L₁.length ≃ Fin L₂.length, ∀ i, L₁.get i = L₂.get (e i) := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨{
      toFun := Fin.cases 0 (fun i ↦ (e i).succ)
      invFun := Fin.cases 0 (fun j ↦ (e.symm j).succ)
      left_inv := Fin.cases rfl (fun i ↦ by simp)
      right_inv := Fin.cases rfl (fun j ↦ by simp) },
      Fin.cases rfl (fun i ↦ by simpa using he i)⟩
  | @swap x y l =>
    refine ⟨{
      toFun := fun i ↦
        if h0 : i.val = 0 then ⟨1, by simp⟩
        else if h1 : i.val = 1 then ⟨0, by simp⟩
        else i
      invFun := fun i ↦
        if h0 : i.val = 0 then ⟨1, by simp⟩
        else if h1 : i.val = 1 then ⟨0, by simp⟩
        else i
      left_inv := fun i ↦ by
        rcases eq_or_ne i.val 0 with h0 | h0
        · ext; simp [h0]
        · rcases eq_or_ne i.val 1 with h1 | h1
          · ext; simp [h1]
          · ext; simp [h0, h1]
      right_inv := fun i ↦ by
        rcases eq_or_ne i.val 0 with h0 | h0
        · ext; simp [h0]
        · rcases eq_or_ne i.val 1 with h1 | h1
          · ext; simp [h1]
          · ext; simp [h0, h1] },
      fun i ↦ by
        rcases eq_or_ne i.val 0 with h0 | h0
        · have hi : i = ⟨0, by simp⟩ := Fin.ext h0
          subst hi; rfl
        · rcases eq_or_ne i.val 1 with h1 | h1
          · have hi : i = ⟨1, by simp⟩ := Fin.ext h1
            subst hi; rfl
          · cases i with | mk n hn =>
            match n with
            | 0 => exact absurd rfl h0
            | 1 => exact absurd rfl h1
            | k + 2 =>
              have hne0 : k + 2 ≠ 0 := by omega
              have hne1 : k + 2 ≠ 1 := by omega
              change (y :: x :: l).get ⟨k + 2, hn⟩ =
                (x :: y :: l).get (if h0' : k + 2 = 0 then ⟨1, by simp⟩
                  else if h1' : k + 2 = 1 then ⟨0, by simp⟩ else ⟨k + 2, hn⟩)
              simp only [hne0, hne1, ↓reduceDIte]; rfl⟩
  | @trans l₁ l₂ l₃ _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁
    obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i ↦ (he₁ i).trans (he₂ (e₁ i))⟩

/-- Disjoint union of a finite multiset of unlabeled trees $\tau \in \mathcal{T}_{\text{scalar}}$,
producing an unlabeled scalar forest $\rho \in \mathcal{F}_{\text{scalar}}$. -/
def disjointUnionTreeMultiset (M : Multiset UnlabeledTree) : UnlabeledForest :=
  Quot.liftOn M (fun L ↦ disjointUnionTreeFamily (fun i : Fin L.length ↦ L.get i)) <| by
    intro L₁ L₂ hperm
    obtain ⟨e, he⟩ := list_perm_exists_equiv_tree hperm
    refine Subtype.ext (Quotient.sound ?_)
    exact scalarDiagram_disjointUnion_reindex e fun r ↦ by
      dsimp only
      rw [he r]; exact ScalarDiagram.Iso.refl _

theorem disjointUnionTreeMultiset_coe (L : List UnlabeledTree) :
    disjointUnionTreeMultiset (L : Multiset UnlabeledTree) =
      disjointUnionTreeFamily (fun i : Fin L.length ↦ L.get i) := by
  rfl

private def componentSubdiagram (a : ScalarDiagram)
    (S : Finset (Fin a.numVerts)) (hS : S ∈ componentsFinset a.allEdges) : ScalarDiagram :=
  have hne : S.Nonempty := by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hS
    exact ⟨v, mem_compOf_self a.allEdges v⟩
  let eS : { v : Fin a.numVerts // v ∈ S } ≃ Fin S.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let mapV : Fin a.numVerts → Fin S.card :=
    fun v ↦ if hv : v ∈ S then eS ⟨v, hv⟩ else eS ⟨hne.choose, hne.choose_spec⟩
  { numVerts := S.card
    edges1 := (edgesIn S a.edges1).map (Sym2.map mapV)
    edges2 := (edgesIn S a.edges2).map (Sym2.map mapV)
    no_isolated := by
      intro x
      obtain ⟨⟨v, hvS⟩, hvx⟩ := eS.surjective x
      obtain ⟨e, he, hve⟩ := a.no_isolated v
      have hall : ∀ y ∈ e, y ∈ S :=
        all_mem_of_mem_component (compOf_closed hS) he hvS hve
      have hmapv : mapV v = x := by dsimp only [mapV]; simp only [hvS, ↓reduceDIte, hvx]
      refine ⟨e.map mapV, ?_, Sym2.mem_map.mpr ⟨v, hve, hmapv⟩⟩
      rcases Multiset.mem_add.mp he with h1 | h2
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _
          (mem_edgesIn_iff.mpr ⟨h1, hall⟩)))
      · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _
          (mem_edgesIn_iff.mpr ⟨h2, hall⟩))) }

private theorem componentSubdiagram_isTree (a : ScalarDiagram) (ha : a.IsForest)
    (S : Finset (Fin a.numVerts)) (hS : S ∈ componentsFinset a.allEdges) :
    (componentSubdiagram a S hS).IsTree := by
  classical
  have hne : S.Nonempty := by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hS
    exact ⟨v, mem_compOf_self a.allEdges v⟩
  let eS : { v : Fin a.numVerts // v ∈ S } ≃ Fin S.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let mapV : Fin a.numVerts → Fin S.card :=
    fun v ↦ if hv : v ∈ S then eS ⟨v, hv⟩ else eS ⟨hne.choose, hne.choose_spec⟩
  let invV : Fin S.card → Fin a.numVerts := fun y ↦ (eS.symm y).1
  have hmap_inv : ∀ y : Fin S.card, mapV (invV y) = y := fun y ↦ by
    dsimp only [mapV, invV]; simp [(eS.symm y).2]
  have hinv_map : ∀ v ∈ S, invV (mapV v) = v := fun v hv ↦ by
    dsimp only [mapV, invV]; simp [hv]
  have hinv_inj : Function.Injective invV := fun y₁ y₂ h ↦ eS.symm.injective (Subtype.ext h)
  have hmap_inj_S : ∀ x ∈ S, ∀ y ∈ S, mapV x = mapV y → x = y := fun x hx y hy h ↦ by
    rw [← hinv_map x hx, ← hinv_map y hy, h]
  let sub := componentSubdiagram a S hS
  have hp : sub.IsProper := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [sub, componentSubdiagram]
      rw [ha.1.1]; simp [edgesIn_eq]
      rfl
    · dsimp only [sub, componentSubdiagram]
      have hnd : (edgesIn S a.edges1).Nodup := by
        simp only [edgesIn_eq]; convert ha.1.2.1.filter _
      exact hnd.map_on fun e₁ he₁ e₂ he₂ hEq ↦ by
        have hS1 := (mem_edgesIn_iff.mp he₁).2
        have hS2 := (mem_edgesIn_iff.mp he₂).2
        have hinv_eq : ∀ e : Sym2 (Fin a.numVerts),
            (∀ v ∈ e, v ∈ S) → (e.map mapV).map invV = e := by
          intro e heS
          induction e using Sym2.ind with | _ x y =>
          simp only [Sym2.map_mk, hinv_map x (heS _ (Sym2.mem_mk_left _ _)),
            hinv_map y (heS _ (Sym2.mem_mk_right _ _))]
        rw [← hinv_eq e₁ hS1, ← hinv_eq e₂ hS2, hEq]
    · intro e he hdiag
      obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp he
      obtain ⟨he₀1, he₀S⟩ := mem_edgesIn_iff.mp he₀
      induction e₀ using Sym2.ind with | _ x y =>
      have hxy := hmap_inj_S x (he₀S _ (Sym2.mem_mk_left _ _))
        y (he₀S _ (Sym2.mem_mk_right _ _)) (Sym2.mk_isDiag_iff.mp hdiag)
      exact ha.1.2.2 s(x, y) he₀1 (by rw [hxy]; exact Sym2.mk_isDiag_iff.mpr rfl)
  let hhom : sub.underlyingGraph →g a.underlyingGraph :=
    { toFun := invV
      map_rel' := by
        intro y₁ y₂ hy
        have h1 : s(y₁, y₂) ∈ sub.edges1 := by
          rcases Multiset.mem_add.mp hy.2 with h | h
          · exact h
          · rw [hp.1] at h; exact False.elim (Multiset.notMem_zero _ h)
        obtain ⟨e₀, he₀, heq⟩ := Multiset.mem_map.mp h1
        obtain ⟨he₀1, he₀S⟩ := mem_edgesIn_iff.mp he₀
        have he_inv : (s(y₁, y₂) : Sym2 (Fin S.card)).map invV = e₀ := by
          change (s(y₁, y₂) : Sym2 (Fin sub.numVerts)).map invV = e₀
          rw [← heq, Sym2.map_map]
          induction e₀ using Sym2.ind with | _ x z =>
          change s(invV (mapV x), invV (mapV z)) = s(x, z)
          rw [hinv_map x (he₀S _ (Sym2.mem_mk_left _ _)),
            hinv_map z (he₀S _ (Sym2.mem_mk_right _ _))]
        change s(invV y₁, invV y₂) = e₀ at he_inv
        refine ⟨fun hEq ↦ hy.1 (hinv_inj hEq), Multiset.mem_add.mpr (Or.inl ?_)⟩
        rw [he_inv]; exact he₀1 }
  have hadj_map : ∀ x z, x ∈ S → z ∈ S → a.underlyingGraph.Adj x z →
      sub.underlyingGraph.Adj (mapV x) (mapV z) := by
    intro x z hx hz hxz
    refine ⟨fun hEq ↦ hxz.1 (hmap_inj_S x hx z hz hEq), Multiset.mem_add.mpr (Or.inl ?_)⟩
    have he1 := (scalarDiagram_isForest_edges1_iff ha).mp hxz
    have hall : ∀ w ∈ s(x, z), w ∈ S := fun w hw ↦ by
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
    exact Multiset.mem_map_of_mem _ (mem_edgesIn_iff.mpr ⟨he1, hall⟩)
  have hconn : sub.underlyingGraph.Connected := by
    have : Nonempty (Fin sub.numVerts) := ⟨eS ⟨hne.choose, hne.choose_spec⟩⟩
    refine SimpleGraph.Connected.mk fun y₁ y₂ ↦ ?_
    obtain ⟨w₀, _, hw₀⟩ := Finset.mem_image.mp hS
    have hr : (simpleGraphOfEdges a.allEdges).Reachable (invV y₁) (invV y₂) := by
      have h1 : (invV y₁) ∈ compOf a.allEdges w₀ := hw₀ ▸ (eS.symm y₁).2
      have h2 : (invV y₂) ∈ compOf a.allEdges w₀ := hw₀ ▸ (eS.symm y₂).2
      exact (mem_compOf_iff.mp h1).symm.trans (mem_compOf_iff.mp h2)
    obtain ⟨p⟩ := hr
    have hwalk : ∀ {u v : Fin a.numVerts} (q : (simpleGraphOfEdges a.allEdges).Walk u v),
        u ∈ S → sub.underlyingGraph.Reachable (mapV u) (mapV v) := by
      intro u v q
      induction q with
      | nil => intro _; exact SimpleGraph.Reachable.refl _
      | @cons b c d hbc tail ih =>
        intro hbS
        have hcS : c ∈ S := by
          rw [← hw₀] at hbS ⊢
          exact mem_compOf_iff.mpr ((mem_compOf_iff.mp hbS).trans hbc.reachable)
        exact (hadj_map b c hbS hcS hbc).reachable.trans (ih hcS)
    have hr' := hwalk p (eS.symm y₁).2
    rwa [hmap_inv y₁, hmap_inv y₂] at hr'
  have hacyc : sub.underlyingGraph.IsAcyclic := fun _ c hc ↦
    ha.2 (c.map hhom) (hc.map (f := hhom) fun x y h ↦ hinv_inj h)
  exact ⟨hp, ⟨hconn, hacyc⟩⟩

private theorem componentSubdiagram_iso_of_iso {a b : ScalarDiagram}
    (f : ScalarDiagram.Iso a b)
    (SA : Finset (Fin a.numVerts)) (hSA : SA ∈ componentsFinset a.allEdges)
    (SB : Finset (Fin b.numVerts)) (hSB : SB ∈ componentsFinset b.allEdges)
    (himg : SA.image f.toEquiv = SB) :
    Nonempty (ScalarDiagram.Iso (componentSubdiagram a SA hSA)
      (componentSubdiagram b SB hSB)) := by
  classical
  have hneA : SA.Nonempty := by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hSA; exact ⟨v, mem_compOf_self a.allEdges v⟩
  have hneB : SB.Nonempty := by
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hSB; exact ⟨w, mem_compOf_self b.allEdges w⟩
  have hf_mem : ∀ v, v ∈ SA ↔ f.toEquiv v ∈ SB := by
    intro v
    rw [← himg, Finset.mem_image]
    exact ⟨fun hv ↦ ⟨v, hv, rfl⟩, fun ⟨u, hu, heq⟩ ↦ f.toEquiv.injective heq ▸ hu⟩
  let eA : { v // v ∈ SA } ≃ Fin SA.card := Fintype.equivFinOfCardEq (Fintype.card_coe SA)
  let eB : { w // w ∈ SB } ≃ Fin SB.card := Fintype.equivFinOfCardEq (Fintype.card_coe SB)
  let eSub : { v // v ∈ SA } ≃ { w // w ∈ SB } :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨f.toEquiv v, (hf_mem v).mp hv⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨f.toEquiv.symm w, (hf_mem _).mpr (by simpa using hw)⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (f.toEquiv.symm_apply_apply v)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (f.toEquiv.apply_symm_apply w) }
  let eTot : Fin SA.card ≃ Fin SB.card := (eA.symm.trans eSub).trans eB
  let mapA : Fin a.numVerts → Fin SA.card :=
    fun v ↦ if hv : v ∈ SA then eA ⟨v, hv⟩ else eA ⟨hneA.choose, hneA.choose_spec⟩
  let mapB : Fin b.numVerts → Fin SB.card :=
    fun w ↦ if hw : w ∈ SB then eB ⟨w, hw⟩ else eB ⟨hneB.choose, hneB.choose_spec⟩
  have hcomp : ∀ v ∈ SA, eTot (mapA v) = mapB (f.toEquiv v) := fun v hv ↦ by
    have hfv := (hf_mem v).mp hv
    dsimp only [mapA, mapB]
    simp only [hv, hfv, ↓reduceDIte]
    simp [eTot, eSub]
  refine ⟨{
    toEquiv := eTot
    map_edges1 := by
      dsimp only [componentSubdiagram]
      rw [Multiset.map_map, ← f.map_edges1, ← edgesIn_map_equiv f.toEquiv hf_mem a.edges1,
        Multiset.map_map]
      refine Multiset.map_congr rfl fun e he ↦ ?_
      have heS := (mem_edgesIn_iff.mp he).2
      induction e using Sym2.ind with | _ x y =>
      change s(eTot (mapA x), eTot (mapA y)) = s(mapB (f.toEquiv x), mapB (f.toEquiv y))
      rw [hcomp x (heS _ (Sym2.mem_mk_left _ _)), hcomp y (heS _ (Sym2.mem_mk_right _ _))]
    map_edges2 := by
      dsimp only [componentSubdiagram]
      rw [Multiset.map_map, ← f.map_edges2, ← edgesIn_map_equiv f.toEquiv hf_mem a.edges2,
        Multiset.map_map]
      refine Multiset.map_congr rfl fun e he ↦ ?_
      have heS := (mem_edgesIn_iff.mp he).2
      induction e using Sym2.ind with | _ x y =>
      change s(eTot (mapA x), eTot (mapA y)) = s(mapB (f.toEquiv x), mapB (f.toEquiv y))
      rw [hcomp x (heS _ (Sym2.mem_mk_left _ _)), hcomp y (heS _ (Sym2.mem_mk_right _ _))] }⟩

private def componentMultiset (a : ScalarDiagram) (ha : a.IsForest) : Multiset UnlabeledTree :=
  (componentsFinset a.allEdges).attach.val.map fun ⟨S, hS⟩ ↦
    ⟨ScalarFourierDiagram.mk (componentSubdiagram a S hS), componentSubdiagram_isTree a ha S hS⟩

private lemma componentMultiset_eq_of_iso {a b : ScalarDiagram} (ha : a.IsForest)
    (hb : b.IsForest) (f : ScalarDiagram.Iso a b) :
    componentMultiset a ha = componentMultiset b hb := by
  classical
  have hcomp_img : ∀ v : Fin a.numVerts,
      (compOf a.allEdges v).image f.toEquiv = compOf b.allEdges (f.toEquiv v) := by
    intro v
    ext w
    rw [Finset.mem_image, mem_compOf_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact simpleGraph_reachable_map (H := simpleGraphOfEdges b.allEdges) f.toEquiv
        (fun x y hxy ↦ by
          refine ⟨fun hEq ↦ hxy.1 (f.toEquiv.injective hEq), ?_⟩
          dsimp only [ScalarDiagram.allEdges_eq] at hxy ⊢
          rw [← f.map_edges1, ← f.map_edges2, ← Multiset.map_add]
          exact Multiset.mem_map_of_mem _ hxy.2) (mem_compOf_iff.mp hu)
    · intro hr
      refine ⟨f.toEquiv.symm w, mem_compOf_iff.mpr ?_, f.toEquiv.apply_symm_apply w⟩
      have hback : (simpleGraphOfEdges a.allEdges).Reachable
          (f.toEquiv.symm (f.toEquiv v)) (f.toEquiv.symm w) :=
        simpleGraph_reachable_map f.toEquiv.symm (fun p q hpq ↦ by
          refine ⟨fun hEq ↦ hpq.1 (f.toEquiv.symm.injective hEq), ?_⟩
          dsimp only [ScalarDiagram.allEdges_eq] at hpq ⊢
          rw [← f.map_edges1, ← f.map_edges2, ← Multiset.map_add] at hpq
          obtain ⟨ed, hed, heq⟩ := Multiset.mem_map.mp hpq.2
          have hsym : ed = s(f.toEquiv.symm p, f.toEquiv.symm q) := by
            apply Sym2.map.injective f.toEquiv.injective
            rw [heq, Sym2.map_mk, f.toEquiv.apply_symm_apply, f.toEquiv.apply_symm_apply]
          rwa [← hsym]) hr
      simpa using hback
  let φ : { S // S ∈ componentsFinset a.allEdges } → { T // T ∈ componentsFinset b.allEdges } :=
    fun ⟨S, hS⟩ ↦ ⟨S.image f.toEquiv, by
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hS
      exact Finset.mem_image.mpr ⟨f.toEquiv v, Finset.mem_univ _, (hcomp_img v).symm⟩⟩
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · intro ⟨S₁, _⟩ ⟨S₂, _⟩ h
      refine Subtype.ext (Finset.ext fun v ↦ ?_)
      have hS_eq : S₁.image f.toEquiv = S₂.image f.toEquiv := congrArg Subtype.val h
      have h' : f.toEquiv v ∈ S₁.image f.toEquiv ↔ f.toEquiv v ∈ S₂.image f.toEquiv := by
        rw [hS_eq]
      simpa [Finset.mem_image] using h'
    · intro ⟨T, hT⟩
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hT
      refine ⟨⟨compOf a.allEdges (f.toEquiv.symm w),
        Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, Subtype.ext ?_⟩
      simpa [φ] using hcomp_img (f.toEquiv.symm w)
  let e := Equiv.ofBijective φ hbij
  dsimp only [componentMultiset]
  have heq_attach : (componentsFinset b.allEdges).attach.val =
      ((componentsFinset a.allEdges).attach.val).map e := by
    refine (Multiset.Nodup.ext (Multiset.nodup_attach.mpr (componentsFinset b.allEdges).nodup)
      ((Multiset.nodup_attach.mpr (componentsFinset a.allEdges).nodup).map e.injective)).mpr
      fun y ↦ ?_
    simp only [Multiset.mem_map]
    exact ⟨fun _ ↦ ⟨e.symm y, Multiset.mem_attach _ _, e.apply_symm_apply y⟩,
      fun _ ↦ Multiset.mem_attach _ y⟩
  rw [heq_attach, Multiset.map_map]
  refine Multiset.map_congr rfl fun ⟨S, hS⟩ _ ↦ ?_
  exact Subtype.ext (Quotient.sound (componentSubdiagram_iso_of_iso f S hS _ _ rfl))

/-- Decompose an unlabeled scalar forest $\rho \in \mathcal{F}_{\text{scalar}}$ into its multiset
of connected-component trees $\tau \in \mathcal{T}_{\text{scalar}}$. -/
def UnlabeledForest.components (ρ : UnlabeledForest) : Multiset UnlabeledTree :=
  let a := Quotient.out ρ.1
  have ha : a.IsForest := by
    have h := ρ.2
    rwa [← Quotient.out_eq ρ.1] at h
  componentMultiset a ha

private theorem UnlabeledForest.components_mk (a : ScalarDiagram) (ha : a.IsForest) :
    UnlabeledForest.components ⟨ScalarFourierDiagram.mk a, ha⟩ = componentMultiset a ha := by
  dsimp only [UnlabeledForest.components]
  have ⟨f⟩ := Quotient.exact (Quotient.out_eq (ScalarFourierDiagram.mk a))
  exact componentMultiset_eq_of_iso _ ha f

theorem disjointUnionTreeMultiset_components (ρ : UnlabeledForest) :
    disjointUnionTreeMultiset (UnlabeledForest.components ρ) = ρ := by
  classical
  rcases ρ with ⟨α, hα⟩
  induction α using Quotient.ind with
  | _ a =>
    have ha_for : a.IsForest := hα
    change disjointUnionTreeMultiset
      (UnlabeledForest.components ⟨ScalarFourierDiagram.mk a, ha_for⟩) =
      ⟨ScalarFourierDiagram.mk a, ha_for⟩
    rw [UnlabeledForest.components_mk a ha_for]
    dsimp only [componentMultiset]
    let L := (componentsFinset a.allEdges).attach.val.toList
    have hL : (L : Multiset { S // S ∈ componentsFinset a.allEdges }) =
        (componentsFinset a.allEdges).attach.val := Multiset.coe_toList _
    have hL_nodup : L.Nodup := by
      have hnd : ((componentsFinset a.allEdges).attach.val).Nodup :=
        Multiset.nodup_attach.mpr (componentsFinset a.allEdges).nodup
      rwa [← hL, Multiset.coe_nodup] at hnd
    have hL_mem : ∀ x : { S // S ∈ componentsFinset a.allEdges }, x ∈ L := fun x ↦ by
      rw [← Multiset.mem_coe, hL]; exact Finset.mem_attach _ x
    rw [← hL, Multiset.map_coe, disjointUnionTreeMultiset_coe]
    refine Subtype.ext (Quotient.sound ?_)
    let aSub : Fin L.length → ScalarDiagram := fun p ↦
      componentSubdiagram a (L.get p).1 (L.get p).2
    let fMap : { S // S ∈ componentsFinset a.allEdges } → UnlabeledTree := fun x ↦
      ⟨ScalarFourierDiagram.mk (componentSubdiagram a x.1 x.2),
        componentSubdiagram_isTree a ha_for x.1 x.2⟩
    let eLen : Fin (L.map fMap).length ≃ Fin L.length :=
      { toFun := Fin.cast (List.length_map fMap)
        invFun := Fin.cast (List.length_map fMap).symm
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hiso_fam : ScalarDiagram.Iso (ScalarDiagram.disjointUnion (fun p ↦
        Quotient.out ((L.map fMap).get p).1)) (ScalarDiagram.disjointUnion aSub) := by
      refine Classical.choice (scalarDiagram_disjointUnion_reindex eLen fun p ↦ ?_)
      have hp_eq : ((L.map fMap).get p).1 = ScalarFourierDiagram.mk (aSub (eLen p)) := by
        simp only [List.get_eq_getElem, List.getElem_map, eLen, fMap, aSub]; rfl
      have hq : Quotient.mk ScalarDiagram.isoSetoid (Quotient.out ((L.map fMap).get p).1) =
          Quotient.mk ScalarDiagram.isoSetoid (aSub (eLen p)) := by
        rw [Quotient.out_eq, hp_eq]; rfl
      exact Classical.choice (Quotient.exact hq)
    suffices hmain : Nonempty (ScalarDiagram.Iso (ScalarDiagram.disjointUnion aSub) a) from
      ⟨hiso_fam.trans (Classical.choice hmain)⟩
    have hpart_v : ∀ v : Fin a.numVerts, ∃! p : Fin L.length, v ∈ (L.get p).1 := by
      intro v
      have hv_mem : compOf a.allEdges v ∈ componentsFinset a.allEdges :=
        Finset.mem_image_of_mem _ (Finset.mem_univ v)
      obtain ⟨p, hp⟩ := List.mem_iff_get.mp (hL_mem ⟨compOf a.allEdges v, hv_mem⟩)
      refine ⟨p, ?_, fun q hqv ↦ ?_⟩
      · dsimp only; rw [hp]; exact mem_compOf_self a.allEdges v
      · dsimp only at hqv
        have hqS := (L.get q).2
        have hEq : (L.get q).1 = compOf a.allEdges v := by
          obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hqS
          rw [← hw] at hqv ⊢
          exact (compOf_eq_of_mem hqv).symm
        exact hL_nodup.get_inj_iff.mp (Subtype.ext (hEq.trans (congrArg Subtype.val hp).symm))
    let eS (p : Fin L.length) : { v : Fin a.numVerts // v ∈ (L.get p).1 } ≃ Fin (L.get p).1.card :=
      Fintype.equivFinOfCardEq (Fintype.card_coe _)
    let eSig : (Σ p : Fin L.length, Fin (aSub p).numVerts) ≃ Fin a.numVerts :=
      Equiv.ofBijective (fun ⟨p, y⟩ ↦ ((eS p).symm y).1) (by
        refine ⟨?_, ?_⟩
        · rintro ⟨p₁, y₁⟩ ⟨p₂, y₂⟩ hEq
          dsimp only at hEq
          have hp : p₁ = p₂ :=
            (hpart_v ((eS p₁).symm y₁).1).unique ((eS p₁).symm y₁).2 (hEq ▸ ((eS p₂).symm y₂).2)
          subst hp
          exact Sigma.ext rfl (heq_of_eq ((eS p₁).symm.injective (Subtype.ext hEq)))
        · intro v
          obtain ⟨p, hvp, _⟩ := hpart_v v
          exact ⟨⟨p, eS p ⟨v, hvp⟩⟩, by simp⟩)
    let eVert : (Σ p : Fin L.length, Fin (aSub p).numVerts) ≃
        Fin (∑ p : Fin L.length, (aSub p).numVerts) :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
    let eTot : Fin (ScalarDiagram.disjointUnion aSub).numVerts ≃ Fin a.numVerts :=
      eVert.symm.trans eSig
    have hcomp : ∀ (p : Fin L.length) (v : Fin a.numVerts) (hv : v ∈ (L.get p).1),
        eTot (scalarDisjointUnionIncl aSub p (eS p ⟨v, hv⟩)) = v := fun p v hv ↦ by
      change eSig (eVert.symm (eVert ⟨p, eS p ⟨v, hv⟩⟩)) = v
      rw [eVert.symm_apply_apply]
      change ((eS p).symm (eS p ⟨v, hv⟩)).1 = v
      simp
    have he1_part : ∀ e ∈ a.edges1, ∃! p : Fin L.length, ∀ v ∈ e, v ∈ (L.get p).1 := by
      intro e he
      induction e using Sym2.ind with | _ c d =>
      obtain ⟨p, hcp, hcp_uniq⟩ := hpart_v c
      have hall : ∀ v ∈ s(c, d), v ∈ (L.get p).1 :=
        all_mem_of_mem_component (compOf_closed (L.get p).2)
          (Multiset.mem_add.mpr (Or.inl he)) hcp (Sym2.mem_mk_left _ _)
      exact ⟨p, hall, fun q hq ↦ hcp_uniq q (hq c (Sym2.mem_mk_left _ _))⟩
    refine ⟨{
      toEquiv := eTot
      map_edges1 := by
        change (∑ p : Fin L.length,
          (aSub p).edges1.map (Sym2.map (scalarDisjointUnionIncl aSub p))).map
          (Sym2.map eTot) = a.edges1
        rw [multiset_map_finset_sum]
        have hstep : ∀ p : Fin L.length,
            ((aSub p).edges1.map (Sym2.map (scalarDisjointUnionIncl aSub p))).map
              (Sym2.map eTot) = edgesIn (L.get p).1 a.edges1 := by
          intro p
          rw [Multiset.map_map]
          have hne_p : (L.get p).1.Nonempty := by
            obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (L.get p).2
            exact ⟨v, hv ▸ mem_compOf_self a.allEdges v⟩
          obtain ⟨v₀, hv₀⟩ := hne_p
          let f : Fin a.numVerts → Fin (aSub p).numVerts :=
            fun v ↦ if hv : v ∈ (L.get p).1 then eS p ⟨v, hv⟩ else eS p ⟨v₀, hv₀⟩
          have hf_eq : ∀ (v : Fin a.numVerts) (hv : v ∈ (L.get p).1),
              f v = eS p ⟨v, hv⟩ := fun v hv ↦ by
            dsimp only [f]; simp only [hv, ↓reduceDIte]; rfl
          have hsub_e1 : (aSub p).edges1 = (edgesIn (L.get p).1 a.edges1).map (Sym2.map f) := by
            dsimp only [aSub, componentSubdiagram, f]
            refine Multiset.map_congr rfl fun e he ↦ ?_
            have heS := (mem_edgesIn_iff.mp he).2
            induction e using Sym2.ind with | _ x y =>
            have hx := heS x (Sym2.mem_mk_left _ _)
            have hy := heS y (Sym2.mem_mk_right _ _)
            simp only [Sym2.map_mk, hx, hy, ↓reduceDIte]
            rfl
          rw [hsub_e1]
          refine (Multiset.map_map _ _ _).trans ?_
          refine (Multiset.map_congr rfl fun e he ↦ ?_).trans (Multiset.map_id' _)
          have heS := (mem_edgesIn_iff.mp he).2
          induction e using Sym2.ind with | _ x y =>
          have hx := heS x (Sym2.mem_mk_left _ _)
          have hy := heS y (Sym2.mem_mk_right _ _)
          simp only [Function.comp_apply, Sym2.map_mk]
          rw [hf_eq x hx, hf_eq y hy, hcomp p x hx, hcomp p y hy]
        rw [Finset.sum_congr rfl fun p _ ↦ hstep p]
        clear hstep hcomp eTot eVert eSig
        ext e
        rw [multiset_count_finset_sum]
        by_cases he : e ∈ a.edges1
        · obtain ⟨p₀, hp₀, hp₀_uniq⟩ := he1_part e he
          rw [Finset.sum_eq_single p₀]
          · rw [count_edgesIn_of_mem hp₀]
          · intro q _ hqp
            exact Multiset.count_eq_zero.mpr fun hm ↦
              hqp (hp₀_uniq q (mem_edgesIn_iff.mp hm).2)
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        · have hz : ∀ p : Fin L.length, (edgesIn (L.get p).1 a.edges1).count e = 0 := fun p ↦
            Multiset.count_eq_zero.mpr fun hm ↦ he (mem_edgesIn_iff.mp hm).1
          rw [Finset.sum_eq_zero fun p _ ↦ hz p, Multiset.count_eq_zero.mpr he]
      map_edges2 := by
        dsimp only [ScalarDiagram.disjointUnion_edges2, aSub, componentSubdiagram]
        simp [ha_for.1.1, edgesIn_eq] }⟩

theorem components_disjointUnionTreeMultiset (M : Multiset UnlabeledTree) :
    UnlabeledForest.components (disjointUnionTreeMultiset M) = M := by
  classical
  induction M using Quot.ind with
  | _ L =>
  change UnlabeledForest.components (disjointUnionTreeMultiset (L : Multiset UnlabeledTree)) = L
  rw [disjointUnionTreeMultiset_coe]
  dsimp only [disjointUnionTreeFamily]
  let a : Fin L.length → ScalarDiagram := fun p ↦ Quotient.out (L.get p).1
  have ha : ∀ p, (a p).IsTree := fun p ↦ by
    have h := (L.get p).2
    rwa [← Quotient.out_eq (L.get p).1] at h
  let G := ScalarDiagram.disjointUnion a
  have hG : G.IsForest := disjointUnion_trees_isForest a ha
  rw [UnlabeledForest.components_mk G hG]
  let eVert : (Σ j : Fin L.length, Fin (a j).numVerts) ≃
      Fin (∑ j : Fin L.length, (a j).numVerts) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  have heVert_incl : ∀ (p : Fin L.length) (u : Fin (a p).numVerts),
      eVert.symm (scalarDisjointUnionIncl a p u) = ⟨p, u⟩ := fun p u ↦
    eVert.symm_apply_apply ⟨p, u⟩
  have hcomp_p : ∀ (p : Fin L.length) (u : Fin (a p).numVerts),
      compOf G.allEdges (scalarDisjointUnionIncl a p u) =
        Finset.univ.image (scalarDisjointUnionIncl a p) := by
    intro p u
    ext w
    rw [mem_compOf_iff, Finset.mem_image]
    constructor
    · intro hr
      obtain ⟨q⟩ := hr
      have hsame : ∀ {x y : Fin G.numVerts},
          (simpleGraphOfEdges G.allEdges).Walk x y → (eVert.symm x).1 = (eVert.symm y).1 := by
        intro x y q'
        induction q' with
        | nil => rfl
        | @cons b c _ hbc _ ih =>
          refine Eq.trans ?_ ih
          have he1 : s(b, c) ∈ G.edges1 := by
            rcases Multiset.mem_add.mp hbc.2 with h1 | h2
            · exact h1
            · rw [hG.1.1] at h2; exact False.elim (Multiset.notMem_zero _ h2)
          dsimp only [G, ScalarDiagram.disjointUnion_edges1] at he1
          obtain ⟨r, _, her⟩ := Multiset.mem_sum.mp he1
          obtain ⟨ed, _, hed⟩ := Multiset.mem_map.mp her
          induction ed using Sym2.ind with | _ x₁ x₂ =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at hed
          rcases hed with ⟨hb, hc⟩ | ⟨hc, hb⟩
          · rw [← hb, ← hc, heVert_incl, heVert_incl]
          · rw [← hb, ← hc, heVert_incl, heVert_incl]
      have hp_eq : p = (eVert.symm w).1 := by
        have := hsame q
        rwa [heVert_incl] at this
      cases h : eVert.symm w with | mk r_w uw =>
      rw [h] at hp_eq; dsimp only at hp_eq; subst hp_eq
      refine ⟨uw, Finset.mem_univ _, ?_⟩
      change eVert ⟨p, uw⟩ = w
      rw [← h, eVert.apply_symm_apply]
    · rintro ⟨v, _, rfl⟩
      exact simpleGraph_reachable_map (H := simpleGraphOfEdges G.allEdges)
        (scalarDisjointUnionIncl a p) (fun x y hxy ↦ by
          have he1 := (scalarDiagram_isForest_edges1_iff ⟨(ha p).1, (ha p).2.isAcyclic⟩).mp hxy
          exact ⟨fun hEq ↦ hxy.ne ((scalarDisjointUnionIncl a p).injective hEq),
            Multiset.mem_add.mpr (Or.inl (Multiset.mem_sum.mpr ⟨p, Finset.mem_univ _,
              Multiset.mem_map.mpr ⟨s(x, y), he1, rfl⟩⟩))⟩)
        ((ha p).2.connected u v)
  let u₀Of (p : Fin L.length) : Fin (a p).numVerts :=
    Classical.choice (ha p).2.connected.nonempty
  let fComp : Fin L.length → { S // S ∈ componentsFinset G.allEdges } := fun p ↦
    ⟨Finset.univ.image (scalarDisjointUnionIncl a p), by
      rw [← hcomp_p p (u₀Of p)]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hbij : Function.Bijective fComp := by
    refine ⟨?_, ?_⟩
    · intro p₁ p₂ hEq
      have hEq' : Finset.univ.image (scalarDisjointUnionIncl a p₁) =
          Finset.univ.image (scalarDisjointUnionIncl a p₂) := congrArg Subtype.val hEq
      have hmem : scalarDisjointUnionIncl a p₁ (u₀Of p₁) ∈
          Finset.univ.image (scalarDisjointUnionIncl a p₂) := by
        rw [← hEq']
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hmem
      exact (congrArg Sigma.fst (eVert.injective hv)).symm
    · intro ⟨S, hS⟩
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hS
      let p := (eVert.symm w).1
      let u := (eVert.symm w).2
      refine ⟨p, Subtype.ext ?_⟩
      change Finset.univ.image (scalarDisjointUnionIncl a p) = compOf G.allEdges w
      have hw : scalarDisjointUnionIncl a p u = w := eVert.apply_symm_apply w
      rw [← hw]; exact (hcomp_p p u).symm
  let eComp := Equiv.ofBijective fComp hbij
  have hattach_eq : (componentsFinset G.allEdges).attach.val =
      (Multiset.ofList (List.finRange L.length)).map eComp := by
    refine (Multiset.Nodup.ext (Multiset.nodup_attach.mpr (componentsFinset G.allEdges).nodup)
      ((Multiset.coe_nodup.mpr (List.nodup_finRange L.length)).map eComp.injective)).mpr fun x ↦ ?_
    simp only [Multiset.mem_map, Multiset.mem_coe, List.mem_finRange, true_and]
    exact ⟨fun _ ↦ ⟨eComp.symm x, eComp.apply_symm_apply x⟩,
      fun _ ↦ Multiset.mem_attach _ x⟩
  dsimp only [componentMultiset]
  rw [hattach_eq, Multiset.map_map]
  have hL_eq : (L : Multiset UnlabeledTree) =
      (Multiset.ofList (List.finRange L.length)).map (fun p ↦ L.get p) := by
    have hlist : L = (List.finRange L.length).map (fun p ↦ L.get p) :=
      List.ext_get (by simp) fun i _ _ ↦ by simp
    conv_lhs => rw [hlist]
    exact (Multiset.map_coe _ _).symm
  rw [hL_eq]
  refine Multiset.map_congr rfl fun p _ ↦ ?_
  dsimp only [Function.comp_apply]
  refine Subtype.ext ?_
  let S := (eComp p).1
  have hS := (eComp p).2
  have hsub_iso : Nonempty (ScalarDiagram.Iso (a p) (componentSubdiagram G S hS)) := by
    have hneS : S.Nonempty := ⟨scalarDisjointUnionIncl a p (u₀Of p),
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    let eS : { w // w ∈ S } ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
    let eTot : Fin (a p).numVerts ≃ Fin S.card :=
      (Equiv.ofBijective
        (fun u : Fin (a p).numVerts ↦
          (⟨scalarDisjointUnionIncl a p u,
            Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : { w // w ∈ S }))
        ⟨fun u₁ u₂ h ↦ (scalarDisjointUnionIncl a p).injective (congrArg Subtype.val h),
         fun ⟨w, hw⟩ ↦ by
           obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hw
           exact ⟨u, Subtype.ext hu⟩⟩).trans eS
    let mapV : Fin G.numVerts → Fin S.card :=
      fun w ↦ if hw : w ∈ S then eS ⟨w, hw⟩ else eS ⟨hneS.choose, hneS.choose_spec⟩
    have hcomp_v : ∀ u : Fin (a p).numVerts,
        mapV (scalarDisjointUnionIncl a p u) = eTot u := fun u ↦ by
      have hu : scalarDisjointUnionIncl a p u ∈ S :=
        Finset.mem_image_of_mem _ (Finset.mem_univ _)
      dsimp only [mapV]
      simp only [hu, ↓reduceDIte]
      rfl
    have hedges_eq : (a p).edges1.map (Sym2.map (scalarDisjointUnionIncl a p)) =
        edgesIn S G.edges1 := by
      ext e
      by_cases he : ∃ e₀ ∈ (a p).edges1, e₀.map (scalarDisjointUnionIncl a p) = e
      · obtain ⟨e₀, he₀, rfl⟩ := he
        have hallS : ∀ v ∈ e₀.map (scalarDisjointUnionIncl a p), v ∈ S := fun v hv ↦ by
          obtain ⟨u, _, rfl⟩ := Sym2.mem_map.mp hv
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        rw [count_edgesIn_of_mem hallS]
        have heG : e₀.map (scalarDisjointUnionIncl a p) ∈ G.edges1 :=
          Multiset.mem_sum.mpr ⟨p, Finset.mem_univ _, Multiset.mem_map_of_mem _ he₀⟩
        have hndA : ((a p).edges1.map (Sym2.map (scalarDisjointUnionIncl a p))).Nodup :=
          (multiset_nodup_map_iff
            (Sym2.map.injective (scalarDisjointUnionIncl a p).injective) _).mpr (ha p).1.2.1
        rw [(Multiset.nodup_iff_count_eq_one.mp hndA) _ (Multiset.mem_map_of_mem _ he₀),
          (Multiset.nodup_iff_count_eq_one.mp hG.1.2.1) _ heG]
      · push Not at he
        have hcL : ((a p).edges1.map (Sym2.map (scalarDisjointUnionIncl a p))).count e = 0 :=
          Multiset.count_eq_zero.mpr fun hm ↦ by
            obtain ⟨e₀, he₀, hEq⟩ := Multiset.mem_map.mp hm; exact he e₀ he₀ hEq
        have hcR : (edgesIn S G.edges1).count e = 0 := by
          refine Multiset.count_eq_zero.mpr fun hm ↦ ?_
          obtain ⟨heG, heS⟩ := mem_edgesIn_iff.mp hm
          dsimp only [G, ScalarDiagram.disjointUnion_edges1] at heG
          obtain ⟨q, _, hq⟩ := Multiset.mem_sum.mp heG
          obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp hq
          induction e₀ using Sym2.ind with | _ x y =>
          have hmx := heS _ (sym2_mem_map_of_mem (Sym2.mem_mk_left _ _))
          obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hmx
          have hqp : q = p := (congrArg Sigma.fst (eVert.injective hz)).symm
          subst hqp; exact he s(x, y) he₀ rfl
        rw [hcL, hcR]
    refine ⟨{
      toEquiv := eTot
      map_edges1 := by
        change (a p).edges1.map (Sym2.map eTot) = (edgesIn S G.edges1).map (Sym2.map mapV)
        rw [← hedges_eq, Multiset.map_map]
        refine Multiset.map_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with | _ x y =>
        simp only [Function.comp_apply, Sym2.map_mk, hcomp_v]
      map_edges2 := by
        have hG2 : G.edges2 = 0 := hG.1.1
        simp [componentSubdiagram, (ha p).1.1, hG2, edgesIn_eq] }⟩
  exact (Quotient.sound hsub_iso).symm.trans (Quotient.out_eq (L.get p).1)

theorem UnlabeledForest.components_single (τ : UnlabeledTree) :
    UnlabeledForest.components ⟨τ.1, τ.2.isForest⟩ = {τ} := by
  have h1 : disjointUnionTreeMultiset ({τ} : Multiset UnlabeledTree) = ⟨τ.1, τ.2.isForest⟩ := by
    have hcoe : ({τ} : Multiset UnlabeledTree) = ([τ] : List UnlabeledTree) := rfl
    rw [hcoe, disjointUnionTreeMultiset_coe]
    refine Subtype.ext ?_
    dsimp only [disjointUnionTreeFamily]
    rw [← Quotient.out_eq τ.1]
    refine Quotient.sound ?_
    let a := Quotient.out τ.1
    have hfun : (fun r : Fin 1 ↦ Quotient.out (([τ] : List UnlabeledTree).get r).1) =
        fun _ : Fin 1 ↦ a := funext fun r ↦ by rw [Fin.eq_zero r]; rfl
    change Nonempty (ScalarDiagram.Iso
      (ScalarDiagram.disjointUnion
        (fun r : Fin 1 ↦ Quotient.out (([τ] : List UnlabeledTree).get r).1))
      a)
    rw [hfun]
    let eVert : (Σ _ : Fin 1, Fin a.numVerts) ≃ Fin (∑ _ : Fin 1, a.numVerts) :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
    let eTot : Fin (∑ _ : Fin 1, a.numVerts) ≃ Fin a.numVerts :=
      { toFun := fun y ↦ (eVert.symm y).2
        invFun := fun x ↦ eVert ⟨0, x⟩
        left_inv := fun y ↦ by
          dsimp only
          have hpair : (⟨0, (eVert.symm y).2⟩ : Σ _ : Fin 1, Fin a.numVerts) = eVert.symm y := by
            cases h : eVert.symm y with | mk i u =>
            have hi : i = 0 := Subsingleton.elim _ _
            subst hi; rfl
          rw [hpair, eVert.apply_symm_apply]
        right_inv := fun x ↦ by simp }
    have hcomp : ∀ u : Fin a.numVerts,
        eTot (scalarDisjointUnionIncl (fun _ : Fin 1 ↦ a) 0 u) = u := fun u ↦ by
      change (eVert.symm (eVert ⟨0, u⟩)).2 = u
      rw [eVert.symm_apply_apply]
    refine ⟨{
      toEquiv := eTot
      map_edges1 := by
        change (∑ s : Fin 1, (a.edges1.map (Sym2.map (scalarDisjointUnionIncl (fun _ ↦ a) s)))).map
          (Sym2.map eTot) = a.edges1
        have hsum : (∑ s : Fin 1,
            a.edges1.map (Sym2.map (scalarDisjointUnionIncl (fun _ : Fin 1 ↦ a) s))) =
            a.edges1.map (Sym2.map (scalarDisjointUnionIncl (fun _ : Fin 1 ↦ a) 0)) :=
          Fintype.sum_unique _
        rw [hsum, Multiset.map_map]
        refine (Multiset.map_congr rfl fun ed _ ↦ ?_).trans (Multiset.map_id' _)
        induction ed using Sym2.ind with | _ u v =>
        simp only [Function.comp_apply, Sym2.map_mk, hcomp]
      map_edges2 := by
        change (∑ s : Fin 1, (a.edges2.map (Sym2.map (scalarDisjointUnionIncl (fun _ ↦ a) s)))).map
          (Sym2.map eTot) = a.edges2
        have hsum : (∑ s : Fin 1,
            a.edges2.map (Sym2.map (scalarDisjointUnionIncl (fun _ : Fin 1 ↦ a) s))) =
            a.edges2.map (Sym2.map (scalarDisjointUnionIncl (fun _ : Fin 1 ↦ a) 0)) :=
          Fintype.sum_unique _
        rw [hsum, Multiset.map_map]
        refine (Multiset.map_congr rfl fun ed _ ↦ ?_).trans (Multiset.map_id' _)
        induction ed using Sym2.ind with | _ u v =>
        simp only [Function.comp_apply, Sym2.map_mk, hcomp] }⟩
  rw [← h1, components_disjointUnionTreeMultiset]

theorem UnlabeledForest.components_card (ρ : UnlabeledForest) :
    (UnlabeledForest.components ρ).card = ρ.1.numComponents := by
  rcases ρ with ⟨α, hα⟩
  induction α using Quotient.ind with
  | _ a =>
    change (UnlabeledForest.components ⟨ScalarFourierDiagram.mk a, hα⟩).card = a.numComponents
    rw [UnlabeledForest.components_mk a hα]
    dsimp only [componentMultiset, ScalarDiagram.numComponents_eq]
    rw [Multiset.card_map]
    exact Finset.card_attach

theorem disjointUnionTreeMultiset_numComponents (M : Multiset UnlabeledTree) :
    (disjointUnionTreeMultiset M).1.numComponents = M.card := by
  rw [← UnlabeledForest.components_card, components_disjointUnionTreeMultiset]

end ScalarForestDecomp

end Papers.arxiv_2404_07881
