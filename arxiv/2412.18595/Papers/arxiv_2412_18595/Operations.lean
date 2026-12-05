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

public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Papers.arxiv_2412_18595.CycleBasis
public import TauCeti.Combinatorics.Graph.Union

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism
import TauCeti.Combinatorics.Graph.Connectivity.Walk.OfSimpleGraph

/-!
# Graph Contraction, Edge Addition, and Spanning-Intersection Union Bounds

This module formalizes multigraph and simple-graph cycle-space functoriality under graph
isomorphisms, subgraph inclusions, edge contraction, edge addition, and unions over a connected
spanning intersection for `arXiv:2412.18595v1` (*The basis number of 1-planar graphs*, Section 3)
under standard Lean axioms:

* **Multigraph isomorphism and subgraph transport**: `multigraphCycleSpaceIsoEquiv`,
  `multigraphBasisNumber_congr`, and `multigraphCycleSpaceMapLe`.
* **Edge contraction**: `multigraphCycleSpaceContractEdges`,
  `multigraphCycleSpaceContractEdges_surjective`,
  `multigraphCycleSpaceContractSingleton_surjective`,
  `multigraphCycleSpaceContractSingletonEquiv`, `multigraphBasisNumber_contractEdges_singleton_le`,
  `multigraphBasisNumber_contractEdges_le`, `basisNumber_le_of_contractEdges_iso`,
  `contractSimpleEdge`, `contractSimpleEdgeIso`, and `basisNumber_contractSimpleEdge_le`.
* **Edge addition**: `multigraphAddEdge`, `multigraphBasisNumber_multigraphAddEdge_le`,
  `basisNumber_sup_fromEdgeSet_singleton_le`, `basisNumber_sup_edge_le`, and
  `basisNumber_sup_fromEdgeSet_le`.
* **Union over a connected spanning intersection**:
  `multigraphBasisNumber_le_add_of_cover_of_connected`, `multigraphBasisNumber_union_le_add`,
  `basisNumber_sup_le_add_of_inf_connected`, and `basisNumber_le_add_of_sup_eq_of_inf_connected`.

## Source correspondence

Source file: `ml1p.tex` (`arXiv:2412.18595v1`, Section 3):

* `\label{contract}` (Lemma 3.1(1), L425–449): `multigraphCycleSpaceContractSingletonEquiv`,
  `multigraphBasisNumber_contractEdges_singleton_le`, `multigraphBasisNumber_contractEdges_le`,
  `basisNumber_le_of_contractEdges_iso`, `basisNumber_contractSimpleEdge_le`.
* `\label{contract}` (Lemma 3.1(2), L425–463): `multigraphAddEdge`,
  `multigraphBasisNumber_multigraphAddEdge_le`, `basisNumber_sup_fromEdgeSet_singleton_le`,
  `basisNumber_sup_edge_le`, `basisNumber_sup_fromEdgeSet_le`.
* `\label{G1G2}` (Lemma 3.8, L662–674): `multigraphBasisNumber_le_add_of_cover_of_connected`,
  `multigraphBasisNumber_union_le_add`, `basisNumber_sup_le_add_of_inf_connected`,
  `basisNumber_le_add_of_sup_eq_of_inf_connected`.

-/

public section

open Set Function
open scoped Graph Sym2

namespace Papers.arxiv_2412_18595

/-! ### 1. Multigraph Isomorphisms and Subgraph Pushforwards on Cycle Spaces -/

section IsoAndSubgraph

variable {α β α' β' : Type*}

private lemma zmodTwo_eq_zero_or_one' (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Canonical $\mathbb{F}_2$-linear isomorphism between `multigraphCycleSpace G` and
`multigraphCycleSpace H` induced by a multigraph isomorphism `f : Graph.Iso G H`. -/
noncomputable def multigraphCycleSpaceIsoEquiv {G : Graph α β} {H : Graph α' β'}
    [Finite E(G)] [Finite E(H)] (f : Graph.Iso G H) :
    multigraphCycleSpace G ≃ₗ[ZMod 2] multigraphCycleSpace H := by
  classical
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  let _ : Fintype E(H) := Fintype.ofFinite E(H)
  have hnl_iff : ∀ (e : E(G)) (v : V(G)),
      H.IsNonloopAt (f.edgeEquiv e).1 (f.vertexEquiv v).1 ↔ G.IsNonloopAt e.1 v.1 := by
    intro e v
    constructor
    · rintro ⟨w', hw', hlink'⟩
      let w : V(G) := f.vertexEquiv.symm ⟨w', hlink'.right_mem⟩
      have hw_eq : (f.vertexEquiv w).1 = w' := by simp [w]
      have hw_ne : w.1 ≠ v.1 := fun hEq ↦ hw' <| by
        rw [← hw_eq]
        exact congrArg Subtype.val (congrArg f.vertexEquiv (Subtype.ext hEq))
      exact ⟨w.1, hw_ne, (f.map_isLink_iff e v w).mp (hw_eq ▸ hlink')⟩
    · rintro ⟨w, hw, hlink⟩
      let w₀ : V(G) := ⟨w, hlink.right_mem⟩
      have hw_ne : (f.vertexEquiv w₀).1 ≠ (f.vertexEquiv v).1 := fun hEq ↦
        hw (congrArg Subtype.val (f.vertexEquiv.injective (Subtype.ext hEq)))
      exact ⟨(f.vertexEquiv w₀).1, hw_ne, (f.map_isLink_iff e v w₀).mpr hlink⟩
  have hmem_fwd : ∀ c : multigraphCycleSpace G,
      (fun e' : E(H) ↦ c.1 (f.edgeEquiv.symm e')) ∈ multigraphCycleSpace H := by
    intro c
    rw [mem_multigraphCycleSpace_iff]
    ext v'
    rw [multigraphBoundary_apply, Pi.zero_apply]
    have hsum :
        (∑ e' : E(H), if H.IsNonloopAt e'.1 v'.1 then c.1 (f.edgeEquiv.symm e') else 0) =
          multigraphBoundary G c.1 (f.vertexEquiv.symm v') := by
      rw [multigraphBoundary_apply]
      refine Fintype.sum_equiv f.edgeEquiv.symm _ _ fun e' ↦ ?_
      have hiff : H.IsNonloopAt e'.1 v'.1 ↔
          G.IsNonloopAt (f.edgeEquiv.symm e').1 (f.vertexEquiv.symm v').1 := by
        simpa using hnl_iff (f.edgeEquiv.symm e') (f.vertexEquiv.symm v')
      exact if_congr hiff rfl rfl
    rw [hsum, (mem_multigraphCycleSpace_iff G c.1).mp c.2, Pi.zero_apply]
  have hmem_inv : ∀ d : multigraphCycleSpace H,
      (fun e : E(G) ↦ d.1 (f.edgeEquiv e)) ∈ multigraphCycleSpace G := by
    intro d
    rw [mem_multigraphCycleSpace_iff]
    ext v
    rw [multigraphBoundary_apply, Pi.zero_apply]
    have hsum :
        (∑ e : E(G), if G.IsNonloopAt e.1 v.1 then d.1 (f.edgeEquiv e) else 0) =
          multigraphBoundary H d.1 (f.vertexEquiv v) := by
      rw [multigraphBoundary_apply]
      refine Fintype.sum_equiv f.edgeEquiv _ _ fun e ↦ ?_
      exact if_congr (hnl_iff e v).symm rfl rfl
    rw [hsum, (mem_multigraphCycleSpace_iff H d.1).mp d.2, Pi.zero_apply]
  exact
    { toFun := fun c ↦ ⟨fun e' ↦ c.1 (f.edgeEquiv.symm e'), hmem_fwd c⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun d ↦ ⟨fun e ↦ d.1 (f.edgeEquiv e), hmem_inv d⟩
      left_inv := fun c ↦ Subtype.ext (funext fun e ↦ by simp)
      right_inv := fun d ↦ Subtype.ext (funext fun e' ↦ by simp) }

@[simp]
theorem multigraphCycleSpaceIsoEquiv_apply {G : Graph α β} {H : Graph α' β'}
    [Finite E(G)] [Finite E(H)] (f : Graph.Iso G H) (c : multigraphCycleSpace G) (e' : E(H)) :
    (multigraphCycleSpaceIsoEquiv f c).1 e' = c.1 (f.edgeEquiv.symm e') := by rfl

@[simp]
theorem multigraphCycleSpaceIsoEquiv_symm_apply {G : Graph α β} {H : Graph α' β'}
    [Finite E(G)] [Finite E(H)] (f : Graph.Iso G H) (d : multigraphCycleSpace H) (e : E(G)) :
    ((multigraphCycleSpaceIsoEquiv f).symm d).1 e = d.1 (f.edgeEquiv e) := by rfl

/-- Transporting a cycle set along `multigraphCycleSpaceIsoEquiv f` preserves edge charges. -/
theorem multigraphCharge_map_isoEquiv {G : Graph α β} {H : Graph α' β'}
    [Finite E(G)] [Finite E(H)] (f : Graph.Iso G H)
    (B : Finset (multigraphCycleSpace G)) (e : E(G)) :
    multigraphCharge (B.map (multigraphCycleSpaceIsoEquiv f).toEquiv.toEmbedding)
      (f.edgeEquiv e) = multigraphCharge B e := by
  classical
  rw [multigraphCharge_def, multigraphCharge_def]
  let L := multigraphCycleSpaceIsoEquiv f
  refine Finset.card_bij (fun d _ ↦ L.symm d)
    (fun d hd ↦ ?_) (fun _ _ _ _ h ↦ L.symm.injective h) (fun c hc ↦ ?_)
  · obtain ⟨hdB, hne⟩ := Finset.mem_filter.mp hd
    obtain ⟨c, hc, hEq⟩ := Finset.mem_map.mp hdB
    change L c = d at hEq
    subst hEq
    exact Finset.mem_filter.mpr ⟨by rwa [L.symm_apply_apply], by simpa [L] using hne⟩
  · obtain ⟨hcB, hne⟩ := Finset.mem_filter.mp hc
    exact ⟨L c, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨c, hcB, rfl⟩, by simpa [L] using hne⟩,
      L.symm_apply_apply c⟩

/-- Transporting a `Finset` along `multigraphCycleSpaceIsoEquiv` preserves cycle bases. -/
theorem isMultigraphCycleBasis_map_isoEquiv_iff {G : Graph α β} {H : Graph α' β'}
    [Finite E(G)] [Finite E(H)] (f : Graph.Iso G H) (B : Finset (multigraphCycleSpace G)) :
    IsMultigraphCycleBasis H (B.map (multigraphCycleSpaceIsoEquiv f).toEquiv.toEmbedding) ↔
      IsMultigraphCycleBasis G B := by
  let L := multigraphCycleSpaceIsoEquiv f
  let B' := B.map L.toEquiv.toEmbedding
  have hli : LinearIndependent (ZMod 2) ((↑) : B' → multigraphCycleSpace H) ↔
      LinearIndependent (ZMod 2) ((↑) : B → multigraphCycleSpace G) := by
    let eqvB : ↥B ≃ ↥B' :=
      { toFun := fun x ↦ ⟨L x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨L.symm y.1, by
          obtain ⟨c, hc, hEq⟩ := Finset.mem_map.mp y.2
          change L c = y.1 at hEq
          rw [← hEq, L.symm_apply_apply]; exact hc⟩
        left_inv := fun x ↦ Subtype.ext (L.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (L.apply_symm_apply y.1) }
    refine ⟨fun h ↦ (LinearMap.linearIndependent_iff L.toLinearMap L.ker).mp
      (h.comp eqvB eqvB.injective), fun h ↦ ?_⟩
    have hL := ((LinearMap.linearIndependent_iff L.toLinearMap L.ker).mpr h).comp
      eqvB.symm eqvB.symm.injective
    have hEq : ((L.toLinearMap ∘ ((↑) : B → multigraphCycleSpace G)) ∘ eqvB.symm) =
        ((↑) : B' → multigraphCycleSpace H) := funext fun y ↦ L.apply_symm_apply y.1
    rwa [hEq] at hL
  have hsp : Submodule.span (ZMod 2) (B' : Set (multigraphCycleSpace H)) = ⊤ ↔
      Submodule.span (ZMod 2) (B : Set (multigraphCycleSpace G)) = ⊤ := by
    have himg : (B' : Set (multigraphCycleSpace H)) = L '' (B : Set _) := by
      ext y; simp [B', L]
    rw [himg, span_image_linearEquiv_eq_top]
  exact and_congr hli hsp

/-- Transporting a `Finset` along `multigraphCycleSpaceIsoEquiv` preserves `k`-bases. -/
theorem isMultigraphKBasis_map_isoEquiv_iff {G : Graph α β} {H : Graph α' β'}
    [Finite E(G)] [Finite E(H)] (f : Graph.Iso G H) (k : ℕ)
    (B : Finset (multigraphCycleSpace G)) :
    IsMultigraphKBasis H k (B.map (multigraphCycleSpaceIsoEquiv f).toEquiv.toEmbedding) ↔
      IsMultigraphKBasis G k B := by
  refine and_congr (isMultigraphCycleBasis_map_isoEquiv_iff f B) ⟨fun h e ↦ ?_, fun h e' ↦ ?_⟩
  · rw [← multigraphCharge_map_isoEquiv f B e]
    exact h (f.edgeEquiv e)
  · have he : f.edgeEquiv (f.edgeEquiv.symm e') = e' := f.edgeEquiv.apply_symm_apply e'
    rw [← he, multigraphCharge_map_isoEquiv f B]
    exact h (f.edgeEquiv.symm e')

/-- Multigraph isomorphisms preserve `multigraphBasisNumber`. -/
theorem multigraphBasisNumber_congr {G : Graph α β} {H : Graph α' β'}
    [Finite E(G)] [Finite E(H)] (f : Graph.Iso G H) :
    multigraphBasisNumber G = multigraphBasisNumber H := by
  rw [multigraphBasisNumber_def, multigraphBasisNumber_def]
  congr 1
  ext k
  simp only [mem_ofPred_eq]
  let L := multigraphCycleSpaceIsoEquiv f
  let L' := multigraphCycleSpaceIsoEquiv f.symm
  constructor
  · rintro ⟨B, hB⟩
    exact ⟨B.map L.toEquiv.toEmbedding, (isMultigraphKBasis_map_isoEquiv_iff f k B).mpr hB⟩
  · rintro ⟨B', hB'⟩
    exact ⟨B'.map L'.toEquiv.toEmbedding, (isMultigraphKBasis_map_isoEquiv_iff f.symm k B').mpr hB'⟩

/-- Zero-extension $\mathbb{F}_2$-linear injection `multigraphCycleSpace H →ₗ[ZMod 2]
multigraphCycleSpace G` induced by a subgraph inclusion `hle : H ≤ G`. -/
noncomputable def multigraphCycleSpaceMapLe {H G : Graph α β} [Finite E(H)] [Finite E(G)]
    (hle : H ≤ G) : multigraphCycleSpace H →ₗ[ZMod 2] multigraphCycleSpace G := by
  classical
  let _ : Fintype E(H) := Fintype.ofFinite E(H)
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  let extChain : (E(H) → ZMod 2) → (E(G) → ZMod 2) :=
    fun c e ↦ if he : e.1 ∈ E(H) then c ⟨e.1, he⟩ else 0
  have hmem : ∀ c : multigraphCycleSpace H, extChain c.1 ∈ multigraphCycleSpace G := by
    intro c
    rw [mem_multigraphCycleSpace_iff]
    ext v
    rw [multigraphBoundary_apply, Pi.zero_apply]
    by_cases hvH : v.1 ∈ V(H)
    · have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset E(G))
        (fun e : E(G) ↦ e.1 ∈ E(H))
        (fun e : E(G) ↦ if G.IsNonloopAt e.1 v.1 then extChain c.1 e else 0)
      have hzero_compl : (∑ e ∈ Finset.univ.filter (fun e : E(G) ↦ e.1 ∉ E(H)),
          if G.IsNonloopAt e.1 v.1 then extChain c.1 e else 0) = 0 :=
        Finset.sum_eq_zero fun e he ↦ by
          have heH : e.1 ∉ E(H) := (Finset.mem_filter.mp he).2
          simp [extChain, heH]
      have hbij : (∑ e ∈ Finset.univ.filter (fun e : E(G) ↦ e.1 ∈ E(H)),
          if G.IsNonloopAt e.1 v.1 then extChain c.1 e else 0) =
          ∑ e : E(H), if H.IsNonloopAt e.1 v.1 then c.1 e else 0 := by
        refine Finset.sum_bij (fun e he ↦ ⟨e.1, (Finset.mem_filter.mp he).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ by ext1; simpa using congrArg (fun z ↦ z.1) h)
          (fun e _ ↦ ⟨⟨e.1, hle.edgeSet_mono e.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩)
          (fun e he ↦ ?_)
        have heH : e.1 ∈ E(H) := (Finset.mem_filter.mp he).2
        have hnl : G.IsNonloopAt e.1 v.1 ↔ H.IsNonloopAt e.1 v.1 :=
          (hle.isNonloopAt_congr heH).symm
        simp [extChain, heH, hnl]
      rw [← hsplit, hzero_compl, add_zero, hbij, ← multigraphBoundary_apply H c.1 ⟨v.1, hvH⟩,
        (mem_multigraphCycleSpace_iff H c.1).mp c.2, Pi.zero_apply]
    · refine Finset.sum_eq_zero fun e _ ↦ ?_
      by_cases heH : e.1 ∈ E(H)
      · have hnot_nl : ¬ G.IsNonloopAt e.1 v.1 := fun hnl ↦
          hvH ((hle.isNonloopAt_congr heH).mpr hnl).vertex_mem
        simp [hnot_nl]
      · simp [extChain, heH]
  exact
    { toFun := fun c ↦ ⟨extChain c.1, hmem c⟩
      map_add' := fun c₁ c₂ ↦ Subtype.ext <| funext fun e ↦ by
        dsimp [extChain]; split_ifs <;> simp
      map_smul' := fun r c ↦ Subtype.ext <| funext fun e ↦ by
        dsimp [extChain]; split_ifs <;> simp }

/-- On edges of `H`, `multigraphCycleSpaceMapLe hle` agrees with `c`. -/
@[simp]
theorem multigraphCycleSpaceMapLe_apply_of_mem {H G : Graph α β} [Finite E(H)] [Finite E(G)]
    (hle : H ≤ G) (c : multigraphCycleSpace H) (e : E(G)) (he : e.1 ∈ E(H)) :
    (multigraphCycleSpaceMapLe hle c).1 e = c.1 ⟨e.1, he⟩ := by
  classical
  change (if he' : e.1 ∈ E(H) then c.1 ⟨e.1, he'⟩ else 0) = c.1 ⟨e.1, he⟩
  simp [he]

/-- Outside `E(H)`, `multigraphCycleSpaceMapLe hle` evaluates to `0`. -/
@[simp]
theorem multigraphCycleSpaceMapLe_apply_of_notMem {H G : Graph α β} [Finite E(H)] [Finite E(G)]
    (hle : H ≤ G) (c : multigraphCycleSpace H) (e : E(G)) (he : e.1 ∉ E(H)) :
    (multigraphCycleSpaceMapLe hle c).1 e = 0 := by
  classical
  change (if he' : e.1 ∈ E(H) then c.1 ⟨e.1, he'⟩ else 0) = 0
  simp [he]

/-- Zero-extension of cycles along a subgraph inclusion `hle : H ≤ G` is injective. -/
theorem multigraphCycleSpaceMapLe_injective {H G : Graph α β} [Finite E(H)] [Finite E(G)]
    (hle : H ≤ G) : Injective (multigraphCycleSpaceMapLe hle) := by
  intro c₁ c₂ hEq
  ext e
  have h := congrFun (congrArg Subtype.val hEq) ⟨e.1, hle.edgeSet_mono e.2⟩
  rwa [multigraphCycleSpaceMapLe_apply_of_mem hle c₁ _ e.2,
    multigraphCycleSpaceMapLe_apply_of_mem hle c₂ _ e.2] at h

/-- Pushing a cycle set forward along `hle : H ≤ G` never increases charge on edges in `E(H)`. -/
theorem multigraphCharge_image_mapLe_le_of_mem {H G : Graph α β} [Finite E(H)] [Finite E(G)]
    [DecidableEq (multigraphCycleSpace G)] (hle : H ≤ G)
    (B : Finset (multigraphCycleSpace H)) (e : E(G)) (he : e.1 ∈ E(H)) :
    multigraphCharge (B.image (multigraphCycleSpaceMapLe hle)) e ≤
      multigraphCharge B ⟨e.1, he⟩ := by
  classical
  rw [multigraphCharge_def, multigraphCharge_def]
  have hsub : (B.image (multigraphCycleSpaceMapLe hle)).filter (fun d ↦ d.1 e ≠ 0) ⊆
      (B.filter (fun c ↦ c.1 ⟨e.1, he⟩ ≠ 0)).image (multigraphCycleSpaceMapLe hle) := by
    intro d hd
    obtain ⟨hd_img, hne⟩ := Finset.mem_filter.mp hd
    obtain ⟨c, hcB, rfl⟩ := Finset.mem_image.mp hd_img
    exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hcB, by simpa [he] using hne⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Pushing a cycle set forward along `hle : H ≤ G` gives zero charge outside `E(H)`. -/
theorem multigraphCharge_image_mapLe_eq_zero_of_notMem {H G : Graph α β} [Finite E(H)]
    [Finite E(G)] [DecidableEq (multigraphCycleSpace G)] (hle : H ≤ G)
    (B : Finset (multigraphCycleSpace H)) (e : E(G)) (he : e.1 ∉ E(H)) :
    multigraphCharge (B.image (multigraphCycleSpaceMapLe hle)) e = 0 := by
  classical
  rw [multigraphCharge_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro d hd
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hd
  simp [he]

end IsoAndSubgraph

/-! ### 2. Multigraph and Simple-Graph Edge Contraction -/

section EdgeContraction

variable {α β : Type*}

/-- Finiteness of `V(G.contractEdges C)` when `V(G)` is finite. -/
scoped instance instFiniteVertexSetContractEdges (G : Graph α β) [Finite V(G)] (C : Set β) :
    Finite V(G.contractEdges C) := by
  rw [Graph.vertexSet_contractEdges]
  exact (Set.toFinite V(G)).image _

/-- Finiteness of `E(G.contractEdges C)` when `E(G)` is finite. -/
scoped instance instFiniteEdgeSetContractEdges (G : Graph α β) [Finite E(G)] (C : Set β) :
    Finite E(G.contractEdges C) := by
  rw [Graph.edgeSet_contractEdges]
  exact (Set.toFinite E(G)).subset sdiff_subset

private lemma mem_vertexSet_contractEdges_iff {G : Graph α β} {C : Set β}
    {q : Quotient (G.contractSetoid C)} :
    q ∈ V(G.contractEdges C) ↔ ∃ x ∈ V(G), G.contractProj C x = q := by
  rw [Graph.vertexSet_contractEdges]; rfl

private lemma mem_edgeSet_contractEdges_iff {G : Graph α β} {C : Set β} {e : β} :
    e ∈ E(G.contractEdges C) ↔ e ∈ E(G) ∧ e ∉ C := by
  rw [Graph.edgeSet_contractEdges]; rfl

private lemma contractEdge_mem_edgeSet {G : Graph α β} {C : Set β} (f : E(G.contractEdges C)) :
    f.1 ∈ E(G) :=
  (mem_edgeSet_contractEdges_iff.mp f.2).1

private lemma contractEdge_notMem {G : Graph α β} {C : Set β} (f : E(G.contractEdges C)) :
    f.1 ∉ C :=
  (mem_edgeSet_contractEdges_iff.mp f.2).2

private lemma fiber_sum_isNonloopAt_contractEdges (G : Graph α β) [Fintype V(G)] (C : Set β)
    [DecidablePred (· ∈ C)] [DecidableEq (Quotient (G.contractSetoid C))]
    [∀ e v, Decidable (G.IsNonloopAt e v)]
    [∀ e q, Decidable ((G.contractEdges C).IsNonloopAt e q)]
    (e : E(G)) (val : ZMod 2) (q : V(G.contractEdges C)) :
    (∑ v ∈ Finset.univ.filter (fun v : V(G) ↦ G.contractProj C v.1 = q.1),
        if G.IsNonloopAt e.1 v.1 then val else 0) =
      if e.1 ∉ C then
        if (G.contractEdges C).IsNonloopAt e.1 q.1 then val else 0
      else 0 := by
  classical
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.2
  have hxV : x ∈ V(G) := hxy.left_mem
  have hyV : y ∈ V(G) := hxy.right_mem
  by_cases hxy_eq : x = y
  · subst hxy_eq
    have hloop : G.IsLoopAt e.1 x := Graph.isLink_self_iff.mp hxy
    have hsum0 : (∑ v ∈ Finset.univ.filter (fun v : V(G) ↦ G.contractProj C v.1 = q.1),
        if G.IsNonloopAt e.1 v.1 then val else 0) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by simp [hloop.not_isNonloopAt v.1]
    rw [hsum0]
    by_cases heC : e.1 ∉ C
    · have hloop' : (G.contractEdges C).IsLoopAt e.1 (G.contractProj C x) := by
        rw [← Graph.isLink_self_iff, Graph.contractEdges_isLink]
        exact ⟨x, x, hxy, heC, rfl, rfl⟩
      simp [heC, hloop'.not_isNonloopAt q.1]
    · simp [heC]
  · have hnl_iff : ∀ v : V(G), G.IsNonloopAt e.1 v.1 ↔ v = ⟨x, hxV⟩ ∨ v = ⟨y, hyV⟩ := by
      intro v
      constructor
      · intro hnl
        exact (hnl.inc.eq_or_eq_of_isLink hxy).imp (fun h ↦ Subtype.ext h) (fun h ↦ Subtype.ext h)
      · rintro (rfl | rfl)
        · exact ⟨y, Ne.symm hxy_eq, hxy⟩
        · exact ⟨x, hxy_eq, hxy.symm⟩
    have hpair_ne : (⟨x, hxV⟩ : V(G)) ≠ ⟨y, hyV⟩ := fun h ↦ hxy_eq (congrArg Subtype.val h)
    have hsum_pair :
        (∑ v ∈ Finset.univ.filter (fun v : V(G) ↦ G.contractProj C v.1 = q.1),
          if G.IsNonloopAt e.1 v.1 then val else 0) =
          (if G.contractProj C x = q.1 then val else 0) +
            (if G.contractProj C y = q.1 then val else 0) := by
      have hfilt : (∑ v ∈ Finset.univ.filter (fun v : V(G) ↦ G.contractProj C v.1 = q.1),
          if G.IsNonloopAt e.1 v.1 then val else 0) =
          ∑ v ∈ ({⟨x, hxV⟩, ⟨y, hyV⟩} : Finset V(G)),
            if G.contractProj C v.1 = q.1 then val else 0 := by
        rw [Finset.sum_filter]
        trans ∑ v : V(G), if (v = ⟨x, hxV⟩ ∨ v = ⟨y, hyV⟩) then
            (if G.contractProj C v.1 = q.1 then val else 0) else 0
        · refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases hv : v = ⟨x, hxV⟩ ∨ v = ⟨y, hyV⟩ <;>
            by_cases hq : G.contractProj C v.1 = q.1 <;> simp [hnl_iff v, hv, hq]
        · rw [← Finset.sum_filter]; congr 1; ext v; simp
      rw [hfilt, Finset.sum_pair hpair_ne]
    rw [hsum_pair]
    by_cases heC : e.1 ∉ C
    · simp only [heC]
      have hlink' : (G.contractEdges C).IsLink e.1 (G.contractProj C x) (G.contractProj C y) :=
        (G.contractEdges_isLink C e.1 _ _).mpr ⟨x, y, hxy, heC, rfl, rfl⟩
      by_cases hproj_eq : G.contractProj C x = G.contractProj C y
      · have hloop' : (G.contractEdges C).IsLoopAt e.1 (G.contractProj C x) := by
          rw [← Graph.isLink_self_iff]; exact hproj_eq ▸ hlink'
        rw [hproj_eq]
        by_cases hqy : G.contractProj C y = q.1 <;>
          simp [hqy, hloop'.not_isNonloopAt q.1, CharTwo.add_self_eq_zero]
      · by_cases hqx : G.contractProj C x = q.1
        · have hqy : G.contractProj C y ≠ q.1 := fun h ↦ hproj_eq (hqx.trans h.symm)
          have hnl' : (G.contractEdges C).IsNonloopAt e.1 q.1 :=
            ⟨G.contractProj C y, hqy, hqx ▸ hlink'⟩
          simp [hqx, hqy, hnl']
        · by_cases hqy : G.contractProj C y = q.1
          · have hnl' : (G.contractEdges C).IsNonloopAt e.1 q.1 :=
              ⟨G.contractProj C x, hqx, hqy ▸ hlink'.symm⟩
            simp [hqx, hqy, hnl']
          · have hnot_inc : ¬ (G.contractEdges C).Inc e.1 q.1 := fun hinc ↦
              (hinc.eq_or_eq_of_isLink hlink').elim (fun h ↦ hqx h.symm) (fun h ↦ hqy h.symm)
            have hnot_nl : ¬ (G.contractEdges C).IsNonloopAt e.1 q.1 := fun hnl ↦ hnot_inc hnl.inc
            simp [hqx, hqy, hnot_nl]
    · simp only [heC, ↓reduceIte]
      have he_mem : e.1 ∈ C := not_not.mp heC
      have hproj_eq : G.contractProj C x = G.contractProj C y :=
        (G.contractProj_eq_iff_reachable_restrict hxV).mpr
          (Graph.IsLink.reachable (e := e.1) (by rw [Graph.restrict_isLink]; exact ⟨he_mem, hxy⟩))
      rw [hproj_eq]
      by_cases hqy : G.contractProj C y = q.1 <;> simp [hqy, CharTwo.add_self_eq_zero]

private lemma multigraphBoundary_contractEdges_restrict (G : Graph α β) {C : Set β}
    [Fintype V(G)] [Finite E(G)] [DecidableEq (Quotient (G.contractSetoid C))]
    (c : E(G) → ZMod 2) (q : V(G.contractEdges C)) :
    multigraphBoundary (G.contractEdges C) (fun f ↦ c ⟨f.1, contractEdge_mem_edgeSet f⟩) q =
      ∑ v ∈ Finset.univ.filter (fun v : V(G) ↦ G.contractProj C v.1 = q.1),
        multigraphBoundary G c v := by
  classical
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  let _ : Fintype E(G.contractEdges C) := Fintype.ofFinite E(G.contractEdges C)
  simp_rw [multigraphBoundary_apply]
  rw [Finset.sum_comm]
  trans ∑ e : E(G), if e.1 ∉ C then
      (if (G.contractEdges C).IsNonloopAt e.1 q.1 then c e else 0) else 0
  · have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset E(G))
      (fun e : E(G) ↦ e.1 ∉ C)
      (fun e : E(G) ↦ if e.1 ∉ C then
        (if (G.contractEdges C).IsNonloopAt e.1 q.1 then c e else 0) else 0)
    have hzero_compl : (∑ e ∈ Finset.univ.filter (fun e : E(G) ↦ ¬ e.1 ∉ C),
        if e.1 ∉ C then (if (G.contractEdges C).IsNonloopAt e.1 q.1 then c e else 0) else 0) = 0 :=
      Finset.sum_eq_zero fun e he ↦ by
        have hnot : ¬ e.1 ∉ C := (Finset.mem_filter.mp he).2
        simp [hnot]
    rw [← hsplit, hzero_compl, add_zero]
    refine Finset.sum_bij (fun f _ ↦ ⟨f.1, contractEdge_mem_edgeSet f⟩)
      (fun f _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, contractEdge_notMem f⟩)
      (fun _ _ _ _ h ↦ by ext1; simpa using congrArg (fun z ↦ z.1) h)
      (fun e he ↦ ⟨⟨e.1, mem_edgeSet_contractEdges_iff.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩⟩,
        Finset.mem_univ _, rfl⟩)
      (fun f _ ↦ by simp [contractEdge_notMem f])
  · exact Finset.sum_congr rfl fun e _ ↦
      (fiber_sum_isNonloopAt_contractEdges G C e (c e) q).symm

/-- Edge-restriction $\mathbb{F}_2$-linear map from `multigraphCycleSpace G` to
`multigraphCycleSpace (G.contractEdges C)` for any edge set `C : Set β`. -/
noncomputable def multigraphCycleSpaceContractEdges (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (C : Set β) :
    multigraphCycleSpace G →ₗ[ZMod 2] multigraphCycleSpace (G.contractEdges C) := by
  classical
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  exact
    { toFun := fun c ↦ ⟨fun f ↦ c.1 ⟨f.1, contractEdge_mem_edgeSet f⟩, by
        rw [mem_multigraphCycleSpace_iff]
        ext q
        rw [multigraphBoundary_contractEdges_restrict G c.1 q, Pi.zero_apply]
        exact Finset.sum_eq_zero fun v _ ↦ by
          rw [(mem_multigraphCycleSpace_iff G c.1).mp c.2, Pi.zero_apply]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp]
theorem multigraphCycleSpaceContractEdges_apply (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (C : Set β) (c : multigraphCycleSpace G) (f : E(G.contractEdges C)) :
    (multigraphCycleSpaceContractEdges G C c).1 f =
      c.1 ⟨f.1, ((Graph.edgeSet_contractEdges G C).subset f.2).1⟩ := by
  rfl

private lemma contractProj_singleton_eq_iff {G : Graph α β} {e : β} {x y : α} (hx : x ∈ V(G)) :
    G.contractProj {e} x = G.contractProj {e} y ↔ x = y ∨ G.IsLink e x y := by
  rw [G.contractProj_eq_iff_reachable_restrict hx]
  constructor
  · intro hr
    rcases Graph.reachable_def.mp hr with ⟨-, ⟨p⟩⟩
    clear hr hx
    induction p with
    | nil => exact Or.inl rfl
    | @cons a b c f hf _ ih =>
      rw [Graph.restrict_isLink] at hf
      obtain ⟨hfe, hab⟩ := hf
      rw [mem_singleton_iff] at hfe
      subst hfe
      rcases ih with hbc | hbc
      · exact Or.inr (hbc ▸ hab)
      · rcases hab.left_eq_or_eq hbc.symm with hac | hab_eq
        · exact Or.inl hac
        · exact Or.inr (hab_eq.symm ▸ hbc)
  · rintro (rfl | hxy)
    · exact Graph.Reachable.refl (by simpa using hx)
    · exact Graph.IsLink.reachable (e := e)
        (by rw [Graph.restrict_isLink]; exact ⟨mem_singleton e, hxy⟩)

/-- Evaluating `multigraphBoundary G` on a single-edge indicator `Pi.single e 1`. -/
theorem multigraphBoundary_single_eq (G : Graph α β) [Finite E(G)] [DecidableEq α]
    [DecidableEq E(G)] {e : E(G)} {u w : α} (hlink : G.IsLink e.1 u w) (v : V(G)) :
    multigraphBoundary G (Pi.single e 1) v =
      (if v.1 = u then (1 : ZMod 2) else 0) + (if v.1 = w then 1 else 0) := by
  classical
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  have hbnd : multigraphBoundary G (Pi.single e 1) v =
      if G.IsNonloopAt e.1 v.1 then (1 : ZMod 2) else 0 := by
    rw [multigraphBoundary_apply, Finset.sum_eq_single e]
    · simp
    · intro f _ hfe; rw [Pi.single_eq_of_ne hfe]; split_ifs <;> rfl
    · intro hnot; exact absurd (Finset.mem_univ e) hnot
  rw [hbnd]
  by_cases huw : u = w
  · subst huw
    have hloop : G.IsLoopAt e.1 u := Graph.isLink_self_iff.mp hlink
    by_cases hvu : v.1 = u <;>
      simp [hvu, hloop.not_isNonloopAt, CharTwo.add_self_eq_zero]
  · by_cases hvu : v.1 = u
    · have hnl : G.IsNonloopAt e.1 u := ⟨w, Ne.symm huw, hlink⟩
      simp [hvu, huw, hnl]
    · by_cases hvw : v.1 = w
      · have hnl : G.IsNonloopAt e.1 w := ⟨u, huw, hlink.symm⟩
        simp [hvw, Ne.symm huw, hnl]
      · have hnot_inc : ¬ G.Inc e.1 v.1 := fun hinc ↦
          (hinc.eq_or_eq_of_isLink hlink).elim hvu hvw
        have hnot_nl : ¬ G.IsNonloopAt e.1 v.1 := fun hnl ↦ hnot_inc hnl.inc
        simp [hnot_nl, hvu, hvw]

/-- Any edge outside `p.edges` has zero parity in `multigraphWalkChain p`. -/
theorem multigraphWalkChain_apply_eq_zero_of_notMem {G : Graph α β} :
    ∀ {u w : α} (p : G.Walk u w) (e : E(G)), e.1 ∉ p.edges → multigraphWalkChain p e = 0
  | _, _, .nil, _, _ => rfl
  | _, _, .cons f _ q, e, hnot => by
      classical
      have hne : e.1 ≠ f := fun h ↦ hnot (by simp [h])
      have hq : e.1 ∉ q.edges := fun h ↦ hnot (by simp [h])
      change (if e.1 = f then (1 : ZMod 2) else 0) + multigraphWalkChain q e = 0
      rw [multigraphWalkChain_apply_eq_zero_of_notMem q e hq]
      simp [hne]

/-- Endpoint-parity boundary formula for any multigraph walk `p : G.Walk u w`. -/
theorem multigraphBoundary_multigraphWalkChain {G : Graph α β} [Finite E(G)] [DecidableEq α] :
    ∀ {u w : α} (p : G.Walk u w) (v : V(G)),
      multigraphBoundary G (multigraphWalkChain p) v =
        (if v.1 = u then (1 : ZMod 2) else 0) + (if v.1 = w then 1 else 0)
  | u, _, .nil, v => by
      change multigraphBoundary G 0 v = _
      rw [map_zero, Pi.zero_apply]
      by_cases hvu : v.1 = u <;> simp [hvu, CharTwo.add_self_eq_zero]
  | u, w, .cons (y := y) e h q, v => by
      classical
      let ind : E(G) → ZMod 2 := fun f ↦
        @ite _ (f.1 = e) (Classical.propDecidable _) 1 0
      have hsingle : ind = Pi.single ⟨e, h.edge_mem⟩ 1 := by
        ext f
        by_cases hfe : f.1 = e
        · have hf : f = ⟨e, h.edge_mem⟩ := Subtype.ext hfe
          rw [hf]; simp [ind]
        · have hf : f ≠ ⟨e, h.edge_mem⟩ := fun hEq ↦ hfe (congrArg Subtype.val hEq)
          simp [ind, hfe, Pi.single_eq_of_ne hf]
      change multigraphBoundary G (ind + multigraphWalkChain q) v = _
      rw [hsingle, map_add, Pi.add_apply, multigraphBoundary_single_eq G h v,
        multigraphBoundary_multigraphWalkChain q v]
      by_cases hvy : v.1 = y
      · simp only [hvy, ↓reduceIte]
        rw [add_assoc (if y = u then (1 : ZMod 2) else 0) 1 _,
          ← add_assoc (1 : ZMod 2) 1 _, CharTwo.add_self_eq_zero, zero_add]
      · simp [hvy]

/-- Contracting any subset of edges `C : Set β` induces a surjective map on binary cycle spaces. -/
theorem multigraphCycleSpaceContractEdges_surjective (G : Graph α β) [Finite V(G)]
    [Finite E(G)] (C : Set β) :
    Surjective (multigraphCycleSpaceContractEdges G C) := by
  classical
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  intro d
  let d₀ : E(G) → ZMod 2 := fun g ↦
    if hg : g.1 ∉ C then d.1 ⟨g.1, mem_edgeSet_contractEdges_iff.mpr ⟨g.2, hg⟩⟩ else 0
  have hd₀_res : (fun f : E(G.contractEdges C) ↦ d₀ ⟨f.1, contractEdge_mem_edgeSet f⟩) = d.1 :=
    funext fun f ↦ by simp [d₀, contractEdge_notMem f]
  have hfib_zero : ∀ q : V(G.contractEdges C),
      (∑ v ∈ Finset.univ.filter (fun v : V(G) ↦ G.contractProj C v.1 = q.1),
        multigraphBoundary G d₀ v) = 0 := fun q ↦ by
    have h1 := multigraphBoundary_contractEdges_restrict G d₀ q
    rw [hd₀_res, (mem_multigraphCycleSpace_iff _ d.1).mp d.2, Pi.zero_apply] at h1
    exact h1.symm
  have hex_rep : ∀ q : V(G.contractEdges C), ∃ x : V(G), G.contractProj C x.1 = q.1 := fun q ↦ by
    obtain ⟨x, hx, hxq⟩ := mem_vertexSet_contractEdges_iff.mp q.2
    exact ⟨⟨x, hx⟩, hxq⟩
  let rep : V(G.contractEdges C) → V(G) := fun q ↦ (hex_rep q).choose
  have hrep : ∀ q : V(G.contractEdges C), G.contractProj C (rep q).1 = q.1 :=
    fun q ↦ (hex_rep q).choose_spec
  let qv : V(G) → V(G.contractEdges C) := fun v ↦
    ⟨G.contractProj C v.1, mem_vertexSet_contractEdges_iff.mpr ⟨v.1, v.2, rfl⟩⟩
  have hreach : ∀ v : V(G), (G.restrict C).Reachable (rep (qv v)).1 v.1 := fun v ↦
    (G.contractProj_eq_iff_reachable_restrict (rep (qv v)).2).mp (hrep (qv v))
  let wv : ∀ v : V(G), G.Walk (rep (qv v)).1 v.1 := fun v ↦
    (Graph.reachable_def.mp (hreach v)).2.some.mapLe Graph.restrict_le
  let c : E(G) → ZMod 2 :=
    d₀ + ∑ v : V(G), multigraphBoundary G d₀ v • multigraphWalkChain (wv v)
  have hc_mem : c ∈ multigraphCycleSpace G := by
    rw [mem_multigraphCycleSpace_iff]
    ext w
    simp only [c, map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply, multigraphBoundary_multigraphWalkChain]
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hsum_v : (∑ v : V(G), multigraphBoundary G d₀ v *
        (if w.1 = v.1 then (1 : ZMod 2) else 0)) = multigraphBoundary G d₀ w := by
      rw [Finset.sum_eq_single w]
      · simp
      · intro v _ hvw
        have hne : w.1 ≠ v.1 := fun h ↦ hvw (Subtype.ext h.symm)
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ w) hnot
    have hsum_rep : (∑ v : V(G), multigraphBoundary G d₀ v *
        (if w.1 = (rep (qv v)).1 then (1 : ZMod 2) else 0)) = 0 := by
      by_cases hw_rep : w = rep (qv w)
      · have hiff : ∀ v : V(G), w.1 = (rep (qv v)).1 ↔ G.contractProj C v.1 = (qv w).1 := by
          intro v
          constructor
          · intro hEq
            have hsub : w = rep (qv v) := Subtype.ext hEq
            have hproj : G.contractProj C w.1 = G.contractProj C (rep (qv v)).1 :=
              congrArg (fun z : V(G) ↦ G.contractProj C z.1) hsub
            rw [hrep (qv v)] at hproj
            exact hproj.symm
          · intro hproj
            have hq : qv v = qv w := Subtype.ext hproj
            rw [hq, ← hw_rep]
        have hfilt : (∑ v : V(G), multigraphBoundary G d₀ v *
            (if w.1 = (rep (qv v)).1 then (1 : ZMod 2) else 0)) =
            ∑ v ∈ Finset.univ.filter (fun v : V(G) ↦ G.contractProj C v.1 = (qv w).1),
              multigraphBoundary G d₀ v := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [hiff v]
          by_cases hp : G.contractProj C v.1 = (qv w).1 <;> simp [hp]
        rw [hfilt, hfib_zero (qv w)]
      · refine Finset.sum_eq_zero fun v _ ↦ ?_
        have hne : w.1 ≠ (rep (qv v)).1 := fun hEq ↦ hw_rep <| by
          have hsub : w = rep (qv v) := Subtype.ext hEq
          have hq : qv w = qv v := Subtype.ext <| by
            change G.contractProj C w.1 = G.contractProj C v.1
            rw [hEq, hrep (qv v)]
          rw [hq]
          exact hsub
        simp [hne]
    rw [hsum_rep, zero_add, hsum_v, CharTwo.add_self_eq_zero]
  refine ⟨⟨c, hc_mem⟩, Subtype.ext <| funext fun f ↦ ?_⟩
  simp only [multigraphCycleSpaceContractEdges_apply]
  have hf_eq : (⟨f.1, (mem_edgeSet_contractEdges_iff.mp f.2).1⟩ : E(G)) =
      ⟨f.1, contractEdge_mem_edgeSet f⟩ := rfl
  rw [hf_eq]
  simp only [c, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hsum0 : (∑ v : V(G), multigraphBoundary G d₀ v *
      multigraphWalkChain (wv v) ⟨f.1, contractEdge_mem_edgeSet f⟩) = 0 :=
    Finset.sum_eq_zero fun v _ ↦ by
      have hnot : f.1 ∉ (wv v).edges := fun hmem ↦ by
        rw [Graph.Walk.edges_mapLe_eq_edges] at hmem
        have heR := (Graph.reachable_def.mp (hreach v)).2.some.edges_subset_edgeSet hmem
        rw [Graph.edgeSet_restrict] at heR
        exact contractEdge_notMem f heR.2
      rw [multigraphWalkChain_apply_eq_zero_of_notMem _ _ hnot, mul_zero]
  rw [hsum0, add_zero]
  exact congrFun hd₀_res f

/-- Contracting any single edge `e` induces a surjective map on binary cycle spaces. -/
theorem multigraphCycleSpaceContractSingleton_surjective (G : Graph α β) [Finite V(G)]
    [Finite E(G)] (e : β) :
    Surjective (multigraphCycleSpaceContractEdges G {e}) :=
  multigraphCycleSpaceContractEdges_surjective G {e}

/-- Contracting a non-loop edge `e` (`G.IsLink e u v`, `u ≠ v`) induces an $\mathbb{F}_2$-linear
isomorphism `multigraphCycleSpace G ≃ₗ[ZMod 2] multigraphCycleSpace (G.contractEdges {e})`. -/
noncomputable def multigraphCycleSpaceContractSingletonEquiv {G : Graph α β} [Finite V(G)]
    [Finite E(G)] {e : β} {u v : α} (hlink : G.IsLink e u v) (huv : u ≠ v) :
    multigraphCycleSpace G ≃ₗ[ZMod 2] multigraphCycleSpace (G.contractEdges {e}) := by
  refine LinearEquiv.ofBijective (multigraphCycleSpaceContractEdges G {e})
    ⟨?_, multigraphCycleSpaceContractSingleton_surjective G e⟩
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro c hc
  rw [Submodule.mem_bot]
  have hF : (G.restrict {e}).IsForest := by
    refine Graph.isForest_def.mpr fun z p hp ↦ ?_
    cases p with
    | nil => exact hp.ne_nil rfl
    | @cons _ w _ f hf r =>
      have hf' := hf
      rw [Graph.restrict_isLink] at hf'
      have hfe : f = e := mem_singleton_iff.mp hf'.1
      subst hfe
      obtain ⟨_, her⟩ := (Graph.Walk.cons_isCycle_iff f hf r).mp hp
      cases r with
      | nil =>
        obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hlink.eq_and_eq_or_eq_and_eq hf'.2 <;> exact huv rfl
      | cons g hg r' =>
        have hg_mem : g ∈ (Graph.Walk.cons g hg r').edges := by simp
        have hg' := hg
        rw [Graph.restrict_isLink] at hg'
        have hgf : g = f := mem_singleton_iff.mp hg'.1
        exact her (hgf ▸ hg_mem)
  refine eq_zero_of_mem_multigraphCycleSpace_of_isForest hF fun g hne ↦ ?_
  by_contra hge
  let f : E(G.contractEdges {e}) := ⟨g.1, mem_edgeSet_contractEdges_iff.mpr ⟨g.2, hge⟩⟩
  have h0 := congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp hc)) f
  exact hne h0

/-- Contracting any subset of edges `C : Set β` in a finite multigraph cannot increase
`multigraphBasisNumber`. -/
theorem multigraphBasisNumber_contractEdges_le (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (C : Set β) :
    multigraphBasisNumber (G.contractEdges C) ≤ multigraphBasisNumber G := by
  classical
  obtain ⟨B, hB⟩ := exists_isMultigraphKBasis_multigraphBasisNumber G
  let res := multigraphCycleSpaceContractEdges G C
  let S : Finset (multigraphCycleSpace (G.contractEdges C)) := B.image res
  have hspan : Submodule.span (ZMod 2)
      (S : Set (multigraphCycleSpace (G.contractEdges C))) = ⊤ := by
    rw [Finset.coe_image, ← Submodule.map_span, hB.1.2, Submodule.map_top,
      LinearMap.range_eq_top]
    exact multigraphCycleSpaceContractEdges_surjective G C
  have hch : ∀ f : E(G.contractEdges C), multigraphCharge S f ≤ multigraphBasisNumber G := by
    intro f
    have hsub : S.filter (fun d ↦ d.1 f ≠ 0) ⊆
        (B.filter (fun c ↦ c.1 ⟨f.1, contractEdge_mem_edgeSet f⟩ ≠ 0)).image res := by
      intro d hd
      obtain ⟨hdS, hne⟩ := Finset.mem_filter.mp hd
      obtain ⟨c, hcB, rfl⟩ := Finset.mem_image.mp hdS
      exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hcB, hne⟩, rfl⟩
    calc multigraphCharge S f
        ≤ ((B.filter (fun c ↦ c.1 ⟨f.1, contractEdge_mem_edgeSet f⟩ ≠ 0)).image res).card :=
          Finset.card_le_card hsub
      _ ≤ multigraphCharge B ⟨f.1, contractEdge_mem_edgeSet f⟩ := Finset.card_image_le
      _ ≤ multigraphBasisNumber G := hB.2 ⟨f.1, contractEdge_mem_edgeSet f⟩
  obtain ⟨B', _, hB'⟩ := exists_isMultigraphKBasis_subset hspan hch
  exact multigraphBasisNumber_le_of_isMultigraphKBasis hB'

/-- Contracting any single edge in a finite multigraph cannot increase `multigraphBasisNumber`. -/
theorem multigraphBasisNumber_contractEdges_singleton_le (G : Graph α β) [Finite V(G)]
    [Finite E(G)] (e : β) :
    multigraphBasisNumber (G.contractEdges {e}) ≤ multigraphBasisNumber G :=
  multigraphBasisNumber_contractEdges_le G {e}

/-- Simple-graph contraction bound via multigraph isomorphism: if contracting an edge set `C` in
`Graph.ofSimpleGraph G'` yields a multigraph isomorphic to `Graph.ofSimpleGraph G`, then
`basisNumber G ≤ basisNumber G'`. -/
theorem basisNumber_le_of_contractEdges_iso {V V' : Type*} [Finite V] [Finite V']
    {G : SimpleGraph V} {G' : SimpleGraph V'} {C : Set (Sym2 V')}
    (hiso : Graph.Iso ((Graph.ofSimpleGraph G').contractEdges C) (Graph.ofSimpleGraph G)) :
    basisNumber G ≤ basisNumber G' := by
  rw [basisNumber_eq_multigraphBasisNumber_ofSimpleGraph G,
    basisNumber_eq_multigraphBasisNumber_ofSimpleGraph G',
    ← multigraphBasisNumber_congr hiso]
  exact multigraphBasisNumber_contractEdges_le (Graph.ofSimpleGraph G') C

/-- Simple-graph contraction of a single pair `(u, v)` on `{x : V // x ≠ v}`, merging `v` into
`u`. -/
@[expose]
def contractSimpleEdge {V : Type*} (G : SimpleGraph V) (u v : V) :
    SimpleGraph {x : V // x ≠ v} where
  Adj a b := a ≠ b ∧ (G.Adj a.1 b.1 ∨ (a.1 = u ∧ G.Adj v b.1) ∨ (b.1 = u ∧ G.Adj a.1 v))
  symm := ⟨fun _ _ ⟨hab, h⟩ ↦ ⟨hab.symm, by
    rcases h with h1 | ⟨ha, hv⟩ | ⟨hb, hv⟩
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inr ⟨ha, hv.symm⟩)
    · exact Or.inr (Or.inl ⟨hb, hv.symm⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- When `G.Adj u v` and `u, v` share no common neighbor in `G`, `(Graph.ofSimpleGraph G)`
contracted along `{s(u, v)}` is canonically isomorphic to
`Graph.ofSimpleGraph (contractSimpleEdge G u v)`. -/
noncomputable def contractSimpleEdgeIso {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) (hno : ∀ w : V, ¬ (G.Adj u w ∧ G.Adj v w)) :
    Graph.Iso ((Graph.ofSimpleGraph G).contractEdges {s(u, v)})
      (Graph.ofSimpleGraph (contractSimpleEdge G u v)) := by
  classical
  let M := Graph.ofSimpleGraph G
  let H := contractSimpleEdge G u v
  have huv_ne : u ≠ v := huv.ne
  let collapse : V → {x : V // x ≠ v} := fun x ↦
    if hxv : x = v then ⟨u, huv_ne⟩ else ⟨x, hxv⟩
  have hcol_v : collapse v = ⟨u, huv_ne⟩ := by simp [collapse]
  have hcol_ne : ∀ {x : V} (hx : x ≠ v), collapse x = ⟨x, hx⟩ := fun hx ↦ by simp [collapse, hx]
  have hcol_idem : ∀ x : V, collapse (collapse x).1 = collapse x :=
    fun x ↦ hcol_ne (collapse x).2
  have hcollapse_eq_iff : ∀ x y : V, collapse x = collapse y ↔ M.contractProj {s(u, v)} x =
      M.contractProj {s(u, v)} y := by
    intro x y
    rw [contractProj_singleton_eq_iff (show x ∈ V(M) from trivial),
      Graph.ofSimpleGraph_isLink, Sym2.eq_iff]
    by_cases hxv : x = v <;> by_cases hyv : y = v
    · rw [hxv, hyv]; simp
    · rw [hxv, hcol_v, hcol_ne hyv]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hyu : y = u := (congrArg Subtype.val h).symm
        rw [hyu]; exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, huv⟩
      · rcases h with hvy | ⟨⟨_, hy_eq⟩ | ⟨hyu, _⟩, _⟩
        · exact (hyv hvy.symm).elim
        · exact (hyv hy_eq.symm).elim
        · exact Subtype.ext hyu
    · rw [hyv, hcol_v, hcol_ne hxv]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hxu : x = u := congrArg Subtype.val h
        rw [hxu]; exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
      · rcases h with hxv' | ⟨⟨hux, _⟩ | ⟨_, hvx⟩, _⟩
        · exact (hxv hxv').elim
        · exact Subtype.ext hux.symm
        · exact (hxv hvx.symm).elim
    · rw [hcol_ne hxv, hcol_ne hyv]
      refine ⟨fun h ↦ Or.inl (congrArg Subtype.val h), fun h ↦ ?_⟩
      rcases h with hxy | ⟨⟨_, hvy⟩ | ⟨_, hvx⟩, _⟩
      · exact Subtype.ext hxy
      · exact (hyv hvy.symm).elim
      · exact (hxv hvx.symm).elim
  have hexQ : ∀ q : V(M.contractEdges {s(u, v)}), ∃ x ∈ V(M), M.contractProj {s(u, v)} x = q.1 :=
    fun q ↦ mem_vertexSet_contractEdges_iff.mp q.2
  let vEquiv : V(M.contractEdges {s(u, v)}) ≃ V(Graph.ofSimpleGraph H) :=
    { toFun := fun q ↦ ⟨collapse (hexQ q).choose, trivial⟩
      invFun := fun a ↦ ⟨M.contractProj {s(u, v)} a.1.1,
        mem_vertexSet_contractEdges_iff.mpr ⟨a.1.1, trivial, rfl⟩⟩
      left_inv := fun q ↦ Subtype.ext <| by
        set y := (hexQ q).choose
        exact ((hcollapse_eq_iff (collapse y).1 y).mp (hcol_idem y)).trans (hexQ q).choose_spec.2
      right_inv := fun a ↦ Subtype.ext <| by
        set q : V(M.contractEdges {s(u, v)}) :=
          ⟨M.contractProj {s(u, v)} a.1.1,
            mem_vertexSet_contractEdges_iff.mpr ⟨a.1.1, trivial, rfl⟩⟩
        exact ((hcollapse_eq_iff _ _).mpr (hexQ q).choose_spec.2).trans (hcol_ne a.1.2) }
  let mapEdge : E(M.contractEdges {s(u, v)}) → E(Graph.ofSimpleGraph H) := fun e ↦
    ⟨Sym2.map collapse e.1, by
      have heG : e.1 ∈ G.edgeSet := contractEdge_mem_edgeSet e
      have he_ne : e.1 ≠ s(u, v) := fun h ↦ contractEdge_notMem e (mem_singleton_iff.mpr h)
      rcases e with ⟨e₀, _⟩
      induction e₀ using Sym2.ind with | _ a b =>
      have hab : G.Adj a b := heG
      change H.Adj (collapse a) (collapse b)
      have hne_col : collapse a ≠ collapse b := fun hcol ↦ by
        have hproj := (hcollapse_eq_iff a b).mp hcol
        rw [contractProj_singleton_eq_iff (show a ∈ V(M) from trivial),
          Graph.ofSimpleGraph_isLink] at hproj
        rcases hproj with rfl | ⟨hsym, _⟩
        · exact hab.ne rfl
        · exact he_ne hsym.symm
      refine ⟨hne_col, ?_⟩
      by_cases hav : a = v <;> by_cases hbv : b = v
      · rw [hav, hbv] at hab; exact (hab.ne rfl).elim
      · rw [hav, hcol_v, hcol_ne hbv]; exact Or.inr (Or.inl ⟨rfl, hav ▸ hab⟩)
      · rw [hbv, hcol_v, hcol_ne hav]; exact Or.inr (Or.inr ⟨rfl, hbv ▸ hab⟩)
      · rw [hcol_ne hav, hcol_ne hbv]; exact Or.inl hab⟩
  have hmapEdge_inj : Injective mapEdge := by
    intro e₁ e₂ hEq
    have he₁G : e₁.1 ∈ G.edgeSet := contractEdge_mem_edgeSet e₁
    have he₁_ne : e₁.1 ≠ s(u, v) := fun h ↦ contractEdge_notMem e₁ (mem_singleton_iff.mpr h)
    have he₂G : e₂.1 ∈ G.edgeSet := contractEdge_mem_edgeSet e₂
    have hsym : Sym2.map collapse e₁.1 = Sym2.map collapse e₂.1 := Subtype.ext_iff.mp hEq
    apply Subtype.ext
    rcases e₁ with ⟨e₁₀, _⟩
    rcases e₂ with ⟨e₂₀, _⟩
    change e₁₀ = e₂₀
    induction e₁₀ using Sym2.ind with | _ a₁ b₁ =>
    induction e₂₀ using Sym2.ind with | _ a₂ b₂ =>
    have hab₁ : G.Adj a₁ b₁ := he₁G
    have hab₂ : G.Adj a₂ b₂ := he₂G
    change s(collapse a₁, collapse b₁) = s(collapse a₂, collapse b₂) at hsym
    have hpair_eq : ∀ {x₁ y₁ x₂ y₂ : V}, G.Adj x₁ y₁ → G.Adj x₂ y₂ →
        s(x₁, y₁) ≠ s(u, v) → collapse x₁ = collapse x₂ → collapse y₁ = collapse y₂ →
        s(x₁, y₁) = s(x₂, y₂) := by
      intro x₁ y₁ x₂ y₂ h₁ h₂ hne₁ hx hy
      have hx' := (hcollapse_eq_iff x₁ x₂).mp hx
      have hy' := (hcollapse_eq_iff y₁ y₂).mp hy
      rw [contractProj_singleton_eq_iff (show x₁ ∈ V(M) from trivial),
        Graph.ofSimpleGraph_isLink, Sym2.eq_iff] at hx'
      rw [contractProj_singleton_eq_iff (show y₁ ∈ V(M) from trivial),
        Graph.ofSimpleGraph_isLink, Sym2.eq_iff] at hy'
      rcases hx' with rfl | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩ <;>
        rcases hy' with rfl | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
      · rfl
      · exfalso; exact hno x₁ ⟨h₁.symm, h₂.symm⟩
      · exfalso; exact hno x₁ ⟨h₂.symm, h₁.symm⟩
      · exfalso; exact hno y₁ ⟨h₁, h₂⟩
      · exfalso; exact h₁.ne rfl
      · exfalso; exact hne₁ rfl
      · exfalso; exact hno y₁ ⟨h₂, h₁⟩
      · exfalso; exact hne₁ Sym2.eq_swap
      · exfalso; exact h₁.ne rfl
    rcases Sym2.eq_iff.mp hsym with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact hpair_eq hab₁ hab₂ he₁_ne hx hy
    · exact (hpair_eq hab₁ hab₂.symm he₁_ne hx hy).trans Sym2.eq_swap
  have hmapEdge_surj : Surjective mapEdge := by
    rintro ⟨e', he'⟩
    induction e' using Sym2.ind with | _ a b =>
    obtain ⟨hab_ne, hcases⟩ := (show H.Adj a b from he')
    rcases hcases with hab | ⟨ha, hvb⟩ | ⟨hb, hav⟩
    · have hne_uv : s(a.1, b.1) ∉ ({s(u, v)} : Set (Sym2 V)) := fun h ↦ by
        rcases Sym2.eq_iff.mp (mem_singleton_iff.mp h) with ⟨_, hbv⟩ | ⟨hav', _⟩
        · exact b.2 hbv
        · exact a.2 hav'
      refine ⟨⟨s(a.1, b.1), mem_edgeSet_contractEdges_iff.mpr ⟨hab, hne_uv⟩⟩, Subtype.ext ?_⟩
      change s(collapse a.1, collapse b.1) = s(a, b)
      rw [hcol_ne a.2, hcol_ne b.2]
    · have hne_uv : s(v, b.1) ∉ ({s(u, v)} : Set (Sym2 V)) := fun h ↦ by
        rcases Sym2.eq_iff.mp (mem_singleton_iff.mp h) with ⟨hvu, _⟩ | ⟨_, hbu⟩
        · exact huv_ne hvu.symm
        · exact hab_ne (Subtype.ext (ha.trans hbu.symm))
      refine ⟨⟨s(v, b.1), mem_edgeSet_contractEdges_iff.mpr ⟨hvb, hne_uv⟩⟩, Subtype.ext ?_⟩
      change s(collapse v, collapse b.1) = s(a, b)
      rw [hcol_v, hcol_ne b.2, show (⟨u, huv_ne⟩ : {x : V // x ≠ v}) = a from Subtype.ext ha.symm]
    · have hne_uv : s(a.1, v) ∉ ({s(u, v)} : Set (Sym2 V)) := fun h ↦ by
        rcases Sym2.eq_iff.mp (mem_singleton_iff.mp h) with ⟨hau, _⟩ | ⟨hvv, _⟩
        · exact hab_ne (Subtype.ext (hau.trans hb.symm))
        · exact a.2 hvv
      refine ⟨⟨s(a.1, v), mem_edgeSet_contractEdges_iff.mpr ⟨hav, hne_uv⟩⟩, Subtype.ext ?_⟩
      change s(collapse a.1, collapse v) = s(a, b)
      rw [hcol_ne a.2, hcol_v, show (⟨u, huv_ne⟩ : {x : V // x ≠ v}) = b from Subtype.ext hb.symm]
  refine
    { vertexEquiv := vEquiv
      edgeEquiv := Equiv.ofBijective mapEdge ⟨hmapEdge_inj, hmapEdge_surj⟩
      map_isLink_iff := fun e q₁ q₂ ↦ by
        change (Graph.ofSimpleGraph H).IsLink (mapEdge e).1 (vEquiv q₁).1 (vEquiv q₂).1 ↔
          (M.contractEdges {s(u, v)}).IsLink e.1 q₁.1 q₂.1
        rw [Graph.ofSimpleGraph_isLink, Graph.contractEdges_isLink]
        refine ⟨fun ⟨hsym, _⟩ ↦ ?_, fun ⟨x, y, hxy, _, hxq₁, hyq₂⟩ ↦ ?_⟩
        · have heG : e.1 ∈ G.edgeSet := contractEdge_mem_edgeSet e
          have he_ne : e.1 ∉ ({s(u, v)} : Set (Sym2 V)) := contractEdge_notMem e
          rcases e with ⟨e₀, _⟩
          induction e₀ using Sym2.ind with | _ a b =>
          change s(collapse a, collapse b) =
            s(collapse (hexQ q₁).choose, collapse (hexQ q₂).choose) at hsym
          rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨a, b, ⟨rfl, heG⟩, he_ne,
              ((hcollapse_eq_iff _ _).mp h1).trans (hexQ q₁).choose_spec.2,
              ((hcollapse_eq_iff _ _).mp h2).trans (hexQ q₂).choose_spec.2⟩
          · exact ⟨b, a, ⟨Sym2.eq_swap, heG⟩, he_ne,
              ((hcollapse_eq_iff _ _).mp h2).trans (hexQ q₁).choose_spec.2,
              ((hcollapse_eq_iff _ _).mp h1).trans (hexQ q₂).choose_spec.2⟩
        · rw [Graph.ofSimpleGraph_isLink] at hxy
          rcases hxy with ⟨hsym_e, _⟩
          refine ⟨?_, (mapEdge e).2⟩
          change Sym2.map collapse e.1 =
            s(collapse (hexQ q₁).choose, collapse (hexQ q₂).choose)
          rw [hsym_e]
          have h1 : collapse x = collapse (hexQ q₁).choose :=
            (hcollapse_eq_iff _ _).mpr (hxq₁.trans (hexQ q₁).choose_spec.2.symm)
          have h2 : collapse y = collapse (hexQ q₂).choose :=
            (hcollapse_eq_iff _ _).mpr (hyq₂.trans (hexQ q₂).choose_spec.2.symm)
          change s(collapse x, collapse y) = _
          rw [h1, h2] }

/-- Contracting a triangle-free edge `s(u, v)` (`G.Adj u v`, no common neighbor of `u` and `v`) in
a finite simple graph `G` yields a simple graph with `basisNumber ≤ basisNumber G`. -/
theorem basisNumber_contractSimpleEdge_le {V : Type*} [Finite V] {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) (hno : ∀ w : V, ¬ (G.Adj u w ∧ G.Adj v w)) :
    basisNumber (contractSimpleEdge G u v) ≤ basisNumber G :=
  basisNumber_le_of_contractEdges_iso (contractSimpleEdgeIso huv hno)

end EdgeContraction

/-! ### 3. Multigraph and Simple-Graph Edge Addition -/

section EdgeAddition

variable {α β : Type*}

/-- Multigraph `G + uv` obtained from `G` by adding a new edge `Sum.inr ()` linking `u` and `v`
(adding a parallel copy if an edge between `u` and `v` already exists, or a loop if `u = v`). -/
@[expose]
def multigraphAddEdge (G : Graph α β) (u v : α) : Graph α (β ⊕ Unit) where
  vertexSet := V(G) ∪ {u, v}
  edgeSet := (Sum.inl '' E(G)) ∪ {Sum.inr ()}
  IsLink
    | .inl e, x, y => G.IsLink e x y
    | .inr (), x, y => (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  isLink_symm
    | .inl _, _ => ⟨fun _ _ h ↦ h.symm⟩
    | .inr (), _ => ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
        (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  eq_or_eq_of_isLink_of_isLink
    | .inl _, _, _, _, _, h1, h2 => h1.left_eq_or_eq h2
    | .inr (), _, _, _, _, h1, h2 => by
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink
    | .inl e => by simp [G.edge_mem_iff_exists_isLink]
    | .inr () => ⟨fun _ ↦ ⟨u, v, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ Or.inr rfl⟩
  left_mem_of_isLink
    | .inl _, _, _, h => Or.inl h.left_mem
    | .inr (), _, _, h => Or.inr (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)

@[simp]
theorem vertexSet_multigraphAddEdge (G : Graph α β) (u v : α) :
    V(multigraphAddEdge G u v) = V(G) ∪ {u, v} := rfl

/-- When both `u` and `v` already belong to `V(G)`, `multigraphAddEdge G u v` has vertex set
`V(G)`. -/
theorem vertexSet_multigraphAddEdge_of_mem {G : Graph α β} {u v : α}
    (hu : u ∈ V(G)) (hv : v ∈ V(G)) :
    V(multigraphAddEdge G u v) = V(G) :=
  union_eq_left.mpr (pair_subset hu hv)

@[simp]
theorem edgeSet_multigraphAddEdge (G : Graph α β) (u v : α) :
    E(multigraphAddEdge G u v) = (Sum.inl '' E(G)) ∪ {Sum.inr ()} := rfl

@[simp]
theorem multigraphAddEdge_isLink_inl (G : Graph α β) (u v : α) (e : β) (x y : α) :
    (multigraphAddEdge G u v).IsLink (Sum.inl e) x y ↔ G.IsLink e x y := Iff.rfl

@[simp]
theorem multigraphAddEdge_isLink_inr (G : Graph α β) (u v x y : α) :
    (multigraphAddEdge G u v).IsLink (Sum.inr ()) x y ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) :=
  Iff.rfl

/-- Finiteness of `V(multigraphAddEdge G u v)` when `V(G)` is finite. -/
instance instFiniteVertexSetMultigraphAddEdge (G : Graph α β) [Finite V(G)] (u v : α) :
    Finite V(multigraphAddEdge G u v) := by
  rw [vertexSet_multigraphAddEdge]
  exact ((Set.toFinite V(G)).union ((finite_singleton v).insert u)).to_subtype

/-- Finiteness of `E(multigraphAddEdge G u v)` when `E(G)` is finite. -/
instance instFiniteEdgeSetMultigraphAddEdge (G : Graph α β) [Finite E(G)] (u v : α) :
    Finite E(multigraphAddEdge G u v) := by
  rw [edgeSet_multigraphAddEdge]
  exact (((Set.toFinite E(G)).image Sum.inl).union (finite_singleton _)).to_subtype

/-- General single-chord basis-number step: if `H ≤ G` and `E(G) \ E(H)` has at most one element,
then `multigraphBasisNumber G ≤ multigraphBasisNumber H + 1`. -/
theorem multigraphBasisNumber_le_succ_of_le_of_sdiff_subsingleton {H G : Graph α β}
    [Finite V(H)] [Finite E(H)] [Finite E(G)] (hle : H ≤ G)
    (hsing : (E(G) \ E(H)).Subsingleton) :
    multigraphBasisNumber G ≤ multigraphBasisNumber H + 1 := by
  classical
  obtain ⟨B, hB⟩ := exists_isMultigraphKBasis_multigraphBasisNumber H
  let ι := multigraphCycleSpaceMapLe hle
  let B₀ : Finset (multigraphCycleSpace G) := B.image ι
  have hzero_outside_mem_span : ∀ d : multigraphCycleSpace G,
      (∀ e : E(G), e.1 ∉ E(H) → d.1 e = 0) →
      d ∈ Submodule.span (ZMod 2) (B₀ : Set (multigraphCycleSpace G)) := by
    intro d hd0
    have hc_mem : (fun e : E(H) ↦ d.1 ⟨e.1, hle.edgeSet_mono e.2⟩) ∈ multigraphCycleSpace H := by
      let _ : Fintype E(H) := Fintype.ofFinite E(H)
      let _ : Fintype E(G) := Fintype.ofFinite E(G)
      rw [mem_multigraphCycleSpace_iff]
      ext v
      rw [multigraphBoundary_apply, Pi.zero_apply]
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset E(G))
        (fun e : E(G) ↦ e.1 ∈ E(H))
        (fun e : E(G) ↦ if G.IsNonloopAt e.1 v.1 then d.1 e else 0)
      have hzero_compl : (∑ e ∈ Finset.univ.filter (fun e : E(G) ↦ e.1 ∉ E(H)),
          if G.IsNonloopAt e.1 v.1 then d.1 e else 0) = 0 :=
        Finset.sum_eq_zero fun e he ↦ by simp [hd0 e (Finset.mem_filter.mp he).2]
      have hbij : (∑ e : E(H), if H.IsNonloopAt e.1 v.1 then
            d.1 ⟨e.1, hle.edgeSet_mono e.2⟩ else 0) =
          ∑ e ∈ Finset.univ.filter (fun e : E(G) ↦ e.1 ∈ E(H)),
            if G.IsNonloopAt e.1 v.1 then d.1 e else 0 := by
        refine Finset.sum_bij (fun e _ ↦ ⟨e.1, hle.edgeSet_mono e.2⟩)
          (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
          (fun _ _ _ _ h ↦ by ext1; simpa using congrArg (fun z ↦ z.1) h)
          (fun e he ↦ ⟨⟨e.1, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
          (fun e _ ↦ if_congr (hle.isNonloopAt_congr e.2) rfl rfl)
      have hbnd : (∑ e : E(G), if G.IsNonloopAt e.1 v.1 then d.1 e else 0) = 0 := by
        rw [← multigraphBoundary_apply G d.1 ⟨v.1, hle.vertexSet_mono v.2⟩,
          (mem_multigraphCycleSpace_iff G d.1).mp d.2, Pi.zero_apply]
      calc (∑ e : E(H), if H.IsNonloopAt e.1 v.1 then d.1 ⟨e.1, hle.edgeSet_mono e.2⟩ else 0)
          = ∑ e ∈ Finset.univ.filter (fun e : E(G) ↦ e.1 ∈ E(H)),
              if G.IsNonloopAt e.1 v.1 then d.1 e else 0 := hbij
        _ = (∑ e ∈ Finset.univ.filter (fun e : E(G) ↦ e.1 ∈ E(H)),
              if G.IsNonloopAt e.1 v.1 then d.1 e else 0) +
            (∑ e ∈ Finset.univ.filter (fun e : E(G) ↦ e.1 ∉ E(H)),
              if G.IsNonloopAt e.1 v.1 then d.1 e else 0) := by rw [hzero_compl, add_zero]
        _ = ∑ e : E(G), if G.IsNonloopAt e.1 v.1 then d.1 e else 0 := hsplit
        _ = 0 := hbnd
    let c : multigraphCycleSpace H := ⟨_, hc_mem⟩
    have hιc : ι c = d := by
      ext e
      by_cases heH : e.1 ∈ E(H)
      · simp [ι, heH, c]
      · simp [ι, heH, hd0 e heH]
    have hc_span : c ∈ Submodule.span (ZMod 2) (B : Set (multigraphCycleSpace H)) := by
      rw [hB.1.2]; trivial
    rw [← hιc, Finset.coe_image, ← Submodule.map_span]
    exact Submodule.mem_map_of_mem hc_span
  have hB₀_le : ∀ e : E(G), multigraphCharge B₀ e ≤ multigraphBasisNumber H := by
    intro e
    by_cases he : e.1 ∈ E(H)
    · exact (multigraphCharge_image_mapLe_le_of_mem hle B e he).trans (hB.2 ⟨e.1, he⟩)
    · rw [multigraphCharge_image_mapLe_eq_zero_of_notMem hle B e he]
      exact Nat.zero_le _
  by_cases hex : ∃ (e₀ : E(G)) (d₁ : multigraphCycleSpace G), e₀.1 ∉ E(H) ∧ d₁.1 e₀ ≠ 0
  · obtain ⟨e₀, d₁, he₀H, hd₁_ne⟩ := hex
    have hd₁_eq : d₁.1 e₀ = 1 := by
      rcases zmodTwo_eq_zero_or_one' (d₁.1 e₀) with h0 | h1
      · exact (hd₁_ne h0).elim
      · exact h1
    let S : Finset (multigraphCycleSpace G) := insert d₁ B₀
    have hspan : Submodule.span (ZMod 2) (S : Set (multigraphCycleSpace G)) = ⊤ := by
      rw [eq_top_iff]
      intro d _
      have hsub_zero : ∀ e : E(G), e.1 ∉ E(H) → (d - d.1 e₀ • d₁).1 e = 0 := by
        intro e heH
        have he_eq : e = e₀ := Subtype.ext (hsing ⟨e.2, heH⟩ ⟨e₀.2, he₀H⟩)
        subst he_eq
        simp [hd₁_eq]
      have hmem₀ : d - d.1 e₀ • d₁ ∈ Submodule.span (ZMod 2) (S : Set _) :=
        Submodule.span_mono (Finset.coe_subset.mpr (Finset.subset_insert d₁ B₀))
          (hzero_outside_mem_span _ hsub_zero)
      have hmem₁ : d.1 e₀ • d₁ ∈ Submodule.span (ZMod 2) (S : Set _) :=
        Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_insert_self d₁ B₀))
      simpa using add_mem hmem₀ hmem₁
    have hch : ∀ e : E(G), multigraphCharge S e ≤ multigraphBasisNumber H + 1 := by
      intro e
      have hins : multigraphCharge S e ≤ multigraphCharge B₀ e + 1 := by
        rw [multigraphCharge_def, multigraphCharge_def, Finset.filter_insert]
        split_ifs
        · exact Finset.card_insert_le _ _
        · exact Nat.le_succ _
      exact hins.trans (Nat.add_le_add_right (hB₀_le e) 1)
    obtain ⟨B', _, hB'⟩ := exists_isMultigraphKBasis_subset hspan hch
    exact multigraphBasisNumber_le_of_isMultigraphKBasis hB'
  · push Not at hex
    have hspan : Submodule.span (ZMod 2) (B₀ : Set (multigraphCycleSpace G)) = ⊤ := by
      rw [eq_top_iff]
      intro d _
      exact hzero_outside_mem_span d fun e heH ↦ hex e d heH
    have hch : ∀ e : E(G), multigraphCharge B₀ e ≤ multigraphBasisNumber H + 1 :=
      fun e ↦ (hB₀_le e).trans (Nat.le_succ _)
    obtain ⟨B', _, hB'⟩ := exists_isMultigraphKBasis_subset hspan hch
    exact multigraphBasisNumber_le_of_isMultigraphKBasis hB'

/-- Adding any single edge `uv` to a finite multigraph `G` increases `multigraphBasisNumber` by at
most `1`. -/
theorem multigraphBasisNumber_multigraphAddEdge_le (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (u v : α) :
    multigraphBasisNumber (multigraphAddEdge G u v) ≤ multigraphBasisNumber G + 1 := by
  classical
  let G' := multigraphAddEdge G u v
  let H := (G'.deleteEdges {Sum.inr ()}).induce V(G)
  have hle : H ≤ G' :=
    ((G'.deleteEdges {Sum.inr ()}).induce_le subset_union_left).trans Graph.deleteEdges_le
  have hVH : V(H) = V(G) := Graph.vertexSet_induce _ _
  have _ : Finite V(H) := by rw [hVH]; infer_instance
  have _ : Finite E(H) := (Set.toFinite E(G')).subset hle.edgeSet_mono
  have hEH : E(H) = Sum.inl '' E(G) := by
    ext x
    cases x with
    | inl e =>
      simp only [H, G', Graph.edgeSet_induce, Graph.deleteEdges_isLink, mem_singleton_iff,
        mem_image, Sum.inl.injEq, exists_eq_right]
      exact ⟨fun ⟨_, _, ⟨h, _⟩, _, _⟩ ↦ ((multigraphAddEdge_isLink_inl G u v e _ _).mp h).edge_mem,
        fun he ↦
          let ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet he
          ⟨a, b, ⟨hab, Sum.inl_ne_inr⟩, hab.left_mem, hab.right_mem⟩⟩
    | inr u₀ =>
      cases u₀
      simp [H, Graph.edgeSet_induce]
  let eMap : E(G) → E(H) := fun e ↦ ⟨Sum.inl e.1, hEH.symm.subset (mem_image_of_mem _ e.2)⟩
  have heMap_bij : Bijective eMap :=
    ⟨fun _ _ h ↦ Subtype.ext (Sum.inl_injective (Subtype.ext_iff.mp h)), fun e' ↦ by
      obtain ⟨f, hf, hEq⟩ := hEH.subset e'.2
      exact ⟨⟨f, hf⟩, Subtype.ext hEq⟩⟩
  have hiso : Graph.Iso G H :=
    { vertexEquiv :=
        { toFun := fun x ↦ ⟨x.1, hVH.symm.subset x.2⟩
          invFun := fun x ↦ ⟨x.1, hVH.subset x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      edgeEquiv := Equiv.ofBijective eMap heMap_bij
      map_isLink_iff := fun e x y ↦ by
        change H.IsLink (eMap e).1 x.1 y.1 ↔ G.IsLink e.1 x.1 y.1
        simp [eMap, H, G', Graph.induce_isLink, x.2, y.2] }
  have hsing : (E(G') \ E(H)).Subsingleton := by
    rw [edgeSet_multigraphAddEdge, hEH]
    intro x hx y hy
    have hx' : x = Sum.inr () := mem_singleton_iff.mp (hx.1.resolve_left hx.2)
    have hy' : y = Sum.inr () := mem_singleton_iff.mp (hy.1.resolve_left hy.2)
    exact hx'.trans hy'.symm
  rw [multigraphBasisNumber_congr hiso]
  exact multigraphBasisNumber_le_succ_of_le_of_sdiff_subsingleton hle hsing

/-- Single-chord basis-number bound on simple graphs: if `H ≤ G` and `G.edgeSet \ H.edgeSet` has
at most one edge, then `basisNumber G ≤ basisNumber H + 1`. -/
theorem basisNumber_le_succ_of_le_of_sdiff_subsingleton {V : Type*} [Finite V]
    {H G : SimpleGraph V} (hle : H ≤ G) (hsing : (G.edgeSet \ H.edgeSet).Subsingleton) :
    basisNumber G ≤ basisNumber H + 1 := by
  rw [basisNumber_eq_multigraphBasisNumber_ofSimpleGraph G,
    basisNumber_eq_multigraphBasisNumber_ofSimpleGraph H]
  have hle' : Graph.ofSimpleGraph H ≤ Graph.ofSimpleGraph G :=
    ⟨subset_rfl, fun _ _ _ h ↦ ⟨h.1, SimpleGraph.edgeSet_mono hle h.2⟩⟩
  exact multigraphBasisNumber_le_succ_of_le_of_sdiff_subsingleton hle' hsing

/-- Adding any single `Sym2 V` pair to a finite simple graph increases `basisNumber` by at most
`1`. -/
theorem basisNumber_sup_fromEdgeSet_singleton_le {V : Type*} [Finite V] (G : SimpleGraph V)
    (e : Sym2 V) :
    basisNumber (G ⊔ SimpleGraph.fromEdgeSet {e}) ≤ basisNumber G + 1 := by
  refine basisNumber_le_succ_of_le_of_sdiff_subsingleton le_sup_left ?_
  rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_fromEdgeSet]
  intro x hx y hy
  have hx' : x = e := mem_singleton_iff.mp ((hx.1.resolve_left hx.2).1)
  have hy' : y = e := mem_singleton_iff.mp ((hy.1.resolve_left hy.2).1)
  exact hx'.trans hy'.symm

/-- Adding a single edge `SimpleGraph.edge u v` to a finite simple graph increases `basisNumber`
by at most `1`. -/
theorem basisNumber_sup_edge_le {V : Type*} [Finite V] (G : SimpleGraph V) (u v : V) :
    basisNumber (G ⊔ SimpleGraph.edge u v) ≤ basisNumber G + 1 :=
  basisNumber_sup_fromEdgeSet_singleton_le G s(u, v)

/-- Adding any edge set `S : Set (Sym2 V)` to a finite simple graph `G` increases `basisNumber` by
at most `S.ncard`. -/
theorem basisNumber_sup_fromEdgeSet_le {V : Type*} [Finite V] (G : SimpleGraph V)
    (S : Set (Sym2 V)) :
    basisNumber (G ⊔ SimpleGraph.fromEdgeSet S) ≤ basisNumber G + S.ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hfin_main : ∀ T : Finset (Sym2 V),
      basisNumber (G ⊔ SimpleGraph.fromEdgeSet (T : Set (Sym2 V))) ≤ basisNumber G + T.card := by
    intro T
    induction T using Finset.induction with
    | empty =>
      simp [SimpleGraph.fromEdgeSet_empty]
    | @insert e T' heT' ih =>
      have hunion : SimpleGraph.fromEdgeSet ((insert e T' : Finset (Sym2 V)) : Set (Sym2 V)) =
          SimpleGraph.fromEdgeSet (T' : Set (Sym2 V)) ⊔ SimpleGraph.fromEdgeSet {e} := by
        rw [Finset.coe_insert, ← union_singleton, SimpleGraph.fromEdgeSet_union]
      rw [hunion, ← sup_assoc, Finset.card_insert_of_notMem heT', ← add_assoc]
      exact (basisNumber_sup_fromEdgeSet_singleton_le
        (G ⊔ SimpleGraph.fromEdgeSet (T' : Set (Sym2 V))) e).trans (Nat.add_le_add_right ih 1)
  have hmain := hfin_main S.toFinset
  rwa [Set.coe_toFinset, ← Set.ncard_eq_toFinset_card' S] at hmain

end EdgeAddition

/-! ### 4. Union Over a Connected Spanning Intersection -/

section UnionOverConnectedIntersection

variable {α β : Type*}

private lemma mapLe_multigraphFundamentalCycle_eq {G G' T : Graph α β}
    [Finite V(G)] [Finite E(G)] [Finite E(G')] (hle : G' ≤ G)
    (hSF : T.IsSpanningForest G) (hSF' : T.IsSpanningForest G')
    (e : ↥(E(G) \ E(T))) (he' : e.1 ∈ E(G')) :
    multigraphFundamentalCycle hSF e =
      multigraphCycleSpaceMapLe hle (multigraphFundamentalCycle hSF' ⟨e.1, he', e.2.2⟩) := by
  classical
  let e' : ↥(E(G') \ E(T)) := ⟨e.1, he', e.2.2⟩
  refine multigraphCycleSpace_ext_of_isForest hSF.le hSF.isForest fun d hdT ↦ ?_
  let d₀ : ↥(E(G) \ E(T)) := ⟨d.1, d.2, hdT⟩
  change (multigraphFundamentalCycle hSF e).1 ⟨d₀.1, d₀.2.1⟩ =
    (multigraphCycleSpaceMapLe hle (multigraphFundamentalCycle hSF' e')).1 d
  rw [multigraphFundamentalCycle_apply_chord hSF e d₀]
  by_cases hd' : d.1 ∈ E(G')
  · let d₁ : ↥(E(G') \ E(T)) := ⟨d.1, hd', hdT⟩
    rw [multigraphCycleSpaceMapLe_apply_of_mem hle _ d hd']
    change (if d₀ = e then (1 : ZMod 2) else 0) =
      (multigraphFundamentalCycle hSF' e').1 ⟨d₁.1, d₁.2.1⟩
    rw [multigraphFundamentalCycle_apply_chord hSF' e' d₁]
    have hiff : d₀ = e ↔ d₁ = e' :=
      ⟨fun h ↦ by ext1; simpa using congrArg (fun z ↦ z.1) h,
        fun h ↦ by ext1; simpa using congrArg (fun z ↦ z.1) h⟩
    exact if_congr hiff rfl rfl
  · have hne : d₀ ≠ e := fun h ↦ hd' ((congrArg (fun z ↦ z.1) h) ▸ he')
    simp [hd', hne]

/-- Subgraph-cover basis-number bound: if `G₁ ≤ G` and `G₂ ≤ G` cover `E(G)` and share a connected
spanning subgraph `H₀` of `G`, then
`multigraphBasisNumber G ≤ multigraphBasisNumber G₁ + multigraphBasisNumber G₂`. -/
theorem multigraphBasisNumber_le_add_of_cover_of_connected {G G₁ G₂ H₀ : Graph α β}
    [Finite V(G)] [Finite E(G)] [Finite E(G₁)] [Finite E(G₂)]
    (hG₁ : G₁ ≤ G) (hG₂ : G₂ ≤ G) (hcov : E(G) ⊆ E(G₁) ∪ E(G₂))
    (hH₀₁ : H₀ ≤ G₁) (hH₀₂ : H₀ ≤ G₂) (hspan₀ : V(H₀) = V(G)) (hconn₀ : H₀.Connected) :
    multigraphBasisNumber G ≤ multigraphBasisNumber G₁ + multigraphBasisNumber G₂ := by
  classical
  have hVG₁ : V(G₁) = V(G) :=
    subset_antisymm hG₁.vertexSet_mono (hspan₀ ▸ hH₀₁.vertexSet_mono)
  have hVG₂ : V(G₂) = V(G) :=
    subset_antisymm hG₂.vertexSet_mono (hspan₀ ▸ hH₀₂.vertexSet_mono)
  have _ : Finite V(G₁) := by rw [hVG₁]; infer_instance
  have _ : Finite V(G₂) := by rw [hVG₂]; infer_instance
  obtain ⟨B₁, hB₁⟩ := exists_isMultigraphKBasis_multigraphBasisNumber G₁
  obtain ⟨B₂, hB₂⟩ := exists_isMultigraphKBasis_multigraphBasisNumber G₂
  let ι₁ := multigraphCycleSpaceMapLe hG₁
  let ι₂ := multigraphCycleSpaceMapLe hG₂
  let S : Finset (multigraphCycleSpace G) := B₁.image ι₁ ∪ B₂.image ι₂
  obtain ⟨T, hTH₀⟩ := hconn₀.exists_isSpanningTree
  have hTG : T.IsSpanningTree G := (Graph.isSpanningTree_def T G).mpr
    ⟨⟨hTH₀.le.trans (hH₀₁.trans hG₁), hTH₀.vertexSet_eq.trans hspan₀⟩, hTH₀.isTree⟩
  have hTG₁ : T.IsSpanningTree G₁ := (Graph.isSpanningTree_def T G₁).mpr
    ⟨⟨hTH₀.le.trans hH₀₁, hTH₀.vertexSet_eq.trans (hspan₀.trans hVG₁.symm)⟩, hTH₀.isTree⟩
  have hTG₂ : T.IsSpanningTree G₂ := (Graph.isSpanningTree_def T G₂).mpr
    ⟨⟨hTH₀.le.trans hH₀₂, hTH₀.vertexSet_eq.trans (hspan₀.trans hVG₂.symm)⟩, hTH₀.isTree⟩
  have hSF : T.IsSpanningForest G := hTG.isSpanningForest
  have hSF₁ : T.IsSpanningForest G₁ := hTG₁.isSpanningForest
  have hSF₂ : T.IsSpanningForest G₂ := hTG₂.isSpanningForest
  have hspan : Submodule.span (ZMod 2) (S : Set (multigraphCycleSpace G)) = ⊤ := by
    rw [eq_top_iff, ← span_multigraphFundamentalCycle_eq_top hSF, Submodule.span_le]
    rintro _ ⟨e, rfl⟩
    rcases hcov e.2.1 with he₁ | he₂
    · rw [mapLe_multigraphFundamentalCycle_eq hG₁ hSF hSF₁ e he₁]
      have hmem₁ : multigraphFundamentalCycle hSF₁ ⟨e.1, he₁, e.2.2⟩ ∈
          Submodule.span (ZMod 2) (B₁ : Set _) := by rw [hB₁.1.2]; trivial
      have hmap : ι₁ (multigraphFundamentalCycle hSF₁ ⟨e.1, he₁, e.2.2⟩) ∈
          Submodule.span (ZMod 2) ((B₁.image ι₁ : Finset _) : Set _) := by
        rw [Finset.coe_image, ← Submodule.map_span]
        exact Submodule.mem_map_of_mem hmem₁
      exact Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_left) hmap
    · rw [mapLe_multigraphFundamentalCycle_eq hG₂ hSF hSF₂ e he₂]
      have hmem₂ : multigraphFundamentalCycle hSF₂ ⟨e.1, he₂, e.2.2⟩ ∈
          Submodule.span (ZMod 2) (B₂ : Set _) := by rw [hB₂.1.2]; trivial
      have hmap : ι₂ (multigraphFundamentalCycle hSF₂ ⟨e.1, he₂, e.2.2⟩) ∈
          Submodule.span (ZMod 2) ((B₂.image ι₂ : Finset _) : Set _) := by
        rw [Finset.coe_image, ← Submodule.map_span]
        exact Submodule.mem_map_of_mem hmem₂
      exact Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_right) hmap
  have hch : ∀ e : E(G),
      multigraphCharge S e ≤ multigraphBasisNumber G₁ + multigraphBasisNumber G₂ := by
    intro e
    have hunion_le : multigraphCharge S e ≤
        multigraphCharge (B₁.image ι₁) e + multigraphCharge (B₂.image ι₂) e := by
      rw [multigraphCharge_def, multigraphCharge_def, multigraphCharge_def, Finset.filter_union]
      exact Finset.card_union_le _ _
    have h₁ : multigraphCharge (B₁.image ι₁) e ≤ multigraphBasisNumber G₁ := by
      by_cases he₁ : e.1 ∈ E(G₁)
      · exact (multigraphCharge_image_mapLe_le_of_mem hG₁ B₁ e he₁).trans (hB₁.2 ⟨e.1, he₁⟩)
      · rw [multigraphCharge_image_mapLe_eq_zero_of_notMem hG₁ B₁ e he₁]
        exact Nat.zero_le _
    have h₂ : multigraphCharge (B₂.image ι₂) e ≤ multigraphBasisNumber G₂ := by
      by_cases he₂ : e.1 ∈ E(G₂)
      · exact (multigraphCharge_image_mapLe_le_of_mem hG₂ B₂ e he₂).trans (hB₂.2 ⟨e.1, he₂⟩)
      · rw [multigraphCharge_image_mapLe_eq_zero_of_notMem hG₂ B₂ e he₂]
        exact Nat.zero_le _
    exact hunion_le.trans (Nat.add_le_add h₁ h₂)
  obtain ⟨B', _, hB'⟩ := exists_isMultigraphKBasis_subset hspan hch
  exact multigraphBasisNumber_le_of_isMultigraphKBasis hB'

/-- Finiteness of `E(hcompat.union)` when `E(G₁)` and `E(G₂)` are finite. -/
scoped instance instFiniteEdgeSetCompatibleUnion {G₁ G₂ : Graph α β}
    [Finite E(G₁)] [Finite E(G₂)] (hcompat : G₁.Compatible G₂) :
    Finite E(hcompat.union) := by
  rw [hcompat.edgeSet_union]
  exact ((Set.toFinite E(G₁)).union (Set.toFinite E(G₂))).to_subtype

/-- Compatible multigraph union bound: if `G₁` and `G₂` are compatible finite multigraphs sharing a
connected spanning subgraph `H₀`, then
`multigraphBasisNumber hcompat.union ≤ multigraphBasisNumber G₁ + multigraphBasisNumber G₂`. -/
theorem multigraphBasisNumber_union_le_add {G₁ G₂ H₀ : Graph α β}
    [Finite V(G₁)] [Finite V(G₂)] [Finite E(G₁)] [Finite E(G₂)]
    (hcompat : G₁.Compatible G₂) (hH₀₁ : H₀ ≤ G₁) (hH₀₂ : H₀ ≤ G₂)
    (hspan₀ : V(H₀) = V(G₁) ∪ V(G₂)) (hconn₀ : H₀.Connected) :
    multigraphBasisNumber hcompat.union ≤
      multigraphBasisNumber G₁ + multigraphBasisNumber G₂ := by
  have _ : Finite V(hcompat.union) := by
    rw [hcompat.vertexSet_union]
    exact ((Set.toFinite V(G₁)).union (Set.toFinite V(G₂))).to_subtype
  exact multigraphBasisNumber_le_add_of_cover_of_connected
    hcompat.left_le_union hcompat.right_le_union
    (by rw [hcompat.edgeSet_union]) hH₀₁ hH₀₂
    (by rwa [hcompat.vertexSet_union]) hconn₀

/-- Simple-graph union basis-number bound: if `(G₁ ⊓ G₂).Connected` on a finite vertex type `V`,
then `basisNumber (G₁ ⊔ G₂) ≤ basisNumber G₁ + basisNumber G₂`. -/
theorem basisNumber_sup_le_add_of_inf_connected {V : Type*} [Finite V]
    {G₁ G₂ : SimpleGraph V} (hconn : (G₁ ⊓ G₂).Connected) :
    basisNumber (G₁ ⊔ G₂) ≤ basisNumber G₁ + basisNumber G₂ := by
  rw [basisNumber_eq_multigraphBasisNumber_ofSimpleGraph (G₁ ⊔ G₂),
    basisNumber_eq_multigraphBasisNumber_ofSimpleGraph G₁,
    basisNumber_eq_multigraphBasisNumber_ofSimpleGraph G₂]
  have hle₁ : Graph.ofSimpleGraph G₁ ≤ Graph.ofSimpleGraph (G₁ ⊔ G₂) :=
    ⟨subset_rfl, fun _ _ _ h ↦ ⟨h.1, SimpleGraph.edgeSet_mono le_sup_left h.2⟩⟩
  have hle₂ : Graph.ofSimpleGraph G₂ ≤ Graph.ofSimpleGraph (G₁ ⊔ G₂) :=
    ⟨subset_rfl, fun _ _ _ h ↦ ⟨h.1, SimpleGraph.edgeSet_mono le_sup_right h.2⟩⟩
  have hH₀₁ : Graph.ofSimpleGraph (G₁ ⊓ G₂) ≤ Graph.ofSimpleGraph G₁ :=
    ⟨subset_rfl, fun _ _ _ h ↦ ⟨h.1, SimpleGraph.edgeSet_mono inf_le_left h.2⟩⟩
  have hH₀₂ : Graph.ofSimpleGraph (G₁ ⊓ G₂) ≤ Graph.ofSimpleGraph G₂ :=
    ⟨subset_rfl, fun _ _ _ h ↦ ⟨h.1, SimpleGraph.edgeSet_mono inf_le_right h.2⟩⟩
  have hcov : E(Graph.ofSimpleGraph (G₁ ⊔ G₂)) ⊆
      E(Graph.ofSimpleGraph G₁) ∪ E(Graph.ofSimpleGraph G₂) := by
    change (G₁ ⊔ G₂).edgeSet ⊆ G₁.edgeSet ∪ G₂.edgeSet
    rw [SimpleGraph.edgeSet_sup]
  have hconn₀ : (Graph.ofSimpleGraph (G₁ ⊓ G₂)).Connected := by
    obtain ⟨v₀⟩ := hconn.nonempty
    rw [Graph.connected_iff_forall_reachable]
    exact ⟨⟨v₀, trivial⟩, fun x y _ _ ↦
      (SimpleGraph.reachable_ofSimpleGraph_iff (G₁ ⊓ G₂) x y).mpr (hconn x y)⟩
  exact multigraphBasisNumber_le_add_of_cover_of_connected hle₁ hle₂ hcov hH₀₁ hH₀₂ rfl hconn₀

/-- Equality-form simple-graph union basis-number bound: if `G₁ ⊔ G₂ = G` and
`(G₁ ⊓ G₂).Connected`, then `basisNumber G ≤ basisNumber G₁ + basisNumber G₂`. -/
theorem basisNumber_le_add_of_sup_eq_of_inf_connected {V : Type*} [Finite V]
    {G G₁ G₂ : SimpleGraph V} (hsup : G₁ ⊔ G₂ = G) (hconn : (G₁ ⊓ G₂).Connected) :
    basisNumber G ≤ basisNumber G₁ + basisNumber G₂ :=
  hsup ▸ basisNumber_sup_le_add_of_inf_connected hconn

end UnionOverConnectedIntersection

end Papers.arxiv_2412_18595
