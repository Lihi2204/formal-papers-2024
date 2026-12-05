module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Mary, "Enumeration of minimal
   transversals of hypergraphs of bounded VC-dimension", arXiv:2407.00694,
   https://arxiv.org/abs/2407.00694. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Girth
public import PaperLib.Combinatorics.Hypergraph.Metric
public import Papers.arxiv_2407_00694.Preliminaries
public import Papers.arxiv_2407_00694.TransHypPrimitives

/-!
# Subhypergraph Containment, Universal VC-Dimension Classes, and Reduction Hypergraphs

This module formalizes Section 4 (`\label{sec:closed}`, lines 466–539) of Arnaud Mary,
*Enumeration of minimal transversals of hypergraphs of bounded VC-dimension* (`arXiv:2407.00694`,
2026-01-30 revision):

1. **Section 4.1:** any hypergraph `H`
   (with `H.Nonempty`, or when `∅ ∉ G.2` using `nonemptyPartialSub`) contains every finite
   hypergraph `G` on at most `H.vcDim` vertices as a partial subhypergraph
   (`exists_partialSub_iso_of_le_vcDim`, `exists_nonemptyPartialSub_iso_of_le_vcDim`,
   `exists_partialSub_iso_finHypergraph`), so every proper class `C : Set FinHypergraph` closed
   under partial subhypergraphs (`IsClosedUnderPartialSub`) has bounded VC-dimension
   (`exists_vcDim_lt_of_isClosedUnderPartialSub`).
2. **Section 4.2 (subhypergraph relations and forbidden classes):** the five subhypergraph
   containment relations (`IsPartialHypergraphCopy*`, `IsInducedSubhypergraphCopy*`,
   `IsPartialSubhypergraphCopy*`, `IsEdgeInducedSubhypergraphCopy*`, `IsRestrictionCopy*`) and
   the three forbidden classes `forbidsEdgeInduced`, `forbidsRestriction`, and `forbidsInducedSub`,
   together with the independent-set / minimal-transversal characterization of
   `forbidsRestriction ⟨k, ∅⟩` and the VC-dimension analysis of forbidding complete hypergraphs.
3. **Section 4.2:** the reduction hypergraphs
   `hatUp`, `hatDownEq`, and `hatDownLe`, exact descriptions of their transversal duals, and the
   sharpness counterexample for `hatDownEq`.

## Main declarations

- `Papers.arxiv_2407_00694.exists_partialSub_iso_of_le_vcDim`,
  `Papers.arxiv_2407_00694.exists_nonemptyPartialSub_iso_of_le_vcDim`,
  `Papers.arxiv_2407_00694.exists_partialSub_iso_finHypergraph`,
  `Papers.arxiv_2407_00694.IsClosedUnderPartialSub`,
  `Papers.arxiv_2407_00694.vcDim_lt_of_isClosedUnderPartialSub_of_nonempty`,
  `Papers.arxiv_2407_00694.vcDim_lt_of_isClosedUnderPartialSub_of_empty_notMem`,
  `Papers.arxiv_2407_00694.exists_vcDim_lt_of_isClosedUnderPartialSub`: universal VC-dimension
  embedding and bounded VC-dimension of proper partial-subhypergraph-closed classes.
- `Papers.arxiv_2407_00694.IsPartialHypergraphCopyOn`,
  `Papers.arxiv_2407_00694.IsInducedSubhypergraphCopyOn`,
  `Papers.arxiv_2407_00694.IsPartialSubhypergraphCopyOn`,
  `Papers.arxiv_2407_00694.IsEdgeInducedSubhypergraphCopyOn`,
  `Papers.arxiv_2407_00694.IsRestrictionCopyOn`,
  `Papers.arxiv_2407_00694.IsPartialHypergraphCopy`,
  `Papers.arxiv_2407_00694.IsInducedSubhypergraphCopy`,
  `Papers.arxiv_2407_00694.IsPartialSubhypergraphCopy`,
  `Papers.arxiv_2407_00694.IsEdgeInducedSubhypergraphCopy`,
  `Papers.arxiv_2407_00694.IsRestrictionCopy`: the five subhypergraph containment relations.
- `Papers.arxiv_2407_00694.forbidsEdgeInduced`,
  `Papers.arxiv_2407_00694.forbidsRestriction`,
  `Papers.arxiv_2407_00694.forbidsInducedSub`,
  `Papers.arxiv_2407_00694.completeNonemptyFinHypergraph`,
  `Papers.arxiv_2407_00694.vcDim_lt_of_mem_forbidsInducedSub_completeNonempty`,
  `Papers.arxiv_2407_00694.forbidsInducedSub_complete_counterexample`,
  `Papers.arxiv_2407_00694.forbidsInducedSub_completeNonempty_counterexample_one`,
  `Papers.arxiv_2407_00694.forbidsInducedSub_completeNonempty_counterexample_two`,
  `Papers.arxiv_2407_00694.not_isPartialSubhypergraphCopy_complete_iff_vcDim_lt`,
  `Papers.arxiv_2407_00694.mem_forbidsRestriction_empty_iff`,
  `Papers.arxiv_2407_00694.card_sdiff_lt_of_mem_forbidsRestriction_empty`: forbidden classes and
  special-case characterizations.
- `Papers.arxiv_2407_00694.hatUp`, `Papers.arxiv_2407_00694.hatUpEdges`,
  `Papers.arxiv_2407_00694.hatDownEq`, `Papers.arxiv_2407_00694.hatDownEqEdges`,
  `Papers.arxiv_2407_00694.hatDownLe`, `Papers.arxiv_2407_00694.hatDownLeEdges`,
  `Papers.arxiv_2407_00694.card_hatUp_snd`,
  `Papers.arxiv_2407_00694.mem_transversalDual_hatUp_iff`,
  `Papers.arxiv_2407_00694.transversalDual_hatUp_eq_of_nonempty`,
  `Papers.arxiv_2407_00694.insert_last_mem_transversalDual_hatDownEq_iff`,
  `Papers.arxiv_2407_00694.le_card_add_of_mem_transversalDual_hatDownEq_of_last_notMem`,
  `Papers.arxiv_2407_00694.transversalDual_hatDownEq_eq`,
  `Papers.arxiv_2407_00694.prop_hatdown_strict_gt_counterexample`,
  `Papers.arxiv_2407_00694.transversalDual_hatDownLe_eq`: reduction hypergraphs and exact
  transversal-dual characterizations.

## Source correspondence

From `vcdim4.tex` (`arXiv:2407.00694`, 2026-01-30 revision):

- Section 4.1 (`\label{lem:universalvc}`, lines 472–477): `exists_partialSub_iso_of_le_vcDim`,
  `exists_nonemptyPartialSub_iso_of_le_vcDim`, `exists_partialSub_iso_finHypergraph`.
- Section 4.1 (`\label{prop:partial-vc}`, lines 479–484): `IsClosedUnderPartialSub`,
  `vcDim_lt_of_isClosedUnderPartialSub_of_nonempty`,
  `vcDim_lt_of_isClosedUnderPartialSub_of_empty_notMem`,
  `exists_vcDim_lt_of_isClosedUnderPartialSub`.
- Section 4.2 (lines 491–509): five subhypergraph copy predicates, `forbidsEdgeInduced`,
  `forbidsRestriction`, `forbidsInducedSub`, `completeNonemptyFinHypergraph`,
  `vcDim_lt_of_mem_forbidsInducedSub_completeNonempty`,
  `not_isPartialSubhypergraphCopy_complete_iff_vcDim_lt`, `mem_forbidsRestriction_empty_iff`,
  `card_sdiff_lt_of_mem_forbidsRestriction_empty`.
- Section 4.2 (`\label{prop:hatup}`, lines 511–528): `hatUp`, `hatUpEdges`,
  `mem_transversalDual_hatUp_iff`, `mem_transversalDual_hatUp_iff_of_nonempty`,
  `transversalDual_hatUp_eq_of_nonempty`, `transversalDual_hatUp_empty_eq`.
- Section 4.2 (`\label{prop:hatdown}`, lines 511–538): `hatDownEq`, `hatDownEqEdges`, `hatDownLe`,
  `hatDownLeEdges`, `insert_last_mem_transversalDual_hatDownEq_iff`,
  `le_card_add_of_mem_transversalDual_hatDownEq_of_last_notMem`, `transversalDual_hatDownEq_eq`,
  `prop_hatdown_strict_gt_counterexample`, `transversalDual_hatDownLe_eq`.

## Formalization Notes

1. Section 4.2 (line 507): the remark states that for the complete hypergraph `F` on `k` vertices,
   `forbidsInducedSub F` coincides with `{H | H.2.vcDim < k}`. Under `Hypergraph.trace` (line 495,
   dropping empty intersections), `⟨k, Finset.univ⟩` (which contains `∅`) cannot occur in any
   hypergraph (`forbidsInducedSub_complete_counterexample`), and for `completeNonemptyFinHypergraph`
   only `H ∈ forbidsInducedSub F → H.2.vcDim < k` holds; the converse fails already on Sperner
   hypergraphs (`forbidsInducedSub_completeNonempty_counterexample_one`,
   `forbidsInducedSub_completeNonempty_counterexample_two`). An exact iff holds for `partialSub`
   (`not_isPartialSubhypergraphCopy_complete_iff_vcDim_lt`).
2. Section 4.2 (`\label{prop:hatdown}`, line 533): the statement writes "larger than `n - k + 1`"
   whereas the proof (line 536) establishes the sharp bound `n - k + 1 ≤ |T|` (`I.1 + 1 ≤ #T + k`),
   achieved at `I₀ = ⟨2, {{0, 1}}⟩`, `k = 2` (`prop_hatdown_strict_gt_counterexample`). Moreover,
   line 511 prose specifies `|X| = k` (`hatDownEq`) while line 514 display specifies `|X| ≤ k`
   (`hatDownLe`), on which `{Fin.last I.1}` is a hyperedge and every minimal transversal of `I`
   lifts via `insert (Fin.last I.1)`.

(Boundary note: for `hatUp`, when `I.2 = ∅`, `(hatUp k ⟨n, ∅⟩).2.transversalDual = {∅}`.)
-/

@[expose] public section

namespace Papers.arxiv_2407_00694

open Finset Hypergraph

/-! ### Internal helpers for `Hypergraph.Iso` and `Fin` embeddings -/

section Helpers

private lemma card_eq_card_of_iso_toSimpleHypergraph {V W : Type*} {P : Hypergraph V}
    {V' : Finset V} [Fintype W] {F : Finset (Finset W)}
    (hVP : V(P) = (V' : Set V)) (φ : P.Iso F.toSimpleHypergraph) :
    #V' = Fintype.card W := by
  have hcard : Nat.card V(P) = Nat.card V(F.toSimpleHypergraph) := Nat.card_congr φ.toEquiv
  rw [hVP, toSimpleHypergraph_vertexSet, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    Set.ncard_coe_finset, Set.ncard_univ, Nat.card_eq_fintype_card] at hcard
  exact hcard

private def vertexEquivToSimple {V W : Type*} {P : Hypergraph V} {V' : Finset V}
    {F : Finset (Finset W)} (hVP : V(P) = (V' : Set V)) (e : V' ≃ W) :
    V(P) ≃ V(F.toSimpleHypergraph) where
  toFun x := ⟨e ⟨x.1, Finset.mem_coe.mp (hVP ▸ x.2)⟩,
    by rw [toSimpleHypergraph_vertexSet]; exact Set.mem_univ _⟩
  invFun y := ⟨(e.symm y.1).1, by rw [hVP]; exact (e.symm y.1).2⟩
  left_inv x := Subtype.ext <| by
    simp only [Equiv.symm_apply_apply]
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

private lemma mapSet_vertexEquivToSimple {V W : Type*} [DecidableEq V] [DecidableEq W]
    {P : Hypergraph V} {V' : Finset V} {F : Finset (Finset W)}
    (hVP : V(P) = (V' : Set V)) (e : V' ≃ W) (A : Finset V) :
    Hypergraph.mapSet (vertexEquivToSimple (F := F) hVP e) ((A : Set V) ∩ (V' : Set V)) =
      (((V'.attach.filter fun v ↦ v.1 ∈ A).image e : Finset W) : Set W) := by
  ext i
  rw [Hypergraph.mem_mapSet_iff]
  simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
    Finset.mem_attach, true_and, vertexEquivToSimple, Equiv.coe_fn_mk]
  refine ⟨fun ⟨x, ⟨hxA, hxV'⟩, hx⟩ ↦ ⟨⟨x.1, hxV'⟩, hxA, hx⟩,
    fun ⟨v, hvA, hv⟩ ↦ ⟨⟨v.1, by rw [hVP]; exact v.2⟩, ⟨hvA, v.2⟩, hv⟩⟩

private lemma image_filter_attach_eq_of_inter_eq {V W : Type*} [DecidableEq V] [DecidableEq W]
    {V' A : Finset V} {e : V' ≃ W} {F : Finset W}
    (hVA : V' ∩ A = (V'.attach.filter fun v ↦ e v ∈ F).image Subtype.val) :
    (V'.attach.filter fun v ↦ v.1 ∈ A).image e = F := by
  ext i
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨v, hvA, rfl⟩
    have hvT : v.1 ∈ (V'.attach.filter fun w ↦ e w ∈ F).image Subtype.val :=
      hVA ▸ Finset.mem_inter.mpr ⟨v.2, hvA⟩
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp hvT
    exact Subtype.ext hwv ▸ (Finset.mem_filter.mp hw).2
  · intro hiF
    refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
    have hmem : (e.symm i).1 ∈ (V'.attach.filter fun w ↦ e w ∈ F).image Subtype.val :=
      Finset.mem_image.mpr
        ⟨e.symm i, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, by simpa using hiF⟩, rfl⟩
    exact (Finset.mem_inter.mp (hVA.symm ▸ hmem)).2

private lemma trace_iso_completeNonempty_of_shatters {V : Type*} [DecidableEq V]
    {H : Finset (Finset V)} {V' : Finset V} {k : ℕ}
    (hshat : ∀ T ⊆ V', T.Nonempty → ∃ A ∈ H, V' ∩ A = T) (e : V' ≃ Fin k) :
    Nonempty ((H.toSimpleHypergraph.trace (V' : Set V)).Iso
      ((Finset.univ.filter Finset.Nonempty : Finset (Finset (Fin k))).toSimpleHypergraph)) := by
  let P := H.toSimpleHypergraph.trace (V' : Set V)
  have hVP : V(P) = (V' : Set V) := by
    rw [trace_vertexSet, toSimpleHypergraph_vertexSet, Set.univ_inter]
  let φ := vertexEquivToSimple (F := Finset.univ.filter Finset.Nonempty) hVP e
  refine ⟨Hypergraph.Iso.ofBijectiveEdges φ ?_ ?_⟩
  · intro f hf
    obtain ⟨u, hu, hne, rfl⟩ := mem_trace_edgeSet_iff.mp hf
    obtain ⟨A, _, rfl⟩ := (toSimpleHypergraph_edgeSet H).subset hu
    rw [mapSet_vertexEquivToSimple hVP e A, coe_mem_edgeSet_toSimpleHypergraph_iff,
      Finset.mem_filter]
    obtain ⟨x, hxA, hxV'⟩ := hne
    exact ⟨Finset.mem_univ _, ⟨e ⟨x, hxV'⟩, Finset.mem_image.mpr
      ⟨⟨x, hxV'⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hxA⟩, rfl⟩⟩⟩
  · intro g hg
    obtain ⟨F, hFG, rfl⟩ := (toSimpleHypergraph_edgeSet _).subset hg
    have hFne : F.Nonempty := (Finset.mem_filter.mp hFG).2
    let T : Finset V := (V'.attach.filter fun v ↦ e v ∈ F).image Subtype.val
    have hTV' : T ⊆ V' := fun _ hx ↦ by
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx; exact v.2
    obtain ⟨i₀, hi₀⟩ := hFne
    have hTne : T.Nonempty := ⟨(e.symm i₀).1, Finset.mem_image.mpr
      ⟨e.symm i₀, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, by simpa using hi₀⟩, rfl⟩⟩
    obtain ⟨A, hAH, hVA⟩ := hshat T hTV' hTne
    have himg := image_filter_attach_eq_of_inter_eq hVA
    have hne : ((A : Set V) ∩ (V' : Set V)).Nonempty := by
      obtain ⟨x, hxT⟩ := hTne
      exact ⟨x, (Finset.mem_inter.mp (hVA.symm ▸ hxT)).2, hTV' hxT⟩
    have hAV : (A : Set V) ∩ (V' : Set V) ∈ E(P) :=
      mem_trace_edgeSet_iff.mpr ⟨A, coe_mem_edgeSet_toSimpleHypergraph_iff.mpr hAH, hne, rfl⟩
    have hmap : Hypergraph.mapSet φ ((A : Set V) ∩ (V' : Set V)) = (F : Set (Fin k)) := by
      rw [mapSet_vertexEquivToSimple hVP e A, himg]
    rw [← hmap, Hypergraph.mapSet_symm_mapSet φ (P.subset_vertexSet_of_mem_edgeSet hAV)]
    exact hAV

private lemma iso_of_empty_vertices_and_edges {V W : Type*} {P : Hypergraph V} {Q : Hypergraph W}
    (hVP : V(P) = ∅) (hVQ : V(Q) = ∅) (hEP : E(P) = ∅) (hEQ : E(Q) = ∅) :
    Nonempty (P.Iso Q) :=
  ⟨Hypergraph.Iso.ofBijectiveEdges
    { toFun := fun x ↦ False.elim (by rw [hVP] at x; exact Set.notMem_empty x.1 x.2)
      invFun := fun y ↦ False.elim (by rw [hVQ] at y; exact Set.notMem_empty y.1 y.2)
      left_inv := fun x ↦ False.elim (by rw [hVP] at x; exact Set.notMem_empty x.1 x.2)
      right_inv := fun y ↦ False.elim (by rw [hVQ] at y; exact Set.notMem_empty y.1 y.2) }
    (fun e he ↦ False.elim (by rw [hEP] at he; exact Set.notMem_empty e he))
    (fun f hf ↦ False.elim (by rw [hEQ] at hf; exact Set.notMem_empty f hf))⟩

private lemma shatters_pullback_from_partialSub {V : Type*} [DecidableEq V]
    {H : Finset (Finset V)} {V' : Finset V} {E' : Finset (Finset V)} (hE' : E' ⊆ H) {k : ℕ}
    (φ : (partialSub H.toSimpleHypergraph (V' : Set V)
      ((↑) '' (E' : Set (Finset V)))).Iso
      (Finset.univ : Finset (Finset (Fin k))).toSimpleHypergraph) :
    H.Shatters V' := by
  intro T hTV'
  let F : Finset (Fin k) := Finset.univ.filter fun i ↦
    (φ.toEquiv.symm ⟨i, by rw [toSimpleHypergraph_vertexSet]; exact Set.mem_univ _⟩ : V) ∈ T
  have hFedge : (F : Set (Fin k)) ∈ E((Finset.univ : Finset (Finset (Fin k))).toSimpleHypergraph) :=
    coe_mem_edgeSet_toSimpleHypergraph_iff.mpr (Finset.mem_univ F)
  obtain ⟨e, ⟨⟨A, hAE', rfl⟩, _⟩, hAe⟩ := mem_partialSub_edgeSet_iff.mp
    (φ.symm_mapSet_mem_edgeSet hFedge)
  refine ⟨A, hE' hAE', ?_⟩
  ext x
  rw [Finset.mem_inter]
  constructor
  · rintro ⟨hxV', hxA⟩
    have hxmem : x ∈ (A : Set V) ∩ (V' : Set V) := ⟨hxA, hxV'⟩
    rw [hAe, φ.symm.mem_mapSet_iff] at hxmem
    obtain ⟨hxP, hxF⟩ := hxmem
    have hxF' : (φ.toEquiv ⟨x, hxP⟩ : Fin k) ∈ F := by
      have hsym : φ.symm.toEquiv.symm ⟨x, hxP⟩ = φ.toEquiv ⟨x, hxP⟩ := rfl
      rw [hsym, Finset.mem_coe] at hxF
      exact hxF
    have hT := (Finset.mem_filter.mp hxF').2
    have hval : (φ.toEquiv.symm ⟨(φ.toEquiv ⟨x, hxP⟩).1, (φ.toEquiv ⟨x, hxP⟩).2⟩ : V) = x :=
      congrArg Subtype.val (φ.toEquiv.symm_apply_apply ⟨x, hxP⟩)
    exact hval ▸ hT
  · intro hxT
    have hxV' : x ∈ V' := hTV' hxT
    have hxP : x ∈ V(partialSub H.toSimpleHypergraph (V' : Set V)
        ((↑) '' (E' : Set (Finset V)))) := by
      rw [partialSub_vertexSet, toSimpleHypergraph_vertexSet, Set.univ_inter]
      exact hxV'
    have hxF : (φ.toEquiv ⟨x, hxP⟩ : Fin k) ∈ F := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hval : (φ.toEquiv.symm ⟨(φ.toEquiv ⟨x, hxP⟩).1, (φ.toEquiv ⟨x, hxP⟩).2⟩ : V) = x :=
        congrArg Subtype.val (φ.toEquiv.symm_apply_apply ⟨x, hxP⟩)
      exact hval.symm ▸ hxT
    have hxmem : x ∈ φ.symm.mapSet (F : Set (Fin k)) := by
      rw [φ.symm.mem_mapSet_iff]
      refine ⟨hxP, ?_⟩
      have hsym : φ.symm.toEquiv.symm ⟨x, hxP⟩ = φ.toEquiv ⟨x, hxP⟩ := rfl
      rw [hsym, Finset.mem_coe]
      exact hxF
    rw [← hAe] at hxmem
    exact ⟨hxV', hxmem.1⟩

private lemma finset_castAdd_ne_natAdd {n k : ℕ} (i : Fin n) (r : Fin k) :
    Fin.castAddEmb k i ≠ Fin.natAdd n r := fun h ↦ by
  have hv := congrArg Fin.val h
  rw [Fin.castAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

private lemma finset_castSucc_ne_last {n : ℕ} (i : Fin n) :
    Fin.castSuccEmb i ≠ Fin.last n := fun h ↦ by
  have hv := congrArg Fin.val h
  rw [Fin.castSuccEmb_apply, Fin.val_castSucc, Fin.val_last] at hv
  omega

private lemma eq_map_castAddEmb_of_forall_natAdd_notMem {n k : ℕ} (T : Finset (Fin (n + k)))
    (hnot : ∀ r : Fin k, Fin.natAdd n r ∉ T) :
    (Finset.univ.filter fun i : Fin n ↦ Fin.castAddEmb k i ∈ T).map (Fin.castAddEmb k) = T := by
  ext x
  refine Fin.addCases (fun i ↦ ?_) (fun r ↦ ?_) x
  · rw [Finset.mem_map]
    refine ⟨fun ⟨j, hj, hji⟩ ↦ ?_, fun hi ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩⟩
    have hjeq : j = i := Fin.castAdd_injective n k hji
    exact hjeq ▸ (Finset.mem_filter.mp hj).2
  · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, hnot r, iff_false,
      not_exists, not_and]
    exact fun i _ h ↦ finset_castAdd_ne_natAdd i r h

private lemma eq_map_castSuccEmb_of_last_notMem {n : ℕ} (T : Finset (Fin (n + 1)))
    (hnot : Fin.last n ∉ T) :
    (Finset.univ.filter fun i : Fin n ↦ Fin.castSuccEmb i ∈ T).map Fin.castSuccEmb = T := by
  ext x
  refine Fin.lastCases ?_ (fun i ↦ ?_) x
  · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, hnot, iff_false,
      not_exists, not_and]
    exact fun i _ h ↦ finset_castSucc_ne_last i h
  · rw [Finset.mem_map]
    refine ⟨fun ⟨j, hj, hji⟩ ↦ ?_, fun hi ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩⟩
    have hjeq : j = i := Fin.castSucc_injective n hji
    exact hjeq ▸ (Finset.mem_filter.mp hj).2

private lemma eq_insert_last_map_castSuccEmb_of_last_mem {n : ℕ} (T : Finset (Fin (n + 1)))
    (hmem : Fin.last n ∈ T) :
    insert (Fin.last n)
      ((Finset.univ.filter fun i : Fin n ↦ Fin.castSuccEmb i ∈ T).map Fin.castSuccEmb) = T := by
  ext x
  refine Fin.lastCases ?_ (fun i ↦ ?_) x
  · simp [hmem]
  · rw [Finset.mem_insert, Finset.mem_map]
    refine ⟨?_, fun hi ↦ Or.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩⟩
    rintro (hlast | ⟨j, hj, hji⟩)
    · exact False.elim (finset_castSucc_ne_last i hlast)
    · have hjeq : j = i := Fin.castSucc_injective n hji
      exact hjeq ▸ (Finset.mem_filter.mp hj).2

end Helpers

/-! ### Section 4.1: Universal VC-Dimension Property and Closed Classes -/

section UniversalVC

private lemma partialSub_iso_of_shatters_and_equiv {V : Type*} [DecidableEq V]
    {H : Finset (Finset V)} {V' : Finset V} (hshat : H.Shatters V') {G : FinHypergraph}
    (e : V' ≃ Fin G.1) :
    let E' := H.filter fun A ↦ (V'.attach.filter fun v ↦ v.1 ∈ A).image e ∈ G.2
    E' ⊆ H ∧
      Nonempty ((partialSub H.toSimpleHypergraph (V' : Set V)
        ((↑) '' (E' : Set (Finset V)))).Iso G.2.toSimpleHypergraph) := by
  let E' : Finset (Finset V) :=
    H.filter fun A ↦ (V'.attach.filter fun v ↦ v.1 ∈ A).image e ∈ G.2
  refine ⟨Finset.filter_subset _ H, ?_⟩
  let P := partialSub H.toSimpleHypergraph (V' : Set V) ((↑) '' (E' : Set (Finset V)))
  have hVP : V(P) = (V' : Set V) := by
    rw [partialSub_vertexSet, toSimpleHypergraph_vertexSet, Set.univ_inter]
  let φ := vertexEquivToSimple (F := G.2) hVP e
  refine ⟨Hypergraph.Iso.ofBijectiveEdges φ ?_ ?_⟩
  · intro f hf
    obtain ⟨_, ⟨⟨A, hAE', rfl⟩, _⟩, rfl⟩ := mem_partialSub_edgeSet_iff.mp hf
    rw [mapSet_vertexEquivToSimple hVP e A, coe_mem_edgeSet_toSimpleHypergraph_iff]
    exact (Finset.mem_filter.mp hAE').2
  · intro g hg
    obtain ⟨F, hFG, rfl⟩ := (toSimpleHypergraph_edgeSet G.2).subset hg
    let T : Finset V := (V'.attach.filter fun v ↦ e v ∈ F).image Subtype.val
    have hTV' : T ⊆ V' := fun _ hx ↦ by
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx; exact v.2
    obtain ⟨A, hAH, hVA⟩ := hshat hTV'
    have himg := image_filter_attach_eq_of_inter_eq hVA
    have hAE' : A ∈ E' := Finset.mem_filter.mpr ⟨hAH, himg ▸ hFG⟩
    have hAV : (A : Set V) ∩ (V' : Set V) ∈ E(P) :=
      mem_partialSub_edgeSet_iff.mpr
        ⟨A, ⟨⟨A, hAE', rfl⟩, coe_mem_edgeSet_toSimpleHypergraph_iff.mpr hAH⟩, rfl⟩
    have hmap : Hypergraph.mapSet φ ((A : Set V) ∩ (V' : Set V)) = (F : Set (Fin G.1)) := by
      rw [mapSet_vertexEquivToSimple hVP e A, himg]
    rw [← hmap, Hypergraph.mapSet_symm_mapSet φ (P.subset_vertexSet_of_mem_edgeSet hAV)]
    exact hAV

/-- **Universal VC-dimension embedding:** if `H` is nonempty and
`G.1 ≤ H.vcDim`, then `H` contains an isomorphic copy of `G` as a partial subhypergraph. -/
theorem exists_partialSub_iso_of_le_vcDim {V : Type*} [DecidableEq V]
    {H : Finset (Finset V)} (hH : H.Nonempty) {G : FinHypergraph} (hle : G.1 ≤ H.vcDim) :
    ∃ V' : Finset V, ∃ E' ⊆ H,
      Nonempty ((partialSub H.toSimpleHypergraph (V' : Set V)
        ((↑) '' (E' : Set (Finset V)))).Iso G.2.toSimpleHypergraph) := by
  obtain ⟨S, hScard, hSshat⟩ := exists_shatters_card_eq_vcDim hH
  obtain ⟨V', hV'S, hV'card⟩ := Finset.exists_subset_card_eq (hle.trans_eq hScard.symm)
  let e : V' ≃ Fin G.1 := Fintype.equivFinOfCardEq (by simpa using hV'card)
  have hres := partialSub_iso_of_shatters_and_equiv (G := G) (hSshat.mono_right hV'S) e
  exact ⟨V', _, hres.1, hres.2⟩

/-- **Nonempty-edge universal VC-dimension embedding:** when `∅ ∉ G.2`
and `G.1 ≤ H.vcDim` (including when `H = ∅`), `H` contains `G` both as a `partialSub` and as a
`nonemptyPartialSub`. -/
theorem exists_nonemptyPartialSub_iso_of_le_vcDim {V : Type*} [DecidableEq V]
    {H : Finset (Finset V)} {G : FinHypergraph} (hG : ∅ ∉ G.2) (hle : G.1 ≤ H.vcDim) :
    ∃ V' : Finset V, ∃ E' ⊆ H,
      Nonempty ((partialSub H.toSimpleHypergraph (V' : Set V)
        ((↑) '' (E' : Set (Finset V)))).Iso G.2.toSimpleHypergraph) ∧
      Nonempty ((nonemptyPartialSub H.toSimpleHypergraph (V' : Set V)
        ((↑) '' (E' : Set (Finset V)))).Iso G.2.toSimpleHypergraph) := by
  rcases H.eq_empty_or_nonempty with rfl | hH
  · rw [vcDim_empty, Nat.le_zero] at hle
    have hG2 : G.2 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun F hF ↦ by
      have hFe : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i _ ↦ Fin.elim0 (hle ▸ i)
      exact hG (hFe ▸ hF)
    have hVG : V(G.2.toSimpleHypergraph) = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun y _ ↦ Fin.elim0 (hle ▸ y)
    have hEG : E(G.2.toSimpleHypergraph) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun f hf ↦ by
      obtain ⟨F, hF, _⟩ := (toSimpleHypergraph_edgeSet G.2).subset hf
      rw [hG2] at hF
      exact Finset.notMem_empty F hF
    refine ⟨∅, ∅, Finset.Subset.rfl, ?_, ?_⟩
    · exact iso_of_empty_vertices_and_edges
        (by rw [partialSub_vertexSet, Finset.coe_empty, Set.inter_empty]) hVG
        (by ext d; simp) hEG
    · exact iso_of_empty_vertices_and_edges
        (by rw [nonemptyPartialSub_vertexSet, Finset.coe_empty, Set.inter_empty]) hVG
        (by ext d; simp) hEG
  · obtain ⟨S, hScard, hSshat⟩ := exists_shatters_card_eq_vcDim hH
    obtain ⟨V', hV'S, hV'card⟩ := Finset.exists_subset_card_eq (hle.trans_eq hScard.symm)
    let e : V' ≃ Fin G.1 := Fintype.equivFinOfCardEq (by simpa using hV'card)
    let E' : Finset (Finset V) :=
      H.filter fun A ↦ (V'.attach.filter fun v ↦ v.1 ∈ A).image e ∈ G.2
    obtain ⟨hE'H, hIso⟩ := partialSub_iso_of_shatters_and_equiv (G := G) (hSshat.mono_right hV'S) e
    have hEq :
        nonemptyPartialSub H.toSimpleHypergraph (V' : Set V) ((↑) '' (E' : Set (Finset V))) =
          partialSub H.toSimpleHypergraph (V' : Set V) ((↑) '' (E' : Set (Finset V))) := by
      refine Hypergraph.ext rfl (Set.ext fun d ↦ ?_)
      rw [mem_nonemptyPartialSub_edgeSet_iff, mem_partialSub_edgeSet_iff]
      refine ⟨fun ⟨u, hu, _, hd⟩ ↦ ⟨u, hu, hd⟩, fun ⟨u, hu, hd⟩ ↦ ?_⟩
      obtain ⟨⟨A, hAE', rfl⟩, hAH⟩ := hu
      have himg : ((V'.attach.filter fun v ↦ v.1 ∈ A).image e).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ hG (hemp ▸ (Finset.mem_filter.mp hAE').2)
      obtain ⟨i, hi⟩ := himg
      obtain ⟨v, hvA, _⟩ := Finset.mem_image.mp hi
      exact ⟨(A : Set V), ⟨⟨A, hAE', rfl⟩, hAH⟩, ⟨v.1, (Finset.mem_filter.mp hvA).2, v.2⟩, hd⟩
    refine ⟨V', E', hE'H, hIso, ?_⟩
    rw [hEq]
    exact hIso

/-- `FinHypergraph` specialization of `exists_partialSub_iso_of_le_vcDim`. -/
theorem exists_partialSub_iso_finHypergraph {H G : FinHypergraph} (hH : H.2.Nonempty)
    (hle : G.1 ≤ H.2.vcDim) :
    ∃ V' : Finset (Fin H.1), ∃ E' ⊆ H.2,
      Nonempty ((partialSub H.2.toSimpleHypergraph (V' : Set (Fin H.1))
        ((↑) '' (E' : Set (Finset (Fin H.1))))).Iso G.2.toSimpleHypergraph) :=
  exists_partialSub_iso_of_le_vcDim hH hle

/-- A class `C : Set FinHypergraph` is closed under partial subhypergraphs if every finite
hypergraph isomorphic to a `partialSub` of a member `H ∈ C` also belongs to `C`. -/
def IsClosedUnderPartialSub (C : Set FinHypergraph) : Prop :=
  ∀ ⦃H : FinHypergraph⦄, H ∈ C → ∀ (G : FinHypergraph) (V' : Finset (Fin H.1))
    (E' : Finset (Finset (Fin H.1))), E' ⊆ H.2 →
    Nonempty ((partialSub H.2.toSimpleHypergraph (V' : Set (Fin H.1))
      ((↑) '' (E' : Set (Finset (Fin H.1))))).Iso G.2.toSimpleHypergraph) →
    G ∈ C

lemma isClosedUnderPartialSub_def (C : Set FinHypergraph) :
    IsClosedUnderPartialSub C =
      (∀ ⦃H : FinHypergraph⦄, H ∈ C → ∀ (G : FinHypergraph) (V' : Finset (Fin H.1))
        (E' : Finset (Finset (Fin H.1))), E' ⊆ H.2 →
        Nonempty ((partialSub H.2.toSimpleHypergraph (V' : Set (Fin H.1))
          ((↑) '' (E' : Set (Finset (Fin H.1))))).Iso G.2.toSimpleHypergraph) →
        G ∈ C) := rfl

lemma isClosedUnderPartialSub_iff {C : Set FinHypergraph} :
    IsClosedUnderPartialSub C ↔
      ∀ ⦃H : FinHypergraph⦄, H ∈ C → ∀ (G : FinHypergraph) (V' : Finset (Fin H.1))
        (E' : Finset (Finset (Fin H.1))), E' ⊆ H.2 →
        Nonempty ((partialSub H.2.toSimpleHypergraph (V' : Set (Fin H.1))
          ((↑) '' (E' : Set (Finset (Fin H.1))))).Iso G.2.toSimpleHypergraph) →
        G ∈ C := Iff.rfl

/-- If `C` is closed under partial subhypergraphs and `F ∉ C`, then every hyperedge-nonempty
`H ∈ C` satisfies `H.2.vcDim < F.1`. -/
theorem vcDim_lt_of_isClosedUnderPartialSub_of_nonempty {C : Set FinHypergraph}
    (hC : IsClosedUnderPartialSub C) {F : FinHypergraph} (hF : F ∉ C)
    {H : FinHypergraph} (hH : H ∈ C) (hHne : H.2.Nonempty) : H.2.vcDim < F.1 := by
  by_contra hge
  obtain ⟨V', E', hE', hIso⟩ := exists_partialSub_iso_finHypergraph hHne (not_lt.mp hge)
  exact hF (hC hH F V' E' hE' hIso)

/-- If `C` is closed under partial subhypergraphs and `F ∉ C` has `∅ ∉ F.2`, then every `H ∈ C`
satisfies `H.2.vcDim < F.1`. -/
theorem vcDim_lt_of_isClosedUnderPartialSub_of_empty_notMem {C : Set FinHypergraph}
    (hC : IsClosedUnderPartialSub C) {F : FinHypergraph} (hF : F ∉ C) (hFe : ∅ ∉ F.2)
    {H : FinHypergraph} (hH : H ∈ C) : H.2.vcDim < F.1 := by
  by_contra hge
  obtain ⟨V', E', hE', hIso, _⟩ :=
    exists_nonemptyPartialSub_iso_of_le_vcDim (H := H.2) hFe (not_lt.mp hge)
  exact hF (hC hH F V' E' hE' hIso)

/-- **Bounded VC-dimension of proper partial-subhypergraph-closed classes:** if `C : Set
FinHypergraph` is a proper class closed under partial
subhypergraphs, then there exists `k : ℕ` such that every `H ∈ C` has `H.2.vcDim < k`. -/
theorem exists_vcDim_lt_of_isClosedUnderPartialSub {C : Set FinHypergraph}
    (hC : IsClosedUnderPartialSub C) (hproper : ∃ F : FinHypergraph, F ∉ C) :
    ∃ k : ℕ, ∀ H ∈ C, H.2.vcDim < k := by
  obtain ⟨F, hF⟩ := hproper
  refine ⟨max F.1 1, fun H hH ↦ ?_⟩
  rcases H.2.eq_empty_or_nonempty with h0 | hne
  · rw [h0, vcDim_empty]
    exact lt_of_lt_of_le Nat.zero_lt_one (le_max_right F.1 1)
  · exact lt_of_lt_of_le (vcDim_lt_of_isClosedUnderPartialSub_of_nonempty hC hF hH hne)
      (le_max_left F.1 1)

end UniversalVC

/-! ### Section 4.2: Five Subhypergraph Relations and Forbidden Classes -/

section SubhypergraphTypes

/-- `F : Hypergraph U` occurs as a *partial hypergraph* of `H : Hypergraph V`. -/
def IsPartialHypergraphCopyOn {U V : Type*} (F : Hypergraph U) (H : Hypergraph V) : Prop :=
  ∃ S ⊆ E(H), Nonempty ((H.spanningSub S).Iso F)

lemma isPartialHypergraphCopyOn_def {U V : Type*} (F : Hypergraph U) (H : Hypergraph V) :
    IsPartialHypergraphCopyOn F H = (∃ S ⊆ E(H), Nonempty ((H.spanningSub S).Iso F)) := rfl

lemma isPartialHypergraphCopyOn_iff {U V : Type*} {F : Hypergraph U} {H : Hypergraph V} :
    IsPartialHypergraphCopyOn F H ↔ ∃ S ⊆ E(H), Nonempty ((H.spanningSub S).Iso F) := Iff.rfl

/-- `F : Hypergraph U` occurs as an *induced subhypergraph* (`trace`) of `H : Hypergraph V`. -/
def IsInducedSubhypergraphCopyOn {U V : Type*} (F : Hypergraph U) (H : Hypergraph V) : Prop :=
  ∃ X ⊆ V(H), Nonempty ((H.trace X).Iso F)

lemma isInducedSubhypergraphCopyOn_def {U V : Type*} (F : Hypergraph U) (H : Hypergraph V) :
    IsInducedSubhypergraphCopyOn F H = (∃ X ⊆ V(H), Nonempty ((H.trace X).Iso F)) := rfl

lemma isInducedSubhypergraphCopyOn_iff {U V : Type*} {F : Hypergraph U} {H : Hypergraph V} :
    IsInducedSubhypergraphCopyOn F H ↔ ∃ X ⊆ V(H), Nonempty ((H.trace X).Iso F) := Iff.rfl

/-- `F : Hypergraph U` occurs as a *partial subhypergraph* of `H : Hypergraph V`. -/
def IsPartialSubhypergraphCopyOn {U V : Type*} (F : Hypergraph U) (H : Hypergraph V) : Prop :=
  ∃ X ⊆ V(H), ∃ S ⊆ E(H), Nonempty ((partialSub H X S).Iso F)

lemma isPartialSubhypergraphCopyOn_def {U V : Type*} (F : Hypergraph U) (H : Hypergraph V) :
    IsPartialSubhypergraphCopyOn F H =
      (∃ X ⊆ V(H), ∃ S ⊆ E(H), Nonempty ((partialSub H X S).Iso F)) := rfl

lemma isPartialSubhypergraphCopyOn_iff {U V : Type*} {F : Hypergraph U} {H : Hypergraph V} :
    IsPartialSubhypergraphCopyOn F H ↔
      ∃ X ⊆ V(H), ∃ S ⊆ E(H), Nonempty ((partialSub H X S).Iso F) := Iff.rfl

/-- `F : Hypergraph U` occurs as an *edge-induced subhypergraph* of `H : Hypergraph V`. -/
def IsEdgeInducedSubhypergraphCopyOn {U V : Type*} (F : Hypergraph U) (H : Hypergraph V) : Prop :=
  ∃ S ⊆ E(H), Nonempty ((H.edgeInduce S).Iso F)

lemma isEdgeInducedSubhypergraphCopyOn_def {U V : Type*} (F : Hypergraph U) (H : Hypergraph V) :
    IsEdgeInducedSubhypergraphCopyOn F H = (∃ S ⊆ E(H), Nonempty ((H.edgeInduce S).Iso F)) := rfl

lemma isEdgeInducedSubhypergraphCopyOn_iff {U V : Type*} {F : Hypergraph U} {H : Hypergraph V} :
    IsEdgeInducedSubhypergraphCopyOn F H ↔ ∃ S ⊆ E(H), Nonempty ((H.edgeInduce S).Iso F) :=
  Iff.rfl

/-- `F : Hypergraph U` occurs as a *restriction* (`induce`) of `H : Hypergraph V`. -/
def IsRestrictionCopyOn {U V : Type*} (F : Hypergraph U) (H : Hypergraph V) : Prop :=
  ∃ X ⊆ V(H), Nonempty ((H.induce X).Iso F)

lemma isRestrictionCopyOn_def {U V : Type*} (F : Hypergraph U) (H : Hypergraph V) :
    IsRestrictionCopyOn F H = (∃ X ⊆ V(H), Nonempty ((H.induce X).Iso F)) := rfl

lemma isRestrictionCopyOn_iff {U V : Type*} {F : Hypergraph U} {H : Hypergraph V} :
    IsRestrictionCopyOn F H ↔ ∃ X ⊆ V(H), Nonempty ((H.induce X).Iso F) := Iff.rfl

/-- `F : FinHypergraph` occurs as a *partial hypergraph* of `H : FinHypergraph`. -/
def IsPartialHypergraphCopy (F H : FinHypergraph) : Prop :=
  ∃ E' ⊆ H.2, Nonempty ((H.2.toSimpleHypergraph.spanningSub
    ((↑) '' (E' : Set (Finset (Fin H.1))))).Iso F.2.toSimpleHypergraph)

lemma isPartialHypergraphCopy_def (F H : FinHypergraph) :
    IsPartialHypergraphCopy F H =
      (∃ E' ⊆ H.2, Nonempty ((H.2.toSimpleHypergraph.spanningSub
        ((↑) '' (E' : Set (Finset (Fin H.1))))).Iso F.2.toSimpleHypergraph)) := rfl

lemma isPartialHypergraphCopy_iff {F H : FinHypergraph} :
    IsPartialHypergraphCopy F H ↔
      ∃ E' ⊆ H.2, Nonempty ((H.2.toSimpleHypergraph.spanningSub
        ((↑) '' (E' : Set (Finset (Fin H.1))))).Iso F.2.toSimpleHypergraph) := Iff.rfl

/-- `F : FinHypergraph` occurs as an *induced subhypergraph* (`trace`) of `H : FinHypergraph`. -/
def IsInducedSubhypergraphCopy (F H : FinHypergraph) : Prop :=
  ∃ V' : Finset (Fin H.1),
    Nonempty ((H.2.toSimpleHypergraph.trace (V' : Set (Fin H.1))).Iso F.2.toSimpleHypergraph)

lemma isInducedSubhypergraphCopy_def (F H : FinHypergraph) :
    IsInducedSubhypergraphCopy F H =
      (∃ V' : Finset (Fin H.1), Nonempty ((H.2.toSimpleHypergraph.trace
        (V' : Set (Fin H.1))).Iso F.2.toSimpleHypergraph)) := rfl

lemma isInducedSubhypergraphCopy_iff {F H : FinHypergraph} :
    IsInducedSubhypergraphCopy F H ↔
      ∃ V' : Finset (Fin H.1), Nonempty ((H.2.toSimpleHypergraph.trace
        (V' : Set (Fin H.1))).Iso F.2.toSimpleHypergraph) := Iff.rfl

/-- `F : FinHypergraph` occurs as a *partial subhypergraph* of `H : FinHypergraph`. -/
def IsPartialSubhypergraphCopy (F H : FinHypergraph) : Prop :=
  ∃ V' : Finset (Fin H.1), ∃ E' ⊆ H.2, Nonempty ((partialSub H.2.toSimpleHypergraph
    (V' : Set (Fin H.1)) ((↑) '' (E' : Set (Finset (Fin H.1))))).Iso
    F.2.toSimpleHypergraph)

lemma isPartialSubhypergraphCopy_def (F H : FinHypergraph) :
    IsPartialSubhypergraphCopy F H =
      (∃ V' : Finset (Fin H.1), ∃ E' ⊆ H.2, Nonempty ((partialSub H.2.toSimpleHypergraph
        (V' : Set (Fin H.1)) ((↑) '' (E' : Set (Finset (Fin H.1))))).Iso
        F.2.toSimpleHypergraph)) := rfl

lemma isPartialSubhypergraphCopy_iff {F H : FinHypergraph} :
    IsPartialSubhypergraphCopy F H ↔
      ∃ V' : Finset (Fin H.1), ∃ E' ⊆ H.2, Nonempty ((partialSub H.2.toSimpleHypergraph
        (V' : Set (Fin H.1)) ((↑) '' (E' : Set (Finset (Fin H.1))))).Iso
        F.2.toSimpleHypergraph) := Iff.rfl

/-- `F : FinHypergraph` occurs as an *edge-induced subhypergraph* of `H : FinHypergraph`. -/
def IsEdgeInducedSubhypergraphCopy (F H : FinHypergraph) : Prop :=
  ∃ E' ⊆ H.2, Nonempty ((H.2.toSimpleHypergraph.edgeInduce
    ((↑) '' (E' : Set (Finset (Fin H.1))))).Iso F.2.toSimpleHypergraph)

lemma isEdgeInducedSubhypergraphCopy_def (F H : FinHypergraph) :
    IsEdgeInducedSubhypergraphCopy F H =
      (∃ E' ⊆ H.2, Nonempty ((H.2.toSimpleHypergraph.edgeInduce
        ((↑) '' (E' : Set (Finset (Fin H.1))))).Iso F.2.toSimpleHypergraph)) := rfl

lemma isEdgeInducedSubhypergraphCopy_iff {F H : FinHypergraph} :
    IsEdgeInducedSubhypergraphCopy F H ↔
      ∃ E' ⊆ H.2, Nonempty ((H.2.toSimpleHypergraph.edgeInduce
        ((↑) '' (E' : Set (Finset (Fin H.1))))).Iso F.2.toSimpleHypergraph) := Iff.rfl

/-- `F : FinHypergraph` occurs as a *restriction* (`induce`) of `H : FinHypergraph`. -/
def IsRestrictionCopy (F H : FinHypergraph) : Prop :=
  ∃ V' : Finset (Fin H.1),
    Nonempty ((H.2.toSimpleHypergraph.induce (V' : Set (Fin H.1))).Iso F.2.toSimpleHypergraph)

lemma isRestrictionCopy_def (F H : FinHypergraph) :
    IsRestrictionCopy F H =
      (∃ V' : Finset (Fin H.1), Nonempty ((H.2.toSimpleHypergraph.induce
        (V' : Set (Fin H.1))).Iso F.2.toSimpleHypergraph)) := rfl

lemma isRestrictionCopy_iff {F H : FinHypergraph} :
    IsRestrictionCopy F H ↔
      ∃ V' : Finset (Fin H.1), Nonempty ((H.2.toSimpleHypergraph.induce
        (V' : Set (Fin H.1))).Iso F.2.toSimpleHypergraph) := Iff.rfl

private lemma exists_finset_edgeSet_eq {n : ℕ} (H : Finset (Finset (Fin n)))
    {S : Set (Set (Fin n))} (hS : S ⊆ E(H.toSimpleHypergraph)) :
    ∃ E' ⊆ H, ((↑) '' (E' : Set (Finset (Fin n))) : Set (Set (Fin n))) = S := by
  classical
  refine ⟨H.filter fun E ↦ (E : Set (Fin n)) ∈ S, Finset.filter_subset _ H, Set.ext fun e ↦ ?_⟩
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter]
  refine ⟨fun ⟨E, ⟨_, hES⟩, h⟩ ↦ h ▸ hES, fun heS ↦ ?_⟩
  obtain ⟨E, hEH, rfl⟩ := (toSimpleHypergraph_edgeSet H).subset (hS heS)
  exact ⟨E, ⟨hEH, heS⟩, rfl⟩

/-- `IsPartialHypergraphCopy` agrees with `IsPartialHypergraphCopyOn` on `toSimpleHypergraph`. -/
theorem isPartialHypergraphCopy_iff_on {F H : FinHypergraph} :
    IsPartialHypergraphCopy F H ↔
      IsPartialHypergraphCopyOn F.2.toSimpleHypergraph H.2.toSimpleHypergraph := by
  rw [isPartialHypergraphCopy_iff, isPartialHypergraphCopyOn_iff]
  refine ⟨fun ⟨E', hE', hIso⟩ ↦
      ⟨(↑) '' (E' : Set (Finset (Fin H.1))), fun _ ⟨E, hEE', h⟩ ↦
        h ▸ coe_mem_edgeSet_toSimpleHypergraph_iff.mpr (hE' hEE'), hIso⟩,
    fun ⟨S, hSH, hIso⟩ ↦ ?_⟩
  obtain ⟨E', hE', hEq⟩ := exists_finset_edgeSet_eq H.2 hSH
  exact ⟨E', hE', hEq.symm ▸ hIso⟩

/-- `IsInducedSubhypergraphCopy` agrees with `IsInducedSubhypergraphCopyOn`. -/
theorem isInducedSubhypergraphCopy_iff_on {F H : FinHypergraph} :
    IsInducedSubhypergraphCopy F H ↔
      IsInducedSubhypergraphCopyOn F.2.toSimpleHypergraph H.2.toSimpleHypergraph := by
  classical
  rw [isInducedSubhypergraphCopy_iff, isInducedSubhypergraphCopyOn_iff]
  refine ⟨fun ⟨V', hIso⟩ ↦ ⟨(V' : Set (Fin H.1)),
      by rw [toSimpleHypergraph_vertexSet]; exact Set.subset_univ _, hIso⟩,
    fun ⟨X, _, hIso⟩ ↦ ?_⟩
  let V' : Finset (Fin H.1) := Finset.univ.filter fun x ↦ x ∈ X
  have hV' : (V' : Set (Fin H.1)) = X := by ext x; simp [V']
  exact ⟨V', hV'.symm ▸ hIso⟩

/-- `IsPartialSubhypergraphCopy` agrees with `IsPartialSubhypergraphCopyOn`. -/
theorem isPartialSubhypergraphCopy_iff_on {F H : FinHypergraph} :
    IsPartialSubhypergraphCopy F H ↔
      IsPartialSubhypergraphCopyOn F.2.toSimpleHypergraph H.2.toSimpleHypergraph := by
  classical
  rw [isPartialSubhypergraphCopy_iff, isPartialSubhypergraphCopyOn_iff]
  refine ⟨fun ⟨V', E', hE', hIso⟩ ↦ ⟨(V' : Set (Fin H.1)),
      by rw [toSimpleHypergraph_vertexSet]; exact Set.subset_univ _,
      (↑) '' (E' : Set (Finset (Fin H.1))), fun _ ⟨E, hEE', h⟩ ↦
        h ▸ coe_mem_edgeSet_toSimpleHypergraph_iff.mpr (hE' hEE'), hIso⟩,
    fun ⟨X, _, S, hSH, hIso⟩ ↦ ?_⟩
  let V' : Finset (Fin H.1) := Finset.univ.filter fun x ↦ x ∈ X
  have hV' : (V' : Set (Fin H.1)) = X := by ext x; simp [V']
  obtain ⟨E', hE', hEq⟩ := exists_finset_edgeSet_eq H.2 hSH
  exact ⟨V', E', hE', hV'.symm ▸ hEq.symm ▸ hIso⟩

/-- `IsEdgeInducedSubhypergraphCopy` agrees with `IsEdgeInducedSubhypergraphCopyOn`. -/
theorem isEdgeInducedSubhypergraphCopy_iff_on {F H : FinHypergraph} :
    IsEdgeInducedSubhypergraphCopy F H ↔
      IsEdgeInducedSubhypergraphCopyOn F.2.toSimpleHypergraph H.2.toSimpleHypergraph := by
  rw [isEdgeInducedSubhypergraphCopy_iff, isEdgeInducedSubhypergraphCopyOn_iff]
  refine ⟨fun ⟨E', hE', hIso⟩ ↦
      ⟨(↑) '' (E' : Set (Finset (Fin H.1))), fun _ ⟨E, hEE', h⟩ ↦
        h ▸ coe_mem_edgeSet_toSimpleHypergraph_iff.mpr (hE' hEE'), hIso⟩,
    fun ⟨S, hSH, hIso⟩ ↦ ?_⟩
  obtain ⟨E', hE', hEq⟩ := exists_finset_edgeSet_eq H.2 hSH
  exact ⟨E', hE', hEq.symm ▸ hIso⟩

/-- `IsRestrictionCopy` agrees with `IsRestrictionCopyOn`. -/
theorem isRestrictionCopy_iff_on {F H : FinHypergraph} :
    IsRestrictionCopy F H ↔
      IsRestrictionCopyOn F.2.toSimpleHypergraph H.2.toSimpleHypergraph := by
  classical
  rw [isRestrictionCopy_iff, isRestrictionCopyOn_iff]
  refine ⟨fun ⟨V', hIso⟩ ↦ ⟨(V' : Set (Fin H.1)),
      by rw [toSimpleHypergraph_vertexSet]; exact Set.subset_univ _, hIso⟩,
    fun ⟨X, _, hIso⟩ ↦ ?_⟩
  let V' : Finset (Fin H.1) := Finset.univ.filter fun x ↦ x ∈ X
  have hV' : (V' : Set (Fin H.1)) = X := by ext x; simp [V']
  exact ⟨V', hV'.symm ▸ hIso⟩

/-- Characterization of `IsClosedUnderPartialSub` in terms of `IsPartialSubhypergraphCopy`. -/
theorem isClosedUnderPartialSub_iff_forall_isPartialSubhypergraphCopy {C : Set FinHypergraph} :
    IsClosedUnderPartialSub C ↔
      ∀ ⦃H : FinHypergraph⦄, H ∈ C → ∀ F : FinHypergraph, IsPartialSubhypergraphCopy F H → F ∈ C :=
  ⟨fun hC _ hH F ⟨V', E', hE', hIso⟩ ↦ hC hH F V' E' hE' hIso,
    fun h _ hH F V' E' hE' hIso ↦ h hH F ⟨V', E', hE', hIso⟩⟩

/-- The class `forbidsEdgeInduced F` ($\mathscr{H}_F^{\textsc{Es}}$) of finite hypergraphs having
no edge-induced subhypergraph isomorphic to `F`. -/
def forbidsEdgeInduced (F : FinHypergraph) : Set FinHypergraph :=
  {H | ¬ IsEdgeInducedSubhypergraphCopy F H}

lemma forbidsEdgeInduced_def (F : FinHypergraph) :
    forbidsEdgeInduced F = {H | ¬ IsEdgeInducedSubhypergraphCopy F H} := rfl

@[simp, grind =] theorem mem_forbidsEdgeInduced_iff {F H : FinHypergraph} :
    H ∈ forbidsEdgeInduced F ↔ ¬ IsEdgeInducedSubhypergraphCopy F H := Iff.rfl

/-- The class `forbidsRestriction F` ($\mathscr{H}_F^{\textsc{R}}$) of finite hypergraphs having no
restriction isomorphic to `F`. -/
def forbidsRestriction (F : FinHypergraph) : Set FinHypergraph :=
  {H | ¬ IsRestrictionCopy F H}

lemma forbidsRestriction_def (F : FinHypergraph) :
    forbidsRestriction F = {H | ¬ IsRestrictionCopy F H} := rfl

@[simp, grind =] theorem mem_forbidsRestriction_iff {F H : FinHypergraph} :
    H ∈ forbidsRestriction F ↔ ¬ IsRestrictionCopy F H := Iff.rfl

/-- The class `forbidsInducedSub F` ($\mathscr{H}_F^{\textsc{S}}$) of finite hypergraphs having no
induced subhypergraph (`trace`) isomorphic to `F`. -/
def forbidsInducedSub (F : FinHypergraph) : Set FinHypergraph :=
  {H | ¬ IsInducedSubhypergraphCopy F H}

lemma forbidsInducedSub_def (F : FinHypergraph) :
    forbidsInducedSub F = {H | ¬ IsInducedSubhypergraphCopy F H} := rfl

@[simp, grind =] theorem mem_forbidsInducedSub_iff {F H : FinHypergraph} :
    H ∈ forbidsInducedSub F ↔ ¬ IsInducedSubhypergraphCopy F H := Iff.rfl

/-- The nonempty-edge complete hypergraph on `k` vertices, containing all nonempty subsets of
`Fin k`. -/
abbrev completeNonemptyFinHypergraph (k : ℕ) : FinHypergraph :=
  ⟨k, Finset.univ.filter Finset.Nonempty⟩

/-- Any hypergraph forbidding the nonempty-edge complete hypergraph on `k` vertices as an induced
subhypergraph (`trace`) has VC-dimension strictly less than `k`. -/
theorem vcDim_lt_of_mem_forbidsInducedSub_completeNonempty {k : ℕ} {H : FinHypergraph}
    (hH : H ∈ forbidsInducedSub (completeNonemptyFinHypergraph k)) : H.2.vcDim < k := by
  rw [mem_forbidsInducedSub_iff, isInducedSubhypergraphCopy_iff] at hH
  by_contra hle
  have hk : k ≤ H.2.vcDim := not_lt.mp hle
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · refine hH ⟨∅, iso_of_empty_vertices_and_edges
      (by rw [trace_vertexSet, Finset.coe_empty, Set.inter_empty])
      (Set.eq_empty_iff_forall_notMem.mpr fun y _ ↦ Fin.elim0 y)
      (Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
        obtain ⟨_, _, ⟨x, hx⟩, _⟩ := mem_trace_edgeSet_iff.mp he
        rw [Finset.coe_empty, Set.inter_empty] at hx
        exact Set.notMem_empty x hx)
      (Set.eq_empty_iff_forall_notMem.mpr fun f hf ↦ by
        obtain ⟨F, hF, _⟩ := (toSimpleHypergraph_edgeSet _).subset hf
        obtain ⟨i, _⟩ := (Finset.mem_filter.mp hF).2
        exact Fin.elim0 i)⟩
  · have hHne : H.2.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, vcDim_empty] at hk
      omega
    obtain ⟨S, hScard, hSshat⟩ := exists_shatters_card_eq_vcDim hHne
    obtain ⟨V', hV'S, hV'card⟩ := Finset.exists_subset_card_eq (hk.trans_eq hScard.symm)
    let e : V' ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using hV'card)
    exact hH ⟨V', trace_iso_completeNonempty_of_shatters
      (fun T hTV' _ ↦ hSshat.mono_right hV'S hTV') e⟩

/-- Counterexample showing `⟨2, {{0}, {1}}⟩` forbids `⟨1, Finset.univ⟩` as a `trace` induced
subhypergraph (because `trace` drops `∅`), even though its VC-dimension is `1`. -/
theorem forbidsInducedSub_complete_counterexample :
    let H : FinHypergraph := ⟨2, {{0}, {1}}⟩
    H ∈ forbidsInducedSub ⟨1, Finset.univ⟩ ∧ H.2.vcDim = 1 := by
  let H : FinHypergraph := ⟨2, {{0}, {1}}⟩
  refine ⟨?_, ?_⟩
  · rw [mem_forbidsInducedSub_iff, isInducedSubhypergraphCopy_iff]
    rintro ⟨V', ⟨φ⟩⟩
    have hemp : ((∅ : Finset (Fin 1)) : Set (Fin 1)) ∈
        E((Finset.univ : Finset (Finset (Fin 1))).toSimpleHypergraph) :=
      coe_mem_edgeSet_toSimpleHypergraph_iff.mpr (Finset.mem_univ ∅)
    obtain ⟨_, _, ⟨x, hx⟩, hu⟩ := mem_trace_edgeSet_iff.mp (φ.symm_mapSet_mem_edgeSet hemp)
    rw [hu, φ.symm.mem_mapSet_iff, Finset.coe_empty] at hx
    exact Set.notMem_empty _ hx.2
  · have hshat : H.2.Shatters {0} := by decide
    have hle : H.2.vcDim ≤ 1 := by
      rw [Finset.vcDim]
      refine Finset.sup_le fun S hS ↦ ?_
      have hpow : 2 ^ #S ≤ #H.2 :=
        (shatters_iff_card_trace_eq.1 (Finset.mem_shatterer.1 hS)) ▸ card_trace_le_card H.2 S
      have hcard : #H.2 = 2 := by decide
      by_contra hgt
      have h4 : 2 ^ 2 ≤ 2 ^ #S := Nat.pow_le_pow_right (by decide) (not_le.mp hgt)
      omega
    exact le_antisymm hle (by simpa using hshat.card_le_vcDim)

/-- Counterexample showing `⟨1, {{0}}⟩` has VC-dimension `0 < 1` yet contains
`completeNonemptyFinHypergraph 1` as an induced subhypergraph (`trace`). -/
theorem forbidsInducedSub_completeNonempty_counterexample_one :
    let H : FinHypergraph := ⟨1, {{0}}⟩
    H.2.vcDim = 0 ∧ H ∉ forbidsInducedSub (completeNonemptyFinHypergraph 1) := by
  let H : FinHypergraph := ⟨1, {{0}}⟩
  refine ⟨vcDim_singleton {0}, ?_⟩
  rw [mem_forbidsInducedSub_iff, not_not, isInducedSubhypergraphCopy_iff]
  have hshat : ∀ T ⊆ (Finset.univ : Finset (Fin 1)), T.Nonempty → ∃ A ∈ H.2, Finset.univ ∩ A = T :=
    by decide
  exact ⟨Finset.univ, trace_iso_completeNonempty_of_shatters hshat
    (Equiv.subtypeUnivEquiv Finset.mem_univ)⟩

/-- Sperner (`2`-uniform) counterexample showing `⟨4, {{0, 2}, {1, 3}, {0, 1}}⟩` has
VC-dimension `1 < 2` yet contains `completeNonemptyFinHypergraph 2` as a `trace`. -/
theorem forbidsInducedSub_completeNonempty_counterexample_two :
    let H : FinHypergraph := ⟨4, {{0, 2}, {1, 3}, {0, 1}}⟩
    IsAntichain (· ⊆ ·) (H.2 : Set (Finset (Fin 4))) ∧
      H.2.vcDim = 1 ∧ H ∉ forbidsInducedSub (completeNonemptyFinHypergraph 2) := by
  let H : FinHypergraph := ⟨4, {{0, 2}, {1, 3}, {0, 1}}⟩
  refine ⟨?_, ?_, ?_⟩
  · intro A hA B hB hne hsub
    have hcard : ∀ E ∈ H.2, #E = 2 := by decide
    exact hne (Finset.eq_of_subset_of_card_le hsub
      (by rw [hcard A (Finset.mem_coe.mp hA), hcard B (Finset.mem_coe.mp hB)]))
  · have hshat : H.2.Shatters {0} := by decide
    have hle : H.2.vcDim ≤ 1 := by
      rw [Finset.vcDim]
      refine Finset.sup_le fun S hS ↦ ?_
      have hpow : 2 ^ #S ≤ #H.2 :=
        (shatters_iff_card_trace_eq.1 (Finset.mem_shatterer.1 hS)) ▸ card_trace_le_card H.2 S
      have hcard : #H.2 = 3 := by decide
      by_contra hgt
      have h4 : 2 ^ 2 ≤ 2 ^ #S := Nat.pow_le_pow_right (by decide) (not_le.mp hgt)
      omega
    exact le_antisymm hle (by simpa using hshat.card_le_vcDim)
  · rw [mem_forbidsInducedSub_iff, not_not, isInducedSubhypergraphCopy_iff]
    let V' : Finset (Fin 4) := {0, 1}
    have hshatV' : ∀ T ⊆ V', T.Nonempty → ∃ A ∈ H.2, V' ∩ A = T := by decide
    have hcardV' : Fintype.card V' = 2 := by decide
    let e : V' ≃ Fin 2 := Fintype.equivFinOfCardEq hcardV'
    exact ⟨V', trace_iso_completeNonempty_of_shatters hshatV' e⟩

/-- Exact VC-dimension equivalence via partial subhypergraphs: for `1 ≤ k` (or `H.2.Nonempty`),
`H` forbids the complete hypergraph `⟨k, Finset.univ⟩` as a `partialSub` if and only if
`H.2.vcDim < k`. -/
theorem not_isPartialSubhypergraphCopy_complete_iff_vcDim_lt {k : ℕ} {H : FinHypergraph}
    (hk : 1 ≤ k ∨ H.2.Nonempty) :
    ¬ IsPartialSubhypergraphCopy ⟨k, Finset.univ⟩ H ↔ H.2.vcDim < k := by
  constructor
  · intro hnot
    by_contra hle
    have hkvc : k ≤ H.2.vcDim := not_lt.mp hle
    have hHne : H.2.Nonempty := by
      rcases hk with hk1 | hne
      · by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, vcDim_empty] at hkvc
        omega
      · exact hne
    obtain ⟨V', E', hE', hIso⟩ := exists_partialSub_iso_finHypergraph (G := ⟨k, Finset.univ⟩)
      hHne hkvc
    exact hnot ⟨V', E', hE', hIso⟩
  · rintro hlt ⟨V', E', hE', ⟨φ⟩⟩
    have hVP : V(partialSub H.2.toSimpleHypergraph (V' : Set (Fin H.1))
        ((↑) '' (E' : Set (Finset (Fin H.1))))) = (V' : Set (Fin H.1)) := by
      rw [partialSub_vertexSet, toSimpleHypergraph_vertexSet, Set.univ_inter]
    have hcard : #V' = k := by
      simpa [Fintype.card_fin] using card_eq_card_of_iso_toSimpleHypergraph hVP φ
    have hshat : H.2.Shatters V' := shatters_pullback_from_partialSub hE' φ
    have hle : k ≤ H.2.vcDim := hcard ▸ hshat.card_le_vcDim
    omega

/-- **Remark (line 509):** `H` forbids the edgeless hypergraph `⟨k, ∅⟩` as a restriction if and
only if every independent set of `H.2` has cardinality strictly less than `k`. -/
theorem mem_forbidsRestriction_empty_iff {k : ℕ} {H : FinHypergraph} :
    H ∈ forbidsRestriction ⟨k, ∅⟩ ↔
      ∀ I : Finset (Fin H.1), H.2.IsIndepFamily I → #I < k := by
  rw [mem_forbidsRestriction_iff, isRestrictionCopy_iff]
  constructor
  · intro hnot I hI
    by_contra hle
    obtain ⟨V', hV'I, hV'card⟩ := Finset.exists_subset_card_eq (not_lt.mp hle)
    have hV'ind : H.2.IsIndepFamily V' := hI.anti hV'I
    let e : V' ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using hV'card)
    have hVP : V(H.2.toSimpleHypergraph.induce (V' : Set (Fin H.1))) = (V' : Set (Fin H.1)) := by
      rw [induce_vertexSet, toSimpleHypergraph_vertexSet, Set.univ_inter]
    refine hnot ⟨V', ⟨Hypergraph.Iso.ofBijectiveEdges
      (vertexEquivToSimple (F := (∅ : Finset (Finset (Fin k)))) hVP e) ?_ ?_⟩⟩
    · intro f hf
      rw [mem_induce_edgeSet_iff, toSimpleHypergraph_edgeSet] at hf
      obtain ⟨⟨E, hEH, rfl⟩, hEV'⟩ := hf
      exact False.elim (hV'ind E hEH (Finset.coe_subset.mp hEV'))
    · intro g hg
      obtain ⟨F, hF, _⟩ := (toSimpleHypergraph_edgeSet _).subset hg
      exact False.elim (Finset.notMem_empty F hF)
  · rintro hall ⟨V', ⟨φ⟩⟩
    have hVP : V(H.2.toSimpleHypergraph.induce (V' : Set (Fin H.1))) = (V' : Set (Fin H.1)) := by
      rw [induce_vertexSet, toSimpleHypergraph_vertexSet, Set.univ_inter]
    have hcard : #V' = k := by
      simpa [Fintype.card_fin] using card_eq_card_of_iso_toSimpleHypergraph hVP φ
    have hV'ind : H.2.IsIndepFamily V' := by
      rw [Finset.isIndepFamily_iff]
      intro E hEH hEV'
      have hEmem : (E : Set (Fin H.1)) ∈ E(H.2.toSimpleHypergraph.induce (V' : Set (Fin H.1))) :=
        mem_induce_edgeSet_iff.mpr
          ⟨coe_mem_edgeSet_toSimpleHypergraph_iff.mpr hEH, Finset.coe_subset.mpr hEV'⟩
      obtain ⟨F, hF, _⟩ := (toSimpleHypergraph_edgeSet _).subset (φ.mapSet_mem_edgeSet hEmem)
      exact Finset.notMem_empty F hF
    have hlt := hall V' hV'ind
    omega

/-- When `H ∈ forbidsRestriction ⟨k, ∅⟩`, every minimal transversal `T ∈ H.2.transversalDual`
satisfies `#(Finset.univ \ T) < k` and `H.1 < #T + k` (and `H.1 - k < #T` when `k ≤ H.1`). -/
theorem card_sdiff_lt_of_mem_forbidsRestriction_empty {k : ℕ} {H : FinHypergraph}
    (hH : H ∈ forbidsRestriction ⟨k, ∅⟩) {T : Finset (Fin H.1)}
    (hT : T ∈ H.2.transversalDual) :
    #(Finset.univ \ T) < k ∧ H.1 < #T + k ∧ (k ≤ H.1 → H.1 - k < #T) := by
  have hmax := isMinimalTransversal_iff_isMaxIndepFamily_compl.mp
    (Finset.mem_transversalDual_iff.mp hT)
  have hlt : #Tᶜ < k := mem_forbidsRestriction_empty_iff.mp hH Tᶜ hmax.isIndepFamily
  have hcomp : Tᶜ = Finset.univ \ T := Finset.compl_eq_univ_sdiff T
  have hsum : #T + #Tᶜ = H.1 := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  refine ⟨hcomp ▸ hlt, by omega, fun hk ↦ by omega⟩

end SubhypergraphTypes

/-! ### Section 4.2: Reduction Hypergraphs `hatUp`, `hatDownEq`, `hatDownLe` -/

section ReductionHypergraphs

/-- Hyperedge family of the upward reduction hypergraph `hatUp k I` on `Fin (I.1 + k)`. -/
def hatUpEdges (k : ℕ) (I : FinHypergraph) : Finset (Finset (Fin (I.1 + k))) :=
  I.2.image fun E ↦ (E.map (Fin.castAddEmb k)) ∪ (Finset.univ.image (Fin.natAdd I.1))

lemma hatUpEdges_def (k : ℕ) (I : FinHypergraph) :
    hatUpEdges k I =
      I.2.image fun E ↦ (E.map (Fin.castAddEmb k)) ∪ (Finset.univ.image (Fin.natAdd I.1)) := rfl

/-- The upward reduction hypergraph `hatUp k I` ($\hat{H}^k$) on `Fin (I.1 + k)`, obtained by
adjoining `k` new vertices `Fin.natAdd I.1 r` (`r : Fin k`) to every hyperedge of `I`. -/
abbrev hatUp (k : ℕ) (I : FinHypergraph) : FinHypergraph :=
  ⟨I.1 + k, hatUpEdges k I⟩

@[simp, grind =] theorem mem_hatUpEdges_iff {k : ℕ} {I : FinHypergraph}
    {F : Finset (Fin (I.1 + k))} :
    F ∈ hatUpEdges k I ↔
      ∃ E ∈ I.2, (E.map (Fin.castAddEmb k)) ∪ (Finset.univ.image (Fin.natAdd I.1)) = F := by
  rw [hatUpEdges_def, Finset.mem_image]

/-- `hatUp k` preserves the number of hyperedges. -/
theorem card_hatUp_snd (k : ℕ) (I : FinHypergraph) : #(hatUp k I).2 = #I.2 := by
  change #(hatUpEdges k I) = #I.2
  rw [hatUpEdges_def]
  refine Finset.card_image_of_injective I.2 fun E₁ E₂ hEq ↦ ?_
  apply Finset.map_injective (Fin.castAddEmb k)
  ext x
  refine Fin.addCases (fun i ↦ ?_) (fun r ↦ ?_) x
  · have hmem := congrArg (Fin.castAddEmb k i ∈ ·) hEq
    have hnot : Fin.castAddEmb k i ∉ Finset.univ.image (Fin.natAdd I.1) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun r hr ↦ finset_castAdd_ne_natAdd i r hr.symm
    have hiff : Fin.castAddEmb k i ∈ E₁.map (Fin.castAddEmb k) ↔
        Fin.castAddEmb k i ∈ E₂.map (Fin.castAddEmb k) := by
      simpa only [Finset.mem_union, hnot, or_false, eq_iff_iff] using hmem
    simpa [Fin.castAddEmb_apply] using hiff
  · have hnot : ∀ E : Finset (Fin I.1), Fin.natAdd I.1 r ∉ E.map (Fin.castAddEmb k) := fun E hm ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hm
      exact finset_castAdd_ne_natAdd i r hi
    simp [hnot]

private lemma isTransversal_hatUp_map_iff {k : ℕ} {I : FinHypergraph} (S₀ : Finset (Fin I.1)) :
    (hatUp k I).2.IsTransversal (S₀.map (Fin.castAddEmb k)) ↔ I.2.IsTransversal S₀ := by
  rw [Finset.isTransversal_iff, Finset.isTransversal_iff]
  constructor
  · intro h E hEI
    obtain ⟨x, hx⟩ := h ((E.map (Fin.castAddEmb k)) ∪ (Finset.univ.image (Fin.natAdd I.1)))
      (mem_hatUpEdges_iff.mpr ⟨E, hEI, rfl⟩)
    rw [Finset.mem_inter, Finset.mem_map, Finset.mem_union, Finset.mem_image] at hx
    obtain ⟨⟨i, hiS₀, rfl⟩, hxR⟩ := hx
    rcases hxR with hxE | ⟨r, _, hr⟩
    · rw [Finset.mem_map'] at hxE
      exact ⟨i, Finset.mem_inter.mpr ⟨hiS₀, hxE⟩⟩
    · exact False.elim (finset_castAdd_ne_natAdd i r hr.symm)
  · intro h F hF
    obtain ⟨E, hEI, rfl⟩ := mem_hatUpEdges_iff.mp hF
    obtain ⟨i, hi⟩ := h E hEI
    rw [Finset.mem_inter] at hi
    exact ⟨Fin.castAddEmb k i, Finset.mem_inter.mpr
      ⟨Finset.mem_map_of_mem _ hi.1, Finset.mem_union_left _ (Finset.mem_map_of_mem _ hi.2)⟩⟩

private lemma isTransversal_hatUp_singleton_natAdd {k : ℕ} {I : FinHypergraph} (r : Fin k) :
    (hatUp k I).2.IsTransversal {Fin.natAdd I.1 r} := by
  rw [Finset.isTransversal_iff]
  intro F hF
  obtain ⟨E, _, rfl⟩ := mem_hatUpEdges_iff.mp hF
  exact ⟨Fin.natAdd I.1 r, Finset.mem_inter.mpr
    ⟨Finset.mem_singleton_self _, Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ r))⟩⟩

/-- Unconditional membership characterization for `(hatUp k I).2.transversalDual` (valid for all
`I`, including `I.2 = ∅`). -/
theorem mem_transversalDual_hatUp_iff {k : ℕ} {I : FinHypergraph}
    {T : Finset (Fin (I.1 + k))} :
    T ∈ (hatUp k I).2.transversalDual ↔
      (∃ T₀ ∈ I.2.transversalDual, T₀.map (Fin.castAddEmb k) = T) ∨
        (I.2.Nonempty ∧ ∃ r : Fin k, T = {Fin.natAdd I.1 r}) := by
  rw [Finset.mem_transversalDual_iff]
  constructor
  · intro hT
    by_cases hex : ∃ r : Fin k, Fin.natAdd I.1 r ∈ T
    · obtain ⟨r, hr⟩ := hex
      right
      have hTeq : T = {Fin.natAdd I.1 r} := by
        by_contra hne
        exact (Finset.isMinimalTransversal_iff.mp hT).2 _
          ((Finset.singleton_subset_iff.mpr hr).ssubset_of_ne (Ne.symm hne))
          (isTransversal_hatUp_singleton_natAdd r)
      have hIne : I.2.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have htr0 : (hatUp k I).2.IsTransversal ∅ := by
          rw [Finset.isTransversal_iff]
          intro F hF
          obtain ⟨E, hEI, _⟩ := mem_hatUpEdges_iff.mp hF
          rw [hemp] at hEI
          exact False.elim (Finset.notMem_empty E hEI)
        exact (Finset.isMinimalTransversal_iff.mp hT).2 ∅
          (Finset.empty_ssubset.mpr (hTeq ▸ Finset.singleton_nonempty _)) htr0
      exact ⟨hIne, r, hTeq⟩
    · push Not at hex
      left
      let T₀ : Finset (Fin I.1) := Finset.univ.filter fun i ↦ Fin.castAddEmb k i ∈ T
      have hT₀eq := eq_map_castAddEmb_of_forall_natAdd_notMem T hex
      refine ⟨T₀, Finset.mem_transversalDual_iff.mpr (isMinimalTransversal_iff_erase.mpr ⟨?_, ?_⟩),
        hT₀eq⟩
      · exact (isTransversal_hatUp_map_iff T₀).mp (hT₀eq.symm ▸ hT.isTransversal)
      · intro x hx htr
        have hxer : (T₀.erase x).map (Fin.castAddEmb k) = T.erase (Fin.castAddEmb k x) := by
          rw [← hT₀eq, Finset.map_erase]
        exact (isMinimalTransversal_iff_erase.mp hT).2 (Fin.castAddEmb k x)
          (hT₀eq ▸ Finset.mem_map_of_mem _ hx)
          (hxer ▸ (isTransversal_hatUp_map_iff (T₀.erase x)).mpr htr)
  · rintro (⟨T₀, hT₀, rfl⟩ | ⟨⟨E₀, hE₀⟩, r, rfl⟩)
    · rw [Finset.mem_transversalDual_iff] at hT₀
      rw [isMinimalTransversal_iff_erase]
      refine ⟨(isTransversal_hatUp_map_iff T₀).mpr hT₀.isTransversal, fun y hy htr ↦ ?_⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      have hxer : (T₀.map (Fin.castAddEmb k)).erase (Fin.castAddEmb k x) =
          (T₀.erase x).map (Fin.castAddEmb k) := (Finset.map_erase _ _ _).symm
      rw [hxer, isTransversal_hatUp_map_iff] at htr
      exact (isMinimalTransversal_iff_erase.mp hT₀).2 x hx htr
    · rw [isMinimalTransversal_iff_erase]
      refine ⟨isTransversal_hatUp_singleton_natAdd r, fun y hy htr ↦ ?_⟩
      rw [Finset.mem_singleton] at hy
      subst hy
      rw [Finset.erase_singleton, Finset.isTransversal_iff] at htr
      obtain ⟨z, hz⟩ := htr ((E₀.map (Fin.castAddEmb k)) ∪ (Finset.univ.image (Fin.natAdd I.1)))
        (mem_hatUpEdges_iff.mpr ⟨E₀, hE₀, rfl⟩)
      rw [Finset.empty_inter] at hz
      exact Finset.notMem_empty z hz

/-- Membership characterization for `(hatUp k I).2.transversalDual` when `I.2.Nonempty`. -/
theorem mem_transversalDual_hatUp_iff_of_nonempty {k : ℕ} {I : FinHypergraph}
    (hI : I.2.Nonempty) {T : Finset (Fin (I.1 + k))} :
    T ∈ (hatUp k I).2.transversalDual ↔
      (∃ T₀ ∈ I.2.transversalDual, T₀.map (Fin.castAddEmb k) = T) ∨
        ∃ r : Fin k, T = {Fin.natAdd I.1 r} := by
  rw [mem_transversalDual_hatUp_iff, and_iff_right hI]

/-- **Proposition 18:** when `I.2.Nonempty`, the transversal dual of
`hatUp k I` equals the embedded minimal transversals of `I` together with the singletons of the `k`
added vertices. -/
theorem transversalDual_hatUp_eq_of_nonempty {k : ℕ} {I : FinHypergraph} (hI : I.2.Nonempty) :
    (hatUp k I).2.transversalDual =
      (I.2.transversalDual.image (Finset.map (Fin.castAddEmb k))) ∪
        (Finset.univ.image fun r : Fin k ↦ {Fin.natAdd I.1 r}) := by
  ext T
  rw [mem_transversalDual_hatUp_iff_of_nonempty hI, Finset.mem_union, Finset.mem_image,
    Finset.mem_image]
  exact or_congr_right
    ⟨fun ⟨r, hr⟩ ↦ ⟨r, Finset.mem_univ r, hr.symm⟩, fun ⟨r, _, hr⟩ ↦ ⟨r, hr.symm⟩⟩

/-- Boundary case of `prop:hatup`: when `I.2 = ∅`, `(hatUp k ⟨n, ∅⟩).2.transversalDual = {∅}`. -/
@[simp] theorem transversalDual_hatUp_empty_eq (k n : ℕ) :
    (hatUp k ⟨n, ∅⟩).2.transversalDual = {∅} := by
  change (hatUpEdges k ⟨n, ∅⟩).transversalDual = {∅}
  have h : hatUpEdges k ⟨n, ∅⟩ = ∅ := by rw [hatUpEdges_def, Finset.image_empty]
  rw [h, Finset.transversalDual_empty]

/-- Hyperedge family of `hatDownEq k I` (line 511 prose) on `Fin (I.1 + 1)`. -/
def hatDownEqEdges (k : ℕ) (I : FinHypergraph) : Finset (Finset (Fin (I.1 + 1))) :=
  (I.2.image (Finset.map Fin.castSuccEmb)) ∪
    ((Finset.univ.powersetCard k).image fun X ↦ insert (Fin.last I.1) (X.map Fin.castSuccEmb))

lemma hatDownEqEdges_def (k : ℕ) (I : FinHypergraph) :
    hatDownEqEdges k I =
      (I.2.image (Finset.map Fin.castSuccEmb)) ∪
        ((Finset.univ.powersetCard k).image
          fun X ↦ insert (Fin.last I.1) (X.map Fin.castSuccEmb)) := rfl

/-- The downward reduction hypergraph `hatDownEq k I` ($\hat{H}_k$, line 511 prose) on
`Fin (I.1 + 1)`, adjoining `insert (Fin.last I.1) (X.map Fin.castSuccEmb)` for all `k`-subsets
`X` of `Fin I.1`. -/
abbrev hatDownEq (k : ℕ) (I : FinHypergraph) : FinHypergraph :=
  ⟨I.1 + 1, hatDownEqEdges k I⟩

@[simp, grind =] theorem mem_hatDownEqEdges_iff {k : ℕ} {I : FinHypergraph}
    {F : Finset (Fin (I.1 + 1))} :
    F ∈ hatDownEqEdges k I ↔
      (∃ E ∈ I.2, E.map Fin.castSuccEmb = F) ∨
        ∃ X : Finset (Fin I.1), #X = k ∧ insert (Fin.last I.1) (X.map Fin.castSuccEmb) = F := by
  rw [hatDownEqEdges_def, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  refine or_congr_right ?_
  simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]

/-- Hyperedge family of `hatDownLe k I` (line 514 display) on `Fin (I.1 + 1)`. -/
def hatDownLeEdges (k : ℕ) (I : FinHypergraph) : Finset (Finset (Fin (I.1 + 1))) :=
  (I.2.image (Finset.map Fin.castSuccEmb)) ∪
    ((Finset.univ.powerset.filter fun X ↦ #X ≤ k).image
      fun X ↦ insert (Fin.last I.1) (X.map Fin.castSuccEmb))

lemma hatDownLeEdges_def (k : ℕ) (I : FinHypergraph) :
    hatDownLeEdges k I =
      (I.2.image (Finset.map Fin.castSuccEmb)) ∪
        ((Finset.univ.powerset.filter fun X ↦ #X ≤ k).image
          fun X ↦ insert (Fin.last I.1) (X.map Fin.castSuccEmb)) := rfl

/-- The downward reduction hypergraph `hatDownLe k I` ($\hat{H}_k$, line 514 display) on
`Fin (I.1 + 1)`, adjoining `insert (Fin.last I.1) (X.map Fin.castSuccEmb)` for all subsets `X` of
`Fin I.1` of size at most `k`. -/
abbrev hatDownLe (k : ℕ) (I : FinHypergraph) : FinHypergraph :=
  ⟨I.1 + 1, hatDownLeEdges k I⟩

@[simp, grind =] theorem mem_hatDownLeEdges_iff {k : ℕ} {I : FinHypergraph}
    {F : Finset (Fin (I.1 + 1))} :
    F ∈ hatDownLeEdges k I ↔
      (∃ E ∈ I.2, E.map Fin.castSuccEmb = F) ∨
        ∃ X : Finset (Fin I.1), #X ≤ k ∧ insert (Fin.last I.1) (X.map Fin.castSuccEmb) = F := by
  rw [hatDownLeEdges_def, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  refine or_congr_right ?_
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]

private lemma isTransversal_insert_last_of_mem_iff {I : FinHypergraph}
    {P : Finset (Fin I.1) → Prop} {H : Finset (Finset (Fin (I.1 + 1)))}
    (hmem : ∀ F, F ∈ H ↔ (∃ E ∈ I.2, E.map Fin.castSuccEmb = F) ∨
      ∃ X : Finset (Fin I.1), P X ∧ insert (Fin.last I.1) (X.map Fin.castSuccEmb) = F)
    (T₀ : Finset (Fin I.1)) :
    H.IsTransversal (insert (Fin.last I.1) (T₀.map Fin.castSuccEmb)) ↔ I.2.IsTransversal T₀ := by
  rw [Finset.isTransversal_iff, Finset.isTransversal_iff]
  constructor
  · intro h E hEI
    obtain ⟨y, hy⟩ := h (E.map Fin.castSuccEmb) ((hmem _).mpr (Or.inl ⟨E, hEI, rfl⟩))
    rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_map, Finset.mem_map] at hy
    obtain ⟨hyL | ⟨i, hiT₀, rfl⟩, ⟨j, hjE, hji⟩⟩ := hy
    · exact False.elim (finset_castSucc_ne_last j (hji.trans hyL))
    · exact ⟨i, Finset.mem_inter.mpr ⟨hiT₀, Fin.castSuccEmb.injective hji.symm ▸ hjE⟩⟩
  · intro h F hF
    rcases (hmem F).mp hF with ⟨E, hEI, rfl⟩ | ⟨X, _, rfl⟩
    · obtain ⟨i, hi⟩ := h E hEI
      rw [Finset.mem_inter] at hi
      exact ⟨Fin.castSuccEmb i, Finset.mem_inter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hi.1),
          Finset.mem_map_of_mem _ hi.2⟩⟩
    · exact ⟨Fin.last I.1, Finset.mem_inter.mpr
        ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩⟩

private lemma isTransversal_hatDownEq_map_of_isTransversal {k : ℕ} {I : FinHypergraph}
    {T₀ : Finset (Fin I.1)} (hT₀ : I.2.IsTransversal T₀) :
    (hatDownEq k I).2.IsTransversal (T₀.map Fin.castSuccEmb) ↔ I.1 + 1 ≤ #T₀ + k := by
  have hcomp : #(Finset.univ \ T₀) = I.1 - #T₀ := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hcard_le : #T₀ ≤ I.1 := by simpa using Finset.card_le_univ T₀
  constructor
  · intro htr
    by_contra hlt
    have hk : k ≤ #(Finset.univ \ T₀) := by omega
    obtain ⟨X, hXsdiff, hXk⟩ := Finset.exists_subset_card_eq hk
    obtain ⟨y, hy⟩ := htr (insert (Fin.last I.1) (X.map Fin.castSuccEmb))
      (mem_hatDownEqEdges_iff.mpr (Or.inr ⟨X, hXk, rfl⟩))
    rw [Finset.mem_inter, Finset.mem_map, Finset.mem_insert] at hy
    obtain ⟨⟨i, hiT₀, rfl⟩, hlast | hyX⟩ := hy
    · exact finset_castSucc_ne_last i hlast
    · obtain ⟨j, hjX, hij⟩ := Finset.mem_map.mp hyX
      exact (Finset.mem_sdiff.mp (hXsdiff hjX)).2 (Fin.castSuccEmb.injective hij ▸ hiT₀)
  · intro hle F hF
    rcases mem_hatDownEqEdges_iff.mp hF with ⟨E, hEI, rfl⟩ | ⟨X, hXk, rfl⟩
    · obtain ⟨i, hi⟩ := hT₀ E hEI
      rw [Finset.mem_inter] at hi
      exact ⟨Fin.castSuccEmb i, Finset.mem_inter.mpr
        ⟨Finset.mem_map_of_mem _ hi.1, Finset.mem_map_of_mem _ hi.2⟩⟩
    · have hnot : ¬ X ⊆ Finset.univ \ T₀ := fun hsub ↦ by
        have := Finset.card_le_card hsub; omega
      obtain ⟨x, hxX, hxn⟩ := Finset.not_subset.mp hnot
      have hxT₀ : x ∈ T₀ := by simpa using hxn
      exact ⟨Fin.castSuccEmb x, Finset.mem_inter.mpr
        ⟨Finset.mem_map_of_mem _ hxT₀, Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hxX)⟩⟩

private lemma last_notMem_map_castSuccEmb {n : ℕ} (T₀ : Finset (Fin n)) :
    Fin.last n ∉ T₀.map Fin.castSuccEmb := fun hm ↦ by
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hm
  exact finset_castSucc_ne_last i hi

/-- Exact characterization of minimal transversals of `hatDownEq k I` containing `Fin.last I.1`. -/
theorem insert_last_mem_transversalDual_hatDownEq_iff {k : ℕ} {I : FinHypergraph}
    {T₀ : Finset (Fin I.1)} :
    insert (Fin.last I.1) (T₀.map Fin.castSuccEmb) ∈ (hatDownEq k I).2.transversalDual ↔
      T₀ ∈ I.2.transversalDual ∧ #T₀ + k < I.1 + 1 := by
  have hins : ∀ S : Finset (Fin I.1),
      (hatDownEq k I).2.IsTransversal (insert (Fin.last I.1) (S.map Fin.castSuccEmb)) ↔
        I.2.IsTransversal S :=
    fun S ↦ isTransversal_insert_last_of_mem_iff (P := fun X ↦ #X = k)
      (fun _ ↦ mem_hatDownEqEdges_iff) S
  rw [Finset.mem_transversalDual_iff, Finset.mem_transversalDual_iff,
    isMinimalTransversal_iff_erase, isMinimalTransversal_iff_erase, hins, and_assoc]
  refine and_congr_right fun hT₀ ↦ ?_
  have hlast := last_notMem_map_castSuccEmb T₀
  constructor
  · intro herase
    refine ⟨fun x hx htr ↦ ?_, ?_⟩
    · have hEq : (insert (Fin.last I.1) (T₀.map Fin.castSuccEmb)).erase (Fin.castSuccEmb x) =
          insert (Fin.last I.1) ((T₀.erase x).map Fin.castSuccEmb) := by
        rw [Finset.erase_insert_of_ne (finset_castSucc_ne_last x).symm, Finset.map_erase]
      exact herase (Fin.castSuccEmb x) (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hx))
        (hEq ▸ (hins (T₀.erase x)).mpr htr)
    · by_contra hle
      have htr := (isTransversal_hatDownEq_map_of_isTransversal hT₀).mpr (not_lt.mp hle)
      exact herase (Fin.last I.1) (Finset.mem_insert_self _ _)
        ((Finset.erase_insert hlast).symm ▸ htr)
  · rintro ⟨hmin, hlt⟩ y hy htr
    rcases Finset.mem_insert.mp hy with rfl | hyT₀
    · rw [Finset.erase_insert hlast, isTransversal_hatDownEq_map_of_isTransversal hT₀] at htr
      omega
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hyT₀
      have hEq : (insert (Fin.last I.1) (T₀.map Fin.castSuccEmb)).erase (Fin.castSuccEmb x) =
          insert (Fin.last I.1) ((T₀.erase x).map Fin.castSuccEmb) := by
        rw [Finset.erase_insert_of_ne (finset_castSucc_ne_last x).symm, Finset.map_erase]
      rw [hEq, hins] at htr
      exact hmin x hx htr

/-- Every minimal transversal `T` of `hatDownEq k I` avoiding `Fin.last I.1` satisfies
`I.1 + 1 ≤ #T + k` (`I.1 - k + 1 ≤ #T` when `k ≤ I.1`). -/
theorem le_card_add_of_mem_transversalDual_hatDownEq_of_last_notMem {k : ℕ} {I : FinHypergraph}
    {T : Finset (Fin (I.1 + 1))} (hT : T ∈ (hatDownEq k I).2.transversalDual)
    (hnot : Fin.last I.1 ∉ T) : I.1 + 1 ≤ #T + k := by
  let T₀ : Finset (Fin I.1) := Finset.univ.filter fun i ↦ Fin.castSuccEmb i ∈ T
  have hT₀eq := eq_map_castSuccEmb_of_last_notMem T hnot
  have hcard : #T = #T₀ := by rw [← hT₀eq, Finset.card_map]
  rw [hcard]
  have htr : (hatDownEq k I).2.IsTransversal (T₀.map Fin.castSuccEmb) :=
    hT₀eq.symm ▸ (Finset.mem_transversalDual_iff.mp hT).isTransversal
  have hT₀tr : I.2.IsTransversal T₀ := by
    rw [Finset.isTransversal_iff]
    intro E hEI
    obtain ⟨y, hy⟩ := htr (E.map Fin.castSuccEmb)
      (mem_hatDownEqEdges_iff.mpr (Or.inl ⟨E, hEI, rfl⟩))
    rw [Finset.mem_inter, Finset.mem_map, Finset.mem_map] at hy
    obtain ⟨⟨i, hiT₀, rfl⟩, ⟨j, hjE, hji⟩⟩ := hy
    exact ⟨i, Finset.mem_inter.mpr ⟨hiT₀, Fin.castSuccEmb.injective hji.symm ▸ hjE⟩⟩
  exact (isTransversal_hatDownEq_map_of_isTransversal hT₀tr).mp htr

/-- When `k ≤ I.1`, every minimal transversal `T` of `hatDownEq k I` avoiding `Fin.last I.1`
satisfies `I.1 - k + 1 ≤ #T`. -/
theorem sub_add_one_le_card_of_mem_transversalDual_hatDownEq_of_last_notMem {k : ℕ}
    {I : FinHypergraph} (hk : k ≤ I.1) {T : Finset (Fin (I.1 + 1))}
    (hT : T ∈ (hatDownEq k I).2.transversalDual) (hnot : Fin.last I.1 ∉ T) :
    I.1 - k + 1 ≤ #T := by
  have h := le_card_add_of_mem_transversalDual_hatDownEq_of_last_notMem hT hnot
  omega

/-- **Proposition 19:** exact decomposition of
`(hatDownEq k I).2.transversalDual` into lifted small minimal transversals of `I` and minimal
transversals avoiding `Fin.last I.1` (which all satisfy `I.1 + 1 ≤ #T + k`). -/
theorem transversalDual_hatDownEq_eq (k : ℕ) (I : FinHypergraph) :
    (hatDownEq k I).2.transversalDual =
      ((I.2.transversalDual.filter fun T ↦ #T + k < I.1 + 1).image
        fun T ↦ insert (Fin.last I.1) (T.map Fin.castSuccEmb)) ∪
        ((hatDownEq k I).2.transversalDual.filter fun T ↦ Fin.last I.1 ∉ T) := by
  ext T
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  constructor
  · intro hT
    by_cases hlast : Fin.last I.1 ∈ T
    · left
      let T₀ : Finset (Fin I.1) := Finset.univ.filter fun i ↦ Fin.castSuccEmb i ∈ T
      have hT₀eq := eq_insert_last_map_castSuccEmb_of_last_mem T hlast
      have hmem : T₀ ∈ I.2.transversalDual ∧ #T₀ + k < I.1 + 1 :=
        insert_last_mem_transversalDual_hatDownEq_iff.mp (hT₀eq.symm ▸ hT)
      exact ⟨T₀, hmem, hT₀eq⟩
    · exact Or.inr ⟨hT, hlast⟩
  · rintro (⟨T₀, ⟨hT₀, hlt⟩, rfl⟩ | ⟨hT, _⟩)
    · exact insert_last_mem_transversalDual_hatDownEq_iff.mpr ⟨hT₀, hlt⟩
    · exact hT

/-- Sharpness counterexample for `\label{prop:hatdown}` (line 533): for `I₀ := ⟨2, {{0, 1}}⟩` and
`k = 2` (`I₀.1 - k + 1 = 1`), `{0} ∈ (hatDownEq 2 I₀).2.transversalDual` avoids `Fin.last 2` and
has cardinality `1` (not strictly greater than `I₀.1 - k + 1`). -/
theorem prop_hatdown_strict_gt_counterexample :
    let I₀ : FinHypergraph := ⟨2, {{0, 1}}⟩
    ({0} : Finset (Fin 3)) ∈ (hatDownEq 2 I₀).2.transversalDual ∧
      Fin.last 2 ∉ ({0} : Finset (Fin 3)) ∧
      #({0} : Finset (Fin 3)) = 1 ∧
      I₀.1 - 2 + 1 = 1 := by
  let I₀ : FinHypergraph := ⟨2, {{0, 1}}⟩
  have h1 : ({0} : Finset (Fin 3)) ∈ (hatDownEq 2 I₀).2.transversalDual := by
    rw [Finset.mem_transversalDual_iff, isMinimalTransversal_iff_erase]
    refine ⟨?_, fun y hy htr ↦ ?_⟩
    · rw [Finset.isTransversal_iff]
      intro F hF
      rcases mem_hatDownEqEdges_iff.mp hF with ⟨E, hEI, rfl⟩ | ⟨X, hXk, rfl⟩
      · have hE : E = {0, 1} := Finset.mem_singleton.mp hEI
        subst hE
        exact ⟨0, by decide⟩
      · have hX : X = {0, 1} := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          (by rw [hXk]; decide)
        subst hX
        exact ⟨0, by decide⟩
    · rw [Finset.mem_singleton] at hy
      subst hy
      rw [Finset.erase_singleton, Finset.isTransversal_iff] at htr
      obtain ⟨z, hz⟩ := htr (({0, 1} : Finset (Fin 2)).map Fin.castSuccEmb)
        (mem_hatDownEqEdges_iff.mpr (Or.inl ⟨{0, 1}, Finset.mem_singleton_self _, rfl⟩))
      rw [Finset.empty_inter] at hz
      exact Finset.notMem_empty z hz
  exact ⟨h1, by decide, rfl, rfl⟩

/-- Every transversal of `hatDownLe k I` contains `Fin.last I.1`. -/
theorem last_mem_of_isTransversal_hatDownLe {k : ℕ} {I : FinHypergraph}
    {T : Finset (Fin (I.1 + 1))} (hT : (hatDownLe k I).2.IsTransversal T) :
    Fin.last I.1 ∈ T := by
  have hmem : ({Fin.last I.1} : Finset (Fin (I.1 + 1))) ∈ hatDownLeEdges k I :=
    mem_hatDownLeEdges_iff.mpr (Or.inr ⟨∅, by simp, by simp⟩)
  obtain ⟨y, hy⟩ := (Finset.isTransversal_iff.mp hT) _ hmem
  rw [Finset.mem_inter, Finset.mem_singleton] at hy
  exact hy.2 ▸ hy.1

/-- Membership characterization for `(hatDownLe k I).2.transversalDual`: every minimal transversal
of `I` lifts uniquely to `hatDownLe k I` by adjoining `Fin.last I.1`. -/
theorem mem_transversalDual_hatDownLe_iff {k : ℕ} {I : FinHypergraph}
    {T : Finset (Fin (I.1 + 1))} :
    T ∈ (hatDownLe k I).2.transversalDual ↔
      ∃ T₀ ∈ I.2.transversalDual, insert (Fin.last I.1) (T₀.map Fin.castSuccEmb) = T := by
  have hins : ∀ S : Finset (Fin I.1),
      (hatDownLe k I).2.IsTransversal (insert (Fin.last I.1) (S.map Fin.castSuccEmb)) ↔
        I.2.IsTransversal S :=
    fun S ↦ isTransversal_insert_last_of_mem_iff (P := fun X ↦ #X ≤ k)
      (fun _ ↦ mem_hatDownLeEdges_iff) S
  constructor
  · intro hT
    have htr := (Finset.mem_transversalDual_iff.mp hT).isTransversal
    have hlast := last_mem_of_isTransversal_hatDownLe htr
    let T₀ : Finset (Fin I.1) := Finset.univ.filter fun i ↦ Fin.castSuccEmb i ∈ T
    have hT₀eq := eq_insert_last_map_castSuccEmb_of_last_mem T hlast
    refine ⟨T₀, Finset.mem_transversalDual_iff.mpr (isMinimalTransversal_iff_erase.mpr ⟨?_, ?_⟩),
      hT₀eq⟩
    · exact (hins T₀).mp (hT₀eq.symm ▸ htr)
    · intro x hx htr'
      have hEq : T.erase (Fin.castSuccEmb x) =
          insert (Fin.last I.1) ((T₀.erase x).map Fin.castSuccEmb) := by
        rw [← hT₀eq, Finset.erase_insert_of_ne (finset_castSucc_ne_last x).symm, Finset.map_erase]
      exact (isMinimalTransversal_iff_erase.mp (Finset.mem_transversalDual_iff.mp hT)).2
        (Fin.castSuccEmb x) (hT₀eq ▸ Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hx))
        (hEq ▸ (hins (T₀.erase x)).mpr htr')
  · rintro ⟨T₀, hT₀, rfl⟩
    rw [Finset.mem_transversalDual_iff] at hT₀
    rw [Finset.mem_transversalDual_iff, isMinimalTransversal_iff_erase]
    have hlast := last_notMem_map_castSuccEmb T₀
    refine ⟨(hins T₀).mpr hT₀.isTransversal, fun y hy htr ↦ ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hyT₀
    · rw [Finset.erase_insert hlast] at htr
      exact hlast (last_mem_of_isTransversal_hatDownLe htr)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hyT₀
      have hEq : (insert (Fin.last I.1) (T₀.map Fin.castSuccEmb)).erase (Fin.castSuccEmb x) =
          insert (Fin.last I.1) ((T₀.erase x).map Fin.castSuccEmb) := by
        rw [Finset.erase_insert_of_ne (finset_castSucc_ne_last x).symm, Finset.map_erase]
      rw [hEq, hins] at htr
      exact (isMinimalTransversal_iff_erase.mp hT₀).2 x hx htr

/-- Exact characterization of `(hatDownLe k I).2.transversalDual` (line 514 display): every
minimal transversal of `hatDownLe k I` is obtained by adjoining `Fin.last I.1` to a minimal
transversal of `I`. -/
theorem transversalDual_hatDownLe_eq (k : ℕ) (I : FinHypergraph) :
    (hatDownLe k I).2.transversalDual =
      I.2.transversalDual.image fun T ↦ insert (Fin.last I.1) (T.map Fin.castSuccEmb) := by
  ext T
  rw [mem_transversalDual_hatDownLe_iff, Finset.mem_image]

end ReductionHypergraphs

end Papers.arxiv_2407_00694
