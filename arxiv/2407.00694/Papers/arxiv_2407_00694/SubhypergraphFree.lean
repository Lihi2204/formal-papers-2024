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

public import Papers.arxiv_2407_00694.MainAlgorithm
public import Papers.arxiv_2407_00694.SubhypergraphClasses

/-!
# Partial-Subhypergraph-Closed Classes, Subhypergraph-Free Reductions, and `Trans-Enum` Bounds

This module formalizes the remaining results of Section 1 and Section 4 of
Arnaud Mary, *Enumeration of minimal transversals of hypergraphs of bounded VC-dimension*
(`arXiv:2407.00694`, 2026-01-30 revision) from `vcdim4.tex`.

## Main declarations

- `Papers.arxiv_2407_00694.inP_transHyp_of_isClosedUnderPartialSub`,
  `Papers.arxiv_2407_00694.exists_polytime_solver_of_isClosedUnderPartialSub`,
  `Papers.arxiv_2407_00694.boundedEdgeCard_isClosedUnderPartialSub_and_inP`: Corollary 2
  polynomial-time solvability of `Trans-Hyp` on proper partial-subhypergraph-closed classes.
- `Papers.arxiv_2407_00694.hatUp_mem_forbidsEdgeInduced`,
  `Papers.arxiv_2407_00694.hatUp_mem_forbidsRestriction`,
  `Papers.arxiv_2407_00694.forbidsEdgeInduced_empty_zero_eq_empty`,
  `Papers.arxiv_2407_00694.hatUp_empty_zero_notMem_forbidsEdgeInduced`,
  `Papers.arxiv_2407_00694.hatUp_empty_one_notMem_forbidsRestriction`,
  `Papers.arxiv_2407_00694.hatDownEq_mem_forbidsInducedSub`,
  `Papers.arxiv_2407_00694.hatDownLe_mem_forbidsInducedSub`: Lemma 20 `F`-freeness of `hatUp`,
  `hatDownEq`, and `hatDownLe` together with boundary witnesses.
- `Papers.arxiv_2407_00694.isAntichain_hatUp`,
  `Papers.arxiv_2407_00694.isAntichain_hatDownEq_hatUp`,
  `Papers.arxiv_2407_00694.hatDownEq_minimalMembers_counterexample`: Sperner preservation and
  minimalization counterexample.
- `Papers.arxiv_2407_00694.card_hatUp_transversalDual_eq_of_nonempty`,
  `Papers.arxiv_2407_00694.card_hatUp_transversalDual_le`,
  `Papers.arxiv_2407_00694.card_hatDownEq_snd_le`,
  `Papers.arxiv_2407_00694.card_hatDownEq_large_transversals_le`,
  `Papers.arxiv_2407_00694.card_hatDownEq_transversalDual_le`,
  `Papers.arxiv_2407_00694.transversalDual_hatDownEq_hatUp_small_eq`: `Trans-Enum` reduction
  cardinality bounds and exact minimal-transversal recovery.

## Source correspondence

From `vcdim4.tex` (`arXiv:2407.00694`, 2026-01-30 revision):

- Section 1 & Section 4.1 (`\label{cor:closed}`, lines 168–172 & 486):
  `inP_transHyp_of_isClosedUnderPartialSub`, `exists_polytime_solver_of_isClosedUnderPartialSub`,
  `boundedEdgeCard_isClosedUnderPartialSub_and_inP`.
- Section 4.2 (`\label{lem:sub_hypergraph}`, lines 541–557): `hatUp_mem_forbidsEdgeInduced`,
  `hatUp_mem_forbidsRestriction`, `hatDownEq_mem_forbidsInducedSub`,
  `hatDownLe_mem_forbidsInducedSub`, `isAntichain_hatUp`, `isAntichain_hatDownEq_hatUp`.
- Section 4.2 (`\label{thm:sub_hypergraph}`, lines 562–578):
  `card_hatUp_transversalDual_eq_of_nonempty`, `card_hatDownEq_snd_le`,
  `card_hatDownEq_transversalDual_le`, `transversalDual_hatDownEq_hatUp_small_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_00694

open Finset Hypergraph
open scoped Finset

/-! ### Internal `Fin` and `Hypergraph.Iso` Helpers -/

section Helpers

private lemma fin_castAdd_ne_natAdd {n k : ℕ} (i : Fin n) (r : Fin k) :
    Fin.castAddEmb k i ≠ Fin.natAdd n r := fun h ↦ by
  have hv := congrArg Fin.val h
  rw [Fin.castAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

private lemma fin_castSucc_ne_last {n : ℕ} (i : Fin n) :
    Fin.castSuccEmb i ≠ Fin.last n := fun h ↦ by
  have hv := congrArg Fin.val h
  rw [Fin.castSuccEmb_apply, Fin.val_castSucc, Fin.val_last] at hv
  omega

private lemma fin_last_notMem_map_castSuccEmb {n : ℕ} (S : Finset (Fin n)) :
    Fin.last n ∉ S.map Fin.castSuccEmb := fun hm ↦ by
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hm
  exact fin_castSucc_ne_last i hi

private lemma eq_map_castSuccEmb_of_last_notMem_aux {n : ℕ} (T : Finset (Fin (n + 1)))
    (hnot : Fin.last n ∉ T) :
    (Finset.univ.filter fun i : Fin n ↦ Fin.castSuccEmb i ∈ T).map Fin.castSuccEmb = T := by
  ext x
  refine Fin.lastCases ?_ (fun i ↦ ?_) x
  · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, hnot, iff_false,
      not_exists, not_and]
    exact fun i _ h ↦ fin_castSucc_ne_last i h
  · rw [Finset.mem_map]
    refine ⟨fun ⟨j, hj, hji⟩ ↦ ?_,
      fun hi ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩⟩
    exact Fin.castSucc_injective n hji ▸ (Finset.mem_filter.mp hj).2

private lemma eq_insert_last_map_castSuccEmb_of_last_mem_aux {n : ℕ} (T : Finset (Fin (n + 1)))
    (hmem : Fin.last n ∈ T) :
    insert (Fin.last n)
      ((Finset.univ.filter fun i : Fin n ↦ Fin.castSuccEmb i ∈ T).map Fin.castSuccEmb) = T := by
  ext x
  refine Fin.lastCases ?_ (fun i ↦ ?_) x
  · simp [hmem]
  · rw [Finset.mem_insert, Finset.mem_map]
    refine ⟨?_, fun hi ↦ Or.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩⟩
    rintro (hlast | ⟨j, hj, hji⟩)
    · exact False.elim (fin_castSucc_ne_last i hlast)
    · exact Fin.castSucc_injective n hji ▸ (Finset.mem_filter.mp hj).2

private lemma card_eq_card_of_iso_simple {V W : Type*} {P : Hypergraph V}
    {V' : Finset V} [Fintype W] {F : Finset (Finset W)}
    (hVP : V(P) = (V' : Set V)) (φ : P.Iso F.toSimpleHypergraph) :
    #V' = Fintype.card W := by
  have hcard : Nat.card V(P) = Nat.card V(F.toSimpleHypergraph) := Nat.card_congr φ.toEquiv
  rw [hVP, toSimpleHypergraph_vertexSet, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    Set.ncard_coe_finset, Set.ncard_univ, Nat.card_eq_fintype_card] at hcard
  exact hcard

private lemma iso_of_empty_vertices_edges {V W : Type*} {P : Hypergraph V} {Q : Hypergraph W}
    (hVP : V(P) = ∅) (hVQ : V(Q) = ∅) (hEP : E(P) = ∅) (hEQ : E(Q) = ∅) :
    Nonempty (P.Iso Q) :=
  ⟨Hypergraph.Iso.ofBijectiveEdges
    { toFun := fun x ↦ False.elim (by rw [hVP] at x; exact Set.notMem_empty x.1 x.2)
      invFun := fun y ↦ False.elim (by rw [hVQ] at y; exact Set.notMem_empty y.1 y.2)
      left_inv := fun x ↦ False.elim (by rw [hVP] at x; exact Set.notMem_empty x.1 x.2)
      right_inv := fun y ↦ False.elim (by rw [hVQ] at y; exact Set.notMem_empty y.1 y.2) }
    (fun e he ↦ False.elim (by rw [hEP] at he; exact Set.notMem_empty e he))
    (fun f hf ↦ False.elim (by rw [hEQ] at hf; exact Set.notMem_empty f hf))⟩

end Helpers

/-! ### Corollary 2: Partial-Subhypergraph-Closed Classes in `InP` -/

section ClosedClasses

/-- **Polynomial-time `Trans-Hyp` for partial-subhypergraph-closed classes:** if
`C : Set FinHypergraph` is a proper class closed under partial subhypergraphs, then `Trans-Hyp`
restricted to valid instances with `I.1 ∈ C ∨ I.2 ∈ C` belongs to `Computability.InP`. -/
theorem inP_transHyp_of_isClosedUnderPartialSub {C : Set FinHypergraph}
    (hC : IsClosedUnderPartialSub C) (hproper : ∃ F : FinHypergraph, F ∉ C) :
    Computability.InP
      (fun x : {I : TransHypInstance // IsValidTransHyp I ∧ (I.1 ∈ C ∨ I.2 ∈ C)} ↦
        encodeTransHyp x.1)
      {x | IsDualPair x.1} := by
  obtain ⟨k, hk⟩ := exists_vcDim_lt_of_isClosedUnderPartialSub hC hproper
  let S₁ := {I : TransHypInstance // IsValidTransHyp I ∧ (I.1 ∈ C ∨ I.2 ∈ C)}
  let S₂ := {I : TransHypInstance // IsValidTransHyp I ∧ (I.1.2.vcDim < k ∨ I.2.2.vcDim < k)}
  let f : S₁ → S₂ := fun x ↦ ⟨x.1, x.2.1, x.2.2.elim (fun h ↦ Or.inl (hk _ h))
    (fun h ↦ Or.inr (hk _ h))⟩
  have hid : Computability.ComputableInPolyTime
      (id : List (((Unit ⊕ Unit) ⊕ Bool) ⊕ ((Unit ⊕ Unit) ⊕ Bool)) → _)
      (id : List (((Unit ⊕ Unit) ⊕ Bool) ⊕ ((Unit ⊕ Unit) ⊕ Bool)) → _) id :=
    (Computability.computableInPolyTime_map id).of_eq List.map_id
  have hcomp : Computability.ComputableInPolyTime (fun x : S₁ ↦ encodeTransHyp x.1)
      (fun y : S₂ ↦ encodeTransHyp y.1) f := hid.reencode fun _ ↦ rfl
  exact (inP_transHyp_vcDim_lt_subtype k).of_manyOneReducible
    (Computability.polyTimeManyOneReducible_iff.mpr ⟨f, hcomp, fun _ ↦ Iff.rfl⟩)

/-- **Witness-returning polynomial-time solver:** any proper class `C : Set FinHypergraph` closed
under partial subhypergraphs admits a fixed threshold `k : ℕ` such that `solveTransHypSymm k` runs
in polynomial time, decides `IsDualPair` on valid instances with `I.1 ∈ C ∨ I.2 ∈ C`, and
certifies non-duality via a minimal transversal in `I.1.2.transversalDual \ I.2.2`. -/
theorem exists_polytime_solver_of_isClosedUnderPartialSub {C : Set FinHypergraph}
    (hC : IsClosedUnderPartialSub C) (hproper : ∃ F : FinHypergraph, F ∉ C) :
    ∃ k : ℕ,
      Computability.ComputableInPolyTime encodeTransHyp encodeOptBits (solveTransHypSymm k) ∧
      (∀ I : TransHypInstance, IsValidTransHyp I → (I.1 ∈ C ∨ I.2 ∈ C) →
        (solveTransHypSymm k I = none ↔ IsDualPair I)) ∧
      (∀ (I : TransHypInstance) (E'_bits : List Bool) (hEq : I.1.1 = I.2.1),
        solveTransHypSymm k I = some E'_bits →
        decodeFinsetBits I.1.1 E'_bits ∈ I.1.2.transversalDual ∧
          decodeFinsetBits I.1.1 E'_bits ∉ (hEq ▸ I.2.2)) := by
  obtain ⟨k, hk⟩ := exists_vcDim_lt_of_isClosedUnderPartialSub hC hproper
  refine ⟨k, computableInPolyTime_solveTransHypSymm k, fun I hvalid hmem ↦ ?_,
    fun I E'_bits hEq h ↦ solveTransHypSymm_eq_some_implies hEq h⟩
  exact solveTransHypSymm_eq_none_iff hvalid
    (hmem.elim (fun h1 ↦ Or.inl (hk _ h1)) (fun h2 ↦ Or.inr (hk _ h2)))

/-- **Non-vacuity witness for partial-subhypergraph-closed tractability:** the class
`C₂ := {H : FinHypergraph | ∀ E ∈ H.2, #E ≤ 2}` is closed under partial subhypergraphs, omits
`⟨3, {Finset.univ}⟩`, contains `spernerPairFinHypergraph`, and places `Trans-Hyp` in
`Computability.InP`. -/
theorem boundedEdgeCard_isClosedUnderPartialSub_and_inP :
    let C₂ : Set FinHypergraph := {H : FinHypergraph | ∀ E ∈ H.2, #E ≤ 2}
    IsClosedUnderPartialSub C₂ ∧
      (⟨3, {Finset.univ}⟩ : FinHypergraph) ∉ C₂ ∧
      spernerPairFinHypergraph ∈ C₂ ∧
      Computability.InP
        (fun x : {I : TransHypInstance // IsValidTransHyp I ∧ (I.1 ∈ C₂ ∨ I.2 ∈ C₂)} ↦
          encodeTransHyp x.1)
        {x | IsDualPair x.1} := by
  let C₂ : Set FinHypergraph := {H : FinHypergraph | ∀ E ∈ H.2, #E ≤ 2}
  have hC₂ : IsClosedUnderPartialSub C₂ := by
    intro H hH G V' E' hE' ⟨φ⟩ F hFG
    have hFedge : (F : Set (Fin G.1)) ∈ E(G.2.toSimpleHypergraph) :=
      coe_mem_edgeSet_toSimpleHypergraph_iff.mpr hFG
    obtain ⟨e, ⟨⟨A, hAE', rfl⟩, _⟩, hAe⟩ := mem_partialSub_edgeSet_iff.mp
      (φ.symm_mapSet_mem_edgeSet hFedge)
    have hncard : (φ.symm.mapSet (F : Set (Fin G.1))).ncard = (F : Set (Fin G.1)).ncard :=
      Hypergraph.ncard_mapSet φ.symm.toEquiv
        (by rw [toSimpleHypergraph_vertexSet]; exact Set.subset_univ _)
    have hle : ((A : Set (Fin H.1)) ∩ (V' : Set (Fin H.1))).ncard ≤ (A : Set (Fin H.1)).ncard :=
      Set.ncard_le_ncard Set.inter_subset_left A.finite_toSet
    rw [hAe, hncard, Set.ncard_coe_finset, Set.ncard_coe_finset] at hle
    exact hle.trans (hH A (hE' hAE'))
  have hnot : (⟨3, {Finset.univ}⟩ : FinHypergraph) ∉ C₂ := by
    intro hmem
    have h3 := hmem Finset.univ (Finset.mem_singleton_self _)
    simp at h3
  have hsperner : spernerPairFinHypergraph ∈ C₂ := by
    dsimp only [C₂]
    decide
  exact ⟨hC₂, hnot, hsperner, inP_transHyp_of_isClosedUnderPartialSub hC₂ ⟨_, hnot⟩⟩

end ClosedClasses

/-! ### Lemma 20: Subhypergraph-Freeness of `hatUp`, `hatDownEq`, and `hatDownLe` -/

section SubhypergraphFreeness

/-- Whenever `1 ≤ F.1 ∨ F.2.Nonempty`, `hatUp (F.1 + 1) H` forbids `F` as an edge-induced
subhypergraph. -/
theorem hatUp_mem_forbidsEdgeInduced {F H : FinHypergraph} (hF : 1 ≤ F.1 ∨ F.2.Nonempty) :
    hatUp (F.1 + 1) H ∈ forbidsEdgeInduced F := by
  rw [mem_forbidsEdgeInduced_iff, isEdgeInducedSubhypergraphCopy_iff]
  rintro ⟨E', hE', ⟨φ⟩⟩
  let P := (hatUp (F.1 + 1) H).2.toSimpleHypergraph.edgeInduce
    ((↑) '' (E' : Set (Finset (Fin (H.1 + (F.1 + 1))))))
  rcases E'.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
  · have hVP : V(P) = ∅ := by simp [P, Hypergraph.edgeInduce_vertexSet]
    have hEP : E(P) = ∅ := by simp [P, Hypergraph.edgeInduce_edgeSet]
    rcases hF with hF1 | ⟨E₀, hE₀⟩
    · have hcard : Nat.card V(P) = Nat.card V(F.2.toSimpleHypergraph) :=
        Nat.card_congr φ.toEquiv
      rw [hVP, toSimpleHypergraph_vertexSet, Nat.card_coe_set_eq, Set.ncard_empty,
        Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
      omega
    · have hf : φ.symm.mapSet (E₀ : Set (Fin F.1)) ∈ E(P) :=
        φ.symm_mapSet_mem_edgeSet (coe_mem_edgeSet_toSimpleHypergraph_iff.mpr hE₀)
      rw [hEP] at hf
      exact Set.notMem_empty _ hf
  · obtain ⟨_, _, hAe₀⟩ := mem_hatUpEdges_iff.mp (hE' he₀)
    let added : Finset (Fin (H.1 + (F.1 + 1))) := Finset.univ.image (Fin.natAdd H.1)
    have hadded_sub : (added : Set (Fin (H.1 + (F.1 + 1)))) ⊆ V(P) := by
      have he₀P : (e₀ : Set (Fin (H.1 + (F.1 + 1)))) ∈ E(P) :=
        ⟨⟨e₀, he₀, rfl⟩, coe_mem_edgeSet_toSimpleHypergraph_iff.mpr (hE' he₀)⟩
      exact Set.Subset.trans (Finset.coe_subset.mpr (hAe₀ ▸ Finset.subset_union_right))
        (P.subset_vertexSet_of_mem_edgeSet he₀P)
    have hadded_card : #added = F.1 + 1 := by
      rw [Finset.card_image_of_injective _ (Fin.natAdd_injective (F.1 + 1) H.1),
        Finset.card_univ, Fintype.card_fin]
    have hcard_le : (added : Set (Fin (H.1 + (F.1 + 1)))).ncard ≤ V(P).ncard :=
      Set.ncard_le_ncard hadded_sub (Set.toFinite _)
    have hcard_iso : Nat.card V(P) = Nat.card V(F.2.toSimpleHypergraph) :=
      Nat.card_congr φ.toEquiv
    rw [toSimpleHypergraph_vertexSet, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard_iso
    rw [Set.ncard_coe_finset, hadded_card, hcard_iso] at hcard_le
    omega

/-- Every hypergraph contains the zero-vertex edgeless hypergraph `⟨0, ∅⟩` as an edge-induced
subhypergraph. -/
theorem forbidsEdgeInduced_empty_zero_eq_empty : forbidsEdgeInduced ⟨0, ∅⟩ = ∅ := by
  ext H
  simp only [mem_forbidsEdgeInduced_iff, isEdgeInducedSubhypergraphCopy_iff,
    Set.mem_empty_iff_false, iff_false, not_not]
  refine ⟨∅, Finset.empty_subset _, iso_of_empty_vertices_edges
    (by simp [Hypergraph.edgeInduce_vertexSet])
    (Set.eq_empty_iff_forall_notMem.mpr fun x _ ↦ Fin.elim0 x)
    (by simp [Hypergraph.edgeInduce_edgeSet])
    (Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      obtain ⟨E, hE, _⟩ := (toSimpleHypergraph_edgeSet _).subset he
      exact Finset.notMem_empty E hE)⟩

/-- Boundary witness showing `hatUp 1 H` does not forbid `⟨0, ∅⟩` as an edge-induced
subhypergraph. -/
theorem hatUp_empty_zero_notMem_forbidsEdgeInduced (H : FinHypergraph) :
    hatUp 1 H ∉ forbidsEdgeInduced ⟨0, ∅⟩ := by
  rw [forbidsEdgeInduced_empty_zero_eq_empty]
  exact Set.notMem_empty _

/-- Whenever `F.2.Nonempty`, `hatUp (F.1 + 1) H` forbids `F` as a restriction. -/
theorem hatUp_mem_forbidsRestriction {F H : FinHypergraph} (hF : F.2.Nonempty) :
    hatUp (F.1 + 1) H ∈ forbidsRestriction F := by
  rw [mem_forbidsRestriction_iff, isRestrictionCopy_iff]
  rintro ⟨V', ⟨φ⟩⟩
  let P := (hatUp (F.1 + 1) H).2.toSimpleHypergraph.induce
    (V' : Set (Fin (H.1 + (F.1 + 1))))
  obtain ⟨E₀, hE₀⟩ := hF
  have hf : φ.symm.mapSet (E₀ : Set (Fin F.1)) ∈ E(P) :=
    φ.symm_mapSet_mem_edgeSet (coe_mem_edgeSet_toSimpleHypergraph_iff.mpr hE₀)
  rw [mem_induce_edgeSet_iff] at hf
  obtain ⟨A, hAH, hAe⟩ := (toSimpleHypergraph_edgeSet _).subset hf.1
  obtain ⟨_, _, hAeq⟩ := mem_hatUpEdges_iff.mp hAH
  let added : Finset (Fin (H.1 + (F.1 + 1))) := Finset.univ.image (Fin.natAdd H.1)
  have hadded_sub : added ⊆ V' :=
    Finset.Subset.trans (hAeq ▸ Finset.subset_union_right)
      (Finset.coe_subset.mp (hAe.symm ▸ hf.2))
  have hadded_card : #added = F.1 + 1 := by
    rw [Finset.card_image_of_injective _ (Fin.natAdd_injective (F.1 + 1) H.1),
      Finset.card_univ, Fintype.card_fin]
  have hVP : V(P) = (V' : Set (Fin (H.1 + (F.1 + 1)))) := by
    rw [induce_vertexSet, toSimpleHypergraph_vertexSet, Set.univ_inter]
  have hV'card : #V' = F.1 := by
    simpa [Fintype.card_fin] using card_eq_card_of_iso_simple hVP φ
  have hle := Finset.card_le_card hadded_sub
  omega

/-- Boundary witness showing `hatUp 2 ⟨1, {{0}}⟩ ∉ forbidsRestriction ⟨1, ∅⟩` when `F` has no
hyperedges. -/
theorem hatUp_empty_one_notMem_forbidsRestriction :
    hatUp 2 ⟨1, {{0}}⟩ ∉ forbidsRestriction ⟨1, ∅⟩ := by
  rw [mem_forbidsRestriction_iff, not_not, isRestrictionCopy_iff]
  let V' : Finset (Fin 3) := {0}
  let P := (hatUp 2 ⟨1, {{0}}⟩).2.toSimpleHypergraph.induce (V' : Set (Fin 3))
  have hVP : V(P) = (V' : Set (Fin 3)) := by
    rw [induce_vertexSet, toSimpleHypergraph_vertexSet, Set.univ_inter]
  have he : V(P) ≃ V((∅ : Finset (Finset (Fin 1))).toSimpleHypergraph) :=
    { toFun := fun _ ↦ ⟨0, by rw [toSimpleHypergraph_vertexSet]; exact Set.mem_univ _⟩
      invFun := fun _ ↦ ⟨0, by rw [hVP]; exact Finset.mem_coe.mpr (Finset.mem_singleton_self 0)⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rw [hVP, Finset.mem_coe, Finset.mem_singleton] at hx
        exact Subtype.ext hx.symm
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (Fin.eq_zero y).symm }
  refine ⟨V', ⟨Hypergraph.Iso.ofBijectiveEdges he ?_ ?_⟩⟩
  · intro f hf
    rw [mem_induce_edgeSet_iff] at hf
    obtain ⟨A, hAH, hAf⟩ := (toSimpleHypergraph_edgeSet _).subset hf.1
    obtain ⟨_, _, hAeq⟩ := mem_hatUpEdges_iff.mp hAH
    have h1A : (1 : Fin 3) ∈ A := hAeq ▸ Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
    have h1V' : (1 : Fin 3) ∈ V' := Finset.coe_subset.mp (hAf.symm ▸ hf.2) h1A
    simp [V'] at h1V'
  · intro g hg
    obtain ⟨E, hE, _⟩ := (toSimpleHypergraph_edgeSet _).subset hg
    exact False.elim (Finset.notMem_empty E hE)

private lemma forbidsInducedSub_of_forall_card_eq_mem {F : FinHypergraph} {n ℓ : ℕ}
    {E_H : Finset (Finset (Fin (n + 1)))}
    (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ F.1) (hFn : F.1 ≤ n)
    (hcnt : #{E ∈ F.2 | #E = ℓ} < (F.1 - 1).choose (ℓ - 1))
    (hsat : ∀ X : Finset (Fin n), #X = ℓ →
      insert (Fin.last n) (X.map Fin.castSuccEmb) ∈ E_H) :
    (⟨n + 1, E_H⟩ : FinHypergraph) ∈ forbidsInducedSub F := by
  classical
  rw [mem_forbidsInducedSub_iff, isInducedSubhypergraphCopy_iff]
  rintro ⟨V', ⟨φ⟩⟩
  let P := E_H.toSimpleHypergraph.trace (V' : Set (Fin (n + 1)))
  have hVP : V(P) = (V' : Set (Fin (n + 1))) := by
    rw [trace_vertexSet, toSimpleHypergraph_vertexSet, Set.univ_inter]
  have hV'card : #V' = F.1 := by
    simpa [Fintype.card_fin] using card_eq_card_of_iso_simple hVP φ
  let T_edges : Finset (Finset (Fin (n + 1))) := (E_H.image (· ∩ V')).filter fun D ↦ #D = ℓ
  let mapEdge : Finset (Fin (n + 1)) → Finset (Fin F.1) := fun D ↦
    Finset.univ.filter fun i ↦
      (φ.toEquiv.symm ⟨i, by rw [toSimpleHypergraph_vertexSet]; exact Set.mem_univ _⟩ :
        Fin (n + 1)) ∈ D
  have hmap_eq : ∀ D, (mapEdge D : Set (Fin F.1)) = φ.mapSet (D : Set (Fin (n + 1))) := fun D ↦ by
    ext i
    rw [Finset.mem_coe, Finset.mem_filter, φ.mem_mapSet_iff]
    simp
  have hDV' : ∀ D ∈ T_edges, D ⊆ V' := fun D hD ↦ by
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hD).1
    exact Finset.inter_subset_right
  have hT_le : #T_edges ≤ #{E ∈ F.2 | #E = ℓ} := by
    refine Finset.card_le_card_of_injOn mapEdge ?_ ?_
    · intro D hD
      obtain ⟨hDimg, hDcard⟩ := Finset.mem_filter.mp hD
      obtain ⟨A, hAE, hAV⟩ := Finset.mem_image.mp hDimg
      have hDne : D.Nonempty := Finset.card_pos.mp (hDcard ▸ h1)
      have hDP : (D : Set (Fin (n + 1))) ∈ E(P) :=
        mem_trace_edgeSet_iff.mpr ⟨(A : Set _), coe_mem_edgeSet_toSimpleHypergraph_iff.mpr hAE,
          by exact_mod_cast hAV ▸ hDne, by exact_mod_cast hAV⟩
      have hFedge : (mapEdge D : Set (Fin F.1)) ∈ E(F.2.toSimpleHypergraph) := by
        rw [hmap_eq]; exact φ.mapSet_mem_edgeSet hDP
      have hnc : (φ.mapSet (D : Set (Fin (n + 1)))).ncard = (D : Set (Fin (n + 1))).ncard :=
        Hypergraph.ncard_mapSet φ.toEquiv (by rw [hVP]; exact Finset.coe_subset.mpr (hDV' D hD))
      rw [← hmap_eq, Set.ncard_coe_finset, Set.ncard_coe_finset, hDcard] at hnc
      exact Finset.mem_filter.mpr ⟨coe_mem_edgeSet_toSimpleHypergraph_iff.mp hFedge, hnc⟩
    · intro D₁ hD₁ D₂ hD₂ hEq
      have hset : φ.mapSet (D₁ : Set (Fin (n + 1))) = φ.mapSet (D₂ : Set (Fin (n + 1))) := by
        rw [← hmap_eq D₁, ← hmap_eq D₂, hEq]
      have hsym := congrArg φ.symm.mapSet hset
      rw [φ.symm_mapSet_mapSet (by rw [hVP]; exact Finset.coe_subset.mpr (hDV' D₁ hD₁)),
        φ.symm_mapSet_mapSet (by rw [hVP]; exact Finset.coe_subset.mpr (hDV' D₂ hD₂))] at hsym
      exact Finset.coe_injective hsym
  let V₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ Fin.castSuccEmb i ∈ V'
  have hlower : (F.1 - 1).choose (ℓ - 1) ≤ #T_edges := by
    by_cases hlast : Fin.last n ∈ V'
    · have hV'eq := eq_insert_last_map_castSuccEmb_of_last_mem_aux V' hlast
      have hV₀card : #V₀ = F.1 - 1 := by
        have h := congrArg Finset.card hV'eq
        rw [Finset.card_insert_of_notMem (fin_last_notMem_map_castSuccEmb V₀),
          Finset.card_map, hV'card] at h
        omega
      have hltU : #V₀ < #(Finset.univ : Finset (Fin n)) := by
        rw [Finset.card_univ, Fintype.card_fin, hV₀card]; omega
      obtain ⟨y, hy⟩ : ∃ y : Fin n, y ∉ V₀ := by
        by_contra hall
        push Not at hall
        rw [Finset.eq_univ_iff_forall.mpr hall] at hltU
        exact lt_irrefl _ hltU
      let g : Finset (Fin n) → Finset (Fin (n + 1)) := fun X₀ ↦
        insert (Fin.last n) (X₀.map Fin.castSuccEmb)
      rw [← (by rw [Finset.card_powersetCard, hV₀card] :
        #(V₀.powersetCard (ℓ - 1)) = (F.1 - 1).choose (ℓ - 1))]
      refine Finset.card_le_card_of_injOn g ?_ ?_
      · intro X₀ hX₀
        obtain ⟨hX₀V₀, hX₀card⟩ := Finset.mem_powersetCard.mp hX₀
        have hinsCard : #(insert y X₀) = ℓ := by
          rw [Finset.card_insert_of_notMem (fun hm ↦ hy (hX₀V₀ hm)), hX₀card]; omega
        have hinter : (insert (Fin.last n) ((insert y X₀).map Fin.castSuccEmb)) ∩ V' = g X₀ := by
          ext z
          refine Fin.lastCases (by simp [g, hlast]) (fun i ↦ ?_) z
          have hne : i.castSucc ≠ Fin.last n := Fin.ne_of_lt (Fin.castSucc_lt_last i)
          simp only [g, Finset.mem_inter, Finset.mem_insert, Finset.mem_map, hne, false_or]
          constructor
          · rintro ⟨⟨j, hj, hji⟩, hiV'⟩
            have hj_eq : j = i :=
              Fin.castSucc_injective n (by simpa [Fin.castSuccEmb_apply] using hji)
            subst hj_eq
            rcases hj with rfl | hjX₀
            · exact False.elim (hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiV'⟩))
            · exact ⟨j, hjX₀, rfl⟩
          · rintro ⟨j, hjX₀, hji⟩
            exact ⟨⟨j, Or.inr hjX₀, hji⟩, hji ▸ (Finset.mem_filter.mp (hX₀V₀ hjX₀)).2⟩
        have hgCard : #(g X₀) = ℓ := by
          dsimp only [g]
          rw [Finset.card_insert_of_notMem (fin_last_notMem_map_castSuccEmb X₀),
            Finset.card_map, hX₀card]; omega
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨_, hsat (insert y X₀) hinsCard, hinter⟩, hgCard⟩
      · intro X₁ _ X₂ _ hEq
        have hEr := congrArg (Finset.erase · (Fin.last n)) hEq
        dsimp only [g] at hEr
        rw [Finset.erase_insert (fin_last_notMem_map_castSuccEmb X₁),
          Finset.erase_insert (fin_last_notMem_map_castSuccEmb X₂)] at hEr
        exact Finset.map_injective Fin.castSuccEmb hEr
    · have hV₀card : #V₀ = F.1 := by
        have h := congrArg Finset.card (eq_map_castSuccEmb_of_last_notMem_aux V' hlast)
        rw [Finset.card_map, hV'card] at h
        exact h
      have hchoose : (F.1 - 1).choose (ℓ - 1) ≤ F.1.choose ℓ := by
        obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' (h1.trans hℓ)
        obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' h1
        rw [ha, hb, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.choose_succ_succ]
        exact Nat.le_add_right _ _
      refine hchoose.trans ?_
      rw [← (by rw [Finset.card_powersetCard, hV₀card] :
        #(V₀.powersetCard ℓ) = F.1.choose ℓ)]
      refine Finset.card_le_card_of_injOn (Finset.map Fin.castSuccEmb) ?_ ?_
      · intro X hX
        obtain ⟨hXV₀, hXcard⟩ := Finset.mem_powersetCard.mp hX
        have hinter : (insert (Fin.last n) (X.map Fin.castSuccEmb)) ∩ V' =
            X.map Fin.castSuccEmb := by
          ext z
          refine Fin.lastCases (by simp [hlast]) (fun i ↦ ?_) z
          have hne : i.castSucc ≠ Fin.last n := Fin.ne_of_lt (Fin.castSucc_lt_last i)
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_map, hne, false_or]
          exact ⟨fun ⟨h1, _⟩ ↦ h1, fun ⟨j, hjX, hji⟩ ↦
            ⟨⟨j, hjX, hji⟩, hji ▸ (Finset.mem_filter.mp (hXV₀ hjX)).2⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, hsat X hXcard, hinter⟩,
          by rw [Finset.card_map, hXcard]⟩
      · intro X₁ _ X₂ _ hEq
        exact Finset.map_injective Fin.castSuccEmb hEq
  omega

/-- **Induced-subhypergraph avoidance (`hatDownEq`):** if `1 ≤ ℓ ≤ F.1 ≤ H.1` and `F` has
strictly fewer than `(F.1 - 1).choose (ℓ - 1)` hyperedges of size `ℓ`, then `hatDownEq ℓ H`
forbids `F` as an induced subhypergraph (`trace`). -/
theorem hatDownEq_mem_forbidsInducedSub {F H : FinHypergraph} {ℓ : ℕ}
    (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ F.1) (hFH : F.1 ≤ H.1)
    (hcnt : #{E ∈ F.2 | #E = ℓ} < (F.1 - 1).choose (ℓ - 1)) :
    hatDownEq ℓ H ∈ forbidsInducedSub F :=
  forbidsInducedSub_of_forall_card_eq_mem h1 hℓ hFH hcnt
    fun X hX ↦ mem_hatDownEqEdges_iff.mpr (Or.inr ⟨X, hX, rfl⟩)

/-- **Induced-subhypergraph avoidance (`hatDownLe`):** under the same hypotheses, `hatDownLe ℓ H`
also forbids `F` as an induced subhypergraph (`trace`). -/
theorem hatDownLe_mem_forbidsInducedSub {F H : FinHypergraph} {ℓ : ℕ}
    (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ F.1) (hFH : F.1 ≤ H.1)
    (hcnt : #{E ∈ F.2 | #E = ℓ} < (F.1 - 1).choose (ℓ - 1)) :
    hatDownLe ℓ H ∈ forbidsInducedSub F :=
  forbidsInducedSub_of_forall_card_eq_mem h1 hℓ hFH hcnt
    fun X hX ↦ mem_hatDownLeEdges_iff.mpr (Or.inr ⟨X, hX.le, rfl⟩)

end SubhypergraphFreeness

/-! ### Sperner Preservation and Minimalization Counterexample -/

section SpernerPreservation

/-- `hatUp k` preserves the Sperner antichain property under set inclusion. -/
theorem isAntichain_hatUp {k : ℕ} {I : FinHypergraph}
    (hI : IsAntichain (· ⊆ ·) (I.2 : Set (Finset (Fin I.1)))) :
    IsAntichain (· ⊆ ·) ((hatUp k I).2 : Set (Finset (Fin (I.1 + k)))) := by
  intro A hA B hB hne hAB
  obtain ⟨E₁, hE₁, rfl⟩ := mem_hatUpEdges_iff.mp (Finset.mem_coe.mp hA)
  obtain ⟨E₂, hE₂, rfl⟩ := mem_hatUpEdges_iff.mp (Finset.mem_coe.mp hB)
  have hE₁₂ : E₁ ⊆ E₂ := fun i hi ↦ by
    have hmem : Fin.castAddEmb k i ∈
        (E₂.map (Fin.castAddEmb k)) ∪ (Finset.univ.image (Fin.natAdd I.1)) :=
      hAB (Finset.mem_union_left _ (Finset.mem_map_of_mem _ hi))
    rcases Finset.mem_union.mp hmem with hmap | himg
    · exact (Finset.mem_map' _).mp hmap
    · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp himg
      exact False.elim (fin_castAdd_ne_natAdd i r hr.symm)
  exact hne (congrArg (fun E : Finset (Fin I.1) ↦
    (E.map (Fin.castAddEmb k)) ∪ (Finset.univ.image (Fin.natAdd I.1))) (hI.eq hE₁ hE₂ hE₁₂))

/-- Composing `hatDownEq ℓ` with `hatUp m` (`ℓ + 1 ≤ m`) preserves the Sperner antichain
property without minimalization. -/
theorem isAntichain_hatDownEq_hatUp {ℓ m : ℕ} {I : FinHypergraph}
    (hI : IsAntichain (· ⊆ ·) (I.2 : Set (Finset (Fin I.1)))) (hlm : ℓ + 1 ≤ m) :
    IsAntichain (· ⊆ ·) ((hatDownEq ℓ (hatUp m I)).2 : Set (Finset (Fin (I.1 + m + 1)))) := by
  have hup := isAntichain_hatUp (k := m) hI
  intro A hA B hB hne hAB
  rcases mem_hatDownEqEdges_iff.mp (Finset.mem_coe.mp hA) with
      ⟨E₁, hE₁, rfl⟩ | ⟨X₁, hX₁, rfl⟩ <;>
    rcases mem_hatDownEqEdges_iff.mp (Finset.mem_coe.mp hB) with
      ⟨E₂, hE₂, rfl⟩ | ⟨X₂, hX₂, rfl⟩
  · have hE₁₂ : E₁ ⊆ E₂ := fun x hx ↦
      (Finset.mem_map' Fin.castSuccEmb).mp (hAB (Finset.mem_map_of_mem _ hx))
    exact hne (congrArg (Finset.map Fin.castSuccEmb) (hup.eq hE₁ hE₂ hE₁₂))
  · have hsub : E₁.map Fin.castSuccEmb ⊆ X₂.map Fin.castSuccEmb := fun z hz ↦ by
      rcases Finset.mem_insert.mp (hAB hz) with rfl | hz'
      · exact False.elim (fin_last_notMem_map_castSuccEmb E₁ hz)
      · exact hz'
    obtain ⟨E₀, _, rfl⟩ := mem_hatUpEdges_iff.mp hE₁
    have hcard : #((Finset.univ : Finset (Fin m)).image (Fin.natAdd I.1)) = m := by
      rw [Finset.card_image_of_injective _ (Fin.natAdd_injective m I.1),
        Finset.card_univ, Fintype.card_fin]
    have hm_le : m ≤ #((E₀.map (Fin.castAddEmb m)) ∪
        ((Finset.univ : Finset (Fin m)).image (Fin.natAdd I.1))) :=
      hcard.symm.trans_le <| Finset.card_le_card
        (s := (Finset.univ : Finset (Fin m)).image (Fin.natAdd I.1)) Finset.subset_union_right
    have hle := Finset.card_le_card hsub
    rw [Finset.card_map, Finset.card_map, hX₂] at hle
    omega
  · exact False.elim (fin_last_notMem_map_castSuccEmb E₂ (hAB (Finset.mem_insert_self _ _)))
  · have hcard₁ : #(insert (Fin.last (I.1 + m)) (X₁.map Fin.castSuccEmb)) = ℓ + 1 := by
      rw [Finset.card_insert_of_notMem (fin_last_notMem_map_castSuccEmb X₁), Finset.card_map, hX₁]
    have hcard₂ : #(insert (Fin.last (I.1 + m)) (X₂.map Fin.castSuccEmb)) = ℓ + 1 := by
      rw [Finset.card_insert_of_notMem (fin_last_notMem_map_castSuccEmb X₂), Finset.card_map, hX₂]
    exact hne (Finset.eq_of_subset_of_card_le hAB (by rw [hcard₁, hcard₂]))

/-- Naive Sperner minimalization does not preserve induced-subhypergraph avoidance: for the
Sperner hypergraph `H = ⟨3, {{0, 1}, {2}}⟩` and `F = ⟨3, {{0, 1}}⟩`, minimalizing
`(hatDownEq 2 H).2` eliminates all added `3`-edges and exposes an induced copy of `F` on
`{0, 1, 3}`. -/
theorem hatDownEq_minimalMembers_counterexample :
    let H : FinHypergraph := ⟨3, {{0, 1}, {2}}⟩
    let F : FinHypergraph := ⟨3, {{0, 1}}⟩
    IsAntichain (· ⊆ ·) (H.2 : Set (Finset (Fin 3))) ∧
      F.1 ≤ H.1 ∧
      #{E ∈ F.2 | #E = 2} < (F.1 - 1).choose (2 - 1) ∧
      ⟨4, (hatDownEq 2 H).2.minimalMembers⟩ ∉ forbidsInducedSub F := by
  let H : FinHypergraph := ⟨3, {{0, 1}, {2}}⟩
  let F : FinHypergraph := ⟨3, {{0, 1}}⟩
  have hAH : IsAntichain (· ⊆ ·) (H.2 : Set (Finset (Fin 3))) := by
    intro A hA B hB hne hsub
    simp only [H, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact hne rfl
    · exact absurd (hsub (by decide : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)))) (by decide)
    · exact absurd (hsub (by decide : (2 : Fin 3) ∈ ({2} : Finset (Fin 3)))) (by decide)
    · exact hne rfl
  have hmin : (hatDownEq 2 H).2.minimalMembers = {{0, 1}, {2}} := by decide
  refine ⟨hAH, le_rfl, by decide, ?_⟩
  rw [mem_forbidsInducedSub_iff, not_not, isInducedSubhypergraphCopy_iff, hmin]
  let V' : Finset (Fin 4) := {0, 1, 3}
  let P := ({{0, 1}, {2}} : Finset (Finset (Fin 4))).toSimpleHypergraph.trace (V' : Set (Fin 4))
  have hVP : V(P) = (V' : Set (Fin 4)) := by
    rw [trace_vertexSet, toSimpleHypergraph_vertexSet, Set.univ_inter]
  let toF : Fin 4 → Fin 3 := fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2
  let ofF : Fin 3 → Fin 4 := fun | 0 => 0 | 1 => 1 | 2 => 3
  have htoF_mem : ∀ y : Fin 3, ofF y ∈ V' := fun y ↦ by fin_cases y <;> decide
  let e : V(P) ≃ V(F.2.toSimpleHypergraph) :=
    { toFun := fun x ↦ ⟨toF x.1, by rw [toSimpleHypergraph_vertexSet]; exact Set.mem_univ _⟩
      invFun := fun y ↦ ⟨ofF y.1, by rw [hVP]; exact Finset.mem_coe.mpr (htoF_mem y.1)⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rw [hVP, Finset.mem_coe] at hx
        fin_cases x <;> simp [V'] at hx <;> rfl
      right_inv := fun ⟨y, _⟩ ↦ by fin_cases y <;> rfl }
  refine ⟨V', ⟨Hypergraph.Iso.ofBijectiveEdges e ?_ ?_⟩⟩
  · intro f hf
    obtain ⟨u, hu, hne, rfl⟩ := mem_trace_edgeSet_iff.mp hf
    obtain ⟨E, hE, rfl⟩ := (toSimpleHypergraph_edgeSet _).subset hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hE
    rcases hE with rfl | rfl
    · have hmap : Hypergraph.mapSet e (({0, 1} : Finset (Fin 4)) ∩ (V' : Set (Fin 4))) =
          (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
        ext y
        rw [Hypergraph.mem_mapSet_iff, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨x, _⟩, hx01, rfl⟩
          simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_insert,
            Finset.mem_singleton] at hx01
          obtain rfl | rfl := hx01.1
          · left; rfl
          · right; rfl
        · rintro (rfl | rfl)
          · exact ⟨⟨0, by simp [hVP, V']⟩, by simp [V'], rfl⟩
          · exact ⟨⟨1, by simp [hVP, V']⟩, by simp [V'], rfl⟩
      rw [hmap, coe_mem_edgeSet_toSimpleHypergraph_iff]
      exact Finset.mem_singleton_self _
    · exfalso
      obtain ⟨z, hz⟩ := hne
      dsimp only [V'] at hz
      fin_cases z <;> revert hz <;> decide
  · intro g hg
    obtain ⟨E, hE, rfl⟩ := (toSimpleHypergraph_edgeSet _).subset hg
    rw [Finset.mem_singleton] at hE; subst hE
    have hmap : Hypergraph.mapSet e.symm (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) =
        (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) ∩ (V' : Set (Fin 4)) := by
      ext x
      rw [Hypergraph.mem_mapSet_iff, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_coe,
        Finset.mem_insert, Finset.mem_singleton]
      have hs0 : ∀ hy, (e.symm ⟨0, hy⟩).1 = 0 := fun _ ↦ rfl
      have hs1 : ∀ hy, (e.symm ⟨1, hy⟩).1 = 1 := fun _ ↦ rfl
      constructor
      · rintro ⟨⟨y, hyF⟩, hy01, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hy01
        obtain rfl | rfl := hy01
        · rw [hs0 hyF]; dsimp only [V']; decide
        · rw [hs1 hyF]; dsimp only [V']; decide
      · rintro ⟨rfl | rfl, _⟩
        · exact ⟨⟨0, by simp [toSimpleHypergraph_vertexSet]⟩, by simp, hs0 _⟩
        · exact ⟨⟨1, by simp [toSimpleHypergraph_vertexSet]⟩, by simp, hs1 _⟩
    rw [hmap]
    exact mem_trace_edgeSet_iff.mpr ⟨(({0, 1} : Finset (Fin 4)) : Set (Fin 4)),
      coe_mem_edgeSet_toSimpleHypergraph_iff.mpr (Finset.mem_insert_self _ _),
      ⟨0, by simp [V']⟩, rfl⟩

end SpernerPreservation

/-! ### `Trans-Enum` Output-Polynomial Reduction Bounds -/

section TransEnumBounds

/-- Exact minimal-transversal count for `hatUp` when `H.2.Nonempty`:
`#(hatUp k H).2.transversalDual = #H.2.transversalDual + k`. -/
theorem card_hatUp_transversalDual_eq_of_nonempty (k : ℕ) {H : FinHypergraph}
    (hH : H.2.Nonempty) :
    #(hatUp k H).2.transversalDual = #H.2.transversalDual + k := by
  rw [transversalDual_hatUp_eq_of_nonempty hH, Finset.card_union_of_disjoint]
  · have h1 : #(H.2.transversalDual.image (Finset.map (Fin.castAddEmb k))) =
        #H.2.transversalDual :=
      Finset.card_image_of_injective _ (Finset.map_injective (Fin.castAddEmb k))
    have h2 : #((Finset.univ : Finset (Fin k)).image
        fun r ↦ ({Fin.natAdd H.1 r} : Finset (Fin (H.1 + k)))) = k := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦
        Fin.natAdd_injective k H.1 (Finset.singleton_injective h)),
        Finset.card_univ, Fintype.card_fin]
    rw [h1, h2]
  · rw [Finset.disjoint_left]
    rintro T hT1 hT2
    obtain ⟨T₀, _, rfl⟩ := Finset.mem_image.mp hT1
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hT2
    have hmem : Fin.natAdd H.1 r ∈ T₀.map (Fin.castAddEmb k) := hr ▸ Finset.mem_singleton_self _
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hmem
    exact fin_castAdd_ne_natAdd i r hi

/-- Unconditional minimal-transversal bound for `hatUp`:
`#(hatUp k H).2.transversalDual ≤ #H.2.transversalDual + k` for all `H : FinHypergraph`. -/
theorem card_hatUp_transversalDual_le (k : ℕ) (H : FinHypergraph) :
    #(hatUp k H).2.transversalDual ≤ #H.2.transversalDual + k := by
  rcases H with ⟨n, E⟩
  rcases E.eq_empty_or_nonempty with rfl | hne
  · rw [transversalDual_hatUp_empty_eq, Finset.transversalDual_empty, Finset.card_singleton]
    exact Nat.le_add_right 1 k
  · exact (card_hatUp_transversalDual_eq_of_nonempty k hne).le

/-- Hyperedge-count bound for `hatDownEq`:
`#(hatDownEq ℓ H).2 ≤ #H.2 + H.1.choose ℓ` (and `≤ #H.2 + (H.1 + 1) ^ ℓ`). -/
theorem card_hatDownEq_snd_le (ℓ : ℕ) (H : FinHypergraph) :
    #(hatDownEq ℓ H).2 ≤ #H.2 + H.1.choose ℓ ∧
      #(hatDownEq ℓ H).2 ≤ #H.2 + (H.1 + 1) ^ ℓ := by
  have h1 : #(hatDownEq ℓ H).2 ≤ #H.2 + H.1.choose ℓ := by
    change #(hatDownEqEdges ℓ H) ≤ #H.2 + H.1.choose ℓ
    rw [hatDownEqEdges_def]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le ?_)
    exact Finset.card_image_le.trans (by rw [Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin])
  have hchoose : H.1.choose ℓ ≤ (H.1 + 1) ^ ℓ := by
    calc
      H.1.choose ℓ ≤ ∑ j ∈ Finset.range (ℓ + 1), H.1.choose j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self ℓ))
      _ ≤ (H.1 + 1) ^ ℓ := by
        simpa [Nat.add_sub_cancel] using sum_choose_lt_le_pow_pred H.1 (ℓ + 1) (Nat.succ_pos ℓ)
  exact ⟨h1, h1.trans (Nat.add_le_add_left hchoose _)⟩

/-- Brute-force complement bound for `hatDownEq`: for `1 ≤ ℓ`, the minimal transversals of
`hatDownEq ℓ H` avoiding `Fin.last H.1` inject into subsets of `Fin H.1` of size `< ℓ`, so their
count is at most `∑ j ∈ Finset.range ℓ, H.1.choose j` and at most `(H.1 + 1) ^ (ℓ - 1)`. -/
theorem card_hatDownEq_large_transversals_le {ℓ : ℕ} (h1 : 1 ≤ ℓ) (H : FinHypergraph) :
    #{T ∈ (hatDownEq ℓ H).2.transversalDual | Fin.last H.1 ∉ T} ≤
        ∑ j ∈ Finset.range ℓ, H.1.choose j ∧
      #{T ∈ (hatDownEq ℓ H).2.transversalDual | Fin.last H.1 ∉ T} ≤ (H.1 + 1) ^ (ℓ - 1) := by
  let S := (hatDownEq ℓ H).2.transversalDual.filter fun T ↦ Fin.last H.1 ∉ T
  let B : Finset (Finset (Fin H.1)) :=
    (Finset.range ℓ).biUnion fun j ↦ (Finset.univ : Finset (Fin H.1)).powersetCard j
  let dropCompl : Finset (Fin (H.1 + 1)) → Finset (Fin H.1) := fun T ↦
    (Finset.univ.filter fun i : Fin H.1 ↦ Fin.castSuccEmb i ∈ T)ᶜ
  have hSB : #S ≤ #B := by
    refine Finset.card_le_card_of_injOn dropCompl ?_ ?_
    · intro T hT
      obtain ⟨hTdual, hnot⟩ := Finset.mem_filter.mp hT
      have hge := le_card_add_of_mem_transversalDual_hatDownEq_of_last_notMem hTdual hnot
      let T₀ : Finset (Fin H.1) := Finset.univ.filter fun i : Fin H.1 ↦ Fin.castSuccEmb i ∈ T
      have hcardT₀ : #T₀ = #T := by
        rw [← eq_map_castSuccEmb_of_last_notMem_aux T hnot, Finset.card_map]
      have hsum : #T₀ + #T₀ᶜ = H.1 := by rw [Finset.card_add_card_compl, Fintype.card_fin]
      exact Finset.mem_biUnion.mpr ⟨#T₀ᶜ, Finset.mem_range.mpr (by omega),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
    · intro T₁ hT₁ T₂ hT₂ hEq
      have hsub : (Finset.univ.filter fun i : Fin H.1 ↦ Fin.castSuccEmb i ∈ T₁) =
          Finset.univ.filter fun i : Fin H.1 ↦ Fin.castSuccEmb i ∈ T₂ :=
        compl_injective hEq
      rw [← eq_map_castSuccEmb_of_last_notMem_aux T₁ (Finset.mem_filter.mp hT₁).2,
        ← eq_map_castSuccEmb_of_last_notMem_aux T₂ (Finset.mem_filter.mp hT₂).2, hsub]
  have hB : #B = ∑ j ∈ Finset.range ℓ, H.1.choose j := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    · intro j₁ _ j₂ _ hne
      exact Finset.disjoint_left.mpr fun X hX₁ hX₂ ↦
        hne ((Finset.mem_powersetCard.mp hX₁).2.symm.trans (Finset.mem_powersetCard.mp hX₂).2)
  have hsum_le : #S ≤ ∑ j ∈ Finset.range ℓ, H.1.choose j := hB ▸ hSB
  exact ⟨hsum_le, hsum_le.trans (sum_choose_lt_le_pow_pred H.1 ℓ h1)⟩

/-- Total minimal-transversal bound for `hatDownEq`: for `1 ≤ ℓ`,
`#(hatDownEq ℓ H).2.transversalDual ≤ #H.2.transversalDual + (H.1 + 1) ^ (ℓ - 1)`. -/
theorem card_hatDownEq_transversalDual_le {ℓ : ℕ} (h1 : 1 ≤ ℓ) (H : FinHypergraph) :
    #(hatDownEq ℓ H).2.transversalDual ≤ #H.2.transversalDual + (H.1 + 1) ^ (ℓ - 1) := by
  rw [transversalDual_hatDownEq_eq ℓ H]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_
    (card_hatDownEq_large_transversals_le h1 H).2)
  exact Finset.card_image_le.trans (Finset.card_filter_le _ _)

/-- Exact `Trans-Enum` recovery from `hatDownEq ℓ (hatUp m H)`: when `H.2.Nonempty` and `1 ≤ m`,
every minimal transversal `T ∈ H.2.transversalDual` with `#T + ℓ < H.1 + m + 1` is recovered via
`insert (Fin.last _) ((T.map castAddEmb).map castSuccEmb)` from those minimal transversals of
`hatDownEq ℓ (hatUp m H)` containing `Fin.last (H.1 + m)` and avoiding all `m` added `hatUp`
vertices, while every `T ∈ H.2.transversalDual` with `H.1 + m + 1 ≤ #T + ℓ` has complement of
cardinality `< ℓ`. -/
theorem transversalDual_hatDownEq_hatUp_small_eq {ℓ m : ℕ} {H : FinHypergraph}
    (hH : H.2.Nonempty) (hm : 1 ≤ m) :
    (H.2.transversalDual.filter fun T ↦ #T + ℓ < H.1 + m + 1) =
        (((hatDownEq ℓ (hatUp m H)).2.transversalDual.filter fun U ↦
            Fin.last (H.1 + m) ∈ U ∧ ∀ r : Fin m, Fin.castSuccEmb (Fin.natAdd H.1 r) ∉ U).image
          fun U ↦ Finset.univ.filter fun i : Fin H.1 ↦
            Fin.castSuccEmb (Fin.castAddEmb m i) ∈ U) ∧
      (∀ T : Finset (Fin H.1),
        insert (Fin.last (H.1 + m)) ((T.map (Fin.castAddEmb m)).map Fin.castSuccEmb) ∈
            (hatDownEq ℓ (hatUp m H)).2.transversalDual ↔
          T ∈ H.2.transversalDual ∧ #T + ℓ < H.1 + m + 1) ∧
      (∀ T ∈ H.2.transversalDual, H.1 + m + 1 ≤ #T + ℓ → #(Finset.univ \ T) < ℓ) := by
  have hiff : ∀ T : Finset (Fin H.1),
      insert (Fin.last (H.1 + m)) ((T.map (Fin.castAddEmb m)).map Fin.castSuccEmb) ∈
          (hatDownEq ℓ (hatUp m H)).2.transversalDual ↔
        T ∈ H.2.transversalDual ∧ #T + ℓ < H.1 + m + 1 := fun T ↦ by
    rw [insert_last_mem_transversalDual_hatDownEq_iff,
      mem_transversalDual_hatUp_iff_of_nonempty hH, Finset.card_map]
    refine and_congr_left fun _ ↦ ⟨?_, fun hT ↦ Or.inl ⟨T, hT, rfl⟩⟩
    rintro (⟨T₀, hT₀, hEq⟩ | ⟨r, hr⟩)
    · exact (Finset.map_injective (Fin.castAddEmb m) hEq) ▸ hT₀
    · have hmem : Fin.natAdd H.1 r ∈ T.map (Fin.castAddEmb m) := by
        rw [hr]; exact Finset.mem_singleton_self _
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hmem
      exact False.elim (fin_castAdd_ne_natAdd i r hi)
  have hrec : (H.2.transversalDual.filter fun T ↦ #T + ℓ < H.1 + m + 1) =
      (((hatDownEq ℓ (hatUp m H)).2.transversalDual.filter fun U ↦
          Fin.last (H.1 + m) ∈ U ∧ ∀ r : Fin m, Fin.castSuccEmb (Fin.natAdd H.1 r) ∉ U).image
        fun U ↦ Finset.univ.filter fun i : Fin H.1 ↦
          Fin.castSuccEmb (Fin.castAddEmb m i) ∈ U) := by
    ext T
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hT, hlt⟩
      let U := insert (Fin.last (H.1 + m)) ((T.map (Fin.castAddEmb m)).map Fin.castSuccEmb)
      refine ⟨U, Finset.mem_filter.mpr ⟨(hiff T).mpr ⟨hT, hlt⟩, Finset.mem_insert_self _ _,
        fun r hmem ↦ ?_⟩, ?_⟩
      · rcases Finset.mem_insert.mp hmem with hlast | hmap
        · exact fin_castSucc_ne_last (Fin.natAdd H.1 r) hlast
        · obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp hmap
          obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
          exact fin_castAdd_ne_natAdd i r (Fin.castSucc_injective (H.1 + m) hji)
      · ext i
        rw [Finset.mem_filter]
        refine ⟨fun ⟨_, hiU⟩ ↦ ?_, fun hiT ↦ ⟨Finset.mem_univ _,
          Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ (Finset.mem_map_of_mem _ hiT))⟩⟩
        rcases Finset.mem_insert.mp hiU with hlast | hmap
        · exact False.elim (fin_castSucc_ne_last _ hlast)
        · obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp hmap
          exact (Finset.mem_map' (Fin.castAddEmb m)).mp
            (Fin.castSucc_injective (H.1 + m) hji ▸ hj)
    · rintro ⟨U, hU, rfl⟩
      obtain ⟨hUdual, hlast, hno⟩ := Finset.mem_filter.mp hU
      let S : Finset (Fin (H.1 + m)) := Finset.univ.filter fun j ↦ Fin.castSuccEmb j ∈ U
      have hUeq : insert (Fin.last (H.1 + m)) (S.map Fin.castSuccEmb) = U :=
        eq_insert_last_map_castSuccEmb_of_last_mem_aux U hlast
      let T₀ : Finset (Fin H.1) := Finset.univ.filter fun i : Fin H.1 ↦
        Fin.castSuccEmb (Fin.castAddEmb m i) ∈ U
      have hT₀eq : T₀.map (Fin.castAddEmb m) = S := by
        ext j
        refine Fin.addCases (fun i ↦ ?_) (fun r ↦ ?_) j
        · rw [Finset.mem_map]
          refine ⟨fun ⟨i', hi', hEq⟩ ↦ ?_, fun hj ↦ ⟨i, ?_, rfl⟩⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hEq ▸ (Finset.mem_filter.mp hi').2⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
        · have hnot : Fin.natAdd H.1 r ∉ S := fun hr ↦ hno r (Finset.mem_filter.mp hr).2
          simp only [Finset.mem_map, hnot, iff_false, not_exists, not_and]
          exact fun i _ hEq ↦ fin_castAdd_ne_natAdd i r hEq
      have hUeq' : insert (Fin.last (H.1 + m))
          ((T₀.map (Fin.castAddEmb m)).map Fin.castSuccEmb) = U := by
        rw [hT₀eq, hUeq]
      exact (hiff T₀).mp (hUeq'.symm ▸ hUdual)
  refine ⟨hrec, hiff, fun T _ hge ↦ ?_⟩
  have hsum : #T + #(Finset.univ \ T) = H.1 := by
    rw [← Finset.compl_eq_univ_sdiff, Finset.card_add_card_compl, Fintype.card_fin]
  have hlt1 : #(Finset.univ \ T) + 1 < ℓ := by omega
  omega

end TransEnumBounds

end Papers.arxiv_2407_00694
