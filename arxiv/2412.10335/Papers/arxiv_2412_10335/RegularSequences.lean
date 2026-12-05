/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Brennan, Susan Morey, "Regular
   Edges, Matchings and Hilbert Series", arXiv:2412.10335, https://arxiv.org/abs/2412.10335,
   DOI: https://doi.org/10.1007/s10801-025-01495-3. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Regular.RegularSequence
public import Papers.arxiv_2412_10335.AssociatedPrimes
public import Papers.arxiv_2412_10335.Defs
public import Papers.arxiv_2412_10335.WellCovered

/-!
# Matchings and Regular Sequences of Edges

This module formalizes Section `\label{Regular Sequences}` of Brennan and Morey, *Regular Edges,
Matchings and Hilbert Series* (`arXiv:2412.10335`, DOI `10.1007/s10801-025-01495-3`), working
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `LoopGraph.isRegularEdge_contractEdge_iff_not_four_cycle`,
  `LoopGraph.isRegularEdge_contractEdge_iff`,
  `LoopGraph.isRegularEdge_polarizeEdge_iff_not_four_cycle`, and
  `LoopGraph.isRegularEdge_polarizeEdge_iff`: sharp characterizations of when a disjoint regular
  edge `{x₂, y₂}` remains regular in `G.contractEdge x₁ y₁` and `G.polarizeEdge x₁ y₁`.
- `LoopGraph.isRegular_two_edges_of_isRegularEdge_contractEdge`, `LoopGraph.two_edges_of_separable`,
  `LoopGraph.isRegularEdge_polarizeEdge_of_separable`, and
  `LoopGraph.not_isRegularEdge_contractEdge_shared_vertex` (Lemma `\label{two edges}`).
- `remark55Graph` and `remark55Graph_counterexample`: the five-vertex graph with one loop from the
  remark after Lemma `\label{two edges}`, also refuting the printed `→` direction with `∪ G.loops`.
- `isRegular_two_edges_of_not_four_cycle` (Corollary `\label{reg 2}`).
- `LoopGraph.IsPriorSeparableEdgeList`, `LoopGraph.IsSeparableEdgeList`,
  `LoopGraph.IsLeftSeparableEdgeList`, descent lemmas for `contractEdge` and `polarizeEdge`, and
  `LoopGraph.isRegular_edgeSums_of_isPriorSeparableEdgeList`,
  `LoopGraph.isRegular_edgeSums_of_isSeparableEdgeList`, and
  `isRegular_edgeSums_of_isSeparableEdgeList` (Theorem `\label{reg seq}`).
- `LoopGraph.exists_leftSeparable_relabel`, `isIndepSet_fst_of_isLeftSeparableEdgeList`, and
  `isVeryWellCovered_and_minVertexCover_of_perfectMatching_separable` (remarks after Theorem
  `\label{reg seq}`).
-/

public section

namespace Papers.arxiv_2412_10335

open _root_.SimpleGraph MvPolynomial
open scoped Pointwise

/-! ### 1. Local Bridges: Regular Edges, Property P, and Quotient Regular Sequences -/

section LocalBridges

private lemma notMem_loops_of_forall_coordVarIdeal {V k : Type*} [Finite V] [Field k]
    {G : LoopGraph V} {u v : V} (huv : G.Adj u v)
    (hQ : ∀ Q : Set V, MvPolynomial.coordVarIdeal k Q ∈
        associatedPrimes (MvPolynomial V k) (G.EdgeRing k) → ¬ (u ∈ Q ∧ v ∈ Q)) :
    u ∉ G.loops := by
  intro hu
  obtain ⟨S, huS, hSmax⟩ := exists_maximalIndepSet_superset (G := G.base) (T := {u})
    (by simp [_root_.SimpleGraph.IsIndepSet])
  have huS' : u ∈ S := huS rfl
  refine hQ _ (G.coordVarIdeal_mem_associatedPrimes_of_maximalIndepSet k hSmax)
    ⟨Or.inl ⟨huS', hu⟩, ?_⟩
  by_cases heq : u = v
  · exact heq ▸ Or.inl ⟨huS', hu⟩
  · exact Or.inr ⟨u, huS', ((G.adj_iff_base_adj_of_ne heq).mp huv).symm⟩

private lemma isRegularEdge_iff_hasPropertyP_aux {V k : Type*} [Finite V] [Field k]
    (G : LoopGraph V) (x y : V) :
    G.IsRegularEdge k x y ↔ G.HasPropertyP x y := by
  rw [G.isRegularEdge_iff_forall_coordVarIdeal k, G.hasPropertyP_iff]
  constructor
  · rintro ⟨hxy, hQ⟩
    have hx_nl : x ∉ G.loops := notMem_loops_of_forall_coordVarIdeal hxy hQ
    have hy_nl : y ∉ G.loops :=
      notMem_loops_of_forall_coordVarIdeal hxy.symm fun Q hQm ⟨hy, hx⟩ ↦ hQ Q hQm ⟨hx, hy⟩
    refine ⟨hxy, hx_nl, hy_nl, fun a b hax hyb ↦ ?_⟩
    have hax_b : G.base.Adj a x :=
      ((G.adj_iff a x).mp hax).resolve_right (fun h ↦ hx_nl (h.1 ▸ h.2))
    have hyb_b : G.base.Adj y b := ((G.adj_iff y b).mp hyb).resolve_right (fun h ↦ hy_nl h.2)
    have hab_ne : a ≠ b := by
      rintro rfl
      obtain ⟨S, haS, hSmax⟩ := exists_maximalIndepSet_superset (G := G.base) (T := {a})
        (by simp [_root_.SimpleGraph.IsIndepSet])
      exact hQ _ (G.coordVarIdeal_mem_associatedPrimes_of_maximalIndepSet k hSmax)
        ⟨Or.inr ⟨a, haS rfl, hax_b.symm⟩, Or.inr ⟨a, haS rfl, hyb_b⟩⟩
    refine ⟨hab_ne, ?_⟩
    by_contra hnab
    have hnab_b : ¬ G.base.Adj a b := fun h ↦ hnab ((G.adj_iff a b).mpr (Or.inl h))
    have hind : G.base.IsIndepSet ({a, b} : Set V) := by
      intro u hu v hv huv hadj
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact huv rfl
      · exact hnab_b hadj
      · exact hnab_b hadj.symm
      · exact huv rfl
    obtain ⟨S, habS, hSmax⟩ := exists_maximalIndepSet_superset hind
    exact hQ _ (G.coordVarIdeal_mem_associatedPrimes_of_maximalIndepSet k hSmax)
      ⟨Or.inr ⟨a, habS (Or.inl rfl), hax_b.symm⟩, Or.inr ⟨b, habS (Or.inr rfl), hyb_b⟩⟩
  · rintro ⟨hxy, hx_nl, hy_nl, hP⟩
    refine ⟨hxy, fun Q hQ ⟨hxQ, hyQ⟩ ↦ ?_⟩
    obtain ⟨Q', hQeq, S, hSind, hQ', _⟩ := (G.mem_associatedPrimes_edgeRing_iff _).mp hQ
    have hQQ' : Q = Q' := by
      ext v
      rw [← X_mem_coordVarIdeal_iff (R := k), hQeq, X_mem_coordVarIdeal_iff (R := k)]
    subst hQQ'
    rw [hQ'] at hxQ hyQ
    obtain ⟨a, haS, hxa⟩ : ∃ a ∈ S, G.base.Adj x a := hxQ.resolve_left (fun h ↦ hx_nl h.2)
    obtain ⟨b, hbS, hyb⟩ : ∃ b ∈ S, G.base.Adj y b := hyQ.resolve_left (fun h ↦ hy_nl h.2)
    obtain ⟨hne, hab⟩ := hP ((G.adj_iff a x).mpr (Or.inl hxa.symm))
      ((G.adj_iff y b).mpr (Or.inl hyb))
    exact hSind haS hbS hne ((G.adj_iff_base_adj_of_ne hne).mp hab)

private lemma isRegular_congr_algEquiv {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) (rs : List A) :
    RingTheory.Sequence.IsRegular A rs ↔ RingTheory.Sequence.IsRegular B (rs.map e) := by
  refine AddEquiv.isRegular_congr (e := e.toAddEquiv) ?_
  rw [List.forall₂_map_right_iff, List.forall₂_same]
  exact fun r _ x ↦ map_mul e r x

private lemma isRegular_cons_iff_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    {a : A} (e : (A ⧸ Ideal.span {a}) ≃+* B) (rs : List A) :
    RingTheory.Sequence.IsRegular A (a :: rs) ↔
      IsSMulRegular A a ∧
        RingTheory.Sequence.IsRegular B
          (rs.map fun r ↦ e (Ideal.Quotient.mk (Ideal.span {a}) r)) := by
  rw [RingTheory.Sequence.isRegular_cons_iff]
  refine and_congr_right fun _ ↦ ?_
  have ha_eq : (a • (⊤ : Submodule A A)) = Ideal.span {a} := by
    ext x
    simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
      Ideal.mem_span_singleton, smul_eq_mul, dvd_iff_exists_eq_mul_right, eq_comm]
  let φ : QuotSMulTop a A ≃+ B :=
    (Submodule.quotEquivOfEq _ _ ha_eq).toAddEquiv.trans e.toAddEquiv
  refine AddEquiv.isRegular_congr (e := φ) ?_
  rw [List.forall₂_map_right_iff, List.forall₂_same]
  intro r _ x
  induction x using Submodule.Quotient.induction_on with
  | _ y =>
    change e (Ideal.Quotient.mk (Ideal.span {a}) (r * y)) =
      e (Ideal.Quotient.mk (Ideal.span {a}) r) * e (Ideal.Quotient.mk (Ideal.span {a}) y)
    rw [map_mul, map_mul]

private noncomputable def simpleEdgeRingEquiv {V : Type*} (R : Type*) [CommRing R]
    (G : _root_.SimpleGraph V) :
    (LoopGraph.ofSimpleGraph G).EdgeRing R ≃ₐ[R] G.EdgeRing R :=
  Ideal.quotientEquivAlgOfEq R (LoopGraph.edgeIdeal_ofSimpleGraph R G)

private lemma simpleEdgeRingEquiv_var {V R : Type*} [CommRing R]
    (G : _root_.SimpleGraph V) (v : V) :
    simpleEdgeRingEquiv R G ((LoopGraph.ofSimpleGraph G).edgeRingVar R v) =
      G.edgeRingVar R v := by
  rw [simpleEdgeRingEquiv, LoopGraph.edgeRingVar_def, LoopGraph.edgeRingMk_def,
    _root_.SimpleGraph.edgeRingVar_def, _root_.SimpleGraph.edgeRingMk_def]
  exact Ideal.quotientEquivAlgOfEq_mk R (LoopGraph.edgeIdeal_ofSimpleGraph R G) (X v)

private lemma set_four_swap {V : Type*} (a b c d : V) : ({c, d, a, b} : Set V) = {a, b, c, d} := by
  ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma cross_adj_of_induced_four_cycle {V : Type*} {G : LoopGraph V} {x₁ y₁ x₂ y₂ : V}
    (hP1 : G.HasPropertyP x₁ y₁) (hP2 : G.HasPropertyP x₂ y₂)
    (hx₁x₂ : x₁ ≠ x₂) (hx₁y₂ : x₁ ≠ y₂) (hy₁x₂ : y₁ ≠ x₂) (hy₁y₂ : y₁ ≠ y₂) :
    IsInducedFourCycleSet G.base ({x₁, y₁, x₂, y₂} : Set V) ↔
      (G.base.Adj x₂ x₁ ∧ G.base.Adj y₂ y₁) ∨ (G.base.Adj x₂ y₁ ∧ G.base.Adj y₂ x₁) := by
  have hP2_base : Papers.arxiv_2412_10335.HasPropertyP G.base x₂ y₂ :=
    ((G.hasPropertyP_iff_base x₂ y₂).mp hP2).2.2
  rw [← set_four_swap x₁ y₁ x₂ y₂,
    isInducedFourCycleSet_iff_cross_adj_of_hasPropertyP hP2_base hP1.base_adj
      hx₁x₂.symm hy₁x₂.symm hx₁y₂.symm hy₁y₂.symm]

end LocalBridges

/-! ### 2. Two Disjoint Regular Edges (Lemma `\label{two edges}` and Corollary `\label{reg 2}`) -/

section TwoEdges

/-- Sharp induced-4-cycle characterization of when a disjoint regular edge `{x₂, y₂}` remains
regular after contracting a regular edge `{x₁, y₁}`: this holds iff `{x₁, y₁, x₂, y₂}` does not
span an induced 4-cycle in `G.base`. -/
theorem LoopGraph.isRegularEdge_contractEdge_iff_not_four_cycle {V : Type*} (k : Type*)
    [Finite V] [Field k] {G : LoopGraph V} {x₁ y₁ x₂ y₂ : V}
    (h1 : G.IsRegularEdge k x₁ y₁) (h2 : G.IsRegularEdge k x₂ y₂)
    (hx₁x₂ : x₁ ≠ x₂) (hx₁y₂ : x₁ ≠ y₂) (hy₁x₂ : y₁ ≠ x₂) (hy₁y₂ : y₁ ≠ y₂) :
    (G.contractEdge x₁ y₁).IsRegularEdge k ⟨x₂, hy₁x₂.symm⟩ ⟨y₂, hy₁y₂.symm⟩ ↔
      ¬ IsInducedFourCycleSet G.base ({x₁, y₁, x₂, y₂} : Set V) := by
  have hP1 : G.HasPropertyP x₁ y₁ := (isRegularEdge_iff_hasPropertyP_aux G x₁ y₁).mp h1
  have hP2 : G.HasPropertyP x₂ y₂ := (isRegularEdge_iff_hasPropertyP_aux G x₂ y₂).mp h2
  rw [isRegularEdge_iff_hasPropertyP_aux]
  constructor
  · intro hPc hcyc
    rw [cross_adj_of_induced_four_cycle hP1 hP2 hx₁x₂ hx₁y₂ hy₁x₂ hy₁y₂] at hcyc
    have hPc_P := ((G.contractEdge x₁ y₁).hasPropertyP_iff _ _).mp hPc
    rcases hcyc with ⟨h21, hy21⟩ | ⟨h2y1, hy2x1⟩
    · exact (hPc_P.2.2.2
        ((G.contractEdge_adj_iff x₁ y₁ ⟨x₁, hP1.ne⟩ _).mpr
          (Or.inl ((G.adj_iff x₁ x₂).mpr (Or.inl h21.symm))))
        ((G.contractEdge_adj_iff x₁ y₁ _ ⟨x₁, hP1.ne⟩).mpr
          (Or.inr (Or.inl ⟨rfl, (G.adj_iff y₂ y₁).mpr (Or.inl hy21)⟩)))).1 rfl
    · exact (hPc_P.2.2.2
        ((G.contractEdge_adj_iff x₁ y₁ ⟨x₁, hP1.ne⟩ _).mpr
          (Or.inr (Or.inr (Or.inl ⟨rfl, (G.adj_iff x₂ y₁).mpr (Or.inl h2y1)⟩))))
        ((G.contractEdge_adj_iff x₁ y₁ _ ⟨x₁, hP1.ne⟩).mpr
          (Or.inl ((G.adj_iff y₂ x₁).mpr (Or.inl hy2x1))))).1 rfl
  · intro hnot4
    exact hP2.contractEdge hx₁x₂.symm hy₁x₂.symm hx₁y₂.symm hy₁y₂.symm
      (by rwa [set_four_swap])

private lemma neighborSet_inter_pair_eq_empty_iff_not_four_cycle {V : Type*} {G : LoopGraph V}
    {x₁ y₁ x₂ y₂ : V} (hP1 : G.HasPropertyP x₁ y₁) (hP2 : G.HasPropertyP x₂ y₂)
    (hx₁x₂ : x₁ ≠ x₂) (hx₁y₂ : x₁ ≠ y₂) (hy₁x₂ : y₁ ≠ x₂) (hy₁y₂ : y₁ ≠ y₂) :
    (G.neighborSet x₂ ∩ {x₁, y₁} = ∅ ∨ G.neighborSet y₂ ∩ {x₁, y₁} = ∅) ↔
      ¬ IsInducedFourCycleSet G.base ({x₁, y₁, x₂, y₂} : Set V) := by
  rw [cross_adj_of_induced_four_cycle hP1 hP2 hx₁x₂ hx₁y₂ hy₁x₂ hy₁y₂]
  constructor
  · rintro (hx2 | hy2) (⟨h21, hy21⟩ | ⟨h2y1, hy2x1⟩)
    · exact Set.eq_empty_iff_forall_notMem.mp hx2 x₁
        ⟨(G.mem_neighborSet).mpr ((G.adj_iff x₁ x₂).mpr (Or.inl h21.symm)), Or.inl rfl⟩
    · exact Set.eq_empty_iff_forall_notMem.mp hx2 y₁
        ⟨(G.mem_neighborSet).mpr ((G.adj_iff y₁ x₂).mpr (Or.inl h2y1.symm)), Or.inr rfl⟩
    · exact Set.eq_empty_iff_forall_notMem.mp hy2 y₁
        ⟨(G.mem_neighborSet).mpr ((G.adj_iff y₁ y₂).mpr (Or.inl hy21.symm)), Or.inr rfl⟩
    · exact Set.eq_empty_iff_forall_notMem.mp hy2 x₁
        ⟨(G.mem_neighborSet).mpr ((G.adj_iff x₁ y₂).mpr (Or.inl hy2x1.symm)), Or.inl rfl⟩
  · intro hnot
    by_contra hboth; push Not at hboth
    obtain ⟨u, hu_adj, hu_mem⟩ := hboth.1
    obtain ⟨v, hv_adj, hv_mem⟩ := hboth.2
    have hu_adj' : G.Adj u x₂ := (G.mem_neighborSet).mp hu_adj
    have hv_adj' : G.Adj v y₂ := (G.mem_neighborSet).mp hv_adj
    have huv_ne : u ≠ v := (((G.hasPropertyP_iff x₂ y₂).mp hP2).2.2.2 hu_adj' hv_adj'.symm).1
    rcases hu_mem with rfl | rfl <;> rcases hv_mem with rfl | rfl
    · exact huv_ne rfl
    · exact hnot (Or.inl ⟨((G.adj_iff_base_adj_of_ne hx₁x₂).mp hu_adj').symm,
        ((G.adj_iff_base_adj_of_ne hy₁y₂).mp hv_adj').symm⟩)
    · exact hnot (Or.inr ⟨((G.adj_iff_base_adj_of_ne hy₁x₂).mp hu_adj').symm,
        ((G.adj_iff_base_adj_of_ne hx₁y₂).mp hv_adj').symm⟩)
    · exact huv_ne rfl

/-- Sharp neighborhood characterization for Lemma `\label{two edges}`: for disjoint regular edges
`{x₁, y₁}` and `{x₂, y₂}` of a graph `G` potentially with loops, `{x₂, y₂}` is a regular edge of
`G.contractEdge x₁ y₁` iff at least one of `x₂, y₂` has no neighbor in `{x₁, y₁}`. -/
theorem LoopGraph.isRegularEdge_contractEdge_iff {V : Type*} (k : Type*)
    [Finite V] [Field k] {G : LoopGraph V} {x₁ y₁ x₂ y₂ : V}
    (h1 : G.IsRegularEdge k x₁ y₁) (h2 : G.IsRegularEdge k x₂ y₂)
    (hx₁x₂ : x₁ ≠ x₂) (hx₁y₂ : x₁ ≠ y₂) (hy₁x₂ : y₁ ≠ x₂) (hy₁y₂ : y₁ ≠ y₂) :
    (G.contractEdge x₁ y₁).IsRegularEdge k ⟨x₂, hy₁x₂.symm⟩ ⟨y₂, hy₁y₂.symm⟩ ↔
      G.neighborSet x₂ ∩ {x₁, y₁} = ∅ ∨ G.neighborSet y₂ ∩ {x₁, y₁} = ∅ := by
  have hP1 := (isRegularEdge_iff_hasPropertyP_aux G x₁ y₁).mp h1
  have hP2 := (isRegularEdge_iff_hasPropertyP_aux G x₂ y₂).mp h2
  rw [G.isRegularEdge_contractEdge_iff_not_four_cycle k h1 h2 hx₁x₂ hx₁y₂ hy₁x₂ hy₁y₂,
    neighborSet_inter_pair_eq_empty_iff_not_four_cycle hP1 hP2 hx₁x₂ hx₁y₂ hy₁x₂ hy₁y₂]

/-- Sharp induced-4-cycle characterization for partial polarization: `{x₂, y₂}` is a regular edge
of `G.polarizeEdge x₁ y₁` iff `{x₁, y₁, x₂, y₂}` does not span an induced 4-cycle in `G.base`. -/
theorem LoopGraph.isRegularEdge_polarizeEdge_iff_not_four_cycle {V : Type*} (k : Type*)
    [Finite V] [Field k] {G : LoopGraph V} {x₁ y₁ x₂ y₂ : V}
    (h1 : G.IsRegularEdge k x₁ y₁) (h2 : G.IsRegularEdge k x₂ y₂)
    (hx₁x₂ : x₁ ≠ x₂) (hx₁y₂ : x₁ ≠ y₂) (hy₁x₂ : y₁ ≠ x₂) (hy₁y₂ : y₁ ≠ y₂) :
    (G.polarizeEdge x₁ y₁).IsRegularEdge k x₂ y₂ ↔
      ¬ IsInducedFourCycleSet G.base ({x₁, y₁, x₂, y₂} : Set V) := by
  have hP1 : G.HasPropertyP x₁ y₁ := (isRegularEdge_iff_hasPropertyP_aux G x₁ y₁).mp h1
  have hP2 : G.HasPropertyP x₂ y₂ := (isRegularEdge_iff_hasPropertyP_aux G x₂ y₂).mp h2
  rw [isRegularEdge_iff_hasPropertyP_aux]
  constructor
  · intro hPp hcyc
    rw [cross_adj_of_induced_four_cycle hP1 hP2 hx₁x₂ hx₁y₂ hy₁x₂ hy₁y₂] at hcyc
    have hPp_P := ((G.polarizeEdge x₁ y₁).hasPropertyP_iff x₂ y₂).mp hPp
    rcases hcyc with ⟨h21, hy21⟩ | ⟨h2y1, hy2x1⟩
    · exact (hPp_P.2.2.2
        (((G.polarizeEdge x₁ y₁).adj_iff x₁ x₂).mpr (Or.inl
          ((G.polarizeEdge_base_adj_iff x₁ y₁ x₁ x₂).mpr
            ⟨hx₁x₂, Or.inl ⟨hP1.ne, hy₁x₂.symm, Or.inl h21.symm⟩⟩)))
        (((G.polarizeEdge x₁ y₁).adj_iff y₂ x₁).mpr (Or.inl
          ((G.polarizeEdge_base_adj_iff x₁ y₁ y₂ x₁).mpr
            ⟨hx₁y₂.symm, Or.inl ⟨hy₁y₂.symm, hP1.ne, Or.inr (Or.inr ⟨rfl, hy21⟩)⟩⟩)))).1 rfl
    · exact (hPp_P.2.2.2
        (((G.polarizeEdge x₁ y₁).adj_iff x₁ x₂).mpr (Or.inl
          ((G.polarizeEdge_base_adj_iff x₁ y₁ x₁ x₂).mpr
            ⟨hx₁x₂, Or.inl ⟨hP1.ne, hy₁x₂.symm, Or.inr (Or.inl ⟨rfl, h2y1⟩)⟩⟩)))
        (((G.polarizeEdge x₁ y₁).adj_iff y₂ x₁).mpr (Or.inl
          ((G.polarizeEdge_base_adj_iff x₁ y₁ y₂ x₁).mpr
            ⟨hx₁y₂.symm, Or.inl ⟨hy₁y₂.symm, hP1.ne, Or.inl hy2x1⟩⟩)))).1 rfl
  · intro hnot4
    exact hP2.polarizeEdge hx₁x₂.symm hy₁x₂.symm hx₁y₂.symm hy₁y₂.symm
      (by rwa [set_four_swap])

/-- Sharp neighborhood characterization for partial polarization: `{x₂, y₂}` is a regular edge of
`G.polarizeEdge x₁ y₁` iff at least one of `x₂, y₂` has no neighbor in `{x₁, y₁}`. -/
theorem LoopGraph.isRegularEdge_polarizeEdge_iff {V : Type*} (k : Type*)
    [Finite V] [Field k] {G : LoopGraph V} {x₁ y₁ x₂ y₂ : V}
    (h1 : G.IsRegularEdge k x₁ y₁) (h2 : G.IsRegularEdge k x₂ y₂)
    (hx₁x₂ : x₁ ≠ x₂) (hx₁y₂ : x₁ ≠ y₂) (hy₁x₂ : y₁ ≠ x₂) (hy₁y₂ : y₁ ≠ y₂) :
    (G.polarizeEdge x₁ y₁).IsRegularEdge k x₂ y₂ ↔
      G.neighborSet x₂ ∩ {x₁, y₁} = ∅ ∨ G.neighborSet y₂ ∩ {x₁, y₁} = ∅ := by
  have hP1 := (isRegularEdge_iff_hasPropertyP_aux G x₁ y₁).mp h1
  have hP2 := (isRegularEdge_iff_hasPropertyP_aux G x₂ y₂).mp h2
  rw [G.isRegularEdge_polarizeEdge_iff_not_four_cycle k h1 h2 hx₁x₂ hx₁y₂ hy₁x₂ hy₁y₂,
    neighborSet_inter_pair_eq_empty_iff_not_four_cycle hP1 hP2 hx₁x₂ hx₁y₂ hy₁x₂ hy₁y₂]

/-- If `{x₁, y₁}` is a regular edge of `G` and `{x₂, y₂}` is a regular edge of
`G.contractEdge x₁ y₁`, then `[x₁ + y₁, x₂ + y₂]` is a regular sequence on `G.EdgeRing k`. -/
theorem LoopGraph.isRegular_two_edges_of_isRegularEdge_contractEdge {V : Type*} (k : Type*)
    [Finite V] [Field k] {G : LoopGraph V} {x₁ y₁ x₂ y₂ : V}
    (h1 : G.IsRegularEdge k x₁ y₁) (hy₁x₂ : y₁ ≠ x₂) (hy₁y₂ : y₁ ≠ y₂)
    (h2 : (G.contractEdge x₁ y₁).IsRegularEdge k ⟨x₂, hy₁x₂.symm⟩ ⟨y₂, hy₁y₂.symm⟩) :
    RingTheory.Sequence.IsRegular (G.EdgeRing k)
      [G.edgeRingVar k x₁ + G.edgeRingVar k y₁,
        G.edgeRingVar k x₂ + G.edgeRingVar k y₂] := by
  have hP1 := (isRegularEdge_iff_hasPropertyP_aux G x₁ y₁).mp h1
  have hadj1 : G.Adj x₁ y₁ := ((G.hasPropertyP_iff x₁ y₁).mp hP1).1
  have hP2 := (isRegularEdge_iff_hasPropertyP_aux (G.contractEdge x₁ y₁)
    ⟨x₂, hy₁x₂.symm⟩ ⟨y₂, hy₁y₂.symm⟩).mp h2
  have hadj2 : (G.contractEdge x₁ y₁).Adj ⟨x₂, hy₁x₂.symm⟩ ⟨y₂, hy₁y₂.symm⟩ :=
    (((G.contractEdge x₁ y₁).hasPropertyP_iff _ _).mp hP2).1
  let e₁ := (G.quotientContractEdgeEquiv k hP1.ne hadj1).toRingEquiv
  rw [isRegular_cons_iff_of_ringEquiv e₁]
  refine ⟨(G.isRegularEdge_iff_isSMulRegular_add k hadj1).mp h1, ?_⟩
  have hmap : e₁ (Ideal.Quotient.mk (Ideal.span {G.edgeRingVar k x₁ + G.edgeRingVar k y₁})
        (G.edgeRingVar k x₂ + G.edgeRingVar k y₂)) =
      (G.contractEdge x₁ y₁).edgeRingVar k ⟨x₂, hy₁x₂.symm⟩ +
        (G.contractEdge x₁ y₁).edgeRingVar k ⟨y₂, hy₁y₂.symm⟩ := by
    rw [map_add, map_add]
    exact congrArg₂ (· + ·)
      (G.quotientContractEdgeEquiv_mk_var_of_ne k hP1.ne hadj1 hy₁x₂.symm)
      (G.quotientContractEdgeEquiv_mk_var_of_ne k hP1.ne hadj1 hy₁y₂.symm)
  simp only [List.map_cons, List.map_nil, hmap]
  let H := G.contractEdge x₁ y₁
  rw [isRegular_cons_iff_of_ringEquiv (H.quotientContractEdgeEquiv k hP2.ne hadj2).toRingEquiv]
  exact ⟨(H.isRegularEdge_iff_isSMulRegular_add k hadj2).mp h2,
    RingTheory.Sequence.IsRegular.nil _ _⟩

private lemma pair_disjoint_of_separable {V : Type*} {G : LoopGraph V} {x₁ y₁ x₂ y₂ : V}
    (hsep : (G.neighborSet x₂ ∩ {x₁, y₁} ≠ ∅ → G.neighborSet y₂ ∩ ({x₁, y₁} ∪ G.loops) = ∅) ∧
      (G.neighborSet y₂ ∩ {x₁, y₁} ≠ ∅ → G.neighborSet x₂ ∩ ({x₁, y₁} ∪ G.loops) = ∅)) :
    G.neighborSet x₂ ∩ {x₁, y₁} = ∅ ∨ G.neighborSet y₂ ∩ {x₁, y₁} = ∅ := by
  by_cases hx2 : G.neighborSet x₂ ∩ {x₁, y₁} = ∅
  · exact Or.inl hx2
  · exact Or.inr (Set.eq_empty_of_subset (Set.inter_subset_inter_right _ Set.subset_union_left)
      (hsep.1 hx2))

/-- Sufficient direction of Lemma `\label{two edges}`: under the paper's neighborhood conditions
with `∪ G.loops`, `{x₂, y₂}` is a regular edge of `G.contractEdge x₁ y₁` and `[x₁ + y₁, x₂ + y₂]`
is a regular sequence on `G.EdgeRing k`. -/
theorem LoopGraph.two_edges_of_separable {V : Type*} (k : Type*) [Finite V] [Field k]
    {G : LoopGraph V} {x₁ y₁ x₂ y₂ : V}
    (h1 : G.IsRegularEdge k x₁ y₁) (h2 : G.IsRegularEdge k x₂ y₂)
    (hx₁x₂ : x₁ ≠ x₂) (hx₁y₂ : x₁ ≠ y₂) (hy₁x₂ : y₁ ≠ x₂) (hy₁y₂ : y₁ ≠ y₂)
    (hsep : (G.neighborSet x₂ ∩ {x₁, y₁} ≠ ∅ → G.neighborSet y₂ ∩ ({x₁, y₁} ∪ G.loops) = ∅) ∧
      (G.neighborSet y₂ ∩ {x₁, y₁} ≠ ∅ → G.neighborSet x₂ ∩ ({x₁, y₁} ∪ G.loops) = ∅)) :
    (G.contractEdge x₁ y₁).IsRegularEdge k ⟨x₂, hy₁x₂.symm⟩ ⟨y₂, hy₁y₂.symm⟩ ∧
      RingTheory.Sequence.IsRegular (G.EdgeRing k)
        [G.edgeRingVar k x₁ + G.edgeRingVar k y₁,
          G.edgeRingVar k x₂ + G.edgeRingVar k y₂] := by
  have hreg2 := (G.isRegularEdge_contractEdge_iff k h1 h2 hx₁x₂ hx₁y₂ hy₁x₂ hy₁y₂).mpr
    (pair_disjoint_of_separable hsep)
  exact ⟨hreg2, G.isRegular_two_edges_of_isRegularEdge_contractEdge k h1 hy₁x₂ hy₁y₂ hreg2⟩

/-- First statement of the remark following Lemma `\label{two edges}`: under the same hypotheses,
`{x₂, y₂}` is also a regular edge of `G.polarizeEdge x₁ y₁`. -/
theorem LoopGraph.isRegularEdge_polarizeEdge_of_separable {V : Type*} (k : Type*)
    [Finite V] [Field k] {G : LoopGraph V} {x₁ y₁ x₂ y₂ : V}
    (h1 : G.IsRegularEdge k x₁ y₁) (h2 : G.IsRegularEdge k x₂ y₂)
    (hx₁x₂ : x₁ ≠ x₂) (hx₁y₂ : x₁ ≠ y₂) (hy₁x₂ : y₁ ≠ x₂) (hy₁y₂ : y₁ ≠ y₂)
    (hsep : (G.neighborSet x₂ ∩ {x₁, y₁} ≠ ∅ → G.neighborSet y₂ ∩ ({x₁, y₁} ∪ G.loops) = ∅) ∧
      (G.neighborSet y₂ ∩ {x₁, y₁} ≠ ∅ → G.neighborSet x₂ ∩ ({x₁, y₁} ∪ G.loops) = ∅)) :
    (G.polarizeEdge x₁ y₁).IsRegularEdge k x₂ y₂ :=
  (G.isRegularEdge_polarizeEdge_iff k h1 h2 hx₁x₂ hx₁y₂ hy₁x₂ hy₁y₂).mpr
    (pair_disjoint_of_separable hsep)

/-- Note following Lemma `\label{two edges}`: if two distinct edges `{x₁, y₁}` and `{x₁, y₂}` share
a vertex `x₁`, then `{x₁, y₂}` is never regular in `G.contractEdge x₁ y₁`, because contraction
creates a loop at `x₁`. -/
theorem LoopGraph.not_isRegularEdge_contractEdge_shared_vertex {V : Type*} (k : Type*)
    [Finite V] [Field k] {G : LoopGraph V} {x₁ y₁ y₂ : V}
    (hxy₁ : x₁ ≠ y₁) (hadj₁ : G.Adj x₁ y₁) (hy₁y₂ : y₁ ≠ y₂) :
    ¬ (G.contractEdge x₁ y₁).IsRegularEdge k ⟨x₁, hxy₁⟩ ⟨y₂, hy₁y₂.symm⟩ := by
  rw [isRegularEdge_iff_hasPropertyP_aux, LoopGraph.hasPropertyP_iff]
  rintro ⟨_, hnl, _⟩
  exact hnl (G.mem_contractEdge_loops_self hxy₁ hadj₁)

/-- The five-vertex graph with one loop from the remark following Lemma `\label{two edges}`, on
vertices `0 = x₁`, `1 = y₁`, `2 = x₂`, `3 = y₂`, `4 = a`, with non-loop edges
`0-1, 0-2, 2-3, 3-4, 4-0` and a single loop at `4`. -/
def remark55Graph : LoopGraph (Fin 5) where
  base :=
    { Adj := fun u v ↦
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
        (u = 4 ∧ v = 0) ∨ (u = 0 ∧ v = 4)
      symm := ⟨fun _ _ h ↦ by tauto⟩
      loopless := ⟨fun v h ↦ by fin_cases v <;> simp at h⟩ }
  loops := {(4 : Fin 5)}

/-- Adjacency in the underlying simple graph of `remark55Graph`. -/
@[simp]
theorem remark55Graph_base_adj (u v : Fin 5) :
    remark55Graph.base.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
      (u = 4 ∧ v = 0) ∨ (u = 0 ∧ v = 4) := by
  rfl

/-- Loop membership in `remark55Graph`. -/
@[simp]
theorem mem_remark55Graph_loops (v : Fin 5) : v ∈ remark55Graph.loops ↔ v = 4 := by
  rfl

/-- Concrete verification of the remark following Lemma `\label{two edges}` and counterexample to
the printed forward implication of Lemma `\label{two edges}`: on `remark55Graph`, `{0, 1}` and
`{2, 3}` are disjoint regular edges, `{2, 3}` remains regular in both
`remark55Graph.polarizeEdge 0 1` and `remark55Graph.contractEdge 0 1`, and `[x₀ + x₁, x₂ + x₃]` is
a regular sequence on `remark55Graph.EdgeRing k`, yet `0 ∈ N(2) ∩ {0, 1}` and
`4 ∈ N(3) ∩ ({0, 1} ∪ loops)`. -/
theorem remark55Graph_counterexample (k : Type*) [Field k] :
    remark55Graph.IsRegularEdge k 0 1 ∧
    remark55Graph.IsRegularEdge k 2 3 ∧
    (remark55Graph.polarizeEdge 0 1).IsRegularEdge k 2 3 ∧
    (remark55Graph.contractEdge 0 1).IsRegularEdge k ⟨2, by decide⟩ ⟨3, by decide⟩ ∧
    RingTheory.Sequence.IsRegular (remark55Graph.EdgeRing k)
      [remark55Graph.edgeRingVar k 0 + remark55Graph.edgeRingVar k 1,
        remark55Graph.edgeRingVar k 2 + remark55Graph.edgeRingVar k 3] ∧
    (0 : Fin 5) ∈ remark55Graph.neighborSet 2 ∩ {0, 1} ∧
    (4 : Fin 5) ∈ remark55Graph.neighborSet 3 ∩ ({0, 1} ∪ remark55Graph.loops) := by
  have hreg01 : remark55Graph.IsRegularEdge k 0 1 := by
    rw [isRegularEdge_iff_hasPropertyP_aux, LoopGraph.hasPropertyP_iff_base, hasPropertyP_iff]
    exact ⟨by simp, by simp, by simp, fun a b ha hb ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
  have hreg23 : remark55Graph.IsRegularEdge k 2 3 := by
    rw [isRegularEdge_iff_hasPropertyP_aux, LoopGraph.hasPropertyP_iff_base, hasPropertyP_iff]
    exact ⟨by simp, by simp, by simp, fun a b ha hb ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
  have hdisj : remark55Graph.neighborSet 3 ∩ {0, 1} = ∅ := by
    ext v
    simp only [Set.mem_inter_iff, LoopGraph.mem_neighborSet, LoopGraph.adj_iff,
      remark55Graph_base_adj, mem_remark55Graph_loops, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false]
    fin_cases v <;> decide
  have hreg_pol : (remark55Graph.polarizeEdge 0 1).IsRegularEdge k 2 3 :=
    (remark55Graph.isRegularEdge_polarizeEdge_iff k hreg01 hreg23
      (by decide) (by decide) (by decide) (by decide)).mpr (Or.inr hdisj)
  have hreg_con : (remark55Graph.contractEdge 0 1).IsRegularEdge k ⟨2, by decide⟩ ⟨3, by decide⟩ :=
    (remark55Graph.isRegularEdge_contractEdge_iff k hreg01 hreg23
      (by decide) (by decide) (by decide) (by decide)).mpr (Or.inr hdisj)
  exact ⟨hreg01, hreg23, hreg_pol, hreg_con,
    remark55Graph.isRegular_two_edges_of_isRegularEdge_contractEdge k
      hreg01 (by decide) (by decide) hreg_con,
    ⟨(remark55Graph.mem_neighborSet).mpr ((remark55Graph.adj_iff 0 2).mpr (Or.inl (by simp))),
      Or.inl rfl⟩,
    ⟨(remark55Graph.mem_neighborSet).mpr ((remark55Graph.adj_iff 4 3).mpr (Or.inl (by simp))),
      Or.inr rfl⟩⟩

/-- Corollary `\label{reg 2}`: for a simple graph `G` and two disjoint regular edges `{x, y}` and
`{u, w}` whose four vertices do not span an induced 4-cycle, `[x + y, u + w]` is a regular
sequence on `G.EdgeRing k`. -/
theorem isRegular_two_edges_of_not_four_cycle {V : Type*} (k : Type*) [Finite V] [Field k]
    {G : _root_.SimpleGraph V} {x y u w : V}
    (h1 : IsRegularEdge k G x y) (h2 : IsRegularEdge k G u w)
    (hxu : x ≠ u) (hxw : x ≠ w) (hyu : y ≠ u) (hyw : y ≠ w)
    (hnot4 : ¬ IsInducedFourCycleSet G ({x, y, u, w} : Set V)) :
    RingTheory.Sequence.IsRegular (G.EdgeRing k)
      [G.edgeRingVar k x + G.edgeRingVar k y, G.edgeRingVar k u + G.edgeRingVar k w] := by
  have h1' := (loopGraph_isRegularEdge_ofSimpleGraph_iff k G x y).mpr h1
  have h2' := (loopGraph_isRegularEdge_ofSimpleGraph_iff k G u w).mpr h2
  have hc := ((LoopGraph.ofSimpleGraph G).isRegularEdge_contractEdge_iff_not_four_cycle k
    h1' h2' hxu hxw hyu hyw).mpr (by simpa [LoopGraph.base_ofSimpleGraph] using hnot4)
  have hseq := (LoopGraph.ofSimpleGraph G).isRegular_two_edges_of_isRegularEdge_contractEdge k
    h1' hyu hyw hc
  simpa only [List.map_cons, List.map_nil, map_add, simpleEdgeRingEquiv_var] using
    (isRegular_congr_algEquiv (simpleEdgeRingEquiv k G) _).mp hseq

end TwoEdges

/-! ### 3. Separable Edge Lists, Descent, and Theorem `\label{reg seq}` -/

section RegularSequenceTheorem

/-- Sharper loop-free separability condition for a list of edges `es`: for every `i` with `0 < i.1`,
at least one endpoint of `es[i]` has no neighbor in `G` among the endpoints of preceding edges
`es[0], ..., es[i - 1]`. -/
def LoopGraph.IsPriorSeparableEdgeList {V : Type*} (G : LoopGraph V) (es : List (V × V)) : Prop :=
  ∀ (i : Fin es.length), 0 < i.1 →
    (G.neighborSet es[i].1 ∩
        (⋃ (j : Fin es.length) (_ : j.1 < i.1), ({es[j].1, es[j].2} : Set V)) = ∅) ∨
    (G.neighborSet es[i].2 ∩
        (⋃ (j : Fin es.length) (_ : j.1 < i.1), ({es[j].1, es[j].2} : Set V)) = ∅)

/-- Definitional unfolding of `LoopGraph.IsPriorSeparableEdgeList`. -/
theorem LoopGraph.isPriorSeparableEdgeList_def {V : Type*} (G : LoopGraph V) (es : List (V × V)) :
    G.IsPriorSeparableEdgeList es =
      (∀ (i : Fin es.length), 0 < i.1 →
        (G.neighborSet es[i].1 ∩
            (⋃ (j : Fin es.length) (_ : j.1 < i.1), ({es[j].1, es[j].2} : Set V)) = ∅) ∨
        (G.neighborSet es[i].2 ∩
            (⋃ (j : Fin es.length) (_ : j.1 < i.1), ({es[j].1, es[j].2} : Set V)) = ∅)) := by
  rfl

/-- Characterization of `LoopGraph.IsPriorSeparableEdgeList`. -/
theorem LoopGraph.isPriorSeparableEdgeList_iff {V : Type*} (G : LoopGraph V) (es : List (V × V)) :
    G.IsPriorSeparableEdgeList es ↔
      ∀ (i : Fin es.length), 0 < i.1 →
        (G.neighborSet es[i].1 ∩
            (⋃ (j : Fin es.length) (_ : j.1 < i.1), ({es[j].1, es[j].2} : Set V)) = ∅) ∨
        (G.neighborSet es[i].2 ∩
            (⋃ (j : Fin es.length) (_ : j.1 < i.1), ({es[j].1, es[j].2} : Set V)) = ∅) := by
  rfl

/-- The separability condition of Theorem `\label{reg seq}` for a list of edges `es`: for every
`i` with `0 < i.1`, at least one endpoint of `es[i]` has no neighbor in `G` among the endpoints of
preceding edges `es[0], ..., es[i - 1]` or the looped vertices `G.loops`. -/
def LoopGraph.IsSeparableEdgeList {V : Type*} (G : LoopGraph V) (es : List (V × V)) : Prop :=
  ∀ (i : Fin es.length), 0 < i.1 →
    (G.neighborSet es[i].1 ∩
        ((⋃ (j : Fin es.length) (_ : j.1 < i.1), ({es[j].1, es[j].2} : Set V)) ∪ G.loops) = ∅) ∨
    (G.neighborSet es[i].2 ∩
        ((⋃ (j : Fin es.length) (_ : j.1 < i.1), ({es[j].1, es[j].2} : Set V)) ∪ G.loops) = ∅)

/-- Definitional unfolding of `LoopGraph.IsSeparableEdgeList`. -/
theorem LoopGraph.isSeparableEdgeList_def {V : Type*} (G : LoopGraph V) (es : List (V × V)) :
    G.IsSeparableEdgeList es =
      (∀ (i : Fin es.length), 0 < i.1 →
        (G.neighborSet es[i].1 ∩
            ((⋃ (j : Fin es.length) (_ : j.1 < i.1),
              ({es[j].1, es[j].2} : Set V)) ∪ G.loops) = ∅) ∨
        (G.neighborSet es[i].2 ∩
            ((⋃ (j : Fin es.length) (_ : j.1 < i.1),
              ({es[j].1, es[j].2} : Set V)) ∪ G.loops) = ∅)) := by
  rfl

/-- Characterization of `LoopGraph.IsSeparableEdgeList`. -/
theorem LoopGraph.isSeparableEdgeList_iff {V : Type*} (G : LoopGraph V) (es : List (V × V)) :
    G.IsSeparableEdgeList es ↔
      ∀ (i : Fin es.length), 0 < i.1 →
        (G.neighborSet es[i].1 ∩
            ((⋃ (j : Fin es.length) (_ : j.1 < i.1),
              ({es[j].1, es[j].2} : Set V)) ∪ G.loops) = ∅) ∨
        (G.neighborSet es[i].2 ∩
            ((⋃ (j : Fin es.length) (_ : j.1 < i.1),
              ({es[j].1, es[j].2} : Set V)) ∪ G.loops) = ∅) := by
  rfl

/-- Left-oriented separability condition for a list of edges `es`: for every `i` with `0 < i.1`,
the first endpoint `es[i].1` has no neighbor in `G` among the endpoints of preceding edges
`es[0], ..., es[i - 1]` or the looped vertices `G.loops`. -/
def LoopGraph.IsLeftSeparableEdgeList {V : Type*} (G : LoopGraph V) (es : List (V × V)) : Prop :=
  ∀ (i : Fin es.length), 0 < i.1 →
    G.neighborSet es[i].1 ∩
      ((⋃ (j : Fin es.length) (_ : j.1 < i.1), ({es[j].1, es[j].2} : Set V)) ∪ G.loops) = ∅

/-- Definitional unfolding of `LoopGraph.IsLeftSeparableEdgeList`. -/
theorem LoopGraph.isLeftSeparableEdgeList_def {V : Type*} (G : LoopGraph V) (es : List (V × V)) :
    G.IsLeftSeparableEdgeList es =
      (∀ (i : Fin es.length), 0 < i.1 →
        G.neighborSet es[i].1 ∩
          ((⋃ (j : Fin es.length) (_ : j.1 < i.1),
            ({es[j].1, es[j].2} : Set V)) ∪ G.loops) = ∅) := by
  rfl

/-- Characterization of `LoopGraph.IsLeftSeparableEdgeList`. -/
theorem LoopGraph.isLeftSeparableEdgeList_iff {V : Type*} (G : LoopGraph V) (es : List (V × V)) :
    G.IsLeftSeparableEdgeList es ↔
      ∀ (i : Fin es.length), 0 < i.1 →
        G.neighborSet es[i].1 ∩
          ((⋃ (j : Fin es.length) (_ : j.1 < i.1),
            ({es[j].1, es[j].2} : Set V)) ∪ G.loops) = ∅ := by
  rfl

/-- `IsSeparableEdgeList` implies `IsPriorSeparableEdgeList`. -/
theorem LoopGraph.IsSeparableEdgeList.isPriorSeparableEdgeList {V : Type*} {G : LoopGraph V}
    {es : List (V × V)} (h : G.IsSeparableEdgeList es) :
    G.IsPriorSeparableEdgeList es := fun i hi ↦
  (h i hi).imp
    (Set.eq_empty_of_subset (Set.inter_subset_inter_right _ Set.subset_union_left))
    (Set.eq_empty_of_subset (Set.inter_subset_inter_right _ Set.subset_union_left))

/-- `IsLeftSeparableEdgeList` implies `IsSeparableEdgeList`. -/
theorem LoopGraph.IsLeftSeparableEdgeList.isSeparableEdgeList {V : Type*} {G : LoopGraph V}
    {es : List (V × V)} (h : G.IsLeftSeparableEdgeList es) :
    G.IsSeparableEdgeList es :=
  fun i hi ↦ Or.inl (h i hi)

/-- For a loop-free graph, `IsSeparableEdgeList` coincides with `IsPriorSeparableEdgeList`. -/
@[simp]
theorem LoopGraph.isSeparableEdgeList_ofSimpleGraph_iff {V : Type*} (G : _root_.SimpleGraph V)
    (es : List (V × V)) :
    (LoopGraph.ofSimpleGraph G).IsSeparableEdgeList es ↔
      (LoopGraph.ofSimpleGraph G).IsPriorSeparableEdgeList es := by
  simp only [LoopGraph.isSeparableEdgeList_iff, LoopGraph.isPriorSeparableEdgeList_iff,
    LoopGraph.loops_ofSimpleGraph, Set.union_empty]

private lemma adj_of_contractEdge_adj {V : Type*} {G : LoopGraph V} {x y : V}
    {u w : {v : V // v ≠ y}} (hux : u.1 ≠ x) (hwu : (G.contractEdge x y).Adj w u) :
    G.Adj w.1 u.1 ∨ (w.1 = x ∧ G.Adj y u.1) := by
  rcases (G.contractEdge_adj_iff x y w u).mp hwu with h | ⟨hu, _⟩ | ⟨hw, huy⟩ | ⟨_, hu, _⟩
  · exact Or.inl h
  · exact absurd hu hux
  · exact Or.inr ⟨hw, huy.symm⟩
  · exact absurd hu hux

private lemma adj_of_polarizeEdge_adj {V : Type*} {G : LoopGraph V} {x y u w : V}
    (hux : u ≠ x) (huy : u ≠ y) (hwu : (G.polarizeEdge x y).Adj w u) :
    G.Adj w u ∨ (w = x ∧ G.Adj y u) := by
  by_cases hwu_eq : w = u
  · subst hwu_eq
    exact Or.inl ((G.adj_self_iff w).mpr
      ((G.mem_polarizeEdge_loops_iff x y w).mp (((G.polarizeEdge x y).adj_self_iff w).mp hwu)).1)
  · have hbase := ((G.polarizeEdge x y).adj_iff_base_adj_of_ne hwu_eq).mp hwu
    rw [G.polarizeEdge_base_adj_iff] at hbase
    rcases hbase.2 with ⟨_, _, h1 | ⟨rfl, h2⟩ | ⟨h3, _⟩⟩ | ⟨_, h4⟩ | ⟨_, h5⟩
    · exact Or.inl ((G.adj_iff w u).mpr (Or.inl h1))
    · exact Or.inr ⟨rfl, (G.adj_iff y u).mpr (Or.inl h2.symm)⟩
    · exact absurd h3 hux
    · exact absurd h4 huy
    · exact absurd h5 hux

/-- Lift the tail `rest` of a disjoint edge list `(x, y) :: rest` into `{v : V // v ≠ y}`. -/
def LoopGraph.liftTailContract {V : Type*} {y : V} (rest : List (V × V))
    (hy : ∀ e ∈ rest, y ≠ e.1 ∧ y ≠ e.2) :
    List ({v : V // v ≠ y} × {v : V // v ≠ y}) :=
  rest.attach.map fun ⟨e, he⟩ ↦ (⟨e.1, (hy e he).1.symm⟩, ⟨e.2, (hy e he).2.symm⟩)

/-- Definitional unfolding of `LoopGraph.liftTailContract`. -/
theorem LoopGraph.liftTailContract_def {V : Type*} {y : V} (rest : List (V × V))
    (hy : ∀ e ∈ rest, y ≠ e.1 ∧ y ≠ e.2) :
    LoopGraph.liftTailContract rest hy =
      rest.attach.map fun ⟨e, he⟩ ↦ (⟨e.1, (hy e he).1.symm⟩, ⟨e.2, (hy e he).2.symm⟩) := by
  rfl

/-- Length of `LoopGraph.liftTailContract`. -/
@[simp]
theorem LoopGraph.liftTailContract_length {V : Type*} {y : V} (rest : List (V × V))
    (hy : ∀ e ∈ rest, y ≠ e.1 ∧ y ≠ e.2) :
    (LoopGraph.liftTailContract rest hy).length = rest.length := by
  simp [LoopGraph.liftTailContract]

/-- First coordinate of an indexed element of `LoopGraph.liftTailContract`. -/
theorem LoopGraph.liftTailContract_getElem_fst {V : Type*} {y : V} (rest : List (V × V))
    (hy : ∀ e ∈ rest, y ≠ e.1 ∧ y ≠ e.2) (i : ℕ)
    (hi : i < (LoopGraph.liftTailContract rest hy).length) :
    ((LoopGraph.liftTailContract rest hy)[i]).1.1 =
      (rest[i]'(by simpa [LoopGraph.liftTailContract_length] using hi)).1 := by
  simp [LoopGraph.liftTailContract]

/-- Second coordinate of an indexed element of `LoopGraph.liftTailContract`. -/
theorem LoopGraph.liftTailContract_getElem_snd {V : Type*} {y : V} (rest : List (V × V))
    (hy : ∀ e ∈ rest, y ≠ e.1 ∧ y ≠ e.2) (i : ℕ)
    (hi : i < (LoopGraph.liftTailContract rest hy).length) :
    ((LoopGraph.liftTailContract rest hy)[i]).2.1 =
      (rest[i]'(by simpa [LoopGraph.liftTailContract_length] using hi)).2 := by
  simp [LoopGraph.liftTailContract]

/-- Disjoint edge lists descend to `LoopGraph.liftTailContract` in `G.contractEdge x y`. -/
theorem LoopGraph.isDisjointEdgeList_liftTailContract {V : Type*} {G : LoopGraph V}
    {x y : V} {rest : List (V × V)} (hes : G.IsDisjointEdgeList ((x, y) :: rest)) :
    let hy := ((G.isDisjointEdgeList_cons_iff x y rest).mp hes).2.2.2.1
    (G.contractEdge x y).IsDisjointEdgeList (LoopGraph.liftTailContract rest hy) := by
  dsimp only
  obtain ⟨_, _, _, hy, hrest⟩ := (G.isDisjointEdgeList_cons_iff x y rest).mp hes
  obtain ⟨hrest_adj, hrest_nodup⟩ := (G.isDisjointEdgeList_iff rest).mp hrest
  rw [LoopGraph.isDisjointEdgeList_iff]
  refine ⟨?_, ?_⟩
  · intro e' he'
    rw [LoopGraph.liftTailContract_def, List.mem_map] at he'
    obtain ⟨⟨e, he⟩, _, rfl⟩ := he'
    exact (G.contractEdge_adj_iff x y _ _).mpr (Or.inl (hrest_adj e he))
  · have hmap : ((LoopGraph.liftTailContract rest hy).flatMap fun e' ↦ [e'.1, e'.2]).map
        Subtype.val = rest.flatMap fun e ↦ [e.1, e.2] := by
      rw [List.map_flatMap, LoopGraph.liftTailContract_def, List.flatMap_map]
      change (rest.attach.flatMap fun e ↦ [e.1.1, e.1.2]) = rest.flatMap fun e ↦ [e.1, e.2]
      have hval : rest.attach.map Subtype.val = rest := by
        simpa using (List.attach_map_val (l := rest) (f := id))
      simpa only [List.flatMap_map, Function.comp_def] using
        congrArg (List.flatMap fun e : V × V ↦ [e.1, e.2]) hval
    exact List.Nodup.of_map Subtype.val (hmap.symm ▸ hrest_nodup)

private lemma prior_separable_head_disjoint {V : Type*} {G : LoopGraph V} {x y : V}
    {rest : List (V × V)} (hsep : G.IsPriorSeparableEdgeList ((x, y) :: rest))
    {i : ℕ} (hi : i < rest.length) :
    G.neighborSet rest[i].1 ∩ {x, y} = ∅ ∨ G.neighborSet rest[i].2 ∩ {x, y} = ∅ := by
  have hsub : ({x, y} : Set V) ⊆
      ⋃ (j : Fin ((x, y) :: rest).length) (_ : j.1 < i + 1),
        ({((x, y) :: rest)[j].1, ((x, y) :: rest)[j].2} : Set V) :=
    fun _ hv ↦ Set.mem_iUnion₂.mpr ⟨⟨0, Nat.succ_pos _⟩, Nat.succ_pos i, hv⟩
  exact (hsep ⟨i + 1, Nat.succ_lt_succ hi⟩ (Nat.succ_pos i)).imp
    (Set.eq_empty_of_subset (Set.inter_subset_inter_right _ hsub))
    (Set.eq_empty_of_subset (Set.inter_subset_inter_right _ hsub))

/-- Each tail edge `e ∈ rest` of a disjoint prior-separable list `(x, y) :: rest` of regular edges
remains regular in `G.contractEdge x y`. -/
theorem LoopGraph.isRegularEdge_tail_contractEdge {V : Type*} (k : Type*) [Finite V] [Field k]
    {G : LoopGraph V} {x y : V} {rest : List (V × V)}
    (hes : G.IsDisjointEdgeList ((x, y) :: rest))
    (hreg : ∀ e ∈ (x, y) :: rest, G.IsRegularEdge k e.1 e.2)
    (hsep : G.IsPriorSeparableEdgeList ((x, y) :: rest))
    {e : V × V} (he : e ∈ rest) (he1 : e.1 ≠ y) (he2 : e.2 ≠ y) :
    (G.contractEdge x y).IsRegularEdge k ⟨e.1, he1⟩ ⟨e.2, he2⟩ := by
  obtain ⟨_, _, hx, hy, _⟩ := (G.isDisjointEdgeList_cons_iff x y rest).mp hes
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  exact (G.isRegularEdge_contractEdge_iff k (hreg (x, y) List.mem_cons_self)
    (hreg rest[i] (List.mem_cons_of_mem _ (List.getElem_mem hi)))
    (hx _ (List.getElem_mem hi)).1 (hx _ (List.getElem_mem hi)).2
    (hy _ (List.getElem_mem hi)).1 (hy _ (List.getElem_mem hi)).2).mpr
    (prior_separable_head_disjoint hsep hi)

private lemma contractEdge_neighborSet_inter_empty {V : Type*} {G : LoopGraph V}
    {x y : V} {rest : List (V × V)} (hy : ∀ e ∈ rest, y ≠ e.1 ∧ y ≠ e.2)
    {i : Fin (LoopGraph.liftTailContract rest hy).length} {u : {v : V // v ≠ y}}
    {LG : Set V} {LH : Set {v : V // v ≠ y}}
    (hux : u.1 ≠ x) (hL : ∀ w ∈ LH, w.1 ∈ LG ∨ w.1 = x)
    (hGempty : G.neighborSet u.1 ∩
      ((⋃ (j : Fin ((x, y) :: rest).length) (_ : j.1 < i.1 + 1),
        ({((x, y) :: rest)[j].1, ((x, y) :: rest)[j].2} : Set V)) ∪ LG) = ∅) :
    (G.contractEdge x y).neighborSet u ∩
      ((⋃ (j : Fin (LoopGraph.liftTailContract rest hy).length) (_ : j.1 < i.1),
        ({(LoopGraph.liftTailContract rest hy)[j].1,
          (LoopGraph.liftTailContract rest hy)[j].2} : Set {v : V // v ≠ y})) ∪ LH) = ∅ := by
  ext w
  simp only [Set.mem_inter_iff, LoopGraph.mem_neighborSet, Set.mem_union, Set.mem_iUnion,
    Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hwu hw_rhs
  rcases adj_of_contractEdge_adj hux hwu with hGadj | ⟨_, hGy⟩
  · rcases hw_rhs with ⟨j, hji, hwmem⟩ | hwL
    · have hj_r : j.1 < rest.length := by simpa [LoopGraph.liftTailContract_length] using j.2
      refine Set.eq_empty_iff_forall_notMem.mp hGempty w.1
        ⟨(G.mem_neighborSet).mpr hGadj, Or.inl (Set.mem_iUnion₂.mpr
          ⟨⟨j.1 + 1, Nat.succ_lt_succ hj_r⟩, Nat.succ_lt_succ hji, ?_⟩)⟩
      rcases hwmem with rfl | rfl
      · exact Or.inl (LoopGraph.liftTailContract_getElem_fst rest hy j.1 j.2)
      · exact Or.inr (LoopGraph.liftTailContract_getElem_snd rest hy j.1 j.2)
    · rcases hL w hwL with hwl | hwx
      · exact Set.eq_empty_iff_forall_notMem.mp hGempty w.1
          ⟨(G.mem_neighborSet).mpr hGadj, Or.inr hwl⟩
      · exact Set.eq_empty_iff_forall_notMem.mp hGempty x
          ⟨(G.mem_neighborSet).mpr (hwx ▸ hGadj), Or.inl (Set.mem_iUnion₂.mpr
            ⟨⟨0, Nat.succ_pos _⟩, Nat.succ_pos i.1, Or.inl rfl⟩)⟩
  · exact Set.eq_empty_iff_forall_notMem.mp hGempty y
      ⟨(G.mem_neighborSet).mpr hGy,
        Or.inl (Set.mem_iUnion₂.mpr ⟨⟨0, Nat.succ_pos _⟩, Nat.succ_pos i.1, Or.inr rfl⟩)⟩

/-- Prior separability descends to `LoopGraph.liftTailContract` in `G.contractEdge x y`. -/
theorem LoopGraph.isPriorSeparableEdgeList_liftTailContract {V : Type*} {G : LoopGraph V}
    {x y : V} {rest : List (V × V)}
    (hes : G.IsDisjointEdgeList ((x, y) :: rest))
    (hsep : G.IsPriorSeparableEdgeList ((x, y) :: rest)) :
    let hy := ((G.isDisjointEdgeList_cons_iff x y rest).mp hes).2.2.2.1
    (G.contractEdge x y).IsPriorSeparableEdgeList (LoopGraph.liftTailContract rest hy) := by
  dsimp only
  obtain ⟨_, _, hx, hy, _⟩ := (G.isDisjointEdgeList_cons_iff x y rest).mp hes
  intro i _
  have hi_r : i.1 < rest.length := by simpa [LoopGraph.liftTailContract_length] using i.2
  rcases hsep ⟨i.1 + 1, Nat.succ_lt_succ hi_r⟩ (Nat.succ_pos i.1) with hs1 | hs2
  · left
    have hfst : ((LoopGraph.liftTailContract rest hy)[i]).1.1 = (rest[i.1]'hi_r).1 :=
      LoopGraph.liftTailContract_getElem_fst rest hy i.1 i.2
    have hs1' : G.neighborSet (rest[i.1]'hi_r).1 ∩
        (⋃ (j : Fin ((x, y) :: rest).length) (_ : j.1 < i.1 + 1),
          ({((x, y) :: rest)[j].1, ((x, y) :: rest)[j].2} : Set V)) = ∅ := hs1
    simpa only [Set.union_empty] using contractEdge_neighborSet_inter_empty (LG := ∅) (LH := ∅)
      hy (i := i) (u := (LoopGraph.liftTailContract rest hy)[i].1)
      (by rw [hfst]; exact (hx _ (List.getElem_mem hi_r)).1.symm)
      (fun _ hw ↦ False.elim hw) (by rw [hfst, Set.union_empty]; exact hs1')
  · right
    have hsnd : ((LoopGraph.liftTailContract rest hy)[i]).2.1 = (rest[i.1]'hi_r).2 :=
      LoopGraph.liftTailContract_getElem_snd rest hy i.1 i.2
    have hs2' : G.neighborSet (rest[i.1]'hi_r).2 ∩
        (⋃ (j : Fin ((x, y) :: rest).length) (_ : j.1 < i.1 + 1),
          ({((x, y) :: rest)[j].1, ((x, y) :: rest)[j].2} : Set V)) = ∅ := hs2
    simpa only [Set.union_empty] using contractEdge_neighborSet_inter_empty (LG := ∅) (LH := ∅)
      hy (i := i) (u := (LoopGraph.liftTailContract rest hy)[i].2)
      (by rw [hsnd]; exact (hx _ (List.getElem_mem hi_r)).2.symm)
      (fun _ hw ↦ False.elim hw) (by rw [hsnd, Set.union_empty]; exact hs2')

/-- Full separability (with `∪ loops`) descends to `LoopGraph.liftTailContract` in
`G.contractEdge x y`. -/
theorem LoopGraph.isSeparableEdgeList_liftTailContract {V : Type*} {G : LoopGraph V}
    {x y : V} {rest : List (V × V)}
    (hes : G.IsDisjointEdgeList ((x, y) :: rest))
    (hsep : G.IsSeparableEdgeList ((x, y) :: rest)) :
    let hy := ((G.isDisjointEdgeList_cons_iff x y rest).mp hes).2.2.2.1
    (G.contractEdge x y).IsSeparableEdgeList (LoopGraph.liftTailContract rest hy) := by
  dsimp only
  obtain ⟨_, _, hx, hy, _⟩ := (G.isDisjointEdgeList_cons_iff x y rest).mp hes
  intro i _
  have hi_r : i.1 < rest.length := by simpa [LoopGraph.liftTailContract_length] using i.2
  have hL : ∀ w ∈ (G.contractEdge x y).loops, w.1 ∈ G.loops ∨ w.1 = x :=
    fun w hw ↦ ((G.mem_contractEdge_loops_iff x y w).mp hw).imp id And.left
  rcases hsep ⟨i.1 + 1, Nat.succ_lt_succ hi_r⟩ (Nat.succ_pos i.1) with hs1 | hs2
  · left
    have hfst : ((LoopGraph.liftTailContract rest hy)[i]).1.1 = (rest[i.1]'hi_r).1 :=
      LoopGraph.liftTailContract_getElem_fst rest hy i.1 i.2
    have hs1' : G.neighborSet (rest[i.1]'hi_r).1 ∩
        ((⋃ (j : Fin ((x, y) :: rest).length) (_ : j.1 < i.1 + 1),
          ({((x, y) :: rest)[j].1, ((x, y) :: rest)[j].2} : Set V)) ∪ G.loops) = ∅ := hs1
    exact contractEdge_neighborSet_inter_empty hy (i := i)
      (u := (LoopGraph.liftTailContract rest hy)[i].1)
      (by rw [hfst]; exact (hx _ (List.getElem_mem hi_r)).1.symm) hL (by rw [hfst]; exact hs1')
  · right
    have hsnd : ((LoopGraph.liftTailContract rest hy)[i]).2.1 = (rest[i.1]'hi_r).2 :=
      LoopGraph.liftTailContract_getElem_snd rest hy i.1 i.2
    have hs2' : G.neighborSet (rest[i.1]'hi_r).2 ∩
        ((⋃ (j : Fin ((x, y) :: rest).length) (_ : j.1 < i.1 + 1),
          ({((x, y) :: rest)[j].1, ((x, y) :: rest)[j].2} : Set V)) ∪ G.loops) = ∅ := hs2
    exact contractEdge_neighborSet_inter_empty hy (i := i)
      (u := (LoopGraph.liftTailContract rest hy)[i].2)
      (by rw [hsnd]; exact (hx _ (List.getElem_mem hi_r)).2.symm) hL (by rw [hsnd]; exact hs2')

/-- Disjoint edge lists descend to `rest` in `G.polarizeEdge x y`. -/
theorem LoopGraph.isDisjointEdgeList_tail_polarizeEdge {V : Type*} {G : LoopGraph V}
    {x y : V} {rest : List (V × V)} (hes : G.IsDisjointEdgeList ((x, y) :: rest)) :
    (G.polarizeEdge x y).IsDisjointEdgeList rest := by
  obtain ⟨_, _, _, hy, hrest⟩ := (G.isDisjointEdgeList_cons_iff x y rest).mp hes
  obtain ⟨hrest_adj, hrest_nodup⟩ := (G.isDisjointEdgeList_iff rest).mp hrest
  rw [LoopGraph.isDisjointEdgeList_iff]
  refine ⟨fun e he ↦ ?_, hrest_nodup⟩
  have hne : e.1 ≠ e.2 := hrest.ne he
  exact ((G.polarizeEdge x y).adj_iff e.1 e.2).mpr
    (Or.inl ((G.polarizeEdge_base_adj_iff x y e.1 e.2).mpr ⟨hne, Or.inl
      ⟨(hy e he).1.symm, (hy e he).2.symm, Or.inl ((G.adj_iff_base_adj_of_ne hne).mp
        (hrest_adj e he))⟩⟩))

/-- Each tail edge `e ∈ rest` of a disjoint prior-separable list `(x, y) :: rest` of regular edges
remains regular in `G.polarizeEdge x y`. -/
theorem LoopGraph.isRegularEdge_tail_polarizeEdge {V : Type*} (k : Type*) [Finite V] [Field k]
    {G : LoopGraph V} {x y : V} {rest : List (V × V)}
    (hes : G.IsDisjointEdgeList ((x, y) :: rest))
    (hreg : ∀ e ∈ (x, y) :: rest, G.IsRegularEdge k e.1 e.2)
    (hsep : G.IsPriorSeparableEdgeList ((x, y) :: rest))
    {e : V × V} (he : e ∈ rest) :
    (G.polarizeEdge x y).IsRegularEdge k e.1 e.2 := by
  obtain ⟨_, _, hx, hy, _⟩ := (G.isDisjointEdgeList_cons_iff x y rest).mp hes
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  exact (G.isRegularEdge_polarizeEdge_iff k (hreg (x, y) List.mem_cons_self)
    (hreg rest[i] (List.mem_cons_of_mem _ (List.getElem_mem hi)))
    (hx _ (List.getElem_mem hi)).1 (hx _ (List.getElem_mem hi)).2
    (hy _ (List.getElem_mem hi)).1 (hy _ (List.getElem_mem hi)).2).mpr
    (prior_separable_head_disjoint hsep hi)

private lemma polarizeEdge_neighborSet_inter_empty {V : Type*} {G : LoopGraph V}
    {x y u : V} {rest : List (V × V)} {i : Fin rest.length} {LG LP : Set V}
    (hux : u ≠ x) (huy : u ≠ y) (hL : LP ⊆ LG)
    (hGempty : G.neighborSet u ∩
      ((⋃ (j : Fin ((x, y) :: rest).length) (_ : j.1 < i.1 + 1),
        ({((x, y) :: rest)[j].1, ((x, y) :: rest)[j].2} : Set V)) ∪ LG) = ∅) :
    (G.polarizeEdge x y).neighborSet u ∩
      ((⋃ (j : Fin rest.length) (_ : j.1 < i.1), ({rest[j].1, rest[j].2} : Set V)) ∪ LP) = ∅ := by
  ext w
  simp only [Set.mem_inter_iff, LoopGraph.mem_neighborSet, Set.mem_union, Set.mem_iUnion,
    Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hwu hw_rhs
  rcases adj_of_polarizeEdge_adj hux huy hwu with hGadj | ⟨_, hGy⟩
  · rcases hw_rhs with ⟨j, hji, hwmem⟩ | hwL
    · exact Set.eq_empty_iff_forall_notMem.mp hGempty w
        ⟨(G.mem_neighborSet).mpr hGadj, Or.inl (Set.mem_iUnion₂.mpr
          ⟨⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, Nat.succ_lt_succ hji, hwmem⟩)⟩
    · exact Set.eq_empty_iff_forall_notMem.mp hGempty w
        ⟨(G.mem_neighborSet).mpr hGadj, Or.inr (hL hwL)⟩
  · exact Set.eq_empty_iff_forall_notMem.mp hGempty y
      ⟨(G.mem_neighborSet).mpr hGy,
        Or.inl (Set.mem_iUnion₂.mpr ⟨⟨0, Nat.succ_pos _⟩, Nat.succ_pos i.1, Or.inr rfl⟩)⟩

/-- Prior separability descends to `rest` in `G.polarizeEdge x y`. -/
theorem LoopGraph.isPriorSeparableEdgeList_tail_polarizeEdge {V : Type*} {G : LoopGraph V}
    {x y : V} {rest : List (V × V)}
    (hes : G.IsDisjointEdgeList ((x, y) :: rest))
    (hsep : G.IsPriorSeparableEdgeList ((x, y) :: rest)) :
    (G.polarizeEdge x y).IsPriorSeparableEdgeList rest := by
  obtain ⟨_, _, hx, hy, _⟩ := (G.isDisjointEdgeList_cons_iff x y rest).mp hes
  intro i _
  rcases hsep ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ (Nat.succ_pos i.1) with hs1 | hs2
  · left
    have hs1' : G.neighborSet rest[i].1 ∩
        (⋃ (j : Fin ((x, y) :: rest).length) (_ : j.1 < i.1 + 1),
          ({((x, y) :: rest)[j].1, ((x, y) :: rest)[j].2} : Set V)) = ∅ := hs1
    simpa only [Set.union_empty] using polarizeEdge_neighborSet_inter_empty
      (u := rest[i].1) (LG := ∅) (LP := ∅)
      (hx _ (List.getElem_mem i.2)).1.symm (hy _ (List.getElem_mem i.2)).1.symm Set.Subset.rfl
      (by rw [Set.union_empty]; exact hs1')
  · right
    have hs2' : G.neighborSet rest[i].2 ∩
        (⋃ (j : Fin ((x, y) :: rest).length) (_ : j.1 < i.1 + 1),
          ({((x, y) :: rest)[j].1, ((x, y) :: rest)[j].2} : Set V)) = ∅ := hs2
    simpa only [Set.union_empty] using polarizeEdge_neighborSet_inter_empty
      (u := rest[i].2) (LG := ∅) (LP := ∅)
      (hx _ (List.getElem_mem i.2)).2.symm (hy _ (List.getElem_mem i.2)).2.symm Set.Subset.rfl
      (by rw [Set.union_empty]; exact hs2')

/-- Full separability descends to `rest` in `G.polarizeEdge x y`. -/
theorem LoopGraph.isSeparableEdgeList_tail_polarizeEdge {V : Type*} {G : LoopGraph V}
    {x y : V} {rest : List (V × V)}
    (hes : G.IsDisjointEdgeList ((x, y) :: rest))
    (hsep : G.IsSeparableEdgeList ((x, y) :: rest)) :
    (G.polarizeEdge x y).IsSeparableEdgeList rest := by
  obtain ⟨_, _, hx, hy, _⟩ := (G.isDisjointEdgeList_cons_iff x y rest).mp hes
  have hL : (G.polarizeEdge x y).loops ⊆ G.loops :=
    fun w hw ↦ ((G.mem_polarizeEdge_loops_iff x y w).mp hw).1
  intro i _
  rcases hsep ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ (Nat.succ_pos i.1) with hs1 | hs2
  · exact Or.inl (polarizeEdge_neighborSet_inter_empty
      (hx _ (List.getElem_mem i.2)).1.symm (hy _ (List.getElem_mem i.2)).1.symm hL hs1)
  · exact Or.inr (polarizeEdge_neighborSet_inter_empty
      (hx _ (List.getElem_mem i.2)).2.symm (hy _ (List.getElem_mem i.2)).2.symm hL hs2)

/-- Left-oriented separability descends to `rest` in `G.polarizeEdge x y`. -/
theorem LoopGraph.isLeftSeparableEdgeList_tail_polarizeEdge {V : Type*} {G : LoopGraph V}
    {x y : V} {rest : List (V × V)}
    (hes : G.IsDisjointEdgeList ((x, y) :: rest))
    (hsep : G.IsLeftSeparableEdgeList ((x, y) :: rest)) :
    (G.polarizeEdge x y).IsLeftSeparableEdgeList rest := by
  obtain ⟨_, _, hx, hy, _⟩ := (G.isDisjointEdgeList_cons_iff x y rest).mp hes
  have hL : (G.polarizeEdge x y).loops ⊆ G.loops :=
    fun w hw ↦ ((G.mem_polarizeEdge_loops_iff x y w).mp hw).1
  intro i _
  exact polarizeEdge_neighborSet_inter_empty
    (hx _ (List.getElem_mem i.2)).1.symm (hy _ (List.getElem_mem i.2)).1.symm hL
    (hsep ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ (Nat.succ_pos i.1))

/-- Sharper version of Theorem `\label{reg seq}` (requiring only prior-edge separability, without
`∪ G.loops`): for any disjoint list `es` of regular edges of `G` satisfying
`G.IsPriorSeparableEdgeList es`, the corresponding edge sums form a regular sequence on
`G.EdgeRing k`. -/
theorem LoopGraph.isRegular_edgeSums_of_isPriorSeparableEdgeList.{u, v} {V : Type u} (k : Type v)
    [Finite V] [Field k] (G : LoopGraph V) (es : List (V × V))
    (hes : G.IsDisjointEdgeList es)
    (hreg : ∀ e ∈ es, G.IsRegularEdge k e.1 e.2)
    (hsep : G.IsPriorSeparableEdgeList es) :
    RingTheory.Sequence.IsRegular (G.EdgeRing k)
      (es.map fun e ↦ G.edgeRingVar k e.1 + G.edgeRingVar k e.2) := by
  suffices h : ∀ (n : ℕ) {W : Type u} [Finite W] (H : LoopGraph W) (ls : List (W × W)),
      ls.length = n → H.IsDisjointEdgeList ls →
      (∀ e ∈ ls, H.IsRegularEdge k e.1 e.2) → H.IsPriorSeparableEdgeList ls →
      RingTheory.Sequence.IsRegular (H.EdgeRing k)
        (ls.map fun e ↦ H.edgeRingVar k e.1 + H.edgeRingVar k e.2) from
    h es.length G es rfl hes hreg hsep
  intro n
  induction n with
  | zero =>
    intro W _ H ls hlen _ _ _
    cases ls with
    | nil => exact RingTheory.Sequence.IsRegular.nil _ _
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro W _ H ls hlen hls hreg_ls hsep_ls
    cases ls with
    | nil => simp at hlen
    | cons p rest =>
      rcases p with ⟨x, y⟩
      obtain ⟨hadj, hxy, _, hy, _⟩ := (H.isDisjointEdgeList_cons_iff x y rest).mp hls
      let H' := H.contractEdge x y
      let e := (H.quotientContractEdgeEquiv k hxy hadj).toRingEquiv
      rw [List.map_cons, isRegular_cons_iff_of_ringEquiv e]
      refine ⟨(H.isRegularEdge_iff_isSMulRegular_add k hadj).mp
        (hreg_ls (x, y) List.mem_cons_self), ?_⟩
      let rest' := LoopGraph.liftTailContract rest hy
      have hmap_eq :
          (rest.map fun q ↦ H.edgeRingVar k q.1 + H.edgeRingVar k q.2).map
              (fun r ↦ e (Ideal.Quotient.mk
                (Ideal.span {H.edgeRingVar k x + H.edgeRingVar k y}) r)) =
            rest'.map fun q ↦ H'.edgeRingVar k q.1 + H'.edgeRingVar k q.2 := by
        apply List.ext_getElem
        · simp [rest']
        · intro i h1 h2
          have hi : i < rest.length := by simpa using h1
          simp only [List.getElem_map, map_add, e, AlgEquiv.coe_toRingEquiv]
          rw [H.quotientContractEdgeEquiv_mk_var_of_ne k hxy hadj
              (hy _ (List.getElem_mem hi)).1.symm,
            H.quotientContractEdgeEquiv_mk_var_of_ne k hxy hadj
              (hy _ (List.getElem_mem hi)).2.symm]
          simp [H', rest', LoopGraph.liftTailContract]
      rw [hmap_eq]
      refine ih H' rest' (by simp [rest', Nat.succ.inj hlen])
        (H.isDisjointEdgeList_liftTailContract hls) ?_
        (H.isPriorSeparableEdgeList_liftTailContract hls hsep_ls)
      intro e' he'
      dsimp only [rest'] at he'
      rw [LoopGraph.liftTailContract_def, List.mem_map] at he'
      obtain ⟨⟨q, hq⟩, _, rfl⟩ := he'
      exact H.isRegularEdge_tail_contractEdge k hls hreg_ls hsep_ls hq
        (hy q hq).1.symm (hy q hq).2.symm

/-- Theorem `\label{reg seq}` for graphs potentially with loops: if `es` is a disjoint list of
regular edges of `G` satisfying `G.IsSeparableEdgeList es`, then the corresponding edge sums form
a regular sequence on `G.EdgeRing k`. -/
theorem LoopGraph.isRegular_edgeSums_of_isSeparableEdgeList {V : Type*} (k : Type*)
    [Finite V] [Field k] (G : LoopGraph V) (es : List (V × V))
    (hes : G.IsDisjointEdgeList es)
    (hreg : ∀ e ∈ es, G.IsRegularEdge k e.1 e.2)
    (hsep : G.IsSeparableEdgeList es) :
    RingTheory.Sequence.IsRegular (G.EdgeRing k)
      (es.map fun e ↦ G.edgeRingVar k e.1 + G.edgeRingVar k e.2) :=
  G.isRegular_edgeSums_of_isPriorSeparableEdgeList k es hes hreg hsep.isPriorSeparableEdgeList

/-- Theorem `\label{reg seq}` specialized to simple graphs `G`: if `es` is a disjoint separable
list of regular edges of `G`, then the corresponding edge sums form a regular sequence on
`G.EdgeRing k`. -/
theorem isRegular_edgeSums_of_isSeparableEdgeList {V : Type*} (k : Type*) [Finite V] [Field k]
    (G : _root_.SimpleGraph V) (es : List (V × V))
    (hes : (LoopGraph.ofSimpleGraph G).IsDisjointEdgeList es)
    (hreg : ∀ e ∈ es, IsRegularEdge k G e.1 e.2)
    (hsep : (LoopGraph.ofSimpleGraph G).IsSeparableEdgeList es) :
    RingTheory.Sequence.IsRegular (G.EdgeRing k)
      (es.map fun e ↦ G.edgeRingVar k e.1 + G.edgeRingVar k e.2) := by
  have hseq := (LoopGraph.ofSimpleGraph G).isRegular_edgeSums_of_isSeparableEdgeList k es hes
    (fun e he ↦ (loopGraph_isRegularEdge_ofSimpleGraph_iff k G e.1 e.2).mpr (hreg e he)) hsep
  simpa only [List.map_map, Function.comp_def, map_add, simpleEdgeRingEquiv_var] using
    (isRegular_congr_algEquiv (simpleEdgeRingEquiv k G) _).mp hseq

end RegularSequenceTheorem

/-! ### 4. Endpoint Relabeling and Perfect Matchings of Separable Regular Edges -/

section Remarks

/-- First remark following Theorem `\label{reg seq}`: given a separable edge list `es` of `G`,
swapping the endpoints of selected edges produces a list `es'` of the same unordered edges that
satisfies `G.IsLeftSeparableEdgeList es'`. -/
theorem LoopGraph.exists_leftSeparable_relabel {V : Type*} (G : LoopGraph V) (es : List (V × V))
    (hsep : G.IsSeparableEdgeList es) :
    ∃ es' : List (V × V),
      List.Forall₂ (fun e e' ↦ e' = e ∨ e' = (e.2, e.1)) es es' ∧
        G.IsLeftSeparableEdgeList es' := by
  classical
  let prior : Fin es.length → Set V := fun i ↦
    (⋃ (j : Fin es.length) (_ : j.1 < i.1), ({es[j].1, es[j].2} : Set V)) ∪ G.loops
  let f : Fin es.length → V × V := fun i ↦
    if G.neighborSet es[i].1 ∩ prior i = ∅ then es[i] else (es[i].2, es[i].1)
  let es' : List (V × V) := List.ofFn f
  have hlen : es'.length = es.length := List.length_ofFn
  have hf_pair : ∀ j : Fin es.length, ({(f j).1, (f j).2} : Set V) = {es[j].1, es[j].2} := by
    intro j; dsimp only [f]; split_ifs
    · rfl
    · exact Set.pair_comm _ _
  refine ⟨es', ?_, ?_⟩
  · rw [List.forall₂_iff_get]
    refine ⟨hlen.symm, fun i hi₁ hi₂ ↦ ?_⟩
    simp only [es', List.get_eq_getElem, List.getElem_ofFn, f]
    split_ifs <;> simp
  · intro i hi
    let i₀ : Fin es.length := ⟨i.1, hlen ▸ i.2⟩
    have hprior_eq :
        ((⋃ (j : Fin es'.length) (_ : j.1 < i.1), ({es'[j].1, es'[j].2} : Set V)) ∪ G.loops) =
          prior i₀ := by
      congr 1; ext v; simp only [Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨j, hji, hv⟩ ↦ ⟨⟨j.1, hlen ▸ j.2⟩, hji, by simpa [es', hf_pair] using hv⟩,
        fun ⟨j, hji, hv⟩ ↦ ⟨⟨j.1, hlen.symm ▸ j.2⟩, hji, by simpa [es', hf_pair] using hv⟩⟩
    rw [hprior_eq]
    have heq : es'[i] = f i₀ := by simp [es', i₀]
    rw [heq]; dsimp only [f]
    split_ifs with h1
    · exact h1
    · exact (hsep i₀ hi).resolve_left h1

/-- Swapping endpoints preserves `LoopGraph.IsDisjointEdgeList`. -/
theorem LoopGraph.IsDisjointEdgeList.of_swap {V : Type*} {G : LoopGraph V}
    {es es' : List (V × V)}
    (hes : G.IsDisjointEdgeList es)
    (hswap : List.Forall₂ (fun e e' ↦ e' = e ∨ e' = (e.2, e.1)) es es') :
    G.IsDisjointEdgeList es' := by
  induction hswap with
  | nil => exact G.isDisjointEdgeList_nil
  | @cons a b l₁ l₂ hab hrest ih =>
    rcases a with ⟨x, y⟩
    obtain ⟨hadj, hxy, hx, hy, hl₁⟩ := (G.isDisjointEdgeList_cons_iff x y l₁).mp hes
    have hmem_pair : ∀ e' ∈ l₂, ∃ e ∈ l₁, e' = e ∨ e' = (e.2, e.1) := by
      intro e' he'
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he'
      have hi₁ : i < l₁.length := hrest.length_eq.symm ▸ hi
      have hget := (List.forall₂_iff_get.mp hrest).2 i hi₁ hi
      simp only [List.get_eq_getElem] at hget
      exact ⟨l₁[i], List.getElem_mem hi₁, hget⟩
    have hne_swap : ∀ {z : V}, (∀ e ∈ l₁, z ≠ e.1 ∧ z ≠ e.2) → ∀ e' ∈ l₂, z ≠ e'.1 ∧ z ≠ e'.2 := by
      intro z hz e' he'
      obtain ⟨e, he, h | h⟩ := hmem_pair e' he'
      · rw [h]; exact hz e he
      · rw [h]; exact ⟨(hz e he).2, (hz e he).1⟩
    rcases hab with rfl | rfl
    · exact (G.isDisjointEdgeList_cons_iff x y l₂).mpr
        ⟨hadj, hxy, hne_swap hx, hne_swap hy, ih hl₁⟩
    · exact (G.isDisjointEdgeList_cons_iff y x l₂).mpr
        ⟨hadj.symm, hxy.symm, hne_swap hy, hne_swap hx, ih hl₁⟩

/-- Swapping endpoints preserves regularity of every edge in the list. -/
theorem LoopGraph.isRegularEdge_of_swap {V : Type*} (k : Type*) [CommRing k]
    {G : LoopGraph V} {es es' : List (V × V)}
    (hreg : ∀ e ∈ es, G.IsRegularEdge k e.1 e.2)
    (hswap : List.Forall₂ (fun e e' ↦ e' = e ∨ e' = (e.2, e.1)) es es') :
    ∀ e' ∈ es', G.IsRegularEdge k e'.1 e'.2 := by
  intro e' he'
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he'
  have hi₁ : i < es.length := hswap.length_eq.symm ▸ hi
  have he := hreg es[i] (List.getElem_mem hi₁)
  have hget := (List.forall₂_iff_get.mp hswap).2 i hi₁ hi
  simp only [List.get_eq_getElem] at hget
  rcases hget with h | h
  · simpa [h] using he
  · rw [h]; exact (G.isRegularEdge_comm k _ _).mp he

/-- Swapping endpoints leaves the list of edge sums `e.1 + e.2` unchanged. -/
theorem LoopGraph.edgeSums_map_of_swap {V : Type*} (R : Type*) [CommRing R]
    (G : LoopGraph V) {es es' : List (V × V)}
    (hswap : List.Forall₂ (fun e e' ↦ e' = e ∨ e' = (e.2, e.1)) es es') :
    es'.map (fun e ↦ G.edgeRingVar R e.1 + G.edgeRingVar R e.2) =
      es.map (fun e ↦ G.edgeRingVar R e.1 + G.edgeRingVar R e.2) := by
  induction hswap with
  | nil => rfl
  | @cons a b _ _ hab _ ih =>
    simp only [List.map_cons, ih]
    rcases hab with rfl | rfl
    · rfl
    · rw [add_comm]

/-- For a simple graph `G` and a left-separable list `es` of edges of `G`, the set of left
endpoints `{v | ∃ e ∈ es, v = e.1}` is an independent set of `G`. -/
theorem isIndepSet_fst_of_isLeftSeparableEdgeList {V : Type*} {G : _root_.SimpleGraph V}
    {es : List (V × V)}
    (hleft : (LoopGraph.ofSimpleGraph G).IsLeftSeparableEdgeList es) :
    G.IsIndepSet {v : V | ∃ e ∈ es, v = e.1} := by
  intro u ⟨e₁, he₁, h1⟩ v ⟨e₂, he₂, h2⟩ huv hadj
  subst h1; subst h2
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he₁
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he₂
  have hlt : ∀ {a b : ℕ} (ha : a < es.length) (hb : b < es.length),
      a < b → G.Adj es[a].1 es[b].1 → False := fun {a b} ha hb hab hAB ↦
    Set.eq_empty_iff_forall_notMem.mp (hleft ⟨b, hb⟩ (Nat.zero_lt_of_lt hab)) es[a].1
      ⟨((LoopGraph.ofSimpleGraph G).mem_neighborSet).mpr
        ((LoopGraph.adj_ofSimpleGraph_iff G _ _).mpr hAB),
        Or.inl (Set.mem_iUnion₂.mpr ⟨⟨a, ha⟩, hab, Or.inl rfl⟩)⟩
  rcases lt_or_gt_of_ne (fun h : i = j ↦ huv (by subst h; rfl)) with hij | hji
  · exact hlt hi hj hij hadj
  · exact hlt hj hi hji hadj.symm

private lemma disjointEdgeList_fst_injective {V : Type*} {G : LoopGraph V} {es : List (V × V)}
    (hes : G.IsDisjointEdgeList es) :
    Function.Injective (fun i : Fin es.length ↦ es[i].1) := by
  induction es with
  | nil => intro i; exact i.elim0
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    obtain ⟨_, _, hx, _, hrest⟩ := (G.isDisjointEdgeList_cons_iff x y rest).mp hes
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' => exact absurd hij (hx _ (List.getElem_mem j'.2)).1
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact absurd hij.symm (hx _ (List.getElem_mem i'.2)).1
      | succ j' => exact congrArg Fin.succ (ih hrest hij)

private lemma disjointEdgeList_snd_injective {V : Type*} {G : LoopGraph V} {es : List (V × V)}
    (hes : G.IsDisjointEdgeList es) :
    Function.Injective (fun i : Fin es.length ↦ es[i].2) := by
  induction es with
  | nil => intro i; exact i.elim0
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    obtain ⟨_, _, _, hy, hrest⟩ := (G.isDisjointEdgeList_cons_iff x y rest).mp hes
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' => exact absurd hij (hy _ (List.getElem_mem j'.2)).2
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact absurd hij.symm (hy _ (List.getElem_mem i'.2)).2
      | succ j' => exact congrArg Fin.succ (ih hrest hij)

/-- Second remark following Theorem `\label{reg seq}`: if `es` is a disjoint left-separable list
of regular edges of a finite simple graph `G` covering all of `V` (a perfect matching), then the
set `C = {v | ∃ e ∈ es, v = e.2}` of right endpoints is a minimal vertex cover of `G` with
`C.ncard = es.length`, `Nat.card V = 2 * es.length`, `G.vertexCoverNum = es.length`,
`G.indepNum = es.length`, and `G` is very well-covered. -/
theorem isVeryWellCovered_and_minVertexCover_of_perfectMatching_separable
    {V : Type*} (k : Type*) [Finite V] [Field k] {G : _root_.SimpleGraph V} {es : List (V × V)}
    (hes : (LoopGraph.ofSimpleGraph G).IsDisjointEdgeList es)
    (hreg : ∀ e ∈ es, IsRegularEdge k G e.1 e.2)
    (hcov : ∀ v : V, ∃ e ∈ es, v = e.1 ∨ v = e.2)
    (hleft : (LoopGraph.ofSimpleGraph G).IsLeftSeparableEdgeList es) :
    let C : Set V := {v : V | ∃ e ∈ es, v = e.2}
    G.IsMinimalVertexCover C ∧
      C.ncard = es.length ∧
      Nat.card V = 2 * es.length ∧
      G.vertexCoverNum = (es.length : ℕ∞) ∧
      G.indepNum = es.length ∧
      IsVeryWellCovered G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  dsimp only
  obtain ⟨hes_adj, _⟩ := ((LoopGraph.ofSimpleGraph G).isDisjointEdgeList_iff es).mp hes
  let I : Set V := {v : V | ∃ e ∈ es, v = e.1}
  let C : Set V := {v : V | ∃ e ∈ es, v = e.2}
  have hdisjIC : Disjoint I C := Set.disjoint_left.mpr fun _ ⟨e, he, h⟩ hvC ↦
    hes.fst_notMem_removedVerts he ((LoopGraph.mem_removedVerts_iff es e.1).mpr (h ▸ hvC))
  have hunionIC : I ∪ C = Set.univ := by
    ext v; simp only [Set.mem_union, Set.mem_univ, iff_true, I, C, Set.mem_ofPred_eq]
    exact (hcov v).elim fun e ⟨he, h⟩ ↦ h.imp (fun h1 ↦ ⟨e, he, h1⟩) (fun h2 ↦ ⟨e, he, h2⟩)
  have hCI : C = Iᶜ := by
    ext v
    exact ⟨fun hvC hvI ↦ Set.disjoint_left.mp hdisjIC hvI hvC,
      fun hvI ↦ (hunionIC.symm ▸ Set.mem_univ v).resolve_left hvI⟩
  have hIind : G.IsIndepSet I := isIndepSet_fst_of_isLeftSeparableEdgeList hleft
  have hCcov : G.IsVertexCover C := by
    rw [hCI, _root_.SimpleGraph.isVertexCover_compl]
    exact hIind
  have hCmin : G.IsMinimalVertexCover C :=
    (isMinimalVertexCover_iff_forall_exists_adj_notMem hCcov).mpr fun _ ⟨e, he, h⟩ ↦
      h ▸ ⟨e.1, fun h1 ↦ Set.disjoint_left.mp hdisjIC ⟨e, he, rfl⟩ h1,
        ((LoopGraph.adj_ofSimpleGraph_iff G e.1 e.2).mp (hes_adj e he)).symm⟩
  have hrange_encard : ∀ (proj : V × V → V),
      Function.Injective (fun i : Fin es.length ↦ proj es[i]) →
      ({v : V | ∃ e ∈ es, v = proj e} : Set V).encard = (es.length : ℕ∞) := by
    intro proj hinj
    have hr : ({v : V | ∃ e ∈ es, v = proj e} : Set V) =
        Set.range (fun i : Fin es.length ↦ proj es[i]) := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_range]
      refine ⟨fun ⟨e, he, hv⟩ ↦ ?_, fun ⟨i, hv⟩ ↦ ⟨es[i], List.getElem_mem i.2, hv.symm⟩⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      exact ⟨⟨i, hi⟩, hv.symm⟩
    rw [hr, ← Set.image_univ, hinj.encard_image, Set.encard_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  have hI_encard : I.encard = (es.length : ℕ∞) :=
    hrange_encard Prod.fst (disjointEdgeList_fst_injective hes)
  have hC_encard : C.encard = (es.length : ℕ∞) :=
    hrange_encard Prod.snd (disjointEdgeList_snd_injective hes)
  have hC_ncard : C.ncard = es.length := by rw [← ENat.toNat_natCast es.length, ← hC_encard]; rfl
  have hI_ncard : I.ncard = es.length := by rw [← ENat.toNat_natCast es.length, ← hI_encard]; rfl
  have hV_encard : (Set.univ : Set V).encard = 2 * (es.length : ℕ∞) := by
    rw [← hunionIC, Set.encard_union_eq hdisjIC, hI_encard, hC_encard, two_mul]
  have hV_card : Nat.card V = 2 * es.length := by
    have h1 : (Nat.card V : ℕ∞) = 2 * (es.length : ℕ∞) := by
      rw [← ENat.card_eq_coe_natCard, ← Set.encard_univ, hV_encard]
    exact_mod_cast h1
  let M : G.Subgraph :=
    { verts := Set.univ
      Adj := fun u v ↦ ∃ e ∈ es, (u = e.1 ∧ v = e.2) ∨ (u = e.2 ∧ v = e.1)
      adj_sub := by
        rintro u v ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact (LoopGraph.adj_ofSimpleGraph_iff G e.1 e.2).mp (hes_adj e he)
        · exact ((LoopGraph.adj_ofSimpleGraph_iff G e.1 e.2).mp (hes_adj e he)).symm
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun _ _ ⟨e, he, h⟩ ↦ ⟨e, he, h.elim (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩)
        (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩)⟩⟩ }
  have hMperf : M.IsPerfectMatching := by
    rw [_root_.SimpleGraph.Subgraph.isPerfectMatching_iff]
    intro v
    obtain ⟨e, he, hve | hve⟩ := hcov v
    · refine ⟨e.2, ⟨e, he, Or.inl ⟨hve, rfl⟩⟩, fun w ⟨e', he', hw⟩ ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he'
      rcases hw with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
      · have hij : (⟨i, hi⟩ : Fin es.length) = ⟨j, hj⟩ :=
          disjointEdgeList_fst_injective hes (hve.symm.trans h1)
        have : i = j := congrArg Fin.val hij
        subst this; rfl
      · exact (Set.disjoint_left.mp hdisjIC
          ⟨es[i], List.getElem_mem hi, hve⟩ ⟨es[j], List.getElem_mem hj, h1⟩).elim
    · refine ⟨e.1, ⟨e, he, Or.inr ⟨hve, rfl⟩⟩, fun w ⟨e', he', hw⟩ ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he'
      rcases hw with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
      · exact (Set.disjoint_left.mp hdisjIC
          ⟨es[j], List.getElem_mem hj, h1⟩ ⟨es[i], List.getElem_mem hi, hve⟩).elim
      · have hij : (⟨i, hi⟩ : Fin es.length) = ⟨j, hj⟩ :=
          disjointEdgeList_snd_injective hes (hve.symm.trans h1)
        have : i = j := congrArg Fin.val hij
        subst this; rfl
  have hVWC : IsVeryWellCovered G := MatchingHasPropertyP.isVeryWellCovered <|
    (matchingHasPropertyP_def G M).mpr ⟨hMperf, fun _ _ ⟨e, he, huv⟩ ↦ by
      have hPe : HasPropertyP G e.1 e.2 := (loopGraph_hasPropertyP_ofSimpleGraph_iff G e.1 e.2).mp
        ((isRegularEdge_iff_hasPropertyP_aux (LoopGraph.ofSimpleGraph G) e.1 e.2).mp
          ((loopGraph_isRegularEdge_ofSimpleGraph_iff k G e.1 e.2).mpr (hreg e he)))
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hPe
      · exact hPe.symm⟩
  have hvc : G.vertexCoverNum = (es.length : ℕ∞) := by
    apply le_antisymm (hCcov.vertexCoverNum_le.trans_eq hC_encard)
    obtain ⟨W, hWcard, hWcov⟩ := _root_.SimpleGraph.vertexCoverNum_exists G
    obtain ⟨D, hDW, hDminL⟩ := LoopGraph.exists_subset_isMinimalVertexCover
      ((LoopGraph.isVertexCover_ofSimpleGraph_iff G W).mpr hWcov)
    have h2D : 2 * D.encard = 2 * (es.length : ℕ∞) := by
      rw [((isVeryWellCovered_def G).mp hVWC).2
        ((LoopGraph.isMinimalVertexCover_ofSimpleGraph_iff G D).mp hDminL), hV_encard]
    lift D.encard to ℕ using (Set.Finite.encard_lt_top (Set.toFinite D)).ne with d hd_eq
    have hd : 2 * d = 2 * es.length := by exact_mod_cast h2D
    have hDeq : (d : ℕ∞) = (es.length : ℕ∞) := by exact_mod_cast (by omega : d = es.length)
    rw [← hWcard, ← hDeq, hd_eq]
    exact Set.encard_le_encard hDW
  have hindNum : G.indepNum = es.length := by
    apply le_antisymm
    · obtain ⟨S, hSind, hScard⟩ := G.exists_isNIndepSet_indepNum
      obtain ⟨Smax, hSSmax, hSmax_max⟩ := exists_subset_maximal_isIndepSet hSind
      have h2S : 2 * Smax.encard = 2 * (es.length : ℕ∞) := by
        rw [((isVeryWellCovered_iff_forall_maximal_isIndepSet G).mp hVWC).2 hSmax_max, hV_encard]
      lift Smax.encard to ℕ using (Set.Finite.encard_lt_top (Set.toFinite Smax)).ne with m hm_eq
      have hm : 2 * m = 2 * es.length := by exact_mod_cast h2S
      have hle : (S.card : ℕ∞) ≤ (m : ℕ∞) := by
        rw [← Set.encard_coe_eq_coe_finsetCard, hm_eq]
        exact Set.encard_le_encard hSSmax
      have hle' : S.card ≤ m := by exact_mod_cast hle
      omega
    · have hIcard : I.toFinset.card = es.length := by rw [← Set.ncard_eq_toFinset_card', hI_ncard]
      exact hIcard ▸ (by simpa using hIind : G.IsIndepSet (I.toFinset : Set V)).card_le_indepNum
  exact ⟨hCmin, hC_ncard, hV_card, hvc, hindNum, hVWC⟩

end Remarks

end Papers.arxiv_2412_10335
