module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Vernitski, "Gauss diagrams as cubic
   graphs: The choice of the Hamiltonian cycle matters", arXiv:2407.09144,
   https://arxiv.org/abs/2407.09144. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.KnotTheory.GaussCode.Interlace
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2407_09144.GaussDiagram

/-!
# Interlacement Graphs of Gauss Diagrams and Embedded-Graph Isomorphism

This module develops the interlacement graph of a Gauss diagram on top of the canonical
`TauCeti.BasedOrientedGaussCode.interlaceGraph` carrier from
`PaperLib.KnotTheory.GaussCode.Interlace`, establishes its invariance under dihedral symmetries
and graph isomorphisms, proves connectedness and face-count planarity criteria for single-component
`toOrientedPDCode` curves, and defines embedded-graph isomorphism (`PDCodeMapIso`) to distinguish
realizing planar curves via their interlacement graphs.

## Main declarations

* `interlaceGraph` and `gaussInterlaceGraph`: the interlacement graph of a chord matching and of a
  Gauss diagram `(G, H)`.
* `interlaceGraph_adj_iff`: alternating-endpoint characterization of adjacency in `interlaceGraph`.
* `even_degree_gaussInterlaceGraph`: every vertex in the interlacement graph of a bipartite Gauss
  diagram has even degree.
* `interlaceGraphEquiv_of_dihedralEquiv`: dihedral-equivalent chord matchings have isomorphic
  interlacement graphs.
* `gaussInterlaceGraphEquiv_of_graphIso`: graph isomorphisms carrying one Hamiltonian cycle to
  another induce isomorphisms of interlacement graphs.
* `isConnected_toOrientedPDCode` and `isPlanar_toOrientedPDCode_iff_faceCount`: single-component
  connectedness and Euler face-count criterion for `BasedOrientedGaussCode.toOrientedPDCode`.
* `PDCodeMapIso`: isomorphism of unoriented 4-regular embedded curves (`TauCeti.PDCode`).
* `isDihedralEquiv_of_pdCodeMapIso` and `not_pdCodeMapIso_of_not_interlaceGraphEquiv`: curves
  realizing matchings with non-isomorphic interlacement graphs have non-isomorphic `PDCode`s.

## Source correspondence

* Section 5 (`sec:context`): definition of the interlacement graph of a Gauss diagram.
* Section 3 (`sec:curve`): distinguishing realizing planar curves up to embedded-graph isomorphism.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_09144

open Equiv Equiv.Perm TauCeti

section InterlacementGraph

/-- The **interlacement graph** of a chord matching `M : PerfectMatching (Fin (2 * n))`, defined
via the canonical `BasedOrientedGaussCode.interlaceGraph` on `toBasedOrientedGaussCode M 1`. -/
noncomputable def interlaceGraph {n : ℕ} (M : PerfectMatching (Fin (2 * n))) :
    SimpleGraph (Fin n) :=
  (toBasedOrientedGaussCode M (fun _ ↦ 1)).interlaceGraph

/-- Definitional unfolding of `interlaceGraph`. -/
theorem interlaceGraph_def {n : ℕ} (M : PerfectMatching (Fin (2 * n))) :
    interlaceGraph M = (toBasedOrientedGaussCode M (fun _ ↦ 1)).interlaceGraph := by
  rfl

/-- Two chords `c₁, c₂ : Fin n` are adjacent in `interlaceGraph M` iff their endpoints
`(firstVisit M c₁, secondVisit M c₁)` and `(firstVisit M c₂, secondVisit M c₂)` alternate in
cyclic order around `Fin (2 * n)`. -/
theorem interlaceGraph_adj_iff {n : ℕ} (M : PerfectMatching (Fin (2 * n))) (c₁ c₂ : Fin n) :
    (interlaceGraph M).Adj c₁ c₂ ↔
      (firstVisit M c₁ < firstVisit M c₂ ∧ firstVisit M c₂ < secondVisit M c₁ ∧
        secondVisit M c₁ < secondVisit M c₂) ∨
      (firstVisit M c₂ < firstVisit M c₁ ∧ firstVisit M c₁ < secondVisit M c₂ ∧
        secondVisit M c₂ < secondVisit M c₁) := by
  let D := toBasedOrientedGaussCode M (fun _ ↦ 1)
  have hpart : D.partner = M := toBasedOrientedGaussCode_partner M (fun _ ↦ 1)
  have hv1 : D.visit (firstVisit M c₁) = c₁ := toBasedOrientedGaussCode_visit_firstVisit M _ c₁
  have hv2 : D.visit (firstVisit M c₂) = c₂ := toBasedOrientedGaussCode_visit_firstVisit M _ c₂
  have hvs1 : D.visit (secondVisit M c₁) = c₁ := by
    change D.visit (M.val (firstVisit M c₁)) = c₁
    rw [← hpart]
    rw [D.visit_partner, hpart, hv1]
  have hvs2 : D.visit (secondVisit M c₂) = c₂ := by
    change D.visit (M.val (firstVisit M c₂)) = c₂
    rw [← hpart]
    rw [D.visit_partner, hpart, hv2]
  have heq_of_visit : ∀ (c : Fin n) (x y : Fin (2 * n)),
      x < y → D.visit x = c → D.visit y = c → x = firstVisit M c ∧ y = secondVisit M c := by
    intro c x y hxy hx hy
    have hxy_part : y = M.val x := by
      have h := (D.visit_eq_iff x y).mp (hx.trans hy.symm)
      rw [hpart] at h
      exact h.resolve_left hxy.ne'
    have hmin : firstVisit M c = min x (M.val x) := by
      rw [← hx, toBasedOrientedGaussCode_visit, firstVisit_chordRank]
    have hx_eq : x = firstVisit M c := by
      rw [hmin, ← hxy_part, min_eq_left hxy.le]
    exact ⟨hx_eq, hxy_part.trans (congrArg M.val hx_eq)⟩
  rw [interlaceGraph_def, BasedOrientedGaussCode.interlaceGraph_adj,
    BasedOrientedGaussCode.interlaces_def]
  constructor
  · rintro ⟨i₁, j₁, i₂, j₂, h₁, h₂, h₃, ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩⟩
    · obtain ⟨rfl, rfl⟩ := heq_of_visit c₁ i₁ i₂ (h₁.trans h₂) ha hb
      obtain ⟨rfl, rfl⟩ := heq_of_visit c₂ j₁ j₂ (h₂.trans h₃) hc hd
      exact Or.inl ⟨h₁, h₂, h₃⟩
    · obtain ⟨rfl, rfl⟩ := heq_of_visit c₂ i₁ i₂ (h₁.trans h₂) ha hb
      obtain ⟨rfl, rfl⟩ := heq_of_visit c₁ j₁ j₂ (h₂.trans h₃) hc hd
      exact Or.inr ⟨h₁, h₂, h₃⟩
  · rintro (⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩)
    · exact ⟨firstVisit M c₁, firstVisit M c₂, secondVisit M c₁, secondVisit M c₂,
        h₁, h₂, h₃, Or.inl ⟨hv1, hvs1, hv2, hvs2⟩⟩
    · exact ⟨firstVisit M c₂, firstVisit M c₁, secondVisit M c₂, secondVisit M c₁,
        h₁, h₂, h₃, Or.inr ⟨hv2, hvs2, hv1, hvs1⟩⟩

/-- Two based oriented Gauss codes with the same chord partner matching have isomorphic
interlacement graphs. -/
theorem interlaceGraphEquiv_of_partner_eq {n : ℕ} (D₁ D₂ : BasedOrientedGaussCode n)
    (hpart : D₁.partner = D₂.partner) :
    Nonempty (D₁.interlaceGraph ≃g D₂.interlaceGraph) := by
  have hvisit_iff : ∀ i j, D₁.visit i = D₁.visit j ↔ D₂.visit i = D₂.visit j := by
    intro i j
    rw [D₁.visit_eq_iff, D₂.visit_eq_iff, hpart]
  let σFun : Fin n → Fin n := fun c ↦ D₂.visit (Function.surjInv D₁.visit_surjective c)
  have hσ_visit : ∀ i, σFun (D₁.visit i) = D₂.visit i := fun i ↦
    (hvisit_iff _ _).mp (Function.surjInv_eq D₁.visit_surjective (D₁.visit i))
  have hσ_surj : Function.Surjective σFun := fun c ↦ by
    obtain ⟨i, rfl⟩ := D₂.visit_surjective c
    exact ⟨D₁.visit i, hσ_visit i⟩
  let σ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective σFun ⟨Finite.injective_iff_surjective.2 hσ_surj, hσ_surj⟩
  have hrel_visit : (D₁.relabel σ).visit = D₂.visit := by
    funext i
    rw [BasedOrientedGaussCode.visit_relabel]
    exact hσ_visit i
  have hgraph_eq : (D₁.relabel σ).interlaceGraph = D₂.interlaceGraph := by
    ext c d
    simp only [BasedOrientedGaussCode.interlaceGraph_adj, BasedOrientedGaussCode.interlaces_def,
      hrel_visit]
  exact ⟨(D₁.relabelInterlaceIso σ).trans
    { toEquiv := Equiv.refl _
      map_rel_iff' := fun {a b} ↦ by rw [hgraph_eq]; rfl }⟩

/-- Dihedral-equivalent chord matchings have isomorphic interlacement graphs. -/
theorem interlaceGraphEquiv_of_dihedralEquiv {n : ℕ} {M₁ M₂ : PerfectMatching (Fin (2 * n))}
    (h : IsDihedralEquiv M₁ M₂) :
    Nonempty (interlaceGraph M₁ ≃g interlaceGraph M₂) := by
  rcases h with ⟨rev, k, rfl⟩
  have hrot : ∀ (r : ℕ) (M : PerfectMatching (Fin (2 * n))),
      Nonempty (interlaceGraph M ≃g
        interlaceGraph (PerfectMatching.congr (finRotate (2 * n) ^ r) M)) := by
    intro r
    induction r with
    | zero =>
      intro M
      refine ⟨?_⟩
      convert SimpleGraph.Iso.refl
      simp [Equiv.Perm.one_def]
    | succ r ih =>
      intro M
      obtain ⟨e₁⟩ := ih M
      set N := PerfectMatching.congr (finRotate (2 * n) ^ r) M
      have hmul :
          finRotate (2 * n) ^ (r + 1) = (finRotate (2 * n) ^ r).trans (finRotate (2 * n)) := by
        ext x
        simp [pow_succ']
      rw [hmul, ← PerfectMatching.congr_trans]
      let D := toBasedOrientedGaussCode N (fun _ ↦ 1)
      have hD'_part : ((BasedOrientedGaussCode.rotateBasepoint n).symm D).partner =
          PerfectMatching.congr (finRotate (2 * n)) N := by
        rw [BasedOrientedGaussCode.partner_rotateBasepoint_symm]
        simp [D]
      have hD'_graph : ((BasedOrientedGaussCode.rotateBasepoint n).symm D).interlaceGraph =
          D.interlaceGraph := by
        have h1 := BasedOrientedGaussCode.interlaceGraph_rotateBasepoint
          ((BasedOrientedGaussCode.rotateBasepoint n).symm D)
        rw [Equiv.apply_symm_apply] at h1
        exact h1.symm
      obtain ⟨e₂⟩ := interlaceGraphEquiv_of_partner_eq
        ((BasedOrientedGaussCode.rotateBasepoint n).symm D)
        (toBasedOrientedGaussCode (PerfectMatching.congr (finRotate (2 * n)) N) (fun _ ↦ 1))
        (hD'_part.trans (toBasedOrientedGaussCode_partner _ _).symm)
      rw [hD'_graph] at e₂
      exact ⟨e₁.trans e₂⟩
  obtain ⟨e₁⟩ := hrot k M₁
  cases rev
  · simpa using ⟨e₁⟩
  · rw [← PerfectMatching.congr_trans]
    set N := PerfectMatching.congr (finRotate (2 * n) ^ k) M₁
    let D := toBasedOrientedGaussCode N (fun _ ↦ 1)
    have hrev_part : D.reverse.partner = PerfectMatching.congr Fin.revPerm N := by
      apply Subtype.ext
      apply Equiv.ext
      intro i
      rw [BasedOrientedGaussCode.partner_reverse, PerfectMatching.congr_val_apply]
      simp [D]
    obtain ⟨e₂⟩ := interlaceGraphEquiv_of_partner_eq D.reverse
      (toBasedOrientedGaussCode (PerfectMatching.congr Fin.revPerm N) (fun _ ↦ 1))
      (hrev_part.trans (toBasedOrientedGaussCode_partner _ _).symm)
    rw [BasedOrientedGaussCode.interlaceGraph_reverse] at e₂
    exact ⟨e₁.trans e₂⟩

/-- The **interlacement graph** of a Gauss diagram `(G, H)`. -/
noncomputable def gaussInterlaceGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {v₀ : V} (H : G.Walk v₀ v₀) (hH : H.IsHamiltonianCycle)
    (n : ℕ) (hn : Fintype.card V = 2 * n) : SimpleGraph (Fin n) :=
  interlaceGraph (chordMatching G hreg H hH n hn)

/-- Definitional unfolding of `gaussInterlaceGraph`. -/
theorem gaussInterlaceGraph_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {v₀ : V} (H : G.Walk v₀ v₀) (hH : H.IsHamiltonianCycle)
    (n : ℕ) (hn : Fintype.card V = 2 * n) :
    gaussInterlaceGraph G hreg H hH n hn = interlaceGraph (chordMatching G hreg H hH n hn) := by
  rfl

/-- Every vertex in the interlacement graph of a bipartite Gauss diagram `(G, H)` has even
degree (by `BasedOrientedGaussCode.isEven_iff_forall_even_degree`). -/
theorem even_degree_gaussInterlaceGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hbip : G.IsBipartite) {v₀ : V} (H : G.Walk v₀ v₀) (hH : H.IsHamiltonianCycle)
    (n : ℕ) (hn : Fintype.card V = 2 * n)
    [DecidableRel (gaussInterlaceGraph G hreg H hH n hn).Adj] (c : Fin n) :
    Even ((gaussInterlaceGraph G hreg H hH n hn).degree c) := by
  let D := toBasedOrientedGaussCode (chordMatching G hreg H hH n hn) (fun _ ↦ 1)
  have heven : D.IsEven := by
    rw [BasedOrientedGaussCode.isEven_iff_mod_two_ne]
    intro i
    rw [toBasedOrientedGaussCode_partner]
    exact (chordMatching_bipartite_parity G hreg hbip H hH n hn i).symm
  have hdeg := (BasedOrientedGaussCode.isEven_iff_forall_even_degree D).mp heven c
  have hgraph : gaussInterlaceGraph G hreg H hH n hn = D.interlaceGraph := by
    rw [gaussInterlaceGraph_def, interlaceGraph_def]
  have hdegeq : (gaussInterlaceGraph G hreg H hH n hn).degree c = D.interlaceGraph.degree c := by
    simp only [SimpleGraph.degree, SimpleGraph.neighborFinset]
    congr 1
    ext x
    simp [hgraph]
  rwa [hdegeq]

/-- Transporting a Hamiltonian cycle along a graph isomorphism preserves the induced chord
matching. -/
theorem chordMatching_map {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] (hreg₁ : G₁.IsRegularOfDegree 3)
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj] (hreg₂ : G₂.IsRegularOfDegree 3)
    (φ : G₁ ≃g G₂) {v₀ : V₁} (H₁ : G₁.Walk v₀ v₀) (hH₁ : H₁.IsHamiltonianCycle)
    (hH₂ : (H₁.map φ.toHom).IsHamiltonianCycle)
    (n : ℕ) (hn₁ : Fintype.card V₁ = 2 * n) (hn₂ : Fintype.card V₂ = 2 * n) :
    chordMatching G₂ hreg₂ (H₁.map φ.toHom) hH₂ n hn₂ =
      chordMatching G₁ hreg₁ H₁ hH₁ n hn₁ := by
  have hcyc : ∀ (i : Fin (2 * n)),
      cyclicVertexEquiv (H₁.map φ.toHom) hH₂ (finCongr hn₂.symm i) =
        φ (cyclicVertexEquiv H₁ hH₁ (finCongr hn₁.symm i)) := by
    intro i
    simp [cyclicVertexEquiv_apply, SimpleGraph.Walk.getVert_map]
  apply Subtype.ext
  apply Equiv.ext
  intro i
  set j := (chordMatching G₁ hreg₁ H₁ hH₁ n hn₁).val i
  have hj := (chordMatching_val_eq_iff G₁ hreg₁ H₁ hH₁ n hn₁ i j).mp rfl
  exact (chordMatching_val_eq_iff G₂ hreg₂ (H₁.map φ.toHom) hH₂ n hn₂ i j).mpr
    ⟨by rw [hcyc i, hcyc j, φ.map_rel_iff]; exact hj.1, hj.2.1, hj.2.2⟩

/-- Graph isomorphisms carrying one Hamiltonian cycle to another induce isomorphisms of
interlacement graphs. -/
theorem gaussInterlaceGraphEquiv_of_graphIso {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] (hreg₁ : G₁.IsRegularOfDegree 3)
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj] (hreg₂ : G₂.IsRegularOfDegree 3)
    (φ : G₁ ≃g G₂) {v₀ : V₁} (H₁ : G₁.Walk v₀ v₀) (hH₁ : H₁.IsHamiltonianCycle)
    (hH₂ : (H₁.map φ.toHom).IsHamiltonianCycle)
    (n : ℕ) (hn₁ : Fintype.card V₁ = 2 * n) (hn₂ : Fintype.card V₂ = 2 * n) :
    Nonempty (gaussInterlaceGraph G₁ hreg₁ H₁ hH₁ n hn₁ ≃g
      gaussInterlaceGraph G₂ hreg₂ (H₁.map φ.toHom) hH₂ n hn₂) := by
  rw [gaussInterlaceGraph_def, gaussInterlaceGraph_def,
    chordMatching_map hreg₁ hreg₂ φ H₁ hH₁ hH₂ n hn₁ hn₂]
  exact ⟨SimpleGraph.Iso.refl⟩

end InterlacementGraph

section ConnectedPlanarity

private theorem crossingTurn_eq_crossingRotation_sq {n : ℕ} (P : PDCode n) :
    P.crossingTurn = P.crossingRotation ^ 2 := by
  ext h
  obtain ⟨⟨c, s⟩, rfl⟩ := ((PDCode.crossingSlotEquiv n).trans P.halfEdge).surjective h
  rw [Equiv.trans_apply, sq, Equiv.Perm.mul_apply, PDCode.crossingTurn_crossing,
    PDCode.crossingRotation_crossing, PDCode.crossing_apply, PDCode.crossing_apply,
    PDCode.crossingRotation_crossing, PDCode.crossing_apply,
    PDCode.oppositeCrossingSlot_apply, add_assoc]
  rfl

/-- For `n ≠ 0`, the permutation triple of `D.toOrientedPDCode.toPDCode` is connected (all `4 * n`
half-edges lie in a single monodromy orbit). -/
theorem isConnected_toOrientedPDCode {n : ℕ} (hn : n ≠ 0) (D : BasedOrientedGaussCode n) :
    D.toOrientedPDCode.toPDCode.toPermutationTriple.IsConnected := by
  have hm : NeZero (2 * n) := ⟨by omega⟩
  have h4n : 4 * n ≠ 0 := by omega
  set P := D.toOrientedPDCode.toPDCode
  have hrot_mem : P.crossingRotation ∈ P.toPermutationTriple.monodromyGroup :=
    P.crossingRotation_mem_monodromyGroup
  have hedge_mem : P.edgePair.val ∈ P.toPermutationTriple.monodromyGroup :=
    P.edgePair_mem_monodromyGroup
  have hcomp_mem : P.componentPerm ∈ P.toPermutationTriple.monodromyGroup := by
    rw [PDCode.componentPerm_def, crossingTurn_eq_crossingRotation_sq]
    exact Subgroup.mul_mem _ (Subgroup.pow_mem _ hrot_mem 2) hedge_mem
  have hstep : ∀ i : Fin (2 * n),
      P.componentPerm (visitHalfEdgeEquiv n (i, true)) =
        visitHalfEdgeEquiv n (finRotate (2 * n) i, true) := by
    intro i
    have h := congrArg (fun f ↦ (f (D.outgoingHalfEdgeEquiv i)).val)
      (BasedOrientedGaussCode.toOrientedPDCode_componentPermOutgoing D)
    simp only [BasedOrientedGaussCode.outgoingHalfEdgeEquiv_apply,
      OrientedPDCode.componentPermOutgoing_apply, Equiv.permCongr_apply,
      Equiv.symm_apply_apply] at h
    exact h
  have hpow : ∀ (r : ℕ) (i : Fin (2 * n)),
      (P.componentPerm ^ r) (visitHalfEdgeEquiv n (i, true)) =
        visitHalfEdgeEquiv n ((finRotate (2 * n) ^ r) i, true) := by
    intro r
    induction r with
    | zero => intro i; simp [Equiv.Perm.one_def]
    | succ r ih =>
      intro i
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hstep, pow_succ', Equiv.Perm.mul_apply]
  have horb_out : ∀ i : Fin (2 * n),
      visitHalfEdgeEquiv n (i, true) ∈
        MulAction.orbit P.toPermutationTriple.monodromyGroup
          (visitHalfEdgeEquiv n (0, true)) := by
    intro i
    refine ⟨⟨P.componentPerm ^ i.val, Subgroup.pow_mem _ hcomp_mem i.val⟩, ?_⟩
    change (P.componentPerm ^ i.val) (visitHalfEdgeEquiv n (0, true)) = _
    rw [hpow]
    congr 2
    ext
    simp [finRotate_pow_apply, Nat.mod_eq_of_lt i.isLt]
  have horb_all : ∀ x : Fin (4 * n),
      x ∈ MulAction.orbit P.toPermutationTriple.monodromyGroup
        (visitHalfEdgeEquiv n (0, true)) := by
    intro x
    obtain ⟨⟨i, b⟩, rfl⟩ := (visitHalfEdgeEquiv n).surjective x
    cases b
    · obtain ⟨g, hg⟩ := horb_out ((finRotate (2 * n)).symm i)
      refine ⟨⟨P.edgePair.val, hedge_mem⟩ * g, ?_⟩
      change (⟨P.edgePair.val, hedge_mem⟩ * g) • visitHalfEdgeEquiv n (0, true) = _
      change g • visitHalfEdgeEquiv n (0, true) = _ at hg
      rw [mul_smul, hg]
      change P.edgePair.val (visitHalfEdgeEquiv n ((finRotate (2 * n)).symm i, true)) =
        visitHalfEdgeEquiv n (i, false)
      simp [P, BasedOrientedGaussCode.toOrientedPDCode_edgePair_visitHalfEdge]
    · exact horb_out i
  rw [PermutationTriple.isConnected_iff]
  refine ⟨h4n, ?_⟩
  have hpre : ∀ x y : Fin (4 * n),
      ∃ g : P.toPermutationTriple.monodromyGroup, g • x = y := by
    intro x y
    obtain ⟨gx, hgx⟩ := horb_all x
    obtain ⟨gy, hgy⟩ := horb_all y
    change gx • visitHalfEdgeEquiv n (0, true) = x at hgx
    change gy • visitHalfEdgeEquiv n (0, true) = y at hgy
    refine ⟨gy * gx⁻¹, ?_⟩
    rw [mul_smul, inv_smul_eq_iff.mpr hgx.symm, hgy]
  exact ⟨hpre⟩

/-- For `n ≠ 0`, `D.toOrientedPDCode.toPDCode` is planar iff its face count equals `n + 2`. -/
theorem isPlanar_toOrientedPDCode_iff_faceCount {n : ℕ} (hn : n ≠ 0)
    (D : BasedOrientedGaussCode n) :
    D.toOrientedPDCode.toPDCode.IsPlanar ↔ D.toOrientedPDCode.toPDCode.faceCount = n + 2 :=
  PDCode.isPlanar_iff_faceCount_eq_of_isConnected (isConnected_toOrientedPDCode hn D)

end ConnectedPlanarity

section PDCodeMapIsoSection

/-- Two unoriented PD-codes `P₁` and `P₂` are **map-isomorphic** (isomorphic as 4-regular
embedded graphs) if there exist a half-edge bijection `half` and crossing bijection `cross`
conjugating the crossing rotation and arc pairing and respecting the crossing half-edge fibers. -/
def PDCodeMapIso {n m : ℕ} (P₁ : PDCode n) (P₂ : PDCode m) : Prop :=
  ∃ (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m),
    half.permCongr P₁.crossingRotation = P₂.crossingRotation ∧
    half.permCongr P₁.edgePair.val = P₂.edgePair.val ∧
    ∀ c s, ∃ s', half (P₁.crossing c s) = P₂.crossing (cross c) s'

/-- `PDCodeMapIso` is reflexive. -/
@[refl]
theorem PDCodeMapIso.refl {n : ℕ} (P : PDCode n) : PDCodeMapIso P P :=
  ⟨Equiv.refl _, Equiv.refl _, by ext x; simp, by ext x; simp, fun _ s ↦ ⟨s, rfl⟩⟩

/-- `PDCodeMapIso` preserves planarity. -/
theorem PDCodeMapIso.isPlanar_iff {n m : ℕ} {P₁ : PDCode n} {P₂ : PDCode m}
    (h : PDCodeMapIso P₁ P₂) : P₁.IsPlanar ↔ P₂.IsPlanar := by
  rcases h with ⟨half, cross, hrot, hedge, _⟩
  obtain rfl : n = m := by simpa using Fintype.card_congr cross
  have htriple : P₂.toPermutationTriple = half • P₁.toPermutationTriple := by
    apply PermutationTriple.ext_of_two
    · rw [PDCode.toPermutationTriple_σ0, PermutationTriple.smul_σ0,
        PDCode.toPermutationTriple_σ0, ← hrot, Equiv.permCongr_def]
      rfl
    · rw [PDCode.toPermutationTriple_σ1, PermutationTriple.smul_σ1,
        PDCode.toPermutationTriple_σ1, ← hedge, Equiv.permCongr_def]
      rfl
  rw [PDCode.isPlanar_def, PDCode.isPlanar_def, htriple]
  simp

/-- `PDCodeMapIso` preserves `faceCount`. -/
theorem PDCodeMapIso.faceCount_eq {n m : ℕ} {P₁ : PDCode n} {P₂ : PDCode m}
    (h : PDCodeMapIso P₁ P₂) : P₁.faceCount = P₂.faceCount := by
  rcases h with ⟨half, _, hrot, hedge, _⟩
  have hface : half.permCongr P₁.facePerm = P₂.facePerm := by
    rw [PDCode.facePerm_def, PDCode.facePerm_def, Equiv.permCongr_mul, hedge, hrot]
  rw [PDCode.faceCount_def, PDCode.faceCount_def, ← hface, orbitCount_permCongr]

private theorem componentPerm_outgoing_step {n : ℕ} (O : OrientedPDCode n)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // O.orientation h = true})
    (he : ∀ i, e (finRotate _ i) = O.componentPermOutgoing (e i)) (i : Fin (2 * n)) :
    O.toPDCode.componentPerm (e i).val = (e (finRotate _ i)).val := by
  rw [he i, OrientedPDCode.componentPermOutgoing_apply]

private theorem componentPerm_incoming_step {n : ℕ} (O : OrientedPDCode n)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // O.orientation h = true})
    (he : ∀ i, e (finRotate _ i) = O.componentPermOutgoing (e i)) (i : Fin (2 * n)) :
    O.toPDCode.componentPerm (O.edgePair.val (e i).val) =
      O.edgePair.val (e ((finRotate _).symm i)).val := by
  have hturn : ∀ j, O.edgePair.val (e j).val =
      O.toPDCode.crossingTurn (e (finRotate (2 * n) j)).val := by
    intro j
    have hcomp := congrArg Subtype.val (he j)
    simp only [OrientedPDCode.componentPermOutgoing_apply, PDCode.componentPerm_apply] at hcomp
    exact (O.toPDCode.crossingTurn_apply_apply _).symm.trans
      (congrArg O.toPDCode.crossingTurn hcomp.symm)
  rw [PDCode.componentPerm_apply, O.edgePair.apply_apply, hturn ((finRotate (2 * n)).symm i),
    Equiv.apply_symm_apply]

private theorem componentPerm_pow_outgoing {n : ℕ} (O : OrientedPDCode n)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // O.orientation h = true})
    (he : ∀ i, e (finRotate _ i) = O.componentPermOutgoing (e i))
    (k : Fin (2 * n)) (r : ℕ) :
    (O.toPDCode.componentPerm ^ r) (e k).val = (e ((finRotate (2 * n) ^ r) k)).val := by
  induction r with
  | zero => simp [Equiv.Perm.one_def]
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, componentPerm_outgoing_step O e he,
      pow_succ', Equiv.Perm.mul_apply]

private theorem componentPerm_pow_incoming {n : ℕ} (O : OrientedPDCode n)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // O.orientation h = true})
    (he : ∀ i, e (finRotate _ i) = O.componentPermOutgoing (e i))
    (k : Fin (2 * n)) (r : ℕ) :
    (O.toPDCode.componentPerm ^ r) (O.edgePair.val (e k).val) =
      O.edgePair.val (e (((finRotate (2 * n)).symm ^ r) k)).val := by
  induction r with
  | zero => simp [Equiv.Perm.one_def]
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, componentPerm_incoming_step O e he,
      pow_succ', Equiv.Perm.mul_apply]

private theorem halfEdge_eq_outgoing_or_incoming {n : ℕ} (O : OrientedPDCode n)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // O.orientation h = true}) (h : Fin (4 * n)) :
    (∃ k : Fin (2 * n), h = (e k).val) ∨
      (∃ k : Fin (2 * n), h = O.edgePair.val (e k).val) := by
  cases hor : O.orientation h
  · right
    have hor' : O.orientation (O.edgePair.val h) = true := by
      rw [O.orientation_edgePair, hor]
      rfl
    obtain ⟨k, hk⟩ := e.surjective ⟨O.edgePair.val h, hor'⟩
    refine ⟨k, ?_⟩
    have hkval := congrArg Subtype.val hk
    simpa [O.edgePair.apply_apply] using congrArg O.edgePair.val hkval.symm
  · left
    obtain ⟨k, hk⟩ := e.surjective ⟨h, hor⟩
    exact ⟨k, (congrArg Subtype.val hk).symm⟩

private theorem crossing_eq_iff_halfEdgeDataEquiv_fst {n : ℕ} (O : OrientedPDCode n)
    (h₁ h₂ : Fin (4 * n)) :
    (∃ c s₁ s₂, h₁ = O.toPDCode.crossing c s₁ ∧ h₂ = O.toPDCode.crossing c s₂) ↔
      (O.halfEdgeDataEquiv h₁).1 = (O.halfEdgeDataEquiv h₂).1 := by
  obtain ⟨⟨c₁, s₁⟩, rfl⟩ := ((PDCode.crossingSlotEquiv n).trans O.toPDCode.halfEdge).surjective h₁
  obtain ⟨⟨c₂, s₂⟩, rfl⟩ := ((PDCode.crossingSlotEquiv n).trans O.toPDCode.halfEdge).surjective h₂
  rw [Equiv.trans_apply, Equiv.trans_apply, OrientedPDCode.halfEdgeDataEquiv_crossing,
    OrientedPDCode.halfEdgeDataEquiv_crossing]
  constructor
  · rintro ⟨c, u₁, u₂, h1, h2⟩
    rw [PDCode.crossing_apply] at h1 h2
    have e1 := (PDCode.crossingSlotEquiv n).injective (O.toPDCode.halfEdge.injective h1)
    have e2 := (PDCode.crossingSlotEquiv n).injective (O.toPDCode.halfEdge.injective h2)
    exact (Prod.mk.inj e1).1.trans (Prod.mk.inj e2).1.symm
  · intro heq
    have hc : c₁ = c₂ := heq
    subst hc
    exact ⟨c₁, s₁, s₂, (PDCode.crossing_apply _ _ _).symm, (PDCode.crossing_apply _ _ _).symm⟩

private theorem partner_val_eq_iff_same_crossing {n : ℕ} (O : OrientedPDCode n)
    (e : Fin (2 * n) ≃ {h : Fin (4 * n) // O.orientation h = true}) (i j : Fin (2 * n)) :
    (O.gaussCodeOfEquiv e).partner.val i = j ↔
      i ≠ j ∧ (∃ c s₁ s₂, (e i).val = O.toPDCode.crossing c s₁ ∧
        (e j).val = O.toPDCode.crossing c s₂) := by
  have hv := (O.gaussCodeOfEquiv e).visit_eq_iff i j
  rw [OrientedPDCode.gaussCodeOfEquiv_visit, OrientedPDCode.gaussCodeOfEquiv_visit,
    OrientedPDCode.outgoingHalfEdgeDataEquiv_apply, OrientedPDCode.outgoingHalfEdgeDataEquiv_apply,
    ← crossing_eq_iff_halfEdgeDataEquiv_fst O (e i).val (e j).val] at hv
  constructor
  · intro hij
    refine ⟨?_, hv.mpr (Or.inr hij.symm)⟩
    intro heq
    exact (O.gaussCodeOfEquiv e).partner.apply_ne i (hij.trans heq.symm)
  · rintro ⟨hne, hvisit⟩
    exact ((hv.mp hvisit).resolve_left hne.symm).symm

private theorem finRotate_symm_pow_val {m : ℕ} [NeZero m] (r : ℕ) (z : Fin m) :
    (((finRotate m).symm ^ r) z).val = (z.val + (m - r % m)) % m := by
  have hm : 0 < m := NeZero.pos m
  have hsym1 : ∀ w : Fin m, ((finRotate m).symm w).val = (w.val + (m - 1)) % m := by
    intro w
    have hrot_pow : finRotate m ^ (m - 1) = (finRotate m).symm := by
      ext u
      apply Fin.val_eq_of_eq
      rw [Equiv.eq_symm_apply]
      have h1 : finRotate m ((finRotate m ^ (m - 1)) u) = (finRotate m ^ ((m - 1) + 1)) u := by
        rw [pow_succ', Equiv.Perm.mul_apply]
      rw [h1]
      ext
      rw [finRotate_pow_apply, show (m - 1) + 1 = m by omega]
      simp [Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
    have h := finRotate_pow_apply m (m - 1) w
    rw [hrot_pow] at h
    exact Fin.val_eq_of_eq h
  induction r with
  | zero =>
    simp [Equiv.Perm.one_def, Nat.mod_eq_of_lt z.isLt]
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, hsym1, ih, Nat.mod_add_mod, add_assoc]
    have hr : r % m < m := Nat.mod_lt r hm
    rcases eq_or_ne m 1 with rfl | hm1
    · simp
    · rcases eq_or_ne (r % m) (m - 1) with hlast | hlast
      · have hzero : (r + 1) % m = 0 := by
          rw [Nat.add_mod, hlast, Nat.mod_eq_of_lt (by omega : 1 < m),
            show m - 1 + 1 = m by omega, Nat.mod_self]
        rw [hlast, hzero, Nat.sub_zero, show m - (m - 1) + (m - 1) = m by omega]
      · have hsucc : (r + 1) % m = r % m + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega)]
        rw [hsucc]
        have hdiff : z.val + (m - r % m + (m - 1)) = (z.val + (m - (r % m + 1))) + m := by omega
        rw [hdiff, Nat.add_mod_right]

/-- If two single-component `OrientedPDCode`s have map-isomorphic underlying `PDCode`s, then the
chord matchings read off by their cyclic traversals are dihedral-equivalent. -/
theorem isDihedralEquiv_of_pdCodeMapIso {n : ℕ} (O₁ O₂ : OrientedPDCode n)
    (e₁ : Fin (2 * n) ≃ {h : Fin (4 * n) // O₁.orientation h = true})
    (e₂ : Fin (2 * n) ≃ {h : Fin (4 * n) // O₂.orientation h = true})
    (he₁ : ∀ i, e₁ (finRotate _ i) = O₁.componentPermOutgoing (e₁ i))
    (he₂ : ∀ i, e₂ (finRotate _ i) = O₂.componentPermOutgoing (e₂ i))
    (hiso : PDCodeMapIso O₁.toPDCode O₂.toPDCode) :
    IsDihedralEquiv (O₁.gaussCodeOfEquiv e₁).partner (O₂.gaussCodeOfEquiv e₂).partner := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨false, 0, Subtype.ext (Equiv.ext fun x ↦ Fin.elim0 x)⟩
  · have hm : NeZero (2 * n) := ⟨by omega⟩
    rcases hiso with ⟨half, cross, hrot, hedge, hcross⟩
    have hcomp_perm : half.permCongr O₁.toPDCode.componentPerm = O₂.toPDCode.componentPerm := by
      rw [PDCode.componentPerm_def, PDCode.componentPerm_def,
        crossingTurn_eq_crossingRotation_sq, crossingTurn_eq_crossingRotation_sq,
        sq, sq, Equiv.permCongr_mul, Equiv.permCongr_mul, hrot, hedge]
    have hcomp_pow : ∀ r x,
        half ((O₁.toPDCode.componentPerm ^ r) x) = (O₂.toPDCode.componentPerm ^ r) (half x) := by
      intro r x
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih, ← hcomp_perm,
          Equiv.permCongr_apply, Equiv.symm_apply_apply]
    have hsame_cross_iff : ∀ x y,
        (∃ c s₁ s₂, half x = O₂.toPDCode.crossing c s₁ ∧ half y = O₂.toPDCode.crossing c s₂) ↔
        (∃ c s₁ s₂, x = O₁.toPDCode.crossing c s₁ ∧ y = O₁.toPDCode.crossing c s₂) := by
      intro x y
      constructor
      · rintro ⟨c', s₁', s₂', hx, hy⟩
        obtain ⟨⟨c₁, u₁⟩, hxu1⟩ :=
          ((PDCode.crossingSlotEquiv n).trans O₁.toPDCode.halfEdge).surjective x
        obtain ⟨⟨c₂, u₂⟩, hyu2⟩ :=
          ((PDCode.crossingSlotEquiv n).trans O₁.toPDCode.halfEdge).surjective y
        rw [Equiv.trans_apply, ← PDCode.crossing_apply] at hxu1 hyu2
        subst hxu1 hyu2
        obtain ⟨v₁, hv₁⟩ := hcross c₁ u₁
        obtain ⟨v₂, hv₂⟩ := hcross c₂ u₂
        rw [hv₁, PDCode.crossing_apply, PDCode.crossing_apply] at hx
        rw [hv₂, PDCode.crossing_apply, PDCode.crossing_apply] at hy
        have ec1 : cross c₁ = c' :=
          (Prod.mk.inj ((PDCode.crossingSlotEquiv n).injective
            (O₂.toPDCode.halfEdge.injective hx))).1
        have ec2 : cross c₂ = c' :=
          (Prod.mk.inj ((PDCode.crossingSlotEquiv n).injective
            (O₂.toPDCode.halfEdge.injective hy))).1
        obtain rfl : c₁ = c₂ := cross.injective (ec1.trans ec2.symm)
        exact ⟨c₁, u₁, u₂, rfl, rfl⟩
      · rintro ⟨c, s₁, s₂, rfl, rfl⟩
        obtain ⟨s₁', hs₁⟩ := hcross c s₁
        obtain ⟨s₂', hs₂⟩ := hcross c s₂
        exact ⟨cross c, s₁', s₂', hs₁, hs₂⟩
    rcases halfEdge_eq_outgoing_or_incoming O₂ e₂ (half (e₁ 0).val) with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨false, k.val, ?_⟩
      apply Subtype.ext
      apply Equiv.ext
      intro i
      simp only [Bool.false_eq_true, ↓reduceIte, Equiv.trans_refl]
      have hrot_eq : ∀ x : Fin (2 * n),
          (finRotate (2 * n) ^ x.val) k = (finRotate (2 * n) ^ k.val) x := by
        intro x
        ext
        simp [finRotate_pow_apply, add_comm]
      set g := finRotate (2 * n) ^ k.val
      set j := (PerfectMatching.congr g (O₁.gaussCodeOfEquiv e₁).partner).val i
      change (O₂.gaussCodeOfEquiv e₂).partner.val i = j
      rw [partner_val_eq_iff_same_crossing O₂ e₂ i j]
      have hne_ij : i ≠ j :=
        ((PerfectMatching.congr g (O₁.gaussCodeOfEquiv e₁).partner).apply_ne i).symm
      refine ⟨hne_ij, ?_⟩
      set i₀ := g.symm i
      set j₀ := g.symm j
      have hj₀ : (O₁.gaussCodeOfEquiv e₁).partner.val i₀ = j₀ := by
        have hval : j = g ((O₁.gaussCodeOfEquiv e₁).partner.val i₀) :=
          PerfectMatching.congr_val_apply g (O₁.gaussCodeOfEquiv e₁).partner i
        exact (g.symm_apply_eq.mpr hval).symm
      have hcross_eq : ∀ (x y : Fin (2 * n)), (finRotate (2 * n) ^ x.val) k = y →
          half (e₁ x).val = (e₂ y).val := by
        intro x y hxy
        have h0 : (e₁ x).val = (O₁.toPDCode.componentPerm ^ x.val) (e₁ 0).val := by
          rw [componentPerm_pow_outgoing O₁ e₁ he₁ 0 x.val]
          congr 2
          ext
          simp [finRotate_pow_apply, Nat.mod_eq_of_lt x.isLt]
        rw [h0, hcomp_pow, hk, componentPerm_pow_outgoing O₂ e₂ he₂ k x.val, hxy]
      have hi_cross := hcross_eq i₀ i (by rw [hrot_eq i₀]; exact g.apply_symm_apply i)
      have hj_cross := hcross_eq j₀ j (by rw [hrot_eq j₀]; exact g.apply_symm_apply j)
      rw [← hi_cross, ← hj_cross, hsame_cross_iff]
      exact ((partner_val_eq_iff_same_crossing O₁ e₁ i₀ j₀).mp hj₀).2
    · set m₀ := finRotate (2 * n) k
      have hm₀ : k = (finRotate (2 * n)).symm m₀ := (Equiv.symm_apply_apply _ k).symm
      refine ⟨true, 2 * n - 1 - m₀.val, ?_⟩
      apply Subtype.ext
      apply Equiv.ext
      intro i
      simp only [↓reduceIte]
      let g : Fin (2 * n) ≃ Fin (2 * n) :=
        (finRotate (2 * n) ^ (2 * n - 1 - m₀.val)).trans Fin.revPerm
      have hg_apply : ∀ x : Fin (2 * n),
          ((finRotate (2 * n)).symm ^ x.val) m₀ = g.symm x := by
        intro x
        rw [Equiv.eq_symm_apply]
        ext
        have hg_val : ∀ y : Fin (2 * n),
            (g y).val = 2 * n - 1 - (y.val + (2 * n - 1 - m₀.val)) % (2 * n) := by
          intro y
          have hlt := Nat.mod_lt (y.val + (2 * n - 1 - m₀.val)) (NeZero.pos (2 * n))
          simp only [g, Equiv.trans_apply, Fin.revPerm_apply, finRotate_pow_apply, Fin.rev]
          omega
        rw [hg_val, finRotate_symm_pow_val x.val m₀, Nat.mod_eq_of_lt x.isLt]
        have hm0 : m₀.val < 2 * n := m₀.isLt
        have hx : x.val < 2 * n := x.isLt
        have hsum_mod :
            ((m₀.val + (2 * n - x.val)) % (2 * n) + (2 * n - 1 - m₀.val)) % (2 * n) =
              2 * n - 1 - x.val := by
          rw [Nat.mod_add_mod]
          have h1 : m₀.val + (2 * n - x.val) + (2 * n - 1 - m₀.val) =
              2 * n + (2 * n - 1 - x.val) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 2 * n - 1 - x.val < 2 * n)]
        rw [hsum_mod]
        omega
      have hhalf_in : ∀ x : Fin (2 * n),
          half (e₁ x).val = O₂.toPDCode.crossingTurn (e₂ (g.symm x)).val := by
        intro x
        have h0 : (e₁ x).val = (O₁.toPDCode.componentPerm ^ x.val) (e₁ 0).val := by
          rw [componentPerm_pow_outgoing O₁ e₁ he₁ 0 x.val]
          congr 2
          ext
          simp [finRotate_pow_apply, Nat.mod_eq_of_lt x.isLt]
        rw [h0, hcomp_pow, hk, componentPerm_pow_incoming O₂ e₂ he₂ k x.val]
        have hpow_sym :
            ((finRotate (2 * n)).symm ^ x.val) k =
              (finRotate (2 * n)).symm (((finRotate (2 * n)).symm ^ x.val) m₀) := by
          rw [hm₀, ← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]
        rw [hpow_sym, hg_apply x]
        have hcomp := congrArg Subtype.val (he₂ ((finRotate (2 * n)).symm (g.symm x)))
        simp only [OrientedPDCode.componentPermOutgoing_apply, PDCode.componentPerm_apply,
          Equiv.apply_symm_apply] at hcomp
        exact (O₂.toPDCode.crossingTurn_apply_apply _).symm.trans
          (congrArg O₂.toPDCode.crossingTurn hcomp.symm)
      have hturn_same : ∀ u v : Fin (2 * n),
          (∃ c s₁ s₂, O₂.toPDCode.crossingTurn (e₂ u).val = O₂.toPDCode.crossing c s₁ ∧
            O₂.toPDCode.crossingTurn (e₂ v).val = O₂.toPDCode.crossing c s₂) ↔
          (∃ c s₁ s₂, (e₂ u).val = O₂.toPDCode.crossing c s₁ ∧
            (e₂ v).val = O₂.toPDCode.crossing c s₂) := by
        intro u v
        rw [crossing_eq_iff_halfEdgeDataEquiv_fst O₂, crossing_eq_iff_halfEdgeDataEquiv_fst O₂,
          OrientedPDCode.halfEdgeDataEquiv_crossingTurn,
          OrientedPDCode.halfEdgeDataEquiv_crossingTurn]
      have hg_invol : ∀ x : Fin (2 * n), g.symm (g.symm x) = x := by
        intro x
        have hgg : g (g x) = x := by
          ext
          have hg_val : ∀ y : Fin (2 * n),
              (g y).val = 2 * n - 1 - (y.val + (2 * n - 1 - m₀.val)) % (2 * n) := by
            intro y
            have hlt := Nat.mod_lt (y.val + (2 * n - 1 - m₀.val)) (NeZero.pos (2 * n))
            simp only [g, Equiv.trans_apply, Fin.revPerm_apply, finRotate_pow_apply, Fin.rev]
            omega
          rw [hg_val, hg_val]
          have h1 : (2 * n - 1 - (x.val + (2 * n - 1 - m₀.val)) % (2 * n) +
              (2 * n - 1 - m₀.val)) % (2 * n) = 2 * n - 1 - x.val := by
            have hlt := Nat.mod_lt (x.val + (2 * n - 1 - m₀.val)) (NeZero.pos (2 * n))
            have hxm : (x.val + (2 * n - 1 - m₀.val)) % (2 * n) =
                if x.val + (2 * n - 1 - m₀.val) < 2 * n then x.val + (2 * n - 1 - m₀.val)
                else x.val + (2 * n - 1 - m₀.val) - 2 * n := by
              split_ifs with hlt2
              · exact Nat.mod_eq_of_lt hlt2
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hxm]
            split_ifs with hlt2
            · rw [show 2 * n - 1 - (x.val + (2 * n - 1 - m₀.val)) + (2 * n - 1 - m₀.val) =
                2 * n - 1 - x.val by omega, Nat.mod_eq_of_lt (by omega)]
            · rw [show 2 * n - 1 - (x.val + (2 * n - 1 - m₀.val) - 2 * n) + (2 * n - 1 - m₀.val) =
                2 * n + (2 * n - 1 - x.val) by omega, Nat.add_mod_left,
                Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          omega
        calc
          g.symm (g.symm x) = g.symm (g.symm (g (g x))) := by rw [hgg]
          _ = x := by simp
      set j := (PerfectMatching.congr g (O₁.gaussCodeOfEquiv e₁).partner).val i
      change (O₂.gaussCodeOfEquiv e₂).partner.val i = j
      rw [partner_val_eq_iff_same_crossing O₂ e₂ i j]
      have hne_ij : i ≠ j :=
        ((PerfectMatching.congr g (O₁.gaussCodeOfEquiv e₁).partner).apply_ne i).symm
      refine ⟨hne_ij, ?_⟩
      set i₀ := g.symm i
      set j₀ := g.symm j
      have hj₀ : (O₁.gaussCodeOfEquiv e₁).partner.val i₀ = j₀ := by
        have hval : j = g ((O₁.gaussCodeOfEquiv e₁).partner.val i₀) :=
          PerfectMatching.congr_val_apply g (O₁.gaussCodeOfEquiv e₁).partner i
        exact (g.symm_apply_eq.mpr hval).symm
      have hi_turn : half (e₁ i₀).val = O₂.toPDCode.crossingTurn (e₂ i).val := by
        have h := hhalf_in i₀
        rwa [show g.symm i₀ = i from hg_invol i] at h
      have hj_turn : half (e₁ j₀).val = O₂.toPDCode.crossingTurn (e₂ j).val := by
        have h := hhalf_in j₀
        rwa [show g.symm j₀ = j from hg_invol j] at h
      rw [← hturn_same i j, ← hi_turn, ← hj_turn, hsame_cross_iff]
      exact ((partner_val_eq_iff_same_crossing O₁ e₁ i₀ j₀).mp hj₀).2

/-- If two single-component `OrientedPDCode`s realize chord matchings whose interlacement graphs
are not isomorphic, then their underlying unoriented `PDCode`s are not map-isomorphic. -/
theorem not_pdCodeMapIso_of_not_interlaceGraphEquiv {n : ℕ}
    (O₁ O₂ : OrientedPDCode n)
    (e₁ : Fin (2 * n) ≃ {h : Fin (4 * n) // O₁.orientation h = true})
    (e₂ : Fin (2 * n) ≃ {h : Fin (4 * n) // O₂.orientation h = true})
    (he₁ : ∀ i, e₁ (finRotate _ i) = O₁.componentPermOutgoing (e₁ i))
    (he₂ : ∀ i, e₂ (finRotate _ i) = O₂.componentPermOutgoing (e₂ i))
    (hne : IsEmpty (interlaceGraph (O₁.gaussCodeOfEquiv e₁).partner ≃g
      interlaceGraph (O₂.gaussCodeOfEquiv e₂).partner)) :
    ¬ PDCodeMapIso O₁.toPDCode O₂.toPDCode := by
  intro hiso
  obtain ⟨iso⟩ := interlaceGraphEquiv_of_dihedralEquiv
    (isDihedralEquiv_of_pdCodeMapIso O₁ O₂ e₁ e₂ he₁ he₂ hiso)
  exact hne.false iso

end PDCodeMapIsoSection

end Papers.arxiv_2407_09144
