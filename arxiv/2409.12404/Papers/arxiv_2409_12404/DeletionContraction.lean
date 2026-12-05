module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houshan Fu, "Polynomials counting group
   colorings in graphs", arXiv:2409.12404, https://arxiv.org/abs/2409.12404, DOI:
   https://doi.org/10.1016/j.ejc.2026.104348. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12404.CountingFormula

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Ring

/-!
# Deletion--Contraction Formula for Cycle-Assigning Polynomials

Section 2 (Theorem 2.5: admissibility preservation under single-edge deletion and contraction, and
the empty-edge, bridge, loop, and non-loop deletion--contraction recurrences) of `arXiv:2409.12404`
(`Houshan Fu`, *Polynomials counting group colorings in graphs*) on top of
`Papers.arxiv_2409_12404.CountingFormula` under standard Lean axioms.

## Main declarations

* Compatibility characterization: `isAlphaCompatible_restrict_iff_forall`.
* Admissibility preservation: `IsAdmissible.deleteEdgeAssigning`,
  `IsAdmissible.contractEdgeAssigning`.
* Base case and bridge recurrences: `cycleAssigningPoly_of_edgeSet_eq_empty`,
  `X_mul_cycleAssigningPoly_of_isBridge`,
  `cycleAssigningPoly_of_isBridge_eq_mul_tensionAssigningPoly`,
  `eval_map_cycleAssigningPoly_of_isBridge`.
* Loop recurrences: `cycleAssigningPoly_of_isLoopAt`, `cycleAssigningPoly_of_isLoopAt_eq_zero`,
  `cycleAssigningPoly_of_isLoopAt_eq_one`, `eval_map_cycleAssigningPoly_of_isLoopAt`.
* Non-loop link recurrences: `cycleAssigningPoly_eq_delete_sub_contract`,
  `eval_map_cycleAssigningPoly_eq_delete_sub_contract`.

## Source correspondence

`Manuscript.tex` (`arXiv:2409.12404`, lines 419--453):
Theorem 2.5 (Deletion–Contraction Formula: `IsAdmissible.deleteEdgeAssigning`,
`IsAdmissible.contractEdgeAssigning`, `cycleAssigningPoly_of_edgeSet_eq_empty`,
`X_mul_cycleAssigningPoly_of_isBridge`,
`cycleAssigningPoly_of_isBridge_eq_mul_tensionAssigningPoly`,
`eval_map_cycleAssigningPoly_of_isBridge`, `cycleAssigningPoly_of_isLoopAt`,
`cycleAssigningPoly_of_isLoopAt_eq_zero`, `cycleAssigningPoly_of_isLoopAt_eq_one`,
`eval_map_cycleAssigningPoly_of_isLoopAt`, `cycleAssigningPoly_eq_delete_sub_contract`,
`eval_map_cycleAssigningPoly_eq_delete_sub_contract`).
-/

public section

namespace Papers.arxiv_2409_12404

open Graph Set Polynomial Matroid
open scoped Graph BigOperators Matroid

universe u v

/-! ### Deletion--Contraction Formula and Admissibility Preservation (Theorem 2.5) -/

section DeletionContraction

variable {V : Type u} {E : Type v}

private lemma fin2_eq_of_eq_zero_iff {a b : Fin 2} (h : a = 0 ↔ b = 0) : a = b := by
  have ha := a.2; have hb := b.2; simp only [Fin.ext_iff, Fin.val_zero] at h ⊢; omega

/-- A restricted subgraph `G.restrict S` is compatible with the restricted assigning if and only
if `α C = 0` for every cycle subgraph `C` of `G` whose edges lie in `S`. -/
lemma isAlphaCompatible_restrict_iff_forall {G : Graph V E} {α : Assigning G}
    {S : Set E} :
    IsAlphaCompatible (G.restrict S) (restrictAssigning restrict_le α) ↔
      ∀ C : CycleSubgraph G, E(C.1) ⊆ S → α C = 0 := by
  rw [isAlphaCompatible_iff]
  refine ⟨fun hall C hES ↦ ?_, fun hall C ↦ ?_⟩
  · let CS : CycleSubgraph (G.restrict S) := ⟨C.1, (IsCycleSubgraph.mono_of_le restrict_le
      ⟨C.2.le.vertexSet_mono, fun _ _ _ hf ↦ ⟨hES hf.edge_mem, hf.mono C.2.le⟩⟩).mp C.2⟩
    simpa [restrictAssigning_apply,
      CycleSubgraph.ext (CycleSubgraph.coe_ofSubgraph restrict_le CS)] using hall CS
  · rw [restrictAssigning_apply]
    exact hall (CycleSubgraph.ofSubgraph restrict_le C) (by
      rw [CycleSubgraph.coe_ofSubgraph]
      exact C.2.le.edgeSet_mono.trans (edgeSet_restrict G S ▸ inter_subset_right))

/-- Admissibility is preserved under single-edge deletion (`\label{DCF}`). -/
theorem IsAdmissible.deleteEdgeAssigning {G : Graph V E} {α : Assigning G}
    (hα : IsAdmissible G α) (e : E) :
    IsAdmissible (G.deleteEdges {e}) (deleteEdgeAssigning G e α) := by
  obtain ⟨D, A, i1, i2, hA⟩ := (isAdmissible_def G α).mp hα
  obtain ⟨f, hf⟩ := (isAdmissibleFor_iff _ _ _ _).mp hA
  exact (isAdmissible_def _ _).mpr ⟨D.restrict Graph.deleteEdges_le, A, i1, i2,
    (isAdmissibleFor_iff _ _ _ _).mpr
      ⟨fun x ↦ f (Set.inclusion Graph.deleteEdges_le.edgeSet_mono x),
      by rw [inducedAssigning_restrict, hf, deleteEdgeAssigning_def]⟩⟩

private lemma mem_edgeSet_contract {G : Graph V E} {e : E} {x : E(G.contractEdges {e})} :
    x.1 ∈ E(G) ∧ x.1 ≠ e := by
  simpa only [edgeSet_contractEdges, mem_sdiff, mem_singleton_iff] using x.2

private def contractOrientation {G : Graph V E} (D : G.Orientation) (e : E) :
    (G.contractEdges {e}).Orientation where
  tail x := ⟨G.contractProj {e} (D.tail ⟨x.1, mem_edgeSet_contract.1⟩).1,
    by rw [vertexSet_contractEdges]; exact mem_image_of_mem _ (D.tail _).2⟩
  head x := ⟨G.contractProj {e} (D.head ⟨x.1, mem_edgeSet_contract.1⟩).1,
    by rw [vertexSet_contractEdges]; exact mem_image_of_mem _ (D.head _).2⟩
  isLink x := by
    let xG : E(G) := ⟨x.1, mem_edgeSet_contract.1⟩; rw [contractEdges_isLink]
    exact ⟨(D.tail xG).1, (D.head xG).1, D.isLink xG, mem_edgeSet_contract.2, rfl, rfl⟩

private lemma isAlphaCompatible_restrict_insert_iff_contract {A : Type*} [AddCommGroup A]
    {G : Graph V E} (D : G.Orientation) {e : E} (he : e ∈ E(G)) (f : E(G) → A)
    (hf0 : f ⟨e, he⟩ = 0) {S : Set E} (heS : e ∉ S) :
    IsAlphaCompatible (G.restrict (insert e S))
        (restrictAssigning restrict_le (inducedAssigning G D f)) ↔
      IsAlphaCompatible ((G.contractEdges {e}).restrict S)
        (restrictAssigning restrict_le (inducedAssigning (G.contractEdges {e})
          (contractOrientation D e) (fun x ↦ f ⟨x.1, mem_edgeSet_contract.1⟩))) := by
  classical
  let G' := G.contractEdges {e}; let D_c := contractOrientation D e
  let f_c : E(G') → A := fun x ↦ f ⟨x.1, mem_edgeSet_contract.1⟩
  rw [← coboundarySolutionSet_nonempty_iff D f (insert e S),
    ← coboundarySolutionSet_nonempty_iff D_c f_c S]
  constructor
  · rintro ⟨c, hc⟩
    have hc' := mem_coboundarySolutionSet_iff.mp hc
    have hce : c (D.head ⟨e, he⟩) = c (D.tail ⟨e, he⟩) :=
      sub_eq_zero.mp ((hc' ⟨e, he⟩ (mem_insert e S)).trans hf0)
    have hc_inv (u v : V(G)) (huv : G.contractProj {e} u.1 = G.contractProj {e} v.1) :
        c u = c v := by
      obtain ⟨_, ⟨p⟩⟩ := reachable_def.mp ((G.contractProj_eq_iff_reachable_restrict u.2).mp huv)
      exact eq_of_walk_coboundary_zero (fun g hg ↦ by
        have hge : g = ⟨e, he⟩ := Subtype.ext (mem_singleton_iff.mp hg)
        exact hge ▸ hce) u.2 v.2 p
    have hex (q : V(G')) : ∃ v ∈ V(G), G.contractProj {e} v = q.1 := by
      simpa only [G', vertexSet_contractEdges, mem_image] using q.2
    refine ⟨fun q ↦ c ⟨(hex q).choose, (hex q).choose_spec.1⟩,
      mem_coboundarySolutionSet_iff.mpr fun x hxS ↦ ?_⟩
    let xG : E(G) := ⟨x.1, mem_edgeSet_contract.1⟩
    rw [hc_inv ⟨_, (hex (D_c.head x)).choose_spec.1⟩ (D.head xG) (hex _).choose_spec.2,
      hc_inv ⟨_, (hex (D_c.tail x)).choose_spec.1⟩ (D.tail xG) (hex _).choose_spec.2]
    exact hc' xG (mem_insert_of_mem e hxS)
  · rintro ⟨c', hc'⟩
    refine ⟨fun v ↦ c' ⟨G.contractProj {e} v.1,
      by rw [vertexSet_contractEdges]; exact mem_image_of_mem _ v.2⟩,
      mem_coboundarySolutionSet_iff.mpr fun x hx ↦ ?_⟩
    rcases mem_insert_iff.mp hx with hxe | hxS
    · have hx' : x = ⟨e, he⟩ := Subtype.ext hxe; subst hx'
      have hproj : G.contractProj {e} (D.head ⟨e, he⟩).1 =
          G.contractProj {e} (D.tail ⟨e, he⟩).1 :=
        (G.contractProj_eq_iff_reachable_restrict (D.head ⟨e, he⟩).2).mpr
          (IsLink.reachable (e := e) (by
            rw [restrict_isLink]; exact ⟨rfl, (D.isLink ⟨e, he⟩).symm⟩))
      simp only [hproj, sub_self, hf0]
    · exact (mem_coboundarySolutionSet_iff.mp hc')
        ⟨x.1, G.edgeSet_contractEdges {e} ▸ ⟨x.2, fun h ↦ heS (h ▸ hxS)⟩⟩ hxS

private lemma isCircuit_insert_of_contract_not_isCircuit {G : Graph V E} {e : E}
    (C' : CycleSubgraph (G.contractEdges {e})) (hnot : ¬ G.cycleMatroid.IsCircuit E(C'.1)) :
    G.cycleMatroid.IsCircuit (insert e E(C'.1)) := by
  have hC' : (G.cycleMatroid ／ {e}).IsCircuit E(C'.1) :=
    G.cycleMatroid_contractEdges {e} ▸ (isCycleSubgraph_iff_isCircuit.mp C'.2).1
  obtain ⟨C₀, hC₀, hsub₁, hsub₂⟩ := hC'.exists_subset_isCircuit_of_contract
  suffices hEq : C₀ = insert e E(C'.1) from hEq ▸ hC₀
  refine Subset.antisymm (fun x hx ↦ (hsub₂ hx).elim (mem_insert_of_mem e) fun hxe ↦
      mem_singleton_iff.mp hxe ▸ mem_insert e E(C'.1)) fun x hx ↦ ?_
  rcases mem_insert_iff.mp hx with rfl | hxS
  · by_contra heC₀
    exact hnot ((Subset.antisymm (fun z hz ↦ (hsub₂ hz).resolve_right
      fun hze ↦ heC₀ (mem_singleton_iff.mp hze ▸ hz)) hsub₁) ▸ hC₀)
  · exact hsub₁ hxS

private lemma exists_inducedAssigning_eq_and_eq_zero_at_edge {A : Type*} [AddCommGroup A]
    {G : Graph V E} {D : G.Orientation} {α : Assigning G} (hα : IsAdmissibleFor G D A α)
    {e : E} (he : e ∈ E(G)) (hnl : ∀ v, ¬ G.IsLoopAt e v) :
    ∃ f : E(G) → A, inducedAssigning G D f = α ∧ f ⟨e, he⟩ = 0 := by
  have hFe : (G.restrict {e}).IsForest := (G.cycleMatroid_indep_iff.mp
    (G.cycleMatroid.indep_singleton.mpr
      ⟨G.cycleMatroid_isLoop_iff_exists_isLoopAt.not.mpr fun ⟨v, hv⟩ ↦ hnl v hv,
       G.cycleMatroid_ground ▸ he⟩)).2
  obtain ⟨B, heB, hBmax⟩ := G.exists_maximal_isForest_restrict (singleton_subset_iff.mpr he) hFe
  obtain ⟨hBE, hTB⟩ := G.maximal_isForest_restrict_iff_isSpanningForest.mp hBmax
  obtain ⟨f, hf, hfT⟩ := exists_inducedAssigning_eq_and_eqOn_spanningForest hα hTB 0
  exact ⟨f, hf, hfT ⟨e, he⟩ (by rw [edgeSet_restrict, inter_eq_right.mpr hBE]; exact heB rfl)⟩

private lemma inducedAssigning_contractEdges_eq {A : Type*} [AddCommGroup A] {G : Graph V E}
    (D : G.Orientation) {e : E} (he : e ∈ E(G)) (f : E(G) → A)
    (hfe : (∀ v, ¬ G.IsLoopAt e v) → f ⟨e, he⟩ = 0) :
    inducedAssigning (G.contractEdges {e}) (contractOrientation D e)
        (fun x ↦ f ⟨x.1, mem_edgeSet_contract.1⟩) =
      contractEdgeAssigning G e (inducedAssigning G D f) := by
  classical
  let G' := G.contractEdges {e}; let D_c := contractOrientation D e
  let f_c : E(G') → A := fun x ↦ f ⟨x.1, mem_edgeSet_contract.1⟩
  let f' : E(G) → A := fun x ↦ if x.1 = e then 0 else f x
  have hf'0 : f' ⟨e, he⟩ = 0 := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
  have h_eq_notMem (C : CycleSubgraph G) (heC : e ∉ E(C.1)) :
      inducedAssigning G D f' C = inducedAssigning G D f C := fin2_eq_of_eq_zero_iff (by
    rw [inducedAssigning_eq_zero_iff, inducedAssigning_eq_zero_iff]
    refine eq_iff_eq_cancel_right.mpr (finsum_congr fun x ↦ ?_)
    by_cases hxe : x.1 = e
    · rw [cycleChain_apply_of_notMem (hxe ▸ heC), zero_smul, zero_smul]
    · simp [f', hxe])
  have h_eq_nl (hnl : ∀ v, ¬ G.IsLoopAt e v) :
      inducedAssigning G D f' = inducedAssigning G D f := congrArg _ (funext fun x ↦ by
    dsimp only [f']; split_ifs with hxe
    · exact (Subtype.ext hxe : x = ⟨e, he⟩) ▸ (hfe hnl).symm
    · rfl)
  funext C'; refine fin2_eq_of_eq_zero_iff ?_
  have heC' : e ∉ E(C'.1) := fun h ↦
    (G.edgeSet_contractEdges {e} ▸ C'.2.le.edgeSet_mono h).2 (mem_singleton e)
  have hcompat := isAlphaCompatible_restrict_insert_iff_contract D he f' hf'0 heC'
  rw [show (fun x : E(G') ↦ f' ⟨x.1, mem_edgeSet_contract.1⟩) = f_c from
      funext fun x ↦ by simp [f', f_c, mem_edgeSet_contract.2],
    isAlphaCompatible_restrict_iff_forall, isAlphaCompatible_restrict_iff_forall] at hcompat
  have hrhs : (∀ C₀ : CycleSubgraph G', E(C₀.1) ⊆ E(C'.1) →
      inducedAssigning G' D_c f_c C₀ = 0) ↔ inducedAssigning G' D_c f_c C' = 0 :=
    ⟨fun h ↦ h C' Subset.rfl, fun h C₀ hsub ↦ CycleSubgraph.ext_edgeSet
      ((isCycleSubgraph_iff_isCircuit.mp C₀.2).1.eq_of_subset_isCircuit
        (isCycleSubgraph_iff_isCircuit.mp C'.2).1 hsub) ▸ h⟩
  rw [hrhs] at hcompat; rw [← hcompat]
  by_cases hCirc : G.cycleMatroid.IsCircuit E(C'.1)
  · rw [contractEdgeAssigning_of_isCircuit hCirc]
    let C : CycleSubgraph G := (cycleSubgraphCircuitEquiv G).symm ⟨E(C'.1), hCirc⟩
    have hCE : E(C.1) = E(C'.1) := cycleSubgraphCircuitEquiv_symm_apply G _
    refine ⟨fun h ↦ (h_eq_notMem C (hCE ▸ heC')) ▸ h C (hCE ▸ subset_insert e _),
      fun hC0 C₁ hC₁ ↦ ?_⟩
    by_cases heC₁ : e ∈ E(C₁.1)
    · by_cases hloop : ∃ v, G.IsLoopAt e v
      · have hEq := (singleton_isCircuit.mpr (G.cycleMatroid_isLoop_iff_exists_isLoopAt.mpr
          hloop)).eq_of_subset_isCircuit (isCycleSubgraph_iff_isCircuit.mp C₁.2).1
          (singleton_subset_iff.mpr heC₁)
        rw [inducedAssigning_eq_zero_iff]; refine finsum_eq_zero_of_forall_eq_zero fun x ↦ ?_
        by_cases hxe : x.1 = e <;>
          [simp [f', hxe]; rw [cycleChain_apply_of_notMem (hEq ▸ hxe), zero_smul]]
      · have hC₁_c := (isCycleSubgraph_iff_isCircuit.mp C₁.2).1
        have hdep : (G.cycleMatroid ／ {e}).Dep (E(C₁.1) \ {e}) :=
          hC₁_c.contract_dep_of_not_subset fun hsub ↦
            (G.cycleMatroid_isLoop_iff_exists_isLoopAt.not.mpr hloop) (singleton_isCircuit.mp
              ((Subset.antisymm hsub (singleton_subset_iff.mpr heC₁)) ▸ hC₁_c))
        rw [← G.cycleMatroid_contractEdges {e}] at hdep
        have hEq' := (isCycleSubgraph_iff_isCircuit.mp C'.2).1.eq_of_dep_subset hdep
          fun x hx ↦ (mem_insert_iff.mp (hC₁ hx.1)).resolve_left hx.2
        exact absurd (hCirc.eq_of_subset_isCircuit hC₁_c (hEq' ▸ sdiff_subset) ▸ heC₁) heC'
    · have hEq := (isCycleSubgraph_iff_isCircuit.mp C₁.2).1.eq_of_subset_isCircuit hCirc
        (hCE ▸ fun x hx ↦ hCE ▸ (mem_insert_iff.mp (hC₁ hx)).resolve_left
          fun hxe ↦ heC₁ (hxe ▸ hx))
      exact (CycleSubgraph.ext_edgeSet (hCE ▸ hEq) : C₁ = C) ▸ (h_eq_notMem C (hCE ▸ heC')) ▸ hC0
  · have hSe := isCircuit_insert_of_contract_not_isCircuit C' hCirc
    rw [contractEdgeAssigning_of_insert_isCircuit hSe,
      h_eq_nl fun v hl ↦ hCirc (isCircuit_of_contract_isLoopAt hl C')]
    let C : CycleSubgraph G := (cycleSubgraphCircuitEquiv G).symm ⟨insert e E(C'.1), hSe⟩
    have hCE : E(C.1) = insert e E(C'.1) := cycleSubgraphCircuitEquiv_symm_apply G _
    exact ⟨fun h ↦ h C hCE.le, fun hC0 C₁ hC₁ ↦ (CycleSubgraph.ext_edgeSet
      (hCE ▸ (isCycleSubgraph_iff_isCircuit.mp C₁.2).1.eq_of_subset_isCircuit hSe hC₁) :
      C₁ = C) ▸ hC0⟩

/-- Admissibility is preserved under contracting any edge `e ∈ E(G)` (`\label{DCF}`). -/
theorem IsAdmissible.contractEdgeAssigning {G : Graph V E} {α : Assigning G}
    (hα : IsAdmissible G α) {e : E} (he : e ∈ E(G)) :
    IsAdmissible (G.contractEdges {e}) (contractEdgeAssigning G e α) := by
  obtain ⟨D, A, i1, i2, hA⟩ := (isAdmissible_def G α).mp hα
  obtain ⟨f, hf, hfe⟩ : ∃ f : E(G) → A,
      inducedAssigning G D f = α ∧ ((∀ v, ¬ G.IsLoopAt e v) → f ⟨e, he⟩ = 0) := by
    rcases em (∃ v, G.IsLoopAt e v) with ⟨v, hv⟩ | hloop
    · obtain ⟨f, hf⟩ := (isAdmissibleFor_iff _ _ _ _).mp hA
      exact ⟨f, hf, fun hnl ↦ absurd hv (hnl v)⟩
    · obtain ⟨f, hf, hf0⟩ :=
        exists_inducedAssigning_eq_and_eq_zero_at_edge hA he fun v hv ↦ hloop ⟨v, hv⟩
      exact ⟨f, hf, fun _ ↦ hf0⟩
  refine (isAdmissible_def _ _).mpr ⟨contractOrientation D e, A, i1, i2,
    (isAdmissibleFor_iff _ _ _ _).mpr ⟨fun x ↦ f ⟨x.1, mem_edgeSet_contract.1⟩, ?_⟩⟩
  rw [inducedAssigning_contractEdges_eq D he f hfe, hf]

private lemma restrict_empty_eq_noEdge (G : Graph V E) : G.restrict ∅ = Graph.noEdge V(G) E :=
  Graph.ext (by simp) fun _ _ _ ↦ by simp

/-- **Deletion--Contraction Base Case**: when `E(G) = ∅`, `cycleAssigningPoly G α = X ^ |V(G)|`.
-/
theorem cycleAssigningPoly_of_edgeSet_eq_empty {G : Graph V E} (hE : E(G) = ∅)
    (α : Assigning G) : cycleAssigningPoly G α = Polynomial.X ^ V(G).ncard := by
  let S₀ : {S : Set E // S ⊆ E(G) ∧
      IsAlphaCompatible (G.restrict S) (restrictAssigning restrict_le α)} :=
    ⟨∅, empty_subset _, isAlphaCompatible_restrict_iff_forall.mpr fun C _ ↦
      (notMem_empty _ (hE ▸ C.2.le.edgeSet_mono C.2.edgeSet_nonempty.some_mem)).elim⟩
  rw [cycleAssigningPoly_eq_finsum_edgeSubset, finsum_eq_single _ S₀ fun S hne ↦
    absurd (Subtype.ext (subset_empty_iff.mp (hE ▸ S.2.1))) hne,
    show S₀.1 = ∅ from rfl, ncard_empty, pow_zero, one_mul, restrict_empty_eq_noEdge,
    componentCount_noEdge]

private lemma isAlphaCompatible_deleteEdges_restrict_iff {G : Graph V E} (e : E)
    (α : Assigning G) {S : Set E} (hSe : S ⊆ E(G) \ {e}) :
    IsAlphaCompatible ((G.deleteEdges {e}).restrict S)
        (restrictAssigning restrict_le (deleteEdgeAssigning G e α)) ↔
      IsAlphaCompatible (G.restrict S) (restrictAssigning restrict_le α) := by
  rw [isAlphaCompatible_restrict_iff_forall, isAlphaCompatible_restrict_iff_forall]
  refine ⟨fun hall C hCS ↦ ?_, fun hall C' hC'S ↦ ?_⟩
  · have hCle : C.1 ≤ G.deleteEdges {e} := ⟨C.2.le.vertexSet_mono, fun f x y hf ↦
      ⟨(C.2.le.isLink_iff hf.edge_mem).mp hf,
        fun hfe ↦ (hSe (hCS hf.edge_mem)).2 (mem_singleton_iff.mpr hfe)⟩⟩
    let Cd : CycleSubgraph (G.deleteEdges {e}) :=
      ⟨C.1, (IsCycleSubgraph.mono_of_le Graph.deleteEdges_le hCle).mp C.2⟩
    simpa [deleteEdgeAssigning_apply,
      CycleSubgraph.ext (CycleSubgraph.coe_ofSubgraph Graph.deleteEdges_le Cd)] using hall Cd hCS
  · rw [deleteEdgeAssigning_apply]
    exact hall (CycleSubgraph.ofSubgraph Graph.deleteEdges_le C') (by
      rw [CycleSubgraph.coe_ofSubgraph]; exact hC'S)

private lemma deleteEdges_restrict_eq_restrict {G : Graph V E} {e : E} {S : Set E}
    (heS : e ∉ S) : (G.deleteEdges {e}).restrict S = G.restrict S :=
  Graph.ext (by simp) fun f x y ↦ by
    simp only [restrict_isLink, deleteEdges_isLink, mem_singleton_iff]
    exact ⟨fun ⟨hfS, hxy, _⟩ ↦ ⟨hfS, hxy⟩, fun ⟨hfS, hxy⟩ ↦ ⟨hfS, hxy, fun hfe ↦ heS (hfe ▸ hfS)⟩⟩

private lemma cycleAssigningPoly_split_edge {G : Graph V E} [Finite E(G)] {e : E}
    (he : e ∈ E(G)) (α : Assigning G) :
    cycleAssigningPoly G α =
      cycleAssigningPoly (G.deleteEdges {e}) (deleteEdgeAssigning G e α) +
        ∑ᶠ S : {S : Set E // S ⊆ E(G) \ {e} ∧
            IsAlphaCompatible (G.restrict (insert e S)) (restrictAssigning restrict_le α)},
          (-1 : Polynomial ℤ) ^ (S.1.ncard + 1) *
            Polynomial.X ^ (G.restrict (insert e S.1)).componentCount := by
  classical
  have _ : Finite E(G.deleteEdges {e}) :=
    ((Set.toFinite E(G)).subset deleteEdges_le.edgeSet_mono).to_subtype
  let T := {S : Set E // S ⊆ E(G) ∧
    IsAlphaCompatible (G.restrict S) (restrictAssigning restrict_le α)}
  let Td := {S : Set E // S ⊆ E(G.deleteEdges {e}) ∧ IsAlphaCompatible
    ((G.deleteEdges {e}).restrict S) (restrictAssigning restrict_le (deleteEdgeAssigning G e α))}
  let Ti := {S : Set E // S ⊆ E(G) \ {e} ∧
    IsAlphaCompatible (G.restrict (insert e S)) (restrictAssigning restrict_le α)}
  have _ : Finite T := Finite.of_equiv _ (alphaCompatibleSpanningEquiv G α)
  have _ : Finite Td := Finite.of_equiv _
    (alphaCompatibleSpanningEquiv (G.deleteEdges {e}) (deleteEdgeAssigning G e α))
  let eqv : T ≃ Td ⊕ Ti :=
    { toFun := fun S ↦ if heS : e ∈ S.1 then
          .inr ⟨S.1 \ {e}, subset_sdiff.mpr ⟨sdiff_subset.trans S.2.1,
            disjoint_singleton_right.mpr fun h ↦ h.2 rfl⟩,
            by rw [insert_sdiff_singleton, insert_eq_of_mem heS]; exact S.2.2⟩
        else .inl ⟨S.1, G.edgeSet_deleteEdges {e} ▸ subset_sdiff.mpr
            ⟨S.2.1, disjoint_singleton_right.mpr heS⟩,
          (isAlphaCompatible_deleteEdges_restrict_iff e α
            (subset_sdiff.mpr ⟨S.2.1, disjoint_singleton_right.mpr heS⟩)).mpr S.2.2⟩
      invFun := fun
        | .inl S => ⟨S.1, S.2.1.trans (edgeSet_deleteEdges _ _ ▸ sdiff_subset),
            (isAlphaCompatible_deleteEdges_restrict_iff e α
              (edgeSet_deleteEdges _ _ ▸ S.2.1)).mp S.2.2⟩
        | .inr S => ⟨insert e S.1, insert_subset_iff.mpr ⟨he, S.2.1.trans sdiff_subset⟩, S.2.2⟩
      left_inv := fun S ↦ by
        by_cases heS : e ∈ S.1
        · simp only [heS, ↓reduceDIte]
          exact Subtype.ext (by dsimp only; rw [insert_sdiff_singleton, insert_eq_of_mem heS])
        · simp [heS]
      right_inv := fun
        | .inl S => by simp [show e ∉ S.1 from fun h ↦ (G.edgeSet_deleteEdges {e} ▸ S.2.1 h).2 rfl]
        | .inr S => by
          have heS : e ∉ S.1 := fun h ↦ (S.2.1 h).2 rfl
          simp only [mem_insert_iff, true_or, ↓reduceDIte, Sum.inr.injEq]
          exact Subtype.ext (by ext z; simp [heS]) }
  have _ : Finite (Td ⊕ Ti) := Finite.of_equiv T eqv
  have _ : Finite Ti := Finite.of_injective (Sum.inr : Ti → Td ⊕ Ti) Sum.inr_injective
  let _ := Fintype.ofFinite T; let _ := Fintype.ofFinite Td; let _ := Fintype.ofFinite Ti
  rw [cycleAssigningPoly_eq_finsum_edgeSubset, cycleAssigningPoly_eq_finsum_edgeSubset,
    ← finsum_comp_equiv eqv.symm, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
  congr 1
  · exact Finset.sum_congr rfl fun S _ ↦ by
      change (-1 : Polynomial ℤ) ^ S.1.ncard * Polynomial.X ^ (G.restrict S.1).componentCount = _
      rw [deleteEdges_restrict_eq_restrict fun h ↦ (G.edgeSet_deleteEdges {e} ▸ S.2.1 h).2 rfl]
  · exact Finset.sum_congr rfl fun S _ ↦ by
      change (-1 : Polynomial ℤ) ^ (insert e S.1).ncard *
        Polynomial.X ^ (G.restrict (insert e S.1)).componentCount = _
      rw [ncard_insert_of_notMem (fun h ↦ (S.2.1 h).2 rfl)
        ((Set.toFinite E(G)).subset (S.2.1.trans sdiff_subset))]

private lemma sum_insert_mul_eq_neg_cycleAssigningPoly {V' : Type*} {G : Graph V E} [Finite E(G)]
    {e : E} (α : Assigning G) (H : Graph V' E) (β : Assigning H) (hE : E(H) = E(G) \ {e})
    (hcompat : ∀ S ⊆ E(G) \ {e},
      IsAlphaCompatible (G.restrict (insert e S)) (restrictAssigning restrict_le α) ↔
        IsAlphaCompatible (H.restrict S) (restrictAssigning restrict_le β))
    (c : Polynomial ℤ) (hcomp : ∀ S ⊆ E(G) \ {e},
      IsAlphaCompatible (H.restrict S) (restrictAssigning restrict_le β) →
      c * ((-1 : Polynomial ℤ) ^ (S.ncard + 1) *
          Polynomial.X ^ (G.restrict (insert e S)).componentCount) =
        -((-1 : Polynomial ℤ) ^ S.ncard * Polynomial.X ^ (H.restrict S).componentCount)) :
    c * (∑ᶠ S : {S : Set E // S ⊆ E(G) \ {e} ∧
        IsAlphaCompatible (G.restrict (insert e S)) (restrictAssigning restrict_le α)},
      (-1 : Polynomial ℤ) ^ (S.1.ncard + 1) *
        Polynomial.X ^ (G.restrict (insert e S.1)).componentCount) = -cycleAssigningPoly H β := by
  have _ : Finite E(H) := (hE ▸ (Set.toFinite E(G)).sdiff).to_subtype
  let TH := {S : Set E // S ⊆ E(H) ∧
    IsAlphaCompatible (H.restrict S) (restrictAssigning restrict_le β)}
  have _ : Finite TH := Finite.of_equiv _ (alphaCompatibleSpanningEquiv H β)
  let eqv : {S : Set E // S ⊆ E(G) \ {e} ∧
      IsAlphaCompatible (G.restrict (insert e S)) (restrictAssigning restrict_le α)} ≃ TH :=
    { toFun := fun S ↦ ⟨S.1, by rw [hE]; exact S.2.1, (hcompat S.1 S.2.1).mp S.2.2⟩
      invFun := fun S ↦
        ⟨S.1, by rw [← hE]; exact S.2.1, (hcompat S.1 (by rw [← hE]; exact S.2.1)).mpr S.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have _ := Finite.of_equiv _ eqv.symm
  rw [mul_finsum, cycleAssigningPoly_eq_finsum_edgeSubset, ← finsum_neg_distrib,
    ← finsum_comp_equiv eqv.symm]
  exact finsum_congr fun S ↦ hcomp S.1 (by rw [← hE]; exact S.2.1) S.2.2

private lemma isBridge_restrict_insert {G : Graph V E} {e : E} (hb : G.IsBridge e)
    {S : Set E} (heS : e ∉ S) : (G.restrict (insert e S)).IsBridge e := by
  obtain ⟨x, y, hxy, hnreach⟩ := isBridge_iff_exists_not_reachable_deleteEdges.mp hb
  refine isBridge_iff_exists_not_reachable_deleteEdges.mpr
    ⟨x, y, ⟨mem_insert e S, hxy⟩, fun hr ↦ hnreach (hr.mono ?_)⟩
  rw [Graph.restrict_insert_deleteEdges_singleton heS]
  exact ⟨subset_rfl, fun f a b ⟨hfS, hab⟩ ↦ ⟨hab, fun hfe ↦ heS (hfe ▸ hfS)⟩⟩

private lemma isAlphaCompatible_restrict_insert_iff {G : Graph V E} {e : E} {α : Assigning G}
    (hC0 : ∀ C : CycleSubgraph G, e ∈ E(C.1) → α C = 0) (S : Set E) :
    IsAlphaCompatible (G.restrict (insert e S)) (restrictAssigning restrict_le α) ↔
      IsAlphaCompatible (G.restrict S) (restrictAssigning restrict_le α) := by
  rw [isAlphaCompatible_restrict_iff_forall, isAlphaCompatible_restrict_iff_forall]
  refine ⟨fun hall C hCS ↦ hall C (hCS.trans (subset_insert e S)), fun hall C hCins ↦ ?_⟩
  by_cases heC : e ∈ E(C.1)
  · exact hC0 C heC
  · exact hall C fun f hf ↦ (mem_insert_iff.mp (hCins hf)).resolve_left fun hfe ↦ heC (hfe ▸ hf)

/-- **Deletion--Contraction Bridge Recurrence (`\label{DCF}`)**: if `e` is a bridge of `G`, then
`X * P(G, α; X) = (X - 1) * P(G - e, α_{G - e}; X)`. -/
theorem X_mul_cycleAssigningPoly_of_isBridge {G : Graph V E} [Finite V(G)] [Finite E(G)]
    {e : E} (hb : G.IsBridge e) (α : Assigning G) :
    Polynomial.X * cycleAssigningPoly G α =
      (Polynomial.X - 1) *
        cycleAssigningPoly (G.deleteEdges {e}) (deleteEdgeAssigning G e α) := by
  have he : e ∈ E(G) :=
    (isBridge_iff_exists_not_reachable_deleteEdges.mp hb).choose_spec.choose_spec.1.edge_mem
  rw [cycleAssigningPoly_split_edge he α, mul_add]
  have hmul := sum_insert_mul_eq_neg_cycleAssigningPoly α (G.deleteEdges {e})
    (deleteEdgeAssigning G e α) (G.edgeSet_deleteEdges {e})
    (fun S hSe ↦ (isAlphaCompatible_restrict_insert_iff (fun C heC ↦ by
      obtain ⟨_, _, _, hp, hpE⟩ :=
        G.cycleMatroid_isCircuit_iff.mp (isCycleSubgraph_iff_isCircuit.mp C.2).1
      exact (hb.notMem_edges_of_isCycle hp (by rw [← hpE] at heC; exact heC)).elim) S).trans
      (isAlphaCompatible_deleteEdges_restrict_iff e α hSe).symm)
    Polynomial.X fun S hSe _ ↦ by
      have heS : e ∉ S := fun h ↦ (hSe h).2 rfl
      have _ : Finite V(G.restrict (insert e S)) := by simpa using ‹Finite V(G)›
      have _ : Finite (G.restrict (insert e S)).ConnectedComponent := inferInstance
      have hcomp := (isBridge_restrict_insert hb heS).componentCount_deleteEdges
      rw [Graph.restrict_insert_deleteEdges_singleton heS,
        ← deleteEdges_restrict_eq_restrict heS] at hcomp
      rw [hcomp, pow_succ, pow_succ]; ring
  rw [hmul]; ring

/-- **Tension-Polynomial Bridge Formula (`\label{DCF}`)**: if `e` is a bridge of `G`, then
`P(G, α; X) = (X - 1) * X ^ c(G) * τ(G - e, α_{G - e}; X)`. -/
theorem cycleAssigningPoly_of_isBridge_eq_mul_tensionAssigningPoly {G : Graph V E}
    [Finite V(G)] [Finite E(G)] {e : E} (hb : G.IsBridge e) (α : Assigning G) :
    cycleAssigningPoly G α = (Polynomial.X - 1) * Polynomial.X ^ G.componentCount *
      tensionAssigningPoly (G.deleteEdges {e}) (deleteEdgeAssigning G e α) := by
  have _ : Finite V(G.deleteEdges {e}) := by rw [vertexSet_deleteEdges]; infer_instance
  refine mul_left_cancel₀ Polynomial.X_ne_zero ?_
  rw [X_mul_cycleAssigningPoly_of_isBridge hb α,
    cycleAssigningPoly_eq_X_pow_mul_tensionAssigningPoly, hb.componentCount_deleteEdges, pow_succ]
  ring

/-- **Field Evaluation Bridge Formula (`\label{DCF}`)**: for any field `K` and nonzero `k : K`,
`P(G, α; k) = ((k - 1) / k) * P(G - e, α_{G - e}; k)` whenever `e` is a bridge of `G`. -/
theorem eval_map_cycleAssigningPoly_of_isBridge {K : Type*} [Field K] {G : Graph V E}
    [Finite V(G)] [Finite E(G)] {e : E} (hb : G.IsBridge e) (α : Assigning G)
    {k : K} (hk : k ≠ 0) :
    ((cycleAssigningPoly G α).map (Int.castRingHom K)).eval k =
      ((k - 1) / k) * ((cycleAssigningPoly (G.deleteEdges {e})
        (deleteEdgeAssigning G e α)).map (Int.castRingHom K)).eval k := by
  have h := congrArg (fun p ↦ (p.map (Int.castRingHom K)).eval k)
    (X_mul_cycleAssigningPoly_of_isBridge hb α)
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one] at h
  rw [← mul_div_cancel_left₀ (((cycleAssigningPoly G α).map (Int.castRingHom K)).eval k) hk, h]
  ring

/-- **Deletion--Contraction Loop Formula (`\label{DCF}`)**: if `h : G.IsLoopAt e v`, then
`P(G, α; X) = (α (loopCycleSubgraph h) : ℤ) • P(G - e, α_{G - e}; X)` (equals `0` if `α = 0` on
the loop, and `P(G - e, α_{G - e}; X)` if `α = 1` on the loop). -/
theorem cycleAssigningPoly_of_isLoopAt {G : Graph V E} [Finite E(G)]
    {e : E} {v : V} (hl : G.IsLoopAt e v) (α : Assigning G) :
    cycleAssigningPoly G α = ((α (loopCycleSubgraph hl) : ℕ) : ℤ) •
      cycleAssigningPoly (G.deleteEdges {e}) (deleteEdgeAssigning G e α) := by
  rw [cycleAssigningPoly_split_edge hl.edge_mem α]
  by_cases hα0 : α (loopCycleSubgraph hl) = 0
  · have hneg := sum_insert_mul_eq_neg_cycleAssigningPoly α (G.deleteEdges {e})
      (deleteEdgeAssigning G e α) (G.edgeSet_deleteEdges {e})
      (fun S hSe ↦ (isAlphaCompatible_restrict_insert_iff (fun C heC ↦ by
        have hEq := (singleton_isCircuit.mpr (G.cycleMatroid_isLoop_iff_exists_isLoopAt.mpr
          ⟨v, hl⟩)).eq_of_subset_isCircuit (isCycleSubgraph_iff_isCircuit.mp C.2).1
          (singleton_subset_iff.mpr heC)
        exact (CycleSubgraph.ext_edgeSet (by rw [← hEq, edgeSet_loopCycleSubgraph]) :
          C = loopCycleSubgraph hl) ▸ hα0) S).trans
        (isAlphaCompatible_deleteEdges_restrict_iff e α hSe).symm)
      1 fun S hSe _ ↦ by
        have heS : e ∉ S := fun h ↦ (hSe h).2 rfl
        have hcomp := (G.restrict (insert e S)).componentCount_deleteEdges_of_not_isBridge
          (Graph.IsLoopAt.not_isBridge ⟨mem_insert e S, hl⟩)
        rw [Graph.restrict_insert_deleteEdges_singleton heS,
          ← deleteEdges_restrict_eq_restrict heS] at hcomp
        rw [hcomp, one_mul, pow_succ]; ring
    rw [one_mul] at hneg; rw [hneg, hα0]; simp
  · have hα1 : α (loopCycleSubgraph hl) = 1 := by have := (α (loopCycleSubgraph hl)).2; omega
    have _ : IsEmpty {S : Set E // S ⊆ E(G) \ {e} ∧
        IsAlphaCompatible (G.restrict (insert e S)) (restrictAssigning restrict_le α)} :=
      ⟨fun S ↦ by
        have hc := isAlphaCompatible_restrict_iff_forall.mp S.2.2 (loopCycleSubgraph hl)
          (by rw [edgeSet_loopCycleSubgraph, singleton_subset_iff]; exact mem_insert e S.1)
        simp [hα1] at hc⟩
    rw [finsum_of_isEmpty, add_zero, hα1]; simp

/-- Loop specialization of Theorem 2.5 when `α (loopCycleSubgraph h) = 0`. -/
theorem cycleAssigningPoly_of_isLoopAt_eq_zero {G : Graph V E} [Finite E(G)]
    {e : E} {v : V} (hl : G.IsLoopAt e v) {α : Assigning G}
    (h0 : α (loopCycleSubgraph hl) = 0) : cycleAssigningPoly G α = 0 := by
  rw [cycleAssigningPoly_of_isLoopAt hl α, h0]; simp

/-- Loop specialization of Theorem 2.5 when `α (loopCycleSubgraph h) = 1`. -/
theorem cycleAssigningPoly_of_isLoopAt_eq_one {G : Graph V E} [Finite E(G)]
    {e : E} {v : V} (hl : G.IsLoopAt e v) {α : Assigning G}
    (h1 : α (loopCycleSubgraph hl) = 1) :
    cycleAssigningPoly G α =
      cycleAssigningPoly (G.deleteEdges {e}) (deleteEdgeAssigning G e α) := by
  rw [cycleAssigningPoly_of_isLoopAt hl α, h1]; simp

/-- Field evaluation form of Theorem 2.5 for a loop edge `h : G.IsLoopAt e v`. -/
theorem eval_map_cycleAssigningPoly_of_isLoopAt {K : Type*} [Field K] {G : Graph V E}
    [Finite E(G)] {e : E} {v : V} (hl : G.IsLoopAt e v) (α : Assigning G)
    (k : K) :
    ((cycleAssigningPoly G α).map (Int.castRingHom K)).eval k =
      ((α (loopCycleSubgraph hl) : ℕ) : K) *
        ((cycleAssigningPoly (G.deleteEdges {e}) (deleteEdgeAssigning G e α)).map
          (Int.castRingHom K)).eval k := by
  simpa using congrArg (fun p ↦ (p.map (Int.castRingHom K)).eval k)
    (cycleAssigningPoly_of_isLoopAt hl α)

private lemma contractEdges_restrict_reachable_iff {G : Graph V E} {e : E}
    {S : Set E} (heS : e ∉ S) {x y : V} (hx : x ∈ V(G)) :
    ((G.contractEdges {e}).restrict S).Reachable (G.contractProj {e} x) (G.contractProj {e} y) ↔
      (G.restrict (insert e S)).Reachable x y := by
  have hle_e : G.restrict {e} ≤ G.restrict (insert e S) :=
    G.restrict_mono_right (singleton_subset_iff.mpr (mem_insert e S))
  constructor
  · intro hr; obtain ⟨-, ⟨q⟩⟩ := reachable_def.mp hr; clear hr
    have hlift : ∀ {u v} (w : ((G.contractEdges {e}).restrict S).Walk u v) {a b : V},
        a ∈ V(G) → G.contractProj {e} a = u → G.contractProj {e} b = v →
          (G.restrict (insert e S)).Reachable a b := fun w ↦ by
      induction w with
      | nil => intro a b ha hau hbv; exact
          ((G.contractProj_eq_iff_reachable_restrict ha).mp (hau.trans hbv.symm)).mono hle_e
      | @cons u m v f hf _ ih =>
        intro a₀ b₀ ha₀ ha₀u hb₀v
        obtain ⟨hfS, x₁, y₁, hx₁y₁, -, hx₁u, hy₁m⟩ := by
          simpa only [restrict_isLink, contractEdges_isLink] using hf
        exact (((G.contractProj_eq_iff_reachable_restrict ha₀).mp
          (ha₀u.trans hx₁u.symm)).mono hle_e).trans
          ((IsLink.reachable (G := G.restrict (insert e S)) (e := f)
            (by rw [restrict_isLink]; exact ⟨mem_insert_of_mem e hfS, hx₁y₁⟩)).trans
            (ih hx₁y₁.right_mem hy₁m hb₀v))
    exact hlift q hx rfl rfl
  · intro hr; obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hr; clear hr
    induction p with
    | nil => exact Reachable.refl (by simp [mem_image_of_mem _ hx])
    | @cons a b _ f hf _ ih =>
      rcases mem_insert_iff.mp hf.1 with hfe | hfS
      · rw [(G.contractProj_eq_iff_reachable_restrict hf.2.left_mem).mpr
          (IsLink.reachable (e := f) (by rw [restrict_isLink]; exact ⟨hfe, hf.2⟩))]
        exact ih hf.2.right_mem
      · exact (IsLink.reachable (⟨hfS, (G.contractEdges_isLink {e} f _ _).mpr
          ⟨a, b, hf.2, fun h ↦ heS (h ▸ hfS), rfl, rfl⟩⟩ :
          ((G.contractEdges {e}).restrict S).IsLink f _ _)).trans (ih hf.2.right_mem)

private lemma componentCount_contractEdges_restrict {G : Graph V E} {e : E}
    {S : Set E} (heS : e ∉ S) :
    ((G.contractEdges {e}).restrict S).componentCount =
      (G.restrict (insert e S)).componentCount := by
  let H' := (G.contractEdges {e}).restrict S; let H := G.restrict (insert e S)
  have memH' {v} (hv : v ∈ V(G)) : G.contractProj {e} v ∈ V(H') := by
    simpa [H', vertexSet_restrict, vertexSet_contractEdges] using mem_image_of_mem _ hv
  let φ : H.ConnectedComponent → H'.ConnectedComponent := fun K ↦
    H'.connectedComponentOf (G.contractProj {e} K.property.nonempty.some)
      (memH' (by simpa [H] using K.property.le.vertexSet_mono K.property.nonempty.some_mem))
  have hφ : Function.Bijective φ := by
    refine ⟨fun K₁ K₂ heq ↦ ?_, fun K' ↦ ?_⟩
    · have hr (K : H.ConnectedComponent) : K.property.nonempty.some ∈ V(H) :=
        K.property.le.vertexSet_mono K.property.nonempty.some_mem
      have hrG (K : H.ConnectedComponent) : K.property.nonempty.some ∈ V(G) := by
        simpa [H] using hr K
      rw [K₁.eq_connectedComponentOf K₁.property.nonempty.some_mem,
        K₂.eq_connectedComponentOf K₂.property.nonempty.some_mem,
        H.connectedComponentOf_eq_connectedComponentOf_iff (hr K₁) (hr K₂)]
      exact (contractEdges_restrict_reachable_iff (G := G) heS (hrG K₁)).mp
        ((H'.connectedComponentOf_eq_connectedComponentOf_iff (memH' (hrG K₁))
          (memH' (hrG K₂))).mp heq)
    · obtain ⟨x, hxG, hxq⟩ : K'.property.nonempty.some ∈ G.contractProj {e} '' V(G) := by
        simpa [H'] using K'.property.le.vertexSet_mono K'.property.nonempty.some_mem
      have hxH : x ∈ V(H) := by simpa [H] using hxG
      let K := H.connectedComponentOf x hxH
      have hKG : K.property.nonempty.some ∈ V(G) := by
        simpa [H] using K.property.le.vertexSet_mono K.property.nonempty.some_mem
      refine ⟨K, ?_⟩
      rw [K'.eq_connectedComponentOf K'.property.nonempty.some_mem]; dsimp only [φ]
      rw [H'.connectedComponentOf_eq_connectedComponentOf_iff (memH' hKG)
        (K'.property.le.vertexSet_mono K'.property.nonempty.some_mem), ← hxq]
      exact (contractEdges_restrict_reachable_iff (G := G) heS hKG).mpr
        ((K.property.connected.reachable (H.mem_vertexSet_connectedComponentOf_self hxH)
          K.property.nonempty.some_mem).mono K.property.le).symm
  rw [componentCount_def, componentCount_def, Nat.card_congr (Equiv.ofBijective φ hφ)]

/-- **Deletion--Contraction Link Formula (`\label{DCF}`)**: if `α` is admissible on `G` and
`e ∈ E(G)` is a non-loop edge, then
`P(G, α; X) = P(G - e, α_{G - e}; X) - P(G / e, α_{G / e}; X)`. -/
theorem cycleAssigningPoly_eq_delete_sub_contract {G : Graph V E} [Finite E(G)]
    {e : E} (he : e ∈ E(G)) (hnl : ∀ v, ¬ G.IsLoopAt e v) {α : Assigning G}
    (hα : IsAdmissible G α) :
    cycleAssigningPoly G α =
      cycleAssigningPoly (G.deleteEdges {e}) (deleteEdgeAssigning G e α) -
        cycleAssigningPoly (G.contractEdges {e}) (contractEdgeAssigning G e α) := by
  obtain ⟨D, A, _, _, hA⟩ := (isAdmissible_def G α).mp hα
  obtain ⟨f, hf, hf0⟩ := exists_inducedAssigning_eq_and_eq_zero_at_edge hA he hnl
  have hα_c : contractEdgeAssigning G e α = inducedAssigning (G.contractEdges {e})
      (contractOrientation D e) (fun x ↦ f ⟨x.1, mem_edgeSet_contract.1⟩) := by
    rw [inducedAssigning_contractEdges_eq D he f (fun _ ↦ hf0), hf]
  rw [cycleAssigningPoly_split_edge he α]
  have hneg := sum_insert_mul_eq_neg_cycleAssigningPoly α (G.contractEdges {e})
    (contractEdgeAssigning G e α) (G.edgeSet_contractEdges {e})
    (fun S hSe ↦ by
      rw [hα_c, ← hf]
      exact isAlphaCompatible_restrict_insert_iff_contract D he f hf0 fun h ↦ (hSe h).2 rfl)
    1 fun S hSe _ ↦ by
      rw [componentCount_contractEdges_restrict fun h ↦ (hSe h).2 rfl, one_mul, pow_succ]; ring
  rw [one_mul] at hneg; rw [hneg, sub_eq_add_neg]

/-- Field evaluation form of Theorem 2.5 for a non-loop edge `e ∈ E(G)`. -/
theorem eval_map_cycleAssigningPoly_eq_delete_sub_contract {K : Type*} [Field K] {G : Graph V E}
    [Finite E(G)] {e : E} (he : e ∈ E(G)) (hnl : ∀ v, ¬ G.IsLoopAt e v)
    {α : Assigning G} (hα : IsAdmissible G α) (k : K) :
    ((cycleAssigningPoly G α).map (Int.castRingHom K)).eval k =
      ((cycleAssigningPoly (G.deleteEdges {e}) (deleteEdgeAssigning G e α)).map
          (Int.castRingHom K)).eval k -
        ((cycleAssigningPoly (G.contractEdges {e}) (contractEdgeAssigning G e α)).map
          (Int.castRingHom K)).eval k := by
  simpa using congrArg (fun p ↦ (p.map (Int.castRingHom K)).eval k)
    (cycleAssigningPoly_eq_delete_sub_contract he hnl hα)

end DeletionContraction

end Papers.arxiv_2409_12404
