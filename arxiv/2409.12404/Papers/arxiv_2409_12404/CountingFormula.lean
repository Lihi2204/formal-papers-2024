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

public import Papers.arxiv_2409_12404.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Abel

/-!
# Coboundary Characterization, Counting Formula, and Admissible Extension

Section 2 (coboundary potential characterization, M\"obius inversion, Counting Formula, and
spanning-forest extension) of `arXiv:2409.12404` (`Houshan Fu`, *Polynomials counting group
colorings in graphs*) on top of `Papers.arxiv_2409_12404.Defs` under standard Lean axioms.

## Main declarations

* Coboundary (`Coboundary`): `inducedAssigning_restrict`,
  `inducedAssigning_eq_zero_iff_exists_coboundary`, `coboundarySolutionSet`,
  `coboundarySolutionSet_def`, `mem_coboundarySolutionSet_iff`,
  `coboundarySolutionSet_nonempty_iff`, `eq_of_walk_coboundary_zero`,
  `ncard_coboundarySolutionSet_of_isAlphaCompatible`, `ncard_coboundarySolutionSet_eq_zero`.
* Counting (`CountingFormula`): `mobiusInversion_subset`, `mobiusInversion_empty`,
  `cycleAssigningPoly_eq_sum_powerset`, `groupColoringCount_eq_eval_cycleAssigningPoly`,
  `groupColoringCount_eq_finsum`, `cycleAssigningPoly_eval_eq_groupColoringCount`,
  `isAdmissible_iff_forall_orientation`, `isAdmissible_iff_exists`,
  `groupColoringCount_eq_of_inducedAssigning_eq`.
* Extension (`AdmissibleExtension`): `isEmpty_cycleSubgraph_of_isForest`,
  `exists_inducedAssigning_eq_and_eqOn_spanningForest`.

## Source correspondence

`Manuscript.tex` (`arXiv:2409.12404`, lines 323--417):
Subset Möbius inversion (`mobiusInversion_subset`, `mobiusInversion_empty`);
Theorem 2.1, Theorem 2.2, and Corollary 2.3 (`inducedAssigning_eq_zero_iff_exists_coboundary`,
`coboundarySolutionSet`, `groupColoringCount_eq_eval_cycleAssigningPoly`,
`cycleAssigningPoly_eval_eq_groupColoringCount`, `isAdmissible_iff_exists`,
`groupColoringCount_eq_of_inducedAssigning_eq`);
Lemma 2.4 (`exists_inducedAssigning_eq_and_eqOn_spanningForest`).
-/

public section

namespace Papers.arxiv_2409_12404

open Graph Set Polynomial Matroid
open scoped Graph BigOperators Matroid

universe u v

/-! ### Walk Potentials and Coboundary Characterization (Kochol 2002 Prop 2.2) -/

section Coboundary

variable {V : Type u} {E : Type v}

private lemma fin2_eq_of_eq_zero_iff {a b : Fin 2} (h : a = 0 ↔ b = 0) : a = b := by
  have ha := a.2; have hb := b.2; simp only [Fin.ext_iff, Fin.val_zero] at h ⊢; omega

private noncomputable def stepSign {G : Graph V E} (D : G.Orientation) (e : E) (x z : V)
    (he : e ∈ E(G)) : ℤ := by
  classical
  exact if (D.tail ⟨e, he⟩).1 = x ∧ (D.head ⟨e, he⟩).1 = z then 1 else -1

private noncomputable def walkSignedSum {A : Type*} [AddCommGroup A] {G : Graph V E}
    (D : G.Orientation) (f : E(G) → A) : {x y : V} → G.Walk x y → A
  | _, _, .nil => 0
  | x, _, .cons (y := z) e h p =>
      stepSign D e x z h.edge_mem • f ⟨e, h.edge_mem⟩ + walkSignedSum D f p

private lemma walkSignedSum_copy {A : Type*} [AddCommGroup A] {G : Graph V E}
    (D : G.Orientation) (f : E(G) → A) {x y x' y' : V} (p : G.Walk x y)
    (hx : x = x') (hy : y = y') : walkSignedSum D f (p.copy hx hy) = walkSignedSum D f p := by
  subst hx; subst hy; rw [Walk.copy_rfl_rfl]

private lemma walkSignedSum_append {A : Type*} [AddCommGroup A] {G : Graph V E}
    (D : G.Orientation) (f : E(G) → A) {x y z : V} (p : G.Walk x y) (q : G.Walk y z) :
    walkSignedSum D f (p.append q) = walkSignedSum D f p + walkSignedSum D f q := by
  induction p with
  | nil => simp [walkSignedSum]
  | cons _ _ _ ih => simp [walkSignedSum, ih, add_assoc]

private lemma hasFiniteSupport_cycleChain_smul {A : Type*} [AddCommGroup A] {G : Graph V E}
    (D : G.Orientation) (C : CycleSubgraph G) (g : E(G) → A) :
    Function.HasFiniteSupport fun e : E(G) ↦ cycleChain G D C e • g e :=
  (hasFiniteSupport_cycleChain G D C).subset fun _ he h0 ↦ he (by simp [h0])

/-- Restriction of an induced cycle assigning `inducedAssigning G D f` along a subgraph inclusion
`H ≤ G` equals `inducedAssigning H (D.restrict hHG) (f ∘ Set.inclusion hHG.edgeSet_mono)`. -/
theorem inducedAssigning_restrict {A : Type*} [AddCommGroup A] {G H : Graph V E}
    (hHG : H ≤ G) (D : G.Orientation) (f : E(G) → A) :
    inducedAssigning H (D.restrict hHG) (fun e ↦ f (Set.inclusion hHG.edgeSet_mono e)) =
      restrictAssigning hHG (inducedAssigning G D f) := by
  classical
  funext C
  let CG := CycleSubgraph.ofSubgraph hHG C
  let ηH := cycleChain H (D.restrict hHG) C
  let η : E(G) → ℤ := fun e ↦ if he : e.1 ∈ E(H) then ηH ⟨e.1, he⟩ else 0
  let sH := (hasFiniteSupport_cycleChain H (D.restrict hHG) C).toFinset
  let ι : E(H) ↪ E(G) := ⟨Set.inclusion hHG.edgeSet_mono, Set.inclusion_injective _⟩
  have hsH : Function.support ηH ⊆ sH := fun _ he ↦ (Finite.mem_toFinset _).mpr he
  have hsupp_η : Function.support η ⊆ sH.map ι := fun e he ↦ by
    by_cases heH : e.1 ∈ E(H)
    · exact Finset.mem_coe.mpr (Finset.mem_map.mpr
        ⟨⟨e.1, heH⟩, hsH (by simpa [η, heH] using he), Subtype.ext rfl⟩)
    · exact absurd (by simp [η, heH]) he
  have hCE : E(CG.1) = E(C.1) := congrArg Graph.edgeSet (CycleSubgraph.coe_ofSubgraph hHG C)
  have hhe (e : E(H)) : (D.head (ι e)).1 = ((D.restrict hHG).head e).1 :=
    (D.coe_restrict_head hHG e).symm
  have hte (e : E(H)) : (D.tail (ι e)).1 = ((D.restrict hHG).tail e).1 :=
    (D.coe_restrict_tail hHG e).symm
  have hη : η = cycleChain G D CG ∨ η = -cycleChain G D CG := by
    refine eq_or_eq_neg_cycleChain D CG (fun e ↦ ?_) (fun e he ↦ ?_) fun v ↦ ?_
    · rw [hCE]; by_cases heH : e.1 ∈ E(H)
      · have hnz := (cycleChain_ne_zero_iff (G := H) (D := D.restrict hHG) (C := C)
          (e := ⟨e.1, heH⟩)).not.symm
        simp only [η, heH, ↓reduceDIte]; rwa [not_ne_iff] at hnz
      · simp only [η, heH, ↓reduceDIte]
        exact ⟨fun _ ↦ trivial, fun _ hC ↦ (heH (C.2.le.edgeSet_mono hC)).elim⟩
    · rw [hCE] at he; have heH : e.1 ∈ E(H) := C.2.le.edgeSet_mono he
      simpa [η, heH] using cycleChain_mem_signs (D := D.restrict hHG) (e := ⟨e.1, heH⟩) he
    · rw [finsum_eq_sum_of_support_subset _ fun _ he ↦ hsupp_η fun h0 ↦ he (by simp [h0]),
        Finset.sum_map]
      by_cases hvH : v.1 ∈ V(H)
      · have hcongr : ∑ e ∈ sH, incidenceEntry G D v (ι e) * η (ι e) =
            ∑ e ∈ sH, incidenceEntry H (D.restrict hHG) ⟨v.1, hvH⟩ e * ηH e :=
          Finset.sum_congr rfl fun e _ ↦ by
            rw [show η (ι e) = ηH e by simp [η, ι, e.2], incidenceEntry_def, incidenceEntry_def]
            simp only [Subtype.ext_iff, hhe e, hte e]
        rw [hcongr,
          ← finsum_eq_sum_of_support_subset _ fun _ he ↦ hsH fun h0 ↦ he (by simp [h0])]
        exact sum_incidenceEntry_mul_cycleChain H (D.restrict hHG) C ⟨v.1, hvH⟩
      · exact Finset.sum_eq_zero fun e _ ↦ by
          have hnh : v ≠ D.head (ι e) := fun hh ↦ hvH (by
            rw [congrArg Subtype.val hh, hhe e]; exact ((D.restrict hHG).head e).2)
          have hnt : v ≠ D.tail (ι e) := fun ht ↦ hvH (by
            rw [congrArg Subtype.val ht, hte e]; exact ((D.restrict hHG).tail e).2)
          simp [incidenceEntry_def, hnh, hnt]
  have hsum_eq : (∑ᶠ e : E(H), ηH e • f (Set.inclusion hHG.edgeSet_mono e)) =
      ∑ᶠ e : E(G), η e • f e := by
    rw [finsum_eq_sum_of_support_subset _ fun _ he ↦ hsH fun h0 ↦ he (by simp [h0]),
      finsum_eq_sum_of_support_subset _ fun _ he ↦ hsupp_η fun h0 ↦ he (by simp [h0]),
      Finset.sum_map]
    exact Finset.sum_congr rfl fun e _ ↦ by simp [η, ι, e.2]
  refine fin2_eq_of_eq_zero_iff ?_
  rw [restrictAssigning_apply, inducedAssigning_eq_zero_iff, hsum_eq,
    finsum_smul_eq_zero_iff_inducedAssigning_eq_zero hη]

private lemma finsum_cycleChain_coboundary_eq_zero {A : Type*} [AddCommGroup A]
    {G : Graph V E} (D : G.Orientation) (C : CycleSubgraph G) (c : V(G) → A) :
    (∑ᶠ e : E(G), cycleChain G D C e • (c (D.head e) - c (D.tail e))) = 0 := by
  classical
  let sE := (hasFiniteSupport_cycleChain G D C).toFinset
  let sV := sE.biUnion fun e ↦ {D.head e, D.tail e}
  have hsE : Function.support (cycleChain G D C) ⊆ sE := fun _ he ↦ (Finite.mem_toFinset _).mpr he
  rw [finsum_eq_sum_of_support_subset _ fun _ he ↦ hsE fun h0 ↦ he (by simp [h0])]
  have hrew : ∀ e ∈ sE, cycleChain G D C e • (c (D.head e) - c (D.tail e)) =
      ∑ v ∈ sV, (incidenceEntry G D v e * cycleChain G D C e) • c v := fun e he ↦ by
    have hv_mem {w} (hw : w ∈ ({D.head e, D.tail e} : Finset V(G))) : w ∈ (sV : Set V(G)) :=
      Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨e, he, hw⟩)
    rw [← finsum_incidenceEntry_smul G D c e, finsum_eq_sum_of_support_subset _ (s := sV)
      fun v hv ↦ by
        by_contra hnot
        have hnh : v ≠ D.head e := fun h ↦ hnot (hv_mem (by simp [h]))
        have hnt : v ≠ D.tail e := fun h ↦ hnot (hv_mem (by simp [h]))
        exact hv (by simp [incidenceEntry_def, hnh, hnt]), Finset.smul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [mul_comm, ← mul_smul]
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  rw [← Finset.sum_smul, ← finsum_eq_sum_of_support_subset _
    fun _ he ↦ hsE fun h0 ↦ he (by simp [h0]), sum_incidenceEntry_mul_cycleChain, zero_smul]

/-- **Coboundary Potential Theorem (Kochol 2002, Proposition 2.2)**: an edge map `f : E(G) → A`
induces the zero cycle assigning `inducedAssigning G D f = 0` if and only if `f` is the coboundary
`e ↦ c (D.head e) - c (D.tail e)` of a vertex coloring `c : V(G) → A`. -/
theorem inducedAssigning_eq_zero_iff_exists_coboundary {A : Type*} [AddCommGroup A]
    {G : Graph V E} (D : G.Orientation) (f : E(G) → A) :
    inducedAssigning G D f = 0 ↔
      ∃ c : V(G) → A, ∀ e : E(G), c (D.head e) - c (D.tail e) = f e := by
  classical
  constructor
  · intro h0
    obtain ⟨T, hT⟩ := G.exists_isSpanningForest
    let root : T.ConnectedComponent → V := fun K ↦ K.property.nonempty.some
    let KOf (v : V(G)) := T.connectedComponentOf v.1 (hT.vertexSet_eq.symm ▸ v.2)
    have hpath_ex (v : V(G)) : ∃ p : T.Walk (root (KOf v)) v.1, p.IsPath :=
      (((KOf v).property.connected.reachable (KOf v).property.nonempty.some_mem
        (T.mem_vertexSet_connectedComponentOf_self _)).mono (KOf v).property.le).exists_isPath
    let pathOf (v : V(G)) : T.Walk (root (KOf v)) v.1 := (hpath_ex v).choose
    let c : V(G) → A := fun v ↦ walkSignedSum D f ((pathOf v).mapLe hT.le)
    have htree_edge : ∀ e : E(G), e.1 ∈ E(T) → c (D.head e) - c (D.tail e) = f e := by
      intro e heT; let u := D.tail e; let v := D.head e
      have huT : u.1 ∈ V(T) := hT.vertexSet_eq.symm ▸ u.2
      have hvT : v.1 ∈ V(T) := hT.vertexSet_eq.symm ▸ v.2
      have huvT : T.IsLink e.1 u.1 v.1 := (hT.le.isLink_iff heT).mpr (D.isLink e)
      have huv_ne : u.1 ≠ v.1 := fun heq ↦ hT.isForest.loopless.not_isLoopAt e.1 u.1 (heq ▸ huvT)
      let pu : T.Walk (root (KOf v)) u.1 := (pathOf u).copy (congrArg root
        ((T.connectedComponentOf_eq_connectedComponentOf_iff huT hvT).mpr huvT.reachable)) rfl
      have hpu_path : pu.IsPath := (Walk.isPath_copy _ _ _).mpr (hpath_ex u).choose_spec
      have hmap_copy : ∀ {a b a' b' : V} (q : T.Walk a b) (ha : a = a') (hb : b = b'),
          (q.copy ha hb).mapLe hT.le = (q.mapLe hT.le).copy ha hb := fun _ ha hb ↦ by
        subst ha; subst hb; rw [Walk.copy_rfl_rfl, Walk.copy_rfl_rfl]
      have hcu : c u = walkSignedSum D f (pu.mapLe hT.le) := by
        dsimp only [c, pu]; rw [hmap_copy, walkSignedSum_copy]
      change c v - c u = f e
      by_cases hv_mem : v.1 ∈ pu.support
      · have htake : pu.takeUntil v.1 hv_mem = pathOf v :=
          hT.isForest.eq_of_isPath (hpu_path.takeUntil hv_mem) (hpath_ex v).choose_spec
        have hdrop : pu.dropUntil v.1 hv_mem = huvT.symm.toWalk :=
          hT.isForest.eq_of_isPath (hpu_path.dropUntil hv_mem)
            (huvT.symm.isPath_toWalk_iff.mpr huv_ne.symm)
        have hpu_eq : pu = (pathOf v).append huvT.symm.toWalk := by
          rw [← htake, ← hdrop, pu.takeUntil_append_dropUntil hv_mem]
        rw [show c v = walkSignedSum D f ((pathOf v).mapLe hT.le) from rfl, hcu, hpu_eq,
          Walk.mapLe_append, walkSignedSum_append, huvT.symm.mapLe_toWalk hT.le,
          (huvT.symm.mono hT.le).toWalk_eq_cons]
        have hns : ¬ ((D.tail e).1 = v.1 ∧ (D.head e).1 = u.1) := fun ⟨h1, _⟩ ↦ huv_ne h1
        simp [walkSignedSum, stepSign, hns]
      · have hpv_eq : pathOf v = pu.append huvT.toWalk := hT.isForest.eq_of_isPath
          (hpath_ex v).choose_spec (by
            rw [Walk.isPath_def, Walk.support_append, huvT.support_toWalk, List.tail_cons]
            exact hpu_path.support_nodup.append (List.nodup_singleton v.1)
              fun a ha hb ↦ hv_mem ((List.mem_singleton.mp hb) ▸ ha))
        rw [show c v = walkSignedSum D f ((pathOf v).mapLe hT.le) from rfl, hcu, hpv_eq,
          Walk.mapLe_append, walkSignedSum_append, huvT.mapLe_toWalk hT.le,
          (huvT.mono hT.le).toWalk_eq_cons]
        have hs : (D.tail e).1 = u.1 ∧ (D.head e).1 = v.1 := ⟨rfl, rfl⟩
        simp [walkSignedSum, stepSign, hs]
    let f' : E(G) → A := fun e ↦ f e - (c (D.head e) - c (D.tail e))
    have hf'0 : inducedAssigning G D f' = 0 := funext fun C ↦ by
      rw [show (0 : Assigning G) C = 0 from rfl, inducedAssigning_eq_zero_iff,
        finsum_congr fun g ↦ smul_sub (cycleChain G D C g) (f g) _,
        finsum_sub_distrib (hasFiniteSupport_cycleChain_smul D C f)
          (hasFiniteSupport_cycleChain_smul D C _),
        finsum_cycleChain_coboundary_eq_zero, sub_zero, ← inducedAssigning_eq_zero_iff, h0]; rfl
    refine ⟨c, fun e ↦ (sub_eq_zero.mp ?_).symm⟩; change f' e = 0
    by_cases heT : e.1 ∈ E(T)
    · simp [f', htree_edge e heT]
    · by_cases hth : (D.tail e).1 = (D.head e).1
      · have hl : G.IsLoopAt e.1 (D.tail e).1 := isLink_self_iff.mp (hth ▸ D.isLink e)
        have heq0 : inducedAssigning G D f' (loopCycleSubgraph hl) = 0 := by rw [hf'0]; rfl
        rw [inducedAssigning_eq_zero_iff, finsum_eq_single _ e fun g hne ↦ by
          rw [cycleChain_apply_of_notMem (by
            rw [edgeSet_loopCycleSubgraph]; exact fun h ↦ hne (Subtype.ext h)), zero_smul],
          cycleChain_loopCycleSubgraph_self D hl, one_smul] at heq0
        exact heq0
      · obtain ⟨w, hw⟩ := (hT.reachable_iff.mpr (D.isLink e).symm.reachable).exists_isPath
        let cy := Walk.cons e.1 (D.isLink e) (w.mapLe hT.le)
        have hcy : cy.IsCycle := (Walk.cons_isCycle_iff _ (D.isLink e) _).mpr
          ⟨(Walk.isPath_mapLe hT.le w).mpr hw,
            by rw [Walk.edges_mapLe_eq_edges]; exact fun h ↦ heT (w.edges_subset_edgeSet h)⟩
        let C : CycleSubgraph G := (cycleSubgraphCircuitEquiv G).symm ⟨{g | g ∈ cy.edges},
          G.cycleMatroid_isCircuit_iff.mpr ⟨(D.tail e).1, (D.tail e).2, cy, hcy, rfl⟩⟩
        have hCE : E(C.1) = {g | g ∈ cy.edges} := cycleSubgraphCircuitEquiv_symm_apply G _
        have heq0 : inducedAssigning G D f' C = 0 := by rw [hf'0]; rfl
        rw [inducedAssigning_eq_zero_iff, finsum_eq_single _ e fun g hne ↦ by
          by_cases hgC : g.1 ∈ E(C.1)
          · have hgw : g.1 ∈ w.edges := by
              rw [hCE, mem_ofPred_eq, Walk.edges_cons, List.mem_cons,
                Walk.edges_mapLe_eq_edges] at hgC
              exact hgC.resolve_left fun hge ↦ hne (Subtype.ext hge)
            rw [show f' g = 0 by simp [f', htree_edge g (w.edges_subset_edgeSet hgw)], smul_zero]
          · rw [cycleChain_apply_of_notMem hgC, zero_smul]] at heq0
        rcases cycleChain_mem_signs (D := D)
          (by rw [hCE, mem_ofPred_eq]; simp [cy] : e.1 ∈ E(C.1)) with h1 | h1 <;>
          simpa [h1] using heq0
  · rintro ⟨c, hc⟩; funext C
    rw [show (0 : Assigning G) C = 0 from rfl, inducedAssigning_eq_zero_iff]
    simp_rw [← hc]; exact finsum_cycleChain_coboundary_eq_zero D C c

/-- The set $C_S(D(G), f; A)$ of vertex colorings `c : V(G) → A` satisfying the coboundary
equation `c (D.head e) - c (D.tail e) = f e` on all edges `e` with `e.1 ∈ S`. -/
def coboundarySolutionSet {A : Type*} [AddCommGroup A] (G : Graph V E) (D : G.Orientation)
    (f : E(G) → A) (S : Set E) : Set (V(G) → A) :=
  {c : V(G) → A | ∀ e : E(G), e.1 ∈ S → c (D.head e) - c (D.tail e) = f e}

lemma coboundarySolutionSet_def {A : Type*} [AddCommGroup A] (G : Graph V E) (D : G.Orientation)
    (f : E(G) → A) (S : Set E) :
    coboundarySolutionSet G D f S =
      {c : V(G) → A | ∀ e : E(G), e.1 ∈ S → c (D.head e) - c (D.tail e) = f e} := by rfl

@[simp, grind =] lemma mem_coboundarySolutionSet_iff {A : Type*} [AddCommGroup A]
    {G : Graph V E} {D : G.Orientation} {f : E(G) → A} {S : Set E} {c : V(G) → A} :
    c ∈ coboundarySolutionSet G D f S ↔
      ∀ e : E(G), e.1 ∈ S → c (D.head e) - c (D.tail e) = f e := by
  rw [coboundarySolutionSet_def, mem_ofPred_eq]

/-- `coboundarySolutionSet G D f S` is nonempty if and only if `G.restrict S` is compatible with
the restriction of `inducedAssigning G D f`. -/
lemma coboundarySolutionSet_nonempty_iff {A : Type*} [AddCommGroup A] {G : Graph V E}
    (D : G.Orientation) (f : E(G) → A) (S : Set E) :
    (coboundarySolutionSet G D f S).Nonempty ↔
      IsAlphaCompatible (G.restrict S)
        (restrictAssigning restrict_le (inducedAssigning G D f)) := by
  let H := G.restrict S; let D_H : H.Orientation := D.restrict restrict_le
  let fH : E(H) → A := fun e ↦ f (Set.inclusion restrict_le.edgeSet_mono e)
  have hiff : (coboundarySolutionSet G D f S).Nonempty ↔
      ∃ c : V(H) → A, ∀ e : E(H), c (D_H.head e) - c (D_H.tail e) = fH e := by
    refine ⟨fun ⟨c, hc⟩ ↦ ⟨fun v ↦ c ⟨v.1, restrict_le.vertexSet_mono v.2⟩, fun e ↦ ?_⟩,
      fun ⟨c, hc⟩ ↦ ⟨fun v ↦ c ⟨v.1, by simp [H, v.2]⟩, fun e heS ↦ ?_⟩⟩
    · have hh : (⟨(D_H.head e).1, restrict_le.vertexSet_mono (D_H.head e).2⟩ : V(G)) =
          D.head (Set.inclusion restrict_le.edgeSet_mono e) :=
        Subtype.ext (D.coe_restrict_head restrict_le e)
      have ht : (⟨(D_H.tail e).1, restrict_le.vertexSet_mono (D_H.tail e).2⟩ : V(G)) =
          D.tail (Set.inclusion restrict_le.edgeSet_mono e) :=
        Subtype.ext (D.coe_restrict_tail restrict_le e)
      dsimp only; rw [hh, ht]; exact hc _ ((G.edgeSet_restrict S).subset e.2).2
    · have heH : e.1 ∈ E(H) := by simp [H, edgeSet_restrict, e.2, heS]
      have hh : (⟨(D.head e).1, by simp [H, (D.head e).2]⟩ : V(H)) = D_H.head ⟨e.1, heH⟩ :=
        Subtype.ext (D.coe_restrict_head restrict_le ⟨e.1, heH⟩).symm
      have ht : (⟨(D.tail e).1, by simp [H, (D.tail e).2]⟩ : V(H)) = D_H.tail ⟨e.1, heH⟩ :=
        Subtype.ext (D.coe_restrict_tail restrict_le ⟨e.1, heH⟩).symm
      dsimp only; rw [hh, ht]; exact hc ⟨e.1, heH⟩
  rw [hiff, ← inducedAssigning_eq_zero_iff_exists_coboundary D_H fH,
    inducedAssigning_restrict, isAlphaCompatible_iff, funext_iff]; rfl

/-- A vertex map satisfying zero coboundary along `S` is constant along walks in `G.restrict S`.
-/
lemma eq_of_walk_coboundary_zero {A : Type*} {G : Graph V E}
    {D : G.Orientation} {S : Set E} {c : V(G) → A}
    (hc : ∀ e : E(G), e.1 ∈ S → c (D.head e) = c (D.tail e))
    {a b : V} (ha : a ∈ V(G)) (hb : b ∈ V(G)) (p : (G.restrict S).Walk a b) :
    c ⟨a, ha⟩ = c ⟨b, hb⟩ := by
  induction p with
  | nil => rfl
  | @cons a x b e h q ih =>
    have heG : e ∈ E(G) := restrict_le.edgeSet_mono h.edge_mem
    have h0 := hc ⟨e, heG⟩ (edgeSet_restrict G S ▸ h.edge_mem).2
    have hx : x ∈ V(G) := restrict_le.vertexSet_mono h.right_mem
    have hstep : c ⟨a, ha⟩ = c ⟨x, hx⟩ := by
      rcases (D.isLink ⟨e, heG⟩).eq_and_eq_or_eq_and_eq h.2 with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · rw [show D.tail ⟨e, heG⟩ = ⟨a, ha⟩ from Subtype.ext ht,
          show D.head ⟨e, heG⟩ = ⟨x, hx⟩ from Subtype.ext hh] at h0; exact h0.symm
      · rw [show D.tail ⟨e, heG⟩ = ⟨x, hx⟩ from Subtype.ext ht,
          show D.head ⟨e, heG⟩ = ⟨a, ha⟩ from Subtype.ext hh] at h0; exact h0
    exact hstep.trans (ih hx hb)

private noncomputable def coboundaryZeroEquiv {A : Type*} [AddCommGroup A] (G : Graph V E)
    (D : G.Orientation) (S : Set E) :
    ↥(coboundarySolutionSet G D (0 : E(G) → A) S) ≃ ((G.restrict S).ConnectedComponent → A) where
  toFun c K := c.1 ⟨K.property.nonempty.some, restrict_le.vertexSet_mono
    (K.property.le.vertexSet_mono K.property.nonempty.some_mem)⟩
  invFun g := ⟨fun v ↦ g ((G.restrict S).connectedComponentOf v.1 (by simp [v.2])),
    mem_coboundarySolutionSet_iff.mpr fun e heS ↦ by
      have hKeq : (G.restrict S).connectedComponentOf (D.head e).1 (by simp) =
          (G.restrict S).connectedComponentOf (D.tail e).1 (by simp) :=
        ((G.restrict S).connectedComponentOf_eq_connectedComponentOf_iff _ _).mpr
          ((IsLink.reachable (e := e.1) (by rw [restrict_isLink]; exact ⟨heS, D.isLink e⟩)).symm)
      simp [hKeq]⟩
  left_inv c := Subtype.ext (funext fun v ↦ by
    let K := (G.restrict S).connectedComponentOf v.1 (by simp [v.2])
    obtain ⟨_, ⟨p⟩⟩ := reachable_def.mp ((K.property.connected.reachable
      K.property.nonempty.some_mem
      ((G.restrict S).mem_vertexSet_connectedComponentOf_self _)).mono K.property.le)
    exact eq_of_walk_coboundary_zero (fun e he ↦ sub_eq_zero.mp
      (mem_coboundarySolutionSet_iff.mp c.2 e he)) (restrict_le.vertexSet_mono
        (K.property.le.vertexSet_mono K.property.nonempty.some_mem)) v.2 p)
  right_inv g := funext fun K ↦ by
    dsimp only; rw [← K.eq_connectedComponentOf K.property.nonempty.some_mem]

/-- When `G.restrict S` is `α_{D,f}`-compatible, the number of `S`-coboundary solutions equals
`|A|^{c(G | S)}`. -/
theorem ncard_coboundarySolutionSet_of_isAlphaCompatible {A : Type*} [AddCommGroup A]
    {G : Graph V E} [Finite V(G)] (D : G.Orientation) (f : E(G) → A) {S : Set E}
    (hcompat : IsAlphaCompatible (G.restrict S)
      (restrictAssigning restrict_le (inducedAssigning G D f))) :
    (coboundarySolutionSet G D f S).ncard = (Nat.card A) ^ (G.restrict S).componentCount := by
  obtain ⟨c₀, hc₀⟩ := (coboundarySolutionSet_nonempty_iff D f S).mpr hcompat
  have hc₀' := mem_coboundarySolutionSet_iff.mp hc₀
  let shiftEquiv : ↥(coboundarySolutionSet G D f S) ≃
      ↥(coboundarySolutionSet G D (0 : E(G) → A) S) :=
    { toFun := fun c ↦ ⟨c.1 - c₀, mem_coboundarySolutionSet_iff.mpr fun e heS ↦ by
        simp [sub_sub_sub_comm, mem_coboundarySolutionSet_iff.mp c.2 e heS, hc₀' e heS]⟩
      invFun := fun c ↦ ⟨c.1 + c₀, mem_coboundarySolutionSet_iff.mpr fun e heS ↦ by
        have hc := mem_coboundarySolutionSet_iff.mp c.2 e heS
        simp only [Pi.add_apply, Pi.zero_apply] at hc ⊢
        rw [add_sub_add_comm, hc, zero_add, hc₀' e heS]⟩
      left_inv := fun _ ↦ Subtype.ext (by ext; simp)
      right_inv := fun _ ↦ Subtype.ext (by ext; simp) }
  have _ : Finite V(G.restrict S) := by simpa using ‹Finite V(G)›
  rw [← Nat.card_coe_set_eq, Nat.card_congr (shiftEquiv.trans (coboundaryZeroEquiv G D S)),
    Nat.card_fun, (G.restrict S).componentCount_def]

/-- When `G.restrict S` is not `α_{D,f}`-compatible, `coboundarySolutionSet G D f S` is empty and
has cardinality `0`. -/
theorem ncard_coboundarySolutionSet_eq_zero {A : Type*} [AddCommGroup A] {G : Graph V E}
    (D : G.Orientation) (f : E(G) → A) {S : Set E}
    (hncompat : ¬ IsAlphaCompatible (G.restrict S)
      (restrictAssigning restrict_le (inducedAssigning G D f))) :
    (coboundarySolutionSet G D f S).ncard = 0 := by
  rw [Set.not_nonempty_iff_eq_empty.mp fun hne ↦
    hncompat ((coboundarySolutionSet_nonempty_iff D f S).mp hne), Set.ncard_empty]

end Coboundary

/-! ### Möbius Inversion and the Counting Formula (Theorems 2.1, 2.2, Corollary 2.3) -/

section CountingFormula

variable {V : Type u} {E : Type v}

/-- **Subset Möbius Inversion (`\label{Inversion}`, Bondy 2008 Theorem 2.25)**: if
`g S = ∑_{S ⊆ X ⊆ E₀} h X` for all `S ⊆ E₀`, then `h S = ∑_{S ⊆ X ⊆ E₀} (-1)^{|X| - |S|} • g X`.
-/
theorem mobiusInversion_subset {M : Type*} [AddCommGroup M] [DecidableEq E]
    (E₀ : Finset E) (g h : Finset E → M)
    (hg : ∀ S ⊆ E₀, g S = ∑ X ∈ E₀.powerset with S ⊆ X, h X)
    {S : Finset E} (hSE : S ⊆ E₀) :
    h S = ∑ X ∈ E₀.powerset with S ⊆ X, (-1 : ℤ) ^ (X.card - S.card) • g X := by
  classical
  have h1 : (∑ X ∈ E₀.powerset with S ⊆ X, (-1 : ℤ) ^ (X.card - S.card) • g X) =
      ∑ X ∈ E₀.powerset with S ⊆ X, ∑ Y ∈ E₀.powerset with S ⊆ Y,
        if X ⊆ Y then (-1 : ℤ) ^ (X.card - S.card) • h Y else 0 :=
    Finset.sum_congr rfl fun X hX ↦ by
      obtain ⟨hXE, hSX⟩ := Finset.mem_filter.mp hX
      rw [hg X (Finset.mem_powerset.mp hXE), Finset.smul_sum, show E₀.powerset.filter (X ⊆ ·) =
        (E₀.powerset.filter (S ⊆ ·)).filter (X ⊆ ·) from Finset.ext fun Y ↦ by
          simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨fun ⟨a, b⟩ ↦ ⟨⟨a, hSX.trans b⟩, b⟩, fun ⟨a, b⟩ ↦ ⟨a.1, b⟩⟩,
        Finset.sum_filter]
  have h2 : (∑ Y ∈ E₀.powerset with S ⊆ Y, ∑ X ∈ E₀.powerset with S ⊆ X,
      if X ⊆ Y then (-1 : ℤ) ^ (X.card - S.card) • h Y else 0) =
      ∑ Y ∈ E₀.powerset with S ⊆ Y, if Y = S then h Y else 0 :=
    Finset.sum_congr rfl fun Y hY ↦ by
      obtain ⟨hYE, hSY⟩ := Finset.mem_filter.mp hY
      have hfilt : (E₀.powerset.filter (S ⊆ ·)).filter (· ⊆ Y) =
          (Y \ S).powerset.image (S ∪ ·) := by
        ext X; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image,
          Finset.subset_sdiff]
        exact ⟨fun ⟨⟨_, hSX⟩, hXY⟩ ↦ ⟨X \ S, ⟨Finset.sdiff_subset.trans hXY,
            disjoint_sdiff_self_left⟩, Finset.union_sdiff_of_subset hSX⟩,
          fun ⟨T, ⟨hTY, _⟩, hXT⟩ ↦ hXT ▸
            ⟨⟨Finset.union_subset hSE (hTY.trans (Finset.mem_powerset.mp hYE)),
              Finset.subset_union_left⟩, Finset.union_subset hSY hTY⟩⟩
      rw [← Finset.sum_filter, hfilt, Finset.sum_image fun T₁ hT₁ T₂ hT₂ heq ↦ by
          have hd (T) (hT : T ∈ (Y \ S).powerset) : Disjoint T S :=
            (Finset.subset_sdiff.mp (Finset.mem_powerset.mp hT)).2
          simpa [Finset.union_sdiff_cancel_left (hd _ hT₁).symm,
            Finset.union_sdiff_cancel_left (hd _ hT₂).symm] using congrArg (· \ S) heq,
        show (∑ T ∈ (Y \ S).powerset, (-1 : ℤ) ^ ((S ∪ T).card - S.card) • h Y) =
            (∑ T ∈ (Y \ S).powerset, (-1 : ℤ) ^ T.card) • h Y by
          rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun T hT ↦ by
            rw [Finset.card_union_of_disjoint
              ((Finset.subset_sdiff.mp (Finset.mem_powerset.mp hT)).2.symm),
              Nat.add_sub_cancel_left]]
      by_cases hYS : Y = S
      · simp [hYS]
      · rw [Finset.sum_powerset_neg_one_pow_card_of_nonempty
          (Finset.sdiff_nonempty.mpr fun h ↦ hYS (Finset.Subset.antisymm h hSY)), zero_smul,
          ite_eq_right_iff.mpr fun h ↦ absurd h hYS]
  rw [h1, Finset.sum_comm, h2, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦
    absurd (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSE, Finset.Subset.rfl⟩) h]

/-- Empty-set specialization of subset Möbius inversion:
if `g S = ∑_{S ⊆ X ⊆ E₀} h X`, then `h ∅ = ∑_{X ⊆ E₀} (-1)^{|X|} • g X`. -/
theorem mobiusInversion_empty {M : Type*} [AddCommGroup M] [DecidableEq E]
    (E₀ : Finset E) (g h : Finset E → M)
    (hg : ∀ S ⊆ E₀, g S = ∑ X ∈ E₀.powerset with S ⊆ X, h X) :
    h ∅ = ∑ X ∈ E₀.powerset, (-1 : ℤ) ^ X.card • g X := by
  simpa using mobiusInversion_subset E₀ g h hg (Finset.empty_subset E₀)

private lemma finsetCard_filter_eq_ncard {α : Type*} [Fintype α] (s : Set α)
    [DecidablePred (· ∈ s)] : (Finset.univ.filter (· ∈ s)).card = s.ncard := by
  rw [← Set.ncard_coe_finset]; congr 1; ext x; simp

/-- Expansion of `cycleAssigningPoly G α` as a `Finset` sum over `α`-compatible subsets of `E₀`.
-/
lemma cycleAssigningPoly_eq_sum_powerset {G : Graph V E} [Finite E(G)]
    (α : Assigning G) (E₀ : Finset E) (hE₀ : (E₀ : Set E) = E(G))
    [DecidablePred fun X : Finset E ↦
      IsAlphaCompatible (G.restrict (X : Set E)) (restrictAssigning restrict_le α)] :
    cycleAssigningPoly G α =
      ∑ X ∈ E₀.powerset.filter (fun X : Finset E ↦
          IsAlphaCompatible (G.restrict (X : Set E)) (restrictAssigning restrict_le α)),
        (-1 : Polynomial ℤ) ^ X.card *
          Polynomial.X ^ (G.restrict (X : Set E)).componentCount := by
  classical
  let T := {S : Set E // S ⊆ E(G) ∧
    IsAlphaCompatible (G.restrict S) (restrictAssigning restrict_le α)}
  have _ : Finite T := Finite.of_equiv _ (alphaCompatibleSpanningEquiv G α)
  cases nonempty_fintype T
  rw [cycleAssigningPoly_eq_finsum_edgeSubset, finsum_eq_sum_of_fintype]
  let sOf : T → Finset E := fun S ↦ ((Set.toFinite E(G)).subset S.2.1).toFinset
  have hsOf (S) : (sOf S : Set E) = S.1 := Finite.coe_toFinset _
  refine Finset.sum_bij (fun S _ ↦ sOf S)
    (fun S _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun _ he ↦ by
      rw [← Finset.mem_coe, hE₀]; exact S.2.1 (hsOf S ▸ Finset.mem_coe.mpr he),
      by rw [hsOf S]; exact S.2.2⟩)
    (fun S₁ _ S₂ _ heq ↦ Subtype.ext (by rw [← hsOf S₁, ← hsOf S₂, heq]))
    (fun X hX ↦ let ⟨hXE, hXc⟩ := Finset.mem_filter.mp hX; ⟨⟨X, hE₀ ▸ Finset.coe_subset.mpr
      (Finset.mem_powerset.mp hXE), hXc⟩, Finset.mem_univ _,
      by ext; rw [← Finset.mem_coe, hsOf, Finset.mem_coe]⟩)
    fun S _ ↦ by rw [show (sOf S).card = S.1.ncard by rw [← Set.ncard_coe_finset, hsOf], hsOf]

/-- **Counting Formula (Theorem 2.1, `\label{Counting-Formula}`)**: for any finite multigraph `G`,
finite Abelian group `A`, orientation `D`, and `f : E(G) → A`, the number of `(A, f)`-colorings
equals the evaluation of `cycleAssigningPoly G (inducedAssigning G D f)` at `|A|`. -/
theorem groupColoringCount_eq_eval_cycleAssigningPoly {A : Type*} [AddCommGroup A] [Finite A]
    {G : Graph V E} [Finite V(G)] [Finite E(G)] (D : G.Orientation) (f : E(G) → A) :
    (groupColoringCount G D f : ℤ) =
      (cycleAssigningPoly G (inducedAssigning G D f)).eval (Nat.card A : ℤ) := by
  classical
  cases nonempty_fintype V(G); cases nonempty_fintype E(G); cases nonempty_fintype A
  let E₀ : Finset E := (Set.toFinite E(G)).toFinset
  have hE₀ : (E₀ : Set E) = E(G) := Finite.coe_toFinset _
  let bad : (V(G) → A) → Finset E := fun c ↦
    E₀.filter fun e ↦ ∃ he : e ∈ E(G), c (D.head ⟨e, he⟩) - c (D.tail ⟨e, he⟩) = f ⟨e, he⟩
  have hbad_sub (c) : bad c ∈ E₀.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hmem_bad (c : V(G) → A) (e : E(G)) :
      e.1 ∈ bad c ↔ c (D.head e) - c (D.tail e) = f e := by
    have he₀ : e.1 ∈ E₀ := by rw [← Finset.mem_coe, hE₀]; exact e.2
    simp only [bad, Finset.mem_filter, he₀, true_and]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨e.2, h⟩⟩
  have hbad_empty (c : V(G) → A) : bad c = ∅ ↔ IsGroupColoring G D f c := by
    rw [Finset.eq_empty_iff_forall_notMem, isGroupColoring_iff]
    exact ⟨fun h e heq ↦ h e.1 ((hmem_bad c e).mpr heq), fun h e he ↦
      h ⟨e, hE₀ ▸ Finset.mem_coe.mpr (Finset.mem_powerset.mp (hbad_sub c) he)⟩
        ((hmem_bad c ⟨e, _⟩).mp he)⟩
  let g : Finset E → ℤ := fun S ↦ ((coboundarySolutionSet G D f (S : Set E)).ncard : ℤ)
  let h : Finset E → ℤ := fun X ↦
    (((Finset.univ.filter fun c : V(G) → A ↦ bad c = X).card : ℕ) : ℤ)
  have hg : ∀ S ⊆ E₀, g S = ∑ X ∈ E₀.powerset with S ⊆ X, h X := fun S hSE ↦ by
    have hsol (c : V(G) → A) :
        c ∈ coboundarySolutionSet G D f (S : Set E) ↔ bad c ∈ E₀.powerset.filter (S ⊆ ·) := by
      rw [mem_coboundarySolutionSet_iff, Finset.mem_filter, and_iff_right (hbad_sub c)]
      exact ⟨fun hc e heS ↦ (hmem_bad c ⟨e, hE₀ ▸ Finset.mem_coe.mpr (hSE heS)⟩).mpr
        (hc ⟨e, _⟩ heS), fun hS e heS ↦ (hmem_bad c e).mp (hS heS)⟩
    have hcard := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (V(G) → A))
      (E₀.powerset.filter (S ⊆ ·)) bad
    dsimp only [g, h]; rw [← finsetCard_filter_eq_ncard]; norm_cast
    exact (congrArg Finset.card (Finset.ext fun c ↦ by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hsol c)).trans hcard.symm
  have hinv := mobiusInversion_empty E₀ g h hg
  rw [show h ∅ = (groupColoringCount G D f : ℤ) by
    dsimp only [h]; rw [groupColoringCount_def, ← finsetCard_filter_eq_ncard]
    congr 1; exact congrArg Finset.card (Finset.ext fun c ↦ by simp [hbad_empty c])] at hinv
  have hg_eval : ∀ X ∈ E₀.powerset, g X =
      if IsAlphaCompatible (G.restrict (X : Set E))
          (restrictAssigning restrict_le (inducedAssigning G D f)) then
        (Nat.card A : ℤ) ^ (G.restrict (X : Set E)).componentCount else 0 := fun X _ ↦ by
    dsimp only [g]; split_ifs with hc
    · rw [ncard_coboundarySolutionSet_of_isAlphaCompatible D f hc]; push_cast; rfl
    · rw [ncard_coboundarySolutionSet_eq_zero D f hc]; rfl
  rw [hinv, Finset.sum_congr rfl fun X hX ↦ by rw [zsmul_eq_mul, hg_eval X hX],
    cycleAssigningPoly_eq_sum_powerset (inducedAssigning G D f) E₀ hE₀,
    Polynomial.eval_finsetSum]
  simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Explicit `finsum` expansion of Theorem 2.1 over `α_{D,f}`-compatible spanning subgraphs. -/
theorem groupColoringCount_eq_finsum {A : Type*} [AddCommGroup A] [Finite A]
    {G : Graph V E} [Finite V(G)] [Finite E(G)] (D : G.Orientation) (f : E(G) → A) :
    (groupColoringCount G D f : ℤ) =
      ∑ᶠ H : {H : Graph V E // IsAlphaCompatibleSpanning G (inducedAssigning G D f) H},
        (-1 : ℤ) ^ E(H.1).ncard * (Nat.card A : ℤ) ^ H.1.componentCount := by
  classical
  cases nonempty_fintype {H : Graph V E // IsAlphaCompatibleSpanning G (inducedAssigning G D f) H}
  rw [groupColoringCount_eq_eval_cycleAssigningPoly, cycleAssigningPoly_def,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- **Assigning Polynomial Evaluation (Theorem 2.2, `\label{Assigning-Polynomial}`)**:
whenever `inducedAssigning G D f = α`, evaluating `cycleAssigningPoly G α` at `|A|` counts
`(A, f)`-colorings. -/
theorem cycleAssigningPoly_eval_eq_groupColoringCount {A : Type*} [AddCommGroup A] [Finite A]
    {G : Graph V E} [Finite V(G)] [Finite E(G)] {D : G.Orientation} {f : E(G) → A}
    {α : Assigning G} (hf : inducedAssigning G D f = α) :
    (cycleAssigningPoly G α).eval (Nat.card A : ℤ) = (groupColoringCount G D f : ℤ) := by
  rw [← hf, groupColoringCount_eq_eval_cycleAssigningPoly]

/-- An assigning `α` of `G` is admissible if and only if for every orientation `D` of `G`, there
exists a finite Abelian group `A : Type v` realizing `α`. -/
theorem isAdmissible_iff_forall_orientation (G : Graph V E) (α : Assigning G) :
    IsAdmissible G α ↔
      ∀ D : G.Orientation,
        ∃ (A : Type v) (_ : AddCommGroup A) (_ : Finite A), IsAdmissibleFor G D A α := by
  rw [isAdmissible_def]
  refine ⟨fun ⟨D₀, A, i1, i2, h⟩ D ↦ ⟨A, i1, i2, (isAdmissibleFor_iff_of_orientation D₀ D).mp h⟩,
    fun h ↦ let D := Orientation.ofEdgeEnds G; let ⟨A, i1, i2, hA⟩ := h D; ⟨D, A, i1, i2, hA⟩⟩

/-- An assigning `α` is admissible if and only if for a fixed orientation `D`, there exist a
finite Abelian group `A : Type v` and `f : E(G) → A` with `inducedAssigning G D f = α`. -/
theorem isAdmissible_iff_exists {G : Graph V E} (D : G.Orientation) (α : Assigning G) :
    IsAdmissible G α ↔
      ∃ (A : Type v) (_ : AddCommGroup A) (_ : Finite A) (f : E(G) → A),
        inducedAssigning G D f = α := by
  rw [isAdmissible_iff_forall_orientation]
  refine ⟨fun h ↦ let ⟨A, i1, i2, hA⟩ := h D; ⟨A, i1, i2, (isAdmissibleFor_iff _ _ _ _).mp hA⟩,
    fun ⟨A, i1, i2, f, hf⟩ D' ↦ ⟨A, i1, i2,
      (isAdmissibleFor_iff_of_orientation D D').mp ((isAdmissibleFor_iff _ _ _ _).mpr ⟨f, hf⟩)⟩⟩

/-- **Invariance of Group Coloring Counts (Corollary 2.3, `\label{A=B}`)**: `groupColoringCount`
depends only on `|A|` and the induced assigning `inducedAssigning G D f`. -/
theorem groupColoringCount_eq_of_inducedAssigning_eq {A A' : Type*} [AddCommGroup A] [Finite A]
    [AddCommGroup A'] [Finite A'] {G : Graph V E} [Finite V(G)] [Finite E(G)]
    {D D' : G.Orientation} {f : E(G) → A} {f' : E(G) → A'}
    (hcard : Nat.card A = Nat.card A')
    (hα : inducedAssigning G D f = inducedAssigning G D' f') :
    groupColoringCount G D f = groupColoringCount G D' f' := by
  zify; rw [groupColoringCount_eq_eval_cycleAssigningPoly,
    groupColoringCount_eq_eval_cycleAssigningPoly, hcard, hα]

end CountingFormula

/-! ### Spanning-Forest Edge Extension of Admissible Assignings (Lemma 2.4) -/

section AdmissibleExtension

variable {V : Type u} {E : Type v}

/-- A forest contains no cycle subgraphs. -/
lemma isEmpty_cycleSubgraph_of_isForest {G : Graph V E} (hF : G.IsForest) :
    IsEmpty (CycleSubgraph G) := ⟨fun C ↦ by
  obtain ⟨_, _, p, hp, -⟩ :=
    G.cycleMatroid_isCircuit_iff.mp (isCycleSubgraph_iff_isCircuit.mp C.2).1
  exact (isForest_def.mp hF) p hp⟩

/-- **Spanning-Forest Extension (Lemma 2.4, `\label{Admissible}`)**: any `D`-admissible assigning
`α` over `A` can be realized by an `f : E(G) → A` agreeing with an arbitrarily prescribed map
`f_T` on the edges of any spanning forest `T` of `G`. -/
theorem exists_inducedAssigning_eq_and_eqOn_spanningForest {A : Type*} [AddCommGroup A]
    {G : Graph V E} {D : G.Orientation} {α : Assigning G} (hα : IsAdmissibleFor G D A α)
    {T : Graph V E} (hT : T.IsSpanningForest G) (f_T : E(T) → A) :
    ∃ f : E(G) → A, inducedAssigning G D f = α ∧
      ∀ e : E(G), (he : e.1 ∈ E(T)) → f e = f_T ⟨e.1, he⟩ := by
  let D_T : T.Orientation := D.restrict hT.le
  obtain ⟨g, hg⟩ := (isAdmissibleFor_iff _ _ _ _).mp hα
  let h_T : E(T) → A := fun e ↦ f_T e - g ⟨e.1, hT.le.edgeSet_mono e.2⟩
  have hzero : inducedAssigning T D_T h_T = 0 := by
    have _ : IsEmpty (CycleSubgraph T) := isEmpty_cycleSubgraph_of_isForest hT.isForest
    exact funext fun C ↦ (IsEmpty.false C).elim
  obtain ⟨c₀, hc₀⟩ := (inducedAssigning_eq_zero_iff_exists_coboundary D_T h_T).mp hzero
  let c : V(G) → A := fun v ↦ c₀ ⟨v.1, hT.vertexSet_eq.symm ▸ v.2⟩
  let f : E(G) → A := fun e ↦ g e + (c (D.head e) - c (D.tail e))
  refine ⟨f, ?_, fun e he ↦ ?_⟩
  · funext C; refine fin2_eq_of_eq_zero_iff ?_
    have hsum : (∑ᶠ e : E(G), cycleChain G D C e • f e) =
        ∑ᶠ e : E(G), cycleChain G D C e • g e := by
      rw [finsum_congr fun g ↦ smul_add (cycleChain G D C g) _ _,
        finsum_add_distrib (hasFiniteSupport_cycleChain_smul D C g)
          (hasFiniteSupport_cycleChain_smul D C _),
        finsum_cycleChain_coboundary_eq_zero, add_zero]
    rw [inducedAssigning_eq_zero_iff, hsum, ← inducedAssigning_eq_zero_iff, hg]
  · have hc_eq : c (D.head e) - c (D.tail e) = h_T ⟨e.1, he⟩ := by
      dsimp only [c]
      rw [show (⟨(D.head e).1, hT.vertexSet_eq.symm ▸ (D.head e).2⟩ : V(T)) =
          D_T.head ⟨e.1, he⟩ from Subtype.ext (D.coe_restrict_head hT.le ⟨e.1, he⟩).symm,
        show (⟨(D.tail e).1, hT.vertexSet_eq.symm ▸ (D.tail e).2⟩ : V(T)) =
          D_T.tail ⟨e.1, he⟩ from Subtype.ext (D.coe_restrict_tail hT.le ⟨e.1, he⟩).symm]
      exact hc₀ ⟨e.1, he⟩
    dsimp only [f, h_T] at *; rw [hc_eq]; abel

end AdmissibleExtension

end Papers.arxiv_2409_12404
