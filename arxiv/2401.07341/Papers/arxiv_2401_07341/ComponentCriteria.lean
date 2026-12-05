module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorit S. Hochbaum, "Binary weights spanning
   trees and the $k$-red spanning tree problem in linear time", arXiv:2401.07341,
   https://arxiv.org/abs/2401.07341. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07341.Exchange
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Section 3 Component Criteria, Refutation of Literal Lemma 3.1, and Sharp Repair

This module formalizes Section 3 of Dorit S. Hochbaum, *Binary weights spanning trees and the
$k$-red spanning tree problem in linear time* (`arXiv:2401.07341`, `main.tex:105-123`).

## Main definitions

* `internalBlueGraph`: the spanning subgraph of blue edges whose endpoints lie in the same red
  connected component.
* `contractedGraph`: the simple graph obtained by shrinking each connected component of a spanning
  subgraph `Q ≤ G` into a single supernode (`main.tex:120,133-135`).
* `cycle4Graph`, `cycle4RedEdges`, `cycle4BlueEdges`: the alternating red/blue `4`-cycle
  counterexample to the literal necessity direction of Lemma 3.1 (`main.tex:110-112`).
* `k4WitnessGraph`, `k4WitnessRedEdges`, `k4WitnessBlueEdges`: a non-degenerate joint-hypothesis
  witness on `Fin 4` containing both internal and cross blue edges.

## Main results

* `condition1_of_existsKRedSpanningTree`: necessity of Condition 1 (`q ≥ k`, `main.tex:107`).
* `existsKRedSpanningTree_iff_repaired`, `existsKRedSpanningTree_iff_repaired_double`,
  `existsKRedSpanningTree_iff_componentCounts`: sharp repair of Lemma 3.1 replacing internal-only
  `∑_{i=1}^p m_i(b) ≥ q - k` by the global blue-forest inequality `q_b ≥ n - 1 - k`
  (equivalently `q_b - (p - 1) ≥ q - k ≥ 0`, or `p_b - 1 ≤ k ≤ n - p_r`).
* `totalInternalBlueForestSize_add_pred_le_blueForestSize`: the comparison inequality
  `∑_{i=1}^p m_i(b) + (p - 1) ≤ q_b`, explaining why Condition 2 is strictly stronger than
  necessary whenever blue edges form cycles across distinct red components.
* `existsKRedSpanningTree_of_condition1_and_condition2`: sufficiency direction (`←`) of Lemma 3.1
  and correctness of Hochbaum's component-gluing construction (`main.tex:110-122`).
* `repaired_kRed_construction`: constructive proof of the 5-step linear-time repair producing a
  `k`-red spanning tree whenever `Condition1 ∧ RepairedCondition2` holds.
* `cycle4_counterexample`, `not_lemma_3_1_literal`: compiling counterexample and disproof of the
  literal biconditional of Lemma 3.1 under all standing hypotheses.
* `k4Witness_joint_nonvacuity`: unconditional non-degenerate joint-hypothesis witness.
-/

public section

namespace Papers.arxiv_2401_07341

open SimpleGraph

section ComponentContraction

variable {V : Type*}

/-- The spanning subgraph of `G` consisting of blue edges whose endpoints lie in the same red
connected component. -/
def internalBlueGraph (G : SimpleGraph V) (E_r : Set (Sym2 V)) : SimpleGraph V where
  Adj u v := (blueGraph G E_r).Adj u v ∧ (redGraph G E_r).Reachable u v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

/-- Adjacency in `internalBlueGraph G E_r`. -/
theorem internalBlueGraph_adj {G : SimpleGraph V} {E_r : Set (Sym2 V)} {u v : V} :
    (internalBlueGraph G E_r).Adj u v ↔
      (blueGraph G E_r).Adj u v ∧ (redGraph G E_r).Reachable u v :=
  Iff.rfl

/-- Every internal blue edge is a blue edge. -/
theorem internalBlueGraph_le_blueGraph (G : SimpleGraph V) (E_r : Set (Sym2 V)) :
    internalBlueGraph G E_r ≤ blueGraph G E_r :=
  fun _ _ h ↦ h.1

/-- Reachability in `internalBlueGraph` implies reachability in `redGraph`. -/
theorem internalBlueGraph_reachable_imp_red {G : SimpleGraph V} {E_r : Set (Sym2 V)} {u v : V}
    (h : (internalBlueGraph G E_r).Reachable u v) : (redGraph G E_r).Reachable u v := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact Reachable.refl _
  | cons hadj _ ih => exact hadj.2.trans ih

private theorem sigma_mk_comp_eq {V : Type*} {G : SimpleGraph V} {E_r : Set (Sym2 V)}
    {C₁ C₂ : (redGraph G E_r).ConnectedComponent}
    (hC : C₁ = C₂) {u v : V} (hu : u ∈ C₁.supp) (hv : v ∈ C₂.supp)
    (hreach : (inducedBlueGraph G E_r C₂).Reachable ⟨u, hC ▸ hu⟩ ⟨v, hv⟩) :
    (⟨C₁, (inducedBlueGraph G E_r C₁).connectedComponentMk ⟨u, hu⟩⟩ :
      Σ C : (redGraph G E_r).ConnectedComponent, (inducedBlueGraph G E_r C).ConnectedComponent) =
    ⟨C₂, (inducedBlueGraph G E_r C₂).connectedComponentMk ⟨v, hv⟩⟩ := by
  subst hC
  exact congrArg (Sigma.mk C₁) (ConnectedComponent.sound hreach)

/-- Equivalence between connected components of `internalBlueGraph G E_r` and the disjoint union
over red components `C` of connected components of `inducedBlueGraph G E_r C`. -/
private noncomputable def internalBlueCompEquiv (G : SimpleGraph V) (E_r : Set (Sym2 V)) :
    (internalBlueGraph G E_r).ConnectedComponent ≃
      Σ C : (redGraph G E_r).ConnectedComponent, (inducedBlueGraph G E_r C).ConnectedComponent :=
  { toFun := Quot.lift
      (fun v ↦ ⟨(redGraph G E_r).connectedComponentMk v,
        (inducedBlueGraph G E_r ((redGraph G E_r).connectedComponentMk v)).connectedComponentMk
          ⟨v, rfl⟩⟩)
      (fun u v huv ↦ by
        have hred : (redGraph G E_r).Reachable u v := internalBlueGraph_reachable_imp_red huv
        have hC : (redGraph G E_r).connectedComponentMk u =
            (redGraph G E_r).connectedComponentMk v := ConnectedComponent.sound hred
        obtain ⟨w⟩ := huv
        have hreach : ∀ {a b : V} (p : (internalBlueGraph G E_r).Walk a b)
            (ha : a ∈ ((redGraph G E_r).connectedComponentMk v).supp)
            (hb : b ∈ ((redGraph G E_r).connectedComponentMk v).supp),
            (inducedBlueGraph G E_r ((redGraph G E_r).connectedComponentMk v)).Reachable
              ⟨a, ha⟩ ⟨b, hb⟩ := by
          intro a b p
          induction p with
          | nil => intro ha hb; exact Reachable.refl _
          | @cons x y z hadj tail ih =>
            intro ha hb
            have hmid : y ∈ ((redGraph G E_r).connectedComponentMk v).supp := by
              rw [ConnectedComponent.mem_supp_iff] at ha ⊢
              exact (ConnectedComponent.sound hadj.2.symm).trans ha
            exact (Adj.reachable (inducedBlueGraph_adj.mpr hadj.1)).trans (ih hmid hb)
        exact sigma_mk_comp_eq hC rfl rfl
          (hreach w ((ConnectedComponent.mem_supp_iff _ _).mpr hC) rfl))
    invFun := fun ⟨C, D⟩ ↦ Quot.lift
      (fun x : C.supp ↦ (internalBlueGraph G E_r).connectedComponentMk x.1)
      (fun x y hxy ↦ by
        apply ConnectedComponent.sound
        obtain ⟨w⟩ := hxy
        induction w with
        | nil => exact Reachable.refl _
        | @cons a b c hadj _ ih =>
          have hred : (redGraph G E_r).Reachable a.1 b.1 :=
            ConnectedComponent.exact ((C.mem_supp_iff a.1).mp a.2 |>.trans
              ((C.mem_supp_iff b.1).mp b.2).symm)
          have hbadj : (blueGraph G E_r).Adj a.1 b.1 := inducedBlueGraph_adj.mp hadj
          exact (Adj.reachable (internalBlueGraph_adj.mpr ⟨hbadj, hred⟩)).trans ih)
      D
    left_inv := fun X ↦ Quot.inductionOn X fun _ ↦ rfl
    right_inv := fun ⟨C, D⟩ ↦ Quot.inductionOn D fun ⟨v, hv⟩ ↦ by
      have hC : (redGraph G E_r).connectedComponentMk v = C := (C.mem_supp_iff v).mp hv
      cases hC
      rfl }

/-- The spanning-forest edge count of `internalBlueGraph G E_r` equals
`totalInternalBlueForestSize G E_r = ∑_{i=1}^p m_i(b)`. -/
theorem ncard_edgeSet_internalBlueForest [Finite V] {G F : SimpleGraph V} {E_r : Set (Sym2 V)}
    (hFacyc : F.IsAcyclic) (hFreach : F.Reachable = (internalBlueGraph G E_r).Reachable) :
    F.edgeSet.ncard = totalInternalBlueForestSize G E_r := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite (redGraph G E_r).ConnectedComponent
  have := fun C : (redGraph G E_r).ConnectedComponent ↦
    Fintype.ofFinite (inducedBlueGraph G E_r C).ConnectedComponent
  have h1 := ncard_edgeSet_add_card_connectedComponent_of_spanningForest hFacyc hFreach
  have hcard : Nat.card (internalBlueGraph G E_r).ConnectedComponent =
      ∑ C : (redGraph G E_r).ConnectedComponent,
        Nat.card (inducedBlueGraph G E_r C).ConnectedComponent := by
    rw [Nat.card_congr (internalBlueCompEquiv G E_r), Nat.card_eq_fintype_card,
      Fintype.card_sigma]
    simp_rw [Nat.card_eq_fintype_card]
  have htot : totalInternalBlueForestSize G E_r +
      Nat.card (internalBlueGraph G E_r).ConnectedComponent = Nat.card V := by
    rw [totalInternalBlueForestSize_eq_sum, hcard, ← Finset.sum_add_distrib]
    simp_rw [internalBlueForestSize_add_card]
    exact (redGraph G E_r).sum_connectedComponent_ncard_supp
  omega

/-- The contracted simple graph obtained by shrinking each connected component of `Q` into a single
vertex, retaining edges of `G` between distinct `Q`-components (`main.tex:120,133-135`). -/
def contractedGraph (G Q : SimpleGraph V) : SimpleGraph Q.ConnectedComponent where
  Adj C₁ C₂ := C₁ ≠ C₂ ∧ ∃ u ∈ C₁.supp, ∃ v ∈ C₂.supp, G.Adj u v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨u, hu, v, hv, hadj⟩ := h.2; ⟨v, hv, u, hu, hadj.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- If `G` is connected and `Q ≤ G`, then `contractedGraph G Q` is connected. -/
theorem contractedGraph_connected {G Q : SimpleGraph V} (hG : G.Connected) :
    (contractedGraph G Q).Connected := by
  have : Nonempty Q.ConnectedComponent := ⟨Q.connectedComponentMk hG.nonempty.some⟩
  refine ⟨fun C₁ C₂ ↦ ?_⟩
  obtain ⟨u, rfl⟩ := C₁.exists_rep
  obtain ⟨v, rfl⟩ := C₂.exists_rep
  obtain ⟨w⟩ := hG u v
  suffices ∀ {a b : V}, G.Walk a b →
      (contractedGraph G Q).Reachable (Q.connectedComponentMk a) (Q.connectedComponentMk b) from
    this w
  intro a b p
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b c hadj _ ih =>
    by_cases hEq : Q.connectedComponentMk a = Q.connectedComponentMk b
    · rwa [hEq]
    · have hadj_c : (contractedGraph G Q).Adj (Q.connectedComponentMk a)
          (Q.connectedComponentMk b) := ⟨hEq, a, rfl, b, rfl, hadj⟩
      exact hadj_c.reachable.trans ih

/-- **Component-gluing lemma** (`main.tex:120,133-135`): given a finite connected graph `G` and
any spanning subgraph `Q ≤ G`, there exists a cross-edge forest `B ≤ G \ Q` of
`Nat.card Q.ConnectedComponent - 1` edges, each connecting distinct `Q`-components, such that:
1. for every spanning forest `H` of `Q` (or of any graph with the same components as `Q`),
   `H ⊔ B` is a tree on `V`;
2. for every acyclic `H` whose edges stay within `Q`-components, `H ⊔ B` is acyclic with
   `|E(H ⊔ B)| = |E(H)| + (c(Q) - 1)`. -/
theorem exists_cross_edges_gluing [Finite V] {G Q : SimpleGraph V} (hG : G.Connected) :
    ∃ B : SimpleGraph V,
      B ≤ G ∧
      (∀ u v, B.Adj u v → ¬ Q.Reachable u v) ∧
      B.edgeSet.ncard + 1 = Nat.card Q.ConnectedComponent ∧
      (∀ H : SimpleGraph V, H.IsAcyclic → H.Reachable = Q.Reachable → (H ⊔ B).IsTree) ∧
      (∀ H : SimpleGraph V, H.IsAcyclic → (∀ u v, H.Adj u v → Q.Reachable u v) →
        (H ⊔ B).IsAcyclic ∧
          (H ⊔ B).edgeSet.ncard = H.edgeSet.ncard + (Nat.card Q.ConnectedComponent - 1)) := by
  classical
  have hcc := contractedGraph_connected (G := G) (Q := Q) hG
  obtain ⟨T_c, hTc_le, hTc_tree⟩ := hcc.exists_isTree_le
  have hpick : ∀ e : T_c.edgeSet, ∃ p : V × V,
      G.Adj p.1 p.2 ∧
      s(Q.connectedComponentMk p.1, Q.connectedComponentMk p.2) = e.1 ∧
      Q.connectedComponentMk p.1 ≠ Q.connectedComponentMk p.2 := by
    intro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ C₁ C₂ =>
      have hadj_c : (contractedGraph G Q).Adj C₁ C₂ := hTc_le (T_c.mem_edgeSet.mp he)
      obtain ⟨hne, u, hu, v, hv, hadjG⟩ := hadj_c
      have hCu : Q.connectedComponentMk u = C₁ := (C₁.mem_supp_iff u).mp hu
      have hCv : Q.connectedComponentMk v = C₂ := (C₂.mem_supp_iff v).mp hv
      exact ⟨(u, v), hadjG, by rw [hCu, hCv], by rw [hCu, hCv]; exact hne⟩
  choose f hf_adj hf_proj hf_ne using hpick
  let S : Set (Sym2 V) := Set.range (fun e : T_c.edgeSet ↦ s((f e).1, (f e).2))
  let B : SimpleGraph V := SimpleGraph.fromEdgeSet S
  have hS_no_diag : ∀ e : T_c.edgeSet, (f e).1 ≠ (f e).2 := fun e h ↦
    hf_ne e (congrArg Q.connectedComponentMk h)
  have hB_edgeSet : B.edgeSet = S := by
    rw [edgeSet_fromEdgeSet]
    ext z
    simp only [Set.mem_sdiff, Sym2.mem_diagSet, S, Set.mem_range]
    constructor
    · exact fun h ↦ h.1
    · rintro ⟨e, rfl⟩
      exact ⟨⟨e, rfl⟩, by simpa only [Sym2.mk_isDiag_iff] using hS_no_diag e⟩
  have hB_le : B ≤ G := by
    rw [← edgeSet_subset_edgeSet, hB_edgeSet]
    rintro _ ⟨e, rfl⟩
    exact G.mem_edgeSet.mpr (hf_adj e)
  have hB_cross : ∀ u v, B.Adj u v → ¬ Q.Reachable u v := by
    intro u v huv hreach
    have hmem : s(u, v) ∈ S := hB_edgeSet ▸ B.mem_edgeSet.mpr huv
    obtain ⟨e, heq⟩ := hmem
    have hproj : s(Q.connectedComponentMk (f e).1, Q.connectedComponentMk (f e).2) =
        s(Q.connectedComponentMk u, Q.connectedComponentMk v) :=
      congrArg (Sym2.map Q.connectedComponentMk) heq
    have hsame : Q.connectedComponentMk u = Q.connectedComponentMk v :=
      ConnectedComponent.sound hreach
    rw [hsame] at hproj
    rcases Sym2.eq_iff.mp hproj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hf_ne e (h1.trans h2.symm)
    · exact hf_ne e (h1.trans h2.symm)
  have hinj : Function.Injective (fun e : T_c.edgeSet ↦ s((f e).1, (f e).2)) := by
    intro e₁ e₂ heq
    have hproj : s(Q.connectedComponentMk (f e₁).1, Q.connectedComponentMk (f e₁).2) =
        s(Q.connectedComponentMk (f e₂).1, Q.connectedComponentMk (f e₂).2) :=
      congrArg (Sym2.map Q.connectedComponentMk) heq
    rw [hf_proj e₁, hf_proj e₂] at hproj
    exact Subtype.ext hproj
  have hB_card : B.edgeSet.ncard + 1 = Nat.card Q.ConnectedComponent := by
    rw [hB_edgeSet, Set.ncard_range_of_injective hinj, Nat.card_coe_set_eq]
    exact hTc_tree.ncard_edgeSet_add_one
  have hB_tree : ∀ H : SimpleGraph V, H.IsAcyclic → H.Reachable = Q.Reachable →
      (H ⊔ B).IsTree := by
    intro H hHacyc hHreach
    have hdisj : Disjoint H.edgeSet B.edgeSet := by
      refine Set.disjoint_left.mpr fun e heH heB ↦ ?_
      induction e using Sym2.ind with
      | _ u v =>
        have hQ : Q.Reachable u v := hHreach ▸ (H.mem_edgeSet.mp heH).reachable
        exact hB_cross u v (B.mem_edgeSet.mp heB) hQ
    have hcardHB : (H ⊔ B).edgeSet.ncard + 1 = Nat.card V := by
      rw [edgeSet_sup, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
      have hHcard := ncard_edgeSet_add_card_connectedComponent_of_spanningForest hHacyc hHreach
      omega
    have hconnHB : (H ⊔ B).Connected := by
      have : Nonempty V := hG.nonempty
      refine ⟨fun u v ↦ ?_⟩
      obtain ⟨w⟩ := hTc_tree.connected (Q.connectedComponentMk u) (Q.connectedComponentMk v)
      suffices ∀ (C₁ C₂ : Q.ConnectedComponent) (p : T_c.Walk C₁ C₂)
          (a b : V), Q.connectedComponentMk a = C₁ → Q.connectedComponentMk b = C₂ →
          (H ⊔ B).Reachable a b by
        exact this _ _ w u v rfl rfl
      intro C₁ C₂ p
      induction p with
      | nil =>
        intro a b ha hb
        have hQ : Q.Reachable a b := ConnectedComponent.exact (ha.trans hb.symm)
        exact (hHreach.symm ▸ hQ).mono le_sup_left
      | @cons C₁ C₂ C₃ hadj _ ih =>
        intro a b ha hb
        let e : T_c.edgeSet := ⟨s(C₁, C₂), T_c.mem_edgeSet.mpr hadj⟩
        have heB : B.Adj (f e).1 (f e).2 := by
          rw [← B.mem_edgeSet, hB_edgeSet]
          exact ⟨e, rfl⟩
        have hproj := hf_proj e
        rcases Sym2.eq_iff.mp hproj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h1r : (H ⊔ B).Reachable a (f e).1 :=
            (hHreach.symm ▸ ConnectedComponent.exact (ha.trans h1.symm)).mono le_sup_left
          have h2r : (H ⊔ B).Reachable (f e).1 (f e).2 :=
            (Adj.reachable heB).mono le_sup_right
          exact h1r.trans (h2r.trans (ih (f e).2 b h2 hb))
        · have h1r : (H ⊔ B).Reachable a (f e).2 :=
            (hHreach.symm ▸ ConnectedComponent.exact (ha.trans h2.symm)).mono le_sup_left
          have h2r : (H ⊔ B).Reachable (f e).2 (f e).1 :=
            (Adj.reachable heB.symm).mono le_sup_right
          exact h1r.trans (h2r.trans (ih (f e).1 b h1 hb))
    rw [isTree_iff_connected_and_card, Nat.card_coe_set_eq]
    exact ⟨hconnHB, hcardHB⟩
  have hB_acyc : ∀ H : SimpleGraph V, H.IsAcyclic → (∀ u v, H.Adj u v → Q.Reachable u v) →
      (H ⊔ B).IsAcyclic ∧
        (H ⊔ B).edgeSet.ncard = H.edgeSet.ncard + (Nat.card Q.ConnectedComponent - 1) := by
    intro H hHacyc hHin
    let Q_all : SimpleGraph V :=
      { Adj := fun u v ↦ u ≠ v ∧ Q.Reachable u v
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    have hQall_reach : Q_all.Reachable = Q.Reachable := by
      ext u v
      constructor
      · rintro ⟨w⟩
        induction w with
        | nil => exact Reachable.refl _
        | cons hadj _ ih => exact hadj.2.trans ih
      · intro h
        by_cases huv : u = v
        · subst huv; exact Reachable.refl _
        · exact Adj.reachable ⟨huv, h⟩
    have hH_le_all : H ≤ Q_all := fun u v huv ↦ ⟨huv.ne, hHin u v huv⟩
    obtain ⟨H_full, hHHf, _, hHfAcyc, hHfReach⟩ :=
      Q_all.exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic hH_le_all hHacyc
    have hTreeFull : (H_full ⊔ B).IsTree := hB_tree H_full hHfAcyc (hHfReach.trans hQall_reach)
    have hHBacyc : (H ⊔ B).IsAcyclic := hTreeFull.isAcyclic.anti (sup_le_sup_right hHHf B)
    have hdisj : Disjoint H.edgeSet B.edgeSet := by
      refine Set.disjoint_left.mpr fun e heH heB ↦ ?_
      induction e using Sym2.ind with
      | _ u v => exact hB_cross u v (B.mem_edgeSet.mp heB) (hHin u v (H.mem_edgeSet.mp heH))
    have hcard : (H ⊔ B).edgeSet.ncard =
        H.edgeSet.ncard + (Nat.card Q.ConnectedComponent - 1) := by
      rw [edgeSet_sup, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
      omega
    exact ⟨hHBacyc, hcard⟩
  exact ⟨B, hB_le, hB_cross, hB_card, hB_tree, hB_acyc⟩

end ComponentContraction

section Lemma31Analysis

variable {V : Type*}

/-- **Necessity of Condition 1** (`main.tex:107,114`): if a `k`-red spanning tree exists, then
`Condition1 G E_r k` holds (`k ≤ q`). -/
theorem condition1_of_existsKRedSpanningTree [Finite V] {G : SimpleGraph V}
    {E_r : Set (Sym2 V)} {k : ℕ} (h : ExistsKRedSpanningTree G E_r k) :
    Condition1 G E_r k := by
  obtain ⟨T, hT⟩ := existsKRedSpanningTree_iff.mp h
  rw [condition1_iff_le_redForestSize, ← hT.redEdgeCount_eq]
  exact redEdgeCount_le_redForestSize hT.isSpanningTree E_r

/-- For a connected finite graph `G`, `p - 1 ≤ q_b` (at least `p - 1` blue edges are available in
a blue spanning forest to connect the `p` red components). -/
theorem redComponentCount_sub_one_le_blueForestSize [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (E_r : Set (Sym2 V)) :
    redComponentCount G E_r - 1 ≤ blueForestSize G E_r := by
  obtain ⟨T, hT, hred⟩ := exists_spanningTree_redEdgeCount_eq_redForestSize hG E_r
  have hble := blueEdgeCount_le_blueForestSize hT E_r
  have hsum := redEdgeCount_add_blueEdgeCount T E_r
  have hcard := hT.2.ncard_edgeSet_add_one
  have hq := redForestSize_add_redComponentCount G E_r
  omega

/-- **Sharp repair of Lemma 3.1** (`main.tex:110-112`): a `k`-red spanning tree exists in a finite
connected graph `G` if and only if `Condition1 G E_r k` (`q ≥ k`) and `RepairedCondition2 G E_r k`
(`q_b ≥ |V| - 1 - k`) hold. -/
theorem existsKRedSpanningTree_iff_repaired [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (E_r : Set (Sym2 V)) (k : ℕ) :
    ExistsKRedSpanningTree G E_r k ↔ Condition1 G E_r k ∧ RepairedCondition2 G E_r k := by
  obtain ⟨T_min, hTmin⟩ := exists_isMST hG (binaryWeight E_r)
  obtain ⟨T_max, hTmax⟩ := exists_isMaxST hG (binaryWeight E_r)
  rw [claim_2_1 hTmin hTmax, isMST_redEdgeCount_eq_redForestSize hTmin,
    isMaxST_blueEdgeCount_eq_blueForestSize hTmax, condition1_iff_le_redForestSize,
    repairedCondition2_iff]

/-- **Sharp repair of Lemma 3.1 (double-inequality form)**: replacing `∑_{i=1}^p m_i(b)` in
`main.tex:111` with the global blue-forest excess `q_b - (p - 1)` yields an exact characterization
`q_b - (p - 1) ≥ q - k ≥ 0`. -/
theorem existsKRedSpanningTree_iff_repaired_double [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (E_r : Set (Sym2 V)) (k : ℕ) :
    ExistsKRedSpanningTree G E_r k ↔
      (0 : ℤ) ≤ (redForestSize G E_r : ℤ) - (k : ℤ) ∧
        (redForestSize G E_r : ℤ) - (k : ℤ) ≤
          (blueForestSize G E_r : ℤ) - ((redComponentCount G E_r : ℤ) - 1) := by
  rw [existsKRedSpanningTree_iff_repaired hG E_r k, condition1_iff_le_redForestSize,
    repairedCondition2_iff]
  have hq := redForestSize_add_redComponentCount G E_r
  have hpos : 0 < Nat.card V := @Nat.card_pos V hG.nonempty _
  have hrpos : 0 < redComponentCount G E_r := by
    rw [redComponentCount_eq]
    have : Nonempty (redGraph G E_r).ConnectedComponent :=
      ⟨(redGraph G E_r).connectedComponentMk hG.nonempty.some⟩
    exact Nat.card_pos
  omega

/-- **Sharp repair of Lemma 3.1 (symmetric component-count bounds)**: a `k`-red spanning tree
exists if and only if `p_b - 1 ≤ k ≤ |V| - p_r`. -/
theorem existsKRedSpanningTree_iff_componentCounts [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (E_r : Set (Sym2 V)) (k : ℕ) :
    ExistsKRedSpanningTree G E_r k ↔
      blueComponentCount G E_r - 1 ≤ k ∧ k ≤ Nat.card V - redComponentCount G E_r := by
  have : Nonempty V := hG.nonempty
  rw [existsKRedSpanningTree_iff_repaired hG E_r k, condition1_iff_le_redForestSize,
    repairedCondition2_iff_blueComponentCount_pred_le, redForestSize_eq, and_comm]

/-- **Comparison inequality**: `∑_{i=1}^p m_i(b) + (p - 1) ≤ q_b`. The internal blue spanning
forests together with a `p - 1`-edge cross-component blue tree always form a blue forest of `G`,
explaining why Hochbaum's Condition 2 is sufficient yet strictly stronger than necessary when
blue edges form cycles across distinct red components. -/
theorem totalInternalBlueForestSize_add_pred_le_blueForestSize [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (E_r : Set (Sym2 V)) :
    totalInternalBlueForestSize G E_r + (redComponentCount G E_r - 1) ≤ blueForestSize G E_r := by
  obtain ⟨F_int, hF_le, hF_acyc, hF_reach⟩ :=
    (internalBlueGraph G E_r).exists_isAcyclic_reachable_eq_le
  obtain ⟨B, hB_le, hB_cross, _, _, hB_acyc⟩ :=
    exists_cross_edges_gluing (G := G) (Q := redGraph G E_r) hG
  have hB_le_blue : B ≤ blueGraph G E_r := by
    intro u v huv
    refine blueGraph_adj.mpr ⟨hB_le huv, fun hred ↦ ?_⟩
    exact hB_cross u v huv (Adj.reachable (redGraph_adj.mpr ⟨hB_le huv, hred⟩))
  have hF_in : ∀ u v, F_int.Adj u v → (redGraph G E_r).Reachable u v :=
    fun u v huv ↦ (internalBlueGraph_adj.mp (hF_le huv)).2
  obtain ⟨hFB_acyc, hFB_card⟩ := hB_acyc F_int hF_acyc hF_in
  have hFB_le_blue : F_int ⊔ B ≤ blueGraph G E_r :=
    sup_le (hF_le.trans (internalBlueGraph_le_blueGraph G E_r)) hB_le_blue
  have hle := ncard_edgeSet_add_card_connectedComponent_le_of_le_isAcyclic hFB_le_blue hFB_acyc
  have hFcard := ncard_edgeSet_internalBlueForest hF_acyc hF_reach
  have hqb := blueForestSize_add_blueComponentCount G E_r
  rw [blueComponentCount_eq] at hqb
  rw [redComponentCount_eq]
  omega

/-- Auxiliary lemma: every finite simple graph `F` admits a subgraph `F' ≤ F` with any prescribed
edge count `m ≤ |E(F)|`. -/
private theorem exists_le_ncard_edgeSet_eq (F : SimpleGraph V) {m : ℕ}
    (hm : m ≤ F.edgeSet.ncard) :
    ∃ F' : SimpleGraph V, F' ≤ F ∧ F'.edgeSet.ncard = m := by
  obtain ⟨s, hs_sub, hs_card⟩ := Set.exists_subset_card_eq hm
  refine ⟨SimpleGraph.fromEdgeSet s, ?_, ?_⟩
  · rw [← edgeSet_subset_edgeSet, edgeSet_fromEdgeSet]
    exact Set.sdiff_subset.trans hs_sub
  · have hno_diag : Disjoint s Sym2.diagSet :=
      Set.disjoint_left.mpr fun e he hdiag ↦ F.not_isDiag_of_mem_edgeSet (hs_sub he) hdiag
    rw [edgeSet_fromEdgeSet, hno_diag.sdiff_eq_left, hs_card]

/-- **Sufficiency of Lemma 3.1 and correctness of Hochbaum's Section 3 construction**
(`main.tex:110-122`): if Conditions 1 and 2 hold, then selecting `ℓ = q - k` edges from the
internal blue spanning forests, extending them inside each red component with red edges, and
combining with the `p - 1` cross-component blue edges of `T(b)` yields a `k`-red spanning tree. -/
theorem existsKRedSpanningTree_of_condition1_and_condition2 [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {E_r : Set (Sym2 V)} {k : ℕ}
    (h1 : Condition1 G E_r k) (h2 : Condition2 G E_r k) :
    ExistsKRedSpanningTree G E_r k := by
  rw [condition1_iff_le_redForestSize] at h1
  rw [condition2_iff] at h2
  -- Step 1: Take an internal blue spanning forest `F_int` of size `∑ m_i(b) ≥ q - k`.
  obtain ⟨F_int, hF_le, hF_acyc, hF_reach⟩ :=
    (internalBlueGraph G E_r).exists_isAcyclic_reachable_eq_le
  have hF_card : F_int.edgeSet.ncard = totalInternalBlueForestSize G E_r :=
    ncard_edgeSet_internalBlueForest hF_acyc hF_reach
  -- Step 2: Select `ℓ = q - k` blue edges `F_sel ≤ F_int` from the internal blue forests.
  obtain ⟨F_sel, hFsel_le, hFsel_card⟩ :=
    exists_le_ncard_edgeSet_eq F_int (hF_card ▸ h2)
  have hFsel_acyc : F_sel.IsAcyclic := hF_acyc.anti hFsel_le
  have hFsel_blue : F_sel ≤ blueGraph G E_r :=
    hFsel_le.trans (hF_le.trans (internalBlueGraph_le_blueGraph G E_r))
  -- Step 3: Extend `F_sel` inside `redGraph G E_r ⊔ F_sel` using red edges to span each red
  -- component.
  obtain ⟨H_in, hFsel_H, hH_le, hH_acyc, hH_reach⟩ :=
    (redGraph G E_r ⊔ F_sel).exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic
      le_sup_right hFsel_acyc
  have hreach_eq : (redGraph G E_r ⊔ F_sel).Reachable = (redGraph G E_r).Reachable := by
    ext u v
    constructor
    · rintro ⟨w⟩
      induction w with
      | nil => exact Reachable.refl _
      | cons hadj _ ih =>
        rcases (sup_adj _ _ _ _).mp hadj with hr | hb
        · exact (Adj.reachable hr).trans ih
        · exact (internalBlueGraph_adj.mp (hF_le (hFsel_le hb))).2.trans ih
    · exact fun h ↦ h.mono le_sup_left
  have hH_red_reach : H_in.Reachable = (redGraph G E_r).Reachable := hH_reach.trans hreach_eq
  -- Step 4: Glue the `p` red components using `p - 1` cross-component blue edges `B` (`T(b)`).
  obtain ⟨B, hB_le, hB_cross, _, hB_tree, _⟩ :=
    exists_cross_edges_gluing (G := G) (Q := redGraph G E_r) hG
  have hB_blue : B ≤ blueGraph G E_r := by
    intro u v huv
    refine blueGraph_adj.mpr ⟨hB_le huv, fun hred ↦ ?_⟩
    exact hB_cross u v huv (Adj.reachable (redGraph_adj.mpr ⟨hB_le huv, hred⟩))
  have hT_tree : (H_in ⊔ B).IsTree := hB_tree H_in hH_acyc hH_red_reach
  have hH_le_G : H_in ≤ G :=
    hH_le.trans (sup_le (redGraph_le G E_r) (hFsel_blue.trans (blueGraph_le G E_r)))
  have hT_le_G : H_in ⊔ B ≤ G := sup_le hH_le_G hB_le
  -- Step 5: Count the red edges of `H_in ⊔ B`: `H_in` has `q` edges total, of which exactly
  -- `ℓ = q - k` are blue (`F_sel`), and `B` has only blue edges, leaving `k` red edges.
  have hH_blue_eq : blueGraph H_in E_r = F_sel := by
    ext u v
    constructor
    · intro huv
      obtain ⟨hHuv, hnotR⟩ := blueGraph_adj.mp huv
      rcases (sup_adj _ _ _ _).mp (hH_le hHuv) with hR | hS
      · exact absurd (redGraph_adj.mp hR).2 hnotR
      · exact hS
    · intro hS
      exact blueGraph_adj.mpr ⟨hFsel_H hS, (blueGraph_adj.mp (hFsel_blue hS)).2⟩
  have hH_card : H_in.edgeSet.ncard = redForestSize G E_r := by
    have h1' := ncard_edgeSet_add_card_connectedComponent_of_spanningForest hH_acyc hH_red_reach
    have h2' := redForestSize_add_redComponentCount G E_r
    rw [redComponentCount_eq] at h2'
    omega
  have hT_red_eq : redGraph (H_in ⊔ B) E_r = redGraph H_in E_r := by
    ext u v
    simp only [redGraph_adj, sup_adj]
    constructor
    · rintro ⟨hH | hB, hR⟩
      · exact ⟨hH, hR⟩
      · exact absurd hR (blueGraph_adj.mp (hB_blue hB)).2
    · rintro ⟨hH, hR⟩
      exact ⟨Or.inl hH, hR⟩
  have hred_count : redEdgeCount (H_in ⊔ B) E_r = k := by
    rw [redEdgeCount_eq_ncard_edgeSet_redGraph, hT_red_eq, ← redEdgeCount_eq_ncard_edgeSet_redGraph]
    have hsum := redEdgeCount_add_blueEdgeCount H_in E_r
    rw [blueEdgeCount_eq_ncard_edgeSet_blueGraph, hH_blue_eq, hFsel_card, hH_card] at hsum
    omega
  exact existsKRedSpanningTree_iff.mpr ⟨H_in ⊔ B, isKRedSpanningTree_iff.mpr ⟨⟨hT_le_G, hT_tree⟩,
    hred_count⟩⟩

/-- **Repaired constructive `k`-red spanning tree construction**: whenever a finite connected graph
satisfies `Condition1` and `RepairedCondition2`, constructing a blue spanning forest `F_b`,
gluing the `p_b` blue components by `p_b - 1` red cross edges `R₀`, extending `R₀` inside `G_r`
to a red spanning forest `F_r`, selecting `k` red edges `R₀ ≤ R ≤ F_r`, and extending `R` inside
`R ⊔ F_b` yields a `k`-red spanning tree of `G`. -/
theorem repaired_kRed_construction [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    {E_r : Set (Sym2 V)} {k : ℕ} (h1 : Condition1 G E_r k) (h2 : RepairedCondition2 G E_r k) :
    ∃ T : SimpleGraph V, IsKRedSpanningTree G E_r k T := by
  have : Nonempty V := hG.nonempty
  rw [condition1_iff_le_redForestSize] at h1
  rw [repairedCondition2_iff_blueComponentCount_pred_le] at h2
  -- Step 1: Take a spanning forest `F_b` of the full blue graph `G_b`.
  obtain ⟨F_b, hFb_le, hFb_acyc, hFb_reach⟩ := (blueGraph G E_r).exists_isAcyclic_reachable_eq_le
  -- Step 2: Glue the `p_b` blue components using `p_b - 1` red cross edges `R₀`.
  obtain ⟨R₀, hR₀_le, hR₀_cross, hR₀_card, hR₀_tree, hR₀_acyc_fn⟩ :=
    exists_cross_edges_gluing (G := G) (Q := blueGraph G E_r) hG
  have hR₀_red : R₀ ≤ redGraph G E_r := by
    intro u v huv
    refine redGraph_adj.mpr ⟨hR₀_le huv, ?_⟩
    by_contra hnotR
    exact hR₀_cross u v huv (Adj.reachable (blueGraph_adj.mpr ⟨hR₀_le huv, hnotR⟩))
  have hR₀_acyc : R₀.IsAcyclic := by
    have h := (hR₀_acyc_fn ⊥ isAcyclic_bot (fun _ _ h ↦ False.elim h)).1
    rwa [bot_sup_eq] at h
  have hFbR₀_tree : (F_b ⊔ R₀).IsTree := hR₀_tree F_b hFb_acyc hFb_reach
  -- Step 3: Extend `R₀` inside `G_r` to a red spanning forest `F_r` of size `q`.
  obtain ⟨F_r, hR₀_Fr, hFr_le, hFr_acyc, hFr_reach⟩ :=
    (redGraph G E_r).exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic hR₀_red hR₀_acyc
  have hFr_card : F_r.edgeSet.ncard = redForestSize G E_r := by
    have h1' := ncard_edgeSet_add_card_connectedComponent_of_spanningForest hFr_acyc hFr_reach
    have h2' := redForestSize_add_redComponentCount G E_r
    rw [redComponentCount_eq] at h2'
    omega
  -- Step 4: Select `k - (p_b - 1)` extra red edges from `F_r \ R₀` and set `R = R₀ ⊔ R₁`.
  let R_diff : SimpleGraph V := F_r.deleteEdges R₀.edgeSet
  have hRdiff_card : R_diff.edgeSet.ncard + R₀.edgeSet.ncard = F_r.edgeSet.ncard := by
    have hsub : R₀.edgeSet ⊆ F_r.edgeSet := edgeSet_mono hR₀_Fr
    have hdisj : Disjoint (F_r.edgeSet \ R₀.edgeSet) R₀.edgeSet := disjoint_sdiff_self_left
    rw [edgeSet_deleteEdges, ← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.sdiff_union_of_subset hsub]
  have hk_rem : k - R₀.edgeSet.ncard ≤ R_diff.edgeSet.ncard := by
    rw [blueComponentCount_eq] at h2
    omega
  obtain ⟨R₁, hR₁_le, hR₁_card⟩ := exists_le_ncard_edgeSet_eq R_diff hk_rem
  let R : SimpleGraph V := R₀ ⊔ R₁
  have hR_le_Fr : R ≤ F_r := sup_le hR₀_Fr (hR₁_le.trans (deleteEdges_le _))
  have hR_acyc : R.IsAcyclic := hFr_acyc.anti hR_le_Fr
  have hR_red : R ≤ redGraph G E_r := hR_le_Fr.trans hFr_le
  have hR_card : R.edgeSet.ncard = k := by
    have hdisj : Disjoint R₀.edgeSet R₁.edgeSet := by
      refine Set.disjoint_left.mpr fun e he₀ he₁ ↦ ?_
      exact (F_r.edgeSet_deleteEdges R₀.edgeSet ▸ edgeSet_mono hR₁_le he₁).2 he₀
    rw [edgeSet_sup, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hR₁_card]
    rw [blueComponentCount_eq] at h2
    omega
  -- Step 5: Extend `R` inside the connected graph `R ⊔ F_b` to a spanning tree `T`.
  have hRFb_conn : (R ⊔ F_b).Connected := by
    refine hFbR₀_tree.connected.mono ?_
    exact sup_le le_sup_right (le_sup_left.trans le_sup_left)
  obtain ⟨T, hRT, hT_le_RFb, hT_tree⟩ :=
    hRFb_conn.exists_isTree_le_of_le_of_isAcyclic le_sup_left hR_acyc
  have hT_le_G : T ≤ G :=
    hT_le_RFb.trans (sup_le (hR_red.trans (redGraph_le G E_r)) (hFb_le.trans (blueGraph_le G E_r)))
  have hT_red_eq : redGraph T E_r = R := by
    ext u v
    constructor
    · intro huv
      obtain ⟨hTuv, hRuv⟩ := redGraph_adj.mp huv
      rcases (sup_adj _ _ _ _).mp (hT_le_RFb hTuv) with hR | hB
      · exact hR
      · exact absurd hRuv (blueGraph_adj.mp (hFb_le hB)).2
    · intro hRuv
      exact redGraph_adj.mpr ⟨hRT hRuv, (redGraph_adj.mp (hR_red hRuv)).2⟩
  have hT_red_count : redEdgeCount T E_r = k := by
    rw [redEdgeCount_eq_ncard_edgeSet_redGraph, hT_red_eq, hR_card]
  exact ⟨T, isKRedSpanningTree_iff.mpr ⟨⟨hT_le_G, hT_tree⟩, hT_red_count⟩⟩

end Lemma31Analysis

section CounterexampleAndWitnesses

/-- The `4`-cycle `0 - 1 - 2 - 3 - 0` on `Fin 4`, used to refute the literal necessity direction
of Lemma 3.1 (`main.tex:110-112`). -/
def cycle4Graph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet ({s(0, 1), s(1, 2), s(2, 3), s(3, 0)} : Set (Sym2 (Fin 4)))

/-- The red edge set `E_r = {{0, 1}, {2, 3}}` on `cycle4Graph`. -/
def cycle4RedEdges : Set (Sym2 (Fin 4)) :=
  {s(0, 1), s(2, 3)}

/-- The blue edge set `E_b = {{1, 2}, {3, 0}}` on `cycle4Graph`. -/
def cycle4BlueEdges : Set (Sym2 (Fin 4)) :=
  {s(1, 2), s(3, 0)}

/-- Explicit `1`-red spanning tree `3 - 0 - 1 - 2` of `cycle4Graph`. -/
def cycle4OneRedTree : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet ({s(0, 1), s(1, 2), s(3, 0)} : Set (Sym2 (Fin 4)))

private theorem cycle4Graph_adj_iff (u v : Fin 4) :
    cycle4Graph.Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(3, 0) := by
  simp only [cycle4Graph, fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · exact fun h ↦ h.1
  · intro h
    refine ⟨h, ?_⟩
    rintro rfl
    rcases h with h | h | h | h <;> fin_cases u <;> simp at h

/-- `cycle4Graph` is connected. -/
theorem cycle4Graph_connected : cycle4Graph.Connected := by
  have h01 : cycle4Graph.Adj 0 1 := (cycle4Graph_adj_iff 0 1).mpr (Or.inl rfl)
  have h12 : cycle4Graph.Adj 1 2 := (cycle4Graph_adj_iff 1 2).mpr (Or.inr (Or.inl rfl))
  have h23 : cycle4Graph.Adj 2 3 := (cycle4Graph_adj_iff 2 3).mpr (Or.inr (Or.inr (Or.inl rfl)))
  refine ⟨fun u v ↦ ?_⟩
  suffices ∀ x : Fin 4, cycle4Graph.Reachable 0 x from (this u).symm.trans (this v)
  intro x
  fin_cases x
  · exact Reachable.refl 0
  · exact h01.reachable
  · exact h01.reachable.trans h12.reachable
  · exact h01.reachable.trans (h12.reachable.trans h23.reachable)

/-- `cycle4RedEdges` and `cycle4BlueEdges` form a disjoint partition of `cycle4Graph.edgeSet`. -/
theorem cycle4_partition :
    cycle4RedEdges ∪ cycle4BlueEdges = cycle4Graph.edgeSet ∧
      Disjoint cycle4RedEdges cycle4BlueEdges := by
  constructor
  · ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [cycle4RedEdges, cycle4BlueEdges, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff, mem_edgeSet, cycle4Graph_adj_iff]
      tauto
  · rw [Set.disjoint_left]
    intro e heR heB
    simp only [cycle4RedEdges, cycle4BlueEdges, Set.mem_insert_iff, Set.mem_singleton_iff]
      at heR heB
    rcases heR with rfl | rfl <;> rcases heB with h | h <;> simp at h

/-- `cycle4Graph` admits a `1`-red spanning tree (namely `3 - 0 - 1 - 2`). -/
theorem cycle4_exists_one_red :
    ExistsKRedSpanningTree cycle4Graph cycle4RedEdges 1 := by
  have hadj : ∀ u v : Fin 4, cycle4OneRedTree.Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(3, 0) := by
    intro u v
    simp only [cycle4OneRedTree, fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · exact fun h ↦ h.1
    · intro h
      refine ⟨h, ?_⟩
      rintro rfl
      rcases h with h | h | h <;> fin_cases u <;> simp at h
  have hle : cycle4OneRedTree ≤ cycle4Graph := by
    intro u v huv
    rw [cycle4Graph_adj_iff]
    rw [hadj] at huv
    tauto
  have h01 : cycle4OneRedTree.Adj 0 1 := (hadj 0 1).mpr (Or.inl rfl)
  have h12 : cycle4OneRedTree.Adj 1 2 := (hadj 1 2).mpr (Or.inr (Or.inl rfl))
  have h30 : cycle4OneRedTree.Adj 3 0 := (hadj 3 0).mpr (Or.inr (Or.inr rfl))
  have hconn : cycle4OneRedTree.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    suffices ∀ x : Fin 4, cycle4OneRedTree.Reachable 0 x from (this u).symm.trans (this v)
    intro x
    fin_cases x
    · exact Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h30.symm.reachable
  have hedgeSet : cycle4OneRedTree.edgeSet = {s(0, 1), s(1, 2), s(3, 0)} := by
    ext e
    induction e using Sym2.ind with
    | _ u v => simp only [mem_edgeSet, hadj, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hcard : cycle4OneRedTree.edgeSet.ncard = 3 := by
    rw [hedgeSet]
    have h1 : s((0 : Fin 4), 1) ∉ ({s(1, 2), s(3, 0)} : Set (Sym2 (Fin 4))) := by decide
    have h2 : s((1 : Fin 4), 2) ∉ ({s(3, 0)} : Set (Sym2 (Fin 4))) := by decide
    rw [Set.ncard_insert_of_notMem h1 (Set.toFinite _),
      Set.ncard_insert_of_notMem h2 (Set.toFinite _), Set.ncard_singleton]
  have htree : cycle4OneRedTree.IsTree := by
    rw [isTree_iff_connected_and_card, Nat.card_coe_set_eq, hcard, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    exact ⟨hconn, rfl⟩
  have hred : redEdgeCount cycle4OneRedTree cycle4RedEdges = 1 := by
    rw [redEdgeCount_eq_ncard_inter, hedgeSet, cycle4RedEdges]
    have hinter : ({s((0 : Fin 4), 1), s(1, 2), s(3, 0)} ∩ {s(0, 1), s(2, 3)} :
        Set (Sym2 (Fin 4))) = {s(0, 1)} := by
      ext e
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl, h⟩
        · rfl
        · exfalso; rcases h with h | h <;> simp at h
        · exfalso; rcases h with h | h <;> simp at h
      · rintro rfl
        exact ⟨Or.inl rfl, Or.inl rfl⟩
    rw [hinter, Set.ncard_singleton]
  exact existsKRedSpanningTree_iff.mpr ⟨cycle4OneRedTree,
    isKRedSpanningTree_iff.mpr ⟨⟨hle, htree⟩, hred⟩⟩

/-- On `cycle4Graph`, the red subgraph has `2` connected components (`{0, 1}` and `{2, 3}`),
so `q = 2`. -/
theorem cycle4_redForestSize : redForestSize cycle4Graph cycle4RedEdges = 2 := by
  have hradj : ∀ u v : Fin 4, (redGraph cycle4Graph cycle4RedEdges).Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(2, 3) := by
    intro u v
    rw [redGraph_adj, cycle4Graph_adj_iff]
    simp only [cycle4RedEdges, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have h01 : (redGraph cycle4Graph cycle4RedEdges).Adj 0 1 := (hradj 0 1).mpr (Or.inl rfl)
  have h23 : (redGraph cycle4Graph cycle4RedEdges).Adj 2 3 := (hradj 2 3).mpr (Or.inr rfl)
  have hnot02 : ¬ (redGraph cycle4Graph cycle4RedEdges).Reachable 0 2 := by
    intro ⟨w⟩
    have hstay : ∀ {a b : Fin 4}, (redGraph cycle4Graph cycle4RedEdges).Walk a b →
        (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons x y z hadj _ ih =>
        intro hx
        apply ih
        have hxy := (hradj x y).mp hadj
        rcases hx with rfl | rfl <;> fin_cases y <;> simp at hxy ⊢
    rcases hstay w (Or.inl rfl) with h | h <;> simp at h
  let f : Fin 2 → (redGraph cycle4Graph cycle4RedEdges).ConnectedComponent :=
    ![(redGraph cycle4Graph cycle4RedEdges).connectedComponentMk 0,
      (redGraph cycle4Graph cycle4RedEdges).connectedComponentMk 2]
  have hbij : Function.Bijective f := by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd (ConnectedComponent.exact hij) hnot02
      · exact absurd (ConnectedComponent.exact hij.symm) hnot02
      · rfl
    · intro C
      obtain ⟨v, rfl⟩ := C.exists_rep
      fin_cases v
      · exact ⟨0, rfl⟩
      · exact ⟨0, ConnectedComponent.sound h01.reachable⟩
      · exact ⟨1, rfl⟩
      · exact ⟨1, ConnectedComponent.sound h23.reachable⟩
  have hcomp : redComponentCount cycle4Graph cycle4RedEdges = 2 := by
    rw [redComponentCount_eq, ← Nat.card_congr (Equiv.ofBijective f hbij),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hq := redForestSize_add_redComponentCount cycle4Graph cycle4RedEdges
  rw [hcomp, Nat.card_eq_fintype_card, Fintype.card_fin] at hq
  omega

/-- On `cycle4Graph`, there are no blue edges inside either red component (`{0, 1}` or `{2, 3}`),
so `∑_{i=1}^p m_i(b) = 0`. -/
theorem cycle4_totalInternalBlueForestSize :
    totalInternalBlueForestSize cycle4Graph cycle4RedEdges = 0 := by
  have hradj : ∀ u v : Fin 4, (redGraph cycle4Graph cycle4RedEdges).Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(2, 3) := by
    intro u v
    rw [redGraph_adj, cycle4Graph_adj_iff]
    simp only [cycle4RedEdges, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hbadj : ∀ u v : Fin 4, (blueGraph cycle4Graph cycle4RedEdges).Adj u v ↔
      s(u, v) = s(1, 2) ∨ s(u, v) = s(3, 0) := by
    intro u v
    rw [blueGraph_adj, cycle4Graph_adj_iff]
    simp only [cycle4RedEdges, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1 | h2 | h3 | h4, hnot⟩
      · exact absurd (Or.inl h1) hnot
      · exact Or.inl h2
      · exact absurd (Or.inr h3) hnot
      · exact Or.inr h4
    · rintro (h | h)
      · refine ⟨Or.inr (Or.inl h), ?_⟩
        rintro (h' | h') <;> rw [h] at h' <;> simp at h'
      · refine ⟨Or.inr (Or.inr (Or.inr h)), ?_⟩
        rintro (h' | h') <;> rw [h] at h' <;> simp at h'
  have hnot_cross : ∀ {a b : Fin 4}, (redGraph cycle4Graph cycle4RedEdges).Reachable a b →
      ((a = 0 ∨ a = 1) ↔ (b = 0 ∨ b = 1)) := by
    intro a b ⟨w⟩
    induction w with
    | nil => rfl
    | @cons x y z hadj _ ih =>
      have hxy := (hradj x y).mp hadj
      have hstep : (x = 0 ∨ x = 1) ↔ (y = 0 ∨ y = 1) := by
        fin_cases x <;> fin_cases y <;> simp at hxy ⊢
      exact hstep.trans ih
  have hint_bot : internalBlueGraph cycle4Graph cycle4RedEdges = ⊥ := by
    ext u v
    simp only [internalBlueGraph_adj, bot_adj, iff_false, not_and]
    intro hb hr
    have hbb := (hbadj u v).mp hb
    have hrr := hnot_cross hr
    fin_cases u <;> fin_cases v <;> simp at hbb hrr
  have hF := ncard_edgeSet_internalBlueForest (G := cycle4Graph) (F := ⊥) (E_r := cycle4RedEdges)
    isAcyclic_bot (by rw [hint_bot])
  rw [edgeSet_bot, Set.ncard_empty] at hF
  exact hF.symm

/-- **Concrete counterexample to literal Lemma 3.1** (`main.tex:110-112`): on the connected
`4`-cycle `cycle4Graph` with alternating red/blue edge partition and `k = 1`, a `1`-red spanning
tree exists and Condition 1 holds, yet Condition 2 fails (`q - k = 1 > 0 = ∑ m_i(b)`). -/
theorem cycle4_counterexample :
    cycle4Graph.Connected ∧
      cycle4RedEdges ∪ cycle4BlueEdges = cycle4Graph.edgeSet ∧
      Disjoint cycle4RedEdges cycle4BlueEdges ∧
      ExistsKRedSpanningTree cycle4Graph cycle4RedEdges 1 ∧
      Condition1 cycle4Graph cycle4RedEdges 1 ∧
      ¬ Condition2 cycle4Graph cycle4RedEdges 1 ∧
      RepairedCondition2 cycle4Graph cycle4RedEdges 1 := by
  have h1 : Condition1 cycle4Graph cycle4RedEdges 1 := by
    rw [condition1_iff_le_redForestSize, cycle4_redForestSize]
    omega
  have hnot2 : ¬ Condition2 cycle4Graph cycle4RedEdges 1 := by
    rw [condition2_iff, cycle4_redForestSize, cycle4_totalInternalBlueForestSize]
    omega
  have hrep2 : RepairedCondition2 cycle4Graph cycle4RedEdges 1 :=
    ((existsKRedSpanningTree_iff_repaired cycle4Graph_connected cycle4RedEdges 1).mp
      cycle4_exists_one_red).2
  exact ⟨cycle4Graph_connected, cycle4_partition.1, cycle4_partition.2,
    cycle4_exists_one_red, h1, hnot2, hrep2⟩

/-- **Disproof of the literal biconditional of Lemma 3.1** (`main.tex:110-112`) under all standing
hypotheses of the paper (finite connected simple graph with disjoint red/blue edge partition). -/
theorem not_lemma_3_1_literal :
    ¬ (∀ (V : Type) [Fintype V] (G : SimpleGraph V) (E_r E_b : Set (Sym2 V)) (k : ℕ),
      G.Connected → E_r ∪ E_b = G.edgeSet → Disjoint E_r E_b →
      (ExistsKRedSpanningTree G E_r k ↔ Condition1 G E_r k ∧ Condition2 G E_r k)) := by
  intro hall
  obtain ⟨hconn, hunion, hdisj, hex, _, hnot2, _⟩ := cycle4_counterexample
  have hiff := hall (Fin 4) cycle4Graph cycle4RedEdges cycle4BlueEdges 1 hconn hunion hdisj
  exact hnot2 (hiff.mp hex).2

/-- Complete graph `K_4` on `Fin 4` used as a non-degenerate joint-hypothesis witness. -/
def k4WitnessGraph : SimpleGraph (Fin 4) := ⊤

/-- Red edge set `{{0, 1}, {1, 2}}` on `K_4`, giving two red components `{0, 1, 2}` and `{3}`. -/
def k4WitnessRedEdges : Set (Sym2 (Fin 4)) := {s(0, 1), s(1, 2)}

/-- Blue edge set `E(K_4) \ E_r`, containing both internal blue edge `{0, 2}` inside `{0, 1, 2}`
and cross blue edges `{0, 3}, {1, 3}, {2, 3}`. -/
def k4WitnessBlueEdges : Set (Sym2 (Fin 4)) := k4WitnessGraph.edgeSet \ k4WitnessRedEdges

/-- Unconditional non-degenerate joint-hypothesis witness on `K_4` (`n = 4`, `k = 1`, with both
internal and cross blue edges) inhabiting Claim 2.1, Conditions 1 and 2, and the repaired
characterization simultaneously. -/
theorem k4Witness_joint_nonvacuity :
    k4WitnessGraph.Connected ∧
      k4WitnessRedEdges ∪ k4WitnessBlueEdges = k4WitnessGraph.edgeSet ∧
      Disjoint k4WitnessRedEdges k4WitnessBlueEdges ∧
      Condition1 k4WitnessGraph k4WitnessRedEdges 1 ∧
      Condition2 k4WitnessGraph k4WitnessRedEdges 1 ∧
      RepairedCondition2 k4WitnessGraph k4WitnessRedEdges 1 ∧
      ExistsKRedSpanningTree k4WitnessGraph k4WitnessRedEdges 1 := by
  have hconn : k4WitnessGraph.Connected := SimpleGraph.connected_top
  have hred_sub : k4WitnessRedEdges ⊆ k4WitnessGraph.edgeSet := by
    intro e he
    simp only [k4WitnessRedEdges, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl <;>
      simp only [k4WitnessGraph, mem_edgeSet, top_adj, ne_eq] <;> decide
  have hunion : k4WitnessRedEdges ∪ k4WitnessBlueEdges = k4WitnessGraph.edgeSet :=
    Set.union_sdiff_cancel hred_sub
  have hdisj : Disjoint k4WitnessRedEdges k4WitnessBlueEdges := disjoint_sdiff_self_right
  have hradj : ∀ u v : Fin 4, (redGraph k4WitnessGraph k4WitnessRedEdges).Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) := by
    intro u v
    simp only [redGraph_adj, k4WitnessGraph, top_adj, k4WitnessRedEdges, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · exact fun h ↦ h.2
    · intro h
      refine ⟨?_, h⟩
      rintro rfl
      rcases h with h | h <;> fin_cases u <;> simp at h
  have h01 : (redGraph k4WitnessGraph k4WitnessRedEdges).Adj 0 1 := (hradj 0 1).mpr (Or.inl rfl)
  have h12 : (redGraph k4WitnessGraph k4WitnessRedEdges).Adj 1 2 := (hradj 1 2).mpr (Or.inr rfl)
  have hnot03 : ¬ (redGraph k4WitnessGraph k4WitnessRedEdges).Reachable 0 3 := by
    intro ⟨w⟩
    have hstay : ∀ {a b : Fin 4}, (redGraph k4WitnessGraph k4WitnessRedEdges).Walk a b →
        a ≠ 3 → b ≠ 3 := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons x y z hadj _ ih =>
        intro hx
        apply ih
        have hxy := (hradj x y).mp hadj
        fin_cases x <;> fin_cases y <;> simp at hxy hx ⊢
    exact hstay w (by decide) rfl
  let f : Fin 2 → (redGraph k4WitnessGraph k4WitnessRedEdges).ConnectedComponent :=
    ![(redGraph k4WitnessGraph k4WitnessRedEdges).connectedComponentMk 0,
      (redGraph k4WitnessGraph k4WitnessRedEdges).connectedComponentMk 3]
  have hbij : Function.Bijective f := by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd (ConnectedComponent.exact hij) hnot03
      · exact absurd (ConnectedComponent.exact hij.symm) hnot03
      · rfl
    · intro C
      obtain ⟨v, rfl⟩ := C.exists_rep
      fin_cases v
      · exact ⟨0, rfl⟩
      · exact ⟨0, ConnectedComponent.sound h01.reachable⟩
      · exact ⟨0, ConnectedComponent.sound (h01.reachable.trans h12.reachable)⟩
      · exact ⟨1, rfl⟩
  have hrcomp : redComponentCount k4WitnessGraph k4WitnessRedEdges = 2 := by
    rw [redComponentCount_eq, ← Nat.card_congr (Equiv.ofBijective f hbij),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hq : redForestSize k4WitnessGraph k4WitnessRedEdges = 2 := by
    have h := redForestSize_add_redComponentCount k4WitnessGraph k4WitnessRedEdges
    rw [hrcomp, Nat.card_eq_fintype_card, Fintype.card_fin] at h
    omega
  have h1 : Condition1 k4WitnessGraph k4WitnessRedEdges 1 := by
    rw [condition1_iff_le_redForestSize, hq]
    omega
  -- The blue edge `s(0, 2)` is internal to red component `{0, 1, 2}`, so `∑ m_i(b) ≥ 1`.
  have hint02 : (internalBlueGraph k4WitnessGraph k4WitnessRedEdges).Adj 0 2 := by
    refine ⟨blueGraph_adj.mpr ⟨by simp [k4WitnessGraph], ?_⟩, h01.reachable.trans h12.reachable⟩
    simp only [k4WitnessRedEdges, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  have h2 : Condition2 k4WitnessGraph k4WitnessRedEdges 1 := by
    rw [condition2_iff, hq]
    obtain ⟨F_int, hFle, hFacyc, hFreach⟩ :=
      (internalBlueGraph k4WitnessGraph k4WitnessRedEdges).exists_isAcyclic_reachable_eq_le
    have hFcard := ncard_edgeSet_internalBlueForest hFacyc hFreach
    have h02_reach : F_int.Reachable 0 2 := hFreach ▸ hint02.reachable
    obtain ⟨w⟩ := h02_reach
    have hne : F_int.edgeSet.Nonempty := by
      cases w with
      | cons hadj _ => exact ⟨_, F_int.mem_edgeSet.mpr hadj⟩
    have hpos : 0 < F_int.edgeSet.ncard := hne.ncard_pos (Set.toFinite _)
    omega
  have hex : ExistsKRedSpanningTree k4WitnessGraph k4WitnessRedEdges 1 :=
    existsKRedSpanningTree_of_condition1_and_condition2 hconn h1 h2
  have hrep2 : RepairedCondition2 k4WitnessGraph k4WitnessRedEdges 1 :=
    ((existsKRedSpanningTree_iff_repaired hconn k4WitnessRedEdges 1).mp hex).2
  exact ⟨hconn, hunion, hdisj, h1, h2, hrep2, hex⟩

end CounterexampleAndWitnesses

end Papers.arxiv_2401_07341
