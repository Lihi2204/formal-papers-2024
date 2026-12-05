module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán L. Blázsik, Leila Vivien Nagy,
   "Characterization of graphs with orientable total domination number equal to $|V|-1$",
   arXiv:2411.04560 (v1), https://arxiv.org/abs/2411.04560v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04560.Sufficiency
public import Papers.arxiv_2411_04560.NecessityCaseAnalysis
public import Papers.arxiv_2411_04560.NecessityRecursive
public import Papers.arxiv_2411_04560.PositiveOutdegreeHelpers

/-!
# Main Characterization Theorem and General Lower Bound

Completes Theorem `t:main` and the general lower bound $\gamma_t(D) \ge 3$ ($\dom_t(G) \ge 3$)
from Blázsik and Nagy (`arXiv:2411.04560v1`), under standard Lean axioms:

1. **Positive-outdegree necessity**:
   `inFamilyF1_or_inFamilyF2_or_inFamilyF3_of_isExtremalOrientation_positive_outDegree`
   and `inFamilyF1_or_inFamilyF2_or_inFamilyF3_of_isExtremalOrientation`.
2. **Main characterization (`t:main`)**: connected
   (`upperOrientableTotalDomNumber_eq_card_sub_one_iff_connected`,
   `InClassC.upperOrientableTotalDomNumber_eq_card_sub_one_iff_connected`) and general
   (`upperOrientableTotalDomNumber_eq_card_sub_one_iff`,
   `exists_component_families_and_nonempty_cycles_of_not_connected`).
3. **General lower bound**: `three_le_totalDominationNumber_of_isValidOrientation` and
   `three_le_lowerOrientableTotalDomNumber`.

## Source correspondence

- `orientable_total_dom_ZLB_LVN.tex` (`arXiv:2411.04560v1`),
  Sections 1, 3, and 4 (Theorem `t:main`, Figure 7, and $\dom_t(G) \ge 3$).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2411_04560

open Finset SimpleGraph

/-! ### 1. Positive-Outdegree Necessity -/

section PositiveOutdegree

private lemma restrict_validOrientation_of_component {V : Type*} [Fintype V]
    {R : SimpleGraph V} {D_R : Digraph V} (hD_R : IsValidOrientation R D_R)
    (c : R.ConnectedComponent) [Fintype c] :
    IsValidOrientation c.toSimpleGraph { Adj := fun x y : c ↦ D_R.Adj x.1 y.1 } := by
  obtain ⟨hDor, hDin⟩ := isValidOrientation_iff.mp hD_R
  refine isValidOrientation_iff.mpr ⟨⟨fun x y hxy hyx ↦ hDor.1 hxy hyx, ?_⟩, fun x ↦ ?_⟩
  · ext x y; simp only [Digraph.toSimpleGraphInclusive, fromRel_adj]
    refine ⟨fun ⟨_, hor⟩ ↦ (c.toSimpleGraph_adj x.2 y.2).mpr
        (hor.elim hDor.adj_of_adj fun h ↦ (hDor.adj_of_adj h).symm),
      fun hxy ↦ ⟨hxy.ne, hDor.adj_or_adj_of_adj ((c.toSimpleGraph_adj x.2 y.2).mp hxy)⟩⟩
  · obtain ⟨u, hux⟩ := D_R.inDegree_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hDin x.1))
    have huc : u ∈ c := (ConnectedComponent.sound (hDor.adj_of_adj hux).reachable).trans x.2
    exact Digraph.inDegree_pos_iff
      (D := { Adj := fun a b : c ↦ D_R.Adj a.1 b.1 }).mpr ⟨⟨u, huc⟩, hux⟩

private lemma posOutDeg_case1_connected {V : Type*} [Fintype V]
    {G R : SimpleGraph V} {D D_R : Digraph V} {s : V}
    (hconn : G.Connected) (hD : IsExtremalOrientation G D)
    (hDR_ext : IsExtremalOrientation R D_R) (hDR_or : D_R.IsOrientationOf R)
    (hDR_out_s : D_R.outDegree s = 0) (hDR_in_s : 1 ≤ D_R.inDegree s)
    (hRG : R ≤ G) (hG_ind_s : G.induce {v : V | v ≠ s} = R.induce {v : V | v ≠ s})
    (hdiff : ∀ u v : V, G.Adj u v → ¬ R.Adj u v → u = s ∨ v = s)
    (hadded_eq : {v : V | ¬ R.Adj s v ∧ G.Adj s v} = D.outNeighborSet s)
    (hD_out_ne_s : ∀ x : V, x ≠ s →
      D.outNeighborSet x = D_R.outNeighborSet x ∧ D.outDegree x = D_R.outDegree x)
    (hs_out_pos : 1 ≤ D.outDegree s) (hs_out_le : D.outDegree s ≤ 2) (hR_conn : R.Connected) :
    InFamilyF1 G ∨ InFamilyF2 G ∨ InFamilyF3 G := by
  classical
  by_cases hin_ge2 : 2 ≤ D_R.inDegree s
  · obtain ⟨_, hne_U, hcyc_R⟩ :=
      inFamilyF2_of_isExtremalOrientation_outDegree_zero_two_le_inDegree
        hR_conn hDR_ext hDR_out_s hin_ge2
    have hdeg_Gs : 2 ≤ vertexDegree G s := by
      have hsum := isOrientationOf_outDegree_add_inDegree hDR_or s
      have hle := vertexDegree_le_of_inj
        (fun y : R.neighborSet s ↦ (⟨y.1, hRG y.2⟩ : G.neighborSet s))
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
      omega
    exact Or.inr (Or.inl (inFamilyF2_iff.mpr ⟨hconn, s, hdeg_Gs, hne_U, hG_ind_s ▸ hcyc_R⟩))
  · have hin1 : D_R.inDegree s = 1 := by omega
    obtain ⟨k, w, oc, hw0, hsp, hoc_or, hoc_deg, hdeg3⟩ :=
      exists_f1Spine_of_isExtremalOrientation_outDegree_zero_inDegree_one
        hR_conn hDR_ext hDR_out_s hin1
    have hR_f1 : InFamilyF1 R := inFamilyF1_iff.mpr ⟨hR_conn, k, w, hsp⟩
    have hdiff_w0 : ∀ u v : V, G.Adj u v → ¬ R.Adj u v → u = w 0 ∨ v = w 0 := hw0 ▸ hdiff
    have hadded_w0 : {v : V | ¬ R.Adj (w 0) v ∧ G.Adj (w 0) v} = D.outNeighborSet s :=
      hw0 ▸ hadded_eq
    have hncard_added :
        ({v : V | ¬ R.Adj (w 0) v ∧ G.Adj (w 0) v} : Set V).ncard = D.outDegree s := by
      rw [hadded_w0, ← D.outDegree_def]
    rcases (show D.outDegree s = 1 ∨ D.outDegree s = 2 by omega) with hout1 | hout2
    · exact Or.inr (Or.inr (inFamilyF3_iff.mpr ⟨hconn, R, k, w, hR_f1, hsp, hRG, hdiff_w0,
        Or.inl (hncard_added.trans hout1)⟩))
    · refine Or.inr (Or.inr (inFamilyF3_iff.mpr ⟨hconn, R, k, w, hR_f1, hsp, hRG, hdiff_w0,
        Or.inr ⟨hncard_added.trans hout2, ?_⟩⟩))
      by_cases hlast_mem : w (Fin.last k) ∈ {v : V | ¬ R.Adj (w 0) v ∧ G.Adj (w 0) v}
      · left; refine ⟨?_, hlast_mem⟩; by_contra hk1
        have hk_eq : k = 1 := by have := (isF1Spine_iff.mp hsp).1; omega
        have hval1 : (1 : Fin (k + 1)).1 = 1 :=
          show (1 : ℕ) % (k + 1) = 1 from Nat.mod_eq_of_lt (by omega)
        have hadj01 : R.Adj (w 0) (w 1) :=
          spine_path_adj (isF1Spine_iff.mp hsp).2.2.2.1 (by rw [Fin.val_zero, hval1])
        rw [show (1 : Fin (k + 1)) = Fin.last k from Fin.ext (by simp [hk_eq])] at hadj01
        exact hlast_mem.1 hadj01
      · right
        have htarget : ∀ x : V, x ≠ w (Fin.last k) → vertexDegree R x = 3 →
            f1TargetOf k w oc x ∈ {v : V | ¬ R.Adj (w 0) v ∧ G.Adj (w 0) v} := by
          intro x hx_last hx3; obtain ⟨hx_out_deg, hx_out_set⟩ := hdeg3 x hx_last hx3
          have hxs : x ≠ s := fun h ↦ by
            have hdeg0 := (isF1Spine_iff.mp hsp).2.1; rw [hw0, ← h] at hdeg0; omega
          obtain ⟨hset_eq, hdeg_eq⟩ := hD_out_ne_s x hxs
          obtain ⟨z, hzs, hzx⟩ :=
            hD.outNeighborSet_inter_nonempty hxs.symm hout2 (hdeg_eq ▸ hx_out_deg)
          rw [hset_eq, hx_out_set, Set.mem_insert_iff, Set.mem_singleton_iff] at hzx
          rw [hadded_w0]
          exact hzx.elim (fun h ↦ False.elim (hlast_mem (hadded_w0 ▸ h ▸ hzs))) (fun h ↦ h ▸ hzs)
        have hdeg_last : vertexDegree R (w (Fin.last k)) ≤ 3 := by
          have hk := (isF1Spine_iff.mp hsp).1; let predW : V := w ⟨k - 1, by omega⟩
          let S_nbr : Set V := R.neighborSet (w (Fin.last k)) \ {predW}
          have hS_inj : Set.InjOn (f1TargetOf k w oc) S_nbr :=
            (f1TargetOf_injOn w oc hoc_deg).mono fun x hx ↦
              (isF1Spine_adj_last_ne_pred_prop hsp hx.1 (by simpa [predW] using hx.2)).2.1
          have hS_img :
              f1TargetOf k w oc '' S_nbr ⊆ {v : V | ¬ R.Adj (w 0) v ∧ G.Adj (w 0) v} := by
            rintro y ⟨x, hx, rfl⟩
            obtain ⟨hx_last, _, hx_deg3⟩ :=
              isF1Spine_adj_last_ne_pred_prop hsp hx.1 (by simpa [predW] using hx.2)
            exact htarget x hx_last hx_deg3
          have hS_le2 : S_nbr.ncard ≤ 2 := by
            rw [← hS_inj.ncard_image]
            exact (Set.ncard_le_ncard hS_img (Set.toFinite _)).trans (by rw [hncard_added, hout2])
          have hnbr_sub : R.neighborSet (w (Fin.last k)) ⊆ insert predW S_nbr := fun x hx ↦
            by_cases (fun hxp : x = predW ↦ hxp ▸ Set.mem_insert _ _)
              (fun hxp ↦ Set.mem_insert_of_mem _ ⟨hx, hxp⟩)
          rw [vertexDegree_def]; exact (Set.ncard_le_ncard hnbr_sub (Set.toFinite _)).trans
            ((Set.ncard_insert_le _ _).trans (by omega))
        exact ⟨hdeg_last, oc, hoc_or, hoc_deg, htarget⟩

private lemma posOutDeg_case2_deg1 {V : Type*} [Fintype V]
    {G R : SimpleGraph V} {D : Digraph V} {s : V}
    (hconn : G.Connected) (hDor : D.IsOrientationOf G) (hRG : R ≤ G)
    (hG_ind_s : G.induce {v : V | v ≠ s} = R.induce {v : V | v ≠ s})
    (hdiff : ∀ u v : V, G.Adj u v → ¬ R.Adj u v → u = s ∨ v = s)
    (hadded_eq : {v : V | ¬ R.Adj s v ∧ G.Adj s v} = D.outNeighborSet s)
    (hG_adj_s : ∀ v : V, G.Adj s v ↔ R.Adj s v ∨ v ∈ D.outNeighborSet s)
    (c₀ : R.ConnectedComponent) [Fintype c₀] (hs_c₀ : s ∈ c₀)
    (D_c₀ : Digraph c₀) (hDc₀_val : IsValidOrientation c₀.toSimpleGraph D_c₀)
    (hDc₀_out_s : D_c₀.outDegree ⟨s, hs_c₀⟩ = 0)
    (hDc₀_ext : IsExtremalOrientation c₀.toSimpleGraph D_c₀)
    (hc₀_other : ∀ c : R.ConnectedComponent, c ≠ c₀ → IsDisjointUnionOfCycles c.toSimpleGraph)
    (hcomp_has_out : ∀ c : R.ConnectedComponent, c ≠ c₀ → ∃ u ∈ c, D.Adj s u)
    (hex_other_c : ∃ c' : R.ConnectedComponent, c' ≠ c₀)
    (hout1 : D.outDegree s = 1) : InFamilyF1 G ∨ InFamilyF2 G ∨ InFamilyF3 G := by
  classical
  obtain ⟨v₁, hv₁_set⟩ := outDegree_eq_one_iff_exists_unique_outNeighbor.mp hout1
  have hDsv₁ : D.Adj s v₁ := D.mem_outNeighborSet_iff.mp (hv₁_set ▸ Set.mem_singleton v₁)
  obtain ⟨c', hc'_ne⟩ := hex_other_c; obtain ⟨u', hu'c', hDsu'⟩ := hcomp_has_out c' hc'_ne
  have hu'_eq : u' = v₁ := by
    have hmem : u' ∈ D.outNeighborSet s := hDsu'; rwa [hv₁_set, Set.mem_singleton_iff] at hmem
  let c₁ : R.ConnectedComponent := R.connectedComponentMk v₁
  have hc₁_eq : c₁ = c' := by dsimp [c₁]; rw [← hu'_eq]; exact hu'c'
  have hc₁_ne : c₁ ≠ c₀ := hc₁_eq ▸ hc'_ne
  have hv₁_c₁ : v₁ ∈ c₁ := rfl
  have hpart : ∀ x : V, x ∈ c₀ ∨ x ∈ c₁ := fun x ↦ by
    by_cases hxc₀ : R.connectedComponentMk x = c₀
    · exact Or.inl hxc₀
    · obtain ⟨u, huc, hDsu⟩ := hcomp_has_out (R.connectedComponentMk x) hxc₀
      have hmem : u ∈ D.outNeighborSet s := hDsu; rw [hv₁_set, Set.mem_singleton_iff] at hmem
      rw [hmem] at huc; exact Or.inr huc.symm
  have hc₁_cyc : IsDisjointUnionOfCycles c₁.toSimpleGraph := hc₀_other c₁ hc₁_ne
  by_cases hin_c₀ : 2 ≤ D_c₀.inDegree ⟨s, hs_c₀⟩
  · obtain ⟨_, _, hcyc_c₀⟩ := inFamilyF2_of_isExtremalOrientation_outDegree_zero_two_le_inDegree
      c₀.connected_toSimpleGraph hDc₀_ext hDc₀_out_s hin_c₀
    have hdeg_Gs : 2 ≤ vertexDegree G s := by
      have hsum := isOrientationOf_outDegree_add_inDegree
        (isValidOrientation_iff.mp hDc₀_val).1 ⟨s, hs_c₀⟩
      have hle := vertexDegree_le_of_inj
        (fun y : c₀.toSimpleGraph.neighborSet ⟨s, hs_c₀⟩ ↦
          (⟨y.1.1, hRG ((c₀.toSimpleGraph_adj hs_c₀ y.1.2).mp y.2)⟩ : G.neighborSet s))
        fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))
      omega
    have hcyc_G_s : IsDisjointUnionOfCycles (G.induce {v : V | v ≠ s}) := by
      rw [hG_ind_s, isDisjointUnionOfCycles_iff]; intro x
      rcases hpart x.1 with hxc₀ | hxc₁
      · let x₀ : {z : c₀ | z ≠ ⟨s, hs_c₀⟩} := ⟨⟨x.1, hxc₀⟩, fun h ↦ x.2 (congrArg Subtype.val h)⟩
        have hbij : (c₀.toSimpleGraph.induce {z : c₀ | z ≠ ⟨s, hs_c₀⟩}).neighborSet x₀ ≃
            (R.induce {v : V | v ≠ s}).neighborSet x :=
          { toFun := fun y ↦ ⟨⟨y.1.1.1, fun h ↦ y.1.2 (Subtype.ext h)⟩,
              (c₀.toSimpleGraph_adj hxc₀ y.1.1.2).mp y.2⟩
            invFun := fun y ↦
              have hyc₀ : y.1.1 ∈ c₀ := (ConnectedComponent.sound
                (SimpleGraph.induce_adj.mp y.2).reachable).symm.trans hxc₀
              ⟨⟨⟨y.1.1, hyc₀⟩, fun h ↦ y.1.2 (congrArg Subtype.val h)⟩,
                (c₀.toSimpleGraph_adj hxc₀ hyc₀).mpr y.2⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        rw [← vertexDegree_eq_of_equiv hbij]; exact isDisjointUnionOfCycles_iff.mp hcyc_c₀ x₀
      · have hbij : c₁.toSimpleGraph.neighborSet ⟨x.1, hxc₁⟩ ≃
            (R.induce {v : V | v ≠ s}).neighborSet x :=
          { toFun := fun y ↦ ⟨⟨y.1.1, fun h ↦ hc₁_ne (y.1.2.symm.trans (h.symm ▸ hs_c₀))⟩,
              (c₁.toSimpleGraph_adj hxc₁ y.1.2).mp y.2⟩
            invFun := fun y ↦
              have hyc₁ : y.1.1 ∈ c₁ := (ConnectedComponent.sound
                (SimpleGraph.induce_adj.mp y.2).reachable).symm.trans hxc₁
              ⟨⟨y.1.1, hyc₁⟩, (c₁.toSimpleGraph_adj hxc₁ hyc₁).mpr y.2⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        rw [← vertexDegree_eq_of_equiv hbij]
        exact isDisjointUnionOfCycles_iff.mp hc₁_cyc ⟨x.1, hxc₁⟩
    exact Or.inr (Or.inl (inFamilyF2_iff.mpr
      ⟨hconn, s, hdeg_Gs, ⟨v₁, fun h ↦ hc₁_ne (hv₁_c₁.symm.trans (h.symm ▸ hs_c₀))⟩, hcyc_G_s⟩))
  · have hin1_c₀ : D_c₀.inDegree ⟨s, hs_c₀⟩ = 1 := by
      have := hDc₀_ext.one_le_inDegree ⟨s, hs_c₀⟩; omega
    obtain ⟨k₀, w₀, _, hw₀0, hsp₀, _, _, _⟩ :=
      exists_f1Spine_of_isExtremalOrientation_outDegree_zero_inDegree_one
        c₀.connected_toSimpleGraph hDc₀_ext hDc₀_out_s hin1_c₀
    obtain ⟨q₁, p, hq₁, hp_last, hp_adj⟩ := exists_c1_cycle_ending_at hc₁_cyc hv₁_c₁
    have hc₁_s : ∀ x : V, x ∈ c₁ → G.Adj s x → x = v₁ := fun x hxc₁ hGsx ↦ by
      rcases (hG_adj_s x).mp hGsx with hRsx | hx_out
      · exact False.elim (hc₁_ne (hxc₁.symm.trans
          ((ConnectedComponent.sound hRsx.reachable).symm.trans hs_c₀)))
      · rw [hv₁_set, Set.mem_singleton_iff] at hx_out; exact hx_out
    have hs_c₀_extra : ∀ v : c₀, G.Adj s v.1 → ¬ R.Adj s v.1 → v = w₀ (Fin.last k₀) := by
      intro v hGsv hnotR; have hmem : v.1 ∈ D.outNeighborSet s := hadded_eq ▸ ⟨hnotR, hGsv⟩
      rw [hv₁_set, Set.mem_singleton_iff] at hmem
      exact False.elim (hc₁_ne (hv₁_c₁.symm.trans (hmem.symm ▸ v.2)))
    have hsp₀_prop := isF1Spine_iff.mp hsp₀
    exact Or.inr (Or.inr (f3_of_prepend_c1_cycle hconn hRG hdiff c₀ c₁ hc₁_ne hs_c₀ hpart
      hv₁_c₁ (hDor.adj_of_adj hDsv₁) hc₁_s hq₁ p hp_last hp_adj hsp₀_prop.1 w₀ hw₀0
      hsp₀_prop.2.2.2.1 (c1_deleteEdge_deg_ge2 hRG hc₁_ne (p 0).2 hv₁_c₁ _ hsp₀_prop.2.2.1)
      hsp₀_prop.2.2.2.2.1 hs_c₀_extra hsp₀_prop.2.2.2.2.2))

private lemma posOutDeg_case2_deg2_spine_cases {V : Type*} [Finite V] {G R : SimpleGraph V}
    {s v₁ v₂ : V} (hconn : G.Connected) (hRG : R ≤ G)
    (hdiff : ∀ u v : V, G.Adj u v → ¬ R.Adj u v → u = s ∨ v = s)
    (c₀ c₁ : R.ConnectedComponent) (hc₁_ne : c₁ ≠ c₀) (hs_c₀ : s ∈ c₀)
    (hpart : ∀ x : V, x ∈ c₀ ∨ x ∈ c₁) (hv₁_c₁ : v₁ ∈ c₁) (hGsv₁ : G.Adj s v₁)
    (hc₁_s : ∀ x : V, x ∈ c₁ → G.Adj s x → x = v₁) {q₁ : ℕ} (hq₁ : 2 ≤ q₁)
    (p : Fin (q₁ + 1) ≃ c₁) (hp_last : p (Fin.last q₁) = ⟨v₁, hv₁_c₁⟩)
    (hp_adj : ∀ a b : Fin (q₁ + 1), c₁.toSimpleGraph.Adj (p a) (p b) ↔
      b.1 = (a.1 + 1) % (q₁ + 1) ∨ a.1 = (b.1 + 1) % (q₁ + 1))
    (hv₂_c₀ : v₂ ∈ c₀) (hv₂_ne_s : (⟨v₂, hv₂_c₀⟩ : c₀) ≠ ⟨s, hs_c₀⟩)
    (hc₀_extra : ∀ v : c₀, G.Adj s v.1 → ¬ R.Adj s v.1 → v = ⟨v₂, hv₂_c₀⟩)
    (hR'_deg_ge2 : ∀ z : c₀, 2 ≤ vertexDegree c₀.toSimpleGraph z →
      2 ≤ vertexDegree (G.deleteEdges {s((p 0).1, v₁)}) z.1)
    {k₀ : ℕ} {w₀ : Fin (k₀ + 1) ↪ c₀} {oc₀ : Digraph {x : c₀ | x ∉ Set.range w₀}}
    (hw₀0 : w₀ 0 = ⟨s, hs_c₀⟩) (hsp₀ : IsF1Spine c₀.toSimpleGraph k₀ w₀)
    (hoc₀_or : oc₀.IsOrientationOf (c₀.toSimpleGraph.induce {x : c₀ | x ∉ Set.range w₀}))
    (hoc₀_deg : ∀ z : {x : c₀ | x ∉ Set.range w₀},
      (oc₀.inNeighborSet z).ncard = 1 ∧ (oc₀.outNeighborSet z).ncard = 1)
    {u₀ : c₀} (hu₀_ne0 : u₀ ≠ w₀ 0) (hu₀_ne_last : u₀ ≠ w₀ (Fin.last k₀))
    (hu₀_ne_pred : u₀ ≠ w₀ ⟨k₀ - 1, by have := (isF1Spine_iff.mp hsp₀).1; omega⟩)
    (hadj_last_u₀ : c₀.toSimpleGraph.Adj (w₀ (Fin.last k₀)) u₀)
    (hu₀_target : f1TargetOf k₀ w₀ oc₀ u₀ = ⟨v₂, hv₂_c₀⟩)
    (hns_last : c₀.toSimpleGraph.neighborSet (w₀ (Fin.last k₀)) =
      {w₀ ⟨k₀ - 1, by have := (isF1Spine_iff.mp hsp₀).1; omega⟩, u₀}) : InFamilyF3 G := by
  classical
  obtain ⟨hk₀, _, _, hpath₀, hedges₀, hcyc₀⟩ := isF1Spine_iff.mp hsp₀
  by_cases hu₀_range : u₀ ∈ Set.range w₀
  · obtain ⟨rFin, hrFin⟩ := hu₀_range; let r := rFin.1
    have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun h ↦ hu₀_ne0 (hrFin ▸ congrArg w₀ (Fin.ext h))
    have hr_ne_last : r ≠ k₀ := fun h ↦ hu₀_ne_last (hrFin ▸ congrArg w₀ (Fin.ext h))
    have hr_ne_pred : r ≠ k₀ - 1 := fun h ↦ hu₀_ne_pred (hrFin ▸ congrArg w₀ (Fin.ext h))
    have hr_le : r + 2 ≤ k₀ := by have := rFin.2; omega
    have hv₂_eq : (⟨v₂, hv₂_c₀⟩ : c₀) = w₀ ⟨r - 1, by omega⟩ := by
      rw [← hu₀_target, ← hrFin, f1TargetOf_apply_spine k₀ w₀ oc₀ rFin hr1]
    have hr2 : 2 ≤ r := by
      by_contra hr_lt; have hr_eq1 : r = 1 := by omega
      apply hv₂_ne_s; rw [hv₂_eq, ← hw₀0]; exact congrArg w₀ (Fin.ext (by simp [hr_eq1]))
    have hall_range : ∀ z : c₀, z ∈ Set.range w₀ := fun z ↦ by
      by_contra hz; obtain ⟨a, ha, b, hb, hab⟩ :=
        exists_adj_across_cut c₀.connected_toSimpleGraph (⟨0, rfl⟩ : w₀ 0 ∈ Set.range w₀) hz
      exact hb ((adj_range_to_compl_eq_u0 hsp₀ hns_last ha hb hab).symm ▸ ⟨rFin, hrFin⟩)
    let k₂ : ℕ := r - 1
    let t : Fin (k₂ + 1) ↪ c₀ := ⟨fun j ↦ w₀ ⟨j.1, by omega⟩, fun _ _ hab ↦
      Fin.ext (by simpa using congrArg Fin.val (w₀.injective hab))⟩
    have ht0 : t 0 = ⟨s, hs_c₀⟩ := hw₀0
    have ht_last : t (Fin.last k₂) = ⟨v₂, hv₂_c₀⟩ := by
      rw [hv₂_eq]; exact congrArg w₀ (Fin.ext (by simp [k₂]))
    have ht_path : ∀ i : Fin k₂, c₀.toSimpleGraph.Adj (t i.castSucc) (t i.succ) := fun i ↦
      hpath₀ ⟨i.1, by omega⟩
    have ht_deg2 : 2 ≤ vertexDegree c₀.toSimpleGraph (t (Fin.last k₂)) := by
      let v_prev : c₀ := w₀ ⟨r - 2, by omega⟩
      have h1 : c₀.toSimpleGraph.Adj (t (Fin.last k₂)) v_prev := by
        rw [ht_last, hv₂_eq]; exact (spine_path_adj hpath₀ (by simp; omega)).symm
      have h2 : c₀.toSimpleGraph.Adj (t (Fin.last k₂)) u₀ := by
        rw [ht_last, hv₂_eq, ← hrFin]; exact spine_path_adj hpath₀ (by simp [r]; omega)
      have hne : v_prev ≠ u₀ := fun h ↦ by
        have := congrArg Fin.val (w₀.injective (h.trans hrFin.symm)); simp [r] at this; omega
      rw [vertexDegree_def]; exact (Set.ncard_pair hne).symm.le.trans (Set.ncard_le_ncard
        (show ({v_prev, u₀} : Set c₀) ⊆ c₀.toSimpleGraph.neighborSet (t (Fin.last k₂)) from
          fun z hz ↦ hz.elim (fun e ↦ e ▸ h1) (fun e ↦ e ▸ h2)) (Set.toFinite _))
    have ht_edges : ∀ u ∈ Set.range t, ∀ v : c₀, c₀.toSimpleGraph.Adj u v →
        u = t (Fin.last k₂) ∨ v = t (Fin.last k₂) ∨ ∃ i : Fin k₂,
          (u = t i.castSucc ∧ v = t i.succ) ∨ (u = t i.succ ∧ v = t i.castSucc) := by
      rintro _ ⟨a, rfl⟩ v hav; have ha_lt := a.2; dsimp [k₂] at ha_lt
      rcases hedges₀ (w₀ ⟨a.1, by omega⟩) ⟨⟨a.1, by omega⟩, rfl⟩ v hav with
        hlast | hlast_v | ⟨i, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
      · have := congrArg Fin.val (w₀.injective hlast); simp at this; omega
      · have ha_mem : w₀ ⟨a.1, by omega⟩ ∈
            c₀.toSimpleGraph.neighborSet (w₀ (Fin.last k₀)) := hlast_v ▸ hav.symm
        rw [hns_last, Set.mem_insert_iff, Set.mem_singleton_iff] at ha_mem
        rcases ha_mem with h1 | h2
        · have := congrArg Fin.val (w₀.injective h1); simp at this; omega
        · have := congrArg Fin.val (w₀.injective (h2.trans hrFin.symm)); simp at this; omega
      · have hi_eq : i.1 = a.1 := by simpa using congrArg Fin.val (w₀.injective h1.symm)
        by_cases ha_last : a = Fin.last k₂
        · exact Or.inl (congrArg t ha_last)
        · have ha_k2 : a.1 < k₂ :=
            lt_of_le_of_ne (Nat.le_of_lt_succ a.2) (Fin.val_ne_of_ne ha_last)
          exact f1Edges_of_adj_index t (t (Fin.last k₂)) rfl
            (rfl : t ⟨i.1 + 1, by dsimp [k₂]; omega⟩ = w₀ i.succ) (Or.inl (by simp [hi_eq]))
      · have hi_eq : i.1 + 1 = a.1 := by simpa using congrArg Fin.val (w₀.injective h1.symm)
        exact f1Edges_of_adj_index t (t (Fin.last k₂)) rfl
          (rfl : t ⟨i.1, by dsimp [k₂]; omega⟩ = w₀ i.castSucc) (Or.inr (by simp [hi_eq]))
    have ht_cyc :
        IsDisjointUnionOfCycles (c₀.toSimpleGraph.induce {z : c₀ | z ∉ Set.range t}) := by
      rw [isDisjointUnionOfCycles_iff]; intro z
      obtain ⟨a, ha⟩ := hall_range z.1; have ha_lt := a.2
      have ha_ge : r ≤ a.1 := by by_contra hlt; exact z.2 ⟨⟨a.1, by omega⟩, ha⟩
      let U_cyc := {z : c₀ | z ∉ Set.range t}
      have hmem_U : ∀ j : Fin (k₀ + 1), r ≤ j.1 → w₀ j ∈ U_cyc := fun j hj ⟨b, hb⟩ ↦ by
        have := congrArg Fin.val (w₀.injective hb); simp at this; omega
      let prevIdx : Fin (k₀ + 1) := if h : a.1 = r then Fin.last k₀ else ⟨a.1 - 1, by omega⟩
      let nextIdx : Fin (k₀ + 1) := if h : a.1 = k₀ then rFin else ⟨a.1 + 1, by omega⟩
      have hprev_ge : r ≤ prevIdx.1 := by dsimp [prevIdx]; split_ifs <;> simp <;> omega
      have hnext_ge : r ≤ nextIdx.1 := by dsimp [nextIdx]; split_ifs <;> dsimp [r] <;> omega
      have hne_idx : prevIdx ≠ nextIdx := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [prevIdx, nextIdx] at hv
        split_ifs at hv <;> simp at hv <;> omega
      let n1 : U_cyc := ⟨w₀ prevIdx, hmem_U prevIdx hprev_ge⟩
      let n2 : U_cyc := ⟨w₀ nextIdx, hmem_U nextIdx hnext_ge⟩
      have hne12 : n1 ≠ n2 := fun h ↦ hne_idx (w₀.injective (congrArg Subtype.val h))
      have hset : (c₀.toSimpleGraph.induce U_cyc).neighborSet z = {n1, n2} := by
        ext y; simp only [SimpleGraph.mem_neighborSet, SimpleGraph.induce_adj,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun hy ↦ ?_, fun hor ↦ ?_⟩
        · rw [← ha] at hy
          rcases hedges₀ (w₀ a) ⟨a, rfl⟩ y.1 hy with
            hlast | hlast_y | ⟨i, ⟨h1, hy_eq⟩ | ⟨h1, hy_eq⟩⟩
          · have hak : a.1 = k₀ := congrArg Fin.val (w₀.injective hlast)
            have hym : y.1 ∈ c₀.toSimpleGraph.neighborSet (w₀ (Fin.last k₀)) := hlast ▸ hy
            rw [hns_last, Set.mem_insert_iff, Set.mem_singleton_iff] at hym
            rcases hym with hy1 | hy2
            · left; apply Subtype.ext; dsimp [n1, prevIdx]; split_ifs with har
              · exact False.elim (hr_ne_last (har.symm.trans hak))
              · exact hy1.trans (congrArg w₀ (Fin.ext (by simp [hak])))
            · right; apply Subtype.ext; dsimp [n2, nextIdx]; split_ifs; exact hy2.trans hrFin.symm
          · have ham : w₀ a ∈ c₀.toSimpleGraph.neighborSet (w₀ (Fin.last k₀)) :=
              hlast_y ▸ hy.symm
            rw [hns_last, Set.mem_insert_iff, Set.mem_singleton_iff] at ham
            rcases ham with h1 | h2
            · have ha_pred : a.1 = k₀ - 1 := congrArg Fin.val (w₀.injective h1)
              right; apply Subtype.ext; dsimp [n2, nextIdx]; split_ifs with h
              exacts [by omega, hlast_y.trans (congrArg w₀ (Fin.ext (by simp [ha_pred]; omega)))]
            · have ha_r : a.1 = r := congrArg Fin.val (w₀.injective (h2.trans hrFin.symm))
              left; apply Subtype.ext; dsimp [n1, prevIdx]; split_ifs; exact hlast_y
          · have hi_eq : i.1 = a.1 := by simpa using congrArg Fin.val (w₀.injective h1.symm)
            have hak : a.1 ≠ k₀ := fun h ↦ by have := i.2; omega
            right; apply Subtype.ext; dsimp [n2, nextIdx]; split_ifs with h
            exacts [False.elim (hak h), hy_eq.trans (congrArg w₀ (Fin.ext (by simp [hi_eq])))]
          · have hi_eq : i.1 + 1 = a.1 := by simpa using congrArg Fin.val (w₀.injective h1.symm)
            have har : a.1 ≠ r := fun h ↦ y.2 ⟨⟨i.1, by dsimp [k₂]; omega⟩,
              (hy_eq.trans (congrArg w₀ (Fin.ext rfl))).symm⟩
            left; apply Subtype.ext; dsimp [n1, prevIdx]; split_ifs with h
            exacts [False.elim (har h), hy_eq.trans (congrArg w₀ (Fin.ext (by simp; omega)))]
        · rcases hor with rfl | rfl <;> rw [← ha]
          · dsimp [n1, prevIdx]; split_ifs with har
            · rw [show a = rFin from Fin.ext (by simp [r, har]), hrFin]; exact hadj_last_u₀.symm
            · exact (spine_path_adj hpath₀ (by simp; omega)).symm
          · dsimp [n2, nextIdx]; split_ifs with hak
            · rw [show a = Fin.last k₀ from Fin.ext (by simp [hak]), hrFin]; exact hadj_last_u₀
            · exact spine_path_adj hpath₀ (by simp)
      rw [vertexDegree_def, hset, Set.ncard_pair hne12]
    exact f3_of_prepend_c1_cycle hconn hRG hdiff c₀ c₁ hc₁_ne hs_c₀ hpart hv₁_c₁ hGsv₁ hc₁_s
      hq₁ p hp_last hp_adj (by dsimp [k₂]; omega) t ht0 ht_path (hR'_deg_ge2 _ ht_deg2) ht_edges
      (fun v hGsv hnotR ↦ (hc₀_extra v hGsv hnotR).trans ht_last.symm) ht_cyc
  · let U₀ : Set c₀ := {z : c₀ | z ∉ Set.range w₀}; let C_graph := c₀.toSimpleGraph.induce U₀
    let u₀' : U₀ := ⟨u₀, hu₀_range⟩
    obtain ⟨y₂, hy₂⟩ := Set.ncard_eq_one.mp (hoc₀_deg u₀').2
    have hv₂_eq_y₂ : (⟨v₂, hv₂_c₀⟩ : c₀) = y₂.1 := by
      rw [← hu₀_target, f1TargetOf_apply_outside hu₀_range hy₂]
    let v₂' : U₀ := ⟨⟨v₂, hv₂_c₀⟩, hv₂_eq_y₂ ▸ y₂.2⟩
    have hCu₀v₂ : C_graph.Adj u₀' v₂' := by
      rw [show v₂' = y₂ from Subtype.ext hv₂_eq_y₂]
      exact hoc₀_or.adj_of_adj (oc₀.mem_outNeighborSet_iff.mp (hy₂ ▸ Set.mem_singleton y₂))
    have hC_conn : C_graph.Connected := by
      let A : Set c₀ :=
        {z : c₀ | z ∈ Set.range w₀ ∨ ∃ hz : z ∉ Set.range w₀, C_graph.Reachable u₀' ⟨z, hz⟩}
      have hall_A : ∀ z : c₀, z ∈ A := fun z ↦ by
        by_contra hz; obtain ⟨a, haA, b, hbA, hab⟩ :=
          exists_adj_across_cut c₀.connected_toSimpleGraph (Or.inl ⟨0, rfl⟩ : w₀ 0 ∈ A) hz
        have hb_not : b ∉ Set.range w₀ := fun hbr ↦ hbA (Or.inl hbr)
        rcases haA with ha | ⟨ha_not, ha_reach⟩
        · exact hbA (Or.inr ⟨hb_not,
            (adj_range_to_compl_eq_u0 hsp₀ hns_last ha hb_not hab).symm ▸ Reachable.refl _⟩)
        · exact hbA (Or.inr ⟨hb_not, ha_reach.trans
            (SimpleGraph.induce_adj.mpr hab : C_graph.Adj ⟨a, ha_not⟩ ⟨b, hb_not⟩).reachable⟩)
      have : Nonempty U₀ := ⟨u₀'⟩; refine Connected.mk fun x y ↦ ?_
      have hr : ∀ z : U₀, C_graph.Reachable u₀' z := fun z ↦
        (hall_A z.1).elim (fun hz ↦ False.elim (z.2 hz)) (fun ⟨_, h⟩ ↦ h)
      exact (hr x).symm.trans (hr y)
    obtain ⟨q₂, c_cyc, hq₂, hc0, hclast, hc_adj⟩ :=
      exists_cycle_equiv_of_connected_two_regular hC_conn hcyc₀ hCu₀v₂
    let cEmb : Fin (q₂ + 1) ↪ c₀ :=
      ⟨fun b ↦ (c_cyc b).1, fun _ _ h ↦ c_cyc.injective (Subtype.ext h)⟩
    have hdisj : ∀ a b, w₀ a ≠ cEmb b := fun a b h ↦ (c_cyc b).2 ⟨a, h⟩
    let k₂ : ℕ := k₀ + 1 + q₂; let t : Fin (k₂ + 1) ↪ c₀ := concatFinEmb w₀ cEmb hdisj
    have ht_w : ∀ (a : Fin (k₀ + 1)) (ha : a.1 < k₂ + 1), t ⟨a.1, ha⟩ = w₀ a :=
      concatFinEmb_left w₀ cEmb hdisj
    have ht_c : ∀ (b : Fin (q₂ + 1)) (hb : k₀ + 1 + b.1 < k₂ + 1),
        t ⟨k₀ + 1 + b.1, hb⟩ = (c_cyc b).1 := concatFinEmb_right w₀ cEmb hdisj
    have ht0 : t 0 = ⟨s, hs_c₀⟩ := (ht_w 0 (by dsimp [k₂]; omega)).trans hw₀0
    have ht_last : t (Fin.last k₂) = ⟨v₂, hv₂_c₀⟩ := by
      rw [show Fin.last k₂ = ⟨k₀ + 1 + (Fin.last q₂).1, by dsimp [k₂]; omega⟩ from
        Fin.ext (by simp [k₂]), ht_c, hclast]
    have ht_path : ∀ i : Fin k₂, c₀.toSimpleGraph.Adj (t i.castSucc) (t i.succ) := fun i ↦ by
      have hi_lt := i.2; dsimp [k₂] at hi_lt
      by_cases hi1 : i.1 < k₀
      · rw [concatFinEmb_eq_left w₀ cEmb hdisj _ (by simp only [Fin.val_castSucc]; omega),
          concatFinEmb_eq_left w₀ cEmb hdisj _ (by simp only [Fin.val_succ]; omega)]
        exact spine_path_adj hpath₀ (by simp)
      · by_cases hi2 : i.1 = k₀
        · rw [concatFinEmb_eq_left w₀ cEmb hdisj _ (by simp only [Fin.val_castSucc]; omega),
            concatFinEmb_eq_right w₀ cEmb hdisj _ (by simp only [Fin.val_succ]; omega)]
          change c₀.toSimpleGraph.Adj (w₀ ⟨i.castSucc.1, _⟩) (c_cyc ⟨i.succ.1 - (k₀ + 1), _⟩).1
          rw [show (⟨i.castSucc.1, _⟩ : Fin (k₀ + 1)) = Fin.last k₀ from
              Fin.ext (by simp [Fin.val_castSucc, hi2]),
            show (⟨i.succ.1 - (k₀ + 1), _⟩ : Fin (q₂ + 1)) = 0 from
              Fin.ext (by simp [Fin.val_succ, hi2]), hc0]
          exact hadj_last_u₀
        · rw [concatFinEmb_eq_right w₀ cEmb hdisj _ (by simp only [Fin.val_castSucc]; omega),
            concatFinEmb_eq_right w₀ cEmb hdisj _ (by simp only [Fin.val_succ]; omega)]
          exact SimpleGraph.induce_adj.mp ((hc_adj _ _).mpr (Or.inl (by
            simp [Nat.mod_eq_of_lt (by omega : i.1 - (k₀ + 1) + 1 < q₂ + 1)]; omega)))
    have ht_deg2 : 2 ≤ vertexDegree c₀.toSimpleGraph (t (Fin.last k₂)) := by
      rw [ht_last]; exact (isDisjointUnionOfCycles_iff.mp hcyc₀ v₂').symm.le.trans
        (vertexDegree_le_of_inj
          (fun y : C_graph.neighborSet v₂' ↦
            (⟨y.1.1, y.2⟩ : c₀.toSimpleGraph.neighborSet ⟨v₂, hv₂_c₀⟩))
          fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)))
    have ht_edges : ∀ u ∈ Set.range t, ∀ v : c₀, c₀.toSimpleGraph.Adj u v →
        u = t (Fin.last k₂) ∨ v = t (Fin.last k₂) ∨ ∃ i : Fin k₂,
          (u = t i.castSucc ∧ v = t i.succ) ∨ (u = t i.succ ∧ v = t i.castSucc) := by
      rintro _ ⟨a, rfl⟩ v hav; have ha_lt := a.2; dsimp [k₂] at ha_lt
      by_cases ha : a.1 ≤ k₀
      · let a' : Fin (k₀ + 1) := ⟨a.1, by omega⟩
        have hat : t a = w₀ a' := concatFinEmb_eq_left w₀ cEmb hdisj a ha; rw [hat] at hav
        rcases hedges₀ (w₀ a') ⟨a', rfl⟩ v hav with
          hlast | hlast_v | ⟨i, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
        · have ha_eq : a.1 = k₀ := congrArg Fin.val (w₀.injective hlast)
          have hv_mem : v ∈ c₀.toSimpleGraph.neighborSet (w₀ (Fin.last k₀)) := hlast ▸ hav
          rw [hns_last, Set.mem_insert_iff, Set.mem_singleton_iff] at hv_mem
          rcases hv_mem with rfl | rfl
          · exact f1Edges_of_adj_index t (t (Fin.last k₂)) (rfl : t a = t a)
              (ht_w ⟨k₀ - 1, by omega⟩ (by dsimp [k₂]; omega)) (Or.inr (by simp [ha_eq]; omega))
          · exact f1Edges_of_adj_index t (t (Fin.last k₂)) (rfl : t a = t a)
              ((ht_c 0 (by dsimp [k₂]; omega)).trans (congrArg Subtype.val hc0))
              (Or.inl (by simp [ha_eq]))
        · have ha_mem :
              w₀ a' ∈ c₀.toSimpleGraph.neighborSet (w₀ (Fin.last k₀)) := hlast_v ▸ hav.symm
          rw [hns_last, Set.mem_insert_iff, Set.mem_singleton_iff] at ha_mem
          rcases ha_mem with h1 | h2
          · exact f1Edges_of_adj_index t (t (Fin.last k₂)) (rfl : t a = t a)
              ((ht_w (Fin.last k₀) (by dsimp [k₂]; omega)).trans hlast_v.symm)
              (Or.inl (by
                have h := congrArg Fin.val (w₀.injective h1)
                dsimp [a'] at h; simp only [Fin.val_last]; omega))
          · exact False.elim (hu₀_range ⟨a', h2⟩)
        · exact f1Edges_of_adj_index t (t (Fin.last k₂)) (rfl : t a = t a)
            (ht_w i.succ (by have := i.succ.2; dsimp [k₂]; omega))
            (Or.inl (by
              have h := congrArg Fin.val (w₀.injective h1)
              simp only [Fin.val_castSucc] at h; dsimp [a'] at h
              simp only [Fin.val_succ]; omega))
        · exact f1Edges_of_adj_index t (t (Fin.last k₂)) (rfl : t a = t a)
            (ht_w i.castSucc (by have := i.castSucc.2; dsimp [k₂]; omega))
            (Or.inr (by
              have h := congrArg Fin.val (w₀.injective h1)
              simp only [Fin.val_succ] at h; dsimp [a'] at h
              simp only [Fin.val_castSucc]; omega))
      · let a' : Fin (q₂ + 1) := ⟨a.1 - (k₀ + 1), by omega⟩
        have hat : t a = (c_cyc a').1 := concatFinEmb_eq_right w₀ cEmb hdisj a (by omega)
        rw [hat] at hav
        by_cases hvr : v ∈ Set.range w₀
        · rcases hedges₀ v hvr (c_cyc a').1 hav.symm with rfl | hlast_c | ⟨i, ⟨_, h2⟩ | ⟨_, h2⟩⟩
          · have hc_mem :
                (c_cyc a').1 ∈ c₀.toSimpleGraph.neighborSet (w₀ (Fin.last k₀)) := hav.symm
            rw [hns_last, Set.mem_insert_iff, Set.mem_singleton_iff] at hc_mem
            rcases hc_mem with h1 | h2
            · exact False.elim ((c_cyc a').2 ⟨⟨k₀ - 1, by omega⟩, h1.symm⟩)
            · have ha_eq : a.1 = k₀ + 1 := by
                have := congrArg Fin.val
                  (c_cyc.injective (Subtype.ext (h2.trans (congrArg Subtype.val hc0.symm))))
                dsimp [a'] at this; omega
              exact f1Edges_of_adj_index t (t (Fin.last k₂)) (rfl : t a = t a)
                (ht_w (Fin.last k₀) (by dsimp [k₂]; omega)) (Or.inr (by simp [ha_eq]))
          exacts [False.elim ((c_cyc a').2 ⟨Fin.last k₀, hlast_c.symm⟩),
            False.elim ((c_cyc a').2 ⟨i.succ, h2.symm⟩),
            False.elim ((c_cyc a').2 ⟨i.castSucc, h2.symm⟩)]
        · obtain ⟨b', hb'⟩ := c_cyc.surjective ⟨v, hvr⟩
          have hb'_lt : k₀ + 1 + b'.1 < k₂ + 1 := by have := b'.2; dsimp [k₂]; omega
          rcases (hc_adj a' b').mp (hb' ▸ hav) with hb1 | ha1
          · by_cases haq : a'.1 = q₂
            · left; rw [hat, ht_last, show a' = Fin.last q₂ from Fin.ext haq, hclast]
            · rw [Nat.mod_eq_of_lt (by omega)] at hb1
              exact f1Edges_of_adj_index t (t (Fin.last k₂)) (rfl : t a = t a)
                ((ht_c b' hb'_lt).trans (congrArg Subtype.val hb'))
                (Or.inl (by dsimp [a'] at hb1 ⊢; omega))
          · by_cases hbq : b'.1 = q₂
            · right; left; rw [ht_last]
              exact congrArg Subtype.val
                (hb'.symm.trans ((Fin.ext hbq : b' = Fin.last q₂) ▸ hclast))
            · rw [Nat.mod_eq_of_lt (by omega)] at ha1
              exact f1Edges_of_adj_index t (t (Fin.last k₂)) (rfl : t a = t a)
                ((ht_c b' hb'_lt).trans (congrArg Subtype.val hb'))
                (Or.inr (by dsimp [a'] at ha1 ⊢; omega))
    have ht_cyc :
        IsDisjointUnionOfCycles (c₀.toSimpleGraph.induce {z : c₀ | z ∉ Set.range t}) := by
      rw [isDisjointUnionOfCycles_iff]; intro z; exfalso; apply z.2
      change z.1 ∈ Set.range (concatFinEmb w₀ cEmb hdisj); rw [mem_range_concatFinEmb_iff]
      by_cases hzr : z.1 ∈ Set.range w₀
      · exact Or.inl hzr
      · obtain ⟨b', hb'⟩ := c_cyc.surjective ⟨z.1, hzr⟩; exact Or.inr ⟨b', congrArg Subtype.val hb'⟩
    exact f3_of_prepend_c1_cycle hconn hRG hdiff c₀ c₁ hc₁_ne hs_c₀ hpart hv₁_c₁ hGsv₁ hc₁_s
      hq₁ p hp_last hp_adj (by dsimp [k₂]; omega) t ht0 ht_path (hR'_deg_ge2 _ ht_deg2) ht_edges
      (fun v hGsv hnotR ↦ (hc₀_extra v hGsv hnotR).trans ht_last.symm) ht_cyc

private lemma posOutDeg_case2_deg2 {V : Type*} [Fintype V]
    {G R : SimpleGraph V} {D D_R : Digraph V} {s : V}
    (hconn : G.Connected) (hD : IsExtremalOrientation G D) (hDor : D.IsOrientationOf G)
    (hDR_or : D_R.IsOrientationOf R) (hDR_adj : ∀ u v : V, D_R.Adj u v ↔ D.Adj u v ∧ u ≠ s)
    (hRG : R ≤ G) (hdiff : ∀ u v : V, G.Adj u v → ¬ R.Adj u v → u = s ∨ v = s)
    (hadded_eq : {v : V | ¬ R.Adj s v ∧ G.Adj s v} = D.outNeighborSet s)
    (hG_adj_s : ∀ v : V, G.Adj s v ↔ R.Adj s v ∨ v ∈ D.outNeighborSet s)
    (c₀ : R.ConnectedComponent) [Fintype c₀] (hs_c₀ : s ∈ c₀)
    (D_c₀ : Digraph c₀) (hDc₀_adj : ∀ x y : c₀, D_c₀.Adj x y ↔ D_R.Adj x.1 y.1)
    (hDc₀_val : IsValidOrientation c₀.toSimpleGraph D_c₀)
    (hDc₀_out_s : D_c₀.outDegree ⟨s, hs_c₀⟩ = 0)
    (hDc₀_ext : IsExtremalOrientation c₀.toSimpleGraph D_c₀)
    (hc₀_other : ∀ c : R.ConnectedComponent, c ≠ c₀ → IsDisjointUnionOfCycles c.toSimpleGraph)
    (hcomp_has_out : ∀ c : R.ConnectedComponent, c ≠ c₀ → ∃ u ∈ c, D.Adj s u)
    (hex_other_c : ∃ c' : R.ConnectedComponent, c' ≠ c₀)
    (hout2 : D.outDegree s = 2) : InFamilyF1 G ∨ InFamilyF2 G ∨ InFamilyF3 G := by
  classical
  have hD_c₀_out_sub : ∀ z : c₀, z ≠ ⟨s, hs_c₀⟩ → D.outDegree z.1 = D_c₀.outDegree z ∧
      ∀ y : V, D.Adj z.1 y → ∃ hy : y ∈ c₀, D_c₀.Adj z ⟨y, hy⟩ := fun z hzs ↦ by
    have hzs_val : z.1 ≠ s := fun h ↦ hzs (Subtype.ext h)
    have hall : ∀ y : V, D.Adj z.1 y → ∃ hy : y ∈ c₀, D_c₀.Adj z ⟨y, hy⟩ := fun y hzy ↦
      have hDR : D_R.Adj z.1 y := (hDR_adj z.1 y).mpr ⟨hzy, hzs_val⟩
      ⟨(ConnectedComponent.sound (hDR_or.adj_of_adj hDR).reachable).symm.trans z.2,
        (hDc₀_adj z ⟨y, _⟩).mpr hDR⟩
    have hbij : D_c₀.outNeighborSet z ≃ D.outNeighborSet z.1 :=
      { toFun := fun y ↦ ⟨y.1.1, ((hDR_adj z.1 y.1.1).mp ((hDc₀_adj z y.1).mp y.2)).1⟩
        invFun := fun y ↦ ⟨⟨y.1, (hall y.1 y.2).1⟩, (hall y.1 y.2).2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [D.outDegree_def, D_c₀.outDegree_def, ← Nat.card_coe_set_eq, ← Nat.card_congr hbij,
      Nat.card_coe_set_eq]; exact ⟨rfl, hall⟩
  have hex_u₀ : ∃ u₀ : c₀, u₀ ≠ ⟨s, hs_c₀⟩ ∧ D_c₀.outDegree u₀ = 2 := by
    by_contra hno; push Not at hno
    have hle_out : ∀ x : c₀, D_c₀.outDegree x ≤ if x = ⟨s, hs_c₀⟩ then 0 else 1 := fun x ↦ by
      split_ifs with hxs
      · subst hxs; rw [hDc₀_out_s]
      · have hle2 : D_c₀.outDegree x ≤ 2 :=
          (hD_c₀_out_sub x hxs).1 ▸ hD.outDegree_le_two x.1
        have hne2 := hno x hxs; omega
    have hsum_out : ∑ x : c₀, D_c₀.outDegree x ≤ Fintype.card c₀ - 1 := by
      calc ∑ x : c₀, D_c₀.outDegree x
          ≤ ∑ x : c₀, (if x = ⟨s, hs_c₀⟩ then 0 else 1) := Finset.sum_le_sum fun x _ ↦ hle_out x
        _ = ∑ _x ∈ Finset.univ.erase (⟨s, hs_c₀⟩ : c₀), 1 := by
            rw [← Finset.add_sum_erase Finset.univ (fun x : c₀ ↦ if x = ⟨s, hs_c₀⟩ then 0 else 1)
              (Finset.mem_univ (⟨s, hs_c₀⟩ : c₀)),
              ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), zero_add]
            exact Finset.sum_congr rfl fun x hx ↦
              ite_eq_right_iff.mpr fun h ↦ False.elim ((Finset.mem_erase.mp hx).1 h)
        _ = Fintype.card c₀ - 1 := by
            rw [Finset.sum_const, smul_eq_mul, mul_one,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hsum_in : Fintype.card c₀ ≤ ∑ x : c₀, D_c₀.inDegree x :=
      calc Fintype.card c₀ = ∑ _ : c₀, 1 := by simp
        _ ≤ ∑ x : c₀, D_c₀.inDegree x :=
          Finset.sum_le_sum fun x _ ↦ (isValidOrientation_iff.mp hDc₀_val).2 x
    have heq_sum := D_c₀.sum_outDegree_eq_sum_inDegree
    have : Nonempty c₀ := ⟨⟨s, hs_c₀⟩⟩; have := Fintype.card_pos (α := c₀); omega
  obtain ⟨u₀, hu₀_ne_s, hu₀_out2⟩ := hex_u₀
  have hu₀_ne_s_val : u₀.1 ≠ s := fun h ↦ hu₀_ne_s (Subtype.ext h)
  obtain ⟨v₂, hv₂_s, hv₂_u₀⟩ := hD.outNeighborSet_inter_nonempty hu₀_ne_s_val.symm hout2
    ((hD_c₀_out_sub u₀ hu₀_ne_s).1 ▸ hu₀_out2)
  have hv₂_c₀ : v₂ ∈ c₀ := ((hD_c₀_out_sub u₀ hu₀_ne_s).2 v₂ hv₂_u₀).1
  obtain ⟨c', hc'_ne⟩ := hex_other_c; obtain ⟨v₁, hv₁_c', hDsv₁⟩ := hcomp_has_out c' hc'_ne
  have hv₁_ne_v₂ : v₁ ≠ v₂ := fun h ↦ hc'_ne (hv₁_c'.symm.trans (h ▸ hv₂_c₀))
  have hD_out_s_set : D.outNeighborSet s = {v₁, v₂} :=
    (Set.eq_of_subset_of_ncard_le (by rintro z (rfl | rfl) <;> assumption)
      (by rw [Set.ncard_pair hv₁_ne_v₂, ← D.outDegree_def, hout2]) (Set.toFinite _)).symm
  let c₁ : R.ConnectedComponent := R.connectedComponentMk v₁
  have hc₁_eq : c₁ = c' := hv₁_c'; have hc₁_ne : c₁ ≠ c₀ := hc₁_eq ▸ hc'_ne
  have hv₁_c₁ : v₁ ∈ c₁ := rfl
  have hv₁_not_c₀ : v₁ ∉ c₀ := fun h ↦ hc₁_ne (hv₁_c₁.symm.trans h)
  have hpart : ∀ x : V, x ∈ c₀ ∨ x ∈ c₁ := fun x ↦ by
    by_cases hxc₀ : R.connectedComponentMk x = c₀
    · exact Or.inl hxc₀
    · obtain ⟨u, huc, hDsu⟩ := hcomp_has_out (R.connectedComponentMk x) hxc₀
      have hmem : u ∈ D.outNeighborSet s := hDsu
      rw [hD_out_s_set, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with hu_eq | hu_eq
      · rw [hu_eq] at huc; exact Or.inr huc.symm
      · rw [hu_eq] at huc; exact False.elim (hxc₀ (huc.symm.trans hv₂_c₀))
  have hc₁_cyc : IsDisjointUnionOfCycles c₁.toSimpleGraph := hc₀_other c₁ hc₁_ne
  have hv₂_ne_s : (⟨v₂, hv₂_c₀⟩ : c₀) ≠ ⟨s, hs_c₀⟩ := fun h ↦ by
    have hval : v₂ = s := congrArg Subtype.val h
    exact hDor.isLoopless.not_adj_self s (by simpa [hval] using D.mem_outNeighborSet_iff.mp hv₂_s)
  have hin1_c₀ : D_c₀.inDegree ⟨s, hs_c₀⟩ = 1 := by
    by_contra hne1
    have hin2 : 2 ≤ D_c₀.inDegree ⟨s, hs_c₀⟩ := by
      have := hDc₀_ext.one_le_inDegree ⟨s, hs_c₀⟩; omega
    obtain ⟨_, _, hcyc_c₀⟩ := inFamilyF2_of_isExtremalOrientation_outDegree_zero_two_le_inDegree
      c₀.connected_toSimpleGraph hDc₀_ext hDc₀_out_s hin2
    have hnot_le1 : ¬ ({z : c₀ | D_c₀.Adj z ⟨s, hs_c₀⟩} : Set c₀).ncard ≤ 1 := by
      rw [show ({z : c₀ | D_c₀.Adj z ⟨s, hs_c₀⟩} : Set c₀).ncard = D_c₀.inDegree ⟨s, hs_c₀⟩ from
        (D_c₀.inDegree_def ⟨s, hs_c₀⟩).symm]; omega
    rw [Set.ncard_le_one (Set.toFinite _)] at hnot_le1; push Not at hnot_le1
    obtain ⟨z₁, hz₁, z₂, hz₂, hz12⟩ := hnot_le1
    let Dc₀' : Digraph {x : c₀ | x ≠ ⟨s, hs_c₀⟩} := D_c₀.induce _
    have hDc₀'_val :
        IsValidOrientation (c₀.toSimpleGraph.induce {x : c₀ | x ≠ ⟨s, hs_c₀⟩}) Dc₀' := by
      refine isValidOrientation_iff.mpr
        ⟨(isValidOrientation_iff.mp hDc₀_val).1.induce _, fun x ↦ ?_⟩
      obtain ⟨w, hwx⟩ := D_c₀.inDegree_pos_iff.mp
        (by have := hDc₀_ext.one_le_inDegree x.1; omega : 0 < D_c₀.inDegree x.1)
      exact Dc₀'.inDegree_pos_iff.mpr ⟨⟨w, fun h ↦
        D_c₀.outDegree_eq_zero_iff.mp hDc₀_out_s x.1 (h ▸ hwx)⟩, Digraph.induce_adj.mpr hwx⟩
    have hdeg_c₀' := hcyc_c₀.inDegree_and_outDegree_eq_one hDc₀'_val
    have hz_adj_v₂ : ∀ z : c₀, D_c₀.Adj z ⟨s, hs_c₀⟩ → D_c₀.Adj z ⟨v₂, hv₂_c₀⟩ := fun z hzs ↦ by
      have hz_ne_s : z ≠ ⟨s, hs_c₀⟩ :=
        (isValidOrientation_iff.mp hDc₀_val).1.isLoopless.ne_of_adj hzs
      obtain ⟨y, hy⟩ := outDegree_eq_one_iff_exists_unique_outNeighbor.mp (hdeg_c₀' ⟨z, hz_ne_s⟩).2
      have hzy : D_c₀.Adj z y.1 := (Digraph.induce_adj (D := D_c₀)).mp
        (Dc₀'.mem_outNeighborSet_iff.mp (hy ▸ Set.mem_singleton y))
      have hDc₀_out_ge2 : 2 ≤ D_c₀.outDegree z := by
        rw [D_c₀.outDegree_def]
        exact (Set.ncard_pair y.2.symm).symm.le.trans (Set.ncard_le_ncard
          (by rintro w (rfl | rfl) <;> assumption : ({⟨s, hs_c₀⟩, y.1} : Set c₀) ⊆ _)
          (Set.toFinite _))
      have hDz_out2 : D.outDegree z.1 = 2 :=
        le_antisymm (hD.outDegree_le_two z.1) ((hD_c₀_out_sub z hz_ne_s).1 ▸ hDc₀_out_ge2)
      obtain ⟨w, hws, hwz⟩ := hD.outNeighborSet_inter_nonempty
        (fun h : s = z.1 ↦ hz_ne_s (Subtype.ext h.symm)) hout2 hDz_out2
      rw [hD_out_s_set, Set.mem_insert_iff, Set.mem_singleton_iff] at hws
      obtain ⟨hwc₀, hDzw⟩ := (hD_c₀_out_sub z hz_ne_s).2 w hwz
      exact hws.elim (fun h ↦ False.elim (hv₁_not_c₀ (h ▸ hwc₀))) (fun h ↦ h ▸ hDzw)
    have hz₁_ne : z₁ ≠ ⟨s, hs_c₀⟩ :=
      (isValidOrientation_iff.mp hDc₀_val).1.isLoopless.ne_of_adj hz₁
    have hz₂_ne : z₂ ≠ ⟨s, hs_c₀⟩ :=
      (isValidOrientation_iff.mp hDc₀_val).1.isLoopless.ne_of_adj hz₂
    have hsub : ({⟨z₁, hz₁_ne⟩, ⟨z₂, hz₂_ne⟩} : Set {x : c₀ | x ≠ ⟨s, hs_c₀⟩}) ⊆
        Dc₀'.inNeighborSet ⟨⟨v₂, hv₂_c₀⟩, hv₂_ne_s⟩ := by
      rintro w (rfl | rfl) <;> exact Digraph.induce_adj.mpr (hz_adj_v₂ _ (by assumption))
    have hne12 : (⟨z₁, hz₁_ne⟩ : {x : c₀ | x ≠ ⟨s, hs_c₀⟩}) ≠ ⟨z₂, hz₂_ne⟩ :=
      fun h ↦ hz12 (congrArg Subtype.val h)
    have hle2 := (Set.ncard_pair hne12).symm.le.trans (Set.ncard_le_ncard hsub (Set.toFinite _))
    rw [← Dc₀'.inDegree_def, (hdeg_c₀' ⟨⟨v₂, hv₂_c₀⟩, hv₂_ne_s⟩).1] at hle2; omega
  obtain ⟨k₀, w₀, oc₀, hw₀0, hsp₀, hoc₀_or, hoc₀_deg, hdeg3₀⟩ :=
    exists_f1Spine_of_isExtremalOrientation_outDegree_zero_inDegree_one
      c₀.connected_toSimpleGraph hDc₀_ext hDc₀_out_s hin1_c₀
  obtain ⟨q₁, p, hq₁, hp_last, hp_adj⟩ := exists_c1_cycle_ending_at hc₁_cyc hv₁_c₁
  have hc₁_s : ∀ x : V, x ∈ c₁ → G.Adj s x → x = v₁ := fun x hxc₁ hGsx ↦ by
    rcases (hG_adj_s x).mp hGsx with hRsx | hx_out
    · exact False.elim (hc₁_ne (hxc₁.symm.trans
        ((ConnectedComponent.sound hRsx.reachable).symm.trans hs_c₀)))
    · rw [hD_out_s_set, Set.mem_insert_iff, Set.mem_singleton_iff] at hx_out
      exact hx_out.resolve_right fun hxv₂ ↦ hc₁_ne (hxc₁.symm.trans (hxv₂ ▸ hv₂_c₀))
  have hc₀_extra : ∀ v : c₀, G.Adj s v.1 → ¬ R.Adj s v.1 → v = ⟨v₂, hv₂_c₀⟩ := by
    intro v hGsv hnotR; have hmem : v.1 ∈ D.outNeighborSet s := hadded_eq ▸ ⟨hnotR, hGsv⟩
    rw [hD_out_s_set, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    exact hmem.elim (fun h ↦ False.elim (hv₁_not_c₀ (h ▸ v.2))) (fun h ↦ Subtype.ext h)
  have hR'_deg_ge2 : ∀ z : c₀, 2 ≤ vertexDegree c₀.toSimpleGraph z →
      2 ≤ vertexDegree (G.deleteEdges {s((p 0).1, v₁)}) z.1 :=
    c1_deleteEdge_deg_ge2 hRG hc₁_ne (p 0).2 hv₁_c₁
  by_cases hv₂_last : (⟨v₂, hv₂_c₀⟩ : c₀) = w₀ (Fin.last k₀)
  · have hsp₀_prop := isF1Spine_iff.mp hsp₀
    exact Or.inr (Or.inr (f3_of_prepend_c1_cycle hconn hRG hdiff c₀ c₁ hc₁_ne hs_c₀ hpart
      hv₁_c₁ (hDor.adj_of_adj hDsv₁) hc₁_s hq₁ p hp_last hp_adj hsp₀_prop.1 w₀ hw₀0
      hsp₀_prop.2.2.2.1 (hR'_deg_ge2 _ hsp₀_prop.2.2.1) hsp₀_prop.2.2.2.2.1
      (fun v hGsv hnotR ↦ (hc₀_extra v hGsv hnotR).trans hv₂_last) hsp₀_prop.2.2.2.2.2))
  · have htarget_v₂ : ∀ z : c₀, z ≠ w₀ (Fin.last k₀) →
        vertexDegree c₀.toSimpleGraph z = 3 → f1TargetOf k₀ w₀ oc₀ z = ⟨v₂, hv₂_c₀⟩ := by
      intro z hz_last hz3; obtain ⟨hz_out2, hz_out_set⟩ := hdeg3₀ z hz_last hz3
      have hz_ne_s : z ≠ ⟨s, hs_c₀⟩ := fun h ↦ by
        have hdeg0 := (isF1Spine_iff.mp hsp₀).2.1; rw [hw₀0, ← h] at hdeg0; omega
      obtain ⟨w, hws, hwz⟩ := hD.outNeighborSet_inter_nonempty
        (fun h : s = z.1 ↦ hz_ne_s (Subtype.ext h.symm)) hout2
        ((hD_c₀_out_sub z hz_ne_s).1 ▸ hz_out2)
      obtain ⟨hwc₀, hDzw⟩ := (hD_c₀_out_sub z hz_ne_s).2 w hwz
      rw [hD_out_s_set, Set.mem_insert_iff, Set.mem_singleton_iff] at hws
      rcases hws with rfl | rfl
      · exact False.elim (hv₁_not_c₀ hwc₀)
      · have hw_mem : (⟨w, hwc₀⟩ : c₀) ∈ D_c₀.outNeighborSet z := hDzw
        rw [hz_out_set, Set.mem_insert_iff, Set.mem_singleton_iff] at hw_mem
        exact (hw_mem.resolve_left hv₂_last).symm
    have hk₀ : 1 ≤ k₀ := (isF1Spine_iff.mp hsp₀).1; let pred₀ : c₀ := w₀ ⟨k₀ - 1, by omega⟩
    have hlast_deg2 : vertexDegree c₀.toSimpleGraph (w₀ (Fin.last k₀)) = 2 := by
      let S_nbr := c₀.toSimpleGraph.neighborSet (w₀ (Fin.last k₀)) \ {pred₀}
      have hS_le1 : S_nbr.ncard ≤ 1 := by
        rw [Set.ncard_le_one (Set.toFinite _)]; intro a ha b hb
        obtain ⟨ha_last, ha0, ha_deg3⟩ :=
          isF1Spine_adj_last_ne_pred_prop hsp₀ ha.1 (by simpa [pred₀] using ha.2)
        obtain ⟨hb_last, hb0, hb_deg3⟩ :=
          isF1Spine_adj_last_ne_pred_prop hsp₀ hb.1 (by simpa [pred₀] using hb.2)
        exact f1TargetOf_injOn w₀ oc₀ hoc₀_deg ha0 hb0
          ((htarget_v₂ a ha_last ha_deg3).trans (htarget_v₂ b hb_last hb_deg3).symm)
      have hsub : c₀.toSimpleGraph.neighborSet (w₀ (Fin.last k₀)) ⊆ insert pred₀ S_nbr :=
        fun x hx ↦ by_cases (fun hxp : x = pred₀ ↦ hxp ▸ Set.mem_insert _ _)
          (fun hxp ↦ Set.mem_insert_of_mem _ ⟨hx, hxp⟩)
      have hle2 : vertexDegree c₀.toSimpleGraph (w₀ (Fin.last k₀)) ≤ 2 := by
        rw [vertexDegree_def]; exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          ((Set.ncard_insert_le _ _).trans (by omega))
      have hge2 := (isF1Spine_iff.mp hsp₀).2.2.1; omega
    have hu₀_ge3 : 3 ≤ vertexDegree c₀.toSimpleGraph u₀ := by
      have hsum := isOrientationOf_outDegree_add_inDegree (isValidOrientation_iff.mp hDc₀_val).1 u₀
      have hin_u₀ := hDc₀_ext.one_le_inDegree u₀; omega
    have hu₀_ne_last : u₀ ≠ w₀ (Fin.last k₀) := fun h ↦ by rw [h, hlast_deg2] at hu₀_ge3; omega
    have hu₀_deg3 : vertexDegree c₀.toSimpleGraph u₀ = 3 := le_antisymm
      (isF1Spine_vertexDegree_le_three_and_eq_three_iff hsp₀ hu₀_ne_last).1 hu₀_ge3
    obtain ⟨hu₀_ne0, hu₀_ne_pred, hadj_last_u₀⟩ :=
      (isF1Spine_vertexDegree_le_three_and_eq_three_iff hsp₀ hu₀_ne_last).2.mp hu₀_deg3
    have hu₀_target : f1TargetOf k₀ w₀ oc₀ u₀ = ⟨v₂, hv₂_c₀⟩ := htarget_v₂ u₀ hu₀_ne_last hu₀_deg3
    have hns_last : c₀.toSimpleGraph.neighborSet (w₀ (Fin.last k₀)) = {pred₀, u₀} := by
      have hadj_pred : c₀.toSimpleGraph.Adj (w₀ (Fin.last k₀)) pred₀ :=
        (spine_path_adj (isF1Spine_iff.mp hsp₀).2.2.2.1 (by dsimp [pred₀]; omega)).symm
      exact (Set.eq_of_subset_of_ncard_le (by rintro z (rfl | rfl) <;> assumption :
          ({pred₀, u₀} : Set c₀) ⊆ c₀.toSimpleGraph.neighborSet (w₀ (Fin.last k₀)))
        (by rw [Set.ncard_pair hu₀_ne_pred.symm, ← vertexDegree_def, hlast_deg2])
        (Set.toFinite _)).symm
    exact Or.inr (Or.inr (posOutDeg_case2_deg2_spine_cases hconn hRG hdiff c₀ c₁ hc₁_ne hs_c₀
      hpart hv₁_c₁ (hDor.adj_of_adj hDsv₁) hc₁_s hq₁ p hp_last hp_adj hv₂_c₀ hv₂_ne_s
      hc₀_extra hR'_deg_ge2 hw₀0 hsp₀ hoc₀_or hoc₀_deg hu₀_ne0 hu₀_ne_last hu₀_ne_pred
      hadj_last_u₀ hu₀_target hns_last))

/-- **Positive-outdegree necessity** (Section 3, pp. 8–10, Figure 7):
if a connected finite simple graph `G` admits an extremal orientation `D` in which every vertex
has positive outdegree (`∀ v, 0 < D.outDegree v`), then `G ∈ F₁ ∨ G ∈ F₂ ∨ G ∈ F₃`. -/
theorem inFamilyF1_or_inFamilyF2_or_inFamilyF3_of_isExtremalOrientation_positive_outDegree
    {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Digraph V}
    (hconn : G.Connected) (hD : IsExtremalOrientation G D) (hpos : ∀ v : V, 0 < D.outDegree v) :
    InFamilyF1 G ∨ InFamilyF2 G ∨ InFamilyF3 G := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨hDval, hDcard⟩ := isExtremalOrientation_iff.mp hD
  obtain ⟨hDor, _⟩ := isValidOrientation_iff.mp hDval
  obtain ⟨S, hS_tds, hS_card⟩ := hDval.exists_min_totalDominatingSet
  have hcomp_one : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S), Finset.card_univ,
      hS_card, hDcard]; have := Fintype.card_pos (α := V); omega
  obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.mp hcomp_one
  have hs_not_S : s ∉ S := (Finset.mem_sdiff.mp (hs_eq ▸ Finset.mem_singleton_self s)).2
  let D_R : Digraph V := { Adj := fun u v ↦ D.Adj u v ∧ u ≠ s }; let R := D_R.toSimpleGraphInclusive
  have hDR_or : D_R.IsOrientationOf R := ⟨fun _ _ h1 h2 ↦ hDor.1 h1.1 h2.1, rfl⟩
  have hDR_in : ∀ v : V, 1 ≤ D_R.inDegree v := fun v ↦ by
    obtain ⟨u, huS, huv⟩ := isTotalDominatingSet_iff.mp hS_tds v
    exact D_R.inDegree_pos_iff.mpr ⟨u, huv, fun h ↦ hs_not_S (h ▸ huS)⟩
  have hDR_val : IsValidOrientation R D_R := isValidOrientation_iff.mpr ⟨hDR_or, hDR_in⟩
  have hDR_out_s : D_R.outDegree s = 0 := D_R.outDegree_eq_zero_iff.mpr fun _ ⟨_, hs⟩ ↦ hs rfl
  have hS_tds_DR : IsTotalDominatingSet D_R S := isTotalDominatingSet_iff.mpr fun v ↦ by
    obtain ⟨u, huS, huv⟩ := isTotalDominatingSet_iff.mp hS_tds v
    exact ⟨u, huS, huv, fun h ↦ hs_not_S (h ▸ huS)⟩
  have hDR_card : totalDominationNumber D_R = Fintype.card V - 1 := by
    apply le_antisymm
    · exact (hS_card ▸ hDcard) ▸ totalDominationNumber_le_of_isTotalDominatingSet hS_tds_DR
    · rw [le_totalDominationNumber_iff ⟨S, hS_tds_DR⟩]; intro T hT
      exact hDcard ▸ totalDominationNumber_le_of_isTotalDominatingSet
        (isTotalDominatingSet_iff.mpr fun v ↦ by
          obtain ⟨u, huT, huv⟩ := isTotalDominatingSet_iff.mp hT v; exact ⟨u, huT, huv.1⟩)
  have hDR_ext : IsExtremalOrientation R D_R := isExtremalOrientation_iff.mpr ⟨hDR_val, hDR_card⟩
  have hR_inC : InClassC R := inClassC_iff.mpr ⟨D_R, hDR_val⟩
  have hRG : R ≤ G := fun _ _ huv ↦ huv.2.elim (fun h ↦ hDor.adj_of_adj h.1)
    fun h ↦ (hDor.adj_of_adj h.1).symm
  have hdiff : ∀ u v : V, G.Adj u v → ¬ R.Adj u v → u = s ∨ v = s := fun u v huv hnot ↦ by
    rcases hDor.adj_or_adj_of_adj huv with h1 | h2 <;>
      · by_contra hne; push Not at hne
        first | exact hnot ⟨huv.ne, Or.inl ⟨h1, hne.1⟩⟩ | exact hnot ⟨huv.ne, Or.inr ⟨h2, hne.2⟩⟩
  have hadded_eq : {v : V | ¬ R.Adj s v ∧ G.Adj s v} = D.outNeighborSet s := by
    ext v; simp only [Set.mem_ofPred_eq, Digraph.mem_outNeighborSet_iff]
    refine ⟨fun ⟨hnotR, hGsv⟩ ↦ ?_, fun hDsv ↦ ?_⟩
    · rcases hDor.adj_or_adj_of_adj hGsv with h1 | h2
      exacts [h1, False.elim (hnotR ⟨hGsv.ne, Or.inr ⟨h2, hGsv.ne.symm⟩⟩)]
    · exact ⟨fun hRsv ↦ hRsv.2.elim (fun h ↦ h.2 rfl) (fun h ↦ hDor.1 hDsv h.1),
        hDor.adj_of_adj hDsv⟩
  have hG_adj_s : ∀ v : V, G.Adj s v ↔ R.Adj s v ∨ v ∈ D.outNeighborSet s := fun v ↦ by
    by_cases hRsv : R.Adj s v
    · exact ⟨fun _ ↦ Or.inl hRsv, fun _ ↦ hRG hRsv⟩
    · exact ⟨fun hGsv ↦ Or.inr (hadded_eq ▸ ⟨hRsv, hGsv⟩),
        fun h ↦ h.elim (fun h1 ↦ False.elim (hRsv h1)) hDor.adj_of_adj⟩
  have hG_ind_s : G.induce {v : V | v ≠ s} = R.induce {v : V | v ≠ s} := by
    ext u v; simp only [SimpleGraph.induce_adj]
    exact ⟨fun huv ↦ by by_contra hnot; exact (hdiff u.1 v.1 huv hnot).elim u.2 v.2,
      fun huv ↦ hRG huv⟩
  have hD_out_ne_s : ∀ x : V, x ≠ s →
      D.outNeighborSet x = D_R.outNeighborSet x ∧ D.outDegree x = D_R.outDegree x := fun x hxs ↦ by
    have hset : D.outNeighborSet x = D_R.outNeighborSet x := by
      ext y; simp [D.mem_outNeighborSet_iff, D_R, hxs]
    exact ⟨hset, by rw [D.outDegree_def, D_R.outDegree_def, hset]⟩
  let _inst : ∀ c : R.ConnectedComponent, Fintype c := fun c ↦ Fintype.ofFinite c
  obtain ⟨c₀, ⟨_, hc₀_other⟩, _⟩ := (upperOrientableTotalDomNumber_eq_card_sub_one_iff_components
    hR_inC).mp ((upperOrientableTotalDomNumber_eq_card_sub_one_iff_exists_extremal hR_inC).mpr
      ⟨D_R, hDR_ext⟩)
  have hcs_eq : R.connectedComponentMk s = c₀ := by
    by_contra hne
    let D_cs : Digraph (R.connectedComponentMk s) := { Adj := fun x y ↦ D_R.Adj x.1 y.1 }
    have hdeg_cs : D_cs.outDegree ⟨s, rfl⟩ = 1 :=
      ((hc₀_other (R.connectedComponentMk s) hne).inDegree_and_outDegree_eq_one
        (restrict_validOrientation_of_component hDR_val (R.connectedComponentMk s)) ⟨s, rfl⟩).2
    obtain ⟨y, hy⟩ := Digraph.outDegree_pos_iff.mp (hdeg_cs ▸ Nat.zero_lt_one)
    exact D_R.outDegree_eq_zero_iff.mp hDR_out_s y.1 hy
  have hs_c₀ : s ∈ c₀ := hcs_eq; let D_c₀ : Digraph c₀ := { Adj := fun x y ↦ D_R.Adj x.1 y.1 }
  have hDc₀_val : IsValidOrientation c₀.toSimpleGraph D_c₀ :=
    restrict_validOrientation_of_component hDR_val c₀
  have hDc₀_out_s : D_c₀.outDegree ⟨s, hs_c₀⟩ = 0 :=
    D_c₀.outDegree_eq_zero_iff.mpr fun y hy ↦ D_R.outDegree_eq_zero_iff.mp hDR_out_s y.1 hy
  have hDc₀_ext : IsExtremalOrientation c₀.toSimpleGraph D_c₀ := by
    refine isExtremalOrientation_iff.mpr ⟨hDc₀_val, le_antisymm ?_ ?_⟩
    · have htds : IsTotalDominatingSet D_c₀ (Finset.univ.erase ⟨s, hs_c₀⟩) := by
        rw [isTotalDominatingSet_iff]; intro v
        obtain ⟨u, huv⟩ := D_c₀.inDegree_pos_iff.mp
          (Nat.lt_of_lt_of_le Nat.zero_lt_one ((isValidOrientation_iff.mp hDc₀_val).2 v))
        exact ⟨u, Finset.mem_erase.mpr
          ⟨fun h ↦ D_c₀.outDegree_eq_zero_iff.mp hDc₀_out_s v (h ▸ huv), Finset.mem_univ u⟩, huv⟩
      have hcard_er : (Finset.univ.erase (⟨s, hs_c₀⟩ : c₀)).card = Fintype.card c₀ - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      exact hcard_er ▸ totalDominationNumber_le_of_isTotalDominatingSet htds
    · rw [le_totalDominationNumber_iff ⟨Finset.univ, hDc₀_val.isTotalDominatingSet_univ⟩]
      intro T₀ hT₀
      let rest : Finset V := Finset.univ.filter fun v : V ↦ R.connectedComponentMk v ≠ c₀
      have hT_tds : IsTotalDominatingSet D_R (T₀.image Subtype.val ∪ rest) :=
        isTotalDominatingSet_iff.mpr fun v ↦ by
          by_cases hvc₀ : v ∈ c₀
          · obtain ⟨u, huT₀, huv⟩ := isTotalDominatingSet_iff.mp hT₀ ⟨v, hvc₀⟩
            exact ⟨u.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ huT₀), huv⟩
          · obtain ⟨u, huv⟩ :=
              D_R.inDegree_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hDR_in v))
            exact ⟨u, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u,
              fun huc₀ ↦ hvc₀ ((ConnectedComponent.sound
                (hDR_or.adj_of_adj huv).reachable).symm.trans huc₀)⟩), huv⟩
      have hdisj_rest : Disjoint (T₀.image Subtype.val) rest := by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv1; exact (Finset.mem_filter.mp hv2).2 u.2
      have hrest_card : rest.card = Fintype.card V - Fintype.card c₀ := by
        have hbij : {v : V // v ∈ rest} ≃ {v : V // v ∉ c₀} :=
          { toFun := fun v ↦ ⟨v.1, (Finset.mem_filter.mp v.2).2⟩
            invFun := fun v ↦ ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        rw [← Fintype.card_coe, Fintype.card_congr hbij, Fintype.card_subtype_compl]
      have hle_DR := totalDominationNumber_le_of_isTotalDominatingSet hT_tds
      rw [hDR_card, Finset.card_union_of_disjoint hdisj_rest,
        Finset.card_image_of_injective _ Subtype.val_injective, hrest_card] at hle_DR
      have : Nonempty c₀ := ⟨⟨s, hs_c₀⟩⟩
      have := Fintype.card_pos (α := c₀); have := Fintype.card_subtype_le (· ∈ c₀); omega
  by_cases hR_conn : R.Connected
  · exact posOutDeg_case1_connected hconn hD hDR_ext hDR_or hDR_out_s (hDR_in s) hRG hG_ind_s
      hdiff hadded_eq hD_out_ne_s (hpos s) (hD.outDegree_le_two s) hR_conn
  · have hcomp_has_out : ∀ c : R.ConnectedComponent, c ≠ c₀ → ∃ u ∈ c, D.Adj s u := by
      intro c hc_ne; obtain ⟨y⟩ := c.nonempty_supp.to_subtype
      have hs_not_c : s ∉ c := fun hsc ↦ hc_ne (hsc.symm.trans hs_c₀)
      obtain ⟨u, huc, v, hvc, hGuv⟩ := exists_adj_across_cut hconn y.2 hs_not_c
      have hnotR : ¬ R.Adj u v := fun hRuv ↦
        hvc ((ConnectedComponent.sound hRuv.reachable).symm.trans huc)
      rcases hdiff u v hGuv hnotR with rfl | rfl
      · exact False.elim (hs_not_c huc)
      · refine ⟨u, huc, ?_⟩; rcases hDor.adj_or_adj_of_adj hGuv.symm with h1 | h2
        exacts [h1, False.elim (hnotR ⟨hGuv.ne, Or.inl ⟨h2, fun h ↦ hs_not_c (h ▸ huc)⟩⟩)]
    have hex_other_c : ∃ c' : R.ConnectedComponent, c' ≠ c₀ := by
      by_contra hall; push Not at hall; apply hR_conn
      exact Connected.mk fun x y ↦ ConnectedComponent.exact
        ((hall (R.connectedComponentMk x)).trans (hall (R.connectedComponentMk y)).symm)
    have hs_out_pos := hpos s; have hs_out_le := hD.outDegree_le_two s
    rcases (show D.outDegree s = 1 ∨ D.outDegree s = 2 by omega) with hout1 | hout2
    · exact posOutDeg_case2_deg1 hconn hDor hRG hG_ind_s hdiff hadded_eq hG_adj_s c₀ hs_c₀
        D_c₀ hDc₀_val hDc₀_out_s hDc₀_ext hc₀_other hcomp_has_out hex_other_c hout1
    · exact posOutDeg_case2_deg2 hconn hD hDor hDR_or (fun _ _ ↦ Iff.rfl) hRG hdiff hadded_eq
        hG_adj_s c₀ hs_c₀ D_c₀ (fun _ _ ↦ Iff.rfl) hDc₀_val hDc₀_out_s hDc₀_ext hc₀_other
        hcomp_has_out hex_other_c hout2

/-- **Unconditional necessity for extremal orientations**: every connected finite simple graph `G`
admitting an extremal orientation `D` belongs to $\mathcal{F}_1 \cup \mathcal{F}_2 \cup
\mathcal{F}_3$. -/
theorem inFamilyF1_or_inFamilyF2_or_inFamilyF3_of_isExtremalOrientation
    {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Digraph V}
    (hconn : G.Connected) (hD : IsExtremalOrientation G D) :
    InFamilyF1 G ∨ InFamilyF2 G ∨ InFamilyF3 G := by
  by_cases hex0 : ∃ s : V, D.outDegree s = 0
  · obtain ⟨s, hs⟩ := hex0
    rcases inFamilyF1_or_inFamilyF2_of_isExtremalOrientation_outDegree_zero hconn hD hs with h1 | h2
    exacts [Or.inl h1, Or.inr (Or.inl h2)]
  · exact inFamilyF1_or_inFamilyF2_or_inFamilyF3_of_isExtremalOrientation_positive_outDegree
      hconn hD fun v ↦ Nat.pos_of_ne_zero fun h ↦ hex0 ⟨v, h⟩

end PositiveOutdegree

/-! ### 3. Main Characterization Theorem (`t:main`) -/

section MainCharacterization

/-- **Main Characterization Theorem (connected case, Theorem `t:main`)**:
for a connected finite simple graph `G`, `InClassC G ∧ upperOrientableTotalDomNumber G = |V| - 1`
if and only if `G ∈ F₁ ∨ G ∈ F₂ ∨ G ∈ F₃`. -/
theorem upperOrientableTotalDomNumber_eq_card_sub_one_iff_connected
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) :
    (InClassC G ∧ upperOrientableTotalDomNumber G = Fintype.card V - 1) ↔
      (InFamilyF1 G ∨ InFamilyF2 G ∨ InFamilyF3 G) := by
  have : Nonempty V := hconn.nonempty
  refine ⟨fun ⟨hG, heq⟩ ↦ ?_,
    fun hfam ↦ upperOrientableTotalDomNumber_eq_card_sub_one_of_families hfam⟩
  obtain ⟨D, hD⟩ := (upperOrientableTotalDomNumber_eq_card_sub_one_iff_exists_extremal hG).mp heq
  exact inFamilyF1_or_inFamilyF2_or_inFamilyF3_of_isExtremalOrientation hconn hD

/-- **Main Characterization Theorem (connected case with `InClassC G` explicit,
Theorem `t:main`)**: for a connected finite simple graph `G ∈ C`, `DOM_t(G) = |V(G)| - 1`
if and only if `G ∈ F₁ ∨ G ∈ F₂ ∨ G ∈ F₃`. -/
theorem InClassC.upperOrientableTotalDomNumber_eq_card_sub_one_iff_connected
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : InClassC G) (hconn : G.Connected) :
    upperOrientableTotalDomNumber G = Fintype.card V - 1 ↔
      (InFamilyF1 G ∨ InFamilyF2 G ∨ InFamilyF3 G) := by
  rw [← Papers.arxiv_2411_04560.upperOrientableTotalDomNumber_eq_card_sub_one_iff_connected hconn]
  exact ⟨fun heq ↦ ⟨hG, heq⟩, And.right⟩

/-- **Main Characterization Theorem (general possibly disconnected case, Theorem `t:main`)**:
for a finite simple graph `G ∈ C` on a nonempty vertex set, `DOM_t(G) = |V(G)| - 1` if and only if
`G` has a unique connected component `c₀` belonging to $\mathcal{F}_1 \cup \mathcal{F}_2 \cup
\mathcal{F}_3$ and every other connected component `c ≠ c₀` is a cycle (`IsDisjointUnionOfCycles`).
-/
theorem upperOrientableTotalDomNumber_eq_card_sub_one_iff
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} (hG : InClassC G) :
    upperOrientableTotalDomNumber G = Fintype.card V - 1 ↔
      ∃! c₀ : G.ConnectedComponent,
        (InFamilyF1 c₀.toSimpleGraph ∨ InFamilyF2 c₀.toSimpleGraph ∨
          InFamilyF3 c₀.toSimpleGraph) ∧
        ∀ c : G.ConnectedComponent, c ≠ c₀ → IsDisjointUnionOfCycles c.toSimpleGraph := by
  classical
  let _inst : ∀ c : G.ConnectedComponent, Fintype c := fun c ↦ Fintype.ofFinite c
  rw [upperOrientableTotalDomNumber_eq_card_sub_one_iff_components hG]
  constructor
  · rintro ⟨c₀, ⟨hc₀_upper, hc₀_other⟩, hc₀_uniq⟩
    have hc₀_inC : InClassC c₀.toSimpleGraph := by
      obtain ⟨D₀, hD₀⟩ := inClassC_iff.mp hG
      exact inClassC_iff.mpr ⟨_, restrict_validOrientation_of_component hD₀ c₀⟩
    have hc₀_fam := (hc₀_inC.upperOrientableTotalDomNumber_eq_card_sub_one_iff_connected
      c₀.connected_toSimpleGraph).mp hc₀_upper
    refine ⟨c₀, ⟨hc₀_fam, hc₀_other⟩, fun c₁ ⟨hc₁_fam, hc₁_other⟩ ↦ hc₀_uniq c₁
      ⟨(upperOrientableTotalDomNumber_eq_card_sub_one_iff_connected
        c₁.connected_toSimpleGraph).mpr hc₁_fam |>.2, hc₁_other⟩⟩
  · rintro ⟨c₀, ⟨hc₀_fam, hc₀_other⟩, _⟩
    refine ⟨c₀, ⟨(upperOrientableTotalDomNumber_eq_card_sub_one_iff_connected
      c₀.connected_toSimpleGraph).mpr hc₀_fam |>.2, hc₀_other⟩, fun c₁ ⟨hc₁_upper, _⟩ ↦ ?_⟩
    by_contra hc₁_ne; have hfull := (hc₀_other c₁ hc₁_ne).upperOrientableTotalDomNumber_eq_card
    have : Nonempty c₁ := c₁.nonempty_supp.to_subtype
    have := Fintype.card_pos (α := c₁); omega

/-- **Disconnected consequence of Theorem `t:main`**: if `G ∈ C` is disconnected and satisfies
`DOM_t(G) = |V(G)| - 1`, then `G` has a component `c₀ ∈ F₁ ∪ F₂ ∪ F₃`, at least one other
component `c₁ ≠ c₀`, and every component `c ≠ c₀` is a cycle. -/
theorem exists_component_families_and_nonempty_cycles_of_not_connected
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hG : InClassC G) (hnot : ¬ G.Connected)
    (heq : upperOrientableTotalDomNumber G = Fintype.card V - 1) :
    ∃ c₀ : G.ConnectedComponent,
      (InFamilyF1 c₀.toSimpleGraph ∨ InFamilyF2 c₀.toSimpleGraph ∨
        InFamilyF3 c₀.toSimpleGraph) ∧
      (∃ c₁ : G.ConnectedComponent, c₁ ≠ c₀) ∧
      ∀ c : G.ConnectedComponent, c ≠ c₀ → IsDisjointUnionOfCycles c.toSimpleGraph := by
  obtain ⟨c₀, ⟨hc₀_fam, hc₀_other⟩, _⟩ :=
    (upperOrientableTotalDomNumber_eq_card_sub_one_iff hG).mp heq
  have hex_c₁ : ∃ c₁ : G.ConnectedComponent, c₁ ≠ c₀ := by
    by_contra hall; push Not at hall; apply hnot
    exact Connected.mk fun x y ↦ ConnectedComponent.exact
      ((hall (G.connectedComponentMk x)).trans (hall (G.connectedComponentMk y)).symm)
  exact ⟨c₀, hc₀_fam, hex_c₁, hc₀_other⟩

end MainCharacterization

/-! ### 4. General Lower Bound `3 ≤ γ_t(D)` and `3 ≤ dom_t(G)` -/

section LowerBound

/-- Every valid orientation `D` of a finite simple graph `G` on a nonempty vertex set satisfies
`3 ≤ totalDominationNumber D` (Section 4, p. 10). -/
theorem three_le_totalDominationNumber_of_isValidOrientation
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {D : Digraph V}
    (hD : IsValidOrientation G D) : 3 ≤ totalDominationNumber D := by
  classical
  have hDor : D.IsOriented := (isValidOrientation_iff.mp hD).1.isOriented
  rw [le_totalDominationNumber_iff ⟨Finset.univ, hD.isTotalDominatingSet_univ⟩]
  intro S hS; rw [isTotalDominatingSet_iff] at hS
  by_contra hlt; have hle : S.card ≤ 2 := by omega
  interval_cases hcard : S.card
  · obtain ⟨v₀⟩ := ‹Nonempty V›; obtain ⟨u, huS, _⟩ := hS v₀
    rw [Finset.card_eq_zero.mp hcard] at huS; exact Finset.notMem_empty u huS
  · obtain ⟨a, hS_eq⟩ := Finset.card_eq_one.mp hcard; obtain ⟨u, huS, hua⟩ := hS a
    rw [hS_eq, Finset.mem_singleton] at huS; rw [huS] at hua; exact hDor.isLoopless a hua
  · obtain ⟨a, b, _, hS_eq⟩ := Finset.card_eq_two.mp hcard; obtain ⟨u, huS, hua⟩ := hS a
    rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at huS
    have hba : D.Adj b a := huS.elim (fun h ↦ False.elim (hDor.isLoopless _ (h ▸ hua))) (· ▸ hua)
    obtain ⟨w, hwS, hwb⟩ := hS b; rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hwS
    exact hwS.elim (fun h ↦ hDor (h ▸ hwb) hba) (fun h ↦ hDor.isLoopless _ (h ▸ hwb))

/-- Every finite simple graph `G ∈ C` on a nonempty vertex set satisfies
`3 ≤ lowerOrientableTotalDomNumber G` (Section 4, p. 10). -/
theorem three_le_lowerOrientableTotalDomNumber
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} (hG : InClassC G) :
    3 ≤ lowerOrientableTotalDomNumber G :=
  (le_lowerOrientableTotalDomNumber_iff hG).mpr fun _ hD ↦
    three_le_totalDominationNumber_of_isValidOrientation hD

end LowerBound

end Papers.arxiv_2411_04560
