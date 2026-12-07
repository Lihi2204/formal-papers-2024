module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Caputi, Carlo Collari, Sabino Di
   Trani, "Multipath matroids, digraph colourings, and the Tutte polynomial", arXiv:2409.14528,
   https://arxiv.org/abs/2409.14528, DOI: https://doi.org/10.1016/j.disc.2026.115320. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14528.FlowingColourings

/-!
# Flowing Colourings on MP-Trees, MP-Forests, and Spanning Forests

This module formalizes the remaining results of Section 5.2 (*Digraph colourings*) and Theorem 1.2
(`matroidi.tex:131`) of Luigi Caputi, Carlo Collari, and Sabino Di Trani, *Multipath matroids,
digraph colourings, and the Tutte polynomial* (`arXiv:2409.14528v1`, *Discrete Mathematics*, 2026):

- Theorem `thm:colouringtrees`, the following remark, and Corollary `cor:colouringforests`:
  `k^{p_0(G)} T_{M_G}(1-k, 0) = (-1)^{r(G)} \tau_G(k)` for MP-trees and MP-forests
  (`thm_colouringtrees`, `rmk_tree_delEdge_noncoloop_tau`, `cor_colouringforests`);
- Theorem `thm:colST` (including the counterexample `thm_colST_literal_counterexample` to
  the literal statement omitting looplessness, and the repaired theorem `thm_colST`) and Corollary
  `cor:tuttecolouring` (`cor_tuttecolouring`).

All declarations live strictly inside `namespace Papers.arxiv_2409_14528`.
-/

public section

namespace Papers.arxiv_2409_14528

open Set Matroid Function
open scoped Graph Matroid

namespace MPDigraph

universe u v

variable {V : Type u} {E : Type v}

/-! ### 4. Theorem `thm:colouringtrees`, Remark, and Corollary `cor:colouringforests` -/

private lemma delLeaf_aux {G : MPDigraph V E} (hG : G.IsMPDigraph) (hT : G.IsTree)
    {e : E} (he : e ∈ G.edgeSet) (hw : G.toGraph.IsLeaf (G.tgt e))
    (hnc : ¬ (G.multipathMatroid hG).IsColoop e) :
    ∃ (G₁ : MPDigraph V E) (h1sub : G₁.IsSubgraph G),
      G₁.IsTree ∧
      G₁.edgeSet = G.edgeSet \ {e} ∧
      G₁.multipathMatroid (isMPDigraph_of_isSubgraph hG h1sub) =
        (G.delEdge e).multipathMatroid (rmk_delcontr_del hG e) ∧
      ∀ k : ℕ, G.tau k = G₁.tau k := by
  classical
  set v0 := G.src e
  set w0 := G.tgt e
  have hloop : G.Loopless := loopless_of_no_coherentCycle (no_coherentCycle_of_isForest hT.isForest)
  have hvw : v0 ≠ w0 := hloop e he
  have hw_uniq : ∀ a ∈ G.edgeSet, (G.src a = w0 ∨ G.tgt a = w0) → a = e := by
    intro a ha hinc
    obtain ⟨⟨_, _, huniq⟩, _⟩ := (Graph.isLeaf_iff_existsUnique_inc_and_not_isLoopAt).mp hw
    exact (huniq a ((G.toGraph_inc_iff a w0).mpr ⟨ha, hinc⟩)).trans
      (huniq e ((G.toGraph_inc_iff e w0).mpr ⟨he, Or.inr rfl⟩)).symm
  have hindeg_w : G.indeg w0 ≤ 1 := (indeg_le_one_iff G w0).mpr fun a₁ ha₁ a₂ ha₂ ht₁ ht₂ ↦
    (hw_uniq a₁ ha₁ (Or.inr ht₁)).trans (hw_uniq a₂ ha₂ (Or.inr ht₂)).symm
  have houtdeg_v : ¬ G.outdeg v0 ≤ 1 := fun hout ↦
    hnc ((lem_treeisth hG (no_coherentCycle_of_isForest hT.isForest) he).mpr ⟨hout, hindeg_w⟩)
  obtain ⟨e', he', he'ne, hse'⟩ : ∃ e' ∈ G.edgeSet, e' ≠ e ∧ G.src e' = v0 := by
    rw [outdeg_le_one_iff] at houtdeg_v; push Not at houtdeg_v
    obtain ⟨a₁, ha₁, a₂, ha₂, hs₁, hs₂, hne⟩ := houtdeg_v
    by_cases h1 : a₁ = e
    · exact ⟨a₂, ha₂, fun h ↦ hne (h1.trans h.symm), hs₂⟩
    · exact ⟨a₁, ha₁, h1, hs₁⟩
  have hte'_ne_w : G.tgt e' ≠ w0 := fun ht ↦ he'ne (hw_uniq e' he' (Or.inr ht))
  let G₁ : MPDigraph V E :=
    { toMultigraph := G.toMultigraph
      vertexSet := G.vertexSet \ {w0}
      edgeSet := G.edgeSet \ {e}
      vertexSet_finite := G.vertexSet_finite.sdiff
      edgeSet_finite := G.edgeSet_finite.sdiff
      src_mem := fun ⟨ha, hne⟩ ↦ ⟨G.src_mem ha, fun hs ↦ hne (hw_uniq _ ha (Or.inl hs))⟩
      tgt_mem := fun ⟨ha, hne⟩ ↦ ⟨G.tgt_mem ha, fun ht ↦ hne (hw_uniq _ ha (Or.inr ht))⟩
      simple_nonloop := fun h₁ h₂ ↦ G.simple_nonloop h₁.1 h₂.1 }
  have h1sub : G₁.IsSubgraph G := ⟨Set.sdiff_subset, Set.sdiff_subset, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  have h1toGraph : G₁.toGraph = G.toGraph.deleteVerts {w0} := by
    refine Graph.ext
      (by rw [toGraph_vertexSet, Graph.vertexSet_deleteVerts, toGraph_vertexSet])
      fun a x y ↦ ?_
    rw [toGraph_isLink, Graph.deleteVerts_isLink, toGraph_isLink]
    change (a ∈ G.edgeSet \ {e} ∧ (G.src a = x ∧ G.tgt a = y ∨ G.src a = y ∧ G.tgt a = x)) ↔
      (a ∈ G.edgeSet ∧ (G.src a = x ∧ G.tgt a = y ∨ G.src a = y ∧ G.tgt a = x)) ∧
        x ∉ ({w0} : Set V) ∧ y ∉ ({w0} : Set V)
    constructor
    · rintro ⟨⟨ha, hne⟩, hxy⟩
      have hxs : G.src a ≠ w0 := fun h ↦ hne (hw_uniq a ha (Or.inl h))
      have hxt : G.tgt a ≠ w0 := fun h ↦ hne (hw_uniq a ha (Or.inr h))
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨ha, Or.inl ⟨rfl, rfl⟩⟩, hxs, hxt⟩
      · exact ⟨⟨ha, Or.inr ⟨rfl, rfl⟩⟩, hxt, hxs⟩
    · rintro ⟨⟨ha, hxy⟩, hx, hy⟩
      refine ⟨⟨ha, fun h ↦ ?_⟩, hxy⟩
      subst h; rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hy rfl
      · exact hx rfl
  have h1T : G₁.IsTree := by
    rw [isTree_def, h1toGraph]
    exact hT.isTree_deleteVerts_singleton_of_isLeaf hw
      ⟨v0, (toGraph_vertexSet G).superset (G.src_mem he), hvw⟩
  have h1subDel : G₁.IsSubgraph (G.delEdge e) :=
    ⟨by rw [delEdge_vertexSet]; exact Set.sdiff_subset,
     by rw [delEdge_edgeSet], fun a _ ↦ ⟨(delEdge_src G e a).symm, (delEdge_tgt G e a).symm⟩⟩
  have h1mat : G₁.multipathMatroid (isMPDigraph_of_isSubgraph hG h1sub) =
      (G.delEdge e).multipathMatroid (rmk_delcontr_del hG e) := by
    refine Matroid.ext_indep (by simp [G₁, delEdge_edgeSet]) fun I hI ↦ ?_
    rw [multipathMatroid_indep_iff, multipathMatroid_indep_iff]
    rw [multipathMatroid_ground] at hI
    exact h1subDel.isMultipathSet_iff hI
  refine ⟨G₁, h1sub, h1T, rfl, h1mat, fun k ↦ ?_⟩
  rw [tau_eq_card, tau_eq_card]
  have hte'_mem : G.tgt e' ∈ G₁.vertexSet := ⟨G.tgt_mem he', hte'_ne_w⟩
  have he'_mem : e' ∈ G₁.edgeSet := ⟨he', he'ne⟩
  let invF : G₁.FlowingColoring k → G.FlowingColoring k := fun c₁ ↦
    { toFun := fun x ↦
        if hx : x.1 = w0 then c₁.toFun ⟨G.tgt e', hte'_mem⟩
        else c₁.toFun ⟨x.1, ⟨x.2, hx⟩⟩
      ne_of_edge := fun a ha hsu htu ↦ by
        by_cases hae : a = e
        · subst a
          have hsw : G.src e ≠ w0 := hvw
          have htw : G.tgt e = w0 := rfl
          dsimp only
          rw [dite_eq_right_of_eq_false (eq_false hsw), dite_eq_left_of_eq_true (eq_true htw)]
          have hne := c₁.ne_of_edge e' he'_mem ⟨G.src_mem he', hse'.symm ▸ hvw⟩ hte'_mem
          have hsrc_eq : (⟨G.src e, ⟨hsu, hsw⟩⟩ : G₁.vertexSet) =
              ⟨G₁.src e', ⟨G.src_mem he', hse'.symm ▸ hvw⟩⟩ := Subtype.ext hse'.symm
          rw [hsrc_eq]; exact hne
        · have hsne : G.src a ≠ w0 := fun h ↦ hae (hw_uniq a ha (Or.inl h))
          have htne : G.tgt a ≠ w0 := fun h ↦ hae (hw_uniq a ha (Or.inr h))
          dsimp only
          rw [dite_eq_right_of_eq_false (eq_false hsne), dite_eq_right_of_eq_false (eq_false htne)]
          exact c₁.ne_of_edge a ⟨ha, hae⟩ ⟨hsu, hsne⟩ ⟨htu, htne⟩
      eq_src_of_same_tgt := fun a₁ ha₁ a₂ ha₂ ht h₁ h₂ ↦ by
        by_cases h1 : a₁ = e
        · subst a₁; have h2 : a₂ = e := hw_uniq a₂ ha₂ (Or.inr ht.symm); subst a₂; rfl
        · have h2 : a₂ ≠ e := fun h2 ↦ by
            rw [h2] at ht; exact h1 (hw_uniq a₁ ha₁ (Or.inr ht))
          have hs1 : G.src a₁ ≠ w0 := fun h ↦ h1 (hw_uniq a₁ ha₁ (Or.inl h))
          have hs2 : G.src a₂ ≠ w0 := fun h ↦ h2 (hw_uniq a₂ ha₂ (Or.inl h))
          dsimp only
          rw [dite_eq_right_of_eq_false (eq_false hs1), dite_eq_right_of_eq_false (eq_false hs2)]
          exact c₁.eq_src_of_same_tgt a₁ ⟨ha₁, h1⟩ a₂ ⟨ha₂, h2⟩ ht ⟨h₁, hs1⟩ ⟨h₂, hs2⟩
      eq_tgt_of_same_src := fun a₁ ha₁ a₂ ha₂ hs h₁ h₂ ↦ by
        by_cases h1 : a₁ = e
        · subst a₁
          by_cases h2 : a₂ = e
          · subst a₂; rfl
          · have ht2 : G.tgt a₂ ≠ w0 := fun h ↦ h2 (hw_uniq a₂ ha₂ (Or.inr h))
            have htw : G.tgt e = w0 := rfl
            dsimp only
            rw [dite_eq_left_of_eq_true (eq_true htw), dite_eq_right_of_eq_false (eq_false ht2)]
            exact c₁.eq_tgt_of_same_src e' he'_mem a₂ ⟨ha₂, h2⟩ (hse'.trans hs)
              hte'_mem ⟨h₂, ht2⟩
        · by_cases h2 : a₂ = e
          · subst a₂
            have ht1 : G.tgt a₁ ≠ w0 := fun h ↦ h1 (hw_uniq a₁ ha₁ (Or.inr h))
            have htw : G.tgt e = w0 := rfl
            dsimp only
            rw [dite_eq_right_of_eq_false (eq_false ht1), dite_eq_left_of_eq_true (eq_true htw)]
            exact c₁.eq_tgt_of_same_src a₁ ⟨ha₁, h1⟩ e' he'_mem (hs.trans hse'.symm)
              ⟨h₁, ht1⟩ hte'_mem
          · have ht1 : G.tgt a₁ ≠ w0 := fun h ↦ h1 (hw_uniq a₁ ha₁ (Or.inr h))
            have ht2 : G.tgt a₂ ≠ w0 := fun h ↦ h2 (hw_uniq a₂ ha₂ (Or.inr h))
            dsimp only
            rw [dite_eq_right_of_eq_false (eq_false ht1),
              dite_eq_right_of_eq_false (eq_false ht2)]
            exact c₁.eq_tgt_of_same_src a₁ ⟨ha₁, h1⟩ a₂ ⟨ha₂, h2⟩ hs ⟨h₁, ht1⟩ ⟨h₂, ht2⟩ }
  let eqv : G.FlowingColoring k ≃ G₁.FlowingColoring k :=
    { toFun := restrictColoring h1sub
      invFun := invF
      left_inv := fun c ↦ FlowingColoring.ext (funext fun ⟨x, hx⟩ ↦ by
        dsimp only [invF]
        split_ifs with h
        · subst h
          rw [restrictColoring_apply]
          exact c.eq_tgt_of_same_src e' he' e he hse' (G.tgt_mem he') (G.tgt_mem he)
        · rw [restrictColoring_apply])
      right_inv := fun c₁ ↦ FlowingColoring.ext (funext fun ⟨x, hx⟩ ↦ by
        rw [restrictColoring_apply]
        dsimp only [invF]
        split_ifs with h
        · exact absurd h hx.2
        · rfl) }
  exact Nat.card_congr eqv

private lemma thm_colouringtrees_aux :
    ∀ (n : ℕ) {V : Type u} {G : MPDigraph V E} (hG : G.IsMPDigraph) (_hT : G.IsTree),
      G.edgeSet.ncard = n →
      ∀ k : ℕ,
        (k : ℤ) * MvPolynomial.eval ![1 - (k : ℤ), 0] (G.multipathMatroid hG).tuttePoly =
          (-1 : ℤ) ^ (G.multipathMatroid hG).rank * (G.tau k : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V G hG hT hcard k
    classical
    by_cases hn : n = 0
    · subst hn
      have hE : G.edgeSet = ∅ := (Set.ncard_eq_zero G.edgeSet_finite).mp hcard
      have : Finite V(G.toGraph) := by rw [toGraph_vertexSet]; exact G.vertexSet_finite.to_subtype
      have hVcard := hT.ncard_vertexSet_eq_ncard_edgeSet_add_one
      rw [toGraph_vertexSet, toGraph_edgeSet, hcard] at hVcard
      rw [tuttePoly_eq_one_of_edgeSet_empty hG hE, rank_eq_zero_of_edgeSet_empty hG hE,
        tau_of_edgeSet_eq_empty hE, hVcard, map_one, pow_zero, pow_one, mul_one, one_mul]
    · by_cases hcol_ex : ∃ e ∈ G.edgeSet, (G.multipathMatroid hG).IsColoop e
      · obtain ⟨e, he, hcol⟩ := hcol_ex
        have hne : G.src e ≠ G.tgt e := src_ne_tgt_of_isColoop hcol
        have hG' := rmk_delcontr_contract hG he hne
        have hT' := isTree_mpContract_of_isColoop hG hT hcol
        have hcard' : (G.mpContract e).edgeSet.ncard = n - 1 := by
          rw [mpContract_edgeSet,
            Set.ncard_sdiff (singleton_subset_iff.mpr he) (Set.finite_singleton e),
            Set.ncard_singleton, hcard]
        have hIH := ih (n - 1) (by omega) hG' hT' hcard' k
        have hTutte := congrArg (MvPolynomial.eval ![1 - (k : ℤ), 0])
          (cor_tuttegraph_coloop hG hcol)
        rw [map_mul, MvPolynomial.eval_X] at hTutte
        simp only [Matrix.cons_val_zero] at hTutte
        have hrank : ((G.mpContract e).multipathMatroid hG').rank + 1 =
            (G.multipathMatroid hG).rank := by
          rw [prop_isodelcontr_contract hG he hne]
          have := G.multipathMatroid_finite hG
          exact hcol.isNonloop.contractElem_rank_add_one_eq
        rw [hTutte, ← hrank, pow_succ, lem_colouringcontraction_int hG hT hcol k]
        calc
          (k : ℤ) * ((1 - (k : ℤ)) *
              MvPolynomial.eval ![1 - (k : ℤ), 0] ((G.mpContract e).multipathMatroid hG').tuttePoly)
            = -((k : ℤ) - 1) * ((k : ℤ) *
                MvPolynomial.eval ![1 - (k : ℤ), 0]
                  ((G.mpContract e).multipathMatroid hG').tuttePoly) := by ring
          _ = -((k : ℤ) - 1) * ((-1 : ℤ) ^ ((G.mpContract e).multipathMatroid hG').rank *
                ((G.mpContract e).tau k : ℤ)) := by rw [hIH]
          _ = (-1 : ℤ) ^ ((G.mpContract e).multipathMatroid hG').rank * -1 *
                (((k : ℤ) - 1) * ((G.mpContract e).tau k : ℤ)) := by ring
      · push Not at hcol_ex
        have hleaf_step : ∀ {H : MPDigraph V E} (hH : H.IsMPDigraph) (hHT : H.IsTree),
            H.edgeSet.ncard = n →
            (∀ a ∈ H.edgeSet, ¬ (H.multipathMatroid hH).IsColoop a) →
            ∀ {e : E} (he : e ∈ H.edgeSet), H.toGraph.IsLeaf (H.tgt e) →
            (k : ℤ) * MvPolynomial.eval ![1 - (k : ℤ), 0] (H.multipathMatroid hH).tuttePoly =
              (-1 : ℤ) ^ (H.multipathMatroid hH).rank * (H.tau k : ℤ) := by
          intro H hH hHT hHcard hHnc e he hleaf
          have hloop := loopless_of_no_coherentCycle (no_coherentCycle_of_isForest hHT.isForest)
          have hnl : ¬ (H.multipathMatroid hH).IsLoop e := by
            rw [multipathMatroid_isLoop_iff]; exact fun h ↦ hloop e he h.2
          have hnc := hHnc e he
          have hnotdeg : ¬ (H.outdeg (H.src e) ≤ 1 ∧ H.indeg (H.tgt e) ≤ 1) :=
            mt (lem_treeisth hH (no_coherentCycle_of_isForest hHT.isForest) he).mpr hnc
          obtain ⟨f, hf⟩ := exists_loop_mpContract_of_not_coloop he hnotdeg
          have hzero := eval_zero_tuttePoly_of_isLoop
            (rmk_delcontr_contract hH he (src_ne_tgt_of_not_isLoop he hnl)) hf (1 - (k : ℤ))
          have hTutte := congrArg (MvPolynomial.eval ![1 - (k : ℤ), 0])
            (cor_tuttegraph_ordinary hH he hnl hnc)
          rw [map_add, hzero, add_zero] at hTutte
          have hrank : ((H.delEdge e).multipathMatroid (rmk_delcontr_del hH e)).rank =
              (H.multipathMatroid hH).rank := by
            rw [prop_isodelcontr_del hH e]; exact Matroid.deleteElem_rank_eq_of_not_isColoop hnc
          obtain ⟨H₁, h1sub, h1T, h1E, h1mat, h1tau⟩ := delLeaf_aux hH hHT he hleaf hnc
          have h1card : H₁.edgeSet.ncard = n - 1 := by
            rw [h1E,
              Set.ncard_sdiff (singleton_subset_iff.mpr he) (Set.finite_singleton e),
              Set.ncard_singleton, hHcard]
          have hIH := ih (n - 1) (by omega) (isMPDigraph_of_isSubgraph hH h1sub) h1T h1card k
          rw [h1mat] at hIH
          rw [hTutte, ← hrank, h1tau k]; exact hIH
        have : Finite V(G.toGraph) := by rw [toGraph_vertexSet]; exact G.vertexSet_finite.to_subtype
        have hVcard := hT.ncard_vertexSet_eq_ncard_edgeSet_add_one
        rw [toGraph_edgeSet, hcard] at hVcard
        obtain ⟨u₁, _, _, hu₁, _⟩ := hT.exists_ne_isLeaf (by omega)
        obtain ⟨⟨e, he_inc, _⟩, _⟩ := (Graph.isLeaf_iff_existsUnique_inc_and_not_isLoopAt).mp hu₁
        rw [toGraph_inc_iff] at he_inc
        rcases he_inc.2 with hs | ht
        · have hGrev : G.reverse.IsMPDigraph := (reverse_isMPDigraph_iff G).mpr hG
          have hres := hleaf_step hGrev ((reverse_isTree_iff G).mpr hT)
            (by rw [reverse_edgeSet]; exact hcard)
            (fun a ha ↦ by
              rw [multipathMatroid_reverse G hG]; rw [reverse_edgeSet] at ha; exact hcol_ex a ha)
            (by rw [reverse_edgeSet]; exact he_inc.1)
            (by rw [reverse_toGraph, reverse_tgt, hs]; exact hu₁)
          rwa [multipathMatroid_reverse G hG, rem_colorloop_reverse G k] at hres
        · exact hleaf_step hG hT hcard hcol_ex he_inc.1 (ht ▸ hu₁)

/-- Theorem `thm:colouringtrees`: for every MP-tree `G` and every `k : ℕ`,
`k * T_{M_G}(1 - k, 0) = (-1)^{r(M_G)} * \tau_G(k)`. -/
theorem thm_colouringtrees {G : MPDigraph V E} (hG : G.IsMPDigraph) (hT : G.IsTree) (k : ℕ) :
    (k : ℤ) * MvPolynomial.eval ![1 - (k : ℤ), 0] (G.multipathMatroid hG).tuttePoly =
      (-1 : ℤ) ^ (G.multipathMatroid hG).rank * (G.tau k : ℤ) :=
  thm_colouringtrees_aux G.edgeSet.ncard hG hT rfl k

private lemma cor_colouringforests_aux :
    ∀ (n : ℕ) {G : MPDigraph V E} (hG : G.IsMPDigraph) (_hF : G.IsForest),
      G.vertexSet.ncard = n →
      ∀ k : ℕ,
        (k : ℤ) ^ G.p0 * MvPolynomial.eval ![1 - (k : ℤ), 0] (G.multipathMatroid hG).tuttePoly =
          (-1 : ℤ) ^ (G.multipathMatroid hG).rank * (G.tau k : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G hG hF hVcard k
    by_cases hV : G.vertexSet = ∅
    · have hE : G.edgeSet = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦ by
        have := G.src_mem he; rw [hV] at this; exact this
      rw [p0_eq_zero_of_vertexSet_empty hV, tuttePoly_eq_one_of_edgeSet_empty hG hE,
        rank_eq_zero_of_edgeSet_empty hG hE, tau_of_edgeSet_eq_empty hE, hV, ncard_empty]
      simp
    · obtain ⟨v₀, hv₀⟩ := Set.nonempty_iff_ne_empty.mpr hV
      obtain ⟨K, hKcomp, hv₀K⟩ := exists_connectedComponent G hv₀
      let R := compComplement G K hKcomp
      have hRsub : R.IsSubgraph G :=
        ⟨by simp [R], by simp [R], fun _ _ ↦ ⟨by simp [R], by simp [R]⟩⟩
      have hVdisj : Disjoint K.vertexSet R.vertexSet := disjoint_sdiff_right
      have hVunion : G.vertexSet = K.vertexSet ∪ R.vertexSet :=
        (Set.union_sdiff_cancel hKcomp.1.1).symm
      have hEunion : G.edgeSet = K.edgeSet ∪ R.edgeSet :=
        (Set.union_sdiff_cancel hKcomp.1.2.1).symm
      obtain ⟨hKMP, hRMP, _, hmat⟩ := thm_components_binary hG hKcomp.1 hRsub hVdisj hEunion
      have hKT : K.IsTree := (Graph.isTree_def _).mpr ⟨hKcomp.2.1, hF.anti hKcomp.1.toGraph_le⟩
      have hRF : R.IsForest := hF.anti hRsub.toGraph_le
      have hRcard : R.vertexSet.ncard < n := by
        have hpos : 0 < K.vertexSet.ncard := (Set.ncard_pos K.vertexSet_finite).mpr ⟨v₀, hv₀K⟩
        have hle : K.vertexSet.ncard ≤ G.vertexSet.ncard :=
          Set.ncard_le_ncard hKcomp.1.1 G.vertexSet_finite
        have hdiff := Set.ncard_sdiff hKcomp.1.1 K.vertexSet_finite
        rw [hVcard] at hle hdiff
        change (G.vertexSet \ K.vertexSet).ncard < n
        omega
      have hKeq := thm_colouringtrees hKMP hKT k
      have hReq := ih R.vertexSet.ncard hRcard hRMP hRF rfl k
      have hp0 : G.p0 = 1 + R.p0 := by
        rw [p0_eq_add_of_disjoint_components hKcomp.1 hRsub hVdisj hVunion hEunion,
          p0_eq_one_of_connected hKcomp.2.1]
      have htau := tau_mul_of_disjoint_components hKcomp.1 hRsub hVdisj hVunion hEunion k
      have := K.multipathMatroid_finite hKMP; have := R.multipathMatroid_finite hRMP
      have hTutte : (G.multipathMatroid hG).tuttePoly =
          (K.multipathMatroid hKMP).tuttePoly * (R.multipathMatroid hRMP).tuttePoly := by
        rw [hmat, prop_disjointSum_tuttePoly]
      have hrank : (G.multipathMatroid hG).rank =
          (K.multipathMatroid hKMP).rank + (R.multipathMatroid hRMP).rank := by
        rw [hmat, Matroid.disjointSum_rank]
      rw [hp0, hTutte, hrank, htau, map_mul, pow_add, pow_one, pow_add, Nat.cast_mul]
      calc
        (k : ℤ) * (k : ℤ) ^ R.p0 *
            (MvPolynomial.eval ![1 - (k : ℤ), 0] (K.multipathMatroid hKMP).tuttePoly *
              MvPolynomial.eval ![1 - (k : ℤ), 0] (R.multipathMatroid hRMP).tuttePoly)
          = ((k : ℤ) * MvPolynomial.eval ![1 - (k : ℤ), 0] (K.multipathMatroid hKMP).tuttePoly) *
              ((k : ℤ) ^ R.p0 *
                MvPolynomial.eval ![1 - (k : ℤ), 0] (R.multipathMatroid hRMP).tuttePoly) := by ring
        _ = ((-1 : ℤ) ^ (K.multipathMatroid hKMP).rank * (K.tau k : ℤ)) *
              ((-1 : ℤ) ^ (R.multipathMatroid hRMP).rank * (R.tau k : ℤ)) := by rw [hKeq, hReq]
        _ = (-1 : ℤ) ^ (K.multipathMatroid hKMP).rank *
              (-1 : ℤ) ^ (R.multipathMatroid hRMP).rank * ((K.tau k : ℤ) * (R.tau k : ℤ)) := by
            ring

/-- Corollary `cor:colouringforests`: for every MP-forest `G` and every `k : ℕ`,
`k^{p_0(G)} * T_{M_G}(1 - k, 0) = (-1)^{r(M_G)} * \tau_G(k)`. -/
theorem cor_colouringforests {G : MPDigraph V E} (hG : G.IsMPDigraph) (hF : G.IsForest) (k : ℕ) :
    (k : ℤ) ^ G.p0 * MvPolynomial.eval ![1 - (k : ℤ), 0] (G.multipathMatroid hG).tuttePoly =
      (-1 : ℤ) ^ (G.multipathMatroid hG).rank * (G.tau k : ℤ) :=
  cor_colouringforests_aux G.vertexSet.ncard hG hF rfl k

/-- Remark following `thm:colouringtrees` (L1484): if `G` is an MP-tree and `e ∈ E(G)` is not a
coloop of `M_G`, then `k * \tau_G(k) = \tau_{G \setminus e}(k)`. -/
theorem rmk_tree_delEdge_noncoloop_tau {G : MPDigraph V E} (hG : G.IsMPDigraph) (hT : G.IsTree)
    {e : E} (he : e ∈ G.edgeSet) (hnc : ¬ (G.multipathMatroid hG).IsColoop e) (k : ℕ) :
    k * G.tau k = (G.delEdge e).tau k := by
  classical
  have hFdel : (G.delEdge e).IsForest := hT.isForest.anti (delEdge_isSubgraph G e).toGraph_le
  have hGdel := rmk_delcontr_del hG e
  have hp0_del : (G.delEdge e).p0 = 2 := by
    have : Finite V((G.delEdge e).toGraph) := by
      rw [toGraph_vertexSet]; exact (G.delEdge e).vertexSet_finite.to_subtype
    have : Finite V(G.toGraph) := by rw [toGraph_vertexSet]; exact G.vertexSet_finite.to_subtype
    have h1 := hFdel.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
    have h2 := hT.ncard_vertexSet_eq_ncard_edgeSet_add_one
    rw [toGraph_vertexSet, toGraph_edgeSet, delEdge_vertexSet, delEdge_edgeSet, ← p0_def] at h1
    rw [toGraph_vertexSet, toGraph_edgeSet] at h2
    have hEcard : (G.edgeSet \ {e}).ncard = G.edgeSet.ncard - 1 := by
      rw [Set.ncard_sdiff (singleton_subset_iff.mpr he) (Set.finite_singleton e),
        Set.ncard_singleton]
    have hEpos : 1 ≤ G.edgeSet.ncard := (Set.ncard_pos G.edgeSet_finite).mpr ⟨e, he⟩
    omega
  have hloop := loopless_of_no_coherentCycle (no_coherentCycle_of_isForest hT.isForest)
  have hnl : ¬ (G.multipathMatroid hG).IsLoop e := by
    rw [multipathMatroid_isLoop_iff]; exact fun h ↦ hloop e he h.2
  have hnotdeg : ¬ (G.outdeg (G.src e) ≤ 1 ∧ G.indeg (G.tgt e) ≤ 1) :=
    mt (lem_treeisth hG (no_coherentCycle_of_isForest hT.isForest) he).mpr hnc
  obtain ⟨f, hf⟩ := exists_loop_mpContract_of_not_coloop he hnotdeg
  have hzero := eval_zero_tuttePoly_of_isLoop
    (rmk_delcontr_contract hG he (src_ne_tgt_of_not_isLoop he hnl)) hf (1 - (k : ℤ))
  have hTutte := congrArg (MvPolynomial.eval ![1 - (k : ℤ), 0])
    (cor_tuttegraph_ordinary hG he hnl hnc)
  rw [map_add, hzero, add_zero] at hTutte
  have hrank : ((G.delEdge e).multipathMatroid hGdel).rank = (G.multipathMatroid hG).rank := by
    rw [prop_isodelcontr_del hG e]; exact Matroid.deleteElem_rank_eq_of_not_isColoop hnc
  have hT_eq := thm_colouringtrees hG hT k
  have hF_eq := cor_colouringforests hGdel hFdel k
  rw [hp0_del, hrank] at hF_eq
  have hint : (-1 : ℤ) ^ (G.multipathMatroid hG).rank * ((k * G.tau k : ℕ) : ℤ) =
      (-1 : ℤ) ^ (G.multipathMatroid hG).rank * (((G.delEdge e).tau k : ℕ) : ℤ) := by
    calc
      (-1 : ℤ) ^ (G.multipathMatroid hG).rank * ((k * G.tau k : ℕ) : ℤ)
        = (k : ℤ) * ((-1 : ℤ) ^ (G.multipathMatroid hG).rank * (G.tau k : ℤ)) := by
            push_cast; ring
      _ = (k : ℤ) * ((k : ℤ) *
            MvPolynomial.eval ![1 - (k : ℤ), 0] (G.multipathMatroid hG).tuttePoly) := by
            rw [← hT_eq]
      _ = (k : ℤ) ^ 2 *
            MvPolynomial.eval ![1 - (k : ℤ), 0]
              ((G.delEdge e).multipathMatroid hGdel).tuttePoly := by rw [hTutte]; ring
      _ = (-1 : ℤ) ^ (G.multipathMatroid hG).rank * (((G.delEdge e).tau k : ℕ) : ℤ) := hF_eq
  exact Nat.cast_injective (mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) hint)

/-! ### 5. Theorem `thm:colST` (Counterexample + Repair) and Corollary `cor:tuttecolouring` -/

/-- `S` is a spanning tree of `G` if `S` is a spanning subgraph of `G` and `S` is a tree. -/
@[expose] def IsSpanningTreeOf (S G : MPDigraph V E) : Prop :=
  S.IsSpanningSubgraph G ∧ S.IsTree

/-- `S` is a spanning forest of `G` if `S` is a spanning subgraph of `G`, `S` is a forest, and
`S` has the same number of connected components as `G`. -/
@[expose] def IsSpanningForestOf (S G : MPDigraph V E) : Prop :=
  S.IsSpanningSubgraph G ∧ S.IsForest ∧ S.p0 = G.p0

/-- Two-vertex digraph with one non-loop edge `0 : 0 → 1` and one loop `1 : 0 → 0`, witnessing
that literal Theorem `thm:colST` fails when loops are allowed. -/
def loopedEdge : MPDigraph (Fin 2) (Fin 2) where
  toMultigraph :=
    { src := fun _ ↦ 0
      tgt := fun e ↦ if e = 0 then 1 else 0 }
  vertexSet := Set.univ
  edgeSet := Set.univ
  vertexSet_finite := Set.toFinite _
  edgeSet_finite := Set.toFinite _
  src_mem := fun _ ↦ Set.mem_univ _
  tgt_mem := fun _ ↦ Set.mem_univ _
  simple_nonloop := by
    intro e₁ e₂
    fin_cases e₁ <;> fin_cases e₂ <;> simp_all

/-- The unique spanning tree `loopedEdge \ {1}` of `loopedEdge` (retaining only `0 : 0 → 1`). -/
def loopedEdgeTree : MPDigraph (Fin 2) (Fin 2) :=
  loopedEdge.delEdge 1

/-- Counterexample to literal Theorem `thm:colST` without looplessness: `loopedEdge` is a
connected MP-digraph that is not a coherently oriented cycle, and `loopedEdgeTree` is a spanning
tree of maximal rank (`1`), yet `k T_{M_G}(1 - k, 0) ≠ (-1)^{r(M_G)} \tau_S(k)` at `k = 2`. -/
theorem thm_colST_literal_counterexample :
    loopedEdge.Connected ∧
      ∃ hMP : loopedEdge.IsMPDigraph,
        ¬ loopedEdge.IsCoherentCycleGraph ∧
        ∃ hST : loopedEdgeTree.IsSpanningTreeOf loopedEdge,
          (loopedEdgeTree.multipathMatroid
            (isMPDigraph_of_isSubgraph hMP hST.1.1)).rank =
              (loopedEdge.multipathMatroid hMP).rank ∧
          (2 : ℤ) * MvPolynomial.eval ![1 - (2 : ℤ), 0]
              (loopedEdge.multipathMatroid hMP).tuttePoly ≠
            (-1 : ℤ) ^ (loopedEdge.multipathMatroid hMP).rank *
              (loopedEdgeTree.tau 2 : ℤ) := by
  have hsrc0 : loopedEdge.src 0 = 0 := rfl
  have htgt0 : loopedEdge.tgt 0 = 1 := rfl
  have hsrc1 : loopedEdge.src 1 = 0 := rfl
  have htgt1 : loopedEdge.tgt 1 = 0 := rfl
  have hV : loopedEdge.vertexSet = Set.univ := rfl
  have hE : loopedEdge.edgeSet = Set.univ := rfl
  have hconn : loopedEdge.Connected := by
    rw [connected_iff_forall_reachable]
    refine ⟨⟨0, hV ▸ mem_univ 0⟩, fun x y _ _ ↦ ?_⟩
    have hlink : loopedEdge.toGraph.IsLink 0 0 1 := by
      rw [toGraph_isLink]; exact ⟨hE ▸ mem_univ 0, Or.inl ⟨hsrc0, htgt0⟩⟩
    fin_cases x <;> fin_cases y
    · exact Graph.Reachable.refl hlink.left_mem
    · exact hlink.reachable
    · exact hlink.symm.reachable
    · exact Graph.Reachable.refl hlink.right_mem
  have htree : loopedEdgeTree.IsTree := by
    rw [isTree_def]
    have : Finite V(loopedEdgeTree.toGraph) := by
      rw [toGraph_vertexSet]; exact loopedEdgeTree.vertexSet_finite.to_subtype
    have : Finite E(loopedEdgeTree.toGraph) := by
      rw [toGraph_edgeSet]; exact loopedEdgeTree.edgeSet_finite.to_subtype
    rw [Graph.isTree_iff_connected_and_ncard_vertexSet_eq]
    refine ⟨?_, ?_⟩
    · rw [Graph.connected_iff_forall_reachable]
      refine ⟨⟨0, by simp [loopedEdgeTree, hV]⟩, fun x y _ _ ↦ ?_⟩
      have hlink : loopedEdgeTree.toGraph.IsLink 0 0 1 := by
        rw [toGraph_isLink, loopedEdgeTree, delEdge_edgeSet, delEdge_src, delEdge_tgt]
        exact ⟨⟨hE ▸ mem_univ 0, by decide⟩, Or.inl ⟨hsrc0, htgt0⟩⟩
      fin_cases x <;> fin_cases y
      · exact Graph.Reachable.refl hlink.left_mem
      · exact hlink.reachable
      · exact hlink.symm.reachable
      · exact Graph.Reachable.refl hlink.right_mem
    · rw [toGraph_vertexSet, toGraph_edgeSet, loopedEdgeTree, delEdge_vertexSet, delEdge_edgeSet,
        hV, hE]
      have h1 : (Set.univ : Set (Fin 2)).ncard = 2 := by simp
      have h2 : ((Set.univ : Set (Fin 2)) \ {1}).ncard = 1 := by
        rw [Set.ncard_sdiff (subset_univ _) (Set.finite_singleton 1),
          Set.ncard_singleton, h1]
      rw [h1, h2]
  have hMP : loopedEdge.IsMPDigraph := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rintro ⟨v₀, v₁, v₂, h01, h02, h12, _⟩
      fin_cases v₀ <;> fin_cases v₁ <;> fin_cases v₂ <;> contradiction
    · rintro ⟨v₀, v₁, v₂, _, h01, h02, _, h12, _⟩
      fin_cases v₀ <;> fin_cases v₁ <;> fin_cases v₂ <;> contradiction
    · rintro ⟨v₀, v₁, v₂, h01, h02, h12, _⟩
      fin_cases v₀ <;> fin_cases v₁ <;> fin_cases v₂ <;> contradiction
    · rintro ⟨v₀, v₁, v₂, _, h01, h02, _, h12, _⟩
      fin_cases v₀ <;> fin_cases v₁ <;> fin_cases v₂ <;> contradiction
    · intro C hC hCcyc
      have hsub : C.IsSubgraph loopedEdgeTree := by
        refine ⟨by rw [loopedEdgeTree, delEdge_vertexSet, hV]; exact subset_univ _, fun a ha ↦ ?_,
          fun a ha ↦ ?_⟩
        · have ha' := hC.2.1 ha; rw [delLoops_edgeSet] at ha'
          rw [loopedEdgeTree, delEdge_edgeSet]
          exact ⟨ha'.1, fun h1 ↦ ha'.2 (h1 ▸ hsrc1.trans htgt1.symm)⟩
        · have ⟨hs, ht⟩ := hC.2.2 a ha
          rw [delLoops_src] at hs; rw [delLoops_tgt] at ht
          rw [loopedEdgeTree, delEdge_src, delEdge_tgt]; exact ⟨hs, ht⟩
      exact absurd hCcyc.2 (no_coherentCycle_of_isForest htree.isForest C hsub)
  have hnotcyc : ¬ loopedEdge.IsCoherentCycleGraph := by
    intro hcyc
    have hout1 := (hcyc.2.2 1 (hV ▸ mem_univ 1)).1
    have hempty : loopedEdge.outEdges 1 = ∅ := by
      ext e; rw [mem_outEdges]; simp only [mem_empty_iff_false, iff_false, not_and]
      intro _; fin_cases e <;> decide
    rw [outdeg_def, hempty, ncard_empty] at hout1; exact absurd hout1 (by decide)
  have hST : loopedEdgeTree.IsSpanningTreeOf loopedEdge :=
    ⟨⟨delEdge_isSubgraph loopedEdge 1, delEdge_vertexSet loopedEdge 1⟩, htree⟩
  have hloop1 : loopedEdge.IsLoopEdge 1 := ⟨hE ▸ mem_univ 1, hsrc1.trans htgt1.symm⟩
  have hmloop1 : (loopedEdge.multipathMatroid hMP).IsLoop 1 :=
    (multipathMatroid_isLoop_iff hMP).mpr hloop1
  have hrk : (loopedEdgeTree.multipathMatroid (isMPDigraph_of_isSubgraph hMP hST.1.1)).rank =
      (loopedEdge.multipathMatroid hMP).rank := by
    have hEq : loopedEdgeTree.multipathMatroid (isMPDigraph_of_isSubgraph hMP hST.1.1) =
        (loopedEdge.multipathMatroid hMP) ＼ {1} := prop_isodelcontr_del hMP 1
    rw [hEq]; exact Matroid.deleteElem_rank_eq_of_not_isColoop hmloop1.not_isColoop
  have h0col : (loopedEdgeTree.multipathMatroid
      (isMPDigraph_of_isSubgraph hMP hST.1.1)).IsColoop 0 := by
    have h0mem : (0 : Fin 2) ∈ loopedEdgeTree.edgeSet := by
      rw [loopedEdgeTree, delEdge_edgeSet]; exact ⟨hE ▸ mem_univ 0, by decide⟩
    rw [lem_treeisth _ (no_coherentCycle_of_isForest htree.isForest) h0mem]
    have hE0 : loopedEdgeTree.edgeSet = {0} := by
      ext e; rw [loopedEdgeTree, delEdge_edgeSet, hE]; fin_cases e <;> simp
    exact ⟨(outdeg_le_one_iff _ _).mpr fun a₁ ha₁ a₂ ha₂ _ _ ↦ by
        rw [hE0] at ha₁ ha₂; exact ha₁.trans ha₂.symm,
      (indeg_le_one_iff _ _).mpr fun a₁ ha₁ a₂ ha₂ _ _ ↦ by
        rw [hE0] at ha₁ ha₂; exact ha₁.trans ha₂.symm⟩
  have hT_tau : loopedEdgeTree.tau 2 = 2 := by
    have htree_eq := thm_colouringtrees (isMPDigraph_of_isSubgraph hMP hST.1.1) htree 2
    have hT0 := cor_tuttegraph_coloop (isMPDigraph_of_isSubgraph hMP hST.1.1) h0col
    have hEempty : (loopedEdgeTree.mpContract 0).edgeSet = ∅ := by
      ext e; rw [mpContract_edgeSet, loopedEdgeTree, delEdge_edgeSet, hE]; fin_cases e <;> simp
    have hrk1 : (loopedEdgeTree.multipathMatroid
        (isMPDigraph_of_isSubgraph hMP hST.1.1)).rank = 1 := by
      have := loopedEdgeTree.multipathMatroid_finite (isMPDigraph_of_isSubgraph hMP hST.1.1)
      have h := h0col.isNonloop.contractElem_rank_add_one_eq
      rw [← prop_isodelcontr_contract (isMPDigraph_of_isSubgraph hMP hST.1.1)
        (mem_edgeSet_of_isColoop h0col) (src_ne_tgt_of_isColoop h0col),
        rank_eq_zero_of_edgeSet_empty _ hEempty] at h
      omega
    rw [hT0, tuttePoly_eq_one_of_edgeSet_empty _ hEempty, mul_one, MvPolynomial.eval_X,
      hrk1] at htree_eq
    simp only [Matrix.cons_val_zero, pow_one] at htree_eq
    omega
  refine ⟨hconn, hMP, hnotcyc, hST, hrk, ?_⟩
  rw [eval_zero_tuttePoly_of_isLoop hMP hloop1 (1 - (2 : ℤ)), mul_zero, hT_tau]
  have hpow : (-1 : ℤ) ^ (loopedEdge.multipathMatroid hMP).rank ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  intro hEq
  exact hpow ((mul_eq_zero.mp hEq.symm).resolve_right (by norm_num))

private lemma no_coherentCycle_of_connected_loopless_not_cycle {G : MPDigraph V E}
    (hG : G.IsMPDigraph) (hconn : G.Connected) (hloop : G.Loopless)
    (hnotcyc : ¬ G.IsCoherentCycleGraph) :
    ∀ C : MPDigraph V E, C.IsSubgraph G → ¬ C.IsCoherentCycleGraph := by
  intro C hC hCcyc
  have hdelEq : G.delLoops = G := by
    refine MPDigraph.ext (delLoops_toMultigraph G) (delLoops_vertexSet G) ?_
    ext e; rw [delLoops_edgeSet]; exact ⟨And.left, fun he ↦ ⟨he, hloop e he⟩⟩
  have hCcomp : C.IsConnectedComponentOf G := by
    have hmp2 : G.delLoops.SatisfiesMP2Literal := hG.2
    rw [hdelEq] at hmp2
    exact hmp2 C hC ⟨hC.loopless hloop, hCcyc⟩
  have hCV : C.vertexSet = G.vertexSet := by
    refine Subset.antisymm hC.1 fun x hx ↦ ?_
    obtain ⟨v₀, hv₀⟩ := hCcyc.1
    have hr := hconn.reachable ((toGraph_vertexSet G).superset (hC.1 hv₀))
      ((toGraph_vertexSet G).superset hx)
    obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp hr
    have hwalk : ∀ {a b}, G.toGraph.Walk a b → a ∈ C.vertexSet → b ∈ C.vertexSet := by
      intro a b w
      induction w with
      | nil => intro ha; exact ha
      | @cons a b c f hf w' ih =>
        intro ha; apply ih; rw [toGraph_isLink] at hf
        rcases hf.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hfC := hCcomp.2.2 f hf.1 (Or.inl ha)
          rw [← (hC.2.2 f hfC).2]; exact C.tgt_mem hfC
        · have hfC := hCcomp.2.2 f hf.1 (Or.inr ha)
          rw [← (hC.2.2 f hfC).1]; exact C.src_mem hfC
    exact hwalk w hv₀
  have hCE : C.edgeSet = G.edgeSet :=
    Subset.antisymm hC.2.1 fun e he ↦ hCcomp.2.2 e he (Or.inl (hCV ▸ G.src_mem he))
  have hGcyc : G.IsCoherentCycleGraph := by
    refine ⟨hCV ▸ hCcyc.1, hconn, fun x hx ↦ ?_⟩
    have hout : G.outEdges x = C.outEdges x := by
      ext f; rw [mem_outEdges, mem_outEdges, hCE]
      exact ⟨fun ⟨hf, hs⟩ ↦ ⟨hf, (hC.2.2 f (hCE.superset hf)).1.trans hs⟩,
        fun ⟨hf, hs⟩ ↦ ⟨hf, (hC.2.2 f (hCE.superset hf)).1.symm.trans hs⟩⟩
    have hin : G.inEdges x = C.inEdges x := by
      ext f; rw [mem_inEdges, mem_inEdges, hCE]
      exact ⟨fun ⟨hf, ht⟩ ↦ ⟨hf, (hC.2.2 f (hCE.superset hf)).2.trans ht⟩,
        fun ⟨hf, ht⟩ ↦ ⟨hf, (hC.2.2 f (hCE.superset hf)).2.symm.trans ht⟩⟩
    rw [outdeg_def, indeg_def, hout, hin, ← outdeg_def, ← indeg_def]
    exact hCcyc.2.2 x (hCV ▸ hx)
  exact hnotcyc hGcyc

private lemma not_isCoherentCycleGraph_mpContract [DecidableEq V] {G : MPDigraph V E}
    (hG : G.IsMPDigraph) (hconn : G.Connected)
    (hnoCyc : ∀ C : MPDigraph V E, C.IsSubgraph G → ¬ C.IsCoherentCycleGraph)
    (hnotcyc : ¬ G.IsCoherentCycleGraph)
    {e : E} (he : e ∈ G.edgeSet) (hcol : (G.multipathMatroid hG).IsColoop e) :
    ¬ (G.mpContract e).IsCoherentCycleGraph := by
  intro hC'
  have hcl := (lem_treeisth_classical_contraction hG hnoCyc he hcol).1
  obtain ⟨hout_e, hin_e⟩ := (lem_treeisth hG hnoCyc he).mp hcol
  have hne : G.src e ≠ G.tgt e := src_ne_tgt_of_isColoop hcol
  have hsrc_ne : ∀ a ∈ G.edgeSet, a ≠ e → G.src a ≠ G.src e := fun a ha hne' hs ↦
    hne' ((outdeg_le_one_iff G _).mp hout_e a ha e he hs rfl)
  have htgt_ne : ∀ a ∈ G.edgeSet, a ≠ e → G.tgt a ≠ G.tgt e := fun a ha hne' ht ↦
    hne' ((indeg_le_one_iff G _).mp hin_e a ha e he ht rfl)
  apply hnotcyc
  refine ⟨⟨G.src e, G.src_mem he⟩, hconn, fun x hx ↦ ?_⟩
  by_cases hxv : x = G.src e
  · subst hxv
    have hout1 : G.outdeg (G.src e) = 1 :=
      le_antisymm hout_e ((G.outdeg_pos_iff _).mpr ⟨e, he, rfl⟩)
    have hin_eq : G.inEdges (G.src e) = (G.mpContract e).inEdges none := by
      ext a; rw [mem_inEdges, mem_inEdges, mpContract_edgeSet, mem_sdiff, mem_singleton_iff]
      constructor
      · rintro ⟨ha, ht⟩
        have hae : a ≠ e := fun h ↦ hne (h ▸ ht).symm
        have haC : a ∈ (G.mpContract e).edgeSet := by rw [mpContract_edgeSet]; exact ⟨ha, hae⟩
        refine ⟨⟨ha, hae⟩, ?_⟩
        rw [(hcl a haC).2, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ht) h]
      · rintro ⟨⟨ha, hae⟩, ht⟩
        have haC : a ∈ (G.mpContract e).edgeSet := by rw [mpContract_edgeSet]; exact ⟨ha, hae⟩
        rw [(hcl a haC).2] at ht
        split_ifs at ht with h
        · exact ⟨ha, h.resolve_right (htgt_ne a ha hae)⟩
    rw [indeg_def, hin_eq, ← indeg_def]
    exact ⟨hout1, (hC'.2.2 none (by rw [mpContract_vertexSet]; exact mem_insert _ _)).2⟩
  · by_cases hxw : x = G.tgt e
    · subst hxw
      have hin1 : G.indeg (G.tgt e) = 1 :=
        le_antisymm hin_e ((G.indeg_pos_iff _).mpr ⟨e, he, rfl⟩)
      have hout_eq : G.outEdges (G.tgt e) = (G.mpContract e).outEdges none := by
        ext a; rw [mem_outEdges, mem_outEdges, mpContract_edgeSet, mem_sdiff, mem_singleton_iff]
        constructor
        · rintro ⟨ha, hs⟩
          have hae : a ≠ e := fun h ↦ hne (h ▸ hs)
          have haC : a ∈ (G.mpContract e).edgeSet := by rw [mpContract_edgeSet]; exact ⟨ha, hae⟩
          refine ⟨⟨ha, hae⟩, ?_⟩
          rw [(hcl a haC).1, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hs) h]
        · rintro ⟨⟨ha, hae⟩, hs⟩
          have haC : a ∈ (G.mpContract e).edgeSet := by rw [mpContract_edgeSet]; exact ⟨ha, hae⟩
          rw [(hcl a haC).1] at hs
          split_ifs at hs with h
          · exact ⟨ha, h.resolve_left (hsrc_ne a ha hae)⟩
      rw [outdeg_def, hout_eq, ← outdeg_def]
      exact ⟨(hC'.2.2 none (by rw [mpContract_vertexSet]; exact mem_insert _ _)).1, hin1⟩
    · have hxC : some x ∈ (G.mpContract e).vertexSet := by
        rw [mpContract_vertexSet]
        exact mem_insert_of_mem none (mem_image_of_mem some ⟨hx, by simp [hxv, hxw]⟩)
      have hout_eq : G.outEdges x = (G.mpContract e).outEdges (some x) := by
        ext a; rw [mem_outEdges, mem_outEdges, mpContract_edgeSet, mem_sdiff, mem_singleton_iff]
        constructor
        · rintro ⟨ha, hs⟩
          have hae : a ≠ e := fun h ↦ hxv (hs.symm.trans (h ▸ rfl))
          have haC : a ∈ (G.mpContract e).edgeSet := by rw [mpContract_edgeSet]; exact ⟨ha, hae⟩
          refine ⟨⟨ha, hae⟩, ?_⟩
          rw [(hcl a haC).1, hs, ite_eq_right_iff.mpr (by tauto)]
        · rintro ⟨⟨ha, hae⟩, hs⟩
          have haC : a ∈ (G.mpContract e).edgeSet := by rw [mpContract_edgeSet]; exact ⟨ha, hae⟩
          rw [(hcl a haC).1] at hs; split_ifs at hs
          exact ⟨ha, Option.some.inj hs⟩
      have hin_eq : G.inEdges x = (G.mpContract e).inEdges (some x) := by
        ext a; rw [mem_inEdges, mem_inEdges, mpContract_edgeSet, mem_sdiff, mem_singleton_iff]
        constructor
        · rintro ⟨ha, ht⟩
          have hae : a ≠ e := fun h ↦ hxw (ht.symm.trans (h ▸ rfl))
          have haC : a ∈ (G.mpContract e).edgeSet := by rw [mpContract_edgeSet]; exact ⟨ha, hae⟩
          refine ⟨⟨ha, hae⟩, ?_⟩
          rw [(hcl a haC).2, ht, ite_eq_right_iff.mpr (by tauto)]
        · rintro ⟨⟨ha, hae⟩, ht⟩
          have haC : a ∈ (G.mpContract e).edgeSet := by rw [mpContract_edgeSet]; exact ⟨ha, hae⟩
          rw [(hcl a haC).2] at ht; split_ifs at ht
          exact ⟨ha, Option.some.inj ht⟩
      rw [outdeg_def, indeg_def, hout_eq, hin_eq, ← outdeg_def, ← indeg_def]
      exact hC'.2.2 (some x) hxC

private lemma thm_colST_aux :
    ∀ (n : ℕ) {V : Type u} {G S : MPDigraph V E} (hG : G.IsMPDigraph) (_hconn : G.Connected)
      (_hloop : G.Loopless) (_hnotcyc : ¬ G.IsCoherentCycleGraph)
      (hS : S.IsSpanningTreeOf G)
      (_hrk : (S.multipathMatroid (isMPDigraph_of_isSubgraph hG hS.1.1)).rank =
        (G.multipathMatroid hG).rank),
      G.edgeSet.ncard = n →
      ∀ k : ℕ,
        (k : ℤ) * MvPolynomial.eval ![1 - (k : ℤ), 0] (G.multipathMatroid hG).tuttePoly =
          (-1 : ℤ) ^ (G.multipathMatroid hG).rank * (S.tau k : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V G S hG hconn hloop hnotcyc hS hrk hcard k
    classical
    have hnoCyc := no_coherentCycle_of_connected_loopless_not_cycle hG hconn hloop hnotcyc
    have hSMP : S.IsMPDigraph := isMPDigraph_of_isSubgraph hG hS.1.1
    by_cases hcol_ex : ∃ e ∈ G.edgeSet, (G.multipathMatroid hG).IsColoop e
    · obtain ⟨e, he, hcol⟩ := hcol_ex
      have hne : G.src e ≠ G.tgt e := src_ne_tgt_of_isColoop hcol
      have := G.multipathMatroid_finite hG
      have := S.multipathMatroid_finite hSMP
      have heS : e ∈ S.edgeSet := by
        obtain ⟨B, hB⟩ := (S.multipathMatroid hSMP).exists_isBase
        have hBindS : S.IsMultipathSet B := (multipathMatroid_indep_iff S hSMP B).mp hB.indep
        have hBindG : (G.multipathMatroid hG).Indep B := by
          rw [multipathMatroid_indep_iff]; exact (hS.1.1.isMultipathSet_iff hBindS.1).mp hBindS
        have hBG : (G.multipathMatroid hG).IsBase B := by
          refine hBindG.isBase_of_eRk_ge (G.edgeSet_finite.subset (hBindS.1.trans hS.1.1.2.1)) ?_
          rw [hBindG.eRk_eq_encard, hB.encard_eq_eRank, ← Matroid.cast_rank_eq,
            ← Matroid.cast_rank_eq, hrk]
        exact hBindS.1 (hcol.mem_of_isBase hBG)
      have hcolS : (S.multipathMatroid hSMP).IsColoop e := by
        obtain ⟨hout, hin⟩ := (lem_treeisth hG hnoCyc he).mp hcol
        rw [lem_treeisth hSMP (no_coherentCycle_of_isForest hS.2.isForest) heS,
          (hS.1.1.2.2 e heS).1, (hS.1.1.2.2 e heS).2]
        exact ⟨(hS.1.1.outdeg_le _).trans hout, (hS.1.1.indeg_le _).trans hin⟩
      have hG' := rmk_delcontr_contract hG he hne
      have hconn' := connected_mpContract_of_isColoop hG hnoCyc hconn he hcol
      have hloop' := (lem_treeisth_classical_contraction hG hnoCyc he hcol).2
      have hnotcyc' := not_isCoherentCycleGraph_mpContract hG hconn hnoCyc hnotcyc he hcol
      have hS'T := isTree_mpContract_of_isColoop hSMP hS.2 hcolS
      have hS'sub : (S.mpContract e).IsSpanningSubgraph (G.mpContract e) := by
        have hclG := (lem_treeisth_classical_contraction hG hnoCyc he hcol).1
        have hclS := (lem_treeisth_classical_contraction hSMP
          (no_coherentCycle_of_isForest hS.2.isForest) heS hcolS).1
        refine ⟨⟨?_, ?_, fun a ha ↦ ?_⟩, ?_⟩
        · rw [mpContract_vertexSet, mpContract_vertexSet, hS.1.2,
            (hS.1.1.2.2 e heS).1, (hS.1.1.2.2 e heS).2]
        · rw [mpContract_edgeSet, mpContract_edgeSet]; exact Set.sdiff_subset_sdiff_left hS.1.1.2.1
        · have haG : a ∈ (G.mpContract e).edgeSet := by
            rw [mpContract_edgeSet] at ha ⊢; exact ⟨hS.1.1.2.1 ha.1, ha.2⟩
          have haS : a ∈ S.edgeSet := by rw [mpContract_edgeSet] at ha; exact ha.1
          obtain ⟨hsS, htS⟩ := hclS a ha; obtain ⟨hsG, htG⟩ := hclG a haG
          rw [hsS, htS, hsG, htG, (hS.1.1.2.2 a haS).1, (hS.1.1.2.2 a haS).2,
            (hS.1.1.2.2 e heS).1, (hS.1.1.2.2 e heS).2]
          exact ⟨rfl, rfl⟩
        · rw [mpContract_vertexSet, mpContract_vertexSet, hS.1.2,
            (hS.1.1.2.2 e heS).1, (hS.1.1.2.2 e heS).2]
      have hS' : (S.mpContract e).IsSpanningTreeOf (G.mpContract e) := ⟨hS'sub, hS'T⟩
      have hneS := src_ne_tgt_of_isColoop hcolS
      have hrankG : ((G.mpContract e).multipathMatroid hG').rank + 1 =
          (G.multipathMatroid hG).rank := by
        rw [prop_isodelcontr_contract hG he hne]; exact hcol.isNonloop.contractElem_rank_add_one_eq
      have hrankS : ((S.mpContract e).multipathMatroid
          (isMPDigraph_of_isSubgraph hG' hS'.1.1)).rank + 1 =
          (S.multipathMatroid hSMP).rank := by
        rw [prop_isodelcontr_contract hSMP heS hneS]
        exact hcolS.isNonloop.contractElem_rank_add_one_eq
      have hcard' : (G.mpContract e).edgeSet.ncard < n := by
        rw [mpContract_edgeSet,
          Set.ncard_sdiff (singleton_subset_iff.mpr he) (Set.finite_singleton e),
          Set.ncard_singleton]
        have hpos : 0 < G.edgeSet.ncard := (Set.ncard_pos G.edgeSet_finite).mpr ⟨e, he⟩
        omega
      have hIH := ih (G.mpContract e).edgeSet.ncard hcard' hG' hconn' hloop' hnotcyc' hS'
        (by omega) rfl k
      have hTutte := congrArg (MvPolynomial.eval ![1 - (k : ℤ), 0]) (cor_tuttegraph_coloop hG hcol)
      rw [map_mul, MvPolynomial.eval_X] at hTutte
      simp only [Matrix.cons_val_zero] at hTutte
      rw [hTutte, ← hrankG, pow_succ, lem_colouringcontraction_int hSMP hS.2 hcolS k]
      calc
        (k : ℤ) * ((1 - (k : ℤ)) *
            MvPolynomial.eval ![1 - (k : ℤ), 0] ((G.mpContract e).multipathMatroid hG').tuttePoly)
          = -((k : ℤ) - 1) * ((k : ℤ) *
              MvPolynomial.eval ![1 - (k : ℤ), 0]
                ((G.mpContract e).multipathMatroid hG').tuttePoly) := by ring
        _ = -((k : ℤ) - 1) * ((-1 : ℤ) ^ ((G.mpContract e).multipathMatroid hG').rank *
              ((S.mpContract e).tau k : ℤ)) := by rw [hIH]
        _ = (-1 : ℤ) ^ ((G.mpContract e).multipathMatroid hG').rank * -1 *
              (((k : ℤ) - 1) * ((S.mpContract e).tau k : ℤ)) := by ring
    · push Not at hcol_ex
      by_cases hsub : G.edgeSet ⊆ S.edgeSet
      · have hEeq : S.edgeSet = G.edgeSet := Subset.antisymm hS.1.1.2.1 hsub
        have hMeq : S.multipathMatroid hSMP = G.multipathMatroid hG := by
          refine Matroid.ext_indep (by simp [hEeq]) fun I hI ↦ ?_
          rw [multipathMatroid_indep_iff, multipathMatroid_indep_iff]
          rw [multipathMatroid_ground] at hI
          exact hS.1.1.isMultipathSet_iff hI
        rw [← hMeq]; exact thm_colouringtrees hSMP hS.2 k
      · obtain ⟨e, heG, heS⟩ := Set.not_subset.mp hsub
        have hnc := hcol_ex e heG
        have hnl : ¬ (G.multipathMatroid hG).IsLoop e := by
          rw [multipathMatroid_isLoop_iff]; exact fun h ↦ hloop e heG h.2
        have hG' := rmk_delcontr_del hG e
        have hS'sub : S.IsSpanningSubgraph (G.delEdge e) :=
          ⟨⟨by rw [delEdge_vertexSet]; exact hS.1.1.1,
            by rw [delEdge_edgeSet]; exact fun a ha ↦ ⟨hS.1.1.2.1 ha, fun h ↦ heS (h ▸ ha)⟩,
            fun a ha ↦ by rw [delEdge_src, delEdge_tgt]; exact hS.1.1.2.2 a ha⟩,
           by rw [delEdge_vertexSet]; exact hS.1.2⟩
        have hS' : S.IsSpanningTreeOf (G.delEdge e) := ⟨hS'sub, hS.2⟩
        have hconn' : (G.delEdge e).Connected := by
          have hSTg : S.toGraph.IsSpanningTree (G.delEdge e).toGraph :=
            (Graph.isSpanningTree_def _ _).mpr
              ⟨⟨hS'sub.1.toGraph_le, by rw [toGraph_vertexSet, toGraph_vertexSet, hS'sub.2]⟩, hS.2⟩
          exact hSTg.connected
        have hrank : ((G.delEdge e).multipathMatroid hG').rank = (G.multipathMatroid hG).rank := by
          rw [prop_isodelcontr_del hG e]; exact Matroid.deleteElem_rank_eq_of_not_isColoop hnc
        obtain ⟨f, hf⟩ := exists_loop_mpContract_of_not_coloop heG
          (mt (lem_treeisth hG hnoCyc heG).mpr hnc)
        have hzero := eval_zero_tuttePoly_of_isLoop
          (rmk_delcontr_contract hG heG (src_ne_tgt_of_not_isLoop heG hnl)) hf (1 - (k : ℤ))
        have hTutte := congrArg (MvPolynomial.eval ![1 - (k : ℤ), 0])
          (cor_tuttegraph_ordinary hG heG hnl hnc)
        rw [map_add, hzero, add_zero] at hTutte
        have hcard' : (G.delEdge e).edgeSet.ncard < n := by
          rw [delEdge_edgeSet,
            Set.ncard_sdiff (singleton_subset_iff.mpr heG) (Set.finite_singleton e),
            Set.ncard_singleton]
          have hpos : 0 < G.edgeSet.ncard := (Set.ncard_pos G.edgeSet_finite).mpr ⟨e, heG⟩
          omega
        have hIH := ih (G.delEdge e).edgeSet.ncard hcard' hG' hconn'
          ((delEdge_isSubgraph G e).loopless hloop) (hnoCyc (G.delEdge e) (delEdge_isSubgraph G e))
          hS' (hrk.trans hrank.symm) rfl k
        rw [hTutte, ← hrank]; exact hIH

/-- Theorem `thm:colST` (repaired with looplessness `hloop : G.Loopless`): if `G` is a connected,
loopless MP-digraph that is not a coherently oriented cycle, and `S` is a spanning tree of `G` of
maximal rank (`r(M_S) = r(M_G)`), then `k * T_{M_G}(1 - k, 0) = (-1)^{r(M_G)} * \tau_S(k)`. -/
theorem thm_colST {G S : MPDigraph V E} (hG : G.IsMPDigraph) (hconn : G.Connected)
    (hloop : G.Loopless) (hnotcyc : ¬ G.IsCoherentCycleGraph)
    (hS : S.IsSpanningTreeOf G)
    (hrk : (S.multipathMatroid (isMPDigraph_of_isSubgraph hG hS.1.1)).rank =
      (G.multipathMatroid hG).rank)
    (k : ℕ) :
    (k : ℤ) * MvPolynomial.eval ![1 - (k : ℤ), 0] (G.multipathMatroid hG).tuttePoly =
      (-1 : ℤ) ^ (G.multipathMatroid hG).rank * (S.tau k : ℤ) :=
  thm_colST_aux G.edgeSet.ncard hG hconn hloop hnotcyc hS hrk rfl k

private lemma cor_tuttecolouring_aux :
    ∀ (n : ℕ) {G S : MPDigraph V E} (hG : G.IsMPDigraph)
      (_hnoCyc : ∀ C : MPDigraph V E, C.IsSubgraph G → ¬ C.IsCoherentCycleGraph)
      (hS : S.IsSpanningForestOf G)
      (_hrk : (S.multipathMatroid (isMPDigraph_of_isSubgraph hG hS.1.1)).rank =
        (G.multipathMatroid hG).rank),
      G.vertexSet.ncard = n →
      ∀ k : ℕ,
        (k : ℤ) ^ G.p0 * MvPolynomial.eval ![1 - (k : ℤ), 0] (G.multipathMatroid hG).tuttePoly =
          (-1 : ℤ) ^ (G.multipathMatroid hG).rank * (S.tau k : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G S hG hnoCyc hS hrk hVcard k
    by_cases hV : G.vertexSet = ∅
    · have hE : G.edgeSet = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦ by
        have := G.src_mem he; rw [hV] at this; exact this
      have hSV : S.vertexSet = ∅ := hS.1.2.trans hV
      have hSE : S.edgeSet = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦ by
        have := S.src_mem he; rw [hSV] at this; exact this
      rw [p0_eq_zero_of_vertexSet_empty hV, tuttePoly_eq_one_of_edgeSet_empty hG hE,
        rank_eq_zero_of_edgeSet_empty hG hE, tau_of_edgeSet_eq_empty hSE, hSV, ncard_empty]
      simp
    · obtain ⟨v₀, hv₀⟩ := Set.nonempty_iff_ne_empty.mpr hV
      obtain ⟨K, hKcomp, hv₀K⟩ := exists_connectedComponent G hv₀
      let R := compComplement G K hKcomp
      have hRsub : R.IsSubgraph G :=
        ⟨by simp [R], by simp [R], fun _ _ ↦ ⟨by simp [R], by simp [R]⟩⟩
      let SK : MPDigraph V E :=
        { toMultigraph := S.toMultigraph
          vertexSet := K.vertexSet
          edgeSet := S.edgeSet ∩ K.edgeSet
          vertexSet_finite := K.vertexSet_finite
          edgeSet_finite := S.edgeSet_finite.inter_of_left _
          src_mem := fun ⟨heS, heK⟩ ↦ by
            change S.src _ ∈ _; rw [(hS.1.1.2.2 _ heS).1, ← (hKcomp.1.2.2 _ heK).1]
            exact K.src_mem heK
          tgt_mem := fun ⟨heS, heK⟩ ↦ by
            change S.tgt _ ∈ _; rw [(hS.1.1.2.2 _ heS).2, ← (hKcomp.1.2.2 _ heK).2]
            exact K.tgt_mem heK
          simple_nonloop := fun h₁ h₂ ↦ S.simple_nonloop h₁.1 h₂.1 }
      let SR : MPDigraph V E :=
        { toMultigraph := S.toMultigraph
          vertexSet := R.vertexSet
          edgeSet := S.edgeSet ∩ R.edgeSet
          vertexSet_finite := R.vertexSet_finite
          edgeSet_finite := S.edgeSet_finite.inter_of_left _
          src_mem := fun ⟨heS, heR⟩ ↦ by
            change S.src _ ∈ _; rw [(hS.1.1.2.2 _ heS).1]; exact R.src_mem heR
          tgt_mem := fun ⟨heS, heR⟩ ↦ by
            change S.tgt _ ∈ _; rw [(hS.1.1.2.2 _ heS).2]; exact R.tgt_mem heR
          simple_nonloop := fun h₁ h₂ ↦ S.simple_nonloop h₁.1 h₂.1 }
      have hVdisj : Disjoint K.vertexSet R.vertexSet := disjoint_sdiff_right
      have hVunion : G.vertexSet = K.vertexSet ∪ R.vertexSet :=
        (Set.union_sdiff_cancel hKcomp.1.1).symm
      have hEunion : G.edgeSet = K.edgeSet ∪ R.edgeSet :=
        (Set.union_sdiff_cancel hKcomp.1.2.1).symm
      have hSKsubS : SK.IsSubgraph S :=
        ⟨hS.1.2.symm ▸ hKcomp.1.1, inter_subset_left, fun _ _ ↦ ⟨rfl, rfl⟩⟩
      have hSRsubS : SR.IsSubgraph S :=
        ⟨hS.1.2.symm ▸ hRsub.1, inter_subset_left, fun _ _ ↦ ⟨rfl, rfl⟩⟩
      have hSKsubK : SK.IsSpanningSubgraph K :=
        ⟨⟨Subset.rfl, inter_subset_right, fun a ⟨haS, haK⟩ ↦
          ⟨(hS.1.1.2.2 a haS).1.trans (hKcomp.1.2.2 a haK).1.symm,
           (hS.1.1.2.2 a haS).2.trans (hKcomp.1.2.2 a haK).2.symm⟩⟩, rfl⟩
      have hSRsubR : SR.IsSpanningSubgraph R :=
        ⟨⟨Subset.rfl, inter_subset_right, fun a ⟨haS, _⟩ ↦ hS.1.1.2.2 a haS⟩, rfl⟩
      have hSVunion : S.vertexSet = SK.vertexSet ∪ SR.vertexSet := hS.1.2.trans hVunion
      have hSEunion : S.edgeSet = SK.edgeSet ∪ SR.edgeSet := by
        ext e; simp only [SK, SR, mem_union, mem_inter_iff]
        exact ⟨fun he ↦ (hEunion ▸ hS.1.1.2.1 he).imp (fun h ↦ ⟨he, h⟩) (fun h ↦ ⟨he, h⟩),
          fun h ↦ h.elim And.left And.left⟩
      have hp0G : G.p0 = 1 + R.p0 := by
        rw [p0_eq_add_of_disjoint_components hKcomp.1 hRsub hVdisj hVunion hEunion,
          p0_eq_one_of_connected hKcomp.2.1]
      have hp0S := p0_eq_add_of_disjoint_components hSKsubS hSRsubS hVdisj hSVunion hSEunion
      have hSKp0_pos : 1 ≤ SK.p0 := p0_pos_of_nonempty ⟨v₀, hv₀K⟩
      have hSRp0_ge : R.p0 ≤ SR.p0 := p0_le_of_isSpanningSubgraph hSRsubR
      have hSKp0 : SK.p0 = 1 := by have := hS.2.2; omega
      have hSRp0 : SR.p0 = R.p0 := by have := hS.2.2; omega
      have hSKtree : SK.IsSpanningTreeOf K :=
        ⟨hSKsubK, (Graph.isTree_def _).mpr ⟨Graph.componentCount_eq_one_iff.mp (p0_def SK ▸ hSKp0),
          hS.2.1.anti hSKsubS.toGraph_le⟩⟩
      have hSRfor : SR.IsSpanningForestOf R :=
        ⟨hSRsubR, hS.2.1.anti hSRsubS.toGraph_le, hSRp0⟩
      obtain ⟨hKMP, hRMP, _, hmatG⟩ := thm_components_binary hG hKcomp.1 hRsub hVdisj hEunion
      have hSMP := isMPDigraph_of_isSubgraph hG hS.1.1
      obtain ⟨hSKMP, hSRMP, _, hmatS⟩ := thm_components_binary hSMP hSKsubS hSRsubS hVdisj hSEunion
      have := K.multipathMatroid_finite hKMP; have := R.multipathMatroid_finite hRMP
      have := SK.multipathMatroid_finite hSKMP; have := SR.multipathMatroid_finite hSRMP
      have hrankG : (G.multipathMatroid hG).rank =
          (K.multipathMatroid hKMP).rank + (R.multipathMatroid hRMP).rank := by
        rw [hmatG, Matroid.disjointSum_rank]
      have hrankS : (S.multipathMatroid hSMP).rank =
          (SK.multipathMatroid hSKMP).rank + (SR.multipathMatroid hSRMP).rank := by
        rw [hmatS, Matroid.disjointSum_rank]
      have hleK := subgraph_rank_le hKMP hSKsubK.1
      have hleR := subgraph_rank_le hRMP hSRsubR.1
      have hKeq := thm_colST hKMP hKcomp.2.1
        (hKcomp.1.loopless (loopless_of_no_coherentCycle hnoCyc))
        (hnoCyc K hKcomp.1) hSKtree (by omega) k
      have hRcard : R.vertexSet.ncard < n := by
        have hpos : 0 < K.vertexSet.ncard := (Set.ncard_pos K.vertexSet_finite).mpr ⟨v₀, hv₀K⟩
        have hle : K.vertexSet.ncard ≤ G.vertexSet.ncard :=
          Set.ncard_le_ncard hKcomp.1.1 G.vertexSet_finite
        have hdiff := Set.ncard_sdiff hKcomp.1.1 K.vertexSet_finite
        rw [hVcard] at hle hdiff
        change (G.vertexSet \ K.vertexSet).ncard < n
        omega
      have hReq := ih R.vertexSet.ncard hRcard hRMP
        (fun C hC ↦ hnoCyc C (hC.trans hRsub)) hSRfor (by omega) rfl k
      have hTutte : (G.multipathMatroid hG).tuttePoly =
          (K.multipathMatroid hKMP).tuttePoly * (R.multipathMatroid hRMP).tuttePoly := by
        rw [hmatG, prop_disjointSum_tuttePoly]
      have htau := tau_mul_of_disjoint_components hSKsubS hSRsubS hVdisj hSVunion hSEunion k
      rw [hp0G, hTutte, hrankG, htau, map_mul, pow_add, pow_one, pow_add, Nat.cast_mul]
      calc
        (k : ℤ) * (k : ℤ) ^ R.p0 *
            (MvPolynomial.eval ![1 - (k : ℤ), 0] (K.multipathMatroid hKMP).tuttePoly *
              MvPolynomial.eval ![1 - (k : ℤ), 0] (R.multipathMatroid hRMP).tuttePoly)
          = ((k : ℤ) * MvPolynomial.eval ![1 - (k : ℤ), 0] (K.multipathMatroid hKMP).tuttePoly) *
              ((k : ℤ) ^ R.p0 *
                MvPolynomial.eval ![1 - (k : ℤ), 0] (R.multipathMatroid hRMP).tuttePoly) := by ring
        _ = ((-1 : ℤ) ^ (K.multipathMatroid hKMP).rank * (SK.tau k : ℤ)) *
              ((-1 : ℤ) ^ (R.multipathMatroid hRMP).rank * (SR.tau k : ℤ)) := by rw [hKeq, hReq]
        _ = (-1 : ℤ) ^ (K.multipathMatroid hKMP).rank *
              (-1 : ℤ) ^ (R.multipathMatroid hRMP).rank * ((SK.tau k : ℤ) * (SR.tau k : ℤ)) := by
            ring

/-- Corollary `cor:tuttecolouring`: if `G` is an MP-digraph without coherently oriented cycles and
`S` is a spanning forest of `G` of maximal rank (`r(M_S) = r(M_G)`), then
`k^{p_0(G)} * T_{M_G}(1 - k, 0) = (-1)^{r(M_G)} * \tau_S(k)`. -/
theorem cor_tuttecolouring {G S : MPDigraph V E} (hG : G.IsMPDigraph)
    (hnoCyc : ∀ C : MPDigraph V E, C.IsSubgraph G → ¬ C.IsCoherentCycleGraph)
    (hS : S.IsSpanningForestOf G)
    (hrk : (S.multipathMatroid (isMPDigraph_of_isSubgraph hG hS.1.1)).rank =
      (G.multipathMatroid hG).rank)
    (k : ℕ) :
    (k : ℤ) ^ G.p0 * MvPolynomial.eval ![1 - (k : ℤ), 0] (G.multipathMatroid hG).tuttePoly =
      (-1 : ℤ) ^ (G.multipathMatroid hG).rank * (S.tau k : ℤ) :=
  cor_tuttecolouring_aux G.vertexSet.ncard hG hnoCyc hS hrk rfl k

end MPDigraph

end Papers.arxiv_2409_14528
