module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Samir Datta, Salman Faris, Asif
   Khan, "Revisiting Tree Canonization using polynomials", arXiv:2408.10338,
   https://arxiv.org/abs/2408.10338. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10338.TreePolyFormulaDefs

import Mathlib.Tactic.Linarith

/-!
# Correctness of the Euler-Tour Preorder Tree Polynomial Formula (§3–§4)

This module proves that the Euler-tour preorder formula `treePolyFormula G cs (firstVertOf G r) a`
defined in `TreePolyFormulaDefs` is a valid preorder arithmetic formula
(`isValidPreorderFormula_treePolyFormula`) whose integer evaluation equals the Eisenstein tree
polynomial `(labelledTreePolyInt hT r rank r).eval (a : ℤ)` (`evalFormula_treePolyFormula`).
-/

public section

namespace Papers.arxiv_2408_10338

open Cslib.Complexity Polynomial SimpleGraph

/-! ### Part 1: Euler-Tour Return, Offset Splitting, and Cyclic Children Specifications -/

private theorem treeEdgeTourLen_go_ge (G : Graph) (i j : ℕ) :
    ∀ fuel acc e, acc ≤ treeEdgeTourLen.go G i j fuel acc e := by
  intro fuel
  induction fuel with
  | zero => intro acc e; rw [treeEdgeTourLen_go_zero]
  | succ fuel ih =>
    intro acc e
    rw [treeEdgeTourLen_go_succ]
    split_ifs
    · exact le_rfl
    · have := ih (acc + 1) (eulerStep G e); omega

private theorem treeEdgeTourLen_go_ret (G : Graph) (i j : ℕ) :
    ∀ fuel acc e,
      treeEdgeTourLen.go G i j fuel acc e < acc + fuel →
      (eulerStep G)^[treeEdgeTourLen.go G i j fuel acc e - acc] e = (j, i) := by
  intro fuel
  induction fuel with
  | zero =>
    intro acc e h
    rw [treeEdgeTourLen_go_zero] at h
    omega
  | succ fuel ih =>
    intro acc e h
    rw [treeEdgeTourLen_go_succ] at h ⊢
    by_cases he : e = (j, i)
    · simp [he]
    · simp only [he, ↓reduceIte] at h ⊢
      have hge := treeEdgeTourLen_go_ge G i j fuel (acc + 1) (eulerStep G e)
      have hrec := ih (acc + 1) (eulerStep G e) (by omega)
      rw [show treeEdgeTourLen.go G i j fuel (acc + 1) (eulerStep G e) - acc =
          (treeEdgeTourLen.go G i j fuel (acc + 1) (eulerStep G e) - (acc + 1)) + 1 by omega,
        Function.iterate_succ_apply]
      exact hrec

private theorem subtreeCard_le_length {G : Graph} (hT : G.induced.IsTree)
    (r v : {x // x ∈ G.vertices}) :
    subtreeCard hT r v ≤ G.vertices.length := by
  have h1 : subtreeCard hT r v ≤ Nat.card {x // x ∈ G.vertices} := by
    rw [subtreeCard_eq_ncard]
    exact (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq (Set.ncard_univ _)
  rw [Graph.natCard_vertexSubtype] at h1
  exact h1.trans G.vertices.toFinset_card_le

private theorem eulerStep_subtree_return {G : Graph} (hT : G.induced.IsTree)
    {r u v : {x // x ∈ G.vertices}} (hch : hT.IsChild r u v) :
    (eulerStep G)^[2 * subtreeCard hT r v - 1] (firstVertOf G u, firstVertOf G v) =
      (firstVertOf G v, firstVertOf G u) := by
  have hvr : v ≠ r := hch.ne_root
  have hpar_eq : hT.treeParent r v = u := hT.isAncestor_treeParent_of_isChild hch
  have hsc_eq : subtreeCard hT u v = subtreeCard hT r v := by
    have h1 := treeSubtreeCardIdx_spec hT r v
    rw [treeSubtreeCardIdx_eq] at h1
    have hne : firstVertOf G v ≠ firstVertOf G r := fun h => hvr (firstVertOf_injective G h)
    simp only [hne, ↓reduceIte, treeParentIdx_spec hT r v hvr, hpar_eq,
      treeEdgeTourLen_spec hT hch.adj] at h1
    have hp1 := subtreeCard_pos hT u v
    have hp2 := subtreeCard_pos hT r v
    omega
  have hlen := treeEdgeTourLen_spec hT hch.adj
  rw [hsc_eq] at hlen
  have hle := subtreeCard_le_length hT r v
  have hpos := subtreeCard_pos hT r v
  have hlt : treeEdgeTourLen.go G (firstVertOf G u) (firstVertOf G v)
      (2 * G.vertices.length) 0 (firstVertOf G u, firstVertOf G v) <
      0 + 2 * G.vertices.length := by
    change treeEdgeTourLen G (firstVertOf G u) (firstVertOf G v) < 0 + 2 * G.vertices.length
    omega
  have hret := treeEdgeTourLen_go_ret G (firstVertOf G u) (firstVertOf G v)
    (2 * G.vertices.length) 0 (firstVertOf G u, firstVertOf G v) hlt
  change (eulerStep G)^[treeEdgeTourLen G (firstVertOf G u) (firstVertOf G v) - 0] _ = _ at hret
  simpa [hlen] using hret

private theorem eulerTourOffset_snd_eq (G : Graph) (cs : List ℕ) (r a : ℕ)
    (e₀ : ℕ × ℕ) (off₀ N : ℕ) :
    (eulerTourOffset G r e₀ off₀ N).2 =
      off₀ + ((List.range N).flatMap fun t =>
        let st := eulerTourOffset G r e₀ off₀ t
        tourEmitAtEdge G cs r a st.1 st.2).length := by
  induction N with
  | zero => simp [eulerTourOffset_zero]
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
      length_tourEmitAtEdge]
    simp only [eulerTourOffset_succ, ih]
    omega

private theorem flatMap_eulerTour_add (G : Graph) (cs : List ℕ) (r a : ℕ)
    (e₀ : ℕ × ℕ) (off₀ A B : ℕ) :
    ((List.range (A + B)).flatMap fun t =>
      let st := eulerTourOffset G r e₀ off₀ t
      tourEmitAtEdge G cs r a st.1 st.2) =
    let P₁ := (List.range A).flatMap fun t =>
      let st := eulerTourOffset G r e₀ off₀ t
      tourEmitAtEdge G cs r a st.1 st.2
    P₁ ++ ((List.range B).flatMap fun t =>
      let st := eulerTourOffset G r ((eulerStep G)^[A] e₀) (off₀ + P₁.length) t
      tourEmitAtEdge G cs r a st.1 st.2) := by
  dsimp only
  have hrange : List.range (A + B) = List.range A ++ (List.range B).map (fun t => A + t) := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp only [List.length_range] at hi1
    by_cases hlt : i < A
    · rw [List.getElem_append_left (by simp; omega)]; simp
    · rw [List.getElem_append_right (by simp; omega)]; simp; omega
  rw [hrange, List.flatMap_append, List.flatMap_map]
  congr 1
  refine List.flatMap_congr fun t _ => ?_
  rw [eulerTourOffset_add, eulerTourOffset_fst G r e₀ off₀ A,
    eulerTourOffset_snd_eq G cs r a e₀ off₀ A]

private noncomputable def cyclicChildrenList {G : Graph} (hT : G.induced.IsTree)
    (r v : {x // x ∈ G.vertices}) : List ℕ :=
  let prev := if v = r then firstVertOf G r else firstVertOf G (hT.treeParent r v)
  (cyclicNeighborsList G prev (firstVertOf G v)).filter (fun c => decide (c ≠ prev))

private theorem cyclicChildrenList_nodup {G : Graph} (hT : G.induced.IsTree)
    (r v : {x // x ∈ G.vertices}) : (cyclicChildrenList hT r v).Nodup :=
  List.Nodup.filter _ (cyclicNeighborsList_nodup G _ _)

private theorem mem_cyclicChildrenList_iff {G : Graph} (hT : G.induced.IsTree)
    (r v : {x // x ∈ G.vertices}) (c : ℕ) :
    c ∈ cyclicChildrenList hT r v ↔
      ∃ (hc : graphIsFirstVert G c = true), hT.IsChild r v (vertOfFirstIdx G hc) := by
  unfold cyclicChildrenList
  simp only [List.mem_filter, mem_cyclicNeighborsList_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hc, hadj⟩, hne⟩
    refine ⟨hc, ?_⟩
    have hadj' : G.induced.Adj v (vertOfFirstIdx G hc) := by
      simpa [vertOfFirstIdx_firstVertOf] using
        (graphAdjIdx_iff_induced G (graphIsFirstVert_firstVertOf G v) hc).mp hadj
    by_cases hvr : v = r
    · subst hvr; exact ⟨hadj', hT.isAncestor_root v _⟩
    · simp only [hvr, ↓reduceIte] at hne
      rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj' with hch | hpar
      · exact hch
      · have hpeq := hpar.unique_parent (hT.isChild_treeParent hvr)
        exact absurd (by rw [← firstVertOf_vertOfFirstIdx G hc, hpeq]) hne
  · rintro ⟨hc, hch⟩
    have hadj : graphAdjIdx G (firstVertOf G v) c = true := by
      rw [graphAdjIdx_iff_induced G (graphIsFirstVert_firstVertOf G v) hc,
        vertOfFirstIdx_firstVertOf]
      exact hch.adj
    refine ⟨⟨hc, hadj⟩, ?_⟩
    by_cases hvr : v = r
    · subst hvr
      simp only [↓reduceIte]
      intro heq
      have : vertOfFirstIdx G hc = v := by
        apply firstVertOf_injective G; rw [firstVertOf_vertOfFirstIdx G hc]; exact heq
      exact hch.adj.ne this.symm
    · simp only [hvr, ↓reduceIte]
      intro heq
      have hweq : vertOfFirstIdx G hc = hT.treeParent r v := by
        apply firstVertOf_injective G; rwa [firstVertOf_vertOfFirstIdx G hc]
      exact hT.notMem_sector_of_isChild hch (hweq ▸ (hT.isChild_treeParent hvr).isAncestor)

private theorem treeNextChildIdx_spec {G : Graph} (hT : G.induced.IsTree)
    (r v : {x // x ∈ G.vertices}) :
    let ri := firstVertOf G r
    let vi := firstVertOf G v
    let cs := cyclicChildrenList hT r v
    ∀ k (hk : k < cs.length),
      treeNextChildIdx G ri vi cs[k] =
        if hk1 : k + 1 < cs.length then some cs[k + 1] else none := by
  intro ri vi cs k hk
  by_cases hvr : v = r
  · subst hvr
    have hnotmem : ri ∉ cyclicNeighborsList G ri ri := by
      rw [mem_cyclicNeighborsList_iff]
      rintro ⟨_, hadj⟩
      exact G.induced.loopless.irrefl v ((graphAdjIdx_firstVertOf G v v).mp hadj)
    have hcs_eq : cs = cyclicNeighborsList G ri ri := by
      dsimp only [cs, cyclicChildrenList]
      simp only [↓reduceIte]
      rw [List.filter_eq_self]
      intro c hc; exact decide_eq_true (fun h => hnotmem (by subst h; exact hc))
    cases hcl : cyclicNeighborsList G ri ri with
    | nil => rw [hcs_eq, hcl] at hk; simp at hk
    | cons c₀ rest =>
      have hfirst : graphNextCyclicNeighbor G ri ri = c₀ := graphNextCyclicNeighbor_eq_head hcl
      have hrot : ∀ j (hj : j ≤ k),
          cyclicNeighborsList G (if j = 0 then ri else cs[j - 1]'(by omega)) ri =
            cs.drop j ++ cs.take j := by
        intro j
        induction j with
        | zero => intro _; simp [hcs_eq]
        | succ j ihj =>
          intro hj
          have hprev_j := ihj (by omega)
          rw [List.drop_eq_getElem_cons (by omega), List.cons_append] at hprev_j
          have hp_lt : (if j = 0 then ri else cs[j - 1]'(by omega)) < G.vertices.length := by
            split_ifs
            · exact firstVertOf_lt G v
            · have hm : cs[j - 1]'(by omega) ∈ cyclicNeighborsList G ri ri := by
                rw [← hcs_eq]; exact List.getElem_mem _
              exact ((graphIsFirstVert_eq_true_iff G _).mp
                ((mem_cyclicNeighborsList_iff G ri ri _).mp hm).1).1
          have hstep := cyclicNeighborsList_step hp_lt hprev_j
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          rw [hstep, List.append_assoc,
            show cs.take j ++ [cs[j]'(by omega)] = cs.take (j + 1) from
              (List.take_succ_eq_append_getElem (by omega)).symm]
      have hcur : cyclicNeighborsList G cs[k] ri = cs.drop (k + 1) ++ cs.take (k + 1) := by
        have hprev_k := hrot k le_rfl
        rw [List.drop_eq_getElem_cons hk, List.cons_append] at hprev_k
        have hp_lt : (if k = 0 then ri else cs[k - 1]'(by omega)) < G.vertices.length := by
          split_ifs
          · exact firstVertOf_lt G v
          · have hm : cs[k - 1]'(by omega) ∈ cyclicNeighborsList G ri ri := by
              rw [← hcs_eq]; exact List.getElem_mem _
            exact ((graphIsFirstVert_eq_true_iff G _).mp
              ((mem_cyclicNeighborsList_iff G ri ri _).mp hm).1).1
        have hstep := cyclicNeighborsList_step hp_lt hprev_k
        rw [hstep, List.append_assoc,
          show cs.take k ++ [cs[k]] = cs.take (k + 1) from
            (List.take_succ_eq_append_getElem hk).symm]
      rw [treeNextChildIdx_eq]
      simp only [show vi = ri from rfl, ↓reduceIte, hfirst]
      by_cases hk1 : k + 1 < cs.length
      · rw [List.drop_eq_getElem_cons hk1, List.cons_append] at hcur
        have hnxt := graphNextCyclicNeighbor_eq_head hcur
        have hne : cs[k + 1] ≠ c₀ := by
          have hc0 : cs[0]'(by omega) = c₀ := by simp [hcs_eq, hcl]
          rw [← hc0]
          intro heq
          have := (List.Nodup.getElem_inj_iff (cyclicChildrenList_nodup hT v v)).mp heq
          omega
        simp [hk1, hnxt, hne]
      · rw [List.drop_eq_nil_of_le (by omega), List.nil_append,
          List.take_of_length_le (by omega)] at hcur
        conv_rhs at hcur => rw [hcs_eq, hcl]
        have hnxt := graphNextCyclicNeighbor_eq_head hcur
        simp [hk1, hnxt]
  · set prev := firstVertOf G (hT.treeParent r v)
    have hprev_lt : prev < G.vertices.length := firstVertOf_lt G _
    have hne_idx : vi ≠ ri := fun h => hvr (firstVertOf_injective G h)
    have hpar_eq : treeParentIdx G ri vi = prev := treeParentIdx_spec hT r v hvr
    have hch := hT.isChild_treeParent hvr
    have hadj : graphAdjIdx G vi prev = true := (graphAdjIdx_firstVertOf G v _).mpr hch.adj.symm
    obtain ⟨cs₀, hcs₀_eq, hcs₀_mem⟩ :=
      cyclicNeighborsList_last_of_adj (graphIsFirstVert_firstVertOf G _) hadj
    have hcs_eq : cs = cs₀ := by
      dsimp only [cs, cyclicChildrenList]
      simp only [hvr, ↓reduceIte]
      rw [hcs₀_eq, List.filter_append, List.filter_cons,
        decide_eq_false (not_not.mpr rfl)]
      simp only [Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil]
      rw [List.filter_eq_self]
      intro c hc; exact decide_eq_true ((hcs₀_mem c).mp hc).2.2
    have hrot : ∀ j (hj : j ≤ k),
        cyclicNeighborsList G (if j = 0 then prev else cs[j - 1]'(by omega)) vi =
          cs.drop j ++ prev :: cs.take j := by
      intro j
      induction j with
      | zero => intro _; simpa [hcs_eq] using hcs₀_eq
      | succ j ihj =>
        intro hj
        have hprev_j := ihj (by omega)
        rw [List.drop_eq_getElem_cons (by omega), List.cons_append] at hprev_j
        have hp_lt : (if j = 0 then prev else cs[j - 1]'(by omega)) < G.vertices.length := by
          split_ifs
          · exact hprev_lt
          · have hm : cs[j - 1]'(by omega) ∈ cs₀ := by rw [← hcs_eq]; exact List.getElem_mem _
            exact ((graphIsFirstVert_eq_true_iff G _).mp ((hcs₀_mem _).mp hm).1).1
        have hstep := cyclicNeighborsList_step hp_lt hprev_j
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [hstep, List.append_assoc, List.cons_append,
          show cs.take j ++ [cs[j]'(by omega)] = cs.take (j + 1) from
            (List.take_succ_eq_append_getElem (by omega)).symm]
    have hcur : cyclicNeighborsList G cs[k] vi = cs.drop (k + 1) ++ prev :: cs.take (k + 1) := by
      have hprev_k := hrot k le_rfl
      rw [List.drop_eq_getElem_cons hk, List.cons_append] at hprev_k
      have hp_lt : (if k = 0 then prev else cs[k - 1]'(by omega)) < G.vertices.length := by
        split_ifs
        · exact hprev_lt
        · have hm : cs[k - 1]'(by omega) ∈ cs₀ := by rw [← hcs_eq]; exact List.getElem_mem _
          exact ((graphIsFirstVert_eq_true_iff G _).mp ((hcs₀_mem _).mp hm).1).1
      have hstep := cyclicNeighborsList_step hp_lt hprev_k
      rw [hstep, List.append_assoc, List.cons_append,
        show cs.take k ++ [cs[k]] = cs.take (k + 1) from
          (List.take_succ_eq_append_getElem hk).symm]
    rw [treeNextChildIdx_eq]
    simp only [hne_idx, ↓reduceIte, hpar_eq]
    by_cases hk1 : k + 1 < cs.length
    · rw [List.drop_eq_getElem_cons hk1, List.cons_append] at hcur
      have hnxt := graphNextCyclicNeighbor_eq_head hcur
      have hne : cs[k + 1] ≠ prev := by
        have hm : cs[k + 1] ∈ cs₀ := by rw [← hcs_eq]; exact List.getElem_mem _
        exact ((hcs₀_mem _).mp hm).2.2
      simp [hk1, hnxt, hne]
    · rw [List.drop_eq_nil_of_le (by omega), List.nil_append] at hcur
      have hnxt := graphNextCyclicNeighbor_eq_head hcur
      simp [hk1, hnxt]

private theorem remSiblingsFormulaSize_spec {G : Graph} (hT : G.induced.IsTree)
    (r par : {x // x ∈ G.vertices}) :
    let cs := cyclicChildrenList hT r par
    ∀ k (hk : k < cs.length),
      remSiblingsFormulaSize G (firstVertOf G r) (firstVertOf G par) cs[k] =
        ((cs.drop k).map (subtreeFormulaSize G (firstVertOf G r))).sum + (cs.length - 1 - k) := by
  intro cs k hk
  have hgo : ∀ fuel k (hk : k < cs.length) acc,
      cs.length - k ≤ fuel →
      remSiblingsFormulaSize.go G (firstVertOf G r) (firstVertOf G par) fuel acc cs[k] =
        acc + ((cs.drop k).map (subtreeFormulaSize G (firstVertOf G r))).sum +
          (cs.length - 1 - k) := by
    intro fuel
    induction fuel with
    | zero => intro k hk acc hfl; omega
    | succ fuel ih =>
      intro k hk acc hfl
      rw [remSiblingsFormulaSize_go_succ]
      have hnxt := treeNextChildIdx_spec hT r par k hk
      change treeNextChildIdx G (firstVertOf G r) (firstVertOf G par) cs[k] = _ at hnxt
      rw [hnxt]
      by_cases hk1 : k + 1 < cs.length
      · simp only [cs, hk1, ↓reduceDIte]
        rw [ih (k + 1) hk1 (acc + 1 + subtreeFormulaSize G (firstVertOf G r) cs[k]) (by omega)]
        rw [List.drop_eq_getElem_cons hk, List.map_cons, List.sum_cons]
        dsimp only [cs] at *; omega
      · simp only [cs, hk1, ↓reduceDIte]
        rw [List.drop_eq_getElem_cons hk, List.drop_eq_nil_of_le (by omega),
          List.map_singleton, List.sum_singleton]
        change acc + _ = _; dsimp only [cs] at hk1 ⊢; omega
  have hcs_le : cs.length ≤ G.vertices.length := by
    have hsub : cs.toFinset ⊆ (List.range G.vertices.length).toFinset := by
      intro c hc
      obtain ⟨hcf, _⟩ := (mem_cyclicChildrenList_iff hT r par c).mp (List.mem_toFinset.mp hc)
      exact List.mem_toFinset.mpr (List.mem_range.mpr ((graphIsFirstVert_eq_true_iff G c).mp hcf).1)
    have h1 := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup (cyclicChildrenList_nodup hT r par),
      List.toFinset_card_of_nodup List.nodup_range, List.length_range] at h1
    exact h1
  simpa [remSiblingsFormulaSize_eq] using hgo G.vertices.length k hk 0 (by omega)

private theorem subtreeFormulaSize_recurrence {G : Graph} (hT : G.induced.IsTree)
    (r v : {x // x ∈ G.vertices}) :
    let ri := firstVertOf G r
    let vi := firstVertOf G v
    let cs := cyclicChildrenList hT r v
    subtreeFormulaSize G ri vi =
      if cs = [] then 3
      else 2 * subtreeCard hT r v + 6 + (cs.map (subtreeFormulaSize G ri)).sum +
        (cs.length - 1) := by
  intro ri vi cs
  classical
  have hsum_sec : ∀ u : {x // x ∈ G.vertices},
      ((List.range G.vertices.length).map fun w =>
        if treeIsInSubtreeIdx G ri (firstVertOf G u) w then vertexEmitCount G ri w else 0).sum =
      ∑ w ∈ (Set.toFinite (hT.sector r u)).toFinset, vertexEmitCount G ri (firstVertOf G w) := by
    intro u
    rw [← List.sum_toFinset _ List.nodup_range, ← Finset.sum_filter_ne_zero]
    have hsub_eq : ((List.range G.vertices.length).toFinset.filter fun w =>
        (if treeIsInSubtreeIdx G ri (firstVertOf G u) w = true then
          vertexEmitCount G ri w else 0) ≠ 0) =
        (List.range G.vertices.length).toFinset.filter fun w =>
          treeIsInSubtreeIdx G ri (firstVertOf G u) w = true := by
      ext w
      simp only [Finset.mem_filter, List.mem_toFinset, List.mem_range]
      constructor
      · rintro ⟨hw, hne⟩; refine ⟨hw, ?_⟩; by_contra hf; simp [hf] at hne
      · rintro ⟨hw, ht⟩; refine ⟨hw, ?_⟩; simp only [ht, ↓reduceIte]
        rw [vertexEmitCount_eq]; dsimp only; split_ifs <;> omega
    rw [hsub_eq]
    have hsum_filt : ∑ w ∈ (List.range G.vertices.length).toFinset.filter
          (fun w => treeIsInSubtreeIdx G ri (firstVertOf G u) w = true),
          (if treeIsInSubtreeIdx G ri (firstVertOf G u) w = true then
            vertexEmitCount G ri w else 0) =
        ∑ w ∈ (List.range G.vertices.length).toFinset.filter
          (fun w => treeIsInSubtreeIdx G ri (firstVertOf G u) w = true),
          vertexEmitCount G ri w :=
      Finset.sum_congr rfl fun w hw => by simp [(Finset.mem_filter.mp hw).2]
    rw [hsum_filt]
    refine Finset.sum_bij
      (fun w hw => vertOfFirstIdx G
        ((treeIsInSubtreeIdx_spec hT r u w).mp (Finset.mem_filter.mp hw).2).1)
      (fun w hw => (Set.Finite.mem_toFinset _).mpr
        ((treeIsInSubtreeIdx_spec hT r u w).mp (Finset.mem_filter.mp hw).2).2)
      (fun w₁ hw₁ w₂ hw₂ heq => by
        have h1 := ((treeIsInSubtreeIdx_spec hT r u w₁).mp (Finset.mem_filter.mp hw₁).2).1
        have h2 := ((treeIsInSubtreeIdx_spec hT r u w₂).mp (Finset.mem_filter.mp hw₂).2).1
        have := congrArg (firstVertOf G) heq
        rwa [firstVertOf_vertOfFirstIdx G h1, firstVertOf_vertOfFirstIdx G h2] at this)
      (fun z hz => by
        have hz' : z ∈ hT.sector r u := (Set.Finite.mem_toFinset _).mp hz
        refine ⟨firstVertOf G z, Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr (List.mem_range.mpr (firstVertOf_lt G z)),
           (treeIsInSubtreeIdx_spec hT r u _).mpr ⟨graphIsFirstVert_firstVertOf G z,
             by simpa [vertOfFirstIdx_firstVertOf] using hz'⟩⟩, vertOfFirstIdx_firstVertOf G z⟩)
      (fun w hw => by
        have h1 := ((treeIsInSubtreeIdx_spec hT r u w).mp (Finset.mem_filter.mp hw).2).1
        rw [firstVertOf_vertOfFirstIdx G h1])
  have hpart : ∑ w ∈ (Set.toFinite (hT.sector r v)).toFinset,
        vertexEmitCount G ri (firstVertOf G w) =
      vertexEmitCount G ri vi +
        ∑ c ∈ childrenFinsetOf hT r v,
          ∑ w ∈ (Set.toFinite (hT.sector r c)).toFinset,
            vertexEmitCount G ri (firstVertOf G w) := by
    have hv_mem : v ∈ (Set.toFinite (hT.sector r v)).toFinset :=
      (Set.Finite.mem_toFinset _).mpr (hT.isAncestor_refl r v)
    rw [← Finset.add_sum_erase _ _ hv_mem]
    congr 1
    have hbiU : (Set.toFinite (hT.sector r v)).toFinset.erase v =
        (childrenFinsetOf hT r v).biUnion fun c => (Set.toFinite (hT.sector r c)).toFinset := by
      ext w
      simp only [Finset.mem_erase, Set.Finite.mem_toFinset, Finset.mem_biUnion,
        mem_childrenFinsetOf_iff]
      rw [and_comm]
      exact (hT.mem_sector_ne_iff_existsUnique_child).trans ⟨fun ⟨c, hc, _⟩ => ⟨c, hc⟩,
        fun ⟨c, hch, hw⟩ => ⟨c, ⟨hch, hw⟩, fun c' ⟨hch', hw'⟩ => by
          by_contra hne
          exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hch' hch hne) hw' hw⟩⟩
    rw [hbiU, Finset.sum_biUnion]
    intro c₁ hc₁ c₂ hc₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne
      ((mem_childrenFinsetOf_iff hT r v c₁).mp hc₁)
      ((mem_childrenFinsetOf_iff hT r v c₂).mp hc₂) hne)
      ((Set.Finite.mem_toFinset _).mp hw₁) ((Set.Finite.mem_toFinset _).mp hw₂)
  have hcs_sum : ∑ c ∈ childrenFinsetOf hT r v,
      ∑ w ∈ (Set.toFinite (hT.sector r c)).toFinset, vertexEmitCount G ri (firstVertOf G w) =
      (cs.map (fun ci => subtreeFormulaSize G ri ci +
        if vertexHasNextSibling G ri ci then 1 else 0)).sum := by
    rw [← List.sum_toFinset _ (cyclicChildrenList_nodup hT r v)]
    refine (Finset.sum_bij
      (fun ci hci => vertOfFirstIdx G ((mem_cyclicChildrenList_iff hT r v ci).mp
        (List.mem_toFinset.mp hci)).1)
      (fun ci hci => (mem_childrenFinsetOf_iff hT r v _).mpr
        ((mem_cyclicChildrenList_iff hT r v ci).mp (List.mem_toFinset.mp hci)).2)
      (fun c₁ h₁ c₂ h₂ heq => by
        have h1 := ((mem_cyclicChildrenList_iff hT r v c₁).mp (List.mem_toFinset.mp h₁)).1
        have h2 := ((mem_cyclicChildrenList_iff hT r v c₂).mp (List.mem_toFinset.mp h₂)).1
        have := congrArg (firstVertOf G) heq
        rwa [firstVertOf_vertOfFirstIdx G h1, firstVertOf_vertOfFirstIdx G h2] at this)
      (fun c hc => ⟨firstVertOf G c, List.mem_toFinset.mpr
        ((mem_cyclicChildrenList_iff hT r v _).mpr ⟨graphIsFirstVert_firstVertOf G c, by
          simpa [vertOfFirstIdx_firstVertOf] using (mem_childrenFinsetOf_iff hT r v c).mp hc⟩),
        vertOfFirstIdx_firstVertOf G c⟩)
      (fun ci hci => by
        have h1 := ((mem_cyclicChildrenList_iff hT r v ci).mp (List.mem_toFinset.mp hci)).1
        set u := vertOfFirstIdx G h1
        have hui : firstVertOf G u = ci := firstVertOf_vertOfFirstIdx G h1
        rw [← hsum_sec u, hui]
        rw [subtreeFormulaSize_eq]
        have hge : 1 ≤ ((List.range G.vertices.length).map fun w =>
            if treeIsInSubtreeIdx G ri ci w = true then vertexEmitCount G ri w else 0).sum := by
          rw [← hui, hsum_sec u]
          have hu_mem : u ∈ (Set.toFinite (hT.sector r u)).toFinset :=
            (Set.Finite.mem_toFinset _).mpr (hT.isAncestor_refl r u)
          have hle := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hu_mem
            (f := fun w => vertexEmitCount G ri (firstVertOf G w))
          have hpos : 1 ≤ vertexEmitCount G ri (firstVertOf G u) := by
            rw [vertexEmitCount_eq]; dsimp only; split_ifs <;> omega
          omega
        by_cases hns : vertexHasNextSibling G ri ci = true
        · simp [hns]; omega
        · simp [hns])).symm
  have hsib_count : (cs.map fun ci => if vertexHasNextSibling G ri ci then 1 else 0).sum =
      cs.length - 1 := by
    have hidx : ∀ k (hk : k < cs.length),
        vertexHasNextSibling G ri cs[k] = decide (k + 1 < cs.length) := by
      intro k hk
      obtain ⟨hck, hch⟩ := (mem_cyclicChildrenList_iff hT r v cs[k]).mp (List.getElem_mem hk)
      set u := vertOfFirstIdx G hck
      have hui : firstVertOf G u = cs[k] := firstVertOf_vertOfFirstIdx G hck
      have hu_ne : u ≠ r := hch.ne_root
      have hu_ne_i : cs[k] ≠ ri := fun h => hu_ne (firstVertOf_injective G (hui.trans h))
      have hpar_u : treeParentIdx G ri cs[k] = vi := by
        rw [← hui, treeParentIdx_spec hT r u hu_ne, hT.isAncestor_treeParent_of_isChild hch]
      rw [vertexHasNextSibling_eq]
      simp only [hu_ne_i, ne_eq, not_false_eq_true, decide_true, Bool.true_and, hpar_u]
      have hnxt := treeNextChildIdx_spec hT r v k hk
      change treeNextChildIdx G ri vi cs[k] = _ at hnxt
      rw [hnxt]
      by_cases hk1 : k + 1 < cs.length
      · simp only [cs, hk1, ↓reduceDIte, Option.isSome_some, decide_true]
      · simp only [cs, hk1, ↓reduceDIte, Option.isSome_none, decide_false]
    have hmap_eq : (cs.map fun ci => if vertexHasNextSibling G ri ci then 1 else 0) =
        (List.range cs.length).map fun k => if k + 1 < cs.length then 1 else 0 := by
      refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
      simp only [List.length_map] at hk1
      simp only [List.getElem_map, List.getElem_range, hidx k hk1]
      by_cases hk' : k + 1 < cs.length <;> simp [hk']
    rw [hmap_eq]
    cases hn : cs.length with
    | zero => simp
    | succ m =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      have hpre : ((List.range m).map fun k => if k + 1 < m + 1 then 1 else 0) =
          List.replicate m 1 := by
        refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
        simp only [List.length_map, List.length_range] at hj1
        simp [hj1]
      rw [hpre, List.sum_replicate, smul_eq_mul, mul_one]
      simp
  have hsplit_map : (cs.map fun ci => subtreeFormulaSize G ri ci +
      if vertexHasNextSibling G ri ci then 1 else 0).sum =
      (cs.map (subtreeFormulaSize G ri)).sum +
      (cs.map fun ci => if vertexHasNextSibling G ri ci then 1 else 0).sum := by
    clear hsib_count hcs_sum
    induction cs with
    | nil => simp
    | cons a l ih => simp [ih]; omega
  conv_lhs => rw [subtreeFormulaSize_eq]
  rw [hsum_sec v, hpart, hcs_sum, hsplit_map, hsib_count]
  have hsc : treeSubtreeCardIdx G ri vi = subtreeCard hT r v := treeSubtreeCardIdx_spec hT r v
  have hleaf_iff : cs = [] ↔ subtreeCard hT r v = 1 := by
    rw [subtreeCard_eq_one_iff_children_empty]
    constructor
    · intro hnil
      ext u
      simp only [Set.mem_empty_iff_false, iff_false, SimpleGraph.IsTree.mem_children_iff]
      intro hch
      have hmem : firstVertOf G u ∈ cs :=
        (mem_cyclicChildrenList_iff hT r v _).mpr ⟨graphIsFirstVert_firstVertOf G u, by
          simpa [vertOfFirstIdx_firstVertOf] using hch⟩
      simp [hnil] at hmem
    · intro hemp
      cases hcs : cs with
      | nil => rfl
      | cons c _ =>
        have hcm : c ∈ cyclicChildrenList hT r v := by
          change c ∈ cs; rw [hcs]; exact List.mem_cons_self
        obtain ⟨hc, hch⟩ := (mem_cyclicChildrenList_iff hT r v c).mp hcm
        have : vertOfFirstIdx G hc ∈ hT.children r v := hch
        simp [hemp] at this
  have hpos := subtreeCard_pos hT r v
  rw [vertexEmitCount_eq]
  dsimp only
  rw [hsc]
  by_cases hcs_nil : cs = []
  · have h1 : subtreeCard hT r v = 1 := hleaf_iff.mp hcs_nil
    simp only [hcs_nil, List.map_nil, List.sum_nil, List.length_nil, h1, le_refl, ↓reduceIte]
    by_cases hns : vertexHasNextSibling G ri vi = true <;> simp [hns]
  · have hge2 : 2 ≤ subtreeCard hT r v := by
      have hne1 : subtreeCard hT r v ≠ 1 := fun h => hcs_nil (hleaf_iff.mpr h)
      omega
    have hnotle : ¬subtreeCard hT r v ≤ 1 := by omega
    simp only [hcs_nil, ↓reduceIte, hnotle]
    by_cases hns : vertexHasNextSibling G ri vi = true <;> simp [hns] <;> omega

/-! ### Part 2: Unified Subtree and Children-Product Induction on the Euler Tour -/

private theorem evalSeg_leafTreeFormula {R : Type*} [CommRing R] {F : List FormulaNode}
    {a p o : ℕ} (hfit : o + 3 ≤ F.length)
    (hslice : ∀ k (hk : k < 3), F[o + k]'(by omega) = (leafTreeFormula a p o)[k]) :
    evalSeg (R := R) F o none 0 = (a : R) + (p : R) := by
  have h0 : F[o]'(by omega) = ⟨1, 3, o + 2, 0⟩ := by
    simpa [leafTreeFormula_eq] using hslice 0 (by omega)
  have h1 : F[o + 1]'(by omega) = constNode a := by
    simpa [leafTreeFormula_eq] using hslice 1 (by omega)
  have h2 : F[o + 2]'(by omega) = constNode p := by
    simpa [leafTreeFormula_eq] using hslice 2 (by omega)
  rw [evalSeg_unfold]
  simp only [reduceCtorEq, ↓reduceIte, show o < F.length by omega, ↓reduceDIte, h0,
    show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 4 by omega,
    show o + 1 < o + 2 ∧ o + 2 < F.length by omega, and_self]
  rw [evalSeg_constNode (by omega) h1, evalSeg_constNode (by omega) h2]

/-- Unified Euler-tour formula specification for BOTH non-root vertices and the root `r`:
for any vertex `v` with `2 ≤ m = subtreeCard hT r v` (so `chs = cyclicChildrenList hT r v` is
nonempty), running `2 * (m - 1)` steps from `(vi, chs[0])` at offset `o` emits the valid product
subformula `P` for `∏ u ∈ children v, C_u(a)`!
Proved jointly with the non-root subtree specification by strong induction on `m =
  subtreeCard hT r v`. -/
private theorem eulerTour_joint_formula_spec {G : Graph} (cs : List ℕ) (hT : G.induced.IsTree)
    (r : {x // x ∈ G.vertices}) (a : ℕ) :
    ∀ (m : ℕ) (v : {x // x ∈ G.vertices}),
      subtreeCard hT r v = m →
      let ri := firstVertOf G r
      let vi := firstVertOf G v
      let chs := cyclicChildrenList hT r v
      -- (1) If `chs ≠ []`, the `2 * (m - 1)` tour steps starting at `(vi, chs[0])` emit the
      --     valid product formula of `v`'s children!
      (∀ (hne : chs ≠ []) (o : ℕ),
        let c₀ := chs[0]'(List.length_pos_of_ne_nil hne)
        let P := (List.range (2 * (m - 1))).flatMap fun t =>
          let st := eulerTourOffset G ri (vi, c₀) o t
          tourEmitAtEdge G cs ri a st.1 st.2
        P.length = (chs.map (subtreeFormulaSize G ri)).sum + (chs.length - 1) ∧
        IsValidSubformulaAt o P ∧
        (∀ (F : List FormulaNode) (hfit : o + P.length ≤ F.length),
          (∀ j (hj : j < P.length), F[o + j]'(by omega) = P[j]) →
          evalSeg (R := ℤ) F o none 0 =
            ∏ u ∈ childrenFinsetOf hT r v,
              (labelledTreePolyInt hT r (fun w => colorRankIdx G cs (firstVertOf G w)) u).eval
                (a : ℤ))) ∧
      -- (2) If `v ≠ r`, the `2 * m - 1` tour steps starting at `(parent v, v)` emit the optional
      --     leading `*` plus the valid subtree formula `C_v(a)`!
      (∀ (hvr : v ≠ r) (off : ℕ),
        let ui := firstVertOf G (hT.treeParent r v)
        let emitted := (List.range (2 * m - 1)).flatMap fun t =>
          let st := eulerTourOffset G ri (ui, vi) off t
          tourEmitAtEdge G cs ri a st.1 st.2
        let hasSib := vertexHasNextSibling G ri vi
        let bodyOff := if hasSib then off + 1 else off
        let body := if hasSib then emitted.tail else emitted
        (hasSib = true →
          emitted =
            ⟨3, remSiblingsFormulaSize G ri ui vi, off + 1 + subtreeFormulaSize G ri vi, 0⟩ ::
              body) ∧
        body.length = subtreeFormulaSize G ri vi ∧
        IsValidSubformulaAt bodyOff body ∧
        (∀ (F : List FormulaNode) (hfit : bodyOff + body.length ≤ F.length),
          (∀ k (hk : k < body.length), F[bodyOff + k]'(by omega) = body[k]) →
          evalSeg (R := ℤ) F bodyOff none 0 =
            (labelledTreePolyInt hT r (fun w => colorRankIdx G cs (firstVertOf G w)) v).eval
              (a : ℤ))) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro v hm
    set ri := firstVertOf G r
    set vi := firstVertOf G v
    set chs := cyclicChildrenList hT r v
    have hm_pos : 0 < m := hm ▸ subtreeCard_pos hT r v
    let childW (c : ℕ) : ℕ :=
      if hc : graphIsFirstVert G c = true then subtreeCard hT r (vertOfFirstIdx G hc) else 0
    have hsum_chs : (chs.map childW).sum = m - 1 := by
      classical
      have hsub := subtreeCard_eq_one_add_sum_children hT r v
      rw [hm] at hsub
      suffices hmap : (chs.map childW).sum = ∑ w ∈ childrenFinsetOf hT r v, subtreeCard hT r w by
        omega
      rw [← List.sum_toFinset _ (cyclicChildrenList_nodup hT r v)]
      refine Finset.sum_bij
        (fun c hc => vertOfFirstIdx G ((mem_cyclicChildrenList_iff hT r v c).mp
          (List.mem_toFinset.mp hc)).1)
        (fun c hc => (mem_childrenFinsetOf_iff hT r v _).mpr
          ((mem_cyclicChildrenList_iff hT r v c).mp (List.mem_toFinset.mp hc)).2)
        (fun c₁ h₁ c₂ h₂ heq => by
          have h1 := ((mem_cyclicChildrenList_iff hT r v c₁).mp (List.mem_toFinset.mp h₁)).1
          have h2 := ((mem_cyclicChildrenList_iff hT r v c₂).mp (List.mem_toFinset.mp h₂)).1
          have := congrArg (firstVertOf G) heq
          rwa [firstVertOf_vertOfFirstIdx G h1, firstVertOf_vertOfFirstIdx G h2] at this)
        (fun w hw => ⟨firstVertOf G w, List.mem_toFinset.mpr
          ((mem_cyclicChildrenList_iff hT r v _).mpr ⟨graphIsFirstVert_firstVertOf G w, by
            simpa [vertOfFirstIdx_firstVertOf] using (mem_childrenFinsetOf_iff hT r v w).mp hw⟩),
          vertOfFirstIdx_firstVertOf G w⟩)
        (fun c hc => by
          have h1 := ((mem_cyclicChildrenList_iff hT r v c).mp (List.mem_toFinset.mp hc)).1
          simp [h1])
    -- First prove part (1): product over `chs` starting at `(vi, chs[0])`!
    have hpart1 : ∀ (hne : chs ≠ []) (o : ℕ),
        let c₀ := chs[0]'(List.length_pos_of_ne_nil hne)
        let P := (List.range (2 * (m - 1))).flatMap fun t =>
          let st := eulerTourOffset G ri (vi, c₀) o t
          tourEmitAtEdge G cs ri a st.1 st.2
        P.length = (chs.map (subtreeFormulaSize G ri)).sum + (chs.length - 1) ∧
        IsValidSubformulaAt o P ∧
        (∀ (F : List FormulaNode) (hfit : o + P.length ≤ F.length),
          (∀ j (hj : j < P.length), F[o + j]'(by omega) = P[j]) →
          evalSeg (R := ℤ) F o none 0 =
            ∏ u ∈ childrenFinsetOf hT r v,
              (labelledTreePolyInt hT r (fun w => colorRankIdx G cs (firstVertOf G w)) u).eval
                (a : ℤ)) := by
      intro hne o
      -- Induct downwards on suffixes `chs.drop k` (`k < chs.length`)!
      have hsuf : ∀ (k : ℕ) (hk : k < chs.length) (o' : ℕ),
          let xs := chs.drop k
          let W := (xs.map childW).sum
          let P := (List.range (2 * W)).flatMap fun t =>
            let st := eulerTourOffset G ri (vi, chs[k]) o' t
            tourEmitAtEdge G cs ri a st.1 st.2
          P.length = (xs.map (subtreeFormulaSize G ri)).sum + (xs.length - 1) ∧
          IsValidSubformulaAt o' P ∧
          (∀ (F : List FormulaNode) (hfit : o' + P.length ≤ F.length),
            (∀ j (hj : j < P.length), F[o' + j]'(by omega) = P[j]) →
            evalSeg (R := ℤ) F o' none 0 =
              (xs.map fun c =>
                if hc : graphIsFirstVert G c = true then
                  (labelledTreePolyInt hT r (fun w => colorRankIdx G cs (firstVertOf G w))
                    (vertOfFirstIdx G hc)).eval (a : ℤ)
                else 1).prod) := by
        intro k hk
        induction hrem : chs.length - 1 - k generalizing k with
        | zero =>
          intro o'
          have hklast : k = chs.length - 1 := by omega
          have hdrop : chs.drop k = [chs[k]] := by
            rw [List.drop_eq_getElem_cons hk, List.drop_eq_nil_of_le (by omega)]
          obtain ⟨hck, hchk⟩ := (mem_cyclicChildrenList_iff hT r v chs[k]).mp (List.getElem_mem hk)
          set w := vertOfFirstIdx G hck
          have hw_i : firstVertOf G w = chs[k] := firstVertOf_vertOfFirstIdx G hck
          have hpar_w : hT.treeParent r w = v := hT.isAncestor_treeParent_of_isChild hchk
          have hw_ne : w ≠ r := hchk.ne_root
          have hsc_lt : subtreeCard hT r w < m := hm ▸ subtreeCard_lt_of_isChild hT r hchk
          have hsc_pos : 0 < subtreeCard hT r w := subtreeCard_pos hT r w
          have hW : ((chs.drop k).map childW).sum = subtreeCard hT r w := by
            simp [hdrop, childW, hck, w]
          -- Last child `chs[k]` has `vertexHasNextSibling G ri chs[k] = false`!
          have hnosib : vertexHasNextSibling G ri chs[k] = false := by
            have hnxt := treeNextChildIdx_spec hT r v k hk
            change treeNextChildIdx G ri vi chs[k] = _ at hnxt
            have hpar_idx : treeParentIdx G ri chs[k] = vi := by
              rw [← hw_i, treeParentIdx_spec hT r w hw_ne, hpar_w]
            rw [vertexHasNextSibling_eq]
            rw [hpar_idx, hnxt]
            have hnot : ¬(k + 1 < (cyclicChildrenList hT r v).length) := by
              change ¬(k + 1 < chs.length); omega
            simp [hnot]
          -- Split `2 * W = (2 * W - 1) + 1`: the last step is return edge `(chs[k], vi)` emitting
          -- `[]`!
          have hret : (eulerStep G)^[2 * subtreeCard hT r w - 1] (vi, chs[k]) = (chs[k], vi) := by
            rw [← hw_i]; exact eulerStep_subtree_return hT hchk
          have hret_nil : ∀ o'', tourEmitAtEdge G cs ri a (chs[k], vi) o'' = [] := fun o'' => by
            rw [tourEmitAtEdge_eq]
            split_ifs with hcnd
            · exfalso
              have hvr : v ≠ r := fun h => hcnd.1 (congrArg (firstVertOf G) h)
              have hpar_v : treeParentIdx G ri vi = firstVertOf G (hT.treeParent r v) :=
                treeParentIdx_spec hT r v hvr
              rw [hpar_v] at hcnd
              have hweq : w = hT.treeParent r v := firstVertOf_injective G (hw_i.trans hcnd.2)
              exact hT.notMem_sector_of_isChild hchk (hweq ▸ (hT.isChild_treeParent hvr).isAncestor)
            · rfl
          have hsplit := flatMap_eulerTour_add G cs ri a (vi, chs[k]) o' (2 * subtreeCard hT r w -
            1) 1
          have h2w : 2 * ((chs.drop k).map childW).sum = (2 * subtreeCard hT r w - 1) + 1 := by
            omega
          have hP_eq : ((List.range (2 * ((chs.drop k).map childW).sum)).flatMap fun t =>
              let st := eulerTourOffset G ri (vi, chs[k]) o' t
              tourEmitAtEdge G cs ri a st.1 st.2) =
              ((List.range (2 * subtreeCard hT r w - 1)).flatMap fun t =>
                let st := eulerTourOffset G ri (vi, chs[k]) o' t
                tourEmitAtEdge G cs ri a st.1 st.2) := by
            rw [h2w, hsplit]
            dsimp only
            rw [List.range_one, List.flatMap_singleton]
            simp [eulerTourOffset_zero, hret, hret_nil]
          obtain ⟨_, hlen_w, hval_w, hev_w⟩ :=
            (ih (subtreeCard hT r w) hsc_lt w rfl).2 hw_ne o'
          simp only [hpar_w, hw_i,
            show vertexHasNextSibling G (firstVertOf G r) chs[k] = false from hnosib,
            Bool.false_eq_true, ↓reduceIte] at hlen_w hval_w hev_w
          dsimp only
          refine ⟨?_, ?_, fun F hfit hslice => ?_⟩
          · rw [hP_eq, hdrop]; simp only [List.map_singleton, List.sum_singleton,
              List.length_singleton, Nat.sub_self, Nat.add_zero]; exact hlen_w
          · rw [hP_eq]; exact hval_w
          · rw [hdrop, List.map_singleton, List.prod_singleton]
            simp only [hck, ↓reduceDIte]
            exact hev_w F (by rwa [← hP_eq]) fun j hj => by
              have h1 := hslice j (by rwa [hP_eq])
              simp only [hP_eq] at h1
              exact h1
        | succ d ihd =>
          intro o'
          have hk1 : k + 1 < chs.length := by omega
          have hdrop : chs.drop k = chs[k] :: chs.drop (k + 1) := List.drop_eq_getElem_cons hk
          obtain ⟨hck, hchk⟩ := (mem_cyclicChildrenList_iff hT r v chs[k]).mp (List.getElem_mem hk)
          set w := vertOfFirstIdx G hck
          have hw_i : firstVertOf G w = chs[k] := firstVertOf_vertOfFirstIdx G hck
          have hpar_w : hT.treeParent r w = v := hT.isAncestor_treeParent_of_isChild hchk
          have hw_ne : w ≠ r := hchk.ne_root
          have hsc_lt : subtreeCard hT r w < m := hm ▸ subtreeCard_lt_of_isChild hT r hchk
          have hsc_pos : 0 < subtreeCard hT r w := subtreeCard_pos hT r w
          have hpar_idx : treeParentIdx G ri chs[k] = vi := by
            rw [← hw_i, treeParentIdx_spec hT r w hw_ne, hpar_w]
          have hnxt_eq : treeNextChildIdx G ri vi chs[k] = some chs[k + 1] := by
            have hspec := treeNextChildIdx_spec hT r v k hk
            change treeNextChildIdx G ri vi chs[k] = _ at hspec
            rw [hspec]
            have hk1' : k + 1 < (cyclicChildrenList hT r v).length := hk1
            simp only [hk1', ↓reduceDIte]
            rfl
          have hstep_next : eulerStep G (chs[k], vi) = (vi, chs[k + 1]) := by
            rw [treeNextChildIdx_eq] at hnxt_eq
            rw [eulerStep_eq]
            dsimp only
            by_cases hvr : vi = ri
            · simp only [hvr, ↓reduceIte] at hnxt_eq ⊢
              split_ifs at hnxt_eq
              injection hnxt_eq with heq; rw [heq]
            · simp only [hvr, ↓reduceIte] at hnxt_eq ⊢
              split_ifs at hnxt_eq
              injection hnxt_eq with heq; rw [heq]
          have hret : (eulerStep G)^[2 * subtreeCard hT r w - 1] (vi, chs[k]) = (chs[k], vi) := by
            rw [← hw_i]; exact eulerStep_subtree_return hT hchk
          have hret_next : (eulerStep G)^[2 * subtreeCard hT r w] (vi, chs[k]) =
            (vi, chs[k + 1]) := by
            rw [show 2 * subtreeCard hT r w = (2 * subtreeCard hT r w - 1) + 1 by omega,
              Function.iterate_succ_apply', hret, hstep_next]
          have hret_nil : ∀ o'', tourEmitAtEdge G cs ri a (chs[k], vi) o'' = [] := fun o'' => by
            rw [tourEmitAtEdge_eq]
            split_ifs with hcnd
            · exfalso
              have hvr : v ≠ r := fun h => hcnd.1 (congrArg (firstVertOf G) h)
              have hpar_v : treeParentIdx G ri vi = firstVertOf G (hT.treeParent r v) :=
                treeParentIdx_spec hT r v hvr
              rw [hpar_v] at hcnd
              have hweq : w = hT.treeParent r v := firstVertOf_injective G (hw_i.trans hcnd.2)
              exact hT.notMem_sector_of_isChild hchk (hweq ▸ (hT.isChild_treeParent hvr).isAncestor)
            · rfl
          have hsib : vertexHasNextSibling G ri chs[k] = true := by
            rw [vertexHasNextSibling_eq]
            have hne_ri : chs[k] ≠ ri := fun h => hw_ne (firstVertOf_injective G (hw_i.trans h))
            simp [hne_ri, hpar_idx, hnxt_eq]
          -- Apply strong IH to `w` at offset `o'`!
          obtain ⟨hhead_w, hlen_w, hval_w, hev_w⟩ :=
            (ih (subtreeCard hT r w) hsc_lt w rfl).2 hw_ne o'
          simp only [hpar_w, hw_i,
            show vertexHasNextSibling G (firstVertOf G r) chs[k] = true from hsib,
            ↓reduceIte] at hhead_w hlen_w hval_w hev_w
          set body_w := ((List.range (2 * subtreeCard hT r w - 1)).flatMap fun t =>
            let st := eulerTourOffset G ri (vi, chs[k]) o' t
            tourEmitAtEdge G cs ri a st.1 st.2).tail
          change body_w.length = subtreeFormulaSize G ri chs[k] at hlen_w
          have hemit_w : ((List.range (2 * subtreeCard hT r w)).flatMap fun t =>
              let st := eulerTourOffset G ri (vi, chs[k]) o' t
              tourEmitAtEdge G cs ri a st.1 st.2) =
              ⟨3, remSiblingsFormulaSize G ri vi chs[k],
                o' + 1 + subtreeFormulaSize G ri chs[k], 0⟩ :: body_w := by
            rw [show 2 * subtreeCard hT r w = (2 * subtreeCard hT r w - 1) + 1 by omega,
              flatMap_eulerTour_add]
            dsimp only
            rw [List.range_one, List.flatMap_singleton]
            simp only [eulerTourOffset_zero, hret, hret_nil, List.append_nil]
            exact hhead_w trivial
          -- Split `2 * W` into `2 * subtreeCard hT r w` (child `k`) + `2 * W_rest` (children `k + 1
          -- ..`)!
          set W_rest := ((chs.drop (k + 1)).map childW).sum
          have hW_split : 2 * ((chs.drop k).map childW).sum =
              2 * subtreeCard hT r w + 2 * W_rest := by
            rw [hdrop, List.map_cons, List.sum_cons]
            simp only [childW, hck, ↓reduceDIte]
            change 2 * (subtreeCard hT r w + W_rest) = _
            omega
          have hsplit_all := flatMap_eulerTour_add G cs ri a (vi, chs[k]) o'
            (2 * subtreeCard hT r w) (2 * W_rest)
          have hlen_emit_w : (⟨3, remSiblingsFormulaSize G ri vi chs[k],
              o' + 1 + subtreeFormulaSize G ri chs[k], 0⟩ :: body_w).length =
              1 + subtreeFormulaSize G ri chs[k] := by
            rw [List.length_cons, hlen_w]; omega
          -- Apply `ihd` to `k + 1` at offset `o' + 1 + subtreeFormulaSize G ri chs[k]`!
          obtain ⟨hlen_r, hval_r, hev_r⟩ :=
            ihd (k + 1) hk1 (by omega) (o' + 1 + subtreeFormulaSize G ri chs[k])
          set R := (List.range (2 * W_rest)).flatMap fun t =>
            let st := eulerTourOffset G ri (vi, chs[k + 1])
              (o' + 1 + subtreeFormulaSize G ri chs[k]) t
            tourEmitAtEdge G cs ri a st.1 st.2
          change R.length = ((chs.drop (k + 1)).map (subtreeFormulaSize G ri)).sum +
            ((chs.drop (k + 1)).length - 1) at hlen_r
          have hP_eq : ((List.range (2 * ((chs.drop k).map childW).sum)).flatMap fun t =>
              let st := eulerTourOffset G ri (vi, chs[k]) o' t
              tourEmitAtEdge G cs ri a st.1 st.2) =
              ⟨3, 1 + body_w.length + R.length, o' + 1 + body_w.length, 0⟩ :: (body_w ++ R) := by
            rw [hW_split, hsplit_all]
            dsimp only
            rw [hemit_w, hret_next, hlen_emit_w, ← Nat.add_assoc, List.cons_append]
            congr 1
            have hrem_eq : remSiblingsFormulaSize G ri vi chs[k] =
              1 + body_w.length + R.length := by
              have hrem := remSiblingsFormulaSize_spec hT r v k hk
              change remSiblingsFormulaSize G ri vi chs[k] =
                ((chs.drop k).map (subtreeFormulaSize G ri)).sum + (chs.length - 1 - k) at hrem
              rw [hrem, hlen_w, hlen_r, hdrop, List.map_cons, List.sum_cons, List.length_drop]
              omega
            rw [hrem_eq, hlen_w]
          have hlen_tot : (⟨3, 1 + body_w.length + R.length, o' + 1 + body_w.length, 0⟩ ::
              (body_w ++ R)).length =
              ((chs.drop k).map (subtreeFormulaSize G ri)).sum + ((chs.drop k).length - 1) := by
            rw [List.length_cons, List.length_append, hlen_w, hlen_r, hdrop,
              List.map_cons, List.sum_cons, List.length_cons, List.length_drop]
            omega
          dsimp only
          refine ⟨?_, ?_, fun F hfit hslice => ?_⟩
          · rw [hP_eq]; exact hlen_tot
          · rw [hP_eq]
            exact isValidSubformulaAt_binOp (op := 3) (Or.inr (Or.inr rfl)) hval_w
              (by simpa [hlen_w] using hval_r)
          have hfit' : o' + (⟨3, 1 + body_w.length + R.length, o' + 1 + body_w.length, 0⟩ ::
              (body_w ++ R)).length ≤ F.length := by rwa [← hP_eq]
          have hslice' : ∀ j (hj : j < (⟨3, 1 + body_w.length + R.length,
              o' + 1 + body_w.length, 0⟩ :: (body_w ++ R)).length),
              F[o' + j]'(by omega) =
                (⟨3, 1 + body_w.length + R.length, o' + 1 + body_w.length, 0⟩ ::
                  (body_w ++ R))[j] := fun j hj => by
            have hs := hslice j (by rwa [hP_eq])
            simp only [hP_eq] at hs
            exact hs
          have h0 : F[o']'(by simp at hfit'; omega) =
              ⟨3, 1 + body_w.length + R.length, o' + 1 + body_w.length, 0⟩ := by
            simpa using hslice' 0 (by simp)
          rw [evalSeg_unfold]
          have hLpos := hval_w.1
          have hRpos := hval_r.1
          simp only [reduceCtorEq, ↓reduceIte, show o' < F.length by simp at hfit'; omega,
            ↓reduceDIte,
            h0, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 4 by omega, show (3 : ℕ) ≠ 1 by omega,
            show (3 : ℕ) ≠ 2 by omega,
            show o' + 1 < o' + 1 + body_w.length ∧ o' + 1 + body_w.length < F.length by
              simp at hfit'; omega, and_self]
          have hfitL : o' + 1 + body_w.length ≤ F.length := by
            rw [List.length_cons, List.length_append] at hfit'; omega
          have hL_eval := hev_w F hfitL fun j hj => by
            change j < body_w.length at hj
            have hs := hslice' (j + 1) (by rw [List.length_cons, List.length_append]; omega)
            have hs' : F[o' + 1 + j]'(by omega) =
                (⟨3, 1 + body_w.length + R.length, o' + 1 + body_w.length, 0⟩ ::
                  (body_w ++ R))[j + 1]'(by rw [List.length_cons, List.length_append]; omega) := by
              convert hs using 2; omega
            simp only [List.getElem_cons_succ, List.getElem_append_left hj] at hs'
            exact hs'
          have hfitR : o' + 1 + subtreeFormulaSize G ri chs[k] + R.length ≤ F.length := by
            rw [List.length_cons, List.length_append, hlen_w] at hfit'; omega
          have hR_eval := hev_r F hfitR fun j hj => by
            change j < R.length at hj
            have hs := hslice' (1 + body_w.length + j)
              (by rw [List.length_cons, List.length_append]; omega)
            have hs' : F[o' + 1 + subtreeFormulaSize G ri chs[k] + j]'(by omega) =
                (⟨3, 1 + body_w.length + R.length, o' + 1 + body_w.length, 0⟩ ::
                  (body_w ++ R))[1 + body_w.length + j]'(by
                    rw [List.length_cons, List.length_append]; omega) := by
              convert hs using 2; omega
            have hidx : 1 + body_w.length + j = (body_w.length + j) + 1 := by omega
            have hs'' : F[o' + 1 + subtreeFormulaSize G ri chs[k] + j]'(by omega) =
                (⟨3, 1 + body_w.length + R.length, o' + 1 + body_w.length, 0⟩ ::
                  (body_w ++ R))[(body_w.length + j) + 1]'(by
                    rw [List.length_cons, List.length_append]; omega) := by
              convert hs' using 2; omega
            simp only [List.getElem_cons_succ, List.getElem_append_right (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left] at hs''
            exact hs''
          rw [hL_eval, show o' + 1 + body_w.length = o' + 1 + subtreeFormulaSize G ri chs[k] by
            omega, hR_eval, hdrop, List.map_cons, List.prod_cons]
          simp only [hck, ↓reduceDIte, w]
      -- Instantiate `hsuf` at `k = 0`!
      obtain ⟨hlen0, hval0, hev0⟩ := hsuf 0 (List.length_pos_of_ne_nil hne) o
      simp only [List.drop_zero, hsum_chs] at hlen0 hval0 hev0
      refine ⟨hlen0, hval0, fun F hfit hslice => ?_⟩
      rw [hev0 F hfit hslice]
      classical
      rw [← List.prod_toFinset _ (cyclicChildrenList_nodup hT r v)]
      refine Finset.prod_bij
        (fun c hc => vertOfFirstIdx G ((mem_cyclicChildrenList_iff hT r v c).mp
          (List.mem_toFinset.mp hc)).1)
        (fun c hc => (mem_childrenFinsetOf_iff hT r v _).mpr
          ((mem_cyclicChildrenList_iff hT r v c).mp (List.mem_toFinset.mp hc)).2)
        (fun c₁ h₁ c₂ h₂ heq => by
          have h1 := ((mem_cyclicChildrenList_iff hT r v c₁).mp (List.mem_toFinset.mp h₁)).1
          have h2 := ((mem_cyclicChildrenList_iff hT r v c₂).mp (List.mem_toFinset.mp h₂)).1
          have := congrArg (firstVertOf G) heq
          rwa [firstVertOf_vertOfFirstIdx G h1, firstVertOf_vertOfFirstIdx G h2] at this)
        (fun u hu => ⟨firstVertOf G u, List.mem_toFinset.mpr
          ((mem_cyclicChildrenList_iff hT r v _).mpr ⟨graphIsFirstVert_firstVertOf G u, by
            simpa [vertOfFirstIdx_firstVertOf] using (mem_childrenFinsetOf_iff hT r v u).mp hu⟩),
          vertOfFirstIdx_firstVertOf G u⟩)
        (fun c hc => by
          have h1 := ((mem_cyclicChildrenList_iff hT r v c).mp (List.mem_toFinset.mp hc)).1
          simp [h1])
    -- Now prove part (2) using part (1)!
    refine ⟨hpart1, fun hvr off => ?_⟩
    set u := hT.treeParent r v
    set ui := firstVertOf G u
    have hch : hT.IsChild r u v := hT.isChild_treeParent hvr
    have hpar_v : treeParentIdx G ri vi = ui := treeParentIdx_spec hT r v hvr
    have hvi_ne_ri : vi ≠ ri := fun h => hvr (firstVertOf_injective G h)
    have hsc_v : treeSubtreeCardIdx G ri vi = m := (treeSubtreeCardIdx_spec hT r v).trans hm
    have ht0 : tourEmitAtEdge G cs ri a (ui, vi) off =
        emitVertexFormulaNodes G cs ri a vi off := by
      simp [tourEmitAtEdge_eq, hvi_ne_ri, hpar_v]
    by_cases hnil : chs = []
    · have hch_emp : hT.children r v = ∅ := by
        ext w
        simp only [Set.mem_empty_iff_false, iff_false, SimpleGraph.IsTree.mem_children_iff]
        intro hcw
        have hmem : firstVertOf G w ∈ chs := (mem_cyclicChildrenList_iff hT r v _).mpr
          ⟨graphIsFirstVert_firstVertOf G w, by simpa [vertOfFirstIdx_firstVertOf] using hcw⟩
        simp [hnil] at hmem
      have hm1 : m = 1 :=
        hm.symm.trans ((subtreeCard_eq_one_iff_children_empty hT r v).mpr hch_emp)
      have hfsize : subtreeFormulaSize G ri vi = 3 := by
        have := subtreeFormulaSize_recurrence hT r v; simpa [chs, hnil] using this
      have hemit : ((List.range (2 * m - 1)).flatMap fun t =>
          let st := eulerTourOffset G ri (ui, vi) off t
          tourEmitAtEdge G cs ri a st.1 st.2) = emitVertexFormulaNodes G cs ri a vi off := by
        rw [show 2 * m - 1 = 1 by omega, List.range_one, List.flatMap_singleton]; exact ht0
      have hpoly_leaf :
          (labelledTreePolyInt hT r (fun w => colorRankIdx G cs (firstVertOf G w)) v).eval (a : ℤ) =
          (a : ℤ) + (nthPrimeSmall (colorRankIdx G cs vi) : ℤ) := by
        rw [labelledTreePolyInt_leaf hT r _ hch_emp, nthPrimeSmall_eq]
        simp [vi]
      have hbody_leaf : (if vertexHasNextSibling G ri vi = true then
          ((List.range (2 * m - 1)).flatMap fun t =>
            let st := eulerTourOffset G ri (ui, vi) off t
            tourEmitAtEdge G cs ri a st.1 st.2).tail
        else (List.range (2 * m - 1)).flatMap fun t =>
            let st := eulerTourOffset G ri (ui, vi) off t
            tourEmitAtEdge G cs ri a st.1 st.2) =
          leafTreeFormula a (nthPrimeSmall (colorRankIdx G cs vi))
            (if vertexHasNextSibling G ri vi = true then off + 1 else off) := by
        rw [hemit]; rw [emitVertexFormulaNodes_eq]
        simp only [hsc_v, hm1, le_refl, ↓reduceIte, hpar_v, hfsize]
        by_cases hns : vertexHasNextSibling G ri vi = true <;> simp [hns]
      dsimp only
      refine ⟨fun hns => ?_, ?_, ?_, fun F hfit hslice => ?_⟩
      · change vertexHasNextSibling G ri vi = true at hns
        have hns' : vertexHasNextSibling G (firstVertOf G r) (firstVertOf G v) = true := hns
        rw [hemit]; rw [emitVertexFormulaNodes_eq]
        simp only [hsc_v, hm1, le_refl, ↓reduceIte, hpar_v, hns, hns', List.tail_cons]
        rfl
      · rw [hbody_leaf, hfsize]; rfl
      · rw [hbody_leaf]; exact isValidSubformulaAt_leafTreeFormula _ _ _
      · rw [hpoly_leaf]
        have hfit3 : (if vertexHasNextSibling G ri vi = true then off + 1 else off) + 3 ≤
            F.length := by
          change _ + _ ≤ F.length at hfit
          rw [hbody_leaf] at hfit
          simpa [leafTreeFormula_eq] using hfit
        refine evalSeg_leafTreeFormula hfit3 fun k hk => ?_
        have hs := hslice k (by rw [hbody_leaf]; simpa [leafTreeFormula_eq] using hk)
        change F[_ + k] = _ at hs
        have hget : ∀ {L₁ L₂ : List FormulaNode} (_ : L₁ = L₂) (k : ℕ)
            (hk₁ : k < L₁.length) (hk₂ : k < L₂.length), L₁[k]'hk₁ = L₂[k]'hk₂ := by
          rintro _ _ rfl _ _ _; rfl
        exact hs.trans (hget hbody_leaf k _ _)
    · have hm2 : 2 ≤ m := by
        cases hcs : chs with
        | nil => exact absurd hcs hnil
        | cons c _ =>
          have hcm : c ∈ cyclicChildrenList hT r v := by
            change c ∈ chs; rw [hcs]; exact List.mem_cons_self
          obtain ⟨hc, hch'⟩ := (mem_cyclicChildrenList_iff hT r v c).mp hcm
          have hlt := subtreeCard_lt_of_isChild hT r hch'
          have hpos := subtreeCard_pos hT r (vertOfFirstIdx G hc)
          omega
      have hsc_not1 : ¬treeSubtreeCardIdx G ri vi ≤ 1 := by omega
      have hchs_eq : cyclicNeighborsList G ui vi = chs ++ [ui] := by
        have hadj_vu : graphAdjIdx G vi ui = true :=
          (graphAdjIdx_firstVertOf G v u).mpr hch.adj.symm
        obtain ⟨cs₀, hcs₀_eq, hcs₀_mem⟩ :=
          cyclicNeighborsList_last_of_adj (graphIsFirstVert_firstVertOf G u) hadj_vu
        have hcs₀_eq' : chs = cs₀ := by
          dsimp only [chs, cyclicChildrenList]
          simp only [hvr, ↓reduceIte]
          rw [hcs₀_eq, List.filter_append, List.filter_cons,
            decide_eq_false (not_not.mpr rfl)]
          simp only [Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil]
          rw [List.filter_eq_self]
          intro c hc; exact decide_eq_true ((hcs₀_mem c).mp hc).2.2
        rwa [hcs₀_eq']
      set c₀ := chs[0]'(List.length_pos_of_ne_nil hnil)
      have he1 : eulerStep G (ui, vi) = (vi, c₀) := by
        have hcons : chs = c₀ :: chs.tail := by
          rw [show c₀ = chs.head hnil from (List.head_eq_getElem_zero hnil).symm]
          exact (List.cons_head_tail hnil).symm
        rw [hcons, List.cons_append] at hchs_eq
        rw [eulerStep_eq]; rw [graphNextCyclicNeighbor_eq_head hchs_eq]
      have hsplit := flatMap_eulerTour_add G cs ri a (ui, vi) off 1 (2 * (m - 1))
      have h2m : 2 * m - 1 = 1 + 2 * (m - 1) := by omega
      have hbodyOff_eq : (if vertexHasNextSibling G ri vi = true then off + 1 else off) +
          (2 * m + 6) = off + (emitVertexFormulaNodes G cs ri a vi off).length := by
        rw [length_emitVertexFormulaNodes]
        rw [vertexEmitCount_eq]
        rw [hsc_v]
        by_cases hns : vertexHasNextSibling G ri vi =
          true <;> simp [hns, show ¬m ≤ 1 by omega]; omega
      obtain ⟨hlenP, hvalP, hevP⟩ :=
        hpart1 hnil ((if vertexHasNextSibling G ri vi = true then off + 1 else off) + (2 * m + 6))
      set bOff := if vertexHasNextSibling G ri vi = true then off + 1 else off
      set P := (List.range (2 * (m - 1))).flatMap fun t =>
        let st := eulerTourOffset G ri (vi, c₀) (bOff + (2 * m + 6)) t
        tourEmitAtEdge G cs ri a st.1 st.2
      have hfsize : subtreeFormulaSize G ri vi = 2 * m + 6 + P.length := by
        have hrec := subtreeFormulaSize_recurrence hT r v
        change subtreeFormulaSize G ri vi =
          if chs = [] then 3
          else 2 * subtreeCard hT r v + 6 + (chs.map (subtreeFormulaSize G ri)).sum +
            (chs.length - 1) at hrec
        simp only [hnil, ↓reduceIte, hm] at hrec
        omega
      have hemit_split : ((List.range (2 * m - 1)).flatMap fun t =>
          let st := eulerTourOffset G ri (ui, vi) off t
          tourEmitAtEdge G cs ri a st.1 st.2) =
          emitVertexFormulaNodes G cs ri a vi off ++ P := by
        rw [h2m, hsplit]
        dsimp only
        rw [List.range_one, List.flatMap_singleton, eulerTourOffset_zero, ht0,
          Function.iterate_one, he1, ← hbodyOff_eq]
      have hpoly_int :
          (labelledTreePolyInt hT r (fun w => colorRankIdx G cs (firstVertOf G w)) v).eval (a : ℤ) =
          (a : ℤ) ^ m + (nthPrimeSmall (colorRankIdx G cs vi) : ℤ) * (a : ℤ) *
            (∏ w ∈ childrenFinsetOf hT r v,
              (labelledTreePolyInt hT r (fun z => colorRankIdx G cs (firstVertOf G z)) w).eval
                (a : ℤ)) +
            (nthPrimeSmall (colorRankIdx G cs vi) : ℤ) := by
        have hch_ne : (hT.children r v).Nonempty := by
          obtain ⟨hc₀, hch₀⟩ := (mem_cyclicChildrenList_iff hT r v c₀).mp (List.getElem_mem _)
          exact ⟨vertOfFirstIdx G hc₀, hch₀⟩
        rw [labelledTreePolyInt_internal hT r _ hch_ne, hm, nthPrimeSmall_eq]
        simp [eval_prod, vi]
      have hbody_eq : (if vertexHasNextSibling G ri vi = true then
          ((List.range (2 * m - 1)).flatMap fun t =>
            let st := eulerTourOffset G ri (ui, vi) off t
            tourEmitAtEdge G cs ri a st.1 st.2).tail
        else (List.range (2 * m - 1)).flatMap fun t =>
            let st := eulerTourOffset G ri (ui, vi) off t
            tourEmitAtEdge G cs ri a st.1 st.2) =
          internalPrefixFormula a (nthPrimeSmall (colorRankIdx G cs vi)) m
            (2 * m + 6 + P.length) bOff ++ P := by
        rw [hemit_split]
        rw [emitVertexFormulaNodes_eq]
        simp only [hsc_v, show ¬m ≤ 1 by omega, ↓reduceIte, hfsize]
        by_cases hns : vertexHasNextSibling G ri vi = true <;>
          simp [hns, bOff, List.cons_append]
      dsimp only
      refine ⟨fun hns => ?_, ?_, ?_, fun F hfit hslice => ?_⟩
      · change vertexHasNextSibling G ri vi = true at hns
        have hns' : vertexHasNextSibling G (firstVertOf G r) (firstVertOf G v) = true := hns
        rw [hemit_split]; rw [emitVertexFormulaNodes_eq]
        simp only [hsc_v, show ¬m ≤ 1 by omega, ↓reduceIte, hpar_v, hns, hns', List.cons_append,
          List.tail_cons]
        rfl
      · rw [hbody_eq, List.length_append, length_internalPrefixFormula _ _ _ _ _ hm2, hfsize]
      · rw [hbody_eq]
        exact isValidSubformulaAt_internalPrefix_append hm2 (by simpa [Nat.add_assoc] using hvalP)
      · have hfit' : bOff + (internalPrefixFormula a (nthPrimeSmall (colorRankIdx G cs vi)) m
            (2 * m + 6 + P.length) bOff ++ P).length ≤ F.length := by
          change _ + _ ≤ F.length at hfit; rwa [← hbody_eq]
        have hslice' : ∀ k (hk : k < (internalPrefixFormula a
            (nthPrimeSmall (colorRankIdx G cs vi)) m (2 * m + 6 + P.length) bOff ++ P).length),
            F[bOff + k]'(by omega) = (internalPrefixFormula a
              (nthPrimeSmall (colorRankIdx G cs vi)) m (2 * m + 6 + P.length) bOff ++ P)[k] :=
          fun k hk => by
            have hs := hslice k (by rwa [hbody_eq])
            change F[bOff + k] = _ at hs
            have hget : ∀ {L₁ L₂ : List FormulaNode} (_ : L₁ = L₂) (k : ℕ)
                (hk₁ : k < L₁.length) (hk₂ : k < L₂.length), L₁[k]'hk₁ = L₂[k]'hk₂ := by
              rintro _ _ rfl _ _ _; rfl
            exact hs.trans (hget hbody_eq k _ _)
        rw [show (if vertexHasNextSibling G ri vi = true then off + 1 else off) = bOff from rfl,
          evalSeg_internalPrefix_append hm2 hvalP.1 hfit' hslice', hpoly_int]
        congr 2; congr 1
        have hplen := length_internalPrefixFormula a (nthPrimeSmall (colorRankIdx G cs vi)) m
          (2 * m + 6 + P.length) bOff hm2
        have hfitP : bOff + (2 * m + 6) + P.length ≤ F.length := by
          rw [List.length_append, hplen] at hfit'; omega
        refine hevP F hfitP fun j hj => ?_
        change j < P.length at hj
        have hs := hslice' (2 * m + 6 + j) (by rw [List.length_append, hplen]; omega)
        have hs2 : F[bOff + (2 * m + 6) + j]'(by omega) =
            (internalPrefixFormula a (nthPrimeSmall (colorRankIdx G cs vi)) m
              (2 * m + 6 + P.length) bOff ++ P)[2 * m + 6 + j]'(by
                rw [List.length_append, hplen]; omega) := by
          convert hs using 2; omega
        rw [hs2, List.getElem_append_right (by omega)]
        congr 1; omega

/-- Joint validity and evaluation theorem for `treePolyFormula` at the root `r`. -/
private theorem treePolyFormula_valid_and_eval {G : Graph} (cs : List ℕ) (hT : G.induced.IsTree)
    (r : {x // x ∈ G.vertices}) (a : ℕ) :
    IsValidPreorderFormula (treePolyFormula G cs (firstVertOf G r) a) ∧
    evalFormula (R := ℤ) (treePolyFormula G cs (firstVertOf G r) a) =
      (labelledTreePolyInt hT r (fun w => colorRankIdx G cs (firstVertOf G w)) r).eval (a : ℤ) := by
  set ri := firstVertOf G r
  set m := subtreeCard hT r r
  have hsc_r : treeSubtreeCardIdx G ri ri = m := treeSubtreeCardIdx_spec hT r r
  have hm_pos : 0 < m := subtreeCard_pos hT r r
  have hm_le : m ≤ G.vertices.length := subtreeCard_le_length hT r r
  set chs := cyclicChildrenList hT r r
  have hnotmem : ri ∉ cyclicNeighborsList G ri ri := by
    rw [mem_cyclicNeighborsList_iff]
    rintro ⟨_, hadj⟩
    exact G.induced.loopless.irrefl r ((graphAdjIdx_firstVertOf G r r).mp hadj)
  have hchs_eq : chs = cyclicNeighborsList G ri ri := by
    dsimp only [chs, cyclicChildrenList]
    simp only [↓reduceIte]
    rw [List.filter_eq_self]
    intro c hc; exact decide_eq_true (fun h => hnotmem (by subst h; exact hc))
  by_cases hm1 : m = 1
  · have hform : treePolyFormula G cs ri a =
        leafTreeFormula a (nthPrimeSmall (colorRankIdx G cs ri)) 0 := by
      rw [treePolyFormula_eq]
      rw [show 2 * G.vertices.length + 1 = 1 + 2 * G.vertices.length by omega]
      have hrange : List.range (1 + 2 * G.vertices.length) =
          0 :: (List.range (2 * G.vertices.length)).map (· + 1) := by
        rw [Nat.add_comm 1, List.range_succ_eq_map]
      rw [hrange, List.flatMap_cons]
      have hzero : treePolyFormulaStep G cs ri a 0 =
          leafTreeFormula a (nthPrimeSmall (colorRankIdx G cs ri)) 0 := by
        simp [treePolyFormulaStep_eq, hsc_r, hm1]
      have hrest : ((List.range (2 * G.vertices.length)).map (· + 1)).flatMap
          (treePolyFormulaStep G cs ri a) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro t ht
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp ht
        simp [treePolyFormulaStep_eq, hsc_r, hm1]
      rw [hzero, hrest, List.append_nil]
    rw [hform]
    refine ⟨isValidPreorderFormula_of_subformulaAt_zero (isValidSubformulaAt_leafTreeFormula _ _ 0),
      ?_⟩
    have hch_emp : hT.children r r = ∅ := (subtreeCard_eq_one_iff_children_empty hT r r).mp hm1
    rw [evalFormula_eq,
      evalSeg_leafTreeFormula (a := a) (p := nthPrimeSmall (colorRankIdx G cs ri)) (o := 0)
        (by simp [leafTreeFormula_eq]) (fun k hk => by simp only [Nat.zero_add]; rfl),
      labelledTreePolyInt_leaf hT r _ hch_emp, nthPrimeSmall_eq]
    simp [ri]
  · have hm2 : 2 ≤ m := by omega
    have hchs_ne : chs ≠ [] := by
      intro hnil
      have hch_emp : hT.children r r = ∅ := by
        ext w
        simp only [Set.mem_empty_iff_false, iff_false, SimpleGraph.IsTree.mem_children_iff]
        intro hcw
        have hmem : firstVertOf G w ∈ chs := (mem_cyclicChildrenList_iff hT r r _).mpr
          ⟨graphIsFirstVert_firstVertOf G w, by simpa [vertOfFirstIdx_firstVertOf] using hcw⟩
        simp [hnil] at hmem
      exact hm1 ((subtreeCard_eq_one_iff_children_empty hT r r).mpr hch_emp)
    set c₀ := chs[0]'(List.length_pos_of_ne_nil hchs_ne)
    have hfirst_c₀ : graphNextCyclicNeighbor G ri ri = c₀ := by
      have hcons : chs = c₀ :: chs.tail := by
        rw [show c₀ = chs.head hchs_ne from (List.head_eq_getElem_zero hchs_ne).symm]
        exact (List.cons_head_tail hchs_ne).symm
      rw [hcons] at hchs_eq
      exact graphNextCyclicNeighbor_eq_head hchs_eq.symm
    obtain ⟨hlenP, hvalP, hevP⟩ :=
      (eulerTour_joint_formula_spec cs hT r a m r rfl).1 hchs_ne (2 * m + 6)
    set P := (List.range (2 * (m - 1))).flatMap fun t =>
      let st := eulerTourOffset G ri (ri, c₀) (2 * m + 6) t
      tourEmitAtEdge G cs ri a st.1 st.2
    have hfsize : subtreeFormulaSize G ri ri = 2 * m + 6 + P.length := by
      have hrec := subtreeFormulaSize_recurrence hT r r
      change subtreeFormulaSize G ri ri =
        if chs = [] then 3
        else 2 * m + 6 + (chs.map (subtreeFormulaSize G ri)).sum + (chs.length - 1) at hrec
      simp only [hchs_ne, ↓reduceIte] at hrec
      change P.length = (chs.map (subtreeFormulaSize G ri)).sum + (chs.length - 1) at hlenP
      omega
    have hform : treePolyFormula G cs ri a =
        internalPrefixFormula a (nthPrimeSmall (colorRankIdx G cs ri)) m
          (2 * m + 6 + P.length) 0 ++ P := by
      rw [treePolyFormula_eq]
      have hsplit_len : 2 * G.vertices.length + 1 =
          1 + (2 * (m - 1) + (2 * G.vertices.length - 2 * (m - 1))) := by omega
      have hrange : List.range (2 * G.vertices.length + 1) =
          0 :: ((List.range (2 * (m - 1))).map (· + 1) ++
            (List.range (2 * G.vertices.length - 2 * (m - 1))).map (fun k => 2 * (m - 1) + 1 +
              k)) := by
        refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
        simp only [List.length_range] at hi1
        cases i with
        | zero => simp
        | succ i =>
          simp only [List.getElem_range, List.getElem_cons_succ]
          by_cases hlt : i < 2 * (m - 1)
          · rw [List.getElem_append_left (by simp; omega)]; simp
          · rw [List.getElem_append_right (by simp; omega)]; simp; omega
      rw [hrange, List.flatMap_cons, List.flatMap_append]
      have hstep0 : treePolyFormulaStep G cs ri a 0 =
          internalPrefixFormula a (nthPrimeSmall (colorRankIdx G cs ri)) m
            (2 * m + 6 + P.length) 0 := by
        rw [treePolyFormulaStep_eq]
        simp [hsc_r, show ¬m ≤ 1 by omega, hfsize]
      have hmid : ((List.range (2 * (m - 1))).map (· + 1)).flatMap
          (treePolyFormulaStep G cs ri a) = P := by
        rw [List.flatMap_map]
        refine List.flatMap_congr fun t ht => ?_
        have hlt : t < 2 * (m - 1) := List.mem_range.mp ht
        rw [treePolyFormulaStep_eq]
        simp [hsc_r, show ¬m ≤ 1 by omega, show t + 1 ≤ 2 * (m - 1) by omega,
          hfirst_c₀]
      have htail : ((List.range (2 * G.vertices.length - 2 * (m - 1))).map
          (fun k => 2 * (m - 1) + 1 + k)).flatMap (treePolyFormulaStep G cs ri a) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro t ht
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp ht
        rw [treePolyFormulaStep_eq]
        simp [hsc_r, show ¬m ≤ 1 by omega, show ¬(2 * (m - 1) + 1 + k ≤ 2 * (m - 1)) by omega]
      rw [hstep0, hmid, htail, List.append_nil]
    rw [hform]
    refine ⟨isValidPreorderFormula_of_subformulaAt_zero
      (isValidSubformulaAt_internalPrefix_append hm2 (by simpa using hvalP)), ?_⟩
    have hpoly_int :
        (labelledTreePolyInt hT r (fun w => colorRankIdx G cs (firstVertOf G w)) r).eval (a : ℤ) =
        (a : ℤ) ^ m + (nthPrimeSmall (colorRankIdx G cs ri) : ℤ) * (a : ℤ) *
          (∏ w ∈ childrenFinsetOf hT r r,
            (labelledTreePolyInt hT r (fun z => colorRankIdx G cs (firstVertOf G z)) w).eval
              (a : ℤ)) +
          (nthPrimeSmall (colorRankIdx G cs ri) : ℤ) := by
      have hch_ne : (hT.children r r).Nonempty := by
        obtain ⟨hc₀, hch₀⟩ := (mem_cyclicChildrenList_iff hT r r c₀).mp (List.getElem_mem _)
        exact ⟨vertOfFirstIdx G hc₀, hch₀⟩
      rw [labelledTreePolyInt_internal hT r _ hch_ne, nthPrimeSmall_eq]
      simp [eval_prod, m, ri]
    rw [evalFormula_eq,
      evalSeg_internalPrefix_append (a := a) (p := nthPrimeSmall (colorRankIdx G cs ri))
        (totalSize := 2 * m + 6 + P.length) (off := 0) hm2 hvalP.1 (by simp) (fun k hk => by simp),
      hpoly_int]
    congr 2; congr 1
    have hplen := length_internalPrefixFormula a (nthPrimeSmall (colorRankIdx G cs ri)) m
      (2 * m + 6 + P.length) 0 hm2
    rw [Nat.zero_add]
    refine hevP (internalPrefixFormula a (nthPrimeSmall (colorRankIdx G cs ri)) m
        (2 * m + 6 + P.length) 0 ++ P) (by rw [List.length_append, hplen]) fun j hj => ?_
    rw [List.getElem_append_right (by omega)]
    congr 1; omega

/-- **Preorder validity of `treePolyFormula`** on any finite tree `(G, cs, r)`. -/
theorem isValidPreorderFormula_treePolyFormula {G : Graph} (cs : List ℕ) (hT : G.induced.IsTree)
    (r : {x // x ∈ G.vertices}) (a : ℕ) :
    IsValidPreorderFormula (treePolyFormula G cs (firstVertOf G r) a) :=
  (treePolyFormula_valid_and_eval cs hT r a).1

/-- **Exact integer evaluation of `treePolyFormula`** on any finite tree `(G, cs, r)`:
`evalFormula (R := ℤ) (treePolyFormula G cs (firstVertOf G r) a)` equals the Eisenstein
polynomial `labelledTreePolyInt` evaluated at `a` with compressed color ranks. -/
theorem evalFormula_treePolyFormula {G : Graph} (cs : List ℕ) (hT : G.induced.IsTree)
    (r : {x // x ∈ G.vertices}) (a : ℕ) :
    evalFormula (R := ℤ) (treePolyFormula G cs (firstVertOf G r) a) =
      (labelledTreePolyInt hT r (fun w => colorRankIdx G cs (firstVertOf G w)) r).eval (a : ℤ) :=
  (treePolyFormula_valid_and_eval cs hT r a).2

end Papers.arxiv_2408_10338
