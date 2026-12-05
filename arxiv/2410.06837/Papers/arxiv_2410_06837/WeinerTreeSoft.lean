module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Inenaga, "Faster and Simpler
   Online Computation of String Net Frequency", arXiv:2410.06837,
   https://arxiv.org/abs/2410.06837. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06837.WeinerFinalize

import Mathlib.Tactic.Linarith

/-!
# Weiner Online Suffix-Tree Update: Soft Weiner-Link Splitting Case

This module implements and verifies Case 3 of Weiner's online suffix-tree transition
(`main.tex`, Section 3.3): when `v = lowestWeinerAncestor S a` has a soft Weiner link
`W_link_a(v) = ax` (`ax ≠ a :: v`), the edge `(parentNode S ax, ax)` is split by inserting the
new internal branching node `a :: v`, redirecting soft `a`-Weiner links along `pathVtoZ`, copying
post-update Weiner links from `ax` to `a :: v` (marked soft), and attaching the new leaf `a :: S`.

## Main definitions

* `prependTreeSoft`: executable, cost-instrumented soft Weiner-link split update.

## Main results

* `prependTreeSoft_spec`: exact `PreNFState` preservation and comparison + link-copy cost bound.
-/

public section

namespace Papers.arxiv_2410_06837

open Cslib.DataStructure

variable {α : Type} [LinearOrder α]

/-- Suffix-tree update for Case 3 (soft Weiner link `W_link_a(v) = ax`). -/
def prependTreeSoft (st : WeinerNFState α) (a : α) (pathToV pathVtoZ : List ℕ)
    (vId axId p_axId : ℕ) : WeinerNFState α × ℕ :=
  let n := st.revText.size
  let currLeafId := st.currLeaf
  let avId := st.nodes.size
  let newLeafId := st.nodes.size + 1
  let (nodes1, cW1) := applyWLinks st.nodes a newLeafId currLeafId pathToV
  let (nodes2, cW2) := applyWLinks nodes1 a avId vId pathVtoZ
  if hvId : vId < st.nodes.size then
    if haxId : axId < st.nodes.size then
      if hpax0 : p_axId < st.nodes.size then
        if hpax : p_axId < nodes2.size then
          if hax2 : axId < nodes2.size then
            let vDepth := (st.nodes[vId]'hvId).depth
            let axNd := st.nodes[axId]'haxId
            let p_axDepth := (st.nodes[p_axId]'hpax0).depth
            if hbounds : p_axDepth < axNd.suffixLen ∧ vDepth + 1 < axNd.suffixLen ∧
                axNd.suffixLen ≤ n ∧ vDepth < n then
              let e_pax := st.revText[axNd.suffixLen - 1 - p_axDepth]'(by omega)
              let c_ax := st.revText[axNd.suffixLen - 1 - (vDepth + 1)]'(by omega)
              let b_v := st.revText[n - 1 - vDepth]'(by omega)
              let axWLinks := (nodes2[axId]'hax2).wlinks
              let avWLinks := axWLinks.map fun p => (p.1, false)
              let cCopy := axWLinks.size + 1
              let paxNd := nodes2[p_axId]'hpax
              let iqPax := BTree.insertQ 2 e_pax avId paxNd.children
              let cPax := iqPax.countQueries BTree.orderOracle + 1
              let nodes3 := nodes2.set p_axId
                { paxNd with children := iqPax.eval BTree.orderOracle } hpax
              let hax3 : axId < nodes3.size := by rw [Array.size_set]; exact hax2
              let nodes4 := nodes3.set axId { nodes3[axId]'hax3 with parent := some avId } hax3
              let iqAv1 := BTree.insertQ 2 c_ax axId (.leaf : BTree α ℕ)
              let cAv1 := iqAv1.countQueries BTree.orderOracle + 1
              let iqAv2 := BTree.insertQ 2 b_v newLeafId (iqAv1.eval BTree.orderOracle)
              let cAv2 := iqAv2.countQueries BTree.orderOracle + 1
              let avNode : STNode α :=
                { parent := some p_axId
                  depth := vDepth + 1
                  suffixLen := axNd.suffixLen
                  isLeaf := false
                  children := iqAv2.eval BTree.orderOracle
                  wlinks := avWLinks
                  slink := some vId
                  nf := 0
                  activeSlot := none }
              let newLeaf : STNode α :=
                { parent := some avId
                  depth := n + 1
                  suffixLen := n + 1
                  isLeaf := true
                  children := .leaf
                  wlinks := .leaf
                  slink := some currLeafId
                  nf := 0
                  activeSlot := none }
              ({ revText := st.revText.push a
                 nodes := (nodes4.push avNode).push newLeaf
                 currLeaf := newLeafId
                 active := st.active },
                cW1 + cW2 + cCopy + cPax + cAv1 + cAv2)
            else (st, cW1 + cW2)
          else (st, cW1 + cW2)
        else (st, cW1 + cW2)
      else (st, cW1 + cW2)
    else (st, cW1 + cW2)
  else (st, cW1 + cW2)

/-! ### Factored helper specifications for opaque post-update node arrays -/

private theorem soft_wl2_spec {sentinel a : α} {S : List α} {st : WeinerNFState α}
    {pathToV pathVtoZ : List ℕ} {vId : ℕ} {wl2Nodes nodes5 : Array (STNode α)}
    (hv : ValidState sentinel st S) (ha : a ≠ sentinel)
    (hvId : vId < st.nodes.size)
    (hvEq : lowestWeinerAncestor S a = some (nodeStr st.revText (st.nodes[vId]'hvId)))
    (hnotNode_av : ¬ IsSuffixTreeNode S (a :: nodeStr st.revText (st.nodes[vId]'hvId)))
    (hpathIff : ∀ i (hi : i < st.nodes.size), i ∈ pathToV ↔
      nodeStr st.revText (st.nodes[i]'hi) ∈ climbedToV S a)
    (hzIff : ∀ i (hi : i < st.nodes.size), i ∈ pathVtoZ ↔
      nodeStr st.revText (st.nodes[i]'hi) ∈ climbedVtoZ S a)
    (hsz2 : wl2Nodes.size = st.nodes.size)
    (hsz5 : nodes5.size = st.nodes.size + 2)
    (hwl2_eq : ∀ i (hi : i < st.nodes.size),
      (i ∈ pathVtoZ → (wl2Nodes[i]'(hsz2.symm ▸ hi)).wlinks =
        BTree.insert 2 a (st.nodes.size, decide (i = vId)) (st.nodes[i]'hi).wlinks) ∧
      (i ∉ pathVtoZ → i ∈ pathToV → (wl2Nodes[i]'(hsz2.symm ▸ hi)).wlinks =
        BTree.insert 2 a (st.nodes.size + 1, decide (i = st.currLeaf)) (st.nodes[i]'hi).wlinks) ∧
      (i ∉ pathVtoZ → i ∉ pathToV → (wl2Nodes[i]'(hsz2.symm ▸ hi)).wlinks =
        (st.nodes[i]'hi).wlinks))
    (hold_str : ∀ i (hi : i < st.nodes.size) (hi5 : i < nodes5.size),
      nodeStr (st.revText.push a) (nodes5[i]'hi5) = nodeStr st.revText (st.nodes[i]'hi))
    (hav_str : ∀ h : st.nodes.size < nodes5.size,
      nodeStr (st.revText.push a) (nodes5[st.nodes.size]'h) =
        a :: nodeStr st.revText (st.nodes[vId]'hvId))
    (hnew_str : ∀ h : st.nodes.size + 1 < nodes5.size,
      nodeStr (st.revText.push a) (nodes5[st.nodes.size + 1]'h) = a :: S) :
    ∀ i (hi : i < st.nodes.size) (c : α) (j : ℕ) (isHard : Bool),
      BTree.lookup c (wl2Nodes[i]'(hsz2.symm ▸ hi)).wlinks = some (j, isHard) ↔
        ∃ hj : j < nodes5.size,
          weinerLink (a :: S) c (nodeStr st.revText (st.nodes[i]'hi)) =
            some (nodeStr (st.revText.push a) (nodes5[j]'hj)) ∧
          (isHard = true ↔
            IsHardWeinerLink (a :: S) c (nodeStr st.revText (st.nodes[i]'hi))
              (nodeStr (st.revText.push a) (nodes5[j]'hj))) := by
  have hS := hv.sentinel_ok
  obtain ⟨hvPre, hvOcc, hvMax⟩ := (lowestWeinerAncestor_eq_some_iff hS ha).mp hvEq
  have hvLtS : (nodeStr st.revText (st.nodes[vId]'hvId)).length < S.length := by
    obtain ⟨k, _, hpre⟩ := occ_pos_iff.mp hvOcc
    have h := hpre.length_le; rw [List.length_cons, List.length_drop] at h; omega
  intro i hi c j isHard
  obtain ⟨hZ, hV, hO⟩ := hwl2_eq i hi
  by_cases hmemZ : i ∈ pathVtoZ
  · rw [hZ hmemZ, BTree.lookup_insert (hv.wlinks_wf i hi)]
    obtain ⟨_, hiPre, hiDef, hiAll⟩ := mem_climbedVtoZ_iff.mp ((hzIff i hi).mp hmemZ)
    have hiV : nodeStr st.revText (st.nodes[i]'hi) <+:
        nodeStr st.revText (st.nodes[vId]'hvId) :=
      hvMax _ hiPre (weinerLink_isSome_iff.mp hiDef).2
    have hbelowZ : ∀ z, lowestHardWeinerAncestor S a = some z →
        z.length < (nodeStr st.revText (st.nodes[i]'hi)).length := by
      intro z hz; rw [hz] at hiAll; simpa using hiAll
    by_cases hca : c = a
    · subst c
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq]
      rw [weinerLink_cons_redirect hS ha hvEq (hv.isNode i hi) hiV hbelowZ]
      constructor
      · rintro ⟨rfl, hhardEq⟩
        refine ⟨by omega, by rw [hav_str (by omega)], ?_⟩
        rw [hav_str (by omega), isHardWeinerLink_eq_iff,
          weinerLink_cons_redirect hS ha hvEq (hv.isNode i hi) hiV hbelowZ, ← hhardEq,
          decide_eq_true_eq]
        simp only [true_and, List.cons.injEq, true_and]
        exact ⟨fun h => by subst h; rfl, fun h => hv.node_inj i hi vId hvId h.symm⟩
      · rintro ⟨hj, hEq, hhardIff⟩
        have hjEq : j = st.nodes.size := by
          by_cases hjLt : j < st.nodes.size
          · exfalso; rw [hold_str j hjLt hj] at hEq
            exact hnotNode_av ((Option.some.inj hEq) ▸ hv.isNode j hjLt)
          · by_cases hjAv : j = st.nodes.size
            · exact hjAv
            · exfalso
              have : j = st.nodes.size + 1 := by omega
              subst this; rw [hnew_str hj] at hEq
              have hlen := congrArg List.length (Option.some.inj hEq)
              simp only [List.length_cons] at hlen; omega
        subst hjEq
        rw [hav_str hj, isHardWeinerLink_eq_iff,
          weinerLink_cons_redirect hS ha hvEq (hv.isNode i hi) hiV hbelowZ] at hhardIff
        refine ⟨rfl, ?_⟩
        rw [Bool.eq_iff_iff, decide_eq_true_eq, hhardIff]
        simp only [true_and, List.cons.injEq, true_and]
        exact ⟨fun h => by subst h; rfl, fun h => hv.node_inj i hi vId hvId h.symm⟩
    · simp only [hca, ↓reduceIte, hv.wlinks_spec i hi c j isHard,
        weinerLink_cons_of_ne hS ha (hv.isNode i hi) hca]
      constructor
      · rintro ⟨hj, hwlEq, hhardIff⟩
        refine ⟨by omega, by rw [hold_str j hj (by omega)]; exact hwlEq, ?_⟩
        rw [hold_str j hj (by omega), isHardWeinerLink_eq_iff,
          weinerLink_cons_of_ne hS ha (hv.isNode i hi) hca]
        rwa [isHardWeinerLink_eq_iff] at hhardIff
      · rintro ⟨hj, hwlEq, hhardIff⟩
        have hjLt : j < st.nodes.size := by
          have hyS := (weinerLink_eq_some_iff.mp hwlEq).2.1
          by_contra hge
          by_cases hjAv : j = st.nodes.size
          · subst hjAv; rw [hav_str hj] at hyS; exact hnotNode_av hyS
          · have : j = st.nodes.size + 1 := by omega
            subst this; rw [hnew_str hj] at hyS
            have := (isInfix_of_isSuffixTreeNode hyS).length_le; simp at this
        rw [hold_str j hjLt hj] at hwlEq hhardIff
        rw [isHardWeinerLink_eq_iff, weinerLink_cons_of_ne hS ha (hv.isNode i hi) hca] at hhardIff
        exact ⟨hjLt, hwlEq, by rwa [isHardWeinerLink_eq_iff]⟩
  · by_cases hmemV : i ∈ pathToV
    · rw [hV hmemZ hmemV, BTree.lookup_insert (hv.wlinks_wf i hi)]
      obtain ⟨_, hiPre, hiNone⟩ := mem_climbedToV_iff.mp ((hpathIff i hi).mp hmemV)
      by_cases hca : c = a
      · subst c
        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq]
        rw [weinerLink_cons_of_none hS ha (hv.isNode i hi) hiPre hiNone]
        constructor
        · rintro ⟨rfl, hhardEq⟩
          refine ⟨by omega, by rw [hnew_str (by omega)], ?_⟩
          rw [hnew_str (by omega), isHardWeinerLink_eq_iff,
            weinerLink_cons_of_none hS ha (hv.isNode i hi) hiPre hiNone, ← hhardEq,
            decide_eq_true_eq]
          simp only [true_and, List.cons.injEq, true_and]
          exact ⟨fun h => by subst h; exact hv.currLeaf_str.symm,
            fun h => hv.node_inj i hi st.currLeaf hv.currLeaf_lt
              (h.symm.trans hv.currLeaf_str.symm)⟩
        · rintro ⟨hj, hEq, hhardIff⟩
          have hjEq : j = st.nodes.size + 1 := by
            by_contra hne
            by_cases hjLt : j < st.nodes.size
            · rw [hold_str j hjLt hj] at hEq
              have h1 := (isInfix_of_isSuffixTreeNode (hv.isNode j hjLt)).length_le
              rw [← Option.some.inj hEq] at h1; simp at h1
            · have : j = st.nodes.size := by omega
              subst this; rw [hav_str hj] at hEq
              have hlen := congrArg List.length (Option.some.inj hEq)
              simp only [List.length_cons] at hlen; omega
          subst hjEq
          rw [hnew_str hj, isHardWeinerLink_eq_iff,
            weinerLink_cons_of_none hS ha (hv.isNode i hi) hiPre hiNone] at hhardIff
          refine ⟨rfl, ?_⟩
          rw [Bool.eq_iff_iff, decide_eq_true_eq, hhardIff]
          simp only [true_and, List.cons.injEq, true_and]
          exact ⟨fun h => by subst h; exact hv.currLeaf_str.symm,
            fun h => hv.node_inj i hi st.currLeaf hv.currLeaf_lt
              (h.symm.trans hv.currLeaf_str.symm)⟩
      · simp only [hca, ↓reduceIte, hv.wlinks_spec i hi c j isHard,
          weinerLink_cons_of_ne hS ha (hv.isNode i hi) hca]
        constructor
        · rintro ⟨hj, hwlEq, hhardIff⟩
          refine ⟨by omega, by rw [hold_str j hj (by omega)]; exact hwlEq, ?_⟩
          rw [hold_str j hj (by omega), isHardWeinerLink_eq_iff,
            weinerLink_cons_of_ne hS ha (hv.isNode i hi) hca]
          rwa [isHardWeinerLink_eq_iff] at hhardIff
        · rintro ⟨hj, hwlEq, hhardIff⟩
          have hjLt : j < st.nodes.size := by
            have hyS := (weinerLink_eq_some_iff.mp hwlEq).2.1
            by_contra hge
            by_cases hjAv : j = st.nodes.size
            · subst hjAv; rw [hav_str hj] at hyS; exact hnotNode_av hyS
            · have : j = st.nodes.size + 1 := by omega
              subst this; rw [hnew_str hj] at hyS
              have := (isInfix_of_isSuffixTreeNode hyS).length_le; simp at this
          rw [hold_str j hjLt hj] at hwlEq hhardIff
          rw [isHardWeinerLink_eq_iff, weinerLink_cons_of_ne hS ha (hv.isNode i hi) hca] at hhardIff
          exact ⟨hjLt, hwlEq, by rwa [isHardWeinerLink_eq_iff]⟩
    · rw [hO hmemZ hmemV, hv.wlinks_spec i hi c j isHard]
      have hwlSame : weinerLink (a :: S) c (nodeStr st.revText (st.nodes[i]'hi)) =
          weinerLink S c (nodeStr st.revText (st.nodes[i]'hi)) := by
        by_cases hca : c = a
        · subst c
          by_cases hpre : nodeStr st.revText (st.nodes[i]'hi) <+: S
          · have hneNone : weinerLink S a (nodeStr st.revText (st.nodes[i]'hi)) ≠ none := by
              intro h0; exact hmemV ((hpathIff i hi).mpr
                (mem_climbedToV_iff.mpr ⟨hv.isNode i hi, hpre, h0⟩))
            obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hneNone
            have hiDef : (weinerLink S a (nodeStr st.revText (st.nodes[i]'hi))).isSome := by
              rw [hy]; rfl
            cases hz : lowestHardWeinerAncestor S a with
            | none =>
              exfalso; apply hmemZ
              rw [hzIff i hi, mem_climbedVtoZ_iff, hz]
              exact ⟨hv.isNode i hi, hpre, hiDef, rfl⟩
            | some z =>
              obtain ⟨hzPre, _, hazNode, _⟩ := lowestHardWeinerAncestor_eq_some_iff.mp hz
              have hleZ : (nodeStr st.revText (st.nodes[i]'hi)).length ≤ z.length := by
                by_contra hgt
                apply hmemZ
                rw [hzIff i hi, mem_climbedVtoZ_iff, hz]
                exact ⟨hv.isNode i hi, hpre, hiDef, by simp; omega⟩
              have hiZ : nodeStr st.revText (st.nodes[i]'hi) <+: z := by
                have h1' := List.prefix_iff_eq_take.mp hpre
                have h2' := List.prefix_iff_eq_take.mp hzPre
                rw [List.prefix_iff_eq_take, h2', List.take_take, Nat.min_eq_left hleZ]
                exact h1'
              rw [hy]
              exact weinerLink_cons_of_le_hard hS ha hy hazNode hiZ hzPre
          · exact weinerLink_cons_of_not_prefix hS ha (hv.isNode i hi) hpre
        · exact weinerLink_cons_of_ne hS ha (hv.isNode i hi) hca
      rw [hwlSame]
      constructor
      · rintro ⟨hj, hwlEq, hhardIff⟩
        refine ⟨by omega, by rw [hold_str j hj (by omega)]; exact hwlEq, ?_⟩
        rw [hold_str j hj (by omega), isHardWeinerLink_eq_iff, hwlSame]
        rwa [isHardWeinerLink_eq_iff] at hhardIff
      · rintro ⟨hj, hwlEq, hhardIff⟩
        have hjLt : j < st.nodes.size := by
          have hyS := (weinerLink_eq_some_iff.mp hwlEq).2.1
          by_contra hge
          by_cases hjAv : j = st.nodes.size
          · subst hjAv; rw [hav_str hj] at hyS; exact hnotNode_av hyS
          · have : j = st.nodes.size + 1 := by omega
            subst this; rw [hnew_str hj] at hyS
            have := (isInfix_of_isSuffixTreeNode hyS).length_le; simp at this
        rw [hold_str j hjLt hj] at hwlEq hhardIff
        rw [isHardWeinerLink_eq_iff, hwlSame] at hhardIff
        exact ⟨hjLt, hwlEq, by rwa [isHardWeinerLink_eq_iff]⟩

private theorem soft_children_spec {sentinel a e_pax c_ax b_v : α} {S : List α}
    {st : WeinerNFState α} {vId axId p_axId : ℕ} {nodes5 : Array (STNode α)}
    (hv : ValidState sentinel st S) (ha : a ≠ sentinel)
    (hvId : vId < st.nodes.size) (haxId : axId < st.nodes.size) (hpaxId : p_axId < st.nodes.size)
    (hvEq : lowestWeinerAncestor S a = some (nodeStr st.revText (st.nodes[vId]'hvId)))
    (hsoft : IsSoftWeinerLink S a (nodeStr st.revText (st.nodes[vId]'hvId))
      (nodeStr st.revText (st.nodes[axId]'haxId)))
    (hpaxPar : parentNode S (nodeStr st.revText (st.nodes[axId]'haxId)) =
      some (nodeStr st.revText (st.nodes[p_axId]'hpaxId)))
    (hnodes_iff : ∀ x, IsSuffixTreeNode (a :: S) x ↔
      IsSuffixTreeNode S x ∨ x = a :: S ∨ x = a :: nodeStr st.revText (st.nodes[vId]'hvId))
    (he_pax_pre : nodeStr st.revText (st.nodes[p_axId]'hpaxId) ++ [e_pax] <+:
      nodeStr st.revText (st.nodes[axId]'haxId))
    (hpax_epax_av : nodeStr st.revText (st.nodes[p_axId]'hpaxId) ++ [e_pax] <+:
      a :: nodeStr st.revText (st.nodes[vId]'hvId))
    (hc_ax_pre : (a :: nodeStr st.revText (st.nodes[vId]'hvId)) ++ [c_ax] <+:
      nodeStr st.revText (st.nodes[axId]'haxId))
    (hb_v_pre : nodeStr st.revText (st.nodes[vId]'hvId) ++ [b_v] <+: S)
    (hc_ne_b : c_ax ≠ b_v)
    (hsz5 : nodes5.size = st.nodes.size + 2)
    (hold_ch : ∀ i (hi : i < st.nodes.size) (hi5 : i < nodes5.size),
      (nodes5[i]'hi5).children =
        if i = p_axId then BTree.insert 2 e_pax st.nodes.size (st.nodes[p_axId]'hpaxId).children
        else (st.nodes[i]'hi).children)
    (hav_ch : ∀ h : st.nodes.size < nodes5.size,
      (nodes5[st.nodes.size]'h).children =
        BTree.insert 2 b_v (st.nodes.size + 1) (BTree.insert 2 c_ax axId .leaf))
    (hnew_ch : ∀ h : st.nodes.size + 1 < nodes5.size,
      (nodes5[st.nodes.size + 1]'h).children = .leaf)
    (hold_str : ∀ i (hi : i < st.nodes.size) (hi5 : i < nodes5.size),
      nodeStr (st.revText.push a) (nodes5[i]'hi5) = nodeStr st.revText (st.nodes[i]'hi))
    (hav_str : ∀ h : st.nodes.size < nodes5.size,
      nodeStr (st.revText.push a) (nodes5[st.nodes.size]'h) =
        a :: nodeStr st.revText (st.nodes[vId]'hvId))
    (hnew_str : ∀ h : st.nodes.size + 1 < nodes5.size,
      nodeStr (st.revText.push a) (nodes5[st.nodes.size + 1]'h) = a :: S) :
    ∀ i (hi : i < nodes5.size) (c : α) (j : ℕ),
      BTree.lookup c (nodes5[i]'hi).children = some j ↔
        ∃ hj : j < nodes5.size,
          outEdgeChar (a :: S) (nodeStr (st.revText.push a) (nodes5[i]'hi))
            (nodeStr (st.revText.push a) (nodes5[j]'hj)) c := by
  have hS := hv.sentinel_ok
  have hnotNode_av := not_isSuffixTreeNode_of_soft_weinerLink hsoft
  have haxNode := hv.isNode axId haxId
  have hpaxNode := hv.isNode p_axId hpaxId
  have hvLtS : (nodeStr st.revText (st.nodes[vId]'hvId)).length < S.length := by
    obtain ⟨_, hvOcc, _⟩ := (lowestWeinerAncestor_eq_some_iff hS ha).mp hvEq
    obtain ⟨k, _, hpre⟩ := occ_pos_iff.mp hvOcc
    have h := hpre.length_le; rw [List.length_cons, List.length_drop] at h; omega
  have havCh1WF : BTree.IsWF 2 (BTree.insert 2 c_ax axId (.leaf : BTree α ℕ)) :=
    btree_isWF_leaf.insert c_ax axId
  intro i hi c j
  by_cases hlt : i < st.nodes.size
  · rw [hold_ch i hlt hi, hold_str i hlt hi]
    split_ifs with hiPax
    · subst i
      rw [BTree.lookup_insert (hv.children_wf p_axId hpaxId)]
      by_cases hce : c = e_pax
      · subst c
        simp only [↓reduceIte, Option.some.injEq]
        constructor
        · rintro rfl
          refine ⟨by omega, ?_⟩
          rw [hav_str (by omega), outEdgeChar_iff, isEdge_iff_parentNode]
          exact ⟨⟨(hnodes_iff _).mpr (Or.inr (Or.inr rfl)),
            (parentNode_cons_new_internal_of_soft hS ha hvEq hsoft).trans hpaxPar⟩, hpax_epax_av⟩
        · rintro ⟨hj, hout⟩
          obtain ⟨hedge, hpre⟩ := outEdgeChar_iff.mp hout
          obtain ⟨_, hpar⟩ := isEdge_iff_parentNode.mp hedge
          by_cases hjLt : j < st.nodes.size
          · exfalso
            rw [hold_str j hjLt hj] at hpar hpre
            by_cases hjAx : j = axId
            · subst j
              rw [parentNode_cons_ax_of_soft hS ha hvEq hsoft] at hpar
              exact hnotNode_av ((Option.some.inj hpar) ▸ hpaxNode)
            · rw [parentNode_cons_other_of_soft hS ha hvEq hsoft (hv.isNode j hjLt)
                (fun h0 => by rw [h0] at hpre; simp at hpre)
                (fun hEq => hjAx (hv.node_inj j hjLt axId haxId hEq))] at hpar
              have hout1 : outEdgeChar S (nodeStr st.revText (st.nodes[p_axId]'hpaxId))
                  (nodeStr st.revText (st.nodes[j]'hjLt)) e_pax :=
                outEdgeChar_iff.mpr ⟨isEdge_iff_parentNode.mpr ⟨hv.isNode j hjLt, hpar⟩, hpre⟩
              have hout2 : outEdgeChar S (nodeStr st.revText (st.nodes[p_axId]'hpaxId))
                  (nodeStr st.revText (st.nodes[axId]'haxId)) e_pax :=
                outEdgeChar_iff.mpr ⟨isEdge_iff_parentNode.mpr ⟨haxNode, hpaxPar⟩, he_pax_pre⟩
              exact hjAx (hv.node_inj j hjLt axId haxId (eq_of_outEdgeChar hout1 hout2))
          · by_cases hjAv : j = st.nodes.size
            · exact hjAv.symm
            · exfalso
              have : j = st.nodes.size + 1 := by omega
              subst this; rw [hnew_str hj, parentNode_cons_new_leaf_of_some hS ha hvEq] at hpar
              exact hnotNode_av ((Option.some.inj hpar) ▸ hpaxNode)
      · simp only [hce, ↓reduceIte, hv.children_spec p_axId hpaxId c j]
        constructor
        · rintro ⟨hj, hout⟩
          have hjNeAx : j ≠ axId := by
            intro hEq; subst hEq
            obtain ⟨_, hpre1⟩ := outEdgeChar_iff.mp hout
            obtain ⟨t1, ht1⟩ := hpre1
            obtain ⟨t2, ht2⟩ := he_pax_pre
            have h := ht1.trans ht2.symm
            simp only [List.append_assoc, List.append_cancel_left_eq, List.singleton_append,
              List.cons.injEq] at h
            exact hce h.1
          refine ⟨by omega, ?_⟩
          rw [hold_str j hj (by omega), outEdgeChar_iff, isEdge_iff_parentNode]
          obtain ⟨hedge, hpre⟩ := outEdgeChar_iff.mp hout
          obtain ⟨hjN, hpar⟩ := isEdge_iff_parentNode.mp hedge
          have hjNe : nodeStr st.revText (st.nodes[j]'hj) ≠ [] := by
            intro h0; rw [h0] at hpre; simp at hpre
          exact ⟨⟨(hnodes_iff _).mpr (Or.inl hjN),
            (parentNode_cons_other_of_soft hS ha hvEq hsoft hjN hjNe
              (fun hEq => hjNeAx (hv.node_inj j hj axId haxId hEq))).trans hpar⟩, hpre⟩
        · rintro ⟨hj, hout⟩
          obtain ⟨hedge, hpre⟩ := outEdgeChar_iff.mp hout
          obtain ⟨_, hpar⟩ := isEdge_iff_parentNode.mp hedge
          by_cases hjLt : j < st.nodes.size
          · rw [hold_str j hjLt hj] at hpar hpre
            by_cases hjAx : j = axId
            · exfalso; subst j
              rw [parentNode_cons_ax_of_soft hS ha hvEq hsoft] at hpar
              exact hnotNode_av ((Option.some.inj hpar) ▸ hpaxNode)
            · refine ⟨hjLt, ?_⟩
              rw [parentNode_cons_other_of_soft hS ha hvEq hsoft (hv.isNode j hjLt)
                (fun h0 => by rw [h0] at hpre; simp at hpre)
                (fun hEq => hjAx (hv.node_inj j hjLt axId haxId hEq))] at hpar
              exact outEdgeChar_iff.mpr ⟨isEdge_iff_parentNode.mpr
                ⟨hv.isNode j hjLt, hpar⟩, hpre⟩
          · exfalso
            by_cases hjAv : j = st.nodes.size
            · subst hjAv; rw [hav_str hj] at hpre
              obtain ⟨t1, ht1⟩ := hpre
              obtain ⟨t2, ht2⟩ := hpax_epax_av
              have h := ht1.trans ht2.symm
              simp only [List.append_assoc, List.append_cancel_left_eq, List.singleton_append,
                List.cons.injEq] at h
              exact hce h.1
            · have : j = st.nodes.size + 1 := by omega
              subst this; rw [hnew_str hj, parentNode_cons_new_leaf_of_some hS ha hvEq] at hpar
              exact hnotNode_av ((Option.some.inj hpar) ▸ hpaxNode)
    · rw [hv.children_spec i hlt c j]
      constructor
      · rintro ⟨hj, hout⟩
        obtain ⟨hedge, hpre⟩ := outEdgeChar_iff.mp hout
        obtain ⟨hjN, hpar⟩ := isEdge_iff_parentNode.mp hedge
        have hjNeAx : j ≠ axId := by
          intro hEq; subst hEq
          exact hiPax (hv.node_inj i hlt p_axId hpaxId
            (Option.some.inj (hpar.symm.trans hpaxPar)))
        refine ⟨by omega, ?_⟩
        rw [hold_str j hj (by omega), outEdgeChar_iff, isEdge_iff_parentNode]
        have hjNe : nodeStr st.revText (st.nodes[j]'hj) ≠ [] := by
          intro h0; rw [h0] at hpre; simp at hpre
        exact ⟨⟨(hnodes_iff _).mpr (Or.inl hjN),
          (parentNode_cons_other_of_soft hS ha hvEq hsoft hjN hjNe
            (fun hEq => hjNeAx (hv.node_inj j hj axId haxId hEq))).trans hpar⟩, hpre⟩
      · rintro ⟨hj, hout⟩
        obtain ⟨hedge, hpre⟩ := outEdgeChar_iff.mp hout
        obtain ⟨_, hpar⟩ := isEdge_iff_parentNode.mp hedge
        by_cases hjLt : j < st.nodes.size
        · rw [hold_str j hjLt hj] at hpar hpre
          by_cases hjAx : j = axId
          · exfalso; subst j
            rw [parentNode_cons_ax_of_soft hS ha hvEq hsoft] at hpar
            exact hnotNode_av ((Option.some.inj hpar) ▸ hv.isNode i hlt)
          · refine ⟨hjLt, ?_⟩
            rw [parentNode_cons_other_of_soft hS ha hvEq hsoft (hv.isNode j hjLt)
              (fun h0 => by rw [h0] at hpre; simp at hpre)
              (fun hEq => hjAx (hv.node_inj j hjLt axId haxId hEq))] at hpar
            exact outEdgeChar_iff.mpr ⟨isEdge_iff_parentNode.mpr
              ⟨hv.isNode j hjLt, hpar⟩, hpre⟩
        · exfalso
          by_cases hjAv : j = st.nodes.size
          · subst hjAv
            rw [hav_str hj, parentNode_cons_new_internal_of_soft hS ha hvEq hsoft, hpaxPar] at hpar
            exact hiPax (hv.node_inj i hlt p_axId hpaxId (Option.some.inj hpar).symm)
          · have : j = st.nodes.size + 1 := by omega
            subst this; rw [hnew_str hj, parentNode_cons_new_leaf_of_some hS ha hvEq] at hpar
            exact hnotNode_av ((Option.some.inj hpar) ▸ hv.isNode i hlt)
  · by_cases hiAv : i = st.nodes.size
    · subst hiAv
      rw [hav_ch hi, hav_str hi, BTree.lookup_insert havCh1WF,
        BTree.lookup_insert btree_isWF_leaf, BTree.lookup_leaf]
      by_cases hcb : c = b_v
      · subst c
        simp only [↓reduceIte, Option.some.injEq]
        constructor
        · rintro rfl
          refine ⟨by omega, ?_⟩
          rw [hnew_str (by omega), outEdgeChar_iff, isEdge_iff_parentNode]
          exact ⟨⟨(hnodes_iff _).mpr (Or.inr (Or.inl rfl)),
            parentNode_cons_new_leaf_of_some hS ha hvEq⟩,
            List.cons_prefix_cons.mpr ⟨rfl, hb_v_pre⟩⟩
        · rintro ⟨hj, hout⟩
          obtain ⟨hedge, hpre⟩ := outEdgeChar_iff.mp hout
          obtain ⟨_, hpar⟩ := isEdge_iff_parentNode.mp hedge
          by_cases hjLt : j < st.nodes.size
          · exfalso
            rw [hold_str j hjLt hj] at hpar hpre
            by_cases hjAx : j = axId
            · subst j
              obtain ⟨t1, ht1⟩ := hpre
              obtain ⟨t2, ht2⟩ := hc_ax_pre
              have h := ht1.trans ht2.symm
              simp only [List.append_assoc, List.append_cancel_left_eq, List.singleton_append,
                List.cons.injEq] at h
              exact hc_ne_b h.1.symm
            · rw [parentNode_cons_other_of_soft hS ha hvEq hsoft (hv.isNode j hjLt)
                (fun h0 => by rw [h0] at hpre; simp at hpre)
                (fun hEq => hjAx (hv.node_inj j hjLt axId haxId hEq))] at hpar
              exact hnotNode_av (parentNode_eq_some_iff.mp hpar).1
          · by_cases hjAv : j = st.nodes.size
            · exfalso; subst hjAv; rw [hav_str hj] at hpre
              have := hpre.length_le; simp at this
            · omega
      · simp only [hcb, ↓reduceIte]
        by_cases hcc : c = c_ax
        · subst c
          simp only [↓reduceIte, Option.some.injEq]
          constructor
          · rintro rfl
            refine ⟨by omega, ?_⟩
            rw [hold_str axId haxId (by omega), outEdgeChar_iff, isEdge_iff_parentNode]
            exact ⟨⟨(hnodes_iff _).mpr (Or.inl haxNode),
              parentNode_cons_ax_of_soft hS ha hvEq hsoft⟩, hc_ax_pre⟩
          · rintro ⟨hj, hout⟩
            obtain ⟨hedge, hpre⟩ := outEdgeChar_iff.mp hout
            obtain ⟨_, hpar⟩ := isEdge_iff_parentNode.mp hedge
            by_cases hjLt : j < st.nodes.size
            · rw [hold_str j hjLt hj] at hpar hpre
              by_cases hjAx : j = axId
              · exact hjAx.symm
              · exfalso
                rw [parentNode_cons_other_of_soft hS ha hvEq hsoft (hv.isNode j hjLt)
                  (fun h0 => by rw [h0] at hpre; simp at hpre)
                  (fun hEq => hjAx (hv.node_inj j hjLt axId haxId hEq))] at hpar
                exact hnotNode_av (parentNode_eq_some_iff.mp hpar).1
            · exfalso
              by_cases hjAv : j = st.nodes.size
              · subst hjAv; rw [hav_str hj] at hpre
                have := hpre.length_le; simp at this
              · have : j = st.nodes.size + 1 := by omega
                subst this; rw [hnew_str hj] at hpre
                have h1 : nodeStr st.revText (st.nodes[vId]'hvId) ++ [c_ax] <+: S :=
                  (List.cons_prefix_cons.mp hpre).2
                obtain ⟨t1, ht1⟩ := h1
                obtain ⟨t2, ht2⟩ := hb_v_pre
                have h := ht1.trans ht2.symm
                simp only [List.append_assoc, List.append_cancel_left_eq,
                  List.singleton_append, List.cons.injEq] at h
                exact hc_ne_b h.1
        · simp only [hcc, ↓reduceIte, reduceCtorEq, false_iff, not_exists]
          intro hj hout
          obtain ⟨hedge, hpre⟩ := outEdgeChar_iff.mp hout
          obtain ⟨_, hpar⟩ := isEdge_iff_parentNode.mp hedge
          by_cases hjLt : j < st.nodes.size
          · rw [hold_str j hjLt hj] at hpar hpre
            by_cases hjAx : j = axId
            · subst j
              obtain ⟨t1, ht1⟩ := hpre
              obtain ⟨t2, ht2⟩ := hc_ax_pre
              have h := ht1.trans ht2.symm
              simp only [List.append_assoc, List.append_cancel_left_eq, List.singleton_append,
                List.cons.injEq] at h
              exact hcc h.1
            · rw [parentNode_cons_other_of_soft hS ha hvEq hsoft (hv.isNode j hjLt)
                (fun h0 => by rw [h0] at hpre; simp at hpre)
                (fun hEq => hjAx (hv.node_inj j hjLt axId haxId hEq))] at hpar
              exact hnotNode_av (parentNode_eq_some_iff.mp hpar).1
          · by_cases hjAv : j = st.nodes.size
            · subst hjAv; rw [hav_str hj] at hpre
              have := hpre.length_le; simp at this
            · have : j = st.nodes.size + 1 := by omega
              subst this; rw [hnew_str hj] at hpre
              have h1 : nodeStr st.revText (st.nodes[vId]'hvId) ++ [c] <+: S :=
                (List.cons_prefix_cons.mp hpre).2
              obtain ⟨t1, ht1⟩ := h1
              obtain ⟨t2, ht2⟩ := hb_v_pre
              have h := ht1.trans ht2.symm
              simp only [List.append_assoc, List.append_cancel_left_eq, List.singleton_append,
                List.cons.injEq] at h
              exact hcb h.1
    · have hEq : i = st.nodes.size + 1 := by omega
      subst hEq
      rw [hnew_ch hi, hnew_str hi]
      simp only [BTree.lookup_leaf, reduceCtorEq, false_iff, not_exists]
      intro hj hout
      obtain ⟨_, hpre⟩ := outEdgeChar_iff.mp hout
      have h1 := hpre.length_le
      have h2 : (nodeStr (st.revText.push a) (nodes5[j]'hj)).length ≤ (a :: S).length := by
        by_cases hjLt : j < st.nodes.size
        · rw [hold_str j hjLt hj]
          have := (isInfix_of_isSuffixTreeNode (hv.isNode j hjLt)).length_le
          simp only [List.length_cons]; omega
        · by_cases hjAv : j = st.nodes.size
          · subst hjAv; rw [hav_str hj]; simp only [List.length_cons]; omega
          · have : j = st.nodes.size + 1 := by omega
            subst this; rw [hnew_str hj]
      simp only [List.length_append, List.length_singleton] at h1; omega

private theorem soft_preNFState {sentinel a : α} {S : List α} {st : WeinerNFState α}
    {vId axId p_axId : ℕ} {e_pax : α} {wl2Nodes nodes5 : Array (STNode α)}
    (hv : ValidState sentinel st S) (ha : a ≠ sentinel)
    (hvId : vId < st.nodes.size) (haxId : axId < st.nodes.size) (hpaxId : p_axId < st.nodes.size)
    (hvEq : lowestWeinerAncestor S a = some (nodeStr st.revText (st.nodes[vId]'hvId)))
    (hsoft : IsSoftWeinerLink S a (nodeStr st.revText (st.nodes[vId]'hvId))
      (nodeStr st.revText (st.nodes[axId]'haxId)))
    (hpaxPar : parentNode S (nodeStr st.revText (st.nodes[axId]'haxId)) =
      some (nodeStr st.revText (st.nodes[p_axId]'hpaxId)))
    (hnodes_iff : ∀ x, IsSuffixTreeNode (a :: S) x ↔
      IsSuffixTreeNode S x ∨ x = a :: S ∨ x = a :: nodeStr st.revText (st.nodes[vId]'hvId))
    (hsz2 : wl2Nodes.size = st.nodes.size)
    (hsz5 : nodes5.size = st.nodes.size + 2)
    (hold_fields : ∀ i (hi : i < st.nodes.size) (hi5 : i < nodes5.size),
      (nodes5[i]'hi5).parent = (if i = axId then some st.nodes.size else (st.nodes[i]'hi).parent) ∧
      (nodes5[i]'hi5).depth = (st.nodes[i]'hi).depth ∧
      (nodes5[i]'hi5).suffixLen = (st.nodes[i]'hi).suffixLen ∧
      (nodes5[i]'hi5).isLeaf = (st.nodes[i]'hi).isLeaf ∧
      (nodes5[i]'hi5).slink = (st.nodes[i]'hi).slink ∧
      (nodes5[i]'hi5).nf = (st.nodes[i]'hi).nf ∧
      (nodes5[i]'hi5).activeSlot = (st.nodes[i]'hi).activeSlot ∧
      (nodes5[i]'hi5).wlinks = (wl2Nodes[i]'(hsz2.symm ▸ hi)).wlinks ∧
      (nodes5[i]'hi5).children =
        if i = p_axId then BTree.insert 2 e_pax st.nodes.size (st.nodes[p_axId]'hpaxId).children
        else (st.nodes[i]'hi).children)
    (hold_str : ∀ i (hi : i < st.nodes.size) (hi5 : i < nodes5.size),
      nodeStr (st.revText.push a) (nodes5[i]'hi5) = nodeStr st.revText (st.nodes[i]'hi))
    (hav_fields : ∀ h : st.nodes.size < nodes5.size,
      (nodes5[st.nodes.size]'h).parent = some p_axId ∧
      (nodes5[st.nodes.size]'h).depth = (st.nodes[vId]'hvId).depth + 1 ∧
      (nodes5[st.nodes.size]'h).suffixLen = (st.nodes[axId]'haxId).suffixLen ∧
      (nodes5[st.nodes.size]'h).isLeaf = false ∧
      BTree.IsWF 2 (nodes5[st.nodes.size]'h).children ∧
      (nodes5[st.nodes.size]'h).wlinks =
        (wl2Nodes[axId]'(hsz2.symm ▸ haxId)).wlinks.map (fun p => (p.1, false)) ∧
      (nodes5[st.nodes.size]'h).nf = 0 ∧
      (nodes5[st.nodes.size]'h).activeSlot = none)
    (hnew_fields : ∀ h : st.nodes.size + 1 < nodes5.size,
      (nodes5[st.nodes.size + 1]'h).parent = some st.nodes.size ∧
      (nodes5[st.nodes.size + 1]'h).depth = st.revText.size + 1 ∧
      (nodes5[st.nodes.size + 1]'h).suffixLen = st.revText.size + 1 ∧
      (nodes5[st.nodes.size + 1]'h).isLeaf = true ∧
      (nodes5[st.nodes.size + 1]'h).children = .leaf ∧
      (nodes5[st.nodes.size + 1]'h).wlinks = .leaf ∧
      (nodes5[st.nodes.size + 1]'h).slink = some st.currLeaf ∧
      (nodes5[st.nodes.size + 1]'h).nf = 0 ∧
      (nodes5[st.nodes.size + 1]'h).activeSlot = none)
    (hav_str : ∀ h : st.nodes.size < nodes5.size,
      nodeStr (st.revText.push a) (nodes5[st.nodes.size]'h) =
        a :: nodeStr st.revText (st.nodes[vId]'hvId))
    (hnew_str : ∀ h : st.nodes.size + 1 < nodes5.size,
      nodeStr (st.revText.push a) (nodes5[st.nodes.size + 1]'h) = a :: S)
    (hwl2_wf : ∀ i (hi : i < st.nodes.size), BTree.IsWF 2 (wl2Nodes[i]'(hsz2.symm ▸ hi)).wlinks)
    (hwl2_spec : ∀ i (hi : i < st.nodes.size) (c : α) (j : ℕ) (isHard : Bool),
      BTree.lookup c (wl2Nodes[i]'(hsz2.symm ▸ hi)).wlinks = some (j, isHard) ↔
        ∃ hj : j < nodes5.size,
          weinerLink (a :: S) c (nodeStr st.revText (st.nodes[i]'hi)) =
            some (nodeStr (st.revText.push a) (nodes5[j]'hj)) ∧
          (isHard = true ↔
            IsHardWeinerLink (a :: S) c (nodeStr st.revText (st.nodes[i]'hi))
              (nodeStr (st.revText.push a) (nodes5[j]'hj))))
    (hch_spec : ∀ i (hi : i < nodes5.size) (c : α) (j : ℕ),
      BTree.lookup c (nodes5[i]'hi).children = some j ↔
        ∃ hj : j < nodes5.size,
          outEdgeChar (a :: S) (nodeStr (st.revText.push a) (nodes5[i]'hi))
            (nodeStr (st.revText.push a) (nodes5[j]'hj)) c) :
    PreNFState sentinel
      { revText := st.revText.push a, nodes := nodes5,
        currLeaf := st.nodes.size + 1, active := st.active } S a := by
  have hS := hv.sentinel_ok
  have hCons : EndsWithUniqueSentinel sentinel (a :: S) := endsWithUniqueSentinel_cons hS ha
  have hnotNode_av : ¬ IsSuffixTreeNode S (a :: nodeStr st.revText (st.nodes[vId]'hvId)) :=
    not_isSuffixTreeNode_of_soft_weinerLink hsoft
  obtain ⟨hwlink_v, haxNe_av⟩ := isSoftWeinerLink_iff.mp hsoft
  obtain ⟨_, _, hav_ax, _⟩ := weinerLink_eq_some_iff.mp hwlink_v
  obtain ⟨hvPre, hvOcc, _⟩ := (lowestWeinerAncestor_eq_some_iff hS ha).mp hvEq
  have hvLen : (nodeStr st.revText (st.nodes[vId]'hvId)).length = (st.nodes[vId]'hvId).depth :=
    length_nodeStr (hv.depth_le_suffixLen vId hvId) (hv.suffixLen_le vId hvId)
  have haxLen : (nodeStr st.revText (st.nodes[axId]'haxId)).length = (st.nodes[axId]'haxId).depth :=
    length_nodeStr (hv.depth_le_suffixLen axId haxId) (hv.suffixLen_le axId haxId)
  have haxDepthLt : (st.nodes[vId]'hvId).depth + 1 < (st.nodes[axId]'haxId).depth := by
    have h1 := hav_ax.length_le
    rw [List.length_cons, hvLen, haxLen] at h1
    exact Nat.lt_of_le_of_ne h1 fun hEq =>
      haxNe_av (hav_ax.eq_of_length (by rw [List.length_cons, hvLen, haxLen, hEq])).symm
  have haxSufGe := hv.depth_le_suffixLen axId haxId
  have haxSufLe := hv.suffixLen_le axId haxId
  have hrevEq : (st.revText.push a).toList.reverse = a :: S := by
    rw [Array.toList_push, List.reverse_append, List.reverse_singleton, List.singleton_append,
      hv.revText_eq]
  have havNotLeaf : ¬ IsLeafNode (a :: S) (a :: nodeStr st.revText (st.nodes[vId]'hvId)) := by
    intro hlf
    have hrep : IsRepeat (a :: S) (a :: nodeStr st.revText (st.nodes[vId]'hvId)) := by
      rw [isRepeat_iff, occ_cons]
      have hpre : a :: nodeStr st.revText (st.nodes[vId]'hvId) <+: a :: S :=
        List.cons_prefix_cons.mpr ⟨rfl, hvPre⟩
      simp only [hpre, ↓reduceIte]; omega
    exact hCons.not_isRepeat_of_suffix (isLeafNode_iff.mp hlf).1 (isLeafNode_iff.mp hlf).2 hrep
  have haxNe0 : axId ≠ 0 := fun h0 => by
    have haxNil : nodeStr st.revText (st.nodes[axId]'haxId) = [] := by
      have : axId = 0 := h0; subst this; exact hv.root_str
    rw [haxNil] at hav_ax; simp at hav_ax
  have hvLtS : (nodeStr st.revText (st.nodes[vId]'hvId)).length < S.length := by
    have h1 := hav_ax.length_le
    have h2 := (isInfix_of_isSuffixTreeNode (hv.isNode axId haxId)).length_le
    simp only [List.length_cons] at h1; omega
  exact
    { sentinel_ok := hCons
      revText_eq := hrevEq
      nodes_pos := by dsimp only; omega
      root_parent := by
        have h0 := (hold_fields 0 hv.nodes_pos (by omega)).1
        simp only [Ne.symm haxNe0, ↓reduceIte] at h0
        exact h0.trans hv.root_parent
      root_depth := (hold_fields 0 hv.nodes_pos (by omega)).2.1.trans hv.root_depth
      root_suffixLen := (hold_fields 0 hv.nodes_pos (by omega)).2.2.1.trans hv.root_suffixLen
      root_isLeaf := (hold_fields 0 hv.nodes_pos (by omega)).2.2.2.1.trans hv.root_isLeaf
      root_slink := (hold_fields 0 hv.nodes_pos (by omega)).2.2.2.2.1.trans hv.root_slink
      currLeaf_lt := by dsimp only; omega
      currLeaf_str := by dsimp only; exact hnew_str (by omega)
      depth_le_suffixLen := fun i hi => by
        dsimp only at hi ⊢
        by_cases hlt : i < st.nodes.size
        · rw [(hold_fields i hlt hi).2.1, (hold_fields i hlt hi).2.2.1]
          exact hv.depth_le_suffixLen i hlt
        · by_cases hiAv : i = st.nodes.size
          · subst hiAv; rw [(hav_fields hi).2.1, (hav_fields hi).2.2.1]; omega
          · have hEq : i = st.nodes.size + 1 := by omega
            subst hEq; rw [(hnew_fields hi).2.1, (hnew_fields hi).2.2.1]
      suffixLen_le := fun i hi => by
        dsimp only at hi ⊢
        by_cases hlt : i < st.nodes.size
        · rw [(hold_fields i hlt hi).2.2.1, Array.size_push]
          exact (hv.suffixLen_le i hlt).trans (Nat.le_succ _)
        · by_cases hiAv : i = st.nodes.size
          · subst hiAv; rw [(hav_fields hi).2.2.1, Array.size_push]; omega
          · have hEq : i = st.nodes.size + 1 := by omega
            subst hEq; rw [(hnew_fields hi).2.2.1, Array.size_push]
      isNode := fun i hi => by
        dsimp only at hi ⊢
        by_cases hlt : i < st.nodes.size
        · rw [hold_str i hlt hi]; exact (hnodes_iff _).mpr (Or.inl (hv.isNode i hlt))
        · by_cases hiAv : i = st.nodes.size
          · subst hiAv; rw [hav_str hi]; exact (hnodes_iff _).mpr (Or.inr (Or.inr rfl))
          · have hEq : i = st.nodes.size + 1 := by omega
            subst hEq; rw [hnew_str hi]; exact (hnodes_iff _).mpr (Or.inr (Or.inl rfl))
      isLeaf_iff := fun i hi => by
        dsimp only at hi ⊢
        by_cases hlt : i < st.nodes.size
        · rw [(hold_fields i hlt hi).2.2.2.1, hold_str i hlt hi, isLeafNode_cons_iff,
            hv.isLeaf_iff i hlt]
          have hne : nodeStr st.revText (st.nodes[i]'hlt) ≠ a :: S := by
            intro hEq
            have h1 := (isInfix_of_isSuffixTreeNode (hv.isNode i hlt)).length_le
            rw [hEq] at h1; simp at h1
          simp [hne]
        · by_cases hiAv : i = st.nodes.size
          · subst hiAv; rw [(hav_fields hi).2.2.2.1, hav_str hi]; simp [havNotLeaf]
          · have hEq : i = st.nodes.size + 1 := by omega
            subst hEq; rw [(hnew_fields hi).2.2.2.1, hnew_str hi, isLeafNode_cons_iff]; simp
      leaf_suffixLen := fun i hi hlf => by
        dsimp only at hi hlf ⊢
        by_cases hlt : i < st.nodes.size
        · rw [(hold_fields i hlt hi).2.2.2.1] at hlf
          rw [(hold_fields i hlt hi).2.2.1, (hold_fields i hlt hi).2.1]
          exact hv.leaf_suffixLen i hlt hlf
        · by_cases hiAv : i = st.nodes.size
          · subst hiAv; rw [(hav_fields hi).2.2.2.1] at hlf; simp at hlf
          · have hEq : i = st.nodes.size + 1 := by omega
            subst hEq; rw [(hnew_fields hi).2.2.1, (hnew_fields hi).2.1]
      node_inj := fun i hi j hj hEq => by
        dsimp only at hi hj hEq
        by_cases hiLt : i < st.nodes.size <;> by_cases hjLt : j < st.nodes.size
        · rw [hold_str i hiLt hi, hold_str j hjLt hj] at hEq
          exact hv.node_inj i hiLt j hjLt hEq
        · rw [hold_str i hiLt hi] at hEq
          by_cases hjAv : j = st.nodes.size
          · subst hjAv; rw [hav_str hj] at hEq
            exact absurd (hEq ▸ hv.isNode i hiLt) hnotNode_av
          · have hjEq : j = st.nodes.size + 1 := by omega
            subst hjEq; rw [hnew_str hj] at hEq
            have h1 := (isInfix_of_isSuffixTreeNode (hv.isNode i hiLt)).length_le
            rw [hEq] at h1; simp at h1
        · rw [hold_str j hjLt hj] at hEq
          by_cases hiAv : i = st.nodes.size
          · subst hiAv; rw [hav_str hi] at hEq
            exact absurd (hEq.symm ▸ hv.isNode j hjLt) hnotNode_av
          · have hiEq : i = st.nodes.size + 1 := by omega
            subst hiEq; rw [hnew_str hi] at hEq
            have h1 := (isInfix_of_isSuffixTreeNode (hv.isNode j hjLt)).length_le
            rw [← hEq] at h1; simp at h1
        · by_cases hiAv : i = st.nodes.size <;> by_cases hjAv : j = st.nodes.size
          · exact hiAv.trans hjAv.symm
          · subst hiAv
            have hjEq : j = st.nodes.size + 1 := by omega
            subst hjEq; rw [hav_str hi, hnew_str hj] at hEq
            have h1 := congrArg List.length hEq; simp only [List.length_cons] at h1; omega
          · subst hjAv
            have hiEq : i = st.nodes.size + 1 := by omega
            subst hiEq; rw [hnew_str hi, hav_str hj] at hEq
            have h1 := congrArg List.length hEq; simp only [List.length_cons] at h1; omega
          · omega
      node_surj := fun w hw => by
        rcases (hnodes_iff w).mp hw with hwS | rfl | rfl
        · obtain ⟨i, hi, hiStr⟩ := hv.node_surj w hwS
          exact ⟨i, by dsimp only; omega, (hold_str i hi (by omega)).trans hiStr⟩
        · exact ⟨st.nodes.size + 1, by dsimp only; omega, hnew_str (by omega)⟩
        · exact ⟨st.nodes.size, by dsimp only; omega, hav_str (by omega)⟩
      parent_spec := fun i hi hpos => by
        dsimp only at hi ⊢
        by_cases hlt : i < st.nodes.size
        · by_cases hiAx : i = axId
          · subst i
            refine ⟨st.nodes.size, by omega, by rw [(hold_fields axId hlt hi).1]; simp, ?_⟩
            rw [hold_str axId hlt hi, hav_str (by omega)]
            exact parentNode_cons_ax_of_soft hS ha hvEq hsoft
          · obtain ⟨p, hp, hpar, hparStr⟩ := hv.parent_spec i hlt hpos
            refine ⟨p, by omega, by rw [(hold_fields i hlt hi).1]; simp [hiAx, hpar], ?_⟩
            rw [hold_str i hlt hi, hold_str p hp (by omega),
              parentNode_cons_other_of_soft hS ha hvEq hsoft (hv.isNode i hlt)
                (hv.str_ne_nil_of_pos hlt hpos)
                (fun hEq => hiAx (hv.node_inj i hlt axId haxId hEq))]
            exact hparStr
        · by_cases hiAv : i = st.nodes.size
          · subst hiAv
            refine ⟨p_axId, by omega, (hav_fields hi).1, ?_⟩
            rw [hav_str hi, hold_str p_axId hpaxId (by omega),
              parentNode_cons_new_internal_of_soft hS ha hvEq hsoft]
            exact hpaxPar
          · have hEq : i = st.nodes.size + 1 := by omega
            subst hEq
            refine ⟨st.nodes.size, by omega, (hnew_fields hi).1, ?_⟩
            rw [hnew_str hi, hav_str (by omega)]
            exact parentNode_cons_new_leaf_of_some hS ha hvEq
      children_wf := fun i hi => by
        dsimp only at hi ⊢
        by_cases hlt : i < st.nodes.size
        · rw [(hold_fields i hlt hi).2.2.2.2.2.2.2.2]
          split_ifs
          · exact (hv.children_wf p_axId hpaxId).insert e_pax st.nodes.size
          · exact hv.children_wf i hlt
        · by_cases hiAv : i = st.nodes.size
          · subst hiAv; exact (hav_fields hi).2.2.2.2.1
          · have hEq : i = st.nodes.size + 1 := by omega
            subst hEq; rw [(hnew_fields hi).2.2.2.2.1]; exact btree_isWF_leaf
      children_spec := hch_spec
      wlinks_wf := fun i hi => by
        dsimp only at hi ⊢
        by_cases hlt : i < st.nodes.size
        · rw [(hold_fields i hlt hi).2.2.2.2.2.2.2.1]; exact hwl2_wf i hlt
        · by_cases hiAv : i = st.nodes.size
          · subst hiAv; rw [(hav_fields hi).2.2.2.2.2.1]
            exact (BTree.isWF_map _).mpr (hwl2_wf axId haxId)
          · have hEq : i = st.nodes.size + 1 := by omega
            subst hEq; rw [(hnew_fields hi).2.2.2.2.2.1]; exact btree_isWF_leaf
      wlinks_spec := fun i hi c j isHard => by
        dsimp only at hi ⊢
        by_cases hlt : i < st.nodes.size
        · rw [(hold_fields i hlt hi).2.2.2.2.2.2.2.1, hold_str i hlt hi]
          exact hwl2_spec i hlt c j isHard
        · by_cases hiAv : i = st.nodes.size
          · subst hiAv; rw [(hav_fields hi).2.2.2.2.2.1, hav_str hi]
            rw [btree_lookup_map (hwl2_wf axId haxId),
              weinerLink_cons_new_internal hS ha hvEq hsoft]
            constructor
            · intro hmap
              cases hlook : BTree.lookup c (wl2Nodes[axId]'(hsz2.symm ▸ haxId)).wlinks with
              | none => rw [hlook] at hmap; simp at hmap
              | some pair =>
                rcases pair with ⟨j', h'⟩
                rw [hlook] at hmap
                simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
                rcases hmap with ⟨rfl, rfl⟩
                obtain ⟨hj, hwlEq, _⟩ := (hwl2_spec axId haxId c j' h').mp hlook
                refine ⟨hj, hwlEq, ?_⟩
                simp only [Bool.false_eq_true, false_iff, isHardWeinerLink_eq_iff, not_and]
                intro _ hEq
                have hlen := congrArg List.length hEq
                have hpre := (weinerLink_eq_some_iff.mp hwlEq).2.2.1.length_le
                simp only [List.length_cons, haxLen, hvLen] at hlen hpre; omega
            · rintro ⟨hj, hwlEq, hhardIff⟩
              have hnotHard : ¬ IsHardWeinerLink (a :: S) c
                  (a :: nodeStr st.revText (st.nodes[vId]'hvId))
                  (nodeStr (st.revText.push a) (nodes5[j]'hj)) := by
                rw [isHardWeinerLink_eq_iff, not_and]
                intro _ hEq
                have hlen := congrArg List.length hEq
                have hpre := (weinerLink_eq_some_iff.mp hwlEq).2.2.1.length_le
                simp only [List.length_cons, haxLen, hvLen] at hlen hpre; omega
              have hF : isHard = false := by
                cases isHard
                · rfl
                · exact absurd (hhardIff.mp rfl) hnotHard
              subst hF
              have hlook : BTree.lookup c (wl2Nodes[axId]'(hsz2.symm ▸ haxId)).wlinks =
                  some (j, decide (nodeStr (st.revText.push a) (nodes5[j]'hj) =
                    c :: nodeStr st.revText (st.nodes[axId]'haxId))) := by
                rw [hwl2_spec axId haxId c j]
                refine ⟨hj, hwlEq, ?_⟩
                rw [isHardWeinerLink_eq_iff, decide_eq_true_eq]
                exact ⟨fun h => ⟨hwlEq, h⟩, fun h => h.2⟩
              simp [hlook]
          · have hEq : i = st.nodes.size + 1 := by omega
            subst hEq; rw [(hnew_fields hi).2.2.2.2.2.1, hnew_str hi]
            simp only [BTree.lookup_leaf, reduceCtorEq, false_iff, not_exists]
            intro hj hwl
            have hocc := (weinerLink_isSome_iff.mp (by rw [hwl.1]; rfl)).2
            have h1 := (isInfix_of_occ_pos hocc).length_le; simp at h1
      leaf_slink_spec := fun i hi hlf => by
        dsimp only at hi hlf ⊢
        by_cases hlt : i < st.nodes.size
        · rw [(hold_fields i hlt hi).2.2.2.1] at hlf
          obtain ⟨j, hj, hsl, htail⟩ := hv.leaf_slink_spec i hlt hlf
          refine ⟨j, by omega, (hold_fields i hlt hi).2.2.2.2.1.trans hsl, ?_⟩
          rw [hold_str j hj (by omega), hold_str i hlt hi]; exact htail
        · by_cases hiAv : i = st.nodes.size
          · subst hiAv; rw [(hav_fields hi).2.2.2.1] at hlf; simp at hlf
          · have hEq : i = st.nodes.size + 1 := by omega
            subst hEq
            have hcurLt := hv.currLeaf_lt
            refine ⟨st.currLeaf, by omega, (hnew_fields hi).2.2.2.2.2.2.1, ?_⟩
            rw [hold_str st.currLeaf hcurLt (by omega), hv.currLeaf_str, hnew_str hi]; rfl
      old_nf_eq := fun i hi => by
        dsimp only at hi ⊢
        by_cases hlt : i < st.nodes.size
        · rw [(hold_fields i hlt hi).2.2.2.2.2.1, hold_str i hlt hi]; exact hv.nf_eq i hlt
        · by_cases hiAv : i = st.nodes.size
          · subst hiAv; rw [(hav_fields hi).2.2.2.2.2.2.1, hav_str hi]
            exact (netFreq_eq_zero_of_not_node hS hnotNode_av).symm
          · have hEq : i = st.nodes.size + 1 := by omega
            subst hEq; rw [(hnew_fields hi).2.2.2.2.2.2.2.1, hnew_str hi]
            symm
            apply netFreq_eq_zero_of_not_node hS
            intro hnode
            have h1 := (isInfix_of_isSuffixTreeNode hnode).length_le; simp at h1
      active_inv :=
        { active_lt := fun s hs => by dsimp only; have := hv.active_lt s hs; omega
          activeSlot_none := fun i hi hnf => by
            dsimp only at hi hnf ⊢
            by_cases hlt : i < st.nodes.size
            · rw [(hold_fields i hlt hi).2.2.2.2.2.1] at hnf
              rw [(hold_fields i hlt hi).2.2.2.2.2.2.1]
              exact hv.activeSlot_none i hlt hnf
            · by_cases hiAv : i = st.nodes.size
              · subst hiAv; exact (hav_fields hi).2.2.2.2.2.2.2
              · have hEq : i = st.nodes.size + 1 := by omega
                subst hEq; exact (hnew_fields hi).2.2.2.2.2.2.2.2
          activeSlot_some := fun i hi hpos => by
            dsimp only at hi hpos ⊢
            by_cases hlt : i < st.nodes.size
            · rw [(hold_fields i hlt hi).2.2.2.2.2.1] at hpos
              obtain ⟨s, hs, h1, h2⟩ := hv.activeSlot_some i hlt hpos
              exact ⟨s, hs, (hold_fields i hlt hi).2.2.2.2.2.2.1.trans h1, h2⟩
            · by_cases hiAv : i = st.nodes.size
              · subst hiAv; rw [(hav_fields hi).2.2.2.2.2.2.1] at hpos; omega
              · have hEq : i = st.nodes.size + 1 := by omega
                subst hEq; rw [(hnew_fields hi).2.2.2.2.2.2.2.1] at hpos; omega
          active_inv := fun s hs => by
            dsimp only at hs ⊢
            have hid := hv.active_lt s hs
            rw [(hold_fields _ hid (by omega)).2.2.2.2.2.2.1,
              (hold_fields _ hid (by omega)).2.2.2.2.2.1]
            exact hv.active_inv s hs } }

/-! ### Top-level specification of `prependTreeSoft` -/

/-- Specification of `prependTreeSoft`: produces a valid `PreNFState` for `a :: S` and bounds
comparison + link-copying cost. -/
theorem prependTreeSoft_spec {sentinel a : α} {S : List α} {st : WeinerNFState α}
    {pathToV pathVtoZ : List ℕ} {vId axId p_axId σ : ℕ}
    (hv : ValidState sentinel st S) (ha : a ≠ sentinel) (hσ : S.toFinset.card ≤ σ)
    (hvId : vId < st.nodes.size) (haxId : axId < st.nodes.size) (hpaxId : p_axId < st.nodes.size)
    (hvEq : lowestWeinerAncestor S a = some (nodeStr st.revText (st.nodes[vId]'hvId)))
    (hsoft : IsSoftWeinerLink S a (nodeStr st.revText (st.nodes[vId]'hvId))
      (nodeStr st.revText (st.nodes[axId]'haxId)))
    (hpaxPar : parentNode S (nodeStr st.revText (st.nodes[axId]'haxId)) =
      some (nodeStr st.revText (st.nodes[p_axId]'hpaxId)))
    (hpathNodup : pathToV.Nodup)
    (hpathLt : ∀ i ∈ pathToV, i < st.nodes.size)
    (hpathIff : ∀ i (hi : i < st.nodes.size), i ∈ pathToV ↔
      nodeStr st.revText (st.nodes[i]'hi) ∈ climbedToV S a)
    (hpathLen : pathToV.length = (climbedToV S a).card)
    (hzNodup : pathVtoZ.Nodup)
    (hzLt : ∀ i ∈ pathVtoZ, i < st.nodes.size)
    (hzIff : ∀ i (hi : i < st.nodes.size), i ∈ pathVtoZ ↔
      nodeStr st.revText (st.nodes[i]'hi) ∈ climbedVtoZ S a)
    (hzLen : pathVtoZ.length = (climbedVtoZ S a).card) :
    let res := prependTreeSoft st a pathToV pathVtoZ vId axId p_axId
    PreNFState sentinel res.1 S a ∧
    res.1.nodes.size = st.nodes.size + 2 ∧
    (∀ i (hi : i < st.nodes.size) (hi' : i < res.1.nodes.size),
      nodeStr res.1.revText (res.1.nodes[i]'hi') = nodeStr st.revText (st.nodes[i]'hi)) ∧
    (∀ hlt : st.nodes.size < res.1.nodes.size,
      nodeStr res.1.revText (res.1.nodes[st.nodes.size]'hlt) =
        a :: nodeStr st.revText (st.nodes[vId]'hvId)) ∧
    res.2 ≤ ((climbedToV S a).card + (climbedVtoZ S a).card + 3) * btreeOpBound σ +
      ((a :: S).toFinset.filter fun d =>
        (weinerLink (a :: S) d (nodeStr st.revText (st.nodes[axId]'haxId))).isSome).card + 1 := by
  have hS := hv.sentinel_ok
  have hCons : EndsWithUniqueSentinel sentinel (a :: S) := endsWithUniqueSentinel_cons hS ha
  have hnodesPos := hv.nodes_pos
  have hcurrLt := hv.currLeaf_lt
  set v := nodeStr st.revText (st.nodes[vId]'hvId)
  set ax := nodeStr st.revText (st.nodes[axId]'haxId)
  set p_ax := nodeStr st.revText (st.nodes[p_axId]'hpaxId)
  obtain ⟨hwlink_v, haxNe_av⟩ := isSoftWeinerLink_iff.mp hsoft
  obtain ⟨_, haxNode, hav_ax, haxMin⟩ := weinerLink_eq_some_iff.mp hwlink_v
  obtain ⟨hvPre, hvOcc, hvMax⟩ := (lowestWeinerAncestor_eq_some_iff hS ha).mp hvEq
  obtain ⟨hpaxNode, hpax_ax, hpaxNe_ax, _⟩ := parentNode_eq_some_iff.mp hpaxPar
  have hnodes_iff : ∀ x, IsSuffixTreeNode (a :: S) x ↔
      IsSuffixTreeNode S x ∨ x = a :: S ∨ x = a :: v := by
    intro x
    rw [isSuffixTreeNode_cons_iff hS ha]
    constructor
    · rintro (h | h | ⟨v', hv', rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · rw [Option.some.inj (hv'.symm.trans hvEq)]; exact Or.inr (Or.inr rfl)
    · rintro (h | h | rfl)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨v, hvEq, rfl⟩)
  have hnotNode_av : ¬ IsSuffixTreeNode S (a :: v) := not_isSuffixTreeNode_of_soft_weinerLink hsoft
  have hvLen : v.length = (st.nodes[vId]'hvId).depth :=
    length_nodeStr (hv.depth_le_suffixLen vId hvId) (hv.suffixLen_le vId hvId)
  have haxLen : ax.length = (st.nodes[axId]'haxId).depth :=
    length_nodeStr (hv.depth_le_suffixLen axId haxId) (hv.suffixLen_le axId haxId)
  have hpaxLen : p_ax.length = (st.nodes[p_axId]'hpaxId).depth :=
    length_nodeStr (hv.depth_le_suffixLen p_axId hpaxId) (hv.suffixLen_le p_axId hpaxId)
  set n := st.revText.size
  have hnEq : n = S.length := hv.revText_size_eq
  have haxDepthLt : (st.nodes[vId]'hvId).depth + 1 < (st.nodes[axId]'haxId).depth := by
    have h1 := hav_ax.length_le
    rw [List.length_cons, hvLen, haxLen] at h1
    exact Nat.lt_of_le_of_ne h1 fun hEq =>
      haxNe_av (hav_ax.eq_of_length (by rw [List.length_cons, hvLen, haxLen, hEq])).symm
  have hpaxDepthLt : (st.nodes[p_axId]'hpaxId).depth < (st.nodes[vId]'hvId).depth + 1 := by
    by_contra hge
    have hav_p : a :: v <+: p_ax := by
      have h1 := List.prefix_iff_eq_take.mp hav_ax
      have h2 := List.prefix_iff_eq_take.mp hpax_ax
      rw [List.prefix_iff_eq_take, h2, List.take_take,
        Nat.min_eq_left (by rw [List.length_cons, hvLen, hpaxLen]; omega)]
      exact h1
    have hax_p : ax <+: p_ax := haxMin p_ax hpaxNode hav_p
    exact hpaxNe_ax (hpax_ax.eq_of_length (Nat.le_antisymm hpax_ax.length_le hax_p.length_le))
  have haxNePax : axId ≠ p_axId := fun hEq => by subst hEq; omega
  have haxSufGe := hv.depth_le_suffixLen axId haxId
  have haxSufLe := hv.suffixLen_le axId haxId
  have hbounds : (st.nodes[p_axId]'hpaxId).depth < (st.nodes[axId]'haxId).suffixLen ∧
      (st.nodes[vId]'hvId).depth + 1 < (st.nodes[axId]'haxId).suffixLen ∧
      (st.nodes[axId]'haxId).suffixLen ≤ st.revText.size ∧
      (st.nodes[vId]'hvId).depth < st.revText.size := by omega
  have hdisjPaths : ∀ i ∈ pathVtoZ, i ∉ pathToV := by
    intro i hiZ hiV
    have hiLt := hzLt i hiZ
    have h1 := (mem_climbedToV_iff.mp ((hpathIff i hiLt).mp hiV)).2.2
    have h2 := (mem_climbedVtoZ_iff.mp ((hzIff i hiLt).mp hiZ)).2.2.1
    rw [h1] at h2; simp at h2
  set e_pax :=
    st.revText[(st.nodes[axId]'haxId).suffixLen - 1 - (st.nodes[p_axId]'hpaxId).depth]'(by omega)
  have he_pax_pre : p_ax ++ [e_pax] <+: ax := by
    have h1 := prefix_append_revText_getElem hv.revText_eq haxSufGe haxSufLe
      (pos := (st.nodes[p_axId]'hpaxId).depth) (by omega)
    have htake : ax.take (st.nodes[p_axId]'hpaxId).depth = p_ax := by
      rw [← hpaxLen]; exact (List.prefix_iff_eq_take.mp hpax_ax).symm
    change ax.take (st.nodes[p_axId]'hpaxId).depth ++ _ <+: ax at h1
    rwa [htake] at h1
  set c_ax :=
    st.revText[(st.nodes[axId]'haxId).suffixLen - 1 - ((st.nodes[vId]'hvId).depth + 1)]'(by omega)
  have hc_ax_pre : (a :: v) ++ [c_ax] <+: ax := by
    have h1 := prefix_append_revText_getElem hv.revText_eq haxSufGe haxSufLe
      (pos := (st.nodes[vId]'hvId).depth + 1) (by omega)
    have hlenAv : (a :: v).length = (st.nodes[vId]'hvId).depth + 1 := by simp [hvLen]
    have htake : ax.take ((st.nodes[vId]'hvId).depth + 1) = a :: v := by
      rw [← hlenAv]; exact (List.prefix_iff_eq_take.mp hav_ax).symm
    change ax.take ((st.nodes[vId]'hvId).depth + 1) ++ _ <+: ax at h1
    rwa [htake] at h1
  have hb_v_pre : v ++ [st.revText[n - 1 - (st.nodes[vId]'hvId).depth]'(by omega)] <+: S := by
    have hcurDepth : (st.nodes[st.currLeaf]'hv.currLeaf_lt).depth = n := by
      rw [← length_nodeStr (hv.depth_le_suffixLen _ hv.currLeaf_lt)
        (hv.suffixLen_le _ hv.currLeaf_lt), hv.currLeaf_str, hnEq]
    have hcurSuf : (st.nodes[st.currLeaf]'hv.currLeaf_lt).suffixLen = n := by
      have hlf := (hv.isLeaf_iff st.currLeaf hv.currLeaf_lt).mpr
        (by rw [hv.currLeaf_str]; exact isLeafNode_iff.mpr ⟨List.suffix_rfl, hS.ne_nil⟩)
      rw [hv.leaf_suffixLen st.currLeaf hv.currLeaf_lt hlf, hcurDepth]
    have hpre := prefix_append_revText_getElem hv.revText_eq
      (hv.depth_le_suffixLen st.currLeaf hv.currLeaf_lt)
      (hv.suffixLen_le st.currLeaf hv.currLeaf_lt)
      (pos := (st.nodes[vId]'hvId).depth) (by omega)
    rw [hv.currLeaf_str] at hpre
    have htake : S.take (st.nodes[vId]'hvId).depth = v := by
      rw [← hvLen]; exact (List.prefix_iff_eq_take.mp hvPre).symm
    simpa only [hcurSuf, htake] using hpre
  set b_v := st.revText[n - 1 - (st.nodes[vId]'hvId).depth]'(by omega)
  have hc_ne_b : c_ax ≠ b_v := soft_edge_chars_ne hS ha hvEq hsoft hc_ax_pre hb_v_pre
  have hpax_epax_av : p_ax ++ [e_pax] <+: a :: v := by
    have h1 := List.prefix_iff_eq_take.mp he_pax_pre
    have h2 := List.prefix_iff_eq_take.mp hav_ax
    rw [List.prefix_iff_eq_take, h2, List.take_take,
      Nat.min_eq_left (by
        simp only [List.length_append, List.length_cons, List.length_nil, hpaxLen, hvLen]; omega)]
    exact h1
  set avId := st.nodes.size
  set newLeafId := st.nodes.size + 1
  rcases hwl1Eq : applyWLinks st.nodes a newLeafId st.currLeaf pathToV with ⟨nodes1, cW1⟩
  have hwl1 := applyWLinks_spec (nodes := st.nodes) (a := a) (targetId := newLeafId)
    (hardId := st.currLeaf) (σ := σ) hpathNodup hpathLt hv.wlinks_wf
    (fun i _ hi => (hv.wlinks_size_le_alphabet hi).trans hσ)
  rw [hwl1Eq] at hwl1
  dsimp only at hwl1
  rcases hwl1 with ⟨hwl1Sz, hwl1Nodes, hwl1Cost⟩
  rcases hwl2Eq : applyWLinks nodes1 a avId vId pathVtoZ with ⟨nodes2, cW2⟩
  have hwl2 := applyWLinks_spec (nodes := nodes1) (a := a) (targetId := avId)
    (hardId := vId) (σ := σ) hzNodup (fun i hi => hwl1Sz.symm ▸ hzLt i hi)
    (fun i hi => (hwl1Nodes i (hwl1Sz ▸ hi) hi).2.2.2.2.2.2.2.2.1)
    (fun i hiZ hi1 => by
      have hi0 : i < st.nodes.size := hwl1Sz ▸ hi1
      rw [(hwl1Nodes i hi0 hi1).2.2.2.2.2.2.2.2.2.1 (hdisjPaths i hiZ)]
      exact (hv.wlinks_size_le_alphabet hi0).trans hσ)
  rw [hwl2Eq] at hwl2
  dsimp only at hwl2
  rcases hwl2 with ⟨hwl2Sz, hwl2Nodes, hwl2Cost⟩
  have hsz2 : nodes2.size = st.nodes.size := hwl2Sz.trans hwl1Sz
  have hpax2 : p_axId < nodes2.size := hsz2.symm ▸ hpaxId
  have hax2 : axId < nodes2.size := hsz2.symm ▸ haxId
  have hvId' : vId < st.nodes.size := hvId
  have haxId' : axId < st.nodes.size := haxId
  have hpax0 : p_axId < st.nodes.size := hpaxId
  have hbounds' : (st.nodes[p_axId]'hpax0).depth < (st.nodes[axId]'haxId').suffixLen ∧
      (st.nodes[vId]'hvId').depth + 1 < (st.nodes[axId]'haxId').suffixLen ∧
      (st.nodes[axId]'haxId').suffixLen ≤ st.revText.size ∧
      (st.nodes[vId]'hvId').depth < st.revText.size :=
    hbounds
  set axWLinks := (nodes2[axId]'hax2).wlinks
  set avWLinks := axWLinks.map fun p => (p.1, false)
  set paxNd := nodes2[p_axId]'hpax2
  set iqPax := BTree.insertQ 2 e_pax avId paxNd.children
  set nodes3 := nodes2.set p_axId
    { paxNd with children := BTree.insert 2 e_pax avId paxNd.children } hpax2
  have hax3 : axId < nodes3.size := by rw [Array.size_set]; exact hax2
  set nodes4 := nodes3.set axId { nodes3[axId]'hax3 with parent := some avId } hax3
  set iqAv1 := BTree.insertQ 2 c_ax axId (.leaf : BTree α ℕ)
  set avCh1 := BTree.insert 2 c_ax axId (.leaf : BTree α ℕ)
  set iqAv2 := BTree.insertQ 2 b_v newLeafId avCh1
  set avCh := BTree.insert 2 b_v newLeafId avCh1
  set avNode : STNode α :=
    { parent := some p_axId, depth := (st.nodes[vId]'hvId).depth + 1,
      suffixLen := (st.nodes[axId]'haxId).suffixLen, isLeaf := false,
      children := avCh, wlinks := avWLinks, slink := some vId, nf := 0, activeSlot := none }
  set newLeaf : STNode α :=
    { parent := some avId, depth := n + 1, suffixLen := n + 1, isLeaf := true,
      children := .leaf, wlinks := .leaf, slink := some st.currLeaf, nf := 0, activeSlot := none }
  set nodes5 := (nodes4.push avNode).push newLeaf
  have hresEq : prependTreeSoft st a pathToV pathVtoZ vId axId p_axId =
      ({ revText := st.revText.push a, nodes := nodes5,
         currLeaf := newLeafId, active := st.active },
       cW1 + cW2 + (axWLinks.size + 1) +
         (iqPax.countQueries BTree.orderOracle + 1) +
         (iqAv1.countQueries BTree.orderOracle + 1) +
         (iqAv2.countQueries BTree.orderOracle + 1)) := by
    unfold prependTreeSoft
    dsimp only
    rw [hwl1Eq]
    dsimp only
    rw [hwl2Eq]
    dsimp only
    rw [dite_eq_left hvId', dite_eq_left haxId', dite_eq_left hpax0, dite_eq_left hpax2,
      dite_eq_left hax2, dite_eq_left hbounds']
    simp only [BTree.eval_insertQ]
    rfl
  rw [hresEq]
  dsimp only
  have hsz4 : nodes4.size = st.nodes.size :=
    (Array.size_set hax3).trans ((Array.size_set hpax2).trans hsz2)
  have hsz5 : nodes5.size = st.nodes.size + 2 := by rw [Array.size_push, Array.size_push, hsz4]
  have hrevEq : (st.revText.push a).toList.reverse = a :: S := by
    rw [Array.toList_push, List.reverse_append, List.reverse_singleton, List.singleton_append,
      hv.revText_eq]
  have hav_get : nodes5[avId]'(by omega) = avNode := by
    have hlt5 : avId < ((nodes4.push avNode).push newLeaf).size := by
      rw [Array.size_push, Array.size_push, hsz4]; omega
    have hltP : avId < (nodes4.push avNode).size := by rw [Array.size_push, hsz4]; omega
    change ((nodes4.push avNode).push newLeaf)[avId]'hlt5 = avNode
    rw [Array.getElem_push_lt hltP]
    have : avId = nodes4.size := hsz4.symm
    simp only [this, Array.getElem_push_eq]
  have hnew_get : nodes5[newLeafId]'(by omega) = newLeaf := by
    have hlt5 : newLeafId < ((nodes4.push avNode).push newLeaf).size := by
      rw [Array.size_push, Array.size_push, hsz4]; omega
    change ((nodes4.push avNode).push newLeaf)[newLeafId]'hlt5 = newLeaf
    have : newLeafId = (nodes4.push avNode).size := by rw [Array.size_push, hsz4]
    simp only [this, Array.getElem_push_eq]
  have havStr : nodeStr (st.revText.push a) avNode = a :: v := by
    have hpush : nodeStr (st.revText.push a) avNode = nodeStr st.revText avNode :=
      nodeStr_push a haxSufLe
    rw [hpush]
    have hndEq : avNode.depth = (a :: v).length := by rw [List.length_cons, hvLen]
    have htake := nodeStr_take_of_prefix (nd := st.nodes[axId]'haxId) haxSufGe haxSufLe hav_ax
    exact (nodeStr_congr (nd₂ := { st.nodes[axId]'haxId with depth := (a :: v).length })
      hndEq rfl).trans htake
  have hnewLeafStr : nodeStr (st.revText.push a) newLeaf = a :: S :=
    nodeStr_of_full_text hrevEq (by simp [newLeaf, n]) (by simp [newLeaf, n])
  have hold_fields : ∀ i (hi : i < st.nodes.size) (hi5 : i < nodes5.size),
      (nodes5[i]'hi5).parent = (if i = axId then some avId else (st.nodes[i]'hi).parent) ∧
      (nodes5[i]'hi5).depth = (st.nodes[i]'hi).depth ∧
      (nodes5[i]'hi5).suffixLen = (st.nodes[i]'hi).suffixLen ∧
      (nodes5[i]'hi5).isLeaf = (st.nodes[i]'hi).isLeaf ∧
      (nodes5[i]'hi5).slink = (st.nodes[i]'hi).slink ∧
      (nodes5[i]'hi5).nf = (st.nodes[i]'hi).nf ∧
      (nodes5[i]'hi5).activeSlot = (st.nodes[i]'hi).activeSlot ∧
      (nodes5[i]'hi5).wlinks = (nodes2[i]'(hsz2.symm ▸ hi)).wlinks ∧
      (nodes5[i]'hi5).children =
        if i = p_axId then BTree.insert 2 e_pax avId (st.nodes[p_axId]'hpaxId).children
        else (st.nodes[i]'hi).children := by
    intro i hi hi5
    have hi4 : i < nodes4.size := hsz4.symm ▸ hi
    have h1 := hwl1Nodes i hi (hwl1Sz.symm ▸ hi)
    have h2 := hwl2Nodes i (hwl1Sz.symm ▸ hi) (hsz2.symm ▸ hi)
    rw [Array.getElem_push_lt (by rw [Array.size_push]; omega), Array.getElem_push_lt hi4]
    by_cases hiAx : i = axId
    · subst i
      simp only [nodes4, Array.getElem_set_self, ↓reduceIte, haxNePax, nodes3, Array.getElem_set,
        Ne.symm haxNePax]
      exact ⟨trivial, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
        h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
        h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1, trivial,
        h2.2.2.2.2.1.trans h1.2.2.2.2.1⟩
    · simp only [nodes4, Array.getElem_set, Ne.symm hiAx, hiAx, ↓reduceIte]
      by_cases hiPax : i = p_axId
      · subst i
        simp only [nodes3, Array.getElem_set_self, ↓reduceIte]
        exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
          h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
          h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1,
          rfl, by rw [h2.2.2.2.2.1, h1.2.2.2.2.1]⟩
      · simp only [nodes3, Array.getElem_set, Ne.symm hiPax, hiPax, ↓reduceIte]
        exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
          h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
          h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1,
          trivial, h2.2.2.2.2.1.trans h1.2.2.2.2.1⟩
  have hold_str : ∀ i (hi : i < st.nodes.size) (hi5 : i < nodes5.size),
      nodeStr (st.revText.push a) (nodes5[i]'hi5) = nodeStr st.revText (st.nodes[i]'hi) := by
    intro i hi hi5
    have hf := hold_fields i hi hi5
    have hpush : nodeStr (st.revText.push a) (nodes5[i]'hi5) =
        nodeStr st.revText (nodes5[i]'hi5) :=
      nodeStr_push a (hf.2.2.1.symm ▸ hv.suffixLen_le i hi)
    rw [hpush]; exact nodeStr_congr hf.2.1 hf.2.2.1
  have hwl2_eq : ∀ i (hi : i < st.nodes.size),
      (i ∈ pathVtoZ → (nodes2[i]'(hsz2.symm ▸ hi)).wlinks =
        BTree.insert 2 a (st.nodes.size, decide (i = vId)) (st.nodes[i]'hi).wlinks) ∧
      (i ∉ pathVtoZ → i ∈ pathToV → (nodes2[i]'(hsz2.symm ▸ hi)).wlinks =
        BTree.insert 2 a (st.nodes.size + 1, decide (i = st.currLeaf)) (st.nodes[i]'hi).wlinks) ∧
      (i ∉ pathVtoZ → i ∉ pathToV → (nodes2[i]'(hsz2.symm ▸ hi)).wlinks =
        (st.nodes[i]'hi).wlinks) := by
    intro i hi
    have h1 := hwl1Nodes i hi (hwl1Sz.symm ▸ hi)
    have h2 := hwl2Nodes i (hwl1Sz.symm ▸ hi) (hsz2.symm ▸ hi)
    exact ⟨fun hZ => by rw [h2.2.2.2.2.2.2.2.2.2.2 hZ, h1.2.2.2.2.2.2.2.2.2.1 (hdisjPaths i hZ)],
      fun hZ hV => by rw [h2.2.2.2.2.2.2.2.2.2.1 hZ, h1.2.2.2.2.2.2.2.2.2.2 hV],
      fun hZ hV => by rw [h2.2.2.2.2.2.2.2.2.2.1 hZ, h1.2.2.2.2.2.2.2.2.2.1 hV]⟩
  have hwl2_spec := soft_wl2_spec hv ha hvId hvEq hnotNode_av hpathIff hzIff hsz2 hsz5
    hwl2_eq hold_str (fun _ => by rw [hav_get]; exact havStr)
    (fun _ => by rw [hnew_get]; exact hnewLeafStr)
  have hch_spec := soft_children_spec hv ha hvId haxId hpaxId hvEq hsoft hpaxPar hnodes_iff
    he_pax_pre hpax_epax_av hc_ax_pre hb_v_pre hc_ne_b hsz5
    (fun i hi hi5 => (hold_fields i hi hi5).2.2.2.2.2.2.2.2)
    (fun _ => by rw [hav_get]) (fun _ => by rw [hnew_get]) hold_str
    (fun _ => by rw [hav_get]; exact havStr) (fun _ => by rw [hnew_get]; exact hnewLeafStr)
  have havCh1WF : BTree.IsWF 2 avCh1 := btree_isWF_leaf.insert c_ax axId
  have havChWF : BTree.IsWF 2 avCh := havCh1WF.insert b_v newLeafId
  have haxWLinksWF : BTree.IsWF 2 axWLinks :=
    (hwl2Nodes axId (hwl1Sz.symm ▸ haxId) hax2).2.2.2.2.2.2.2.2.1
  have hpreState : PreNFState sentinel
      { revText := st.revText.push a, nodes := nodes5, currLeaf := newLeafId, active := st.active }
      S a :=
    soft_preNFState hv ha hvId haxId hpaxId hvEq hsoft hpaxPar hnodes_iff hsz2 hsz5 hold_fields
      hold_str
      (fun h => by
        rw [hav_get]
        exact ⟨rfl, rfl, rfl, rfl, havChWF, rfl, rfl, rfl⟩)
      (fun h => by
        rw [hnew_get]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (fun _ => by rw [hav_get]; exact havStr)
      (fun _ => by rw [hnew_get]; exact hnewLeafStr)
      (fun i hi => (hwl2Nodes i (hwl1Sz.symm ▸ hi) (hsz2.symm ▸ hi)).2.2.2.2.2.2.2.2.1)
      hwl2_spec hch_spec
  have h1leσ : 1 ≤ σ := by
    have hmem : sentinel ∈ S.toFinset := List.mem_toFinset.mpr (by
      obtain ⟨T, hEq, _⟩ := endsWithUniqueSentinel_iff.mp hS
      rw [hEq]; simp)
    have hpos : 0 < S.toFinset.card := Finset.card_pos.mpr ⟨sentinel, hmem⟩
    omega
  have hcPax : iqPax.countQueries BTree.orderOracle + 1 ≤ btreeOpBound σ := by
    have h1 := hwl1Nodes p_axId hpaxId (hwl1Sz.symm ▸ hpaxId)
    have h2 := hwl2Nodes p_axId (hwl1Sz.symm ▸ hpaxId) hpax2
    have hchEq : paxNd.children = (st.nodes[p_axId]'hpaxId).children :=
      h2.2.2.2.2.1.trans h1.2.2.2.2.1
    refine btree_insertQ_cost_le (hchEq ▸ hv.children_wf p_axId hpaxId) ?_ e_pax avId
    rw [hchEq]; exact (hv.children_size_le_alphabet hpaxId).trans hσ
  have hcAv1 : iqAv1.countQueries BTree.orderOracle + 1 ≤ btreeOpBound σ :=
    btree_insertQ_cost_le btree_isWF_leaf (by simp) c_ax axId
  have hcAv2 : iqAv2.countQueries BTree.orderOracle + 1 ≤ btreeOpBound σ := by
    have hszAv1 : avCh1.size ≤ σ := by
      rw [BTree.size_insert btree_isWF_leaf]; simp [h1leσ]
    exact btree_insertQ_cost_le havCh1WF hszAv1 b_v newLeafId
  have haxWLinks_size : axWLinks.size =
      ((a :: S).toFinset.filter fun d => (weinerLink (a :: S) d ax).isSome).card := by
    have hsub : ∀ d, (BTree.lookup d axWLinks).isSome → d ∈ (a :: S).toFinset := by
      intro d hdef
      obtain ⟨⟨j, isHard⟩, hlook⟩ := Option.isSome_iff_exists.mp hdef
      obtain ⟨_, hwlEq, _⟩ := (hwl2_spec axId haxId d j isHard).mp hlook
      have hocc := (weinerLink_isSome_iff.mp (by rw [hwlEq]; rfl)).2
      exact List.mem_toFinset.mpr ((isInfix_of_occ_pos hocc).subset List.mem_cons_self)
    rw [btree_size_eq_card_filter haxWLinksWF hsub]
    congr 1; ext d
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    constructor
    · intro hdef
      obtain ⟨⟨j, isHard⟩, hlook⟩ := Option.isSome_iff_exists.mp hdef
      obtain ⟨_, hwlEq, _⟩ := (hwl2_spec axId haxId d j isHard).mp hlook
      rw [hwlEq]; rfl
    · intro hdef
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hdef
      obtain ⟨j, hj, hjStr⟩ := hpreState.node_surj y (weinerLink_eq_some_iff.mp hy).2.1
      have hlook : BTree.lookup d axWLinks = some (j, decide (y = d :: ax)) := by
        rw [hwl2_spec axId haxId d j]
        refine ⟨hj, by rw [hjStr]; exact hy, ?_⟩
        rw [hjStr, isHardWeinerLink_eq_iff, decide_eq_true_eq]
        exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩
      rw [hlook]; rfl
  refine ⟨hpreState, hsz5, fun i hi hi' => hold_str i hi hi',
    fun _ => by rw [hav_get]; exact havStr, ?_⟩
  rw [hpathLen] at hwl1Cost
  rw [hzLen] at hwl2Cost
  have hmul : ((climbedToV S a).card + (climbedVtoZ S a).card + 3) * btreeOpBound σ =
      (climbedToV S a).card * btreeOpBound σ + (climbedVtoZ S a).card * btreeOpBound σ +
        btreeOpBound σ + btreeOpBound σ + btreeOpBound σ := by
    simp only [Nat.add_mul]
    have h3 : 3 * btreeOpBound σ = btreeOpBound σ + btreeOpBound σ + btreeOpBound σ := by omega
    omega
  rw [haxWLinks_size, hmul]
  omega

end Papers.arxiv_2410_06837
