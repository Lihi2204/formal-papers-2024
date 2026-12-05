module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masaru Kikuchi, Shunsuke Inenaga,
   "All-Pairs Suffix-Prefix on Fully Dynamic Set of Strings", arXiv:2407.17814,
   https://arxiv.org/abs/2407.17814. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17814.DynamicComTrie
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log

/-!
# Dynamic Compacted Trie Insertion Correctness & Complexity

This module proves the two edge-splitting cases (`insertAux_case2b_ii` and `insertAux_case2b_iii`)
and the top-level worst-case `O(|s| (log σ + 1))` insertion specification
`DynamicComTrie.insertString_spec` (`main.tex:808–821`).

## Main results

* `DynamicComTrie.insertString_spec`: preserves `DynamicComTrie.Valid`, preserves `nodeStr` on all
  existing nodes, returns the exact `(splitRange, newRange)` descriptor for `O(|s|)` `des` updates,
  and runs in worst-case `O(|s| (log σ + 1))` time.
-/

public section

namespace Papers.arxiv_2407_17814

open Cslib.Algorithms.Lean.AhoCorasick
open Cslib.DataStructure

section InsertSplit

variable {α : Type} [LinearOrder α]

/-- Helper: Subcase 2b-ii of `insertAux` (`s` ends strictly inside compacted edge `(u, child)`). -/
private theorem insertAux_case2b_ii {S : List (List α)} {s : List α} {ct : DynamicComTrie α}
    {u child pos : ℕ} (hs_not : s ∉ S) (hV : ct.Valid S) (hu : u < ct.numNodes)
    (hpos : pos < s.length) (hu_eq : ct.nodeStr u = s.take pos)
    (hlk : BTree.lookup s[pos] (ct.edges u) = some child)
    (hs_lt : s.length < ct.depth child)
    (hs_pref : s <+: ct.nodeStr child) :
    let w := ct.numNodes
    let c := s[pos]
    let childArr := ct.strOf (ct.rep child)
    let chChar := childArr[s.length]?.getD c
    let wEdges := BTree.insert 2 chChar child .leaf
    let ct' : DynamicComTrie α := {
      numNodes := w + 1
      strOf := fun j => if j = S.length then s.toArray else ct.strOf j
      depth := fun x => if x = w then s.length else ct.depth x
      rep := fun x => if x = w then S.length else ct.rep x
      edges := fun x =>
        if x = w then wEdges
        else if x = u then BTree.insert 2 c w (ct.edges u)
        else ct.edges x
      strId := fun x => if x = w then some S.length else ct.strId x
      numEdges := ct.numEdges + 1
      totalStrLen := ct.totalStrLen + s.length
    }
    ct'.Valid (S ++ [s]) ∧
    (∀ v < ct.numNodes, ct'.nodeStr v = ct.nodeStr v) ∧
    ct'.nodeStr w = s ∧
    DesUpdateSpec S s ct' (some (pos, s.length, w)) none := by
  intro w c childArr chChar wEdges ct'
  obtain ⟨hch, hch_c, hch_mid⟩ := (hV.edges_spec u hu c child).mp hlk
  have hch_len : (ct.nodeStr child).length = ct.depth child := hV.length_nodeStr hch
  have hch_sz : s.length < childArr.size := lt_of_lt_of_le hs_lt (hV.depth_le child hch)
  have hch_char_eq : chChar = (ct.nodeStr child)[s.length]'(by omega) := by
    simp only [chChar, childArr, DynamicComTrie.nodeStr_eq_take,
      Array.getElem?_eq_getElem hch_sz, Option.getD_some, List.getElem_take, Array.getElem_toList]
  have hs_ch_ext : s ++ [chChar] <+: ct.nodeStr child := by
    have h1 := List.take_succ_eq_append_getElem (l := ct.nodeStr child) (i := s.length) (by omega)
    have htk : (ct.nodeStr child).take s.length = s := by
      obtain ⟨t, ht⟩ := hs_pref; rw [← ht]; simp
    rw [htk, ← hch_char_eq] at h1
    rw [← h1]; exact List.take_prefix (s.length + 1) _
  have huc_s : ct.nodeStr u ++ [c] <+: s := by
    rw [hu_eq]
    have h1 := List.take_succ_eq_append_getElem (l := s) (i := pos) hpos
    rw [← h1]; exact List.take_prefix (pos + 1) s
  have hu_s : ct.nodeStr u <+: s := (List.prefix_append _ _).trans huc_s
  have hs_not_com : ¬ IsComTrieNode S s := fun h => by
    rcases hch_mid s h hu_s hs_pref with h1 | h2
    · have := huc_s.length_le; rw [h1] at this; simp at this
    · have := congrArg List.length h2; omega
  have hs_node : IsNode S s := (hV.nodeStr_mem child hch).isNode.of_prefix hs_pref
  have hnode_eq : ∀ x, IsNode (S ++ [s]) x ↔ IsNode S x := fun x => by
    rw [isNode_append_iff]; exact ⟨fun h => h.elim id (fun hxs => hs_node.of_prefix hxs), Or.inl⟩
  have hcom_iff : ∀ z, IsComTrieNode (S ++ [s]) z ↔ IsComTrieNode S z ∨ z = s := fun z => by
    rw [isComTrieNode_append_iff]
    constructor
    · rintro (h | rfl | ⟨c₁, c₂, hne, h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr rfl
      · exact Or.inl (Or.inr (Or.inr (isTrieBranching_iff.mpr
          ⟨c₁, c₂, hne, h1, hs_node.of_prefix h2⟩)))
    · rintro (h | rfl)
      · exact Or.inl h
      · exact Or.inr (Or.inl rfl)
  have hstr_old : ∀ v < ct.numNodes, ct'.nodeStr v = ct.nodeStr v := by
    intro v hv
    by_cases hv0 : v = 0
    · subst hv0; simp [DynamicComTrie.nodeStr_eq_take, ct', w, Nat.ne_of_lt hv, hV.depth_root]
    · have hr := hV.rep_lt v hv hv0
      simp [DynamicComTrie.nodeStr_eq_take, ct', w, Nat.ne_of_lt hv, Nat.ne_of_lt hr]
  have hstr_w : ct'.nodeStr w = s := by simp [DynamicComTrie.nodeStr_eq_take, ct']
  have hwEdges_wf : BTree.IsWF 2 wEdges := btree_isWF_leaf.insert chChar child
  have hwEdges_sz : wEdges.size = 1 := by
    simp [wEdges, BTree.size_insert btree_isWF_leaf chChar child,
      BTree.lookup_leaf, BTree.size_leaf]
  have hsum_ed : ∑ v ∈ Finset.range (w + 1), (ct'.edges v).size = ct.numEdges + 1 := by
    rw [Finset.sum_range_succ, show (ct'.edges w).size = 1 by simp [ct', hwEdges_sz]]
    have hrest : ∑ v ∈ Finset.range w, (ct'.edges v).size =
        ∑ v ∈ Finset.range w, (ct.edges v).size := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvl : v < ct.numNodes := Finset.mem_range.mp hv
      by_cases hvu : v = u
      · subst hvu
        simp [ct', w, Nat.ne_of_lt hvl, BTree.size_insert (hV.edges_wf v hvl) c w,
          show BTree.lookup c (ct.edges v) = some child from hlk]
      · simp [ct', w, Nat.ne_of_lt hvl, hvu]
    rw [hrest, hV.numEdges_eq]
  have hV' : ct'.Valid (S ++ [s]) := {
    numNodes_pos := by simp [ct']
    depth_root := by simp [ct', w, Nat.ne_of_lt hV.numNodes_pos, hV.depth_root]
    strOf_eq := fun j hj => by
      simp only [List.length_append, List.length_singleton] at hj
      by_cases hlt : j < S.length
      · simp [ct', Nat.ne_of_lt hlt, hV.strOf_eq j hlt, List.getElem_append_left hlt]
      · have hjeq : j = S.length := by omega
        subst hjeq; simp [ct']
    rep_lt := fun v hv hv0 => by
      simp only [ct', List.length_append, List.length_singleton] at hv ⊢
      by_cases hvw : v = w
      · subst hvw; simp
      · simp only [hvw, ↓reduceIte]; have := hV.rep_lt v (by omega) hv0; omega
    depth_le := fun v hv => by
      simp only [ct'] at hv ⊢
      by_cases hvw : v = w
      · subst hvw; simp
      · simp only [hvw, ↓reduceIte]
        by_cases hv0 : v = 0
        · subst hv0; simp [hV.depth_root]
        · have hr := hV.rep_lt v (by omega) hv0
          simp [Nat.ne_of_lt hr, hV.depth_le v (by omega)]
    nodeStr_mem := fun v hv => by
      simp only [ct'] at hv
      by_cases hlt : v < ct.numNodes
      · rw [hstr_old v hlt]; exact (hcom_iff _).mpr (Or.inl (hV.nodeStr_mem v hlt))
      · have hveq : v = w := by omega
        subst hveq; rw [hstr_w]; exact (hcom_iff _).mpr (Or.inr rfl)
    nodeStr_inj := fun v₁ hv₁ v₂ hv₂ heq => by
      simp only [ct'] at hv₁ hv₂
      by_cases h1 : v₁ < ct.numNodes <;> by_cases h2 : v₂ < ct.numNodes
      · rw [hstr_old v₁ h1, hstr_old v₂ h2] at heq; exact hV.nodeStr_inj v₁ h1 v₂ h2 heq
      · have hv2 : v₂ = w := by omega
        subst hv2; rw [hstr_old v₁ h1, hstr_w] at heq
        exact absurd (heq ▸ hV.nodeStr_mem v₁ h1) hs_not_com
      · have hv1 : v₁ = w := by omega
        subst hv1; rw [hstr_old v₂ h2, hstr_w] at heq
        exact absurd (heq.symm ▸ hV.nodeStr_mem v₂ h2) hs_not_com
      · omega
    nodeStr_surj := fun z hz => by
      rcases (hcom_iff z).mp hz with hzS | rfl
      · obtain ⟨v, hv, hv_eq⟩ := hV.nodeStr_surj z hzS
        exact ⟨v, by simp [ct']; omega, (hstr_old v hv).trans hv_eq⟩
      · exact ⟨w, by simp [ct'], hstr_w⟩
    edges_wf := fun v hv => by
      simp only [ct'] at hv ⊢
      by_cases hvw : v = w
      · subst hvw; simp only [↓reduceIte]; exact hwEdges_wf
      · simp only [hvw, ↓reduceIte]
        by_cases hvu : v = u
        · subst hvu; simp only [↓reduceIte]; exact (hV.edges_wf v hu).insert c w
        · simp only [hvu, ↓reduceIte]; exact hV.edges_wf v (by omega)
    edges_spec := fun v hv b t => by
      simp only [ct'] at hv ⊢
      by_cases hvw : v = w
      · subst hvw
        simp only [↓reduceIte, wEdges, BTree.lookup_insert btree_isWF_leaf chChar b child,
          BTree.lookup_leaf]
        by_cases hb : b = chChar
        · subst hb
          simp only [↓reduceIte, Option.some.injEq]
          constructor
          · rintro rfl
            refine ⟨by omega, by rw [hstr_w, hstr_old child hch]; exact hs_ch_ext,
              fun z hz h1 h2 => ?_⟩
            rw [hstr_w] at h1 ⊢; rw [hstr_old child hch] at h2 ⊢
            rcases (hcom_iff z).mp hz with hzS | rfl
            · rcases hch_mid z hzS (hu_s.trans h1) h2 with hz_u | hz_ch
              · have := h1.length_le; rw [hz_u] at this
                have := huc_s.length_le; simp at this; omega
              · exact Or.inr hz_ch
            · exact Or.inl rfl
          · rintro ⟨ht, hp, hm⟩
            rw [hstr_w] at hp
            have htl : t < ct.numNodes := by
              by_contra hge; have hteq : t = w := by omega
              subst hteq; rw [hstr_w] at hp; have := hp.length_le; simp at this
            rw [hstr_old t htl] at hp
            have hch_t : ct.nodeStr child <+: ct.nodeStr t :=
              child_prefix_of_comTrie hV hu hlk (hV.nodeStr_mem t htl)
                (huc_s.trans ((List.prefix_append s [chChar]).trans hp))
            rcases hm (ct.nodeStr child) ((hcom_iff _).mpr (Or.inl (hV.nodeStr_mem child hch)))
                (by rw [hstr_w]; exact hs_pref) (by rw [hstr_old t htl]; exact hch_t) with h1 | h2
            · rw [hstr_w] at h1; exact absurd (h1 ▸ hV.nodeStr_mem child hch) hs_not_com
            · rw [hstr_old t htl] at h2; exact hV.nodeStr_inj child hch t htl h2
        · simp only [hb, ↓reduceIte, reduceCtorEq, false_iff, not_and]
          intro ht hp _
          rw [hstr_w] at hp
          have htl : t < ct.numNodes := by
            by_contra hge; have hteq : t = w := by omega
            subst hteq; rw [hstr_w] at hp; have := hp.length_le; simp at this
          rw [hstr_old t htl] at hp
          have hch_t : ct.nodeStr child <+: ct.nodeStr t :=
            child_prefix_of_comTrie hV hu hlk (hV.nodeStr_mem t htl)
              (huc_s.trans ((List.prefix_append s [b]).trans hp))
          have h1 := hs_ch_ext.trans hch_t
          obtain ⟨r₁, hr₁⟩ := hp; obtain ⟨r₂, hr₂⟩ := h1
          have hget : (s ++ [b] ++ r₁)[s.length]? = (s ++ [chChar] ++ r₂)[s.length]? := by
            rw [hr₁, hr₂]
          exact hb (by simpa [List.append_assoc] using hget)
      · have hv_lt : v < ct.numNodes := by omega
        simp only [hvw, ↓reduceIte]
        by_cases hvu : v = u
        · subst hvu
          simp only [↓reduceIte, BTree.lookup_insert (hV.edges_wf v hv_lt) c b w]
          by_cases hbc : b = c
          · subst hbc
            simp only [↓reduceIte, Option.some.injEq]
            constructor
            · rintro rfl
              refine ⟨by omega, by rw [hstr_old v hv_lt, hstr_w]; exact huc_s,
                fun z hz h1 h2 => ?_⟩
              rw [hstr_old v hv_lt] at h1 ⊢; rw [hstr_w] at h2 ⊢
              rcases (hcom_iff z).mp hz with hzS | rfl
              · rcases hch_mid z hzS h1 (h2.trans hs_pref) with hz_u | hz_ch
                · exact Or.inl hz_u
                · have := h2.length_le; rw [hz_ch, hch_len] at this; omega
              · exact Or.inr rfl
            · rintro ⟨ht, hp, hm⟩
              by_cases htl : t < ct.numNodes
              · rw [hstr_old v hv_lt, hstr_old t htl] at hp
                have hch_t : ct.nodeStr child <+: ct.nodeStr t :=
                  child_prefix_of_comTrie hV hv_lt hlk (hV.nodeStr_mem t htl) hp
                rcases hm s ((hcom_iff s).mpr (Or.inr rfl))
                    (by rw [hstr_old v hv_lt]; exact hu_s)
                    (by rw [hstr_old t htl]; exact hs_pref.trans hch_t) with h1 | h2
                · rw [hstr_old v hv_lt] at h1
                  have := huc_s.length_le; rw [h1] at this; simp at this
                · rw [hstr_old t htl] at h2
                  exact absurd (h2.symm ▸ hV.nodeStr_mem t htl) hs_not_com
              · omega
          · simp only [hbc, ↓reduceIte]
            rw [hV.edges_spec v hv_lt b t]
            constructor
            · rintro ⟨ht, hp, hm⟩
              refine ⟨by omega, by rwa [hstr_old v hv_lt, hstr_old t ht], fun z hz h1 h2 => ?_⟩
              rw [hstr_old v hv_lt] at h1 ⊢; rw [hstr_old t ht] at h2 ⊢
              rcases (hcom_iff z).mp hz with hzS | rfl
              · exact hm z hzS h1 h2
              · exfalso
                obtain ⟨r₁, hr₁⟩ := hp; obtain ⟨r₂, hr₂⟩ := huc_s.trans h2
                have hget : (ct.nodeStr v ++ [b] ++ r₁)[(ct.nodeStr v).length]? =
                    (ct.nodeStr v ++ [c] ++ r₂)[(ct.nodeStr v).length]? := by rw [hr₁, hr₂]
                exact hbc (by simpa [List.append_assoc] using hget)
            · rintro ⟨ht, hp, hm⟩
              have htl : t < ct.numNodes := by
                by_contra hge; have hteq : t = w := by omega
                subst hteq; rw [hstr_old v hv_lt, hstr_w] at hp
                obtain ⟨r₁, hr₁⟩ := hp; obtain ⟨r₂, hr₂⟩ := huc_s
                have hget : (ct.nodeStr v ++ [b] ++ r₁)[(ct.nodeStr v).length]? =
                    (ct.nodeStr v ++ [c] ++ r₂)[(ct.nodeStr v).length]? := by rw [hr₁, hr₂]
                exact hbc (by simpa [List.append_assoc] using hget)
              refine ⟨htl, by rwa [← hstr_old v hv_lt, ← hstr_old t htl], fun z hz h1 h2 => ?_⟩
              rw [← hstr_old v hv_lt] at h1 ⊢; rw [← hstr_old t htl] at h2 ⊢
              exact hm z ((hcom_iff z).mpr (Or.inl hz)) h1 h2
        · simp only [hvu, ↓reduceIte]
          rw [hV.edges_spec v hv_lt b t]
          constructor
          · rintro ⟨ht, hp, hm⟩
            refine ⟨by omega, by rwa [hstr_old v hv_lt, hstr_old t ht], fun z hz h1 h2 => ?_⟩
            rw [hstr_old v hv_lt] at h1 ⊢; rw [hstr_old t ht] at h2 ⊢
            rcases (hcom_iff z).mp hz with hzS | rfl
            · exact hm z hzS h1 h2
            · exfalso
              have hvu_p : ct.nodeStr v <+: ct.nodeStr u := by
                have hlen : (ct.nodeStr v).length ≤ (ct.nodeStr u).length := by
                  by_contra hgt
                  have h1' : ct.nodeStr u <+: ct.nodeStr v :=
                    List.prefix_of_prefix_length_le hu_s h1 (by omega)
                  rcases hch_mid (ct.nodeStr v) (hV.nodeStr_mem v hv_lt) h1' (h1.trans hs_pref)
                    with heq | heq
                  · have := congrArg List.length heq; omega
                  · have := h1.length_le; rw [heq, hch_len] at this; omega
                exact List.prefix_of_prefix_length_le h1 hu_s hlen
              rcases hm (ct.nodeStr u) (hV.nodeStr_mem u hu) hvu_p (hu_s.trans h2) with heq | heq
              · exact hvu (hV.nodeStr_inj v hv_lt u hu heq.symm)
              · have := h2.length_le; rw [← heq] at this
                have := huc_s.length_le; simp at this; omega
          · rintro ⟨ht, hp, hm⟩
            have htl : t < ct.numNodes := by
              by_contra hge; have hteq : t = w := by omega
              subst hteq; rw [hstr_old v hv_lt, hstr_w] at hp
              have hvs : ct.nodeStr v <+: s := (List.prefix_append _ _).trans hp
              have hvu_p : ct.nodeStr v <+: ct.nodeStr u := by
                have hlen : (ct.nodeStr v).length ≤ (ct.nodeStr u).length := by
                  by_contra hgt
                  have h1' : ct.nodeStr u <+: ct.nodeStr v :=
                    List.prefix_of_prefix_length_le hu_s hvs (by omega)
                  rcases hch_mid (ct.nodeStr v) (hV.nodeStr_mem v hv_lt) h1' (hvs.trans hs_pref)
                    with heq | heq
                  · have := congrArg List.length heq; omega
                  · have := hvs.length_le; rw [heq, hch_len] at this; omega
                exact List.prefix_of_prefix_length_le hvs hu_s hlen
              rcases hm (ct.nodeStr u) ((hcom_iff _).mpr (Or.inl (hV.nodeStr_mem u hu)))
                  (by rw [hstr_old v hv_lt]; exact hvu_p) (by rw [hstr_w]; exact hu_s) with h1 | h2
              · rw [hstr_old v hv_lt] at h1; exact hvu (hV.nodeStr_inj v hv_lt u hu h1.symm)
              · rw [hstr_w] at h2; exact hs_not_com (h2 ▸ hV.nodeStr_mem u hu)
            refine ⟨htl, by rwa [← hstr_old v hv_lt, ← hstr_old t htl], fun z hz h1 h2 => ?_⟩
            rw [← hstr_old v hv_lt] at h1 ⊢; rw [← hstr_old t htl] at h2 ⊢
            exact hm z ((hcom_iff z).mpr (Or.inl hz)) h1 h2
    strId_spec := fun v hv j => by
      simp only [ct', List.length_append, List.length_singleton] at hv ⊢
      by_cases hvw : v = w
      · subst hvw
        simp only [↓reduceIte, Option.some.injEq]
        rw [hstr_w]
        constructor
        · rintro rfl; exact ⟨by omega, by simp⟩
        · rintro ⟨hj, heq⟩
          by_cases hlt : j < S.length
          · rw [List.getElem_append_left hlt] at heq
            exact absurd (heq ▸ List.getElem_mem hlt) hs_not
          · omega
      · have hv_lt : v < ct.numNodes := by omega
        simp only [hvw, ↓reduceIte]
        rw [hV.strId_spec v hv_lt j, hstr_old v hv_lt]
        constructor
        · rintro ⟨hj, heq⟩; exact ⟨by omega, by rw [List.getElem_append_left hj]; exact heq⟩
        · rintro ⟨hj, heq⟩
          by_cases hlt : j < S.length
          · rw [List.getElem_append_left hlt] at heq; exact ⟨hlt, heq⟩
          · have hjeq : j = S.length := by omega
            subst hjeq; simp only [List.getElem_append_right le_rfl, Nat.sub_self,
              List.getElem_singleton] at heq
            exact absurd (heq ▸ hV.nodeStr_mem v hv_lt) hs_not_com
    numEdges_eq := hsum_ed.symm
    totalStrLen_eq := by
      simp only [ct', hV.totalStrLen_eq, totalLen_append, totalLen_cons, totalLen_nil, Nat.add_zero]
  }
  refine ⟨hV', hstr_old, hstr_w,
    fun lo hi wn h => by simp only [Option.some.injEq, Prod.mk.injEq] at h
                         obtain ⟨rfl, rfl, rfl⟩ := h
                         exact ⟨hpos, le_rfl, by simp [ct'], by simp [hstr_w]⟩,
    by simp, by simp, fun x hx => ?_⟩
  refine ⟨?_, by simp, ?_⟩
  · intro lo hi wn h hx_tk hgt hle
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [hstr_w]
    have hxs : x <+: s := hx_tk ▸ List.take_prefix x.length s
    refine (eq_des ((hcom_iff s).mpr (Or.inr rfl)) hxs fun z hz hxz => ?_).symm
    rcases (hcom_iff z).mp hz with hzS | rfl
    · have huc_x : ct.nodeStr u ++ [c] <+: x :=
        List.prefix_of_prefix_length_le huc_s hxs
          (by rw [hu_eq]; simp [Nat.min_eq_left (Nat.le_of_lt hpos)]; omega)
      have hch_z : ct.nodeStr child <+: z := child_prefix_of_comTrie hV hu hlk hzS (huc_x.trans hxz)
      exact le_trans hs_pref.length_le hch_z.length_le
    · exact le_rfl
  · intro hnot_sp _
    have hnsp := hnot_sp pos s.length w rfl
    have hxS : IsNode S x := (hnode_eq x).mp hx
    refine ⟨hxS, (eq_des ((hcom_iff _).mpr (Or.inl (des_mem_comTrieNodes hxS))) (prefix_des hxS)
      fun z hz hxz => ?_).symm⟩
    rcases (hcom_iff z).mp hz with hzS | hzs
    · exact (des_prefix_of_comTrie hzS hxz).length_le
    · rw [hzs] at hxz ⊢
      have hx_tk : x = s.take x.length := by obtain ⟨t, ht⟩ := hxz; rw [← ht]; simp
      have hle : x.length ≤ pos := by
        have := hxz.length_le; by_contra hgt; exact hnsp ⟨hx_tk, by omega, this⟩
      have hxu : x <+: ct.nodeStr u := by
        rw [hu_eq]; exact List.prefix_of_prefix_length_le hxz (List.take_prefix pos s)
          (by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hpos)]; omega)
      exact le_trans (des_prefix_of_comTrie (hV.nodeStr_mem u hu) hxu).length_le hu_s.length_le

/-- Helper: Subcase 2b-iii of `insertAux` (`s` diverges from `(u, child)` at
`pos < lcp < min |s| dChild`). -/
private theorem insertAux_case2b_iii {S : List (List α)} {s : List α} {ct : DynamicComTrie α}
    {u child pos lcp : ℕ} (hs_not : s ∉ S) (hV : ct.Valid S) (hu : u < ct.numNodes)
    (hpos : pos < lcp) (hlcp_s : lcp < s.length) (hlcp_ch : lcp < ct.depth child)
    (hu_eq : ct.nodeStr u = s.take pos)
    (hlk : BTree.lookup s[pos] (ct.edges u) = some child)
    (hlcp_eq : s.take lcp = (ct.nodeStr child).take lcp)
    (hlcp_ne : s[lcp] ≠ (ct.strOf (ct.rep child))[lcp]'(lt_of_lt_of_le hlcp_ch (hV.depth_le child
      ((hV.edges_spec u hu s[pos] child).mp hlk).1))) :
    let w := ct.numNodes
    let leaf := w + 1
    let c := s[pos]
    let childArr := ct.strOf (ct.rep child)
    let chChar := childArr[lcp]?.getD c
    let sChar := s[lcp]
    let wEdges := BTree.insert 2 sChar leaf (BTree.insert 2 chChar child .leaf)
    let ct' : DynamicComTrie α := {
      numNodes := leaf + 1
      strOf := fun j => if j = S.length then s.toArray else ct.strOf j
      depth := fun x => if x = leaf then s.length else if x = w then lcp else ct.depth x
      rep := fun x => if x = leaf then S.length else if x = w then S.length else ct.rep x
      edges := fun x =>
        if x = leaf then .leaf
        else if x = w then wEdges
        else if x = u then BTree.insert 2 c w (ct.edges u)
        else ct.edges x
      strId := fun x => if x = leaf then some S.length else if x = w then none else ct.strId x
      numEdges := ct.numEdges + 2
      totalStrLen := ct.totalStrLen + s.length
    }
    ct'.Valid (S ++ [s]) ∧
    (∀ v < ct.numNodes, ct'.nodeStr v = ct.nodeStr v) ∧
    ct'.nodeStr leaf = s ∧
    DesUpdateSpec S s ct' (some (pos, lcp, w)) (some (lcp, s.length, leaf)) := by
  intro w leaf c childArr chChar sChar wEdges ct'
  obtain ⟨hch, hch_c, hch_mid⟩ := (hV.edges_spec u hu c child).mp hlk
  have hch_len : (ct.nodeStr child).length = ct.depth child := hV.length_nodeStr hch
  have hch_sz : lcp < childArr.size := lt_of_lt_of_le hlcp_ch (hV.depth_le child hch)
  have hch_char_def : chChar = childArr[lcp] := by
    simp only [chChar, Array.getElem?_eq_getElem hch_sz, Option.getD_some]
  have hch_char_eq : chChar = (ct.nodeStr child)[lcp]'(by omega) := by
    rw [hch_char_def]
    simp only [childArr, DynamicComTrie.nodeStr_eq_take, List.getElem_take, Array.getElem_toList]
  have hne_chars : sChar ≠ chChar := by rw [hch_char_def]; exact hlcp_ne
  set wStr := s.take lcp
  have hwStr_len : wStr.length = lcp := by simp [wStr, Nat.le_of_lt hlcp_s]
  have hw_pref_ch : wStr <+: ct.nodeStr child := by
    rw [show wStr = (ct.nodeStr child).take lcp from hlcp_eq]; exact List.take_prefix lcp _
  have hw_pref_s : wStr <+: s := List.take_prefix lcp s
  have hw_ch_ext : wStr ++ [chChar] <+: ct.nodeStr child := by
    have h1 := List.take_succ_eq_append_getElem (l := ct.nodeStr child) (i := lcp) (by omega)
    rw [← hlcp_eq, ← hch_char_eq] at h1
    rw [← h1]; exact List.take_prefix (lcp + 1) _
  have hw_s_ext : wStr ++ [sChar] <+: s := by
    have h1 := List.take_succ_eq_append_getElem (l := s) (i := lcp) hlcp_s
    rw [← h1]; exact List.take_prefix (lcp + 1) s
  have huc_w : ct.nodeStr u ++ [c] <+: wStr := by
    rw [hu_eq]
    have h1 := List.take_succ_eq_append_getElem (l := s) (i := pos) (by omega)
    rw [← h1]
    exact List.prefix_of_prefix_length_le (List.take_prefix (pos + 1) s) hw_pref_s
      (by simp [hwStr_len]; omega)
  have hu_w : ct.nodeStr u <+: wStr := (List.prefix_append _ _).trans huc_w
  have huc_s : ct.nodeStr u ++ [c] <+: s := huc_w.trans hw_pref_s
  have hno_s_ext : ∀ x, IsNode S x → ¬ (wStr ++ [sChar] <+: x) := by
    intro x hx hwsx
    have hch_dx : ct.nodeStr child <+: des S x :=
      child_prefix_of_comTrie hV hu hlk (des_mem_comTrieNodes hx)
        (huc_w.trans ((List.prefix_append wStr [sChar]).trans (hwsx.trans (prefix_des hx))))
    have h1 := hw_ch_ext.trans hch_dx
    have h2 := hwsx.trans (prefix_des hx)
    obtain ⟨r₁, hr₁⟩ := h2; obtain ⟨r₂, hr₂⟩ := h1
    have hget : (wStr ++ [sChar] ++ r₁)[wStr.length]? = (wStr ++ [chChar] ++ r₂)[wStr.length]? := by
      rw [hr₁, hr₂]
    exact hne_chars (by simpa [List.append_assoc] using hget)
  have hw_not_com : ¬ IsComTrieNode S wStr := fun h => by
    rcases hch_mid wStr h hu_w hw_pref_ch with h1 | h2
    · have := huc_w.length_le; rw [h1] at this; simp at this
    · have := congrArg List.length h2; rw [hwStr_len, hch_len] at this; omega
  have hs_not_com : ¬ IsComTrieNode S s := fun h => hno_s_ext s h.isNode hw_s_ext
  have hw_ne_s : wStr ≠ s := fun h => by
    have := congrArg List.length h; rw [hwStr_len] at this; omega
  have hcom_iff : ∀ z, IsComTrieNode (S ++ [s]) z ↔ IsComTrieNode S z ∨ z = wStr ∨ z = s := by
    intro z
    rw [isComTrieNode_append_iff]
    constructor
    · rintro (h | rfl | ⟨c₁, c₂, hne, h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inr rfl)
      · have hz_s : z <+: s := (List.prefix_append z [c₂]).trans h2
        by_cases hlt : z.length < lcp
        · have hzc2 : z ++ [c₂] <+: wStr :=
            List.prefix_of_prefix_length_le h2 hw_pref_s (by simp [hwStr_len]; omega)
          exact Or.inl (Or.inr (Or.inr (isTrieBranching_iff.mpr ⟨c₁, c₂, hne, h1,
            (hV.nodeStr_mem child hch).isNode.of_prefix (hzc2.trans hw_pref_ch)⟩)))
        · by_cases heq : z.length = lcp
          · exact Or.inr (Or.inl
              ((List.prefix_of_prefix_length_le hz_s hw_pref_s (by omega)).eq_of_length (by omega)))
          · exfalso
            have hws_z : wStr ++ [sChar] <+: z :=
              List.prefix_of_prefix_length_le hw_s_ext hz_s (by simp [hwStr_len]; omega)
            exact hno_s_ext _ h1 (hws_z.trans (List.prefix_append z [c₁]))
    · rintro (h | rfl | rfl)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨chChar, sChar, hne_chars.symm,
          (hV.nodeStr_mem child hch).isNode.of_prefix hw_ch_ext, hw_s_ext⟩)
      · exact Or.inr (Or.inl rfl)
  have hstr_old : ∀ v < ct.numNodes, ct'.nodeStr v = ct.nodeStr v := by
    intro v hv
    by_cases hv0 : v = 0
    · subst hv0
      simp [DynamicComTrie.nodeStr_eq_take, ct', leaf, w, show 0 ≠ w by omega, hV.depth_root]
    · have hr := hV.rep_lt v hv hv0
      simp [DynamicComTrie.nodeStr_eq_take, ct', leaf, w, show v ≠ leaf by omega,
        show v ≠ w by omega, Nat.ne_of_lt hr]
  have hstr_w : ct'.nodeStr w = wStr := by
    simp [DynamicComTrie.nodeStr_eq_take, ct', show w ≠ leaf by omega, wStr]
  have hstr_leaf : ct'.nodeStr leaf = s := by simp [DynamicComTrie.nodeStr_eq_take, ct']
  have hw1_wf : BTree.IsWF 2 (BTree.insert 2 chChar child .leaf) :=
    btree_isWF_leaf.insert chChar child
  have hwEdges_wf : BTree.IsWF 2 wEdges := hw1_wf.insert sChar leaf
  have hwEdges_lk : ∀ b, BTree.lookup b wEdges =
      if b = sChar then some leaf else if b = chChar then some child else none := fun b => by
    simp only [wEdges, BTree.lookup_insert hw1_wf sChar b leaf,
      BTree.lookup_insert btree_isWF_leaf chChar b child, BTree.lookup_leaf]
  have hwEdges_sz : wEdges.size = 2 := by
    have h1 : (BTree.insert 2 chChar child (.leaf : BTree α ℕ)).size = 1 := by
      simp [BTree.size_insert btree_isWF_leaf chChar child, BTree.lookup_leaf, BTree.size_leaf]
    have h2 : BTree.lookup sChar (BTree.insert 2 chChar child .leaf) = none := by
      simp [BTree.lookup_insert btree_isWF_leaf chChar sChar child, hne_chars, BTree.lookup_leaf]
    simp [wEdges, BTree.size_insert hw1_wf sChar leaf, h2, h1]
  have hsum_ed : ∑ v ∈ Finset.range (leaf + 1), (ct'.edges v).size = ct.numEdges + 2 := by
    rw [Finset.sum_range_succ, show (ct'.edges leaf).size = 0 by simp [ct', BTree.size_leaf],
      Nat.add_zero, show leaf = w + 1 from rfl, Finset.sum_range_succ,
      show (ct'.edges w).size = 2 by simp [ct', show w ≠ leaf by omega, hwEdges_sz]]
    have hrest : ∑ v ∈ Finset.range w, (ct'.edges v).size =
        ∑ v ∈ Finset.range w, (ct.edges v).size := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvl : v < ct.numNodes := Finset.mem_range.mp hv
      by_cases hvu : v = u
      · subst hvu
        simp [ct', leaf, w, show v ≠ leaf by omega, Nat.ne_of_lt hvl,
          BTree.size_insert (hV.edges_wf v hvl) c w,
          show BTree.lookup c (ct.edges v) = some child from hlk]
      · simp [ct', leaf, w, show v ≠ leaf by omega, Nat.ne_of_lt hvl, hvu]
    rw [hrest, hV.numEdges_eq]
  have hV' : ct'.Valid (S ++ [s]) := {
    numNodes_pos := by simp [ct']
    depth_root := by
      simp [ct', leaf, w, show 0 ≠ w by omega, hV.depth_root]
    strOf_eq := fun j hj => by
      simp only [List.length_append, List.length_singleton] at hj
      by_cases hlt : j < S.length
      · simp [ct', Nat.ne_of_lt hlt, hV.strOf_eq j hlt, List.getElem_append_left hlt]
      · have hjeq : j = S.length := by omega
        subst hjeq; simp [ct']
    rep_lt := fun v hv hv0 => by
      simp only [ct', List.length_append, List.length_singleton] at hv ⊢
      by_cases hvl : v = leaf
      · subst hvl; simp
      · by_cases hvw : v = w
        · subst hvw; simp [show w ≠ leaf by omega]
        · simp only [hvl, hvw, ↓reduceIte]; have := hV.rep_lt v (by omega) hv0; omega
    depth_le := fun v hv => by
      simp only [ct'] at hv ⊢
      by_cases hvl : v = leaf
      · subst hvl; simp
      · by_cases hvw : v = w
        · subst hvw; simp [show w ≠ leaf by omega, Nat.le_of_lt hlcp_s]
        · simp only [hvl, hvw, ↓reduceIte]
          by_cases hv0 : v = 0
          · subst hv0; simp [hV.depth_root]
          · have hr := hV.rep_lt v (by omega) hv0
            simp [Nat.ne_of_lt hr, hV.depth_le v (by omega)]
    nodeStr_mem := fun v hv => by
      simp only [ct'] at hv
      by_cases hlt : v < ct.numNodes
      · rw [hstr_old v hlt]; exact (hcom_iff _).mpr (Or.inl (hV.nodeStr_mem v hlt))
      · by_cases hvw : v = w
        · subst hvw; rw [hstr_w]; exact (hcom_iff _).mpr (Or.inr (Or.inl rfl))
        · have hvl : v = leaf := by omega
          subst hvl; rw [hstr_leaf]; exact (hcom_iff _).mpr (Or.inr (Or.inr rfl))
    nodeStr_inj := fun v₁ hv₁ v₂ hv₂ heq => by
      simp only [ct'] at hv₁ hv₂
      by_cases h1 : v₁ < ct.numNodes <;> by_cases h2 : v₂ < ct.numNodes
      · rw [hstr_old v₁ h1, hstr_old v₂ h2] at heq; exact hV.nodeStr_inj v₁ h1 v₂ h2 heq
      · by_cases h2w : v₂ = w
        · subst h2w; rw [hstr_old v₁ h1, hstr_w] at heq
          exact absurd (heq ▸ hV.nodeStr_mem v₁ h1) hw_not_com
        · have h2l : v₂ = leaf := by omega
          subst h2l; rw [hstr_old v₁ h1, hstr_leaf] at heq
          exact absurd (heq ▸ hV.nodeStr_mem v₁ h1) hs_not_com
      · by_cases h1w : v₁ = w
        · subst h1w; rw [hstr_old v₂ h2, hstr_w] at heq
          exact absurd (heq.symm ▸ hV.nodeStr_mem v₂ h2) hw_not_com
        · have h1l : v₁ = leaf := by omega
          subst h1l; rw [hstr_old v₂ h2, hstr_leaf] at heq
          exact absurd (heq.symm ▸ hV.nodeStr_mem v₂ h2) hs_not_com
      · by_cases h1w : v₁ = w <;> by_cases h2w : v₂ = w
        · omega
        · have h2l : v₂ = leaf := by omega
          subst h1w; subst h2l; rw [hstr_w, hstr_leaf] at heq; exact absurd heq hw_ne_s
        · have h1l : v₁ = leaf := by omega
          subst h2w; subst h1l; rw [hstr_w, hstr_leaf] at heq; exact absurd heq.symm hw_ne_s
        · omega
    nodeStr_surj := fun z hz => by
      rcases (hcom_iff z).mp hz with hzS | rfl | rfl
      · obtain ⟨v, hv, hv_eq⟩ := hV.nodeStr_surj z hzS
        exact ⟨v, by simp [ct']; omega, (hstr_old v hv).trans hv_eq⟩
      · exact ⟨w, by simp [ct', leaf], hstr_w⟩
      · exact ⟨leaf, by simp [ct'], hstr_leaf⟩
    edges_wf := fun v hv => by
      simp only [ct'] at hv ⊢
      by_cases hvl : v = leaf
      · subst hvl; simp only [↓reduceIte]; exact btree_isWF_leaf
      · by_cases hvw : v = w
        · subst hvw; simp only [hvl, ↓reduceIte]; exact hwEdges_wf
        · simp only [hvl, hvw, ↓reduceIte]
          by_cases hvu : v = u
          · subst hvu; simp only [↓reduceIte]; exact (hV.edges_wf v hu).insert c w
          · simp only [hvu, ↓reduceIte]; exact hV.edges_wf v (by omega)
    edges_spec := fun v hv b t => by
      simp only [ct'] at hv ⊢
      by_cases hvl : v = leaf
      · subst hvl
        simp only [↓reduceIte, BTree.lookup_leaf, reduceCtorEq, false_iff, not_and]
        intro ht hp _
        rw [hstr_leaf] at hp
        by_cases htl : t < ct.numNodes
        · rw [hstr_old t htl] at hp
          exact hno_s_ext _ (hV.nodeStr_mem t htl).isNode
            (hw_s_ext.trans ((List.prefix_append s [b]).trans hp))
        · by_cases htw : t = w
          · subst htw; rw [hstr_w] at hp
            have := hp.length_le; rw [hwStr_len] at this; simp at this; omega
          · have ht_eq : t = leaf := by omega
            subst ht_eq; rw [hstr_leaf] at hp; have := hp.length_le; simp at this
      · by_cases hvw : v = w
        · subst hvw
          simp only [hvl, ↓reduceIte, hwEdges_lk b]
          by_cases hbs : b = sChar
          · subst hbs
            simp only [↓reduceIte, Option.some.injEq]
            constructor
            · rintro rfl
              refine ⟨by omega, by rw [hstr_w, hstr_leaf]; exact hw_s_ext, fun z hz h1 h2 => ?_⟩
              rw [hstr_w] at h1 ⊢; rw [hstr_leaf] at h2 ⊢
              rcases (hcom_iff z).mp hz with hzS | rfl | rfl
              · left
                by_contra hne
                have hlt : wStr.length < z.length :=
                  lt_of_le_of_ne h1.length_le fun h => hne (h1.eq_of_length h).symm
                exact hno_s_ext z hzS.isNode
                  (List.prefix_of_prefix_length_le hw_s_ext h2 (by simp; omega))
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro ⟨ht, hp, _⟩
              rw [hstr_w] at hp
              by_cases htl : t < ct.numNodes
              · rw [hstr_old t htl] at hp
                exact absurd hp (hno_s_ext _ (hV.nodeStr_mem t htl).isNode)
              · by_cases htw : t = w
                · subst htw; rw [hstr_w] at hp; have := hp.length_le; simp at this
                · omega
          · simp only [hbs, ↓reduceIte]
            by_cases hbc : b = chChar
            · subst hbc
              simp only [↓reduceIte, Option.some.injEq]
              constructor
              · rintro rfl
                refine ⟨by omega, by rw [hstr_w, hstr_old child hch]; exact hw_ch_ext,
                  fun z hz h1 h2 => ?_⟩
                rw [hstr_w] at h1 ⊢; rw [hstr_old child hch] at h2 ⊢
                rcases (hcom_iff z).mp hz with hzS | rfl | rfl
                · rcases hch_mid z hzS (hu_w.trans h1) h2 with hz_u | hz_ch
                  · have := h1.length_le; rw [hz_u] at this
                    have := huc_w.length_le; simp at this; omega
                  · exact Or.inr hz_ch
                · exact Or.inl rfl
                · exfalso; exact hno_s_ext _ (hV.nodeStr_mem child hch).isNode (hw_s_ext.trans h2)
              · rintro ⟨ht, hp, hm⟩
                rw [hstr_w] at hp
                by_cases htl : t < ct.numNodes
                · rw [hstr_old t htl] at hp
                  have hch_t : ct.nodeStr child <+: ct.nodeStr t :=
                    child_prefix_of_comTrie hV hu hlk (hV.nodeStr_mem t htl)
                      (huc_w.trans ((List.prefix_append wStr [chChar]).trans hp))
                  rcases hm (ct.nodeStr child)
                      ((hcom_iff _).mpr (Or.inl (hV.nodeStr_mem child hch)))
                      (by rw [hstr_w]; exact hw_pref_ch) (by rw [hstr_old t htl]; exact hch_t)
                    with h1 | h2
                  · rw [hstr_w] at h1; exact absurd (h1 ▸ hV.nodeStr_mem child hch) hw_not_com
                  · rw [hstr_old t htl] at h2; exact hV.nodeStr_inj child hch t htl h2
                · by_cases htw : t = w
                  · subst htw; rw [hstr_w] at hp; have := hp.length_le; simp at this
                  · have hteq : t = leaf := by omega
                    subst hteq; rw [hstr_leaf] at hp
                    obtain ⟨r₁, hr₁⟩ := hp; obtain ⟨r₂, hr₂⟩ := hw_s_ext
                    have hget : (wStr ++ [chChar] ++ r₁)[wStr.length]? =
                        (wStr ++ [sChar] ++ r₂)[wStr.length]? := by rw [hr₁, hr₂]
                    exact absurd (by simpa [List.append_assoc] using hget) hbs
            · simp only [hbc, ↓reduceIte, reduceCtorEq, false_iff, not_and]
              intro ht hp _
              rw [hstr_w] at hp
              by_cases htl : t < ct.numNodes
              · rw [hstr_old t htl] at hp
                have hch_t : ct.nodeStr child <+: ct.nodeStr t :=
                  child_prefix_of_comTrie hV hu hlk (hV.nodeStr_mem t htl)
                    (huc_w.trans ((List.prefix_append wStr [b]).trans hp))
                have h1 := hw_ch_ext.trans hch_t
                obtain ⟨r₁, hr₁⟩ := hp; obtain ⟨r₂, hr₂⟩ := h1
                have hget : (wStr ++ [b] ++ r₁)[wStr.length]? =
                    (wStr ++ [chChar] ++ r₂)[wStr.length]? := by rw [hr₁, hr₂]
                exact hbc (by simpa [List.append_assoc] using hget)
              · by_cases htw : t = w
                · subst htw; rw [hstr_w] at hp; have := hp.length_le; simp at this
                · have hteq : t = leaf := by omega
                  subst hteq; rw [hstr_leaf] at hp
                  obtain ⟨r₁, hr₁⟩ := hp; obtain ⟨r₂, hr₂⟩ := hw_s_ext
                  have hget : (wStr ++ [b] ++ r₁)[wStr.length]? =
                      (wStr ++ [sChar] ++ r₂)[wStr.length]? := by rw [hr₁, hr₂]
                  exact hbs (by simpa [List.append_assoc] using hget)
        · have hv_lt : v < ct.numNodes := by omega
          simp only [hvl, hvw, ↓reduceIte]
          by_cases hvu : v = u
          · subst hvu
            simp only [↓reduceIte, BTree.lookup_insert (hV.edges_wf v hv_lt) c b w]
            by_cases hbc : b = c
            · subst hbc
              simp only [↓reduceIte, Option.some.injEq]
              constructor
              · rintro rfl
                refine ⟨by omega, by rw [hstr_old v hv_lt, hstr_w]; exact huc_w,
                  fun z hz h1 h2 => ?_⟩
                rw [hstr_old v hv_lt] at h1 ⊢; rw [hstr_w] at h2 ⊢
                rcases (hcom_iff z).mp hz with hzS | rfl | rfl
                · rcases hch_mid z hzS h1 (h2.trans hw_pref_ch) with hz_u | hz_ch
                  · exact Or.inl hz_u
                  · have := h2.length_le; rw [hz_ch, hch_len, hwStr_len] at this; omega
                · exact Or.inr rfl
                · have := h2.length_le; rw [hwStr_len] at this; omega
              · rintro ⟨ht, hp, hm⟩
                by_cases htl : t < ct.numNodes
                · rw [hstr_old v hv_lt, hstr_old t htl] at hp
                  have hch_t : ct.nodeStr child <+: ct.nodeStr t :=
                    child_prefix_of_comTrie hV hv_lt hlk (hV.nodeStr_mem t htl) hp
                  rcases hm wStr ((hcom_iff wStr).mpr (Or.inr (Or.inl rfl)))
                      (by rw [hstr_old v hv_lt]; exact hu_w)
                      (by rw [hstr_old t htl]; exact hw_pref_ch.trans hch_t) with h1 | h2
                  · rw [hstr_old v hv_lt] at h1
                    have := huc_w.length_le; rw [h1] at this; simp at this
                  · rw [hstr_old t htl] at h2
                    exact absurd (h2.symm ▸ hV.nodeStr_mem t htl) hw_not_com
                · by_cases htw : t = w
                  · exact htw.symm
                  · have hteq : t = leaf := by omega
                    subst hteq
                    rcases hm wStr ((hcom_iff wStr).mpr (Or.inr (Or.inl rfl)))
                        (by rw [hstr_old v hv_lt]; exact hu_w)
                        (by rw [hstr_leaf]; exact hw_pref_s) with h1 | h2
                    · rw [hstr_old v hv_lt] at h1
                      have := huc_w.length_le; rw [h1] at this; simp at this
                    · rw [hstr_leaf] at h2; exact absurd h2 hw_ne_s
            · simp only [hbc, ↓reduceIte]
              rw [hV.edges_spec v hv_lt b t]
              constructor
              · rintro ⟨ht, hp, hm⟩
                refine ⟨by omega, by rwa [hstr_old v hv_lt, hstr_old t ht], fun z hz h1 h2 => ?_⟩
                rw [hstr_old v hv_lt] at h1 ⊢; rw [hstr_old t ht] at h2 ⊢
                rcases (hcom_iff z).mp hz with hzS | rfl | rfl
                · exact hm z hzS h1 h2
                · exfalso
                  obtain ⟨r₁, hr₁⟩ := hp; obtain ⟨r₂, hr₂⟩ := huc_w.trans h2
                  have hget : (ct.nodeStr v ++ [b] ++ r₁)[(ct.nodeStr v).length]? =
                      (ct.nodeStr v ++ [c] ++ r₂)[(ct.nodeStr v).length]? := by rw [hr₁, hr₂]
                  exact hbc (by simpa [List.append_assoc] using hget)
                · exfalso; exact hno_s_ext _ (hV.nodeStr_mem t ht).isNode (hw_s_ext.trans h2)
              · rintro ⟨ht, hp, hm⟩
                have htl : t < ct.numNodes := by
                  by_contra hge
                  have hcp : ct.nodeStr v ++ [c] <+: ct'.nodeStr t := by
                    by_cases htw : t = w
                    · subst htw; rw [hstr_w]; exact huc_w
                    · have hteq : t = leaf := by omega
                      subst hteq; rw [hstr_leaf]; exact huc_s
                  rw [hstr_old v hv_lt] at hp
                  obtain ⟨r₁, hr₁⟩ := hp; obtain ⟨r₂, hr₂⟩ := hcp
                  have hget : (ct.nodeStr v ++ [b] ++ r₁)[(ct.nodeStr v).length]? =
                      (ct.nodeStr v ++ [c] ++ r₂)[(ct.nodeStr v).length]? := by rw [hr₁, hr₂]
                  exact hbc (by simpa [List.append_assoc] using hget)
                refine ⟨htl, by rwa [← hstr_old v hv_lt, ← hstr_old t htl], fun z hz h1 h2 => ?_⟩
                rw [← hstr_old v hv_lt] at h1 ⊢; rw [← hstr_old t htl] at h2 ⊢
                exact hm z ((hcom_iff z).mpr (Or.inl hz)) h1 h2
          · simp only [hvu, ↓reduceIte]
            rw [hV.edges_spec v hv_lt b t]
            constructor
            · rintro ⟨ht, hp, hm⟩
              refine ⟨by omega, by rwa [hstr_old v hv_lt, hstr_old t ht], fun z hz h1 h2 => ?_⟩
              rw [hstr_old v hv_lt] at h1 ⊢; rw [hstr_old t ht] at h2 ⊢
              rcases (hcom_iff z).mp hz with hzS | rfl | rfl
              · exact hm z hzS h1 h2
              · exfalso
                have hvu_p : ct.nodeStr v <+: ct.nodeStr u := by
                  have hlen : (ct.nodeStr v).length ≤ (ct.nodeStr u).length := by
                    by_contra hgt
                    have h1' : ct.nodeStr u <+: ct.nodeStr v :=
                      List.prefix_of_prefix_length_le hu_w h1 (by omega)
                    rcases hch_mid (ct.nodeStr v) (hV.nodeStr_mem v hv_lt) h1' (h1.trans hw_pref_ch)
                      with heq | heq
                    · have := congrArg List.length heq; omega
                    · have := h1.length_le; rw [heq, hch_len, hwStr_len] at this; omega
                  exact List.prefix_of_prefix_length_le h1 hu_w hlen
                rcases hm (ct.nodeStr u) (hV.nodeStr_mem u hu) hvu_p (hu_w.trans h2) with heq | heq
                · exact hvu (hV.nodeStr_inj v hv_lt u hu heq.symm)
                · have := h2.length_le; rw [← heq] at this
                  have := huc_w.length_le; simp at this; omega
              · exfalso; exact hno_s_ext _ (hV.nodeStr_mem t ht).isNode (hw_s_ext.trans h2)
            · rintro ⟨ht, hp, hm⟩
              have htl : t < ct.numNodes := by
                by_contra hge
                have hts : ct'.nodeStr t <+: s := by
                  by_cases htw : t = w
                  · subst htw; rw [hstr_w]; exact hw_pref_s
                  · have hteq : t = leaf := by omega
                    subst hteq; rw [hstr_leaf]
                rw [hstr_old v hv_lt] at hp
                have hvs : ct.nodeStr v <+: s := ((List.prefix_append _ _).trans hp).trans hts
                have hlen_v : (ct.nodeStr v).length ≤ (ct.nodeStr u).length := by
                  by_contra hgt
                  by_cases hle_w : (ct.nodeStr v).length ≤ lcp
                  · have hvw_p : ct.nodeStr v <+: wStr :=
                      List.prefix_of_prefix_length_le hvs hw_pref_s (by omega)
                    have huv_p : ct.nodeStr u <+: ct.nodeStr v :=
                      List.prefix_of_prefix_length_le hu_w hvw_p (by omega)
                    rcases hch_mid (ct.nodeStr v) (hV.nodeStr_mem v hv_lt) huv_p
                        (hvw_p.trans hw_pref_ch) with heq | heq
                    · have := congrArg List.length heq; omega
                    · rw [heq, hch_len] at hle_w; omega
                  · exact hno_s_ext _ (hV.nodeStr_mem v hv_lt).isNode
                      (List.prefix_of_prefix_length_le hw_s_ext hvs (by simp [hwStr_len]; omega))
                have hvu_p : ct.nodeStr v <+: ct.nodeStr u :=
                  List.prefix_of_prefix_length_le hvs (hu_w.trans hw_pref_s) hlen_v
                have hu_t : ct.nodeStr u <+: ct'.nodeStr t := by
                  by_cases htw : t = w
                  · subst htw; rw [hstr_w]; exact hu_w
                  · have hteq : t = leaf := by omega
                    subst hteq; rw [hstr_leaf]; exact hu_w.trans hw_pref_s
                rcases hm (ct.nodeStr u) ((hcom_iff _).mpr (Or.inl (hV.nodeStr_mem u hu)))
                    (by rw [hstr_old v hv_lt]; exact hvu_p) hu_t with h1 | h2
                · rw [hstr_old v hv_lt] at h1; exact hvu (hV.nodeStr_inj v hv_lt u hu h1.symm)
                · by_cases htw : t = w
                  · subst htw; rw [hstr_w] at h2; exact hw_not_com (h2 ▸ hV.nodeStr_mem u hu)
                  · have hteq : t = leaf := by omega
                    subst hteq; rw [hstr_leaf] at h2; exact hs_not_com (h2 ▸ hV.nodeStr_mem u hu)
              refine ⟨htl, by rwa [← hstr_old v hv_lt, ← hstr_old t htl], fun z hz h1 h2 => ?_⟩
              rw [← hstr_old v hv_lt] at h1 ⊢; rw [← hstr_old t htl] at h2 ⊢
              exact hm z ((hcom_iff z).mpr (Or.inl hz)) h1 h2
    strId_spec := fun v hv j => by
      simp only [ct', List.length_append, List.length_singleton] at hv ⊢
      by_cases hvl : v = leaf
      · subst hvl
        simp only [↓reduceIte, Option.some.injEq]
        rw [hstr_leaf]
        constructor
        · rintro rfl; exact ⟨by omega, by simp⟩
        · rintro ⟨hj, heq⟩
          by_cases hlt : j < S.length
          · rw [List.getElem_append_left hlt] at heq
            exact absurd (heq ▸ List.getElem_mem hlt) hs_not
          · omega
      · by_cases hvw : v = w
        · subst hvw
          simp only [hvl, ↓reduceIte, reduceCtorEq, false_iff, not_exists]
          intro hj heq
          rw [hstr_w] at heq
          by_cases hlt : j < S.length
          · rw [List.getElem_append_left hlt] at heq
            exact hw_not_com (Or.inr (Or.inl (heq ▸ List.getElem_mem hlt)))
          · have hjeq : j = S.length := by omega
            subst hjeq; simp only [List.getElem_append_right le_rfl, Nat.sub_self,
              List.getElem_singleton] at heq
            exact hw_ne_s heq
        · have hv_lt : v < ct.numNodes := by omega
          simp only [hvl, hvw, ↓reduceIte]
          rw [hV.strId_spec v hv_lt j, hstr_old v hv_lt]
          constructor
          · rintro ⟨hj, heq⟩; exact ⟨by omega, by rw [List.getElem_append_left hj]; exact heq⟩
          · rintro ⟨hj, heq⟩
            by_cases hlt : j < S.length
            · rw [List.getElem_append_left hlt] at heq; exact ⟨hlt, heq⟩
            · have hjeq : j = S.length := by omega
              subst hjeq; simp only [List.getElem_append_right le_rfl, Nat.sub_self,
                List.getElem_singleton] at heq
              exact absurd (heq ▸ hV.nodeStr_mem v hv_lt) hs_not_com
    numEdges_eq := hsum_ed.symm
    totalStrLen_eq := by
      simp only [ct', hV.totalStrLen_eq, totalLen_append, totalLen_cons, totalLen_nil, Nat.add_zero]
  }
  refine ⟨hV', hstr_old, hstr_leaf,
    fun lo hi wn h => by simp only [Option.some.injEq, Prod.mk.injEq] at h
                         obtain ⟨rfl, rfl, rfl⟩ := h
                         exact ⟨hpos, Nat.le_of_lt hlcp_s, by simp [ct', leaf], hstr_w⟩,
    fun lo hi l h => by simp only [Option.some.injEq, Prod.mk.injEq] at h
                        obtain ⟨rfl, rfl, rfl⟩ := h
                        exact ⟨hlcp_s, rfl, by simp [ct'], hstr_leaf⟩,
    fun lo1 hi1 wn lo2 hi2 l h1 h2 => by
      simp only [Option.some.injEq, Prod.mk.injEq] at h1 h2; omega,
    fun x hx => ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro lo hi wn h hx_tk hgt hle
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [hstr_w]
    have hxw : x <+: wStr := by
      rw [hx_tk]; exact List.prefix_of_prefix_length_le (List.take_prefix x.length s) hw_pref_s
        (by simp [hwStr_len]; omega)
    refine (eq_des ((hcom_iff wStr).mpr (Or.inr (Or.inl rfl))) hxw fun z hz hxz => ?_).symm
    rcases (hcom_iff z).mp hz with hzS | rfl | rfl
    · have huc_x : ct.nodeStr u ++ [c] <+: x :=
        List.prefix_of_prefix_length_le huc_w hxw
          (by rw [hu_eq]; simp [Nat.min_eq_left (by omega : pos ≤ s.length)]; omega)
      have hch_z : ct.nodeStr child <+: z := child_prefix_of_comTrie hV hu hlk hzS (huc_x.trans hxz)
      exact le_trans hw_pref_ch.length_le hch_z.length_le
    · exact le_rfl
    · exact hw_pref_s.length_le
  · intro lo hi l h hx_tk hgt hle
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [hstr_leaf]
    have hxs : x <+: s := hx_tk ▸ List.take_prefix x.length s
    refine (eq_des ((hcom_iff s).mpr (Or.inr (Or.inr rfl))) hxs fun z hz hxz => ?_).symm
    rcases (hcom_iff z).mp hz with hzS | rfl | rfl
    · exfalso
      exact hno_s_ext z hzS.isNode
        ((List.prefix_of_prefix_length_le hw_s_ext hxs (by simp [hwStr_len]; omega)).trans hxz)
    · have := hxz.length_le; rw [hwStr_len] at this; omega
    · exact le_rfl
  · intro hnot_sp hnot_new
    have hnsp := hnot_sp pos lcp w rfl
    have hnn := hnot_new lcp s.length leaf rfl
    have hxS : IsNode S x := by
      rcases isNode_append_iff.mp hx with hxS | hxs
      · exact hxS
      · have hx_tk : x = s.take x.length := by obtain ⟨t, ht⟩ := hxs; rw [← ht]; simp
        have hle : x.length ≤ pos := by
          have := hxs.length_le
          by_contra hgt
          by_cases hle2 : x.length ≤ lcp
          · exact hnsp ⟨hx_tk, by omega, hle2⟩
          · exact hnn ⟨hx_tk, by omega, this⟩
        exact (hV.nodeStr_mem u hu).isNode.of_prefix
          (hu_eq.symm ▸ List.prefix_of_prefix_length_le hxs (List.take_prefix pos s)
            (by rw [List.length_take, Nat.min_eq_left (by omega)]; omega))
    refine ⟨hxS, (eq_des ((hcom_iff _).mpr (Or.inl (des_mem_comTrieNodes hxS))) (prefix_des hxS)
      fun z hz hxz => ?_).symm⟩
    rcases (hcom_iff z).mp hz with hzS | hzw | hzs
    · exact (des_prefix_of_comTrie hzS hxz).length_le
    · rw [hzw] at hxz ⊢
      have hxs : x <+: s := hxz.trans hw_pref_s
      have hx_tk : x = s.take x.length := by obtain ⟨t, ht⟩ := hxs; rw [← ht]; simp
      have hle : x.length ≤ pos := by
        have := hxz.length_le; rw [hwStr_len] at this
        by_contra hgt; exact hnsp ⟨hx_tk, by omega, this⟩
      have hxu : x <+: ct.nodeStr u := by
        rw [hu_eq]; exact List.prefix_of_prefix_length_le hxs (List.take_prefix pos s)
          (by rw [List.length_take, Nat.min_eq_left (by omega)]; omega)
      exact le_trans (des_prefix_of_comTrie (hV.nodeStr_mem u hu) hxu).length_le hu_w.length_le
    · rw [hzs] at hxz ⊢
      have hx_tk : x = s.take x.length := by obtain ⟨t, ht⟩ := hxz; rw [← ht]; simp
      have hle : x.length ≤ pos := by
        have := hxz.length_le
        by_contra hgt
        by_cases hle2 : x.length ≤ lcp
        · exact hnsp ⟨hx_tk, by omega, hle2⟩
        · exact hnn ⟨hx_tk, by omega, this⟩
      have hxu : x <+: ct.nodeStr u := by
        rw [hu_eq]; exact List.prefix_of_prefix_length_le hxz (List.take_prefix pos s)
          (by rw [List.length_take, Nat.min_eq_left (by omega)]; omega)
      exact le_trans (des_prefix_of_comTrie (hV.nodeStr_mem u hu) hxu).length_le
        (hu_w.trans hw_pref_s).length_le

/-- Inductive specification of `DynamicComTrie.insertAux`. -/
private theorem DynamicComTrie.insertAux_spec [Fintype α] {S : List (List α)} {s : List α}
    (hs_not : s ∉ S) :
    ∀ (fuel : ℕ) (ct : DynamicComTrie α) (u pos cost0 : ℕ),
      ct.Valid S →
      u < ct.numNodes →
      pos ≤ s.length →
      s.length - pos < fuel →
      ct.nodeStr u = s.take pos →
      let res := ct.insertAux S.length s.toArray fuel u pos cost0
      let L := Nat.log 2 (Fintype.card α) + 1
      ct.numNodes ≤ res.ct.numNodes ∧
      res.ct.Valid (S ++ [s]) ∧
      (∀ v < ct.numNodes, res.ct.nodeStr v = ct.nodeStr v) ∧
      res.strNode < res.ct.numNodes ∧
      res.ct.nodeStr res.strNode = s ∧
      DesUpdateSpec S s res.ct res.splitRange res.newRange ∧
      res.cost ≤ cost0 + (s.length - pos) * (4 * L + 4) + (16 * L + 7) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ hfuel _; omega
  | succ fuel ih =>
    intro ct u pos cost0 hV hu hpos_le hfuel hu_eq
    set L := Nat.log 2 (Fintype.card α) + 1
    by_cases hpos : pos < s.length
    · have hpos' : pos < s.toArray.size := by simpa using hpos
      rw [DynamicComTrie.insertAux_succ_of_lt _ _ _ _ _ _ _ hpos']
      dsimp only
      have hqCost : (BTree.lookupQ s.toArray[pos] (ct.edges u)).countQueries BTree.orderOracle ≤
          4 * L := btree_lookupQ_cost_le (hV.edges_wf u hu) _
      have hspos_eq : s.toArray[pos] = s[pos] := by simp
      cases hlk : BTree.lookup s.toArray[pos] (ct.edges u) with
      | none =>
        dsimp only
        rw [hspos_eq] at hlk
        have hiCost : (BTree.insertQ 2 s.toArray[pos] ct.numNodes (ct.edges u)).countQueries
            BTree.orderOracle ≤ 4 * L := btree_insertQ_cost_le (hV.edges_wf u hu) _ _
        obtain ⟨hV', hstr_old, hstr_leaf, hdes⟩ := insertAux_case2a hs_not hV hu hpos hu_eq hlk
        refine ⟨by simp, ?_, ?_, by simp, ?_, ?_, by omega⟩
        · simpa [hspos_eq] using hV'
        · intro v hv; simpa [hspos_eq] using hstr_old v hv
        · simpa [hspos_eq] using hstr_leaf
        · simpa [hspos_eq] using hdes
      | some child =>
        dsimp only
        have hlk' : BTree.lookup s[pos] (ct.edges u) = some child := hspos_eq ▸ hlk
        obtain ⟨hch, hch_c, _⟩ := (hV.edges_spec u hu s[pos] child).mp hlk'
        have hch_len : (ct.nodeStr child).length = ct.depth child := hV.length_nodeStr hch
        have hch_gt : pos < ct.depth child := by
          have := hch_c.length_le; rw [hu_eq, hch_len] at this
          simp at this; omega
        have hch_sz : ct.depth child ≤ (ct.strOf (ct.rep child)).size := hV.depth_le child hch
        have hpre : ∀ i < pos + 1,
            s.toArray.toList[i]? = (ct.strOf (ct.rep child)).toList[i]? := by
          intro i hi
          have h1 : s[i]'(by omega) = (ct.nodeStr child)[i]'(by omega) := by
            have huc_s : ct.nodeStr u ++ [s[pos]] <+: s := by
              rw [hu_eq, ← List.take_succ_eq_append_getElem (l := s) (i := pos) hpos]
              exact List.take_prefix (pos + 1) s
            have hlen_uc : (ct.nodeStr u ++ [s[pos]]).length = pos + 1 := by
              rw [hu_eq]; simp; omega
            have h1' := getElem_eq_of_prefix huc_s (i := i) (by omega)
            have h2' := getElem_eq_of_prefix hch_c (i := i) (by omega)
            exact h1'.symm.trans h2'
          have h2 : (ct.nodeStr child)[i]'(by omega) =
              (ct.strOf (ct.rep child)).toList[i]'(by
                rw [← Array.size_eq_length_toList]; omega) := by
            simp [DynamicComTrie.nodeStr_eq_take]
          have htl : s.toArray.toList = s := by simp
          rw [htl, List.getElem?_eq_getElem (by omega),
            List.getElem?_eq_getElem (by rw [← Array.size_eq_length_toList]; omega)]
          exact congrArg some (h1.trans h2)
        have hscan := scanLcpAux_spec s.toArray (ct.strOf (ct.rep child))
          (min s.toArray.size (ct.depth child) - (pos + 1)) (pos + 1) 0
          (by simp; omega) hpre
        rcases hsc : scanLcpAux s.toArray (ct.strOf (ct.rep child))
          (min s.toArray.size (ct.depth child) - (pos + 1)) (pos + 1) 0 with ⟨lcp, scanCost⟩
        rw [hsc] at hscan
        dsimp only at hscan ⊢
        obtain ⟨hlcp_ge, hlcp_le1, hlcp_agree, hlcp_diff, hscanCost⟩ := hscan
        have hmin_eq : min (pos + 1 + (min s.toArray.size (ct.depth child) - (pos + 1)))
            (min s.toArray.size (ct.strOf (ct.rep child)).size) =
            min s.length (ct.depth child) := by simp; omega
        rw [hmin_eq] at hlcp_le1 hlcp_diff
        have htk_eq : s.take lcp = (ct.nodeStr child).take lcp := by
          have h1 := take_eq_of_getElem?_eq (x := s) (y := (ct.strOf (ct.rep child)).toList)
            (k := lcp) (by omega) (by rw [← Array.size_eq_length_toList]; omega)
            (fun i hi => by simpa using hlcp_agree i hi)
          rw [h1, DynamicComTrie.nodeStr_eq_take, List.take_take, Nat.min_eq_left (by omega)]
        by_cases hlcp_ch : lcp = ct.depth child
        · simp only [hlcp_ch, ↓reduceIte]
          have hch_eq : ct.nodeStr child = s.take (ct.depth child) := by
            rw [← hlcp_ch, htk_eq, hlcp_ch, DynamicComTrie.nodeStr_eq_take, List.take_take,
              min_self]
          have hrec := ih ct child (ct.depth child) (cost0 +
            (BTree.lookupQ s.toArray[pos] (ct.edges u)).countQueries BTree.orderOracle +
            scanCost + 2) hV hch (by omega) (by omega) hch_eq
          dsimp only at hrec ⊢
          obtain ⟨h1, h2, h3, h4, h5, h6, hcost⟩ := hrec
          refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
          have hstep_pos : 1 ≤ ct.depth child - pos := by omega
          have hdiff_eq : s.length - pos = (s.length - ct.depth child) + (ct.depth child - pos) :=
            by omega
          have hmul : (ct.depth child - pos) * (4 * L + 4) ≥
              (4 * L) + (ct.depth child - (pos + 1)) + 3 := by
            have h1' : 4 * L + 4 ≤ (ct.depth child - pos) * (4 * L + 4) :=
              Nat.le_mul_of_pos_left _ (by omega)
            have h2' : (ct.depth child - pos) * 1 ≤ (ct.depth child - pos) * (4 * L + 4) :=
              Nat.mul_le_mul_left _ (by omega)
            -- Sharper: `(d - pos) * (4*L + 4) = (d - pos - 1)*(4*L + 4) + (4*L + 4)`.
            have hdecomp : ct.depth child - pos = (ct.depth child - (pos + 1)) + 1 := by omega
            rw [hdecomp, Nat.add_mul, Nat.one_mul]
            have h3' : ct.depth child - (pos + 1) ≤ (ct.depth child - (pos + 1)) * (4 * L + 4) :=
              Nat.le_mul_of_pos_right _ (by omega)
            omega
          rw [hdiff_eq, Nat.add_mul]
          omega
        · simp only [hlcp_ch, ↓reduceIte]
          by_cases hlcp_s : lcp = s.length
          · have hlcp_s' : lcp = s.toArray.size := by simpa using hlcp_s
            simp only [hlcp_s', ↓reduceIte]
            have hs_pref : s <+: ct.nodeStr child := by
              have h1 := htk_eq; rw [hlcp_s, List.take_length] at h1
              rw [h1]; exact List.take_prefix s.length _
            have hiCost1 : (BTree.insertQ 2 s.toArray[pos] ct.numNodes (ct.edges u)).countQueries
                BTree.orderOracle ≤ 4 * L := btree_insertQ_cost_le (hV.edges_wf u hu) _ _
            have hiCost2 : (BTree.insertQ 2 ((ct.strOf (ct.rep child))[lcp]?.getD s.toArray[pos])
                child .leaf).countQueries BTree.orderOracle ≤ 4 * L :=
              btree_insertQ_cost_le btree_isWF_leaf _ _
            obtain ⟨hV', hstr_old, hstr_w, hdes⟩ := insertAux_case2b_ii hs_not hV hu hpos hu_eq
              hlk' (by omega) hs_pref
            have hcost_le : cost0 +
                (BTree.lookupQ s.toArray[pos] (ct.edges u)).countQueries BTree.orderOracle +
                scanCost +
                (BTree.insertQ 2 s.toArray[pos] ct.numNodes (ct.edges u)).countQueries
                  BTree.orderOracle +
                (BTree.insertQ 2 ((ct.strOf (ct.rep child))[lcp]?.getD s.toArray[pos]) child
                  .leaf).countQueries BTree.orderOracle + 4 ≤
                cost0 + (s.length - pos) * (4 * L + 4) + (16 * L + 7) := by
              have h1 : s.length - pos ≤ (s.length - pos) * (4 * L + 4) :=
                Nat.le_mul_of_pos_right _ (by omega)
              omega
            refine ⟨by simp, ?_, ?_, by simp, ?_, ?_, by simpa [hlcp_s'] using hcost_le⟩
            · simpa [hspos_eq, hlcp_s] using hV'
            · intro v hv; simpa [hspos_eq, hlcp_s] using hstr_old v hv
            · simpa [hspos_eq, hlcp_s] using hstr_w
            · simpa [hspos_eq, hlcp_s] using hdes
          · have hlcp_s' : ¬ lcp = s.toArray.size := by simpa using hlcp_s
            simp only [hlcp_s', ↓reduceIte]
            have hlcp_ne_opt := hlcp_diff (by simp; omega)
            have hlcp_ne : s[lcp]'(by omega) ≠ (ct.strOf (ct.rep child))[lcp]'(by omega) := by
              intro heq
              apply hlcp_ne_opt
              rw [List.getElem?_eq_getElem (by omega),
                List.getElem?_eq_getElem (by rw [← Array.size_eq_length_toList]; omega)]
              simpa [Array.getElem_toList] using heq
            have hiCost1 : (BTree.insertQ 2 s.toArray[pos] ct.numNodes (ct.edges u)).countQueries
                BTree.orderOracle ≤ 4 * L := btree_insertQ_cost_le (hV.edges_wf u hu) _ _
            have hiCost2 : (BTree.insertQ 2 ((ct.strOf (ct.rep child))[lcp]?.getD s.toArray[pos])
                child .leaf).countQueries BTree.orderOracle ≤ 4 * L :=
              btree_insertQ_cost_le btree_isWF_leaf _ _
            have hiCost3 : (BTree.insertQ 2 (s.toArray[lcp]?.getD s.toArray[pos]) (ct.numNodes + 1)
                (BTree.insert 2 ((ct.strOf (ct.rep child))[lcp]?.getD s.toArray[pos]) child
                  .leaf)).countQueries BTree.orderOracle ≤ 4 * L :=
              btree_insertQ_cost_le (btree_isWF_leaf.insert _ _) _ _
            have hsChar_eq : s.toArray[lcp]?.getD s.toArray[pos] = s[lcp]'(by omega) := by
              rw [Array.getElem?_eq_getElem (by simpa using (by omega : lcp < s.length))]; simp
            obtain ⟨hV', hstr_old, hstr_leaf, hdes⟩ := insertAux_case2b_iii hs_not hV hu
              (by omega) (by omega) (by omega) hu_eq hlk' htk_eq hlcp_ne
            have hcost_le : cost0 +
                (BTree.lookupQ s.toArray[pos] (ct.edges u)).countQueries BTree.orderOracle +
                scanCost +
                (BTree.insertQ 2 s.toArray[pos] ct.numNodes (ct.edges u)).countQueries
                  BTree.orderOracle +
                (BTree.insertQ 2 ((ct.strOf (ct.rep child))[lcp]?.getD s.toArray[pos]) child
                  .leaf).countQueries BTree.orderOracle +
                (BTree.insertQ 2 (s.toArray[lcp]?.getD s.toArray[pos]) (ct.numNodes + 1)
                  (BTree.insert 2 ((ct.strOf (ct.rep child))[lcp]?.getD s.toArray[pos]) child
                    .leaf)).countQueries BTree.orderOracle + 5 ≤
                cost0 + (s.length - pos) * (4 * L + 4) + (16 * L + 7) := by
              have h1 : s.length - pos ≤ (s.length - pos) * (4 * L + 4) :=
                Nat.le_mul_of_pos_right _ (by omega)
              omega
            refine ⟨by omega, ?_, ?_, by simp, ?_, ?_, hcost_le⟩
            · rw [hsChar_eq]; simpa [hspos_eq] using hV'
            · intro v hv; rw [hsChar_eq]; simpa [hspos_eq] using hstr_old v hv
            · rw [hsChar_eq]; simpa [hspos_eq] using hstr_leaf
            · rw [hsChar_eq]; simpa [hspos_eq] using hdes
    · have hpos' : ¬ pos < s.toArray.size := by simpa using hpos
      rw [DynamicComTrie.insertAux_succ_of_not_lt _ _ _ _ _ _ _ hpos']
      dsimp only
      have hpos_eq : pos = s.length := by omega
      have hu_s : ct.nodeStr u = s := by rw [hu_eq, hpos_eq, List.take_length]
      obtain ⟨hV', hstr_old, hdes⟩ := insertAux_case1 hs_not hV hu hu_s
      refine ⟨le_rfl, hV', hstr_old, hu, (hstr_old u hu).trans hu_s, hdes, by omega⟩

/-- **Worst-case `O(|s| (log σ + 1))` dynamic insertion into `DynamicComTrie`**
(`main.tex:808–821`): preserves `Valid`, preserves `nodeStr` on all existing nodes, returns the
exact `(splitRange, newRange)` descriptor for `O(|s|)` `des` updates, and charges at most
`s.length * (4 * L + 4) + (16 * L + 7)` elementary operations where `L = Nat.log 2 σ + 1`. -/
theorem DynamicComTrie.insertString_spec [Fintype α] {S : List (List α)} {ct : DynamicComTrie α}
    (hV : ct.Valid S) {s : List α} (hs_not : s ∉ S) :
    let res := ct.insertString S.length s
    let L := Nat.log 2 (Fintype.card α) + 1
    ct.numNodes ≤ res.ct.numNodes ∧
    res.ct.Valid (S ++ [s]) ∧
    (∀ v < ct.numNodes, res.ct.nodeStr v = ct.nodeStr v) ∧
    res.strNode < res.ct.numNodes ∧
    res.ct.nodeStr res.strNode = s ∧
    DesUpdateSpec S s res.ct res.splitRange res.newRange ∧
    res.cost ≤ s.length * (4 * L + 4) + (16 * L + 7) := by
  have h := DynamicComTrie.insertAux_spec hs_not (s.length + 1) ct 0 0 0 hV hV.numNodes_pos
    (Nat.zero_le _) (by omega) (by simp [hV.nodeStr_root])
  simpa [DynamicComTrie.insertString_eq_aux] using h

end InsertSplit

end Papers.arxiv_2407_17814

