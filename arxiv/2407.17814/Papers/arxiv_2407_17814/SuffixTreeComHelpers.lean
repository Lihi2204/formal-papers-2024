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

public import Papers.arxiv_2407_17814.SuffixTreeMcCreight
public import Papers.arxiv_2407_17814.SuffixTreeQuery
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log

/-!
# Full Suffix-Tree Insertion, Theorem 3 (`theo_STree_insert`), and Section 6.1 Forward Query

Completes suffix-tree insertion by updating the induced compacted trie (`ComTrieValid`) after
Phase 1 (`streeInsertOnly`) in worst-case `O(|s| + log σ)` time (`main.tex:873–897`), establishing:

## Main definitions

* `ConcreteSTree.findTrieAncestor`, `ConcreteSTree.paintAncestors`: parent-chain helpers for
  maintaining `inTrie` and `desPtr` along the path from `fullNode` to the root.
* `ConcreteSTree.comTrieInsert`: Phase 2 `ComTrie(S) → ComTrie(S.insert i s hcan)` update.
* `ConcreteSTree.insertString`: full online insertion into `ConcreteSTree`.
* `ConcreteSTree.insertAndQueryForward`: Section 6.1 insertion followed by `queryForward`.

## Main results

* `ConcreteSTree.insertString_spec`: establishes `Valid (S.insert i s hcan)` in worst-case
  `O(|s| (log σ + 1))` time.
* `theo_STree_insert`: **Theorem 3** (`main.tex:611–617`) — semi-dynamic generalized suffix-tree
  insertion in `O(n)` space and worst-case `O(|S_i| (log σ + 1))` time.
* `ConcreteSTree.insertAndQueryForward_spec`: Section 6.1 (`main.tex:873–897`) exact forward
  length-bounded overlaps `ℱ_i^{≥ ℓ}` in worst-case `O(|S_i| (log σ + 1) + |ℱ_i^{≥ ℓ}|)` time.
-/

public section

namespace Papers.arxiv_2407_17814

open Cslib.Algorithms.Lean.AhoCorasick
open Cslib.DataStructure

section ComTrieInsert

variable {α : Type} [LinearOrder α]

/-! ## Parent-Chain Helpers (`findTrieAncestor`, `paintAncestors`) -/

/-- Walk `parent` upward from `v` until reaching a node with `st.inTrie = true`, returning
`(ancestor, steps)`. -/
@[expose] def ConcreteSTree.findTrieAncestor (st : ConcreteSTree α) : ℕ → ℕ → ℕ × ℕ
  | 0, v => (v, 0)
  | fuel + 1, v =>
    if st.inTrie v then (v, 0)
    else
      match st.parent v with
      | none => (v, 0)
      | some u =>
        let (p, steps) := st.findTrieAncestor fuel u
        (p, steps + 1)

/-- Walk `parent` upward from `v` while `v ≠ stopNode`, setting `desPtr := newDes` (and
`inTrie := true` when `setTrie = true`), returning `(st', steps)`. -/
@[expose] def ConcreteSTree.paintAncestors (st : ConcreteSTree α) (stopNode : ℕ)
    (setTrie : Bool) (newDes : ℕ) : ℕ → ℕ → ConcreteSTree α × ℕ
  | 0, _ => (st, 0)
  | fuel + 1, v =>
    if v = stopNode then (st, 0)
    else
      let st1 : ConcreteSTree α := {
        st with
        inTrie := fun x => if x = v && setTrie then true else st.inTrie x
        desPtr := fun x => if x = v then newDes else st.desPtr x
      }
      match st.parent v with
      | none => (st1, 1)
      | some u =>
        let (st2, steps) := st1.paintAncestors stopNode setTrie newDes fuel u
        (st2, steps + 1)

/-- Helper: if `x` is a non-root active node whose parent is `u`, then no active node lies
strictly between `label u` and `label x`, and every active prefix `label s <+: label x` with
`s ≠ x` satisfies `label s <+: label u`. -/
theorem parent_no_between
    {occ pending st label sufList lN lL lC lLO lR}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ pending st label sufList lN lL lC lLO lR)
    {v u : ℕ} (hv : v ∈ st.activeNodes) (hv0 : v ≠ 0) (hpar : st.parent v = some u) :
    u ∈ st.activeNodes ∧ label u <+: label v ∧ st.depth u < st.depth v ∧
    ∀ z ∈ st.activeNodes, label z <+: label v → z ≠ v → label z <+: label u := by
  obtain ⟨u', hu', c, hpar', hlk⟩ := hC.parent_spec v hv hv0
  have huu' : u = u' := Option.some.inj (hpar.symm.trans hpar')
  subst huu'
  obtain ⟨_, huv, hmid⟩ := (hC.edges_spec u hu' c v).mp hlk
  have huv_p : label u <+: label v := (List.prefix_append _ _).trans huv
  have hlt : st.depth u < st.depth v := by
    rw [hC.depth_eq u hu', hC.depth_eq v hv]
    have := huv.length_le; simp at this; omega
  refine ⟨hu', huv_p, hlt, fun z hz hzv hne => ?_⟩
  by_cases hle : (label z).length ≤ (label u).length
  · exact List.prefix_of_prefix_length_le hzv huv_p hle
  · exfalso
    have huz : label u <+: label z := List.prefix_of_prefix_length_le huv_p hzv (by omega)
    rcases hmid (label z) (hC.label_mem z hz) huz hzv with h1 | h2
    · have := congrArg List.length h1; omega
    · exact hne (hC.label_inj z hz v hv h2)

theorem ConcreteSTree.findTrieAncestor_spec {S : ActiveSet α}
    {occ pending st label sufList lN lL lC lLO lR}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ pending st label sufList lN lL lC lLO lR)
    (hT : st.ComTrieValid S label)
    (hstr : ∀ j ∈ S.ids, (st.strArr j).toList = S.strOf j)
    (hsub : activeOcc S ⊆ occ) :
    ∀ fuel v, v ∈ st.activeNodes → st.depth v ≤ fuel →
      let (p, steps) := st.findTrieAncestor fuel v
      p ∈ st.activeNodes ∧ st.inTrie p = true ∧ label p <+: label v ∧
      steps ≤ st.depth v - st.depth p ∧
      (∀ x ∈ st.activeNodes, label p <+: label x → label x <+: label v → x ≠ p →
        st.inTrie x = false) ∧
      (∀ w, IsActiveTrieNode S w → w <+: label v → w <+: label p) := by
  intro fuel
  induction fuel with
  | zero =>
    intro v hv hle
    have hv0 : v = 0 := hC.label_inj v hv 0 hC.root_mem (by
      rw [hC.label_root]; exact List.eq_nil_of_length_eq_zero (by rw [← hC.depth_eq v hv]; omega))
    subst hv0
    have hin0 : st.inTrie 0 = true :=
      (hT.inTrie_spec 0 hv).mpr (by rw [hC.label_root]; exact Or.inl rfl)
    refine ⟨hv, hin0, List.prefix_rfl, Nat.zero_le _, ?_, ?_⟩
    · intro x hx _ hxv hne
      exfalso; apply hne
      exact hC.label_inj x hx 0 hv
        ((List.prefix_nil.mp (hC.label_root ▸ hxv)).trans hC.label_root.symm)
    · intro w _ hwv; exact hwv
  | succ fuel ih =>
    intro v hv hle
    simp only [ConcreteSTree.findTrieAncestor]
    split_ifs with hin
    · refine ⟨hv, hin, List.prefix_rfl, Nat.zero_le _, ?_, ?_⟩
      · intro x hx hpv hxv hne
        exfalso; apply hne
        exact hC.label_inj x hx v hv (hxv.eq_of_length (le_antisymm hxv.length_le hpv.length_le))
      · intro w _ hwv; exact hwv
    · have hv0 : v ≠ 0 := by
        intro h0; subst h0
        have hin0 : st.inTrie 0 = true :=
          (hT.inTrie_spec 0 hv).mpr (by rw [hC.label_root]; exact Or.inl rfl)
        exact hin hin0
      obtain ⟨u, hu, c, hpar, hlk⟩ := hC.parent_spec v hv hv0
      rw [hpar]; dsimp only
      obtain ⟨_, huv_p, hlt, hno⟩ := parent_no_between hC hv hv0 hpar
      have hrec := ih u hu (by omega)
      rcases hcall : st.findTrieAncestor fuel u with ⟨p, steps⟩
      rw [hcall] at hrec
      dsimp only at hrec ⊢
      obtain ⟨hp, hpin, hpu, hsteps, hfalse, hmax⟩ := hrec
      have hnot_v : ¬ IsActiveTrieNode S (label v) := fun ht =>
        hin ((hT.inTrie_spec v hv).mpr ht)
      -- No `Trie(S)` string `w <+: label v` can strictly extend `label u`.
      have hw_le_u : ∀ w, IsActiveTrieNode S w → w <+: label v → w <+: label u := by
        intro w hwt hwv
        by_cases hlen : w.length ≤ (label u).length
        · exact List.prefix_of_prefix_length_le hwv huv_p hlen
        · exfalso
          rcases hwt with rfl | ⟨j, hj, hwj⟩
          · simp at hlen
          · have hsj_occ : IsOccNode st.strArr occ (S.strOf j) :=
              ((isOccNode_activeOcc_iff hstr).mpr
                (Or.inr (Or.inl ⟨j, hj, List.suffix_rfl⟩))).mono hsub
            obtain ⟨vj, hvj, hvj_eq⟩ := hC.label_surj (S.strOf j) hsj_occ
            have huw : label u <+: w := List.prefix_of_prefix_length_le huv_p hwv (by omega)
            have hne_uj : u ≠ vj := fun h => by
              have := (h ▸ (hvj_eq.symm ▸ hwj)).length_le; omega
            obtain ⟨a', c', hlk', _, hc'j⟩ := hC.exists_child_prefix hu hvj
              (huw.trans (hvj_eq.symm ▸ hwj)) hne_uj
            have ha' : a' = c := by
              obtain ⟨r₁, hr₁⟩ := ((hC.edges_spec u hu a' c').mp hlk').2.1.trans hc'j
              obtain ⟨r₂, hr₂⟩ := ((hC.edges_spec u hu c v).mp hlk).2.1
              obtain ⟨t₁, ht₁⟩ := hwj
              obtain ⟨t₂, ht₂⟩ := hwv
              have hlu_lt : (label u).length < w.length := by omega
              have h1 : (label u ++ [a'] ++ r₁)[(label u).length]? = w[(label u).length]? := by
                rw [hr₁, hvj_eq, ← ht₁, List.getElem?_append_left hlu_lt]
              have h2 : (label u ++ [c] ++ r₂)[(label u).length]? = w[(label u).length]? := by
                rw [hr₂, ← ht₂, List.getElem?_append_left hlu_lt]
              have h3 := h1.trans h2.symm
              simpa [List.append_assoc] using h3
            have hc'v : c' = v := Option.some.inj ((ha' ▸ hlk').symm.trans hlk)
            exact hnot_v (Or.inr ⟨j, hj, hvj_eq ▸ hc'v ▸ hc'j⟩)
      have hpu_dep : st.depth p ≤ st.depth u := by
        rw [hC.depth_eq p hp, hC.depth_eq u hu]; exact hpu.length_le
      refine ⟨hp, hpin, hpu.trans huv_p, by omega, ?_,
        fun w hwt hwv => hmax w hwt (hw_le_u w hwt hwv)⟩
      intro x hx hpx hxv hxp
      by_cases hxv_eq : x = v
      · subst hxv_eq; exact Bool.eq_false_iff.mpr hin
      · exact hfalse x hx hpx (hno x hx hxv hxv_eq) hxp

theorem ConcreteSTree.paintAncestors_spec
    {occ pending st label sufList lN lL lC lLO lR}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ pending st label sufList lN lL lC lLO lR)
    {stopNode : ℕ} (hstop : stopNode ∈ st.activeNodes)
    (setTrie : Bool) (newDes : ℕ) :
    ∀ fuel v, v ∈ st.activeNodes → label stopNode <+: label v →
      st.depth v - st.depth stopNode ≤ fuel →
      let (st', steps) := st.paintAncestors stopNode setTrie newDes fuel v
      steps ≤ st.depth v - st.depth stopNode ∧
      st'.CoreValidRep occ pending label sufList lN lL lC lLO lR ∧
      st'.activeNodes = st.activeNodes ∧ st'.activeStrIds = st.activeStrIds ∧
      st'.strArr = st.strArr ∧ st'.totalStrLen = st.totalStrLen ∧
      st'.depth = st.depth ∧ st'.parent = st.parent ∧ st'.edges = st.edges ∧
      st'.strNode = st.strNode ∧ st'.strId = st.strId ∧ st'.comEdges = st.comEdges ∧
      st'.comParent = st.comParent ∧ st'.numComEdges = st.numComEdges ∧
      (∀ x ∈ st.activeNodes,
        st'.inTrie x =
          if setTrie && decide (label stopNode <+: label x ∧ label x <+: label v ∧ x ≠ stopNode)
          then true else st.inTrie x) ∧
      (∀ x ∈ st.activeNodes,
        st'.desPtr x =
          if label stopNode <+: label x ∧ label x <+: label v ∧ x ≠ stopNode
          then newDes else st.desPtr x) := by
  intro fuel
  induction fuel generalizing st with
  | zero =>
    intro v hv hpre hle
    have hveq : v = stopNode := hC.label_inj v hv stopNode hstop (by
      refine (hpre.eq_of_length ?_).symm
      rw [← hC.depth_eq v hv, ← hC.depth_eq stopNode hstop]
      have := hpre.length_le; rw [← hC.depth_eq v hv, ← hC.depth_eq stopNode hstop] at this; omega)
    subst hveq
    refine ⟨Nat.zero_le _, hC, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · intro x hx
      have hnot : ¬ (label v <+: label x ∧ label x <+: label v ∧ x ≠ v) := fun ⟨h1, h2, hne⟩ =>
        hne (hC.label_inj x hx v hv (h2.eq_of_length (le_antisymm h2.length_le h1.length_le)))
      simp [hnot]
    · intro x hx
      have hnot : ¬ (label v <+: label x ∧ label x <+: label v ∧ x ≠ v) := fun ⟨h1, h2, hne⟩ =>
        hne (hC.label_inj x hx v hv (h2.eq_of_length (le_antisymm h2.length_le h1.length_le)))
      simp [hnot]
  | succ fuel ih =>
    intro v hv hpre hle
    simp only [ConcreteSTree.paintAncestors]
    split_ifs with hvs
    · subst hvs
      refine ⟨Nat.zero_le _, hC, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · intro x hx
        have hnot : ¬ (label v <+: label x ∧ label x <+: label v ∧ x ≠ v) := fun ⟨h1, h2, hne⟩ =>
          hne (hC.label_inj x hx v hv (h2.eq_of_length (le_antisymm h2.length_le h1.length_le)))
        simp [hnot]
      · intro x hx
        have hnot : ¬ (label v <+: label x ∧ label x <+: label v ∧ x ≠ v) := fun ⟨h1, h2, hne⟩ =>
          hne (hC.label_inj x hx v hv (h2.eq_of_length (le_antisymm h2.length_le h1.length_le)))
        simp [hnot]
    · have hv0 : v ≠ 0 := by
        intro h0; subst h0
        have hnil := List.prefix_nil.mp (hC.label_root ▸ hpre)
        exact hvs (hC.label_inj 0 hv stopNode hstop (hC.label_root.trans hnil.symm))
      obtain ⟨u, hu, c, hpar, _⟩ := hC.parent_spec v hv hv0
      rw [hpar]; dsimp only
      obtain ⟨_, huv_p, hlt, hno⟩ := parent_no_between hC hv hv0 hpar
      have hsu : label stopNode <+: label u := hno stopNode hstop hpre (Ne.symm hvs)
      set st1 : ConcreteSTree α := {
        st with
        inTrie := fun x => if x = v && setTrie then true else st.inTrie x
        desPtr := fun x => if x = v then newDes else st.desPtr x
      }
      have hC1 : st1.CoreValidRep occ pending label sufList lN lL lC lLO lR := {
        occ_bounds := hC.occ_bounds, root_mem := hC.root_mem, numActive_eq := hC.numActive_eq,
        lt_next := hC.lt_next, label_root := hC.label_root, depth_eq := hC.depth_eq,
        label_mem := hC.label_mem, label_inj := hC.label_inj, label_surj := hC.label_surj,
        edges_wf := hC.edges_wf, edges_spec := hC.edges_spec, parent_root := hC.parent_root,
        parent_spec := hC.parent_spec, slink_root := hC.slink_root, slink_spec := hC.slink_spec,
        sufDLL := hC.sufDLL, sufCount_eq := hC.sufCount_eq, sufList_mem := hC.sufList_mem,
        totalSuf_eq := hC.totalSuf_eq, lot_valid := hC.lot_valid, lotNodes_eq := hC.lotNodes_eq,
        lotLeaves_eq := hC.lotLeaves_eq, lotChildren_mem := hC.lotChildren_mem,
        numEdges_eq := hC.numEdges_eq
      }
      have hst1_u : st1.depth u = st.depth u := rfl
      have hst1_s : st1.depth stopNode = st.depth stopNode := rfl
      have hsu_dep : st.depth stopNode ≤ st.depth u := by
        rw [hC.depth_eq stopNode hstop, hC.depth_eq u hu]; exact hsu.length_le
      have hrec := ih hC1 hstop u hu hsu (by omega)
      rcases hcall : st1.paintAncestors stopNode setTrie newDes fuel u with ⟨st2, steps⟩
      rw [hcall] at hrec
      dsimp only at hrec ⊢
      obtain ⟨hsteps, hC2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hin2, hdes2⟩ := hrec
      refine ⟨by omega, hC2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_, ?_⟩
      · intro x hx
        rw [hin2 x hx]
        have hxv_iff : (label stopNode <+: label x ∧ label x <+: label v ∧ x ≠ stopNode) ↔
            x = v ∨ (label stopNode <+: label x ∧ label x <+: label u ∧ x ≠ stopNode) := by
          constructor
          · rintro ⟨h1', h2', h3'⟩
            by_cases hxv : x = v
            · exact Or.inl hxv
            · exact Or.inr ⟨h1', hno x hx h2' hxv, h3'⟩
          · rintro (rfl | ⟨h1', h2', h3'⟩)
            · exact ⟨hpre, List.prefix_rfl, hvs⟩
            · exact ⟨h1', h2'.trans huv_p, h3'⟩
        by_cases hxv : x = v
        · subst hxv
          have hnot_xu : ¬ (label x <+: label u) := fun hxu => by
            have := hxu.length_le; rw [← hC.depth_eq x hx, ← hC.depth_eq u hu] at this; omega
          simp [st1, hnot_xu, hpre, hvs]
        · have heq : (label stopNode <+: label x ∧ label x <+: label v ∧ x ≠ stopNode) ↔
              (label stopNode <+: label x ∧ label x <+: label u ∧ x ≠ stopNode) := by
            simpa [hxv] using hxv_iff
          simp [st1, hxv, heq]
      · intro x hx
        rw [hdes2 x hx]
        have hxv_iff : (label stopNode <+: label x ∧ label x <+: label v ∧ x ≠ stopNode) ↔
            x = v ∨ (label stopNode <+: label x ∧ label x <+: label u ∧ x ≠ stopNode) := by
          constructor
          · rintro ⟨h1', h2', h3'⟩
            by_cases hxv : x = v
            · exact Or.inl hxv
            · exact Or.inr ⟨h1', hno x hx h2' hxv, h3'⟩
          · rintro (rfl | ⟨h1', h2', h3'⟩)
            · exact ⟨hpre, List.prefix_rfl, hvs⟩
            · exact ⟨h1', h2'.trans huv_p, h3'⟩
        by_cases hxv : x = v
        · subst hxv
          have hnot_xu : ¬ (label x <+: label u) := fun hxu => by
            have := hxu.length_le; rw [← hC.depth_eq x hx, ← hC.depth_eq u hu] at this; omega
          simp [st1, hnot_xu, hpre, hvs]
        · have heq : (label stopNode <+: label x ∧ label x <+: label v ∧ x ≠ stopNode) ↔
              (label stopNode <+: label x ∧ label x <+: label u ∧ x ≠ stopNode) := by
            simpa [hxv] using hxv_iff
          simp [st1, hxv, heq]

/-! ## Phase 2: `comTrieInsert` -/

omit [LinearOrder α] in
/-- Helper: when `s` is already in `Trie(S)`, inserting `(i, s)` leaves `Trie` unchanged and adds
at most `s` to `ComTrie`. -/
theorem trie_com_insert_in_trie {S : ActiveSet α} {i : ℕ} {s : List α}
    (hcan : S.CanInsert i s) (hs_trie : IsActiveTrieNode S s) :
    (∀ w, IsActiveTrieNode (S.insert i s hcan) w ↔ IsActiveTrieNode S w) ∧
    (∀ w, IsActiveComTrieNode (S.insert i s hcan) w ↔ IsActiveComTrieNode S w ∨ w = s) := by
  have htrie : ∀ w, IsActiveTrieNode (S.insert i s hcan) w ↔ IsActiveTrieNode S w := by
    intro w
    simp only [isActiveTrieNode_iff, ActiveSet.insert_ids, ActiveSet.insert_strOf,
      Finset.mem_insert]
    constructor
    · rintro (rfl | ⟨j, rfl | hj, hpre⟩)
      · exact Or.inl rfl
      · simp only [↓reduceIte] at hpre; exact hs_trie.of_prefix hpre
      · have hne : j ≠ i := fun h => hcan.2.1 (h ▸ hj)
        simp only [hne, ↓reduceIte] at hpre; exact Or.inr ⟨j, hj, hpre⟩
    · rintro (rfl | ⟨j, hj, hpre⟩)
      · exact Or.inl rfl
      · have hne : j ≠ i := fun h => hcan.2.1 (h ▸ hj)
        exact Or.inr ⟨j, Or.inr hj, by simpa [hne] using hpre⟩
  refine ⟨htrie, fun w => ?_⟩
  simp only [isActiveComTrieNode_iff, isActiveTrieBranching_iff, htrie]
  simp only [ActiveSet.insert_ids, ActiveSet.insert_strOf, Finset.mem_insert]
  constructor
  · rintro (rfl | ⟨j, rfl | hj, hEq⟩ | hbr)
    · exact Or.inl (Or.inl rfl)
    · simp only [↓reduceIte] at hEq; exact Or.inr hEq.symm
    · have hne : j ≠ i := fun h => hcan.2.1 (h ▸ hj)
      simp only [hne, ↓reduceIte] at hEq; exact Or.inl (Or.inr (Or.inl ⟨j, hj, hEq⟩))
    · exact Or.inl (Or.inr (Or.inr hbr))
  · rintro ((rfl | ⟨j, hj, hEq⟩ | hbr) | rfl)
    · exact Or.inl rfl
    · have hne : j ≠ i := fun h => hcan.2.1 (h ▸ hj)
      exact Or.inr (Or.inl ⟨j, Or.inr hj, by simpa [hne] using hEq⟩)
    · exact Or.inr (Or.inr hbr)
    · exact Or.inr (Or.inl ⟨i, Or.inl rfl, by simp⟩)

/-- Helper: when `pStr` is the longest prefix of `s` in `Trie(S)` (with `s ∉ Trie(S)`), inserting
`(i, s)` adds `{w | w <+: s}` to `Trie` and `{pStr, s}` to `ComTrie`. -/
theorem trie_com_insert_outside {S : ActiveSet α} {i : ℕ} {s pStr : List α}
    (hcan : S.CanInsert i s) (hs_not : ¬ IsActiveTrieNode S s)
    (hp_trie : IsActiveTrieNode S pStr) (hp_pre : pStr <+: s)
    (hp_max : ∀ w, IsActiveTrieNode S w → w <+: s → w <+: pStr) :
    (∀ w, IsActiveTrieNode (S.insert i s hcan) w ↔ IsActiveTrieNode S w ∨ w <+: s) ∧
    (∀ w, IsActiveComTrieNode (S.insert i s hcan) w ↔
      IsActiveComTrieNode S w ∨ w = pStr ∨ w = s) := by
  have hp_lt : pStr.length < s.length :=
    lt_of_le_of_ne hp_pre.length_le fun h => hs_not (hp_pre.eq_of_length h ▸ hp_trie)
  have htrie : ∀ w, IsActiveTrieNode (S.insert i s hcan) w ↔ IsActiveTrieNode S w ∨ w <+: s := by
    intro w
    simp only [isActiveTrieNode_iff, ActiveSet.insert_ids, ActiveSet.insert_strOf,
      Finset.mem_insert]
    constructor
    · rintro (rfl | ⟨j, rfl | hj, hpre⟩)
      · exact Or.inl (Or.inl rfl)
      · simp only [↓reduceIte] at hpre; exact Or.inr hpre
      · have hne : j ≠ i := fun h => hcan.2.1 (h ▸ hj)
        simp only [hne, ↓reduceIte] at hpre; exact Or.inl (Or.inr ⟨j, hj, hpre⟩)
    · rintro ((rfl | ⟨j, hj, hpre⟩) | hpre)
      · exact Or.inl rfl
      · have hne : j ≠ i := fun h => hcan.2.1 (h ▸ hj)
        exact Or.inr ⟨j, Or.inr hj, by simpa [hne] using hpre⟩
      · exact Or.inr ⟨i, Or.inl rfl, by simpa using hpre⟩
  -- Extract the character `cNew` immediately after `pStr` in `s`.
  have ⟨rNew, hrNew⟩ := hp_pre
  have hrNew_ne : rNew ≠ [] := by
    intro h; rw [h, List.append_nil] at hrNew; exact hs_not (hrNew ▸ hp_trie)
  cases rNew with
  | nil => exact absurd rfl hrNew_ne
  | cons cNew rRest =>
    have hp_cNew : pStr ++ [cNew] <+: s := ⟨rRest, by simpa [List.append_assoc] using hrNew⟩
    have hp_cNew_not : ¬ IsActiveTrieNode S (pStr ++ [cNew]) := fun ht => by
      have := (hp_max _ ht hp_cNew).length_le; simp at this
    refine ⟨htrie, fun w => ?_⟩
    simp only [isActiveComTrieNode_iff, isActiveTrieBranching_iff, htrie]
    simp only [ActiveSet.insert_ids, ActiveSet.insert_strOf, Finset.mem_insert]
    constructor
    · rintro (rfl | ⟨j, rfl | hj, hEq⟩ | ⟨c₁, c₂, hne, h1, h2⟩)
      · exact Or.inl (Or.inl rfl)
      · simp only [↓reduceIte] at hEq; exact Or.inr (Or.inr hEq.symm)
      · have hne' : j ≠ i := fun h => hcan.2.1 (h ▸ hj)
        simp only [hne', ↓reduceIte] at hEq; exact Or.inl (Or.inr (Or.inl ⟨j, hj, hEq⟩))
      · rcases h1 with h1t | h1s <;> rcases h2 with h2t | h2s
        · exact Or.inl (Or.inr (Or.inr ⟨c₁, c₂, hne, h1t, h2t⟩))
        · have hw_p : w <+: pStr := hp_max w (h1t.of_prefix (List.prefix_append w [c₁]))
            ((List.prefix_append w [c₂]).trans h2s)
          by_cases hweq : w = pStr
          · exact Or.inr (Or.inl hweq)
          · have hlt : w.length < pStr.length :=
              lt_of_le_of_ne hw_p.length_le fun h => hweq (hw_p.eq_of_length h)
            have h2p : w ++ [c₂] <+: pStr :=
              List.prefix_of_prefix_length_le h2s hp_pre (by simp; omega)
            exact Or.inl (Or.inr (Or.inr ⟨c₁, c₂, hne, h1t, hp_trie.of_prefix h2p⟩))
        · have hw_p : w <+: pStr := hp_max w (h2t.of_prefix (List.prefix_append w [c₂]))
            ((List.prefix_append w [c₁]).trans h1s)
          by_cases hweq : w = pStr
          · exact Or.inr (Or.inl hweq)
          · have hlt : w.length < pStr.length :=
              lt_of_le_of_ne hw_p.length_le fun h => hweq (hw_p.eq_of_length h)
            have h1p : w ++ [c₁] <+: pStr :=
              List.prefix_of_prefix_length_le h1s hp_pre (by simp; omega)
            exact Or.inl (Or.inr (Or.inr ⟨c₁, c₂, hne, hp_trie.of_prefix h1p, h2t⟩))
        · exfalso
          obtain ⟨r₁, hr₁⟩ := h1s; obtain ⟨r₂, hr₂⟩ := h2s
          have hget : (w ++ [c₁] ++ r₁)[w.length]? = (w ++ [c₂] ++ r₂)[w.length]? := by
            rw [hr₁, hr₂]
          exact hne (by simpa [List.append_assoc] using hget)
    · rintro ((rfl | ⟨j, hj, hEq⟩ | ⟨c₁, c₂, hne, h1, h2⟩) | hw | hw)
      · exact Or.inl rfl
      · have hne' : j ≠ i := fun h => hcan.2.1 (h ▸ hj)
        exact Or.inr (Or.inl ⟨j, Or.inr hj, by simpa [hne'] using hEq⟩)
      · exact Or.inr (Or.inr ⟨c₁, c₂, hne, Or.inl h1, Or.inl h2⟩)
      · subst w
        by_cases hcom : IsActiveComTrieNode S pStr
        · rcases hcom with rfl | ⟨j, hj, hEq⟩ | ⟨c₁, c₂, hne, h1, h2⟩
          · exact Or.inl rfl
          · have hne' : j ≠ i := fun h => hcan.2.1 (h ▸ hj)
            exact Or.inr (Or.inl ⟨j, Or.inr hj, by simpa [hne'] using hEq⟩)
          · exact Or.inr (Or.inr ⟨c₁, c₂, hne, Or.inl h1, Or.inl h2⟩)
        · -- `pStr ∈ Trie(S) \ ComTrie(S)`, so `pStr` is a strict prefix of some `S_j`, hence
          -- has a `Trie(S)` extension `cOld ≠ cNew`!
          rcases hp_trie with rfl | ⟨j, hj, hpj⟩
          · exact Or.inl rfl
          · obtain ⟨rOld, hrOld⟩ := hpj
            cases rOld with
            | nil =>
              exfalso; rw [List.append_nil] at hrOld
              exact hcom (Or.inr (Or.inl ⟨j, hj, hrOld.symm⟩))
            | cons cOld rORest =>
              have hne : cOld ≠ cNew := fun h => by
                subst h
                exact hp_cNew_not
                  (Or.inr ⟨j, hj, ⟨rORest, by simpa [List.append_assoc] using hrOld⟩⟩)
              exact Or.inr (Or.inr ⟨cOld, cNew, hne,
                Or.inl (Or.inr ⟨j, hj, ⟨rORest, by simpa [List.append_assoc] using hrOld⟩⟩),
                Or.inr hp_cNew⟩)
      · subst w; exact Or.inr (Or.inl ⟨i, Or.inl rfl, by simp⟩)

/-- Helper: splitting a `ComTrie(S)` edge `(q, d)` at `wNode` (when `S'` adds ONLY `wNode` to
`ComTrie(S)` and preserves `Trie(S)`). -/
theorem activeDes_unique_of_com {S : ActiveSet α} {w d : List α}
    (hw : IsActiveTrieNode S w) (hd : IsActiveComTrieNode S d) (hwd : w <+: d)
    (hmin : ∀ z, IsActiveComTrieNode S z → w <+: z → z <+: d → z = d) :
    activeDes S w = d := by
  obtain ⟨hc, hwp, hsh⟩ := activeDes_spec hw
  have hle : (activeDes S w).length ≤ d.length := hsh d hd hwd
  -- Since both `activeDes S w` and `d` extend `w` in `ComTrie(S)`, either `activeDes S w <+: d`
  -- or they diverge at some `m` strictly between `w` and `d` — wait: `activeDes S w` is the
  -- UNIQUE shortest `ComTrie(S)` descendant of `w`! If `activeDes S w ≠ d`, then `activeDes S w`
  -- and `d` share prefix `w`, and if `¬ (activeDes S w <+: d)`, their LCP `m` satisfies
  -- `w <+: m <+: d` strictly and is branching (hence in `ComTrie(S)`), contradicting `hmin`!
  by_contra hne
  by_cases hpre : activeDes S w <+: d
  · exact hne (hmin _ hc hwp hpre)
  · -- Take the longest common prefix `m` of `activeDes S w` and `d`:
    have hex_div : ∃ k, k < (activeDes S w).length ∧ k < d.length ∧
        (activeDes S w).take k = d.take k ∧
        (activeDes S w)[k]? ≠ d[k]? := by
      have hnot_all : ¬ ∀ k < (activeDes S w).length, (activeDes S w)[k]? = d[k]? := by
        intro hall
        apply hpre
        refine ⟨d.drop (activeDes S w).length, ?_⟩
        refine List.ext_getElem? fun k => ?_
        by_cases hk : k < (activeDes S w).length
        · rw [List.getElem?_append_left hk, hall k hk]
        · rw [List.getElem?_append_right (by omega), List.getElem?_drop]
          congr 1; omega
      push Not at hnot_all
      classical
      let k := Nat.find hnot_all
      have hk_spec := Nat.find_spec hnot_all
      have hk_lt1 : k < (activeDes S w).length := hk_spec.1
      have hk_lt2 : k < d.length := by omega
      refine ⟨k, hk_lt1, hk_lt2, ?_, hk_spec.2⟩
      refine List.ext_getElem? fun j => ?_
      by_cases hj : j < k
      · simp only [List.getElem?_take_of_lt hj]
        exact (Nat.find_min hnot_all hj |> fun h => by
          by_contra hneq; exact h ⟨by omega, hneq⟩)
      · simp [show ¬ j < k by omega]
    obtain ⟨k, hk1, hk2, htk, hdiff⟩ := hex_div
    set m := (activeDes S w).take k
    have hm_len : m.length = k := by simp [m]; omega
    have hwm : w <+: m := by
      have hwk : w.length ≤ k := by
        by_contra hgt
        have h1 : (activeDes S w)[k]? = w[k]? := by
          obtain ⟨r, hr⟩ := hwp; rw [← hr, List.getElem?_append_left (by omega)]
        have h2 : d[k]? = w[k]? := by
          obtain ⟨r, hr⟩ := hwd; rw [← hr, List.getElem?_append_left (by omega)]
        exact hdiff (h1.trans h2.symm)
      exact List.prefix_of_prefix_length_le hwp (List.take_prefix k _) (by omega)
    have hmd : m <+: d := htk ▸ List.take_prefix k d
    have hm_com : IsActiveComTrieNode S m := by
      set c₁ := (activeDes S w)[k]
      set c₂ := d[k]
      have hcne : c₁ ≠ c₂ := fun h => hdiff (by
        rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2]; exact congrArg some h)
      have h1 : m ++ [c₁] <+: activeDes S w := by
        have : (activeDes S w).take (k + 1) = m ++ [c₁] := List.take_succ_eq_append_getElem hk1
        rw [← this]; exact List.take_prefix _ _
      have h2 : m ++ [c₂] <+: d := by
        have : d.take (k + 1) = m ++ [c₂] := by
          rw [List.take_succ_eq_append_getElem hk2, ← htk]
        rw [← this]; exact List.take_prefix _ _
      exact Or.inr (Or.inr ⟨c₁, c₂, hcne,
        (mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S).2.1
          ((obs_suffix_tree_induced S).1 (mem_activeComTrieNodes_iff.mpr hc)))).of_prefix h1,
        (mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S).2.1
          ((obs_suffix_tree_induced S).1 (mem_activeComTrieNodes_iff.mpr hd)))).of_prefix h2⟩)
    have hmeq : m = d := hmin m hm_com hwm hmd
    have := congrArg List.length hmeq; omega

omit [LinearOrder α] in
/-- Helper: character at `(label q).length` of `label v` when `label q ++ [c] <+: label v`. -/
theorem edge_char_eq_of_prefix {u v : List α} {a b : α}
    (h1 : u ++ [a] <+: v) (h2 : v[u.length]? = some b) : a = b := by
  obtain ⟨r, hr⟩ := h1
  have ha : v[u.length]? = some a := by
    rw [← hr, List.append_assoc, List.getElem?_append_right (le_refl _)]; simp
  exact Option.some.inj (ha.symm.trans h2)

/-- Helper: `v` with `label u <+: label v` and `u ≠ v` has `st.nodeChar v (st.depth u) = some c`
with `label u ++ [c] <+: label v`. -/
theorem nodeChar_prefix_ext
    {occ pending st label sufList lN lL lC lLO lR}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ pending st label sufList lN lL lC lLO lR)
    {u v : ℕ} (hu : u ∈ st.activeNodes) (hv : v ∈ st.activeNodes)
    (hpre : label u <+: label v) (hne : u ≠ v) :
    ∃ c, st.nodeChar v (st.depth u) = some c ∧ label u ++ [c] <+: label v := by
  have hlt : (label u).length < (label v).length :=
    lt_of_le_of_ne hpre.length_le fun h => hne (hC.label_inj u hu v hv (hpre.eq_of_length h))
  have hlt' : st.depth u < st.depth v := by rw [hC.depth_eq u hu, hC.depth_eq v hv]; exact hlt
  rw [hC.nodeChar_eq hv hlt', hC.depth_eq u hu]
  obtain ⟨r, hr⟩ := hpre
  cases r with
  | nil =>
    exfalso; rw [List.append_nil] at hr
    exact hne (hC.label_inj u hu v hv hr)
  | cons c rest =>
    refine ⟨c, ?_, ⟨rest, by simpa [List.append_assoc] using hr⟩⟩
    rw [← hr, List.getElem?_append_right (le_refl _)]; simp


/-- Case 1 of Phase 2 (`st.inTrie fullNode = true`): inserts `fullNode` into `ComTrie(S)`. -/
@[expose] def ConcreteSTree.comTrieInsertInTrie (st : ConcreteSTree α) (i fullNode : ℕ) :
    ConcreteSTree α × ℕ :=
  let d := st.desPtr fullNode
  if d = fullNode then
    -- Case 1a: `fullNode` is already a `ComTrie(S)` node.
    ({ st with
        strNode := fun j => if j = i then fullNode else st.strNode j
        strId := fun x => if x = fullNode then some i else st.strId x }, 2)
  else
    -- Case 1b: `fullNode` splits `ComTrie(S)` edge `(q, d)` into `(q, fullNode)` and
    -- `(fullNode, d)`.
    let q := (st.comParent d).getD 0
    match st.nodeChar fullNode (st.depth q), st.nodeChar d (st.depth fullNode) with
    | some cq, some cf =>
      let insCost := (BTree.insertQ 2 cq fullNode (st.comEdges q)).countQueries BTree.orderOracle
      let (stP, pSteps) := st.paintAncestors q false fullNode (st.depth fullNode - st.depth q)
        fullNode
      let st' : ConcreteSTree α := {
        stP with
        strNode := fun j => if j = i then fullNode else stP.strNode j
        strId := fun x => if x = fullNode then some i else stP.strId x
        comParent := fun x =>
          if x = fullNode then some q
          else if x = d then some fullNode
          else stP.comParent x
        comEdges := fun x =>
          if x = fullNode then BTree.insert 2 cf d .leaf
          else if x = q then BTree.insert 2 cq fullNode (stP.comEdges q)
          else stP.comEdges x
        numComEdges := stP.numComEdges + 1
      }
      (st', insCost + pSteps + 4)
    | _, _ => (st, 1)


/-- Phase 2 Case 1 (`st.inTrie fullNode = true`) correctness and `O(|s| + log σ)` cost bound. -/
theorem ConcreteSTree.comTrieInsertInTrie_spec [Fintype α] {S : ActiveSet α}
    {i : ℕ} {s : List α} {hcan : S.CanInsert i s}
    {st label sufList lN lL lC lLO lR}
    (hC : ConcreteSTree.CoreValidRep (α := α) (activeOcc (S.insert i s hcan)) ∅
      st label sufList lN lL lC lLO lR)
    (hT : st.ComTrieValid S label)
    (hids : st.activeStrIds = (S.insert i s hcan).ids)
    (hstr : ∀ j, (st.strArr j).toList = (S.insert i s hcan).strOf j)
    (htot : st.totalStrLen = (S.insert i s hcan).totalLen)
    {fullNode : ℕ} (hfull_mem : fullNode ∈ st.activeNodes) (hfull_lab : label fullNode = s)
    (hin_full : st.inTrie fullNode = true) :
    let (st', cost) := st.comTrieInsertInTrie i fullNode
    st'.Valid (S.insert i s hcan) ∧
    cost ≤ 4 * (Nat.log 2 (Fintype.card α) + 1) + 3 * s.length + 6 := by
  set S' := S.insert i s hcan
  have hfull0 : fullNode ≠ 0 := by
    intro h0; subst h0; exact hcan.1 (hfull_lab.symm.trans hC.label_root)
  have hfull_dep : st.depth fullNode = s.length := by rw [hC.depth_eq fullNode hfull_mem, hfull_lab]
  have hfull_not_str : ∀ j ∈ S.ids, S.strOf j ≠ label fullNode := fun j hj =>
    hfull_lab.symm ▸ hcan.2.2 j hj
  dsimp only [ConcreteSTree.comTrieInsertInTrie]
  have hfull_trie : IsActiveTrieNode S (label fullNode) :=
    (hT.inTrie_spec fullNode hfull_mem).mp hin_full
  have hs_trie : IsActiveTrieNode S s := hfull_lab ▸ hfull_trie
  obtain ⟨htrie_iff, hcom_iff⟩ := trie_com_insert_in_trie hcan hs_trie
  set d := st.desPtr fullNode
  obtain ⟨hd_mem, hd_lab⟩ := hT.desPtr_spec fullNode hfull_mem hin_full
  split_ifs with hdeq
  · -- Case 1a: `d = fullNode`, so `s` is ALREADY a `ComTrie(S)` node!
    have hs_com : IsActiveComTrieNode S s := by
      rw [← hfull_lab, ← hdeq, hd_lab]; exact (activeDes_spec hfull_trie).1
    have hcom_eq : ∀ w, IsActiveComTrieNode S' w ↔ IsActiveComTrieNode S w := fun w => by
      rw [hcom_iff]; exact ⟨fun h => h.elim id fun hw => hw ▸ hs_com, Or.inl⟩
    have hdes_eq : ∀ w, IsActiveTrieNode S w → activeDes S' w = activeDes S w := fun w hw => by
      obtain ⟨hc, hwp, hsh⟩ := activeDes_spec hw
      refine activeDes_unique_of_com ((htrie_iff w).mpr hw) ((hcom_eq _).mpr hc) hwp
        fun z hzc hwz hzd => ?_
      have hlen1 := hsh z ((hcom_eq z).mp hzc) hwz
      exact hzd.eq_of_length (le_antisymm hzd.length_le hlen1)
    refine ⟨⟨hids, hstr, htot, label, sufList, lN, lL, lC, lLO, lR,
      { occ_bounds := hC.occ_bounds, root_mem := hC.root_mem, numActive_eq := hC.numActive_eq,
        lt_next := hC.lt_next, label_root := hC.label_root, depth_eq := hC.depth_eq,
        label_mem := hC.label_mem, label_inj := hC.label_inj, label_surj := hC.label_surj,
        edges_wf := hC.edges_wf, edges_spec := hC.edges_spec, parent_root := hC.parent_root,
        parent_spec := hC.parent_spec, slink_root := hC.slink_root, slink_spec := hC.slink_spec,
        sufDLL := hC.sufDLL, sufCount_eq := hC.sufCount_eq, sufList_mem := hC.sufList_mem,
        totalSuf_eq := hC.totalSuf_eq, lot_valid := hC.lot_valid, lotNodes_eq := hC.lotNodes_eq,
        lotLeaves_eq := hC.lotLeaves_eq, lotChildren_mem := hC.lotChildren_mem,
        numEdges_eq := hC.numEdges_eq },
      { strNode_spec := fun j hj => by
          rcases Finset.mem_insert.mp hj with rfl | hjo
          · simpa [S', hfull_lab] using hfull_mem
          · have hne : j ≠ i := fun h => hcan.2.1 (h ▸ hjo)
            simpa [S', hne] using hT.strNode_spec j hjo
        strId_spec := fun v hv j => by
          by_cases hvf : v = fullNode
          · subst hvf
            simp only [↓reduceIte, Option.some.injEq, S', ActiveSet.insert_ids,
              ActiveSet.insert_strOf, Finset.mem_insert]
            constructor
            · rintro rfl; exact ⟨Or.inl rfl, by simp [hfull_lab]⟩
            · rintro ⟨rfl | hjo, hEq⟩
              · rfl
              · have hne : j ≠ i := fun h => hcan.2.1 (h ▸ hjo)
                simp only [hne, ↓reduceIte] at hEq
                exact absurd hEq.symm (hfull_not_str j hjo)
          · simp only [hvf, ↓reduceIte, hT.strId_spec v hv j, S', ActiveSet.insert_ids,
              ActiveSet.insert_strOf, Finset.mem_insert]
            constructor
            · rintro ⟨hjo, hEq⟩
              have hne : j ≠ i := fun h => hcan.2.1 (h ▸ hjo)
              exact ⟨Or.inr hjo, by simpa [hne] using hEq⟩
            · rintro ⟨rfl | hjo, hEq⟩
              · simp only [↓reduceIte] at hEq
                exact absurd (hC.label_inj v hv fullNode hfull_mem (hEq.trans hfull_lab.symm)) hvf
              · have hne : j ≠ i := fun h => hcan.2.1 (h ▸ hjo)
                exact ⟨hjo, by simpa [hne] using hEq⟩
        inTrie_spec := fun v hv => by rw [hT.inTrie_spec v hv, htrie_iff]
        desPtr_spec := fun v hv hvin => by
          obtain ⟨hdm, hdl⟩ := hT.desPtr_spec v hv hvin
          exact ⟨hdm, hdl.trans (hdes_eq _ ((hT.inTrie_spec v hv).mp hvin)).symm⟩
        comEdges_wf := hT.comEdges_wf
        comEdges_spec := fun u hu c v => by simp only [hT.comEdges_spec u hu c v, hcom_eq]
        comParent_root := hT.comParent_root
        comParent_spec := fun v hv hv0 hvc => hT.comParent_spec v hv hv0 ((hcom_eq _).mp hvc)
        comEdges_nonCom :=
          fun u hu hnc => hT.comEdges_nonCom u hu (fun h => hnc ((hcom_eq _).mpr h))
        numComEdges_eq := hT.numComEdges_eq }⟩, by omega⟩
  · -- Case 1b: `d ≠ fullNode`, split `ComTrie(S)` edge `(q, d)` at `fullNode`!
    have hd_com : IsActiveComTrieNode S (label d) := hd_lab ▸ (activeDes_spec hfull_trie).1
    have hfd_pre : label fullNode <+: label d := hd_lab ▸ (activeDes_spec hfull_trie).2.1
    have hd0 : d ≠ 0 := by
      intro h0; rw [h0] at hfd_pre
      have := List.prefix_nil.mp (hC.label_root ▸ hfd_pre)
      exact hfull0
        (hC.label_inj fullNode hfull_mem 0 hC.root_mem (this.trans hC.label_root.symm))
    obtain ⟨q, hq_mem, cq_old, hcp_d, hlk_qd⟩ := hT.comParent_spec d hd_mem hd0 hd_com
    simp only [hcp_d, Option.getD_some]
    obtain ⟨hq_com, _, _, hqd_ext, hmid_qd⟩ := (hT.comEdges_spec q hq_mem cq_old d).mp hlk_qd
    have hqd_pre : label q <+: label d := (List.prefix_append _ _).trans hqd_ext
    have hs_not_com : ¬ IsActiveComTrieNode S (label fullNode) := fun hfc => by
      have h1 := (activeDes_spec (S := S) ((hT.inTrie_spec fullNode hfull_mem).mp hin_full)).2.2
        (label fullNode) hfc List.prefix_rfl
      have h2 : (label d).length ≤ (label fullNode).length := hd_lab ▸ h1
      exact hdeq (hC.label_inj d hd_mem fullNode hfull_mem
        (hfd_pre.eq_of_length (le_antisymm hfd_pre.length_le h2)).symm)
    have hfq : fullNode ≠ q := fun h => hs_not_com (h ▸ hq_com)
    have hqf_pre : label q <+: label fullNode := by
      by_cases hle : (label q).length ≤ (label fullNode).length
      · exact List.prefix_of_prefix_length_le hqd_pre hfd_pre hle
      · exfalso
        have hfq' : label fullNode <+: label q :=
          List.prefix_of_prefix_length_le hfd_pre hqd_pre (by omega)
        have h1 := (activeDes_spec (S := S) ((hT.inTrie_spec fullNode hfull_mem).mp hin_full)).2.2
          (label q) hq_com hfq'
        have h2 : (label d).length ≤ (label q).length := hd_lab ▸ h1
        have := hqd_ext.length_le; simp at this; omega
    obtain ⟨cq, hnc_q, hqf_ext⟩ := nodeChar_prefix_ext hC hq_mem hfull_mem hqf_pre (Ne.symm hfq)
    obtain ⟨cf, hnc_f, hfd_ext⟩ := nodeChar_prefix_ext hC hfull_mem hd_mem hfd_pre (Ne.symm hdeq)
    rw [hnc_q, hnc_f]; dsimp only
    have hcq_eq : cq = cq_old := by
      obtain ⟨r₁, hr₁⟩ := hqf_ext.trans hfd_pre
      obtain ⟨r₂, hr₂⟩ := hqd_ext
      have hget : (label q ++ [cq] ++ r₁)[(label q).length]? =
          (label q ++ [cq_old] ++ r₂)[(label q).length]? := by rw [hr₁, hr₂]
      simpa [List.append_assoc] using hget
    subst hcq_eq
    have hpaint := ConcreteSTree.paintAncestors_spec hC hq_mem false fullNode
      (st.depth fullNode - st.depth q) fullNode hfull_mem hqf_pre (le_refl _)
    rcases hpt : st.paintAncestors q false fullNode (st.depth fullNode - st.depth q) fullNode with
      ⟨stP, pSteps⟩
    rw [hpt] at hpaint; dsimp only at hpaint ⊢
    obtain ⟨hpSteps, hCP, hpAct, hpIds, hpStr, hpTot, hpDep, hpPar, hpEdg, hpSN, hpSI, hpCE,
      hpCP, hpNCE, hpIn, hpDes⟩ := hpaint
    have hwf_q := hT.comEdges_wf q hq_mem
    have hcost_ins := btree_insertQ_cost_le hwf_q cq fullNode
    have hsz_q : (BTree.insert 2 cq fullNode (st.comEdges q)).size = (st.comEdges q).size := by
      rw [BTree.size_insert hwf_q cq fullNode, hlk_qd]; simp
    have hsz_f : (BTree.insert 2 cf d (.leaf : BTree α ℕ)).size = 1 := by
      rw [BTree.size_insert btree_isWF_leaf cf d, BTree.lookup_leaf, BTree.size_leaf]; simp
    have hlen_qf : (label q).length < (label fullNode).length :=
      lt_of_le_of_ne hqf_pre.length_le fun h => hfq (hC.label_inj fullNode hfull_mem q hq_mem
        (hqf_pre.eq_of_length h).symm)
    have hlen_fd : (label fullNode).length < (label d).length :=
      lt_of_le_of_ne hfd_pre.length_le fun h => hdeq (hC.label_inj d hd_mem fullNode hfull_mem
        (hfd_pre.eq_of_length h).symm)
    -- No `ComTrie(S)` edge `(x, y)` other than `(q, d)` straddles `label fullNode`.
    have hno_strad : ∀ x ∈ st.activeNodes, ∀ b y, BTree.lookup b (st.comEdges x) = some y →
        label x <+: label fullNode → label fullNode <+: label y → x = q ∧ y = d ∧ b = cq := by
      intro x hx b y hlk_xy hxf hfy
      obtain ⟨hx_com, hy_mem, hy_com, hxy_ext, hmid_xy⟩ := (hT.comEdges_spec x hx b y).mp hlk_xy
      have hxy_p : label x <+: label y := (List.prefix_append _ _).trans hxy_ext
      have hxq : x = q := by
        by_cases hle : (label x).length ≤ (label q).length
        · have hxq_p : label x <+: label q := List.prefix_of_prefix_length_le hxf hqf_pre hle
          rcases hmid_xy (label q) hq_com hxq_p (hqf_pre.trans hfy) with h1 | h2
          · exact hC.label_inj x hx q hq_mem h1.symm
          · exfalso; have := hfy.length_le; rw [← h2] at this; omega
        · have hqx_p : label q <+: label x := List.prefix_of_prefix_length_le hqf_pre hxf (by omega)
          rcases hmid_qd (label x) hx_com hqx_p (hxf.trans hfd_pre) with h1 | h2
          · exact hC.label_inj x hx q hq_mem h1
          · exfalso; have := hxf.length_le; rw [h2] at this; omega
      subst x
      have hbc : b = cq := by
        obtain ⟨r₁, hr₁⟩ := hxy_ext; obtain ⟨r₂, hr₂⟩ := hqf_ext
        obtain ⟨t, ht⟩ := hfy
        have h1 : (label q ++ [b] ++ r₁)[(label q).length]? =
          (label fullNode)[(label q).length]? := by
          rw [hr₁, ← ht, List.getElem?_append_left hlen_qf]
        have h2 : (label q ++ [cq] ++ r₂)[(label q).length]? =
          (label fullNode)[(label q).length]? := by
          rw [hr₂]
        have h3 := h1.trans h2.symm
        simpa [List.append_assoc] using h3
      subst b
      exact ⟨rfl, Option.some.inj (hlk_xy.symm.trans hlk_qd), rfl⟩
    refine ⟨⟨hpIds ▸ hids, hpStr ▸ hstr, hpTot ▸ htot, label, sufList, lN, lL, lC, lLO, lR,
      { occ_bounds := hCP.occ_bounds, root_mem := hCP.root_mem, numActive_eq := hCP.numActive_eq,
        lt_next := hCP.lt_next, label_root := hCP.label_root, depth_eq := hCP.depth_eq,
        label_mem := hCP.label_mem, label_inj := hCP.label_inj, label_surj := hCP.label_surj,
        edges_wf := hCP.edges_wf, edges_spec := hCP.edges_spec, parent_root := hCP.parent_root,
        parent_spec := hCP.parent_spec, slink_root := hCP.slink_root, slink_spec := hCP.slink_spec,
        sufDLL := hCP.sufDLL, sufCount_eq := hCP.sufCount_eq, sufList_mem := hCP.sufList_mem,
        totalSuf_eq := hCP.totalSuf_eq, lot_valid := hCP.lot_valid, lotNodes_eq := hCP.lotNodes_eq,
        lotLeaves_eq := hCP.lotLeaves_eq, lotChildren_mem := hCP.lotChildren_mem,
        numEdges_eq := hCP.numEdges_eq },
      { strNode_spec := fun j hj => by
          rw [hpAct, hpSN]
          rcases Finset.mem_insert.mp hj with rfl | hjo
          · simpa [S', hfull_lab] using hfull_mem
          · have hne : j ≠ i := fun h => hcan.2.1 (h ▸ hjo)
            simpa [S', hne] using hT.strNode_spec j hjo
        strId_spec := fun v hv j => by
          rw [hpAct] at hv; rw [hpSI]
          by_cases hvf : v = fullNode
          · subst hvf
            simp only [↓reduceIte, Option.some.injEq, S', ActiveSet.insert_ids,
              ActiveSet.insert_strOf, Finset.mem_insert]
            constructor
            · rintro rfl; exact ⟨Or.inl rfl, by simp [hfull_lab]⟩
            · rintro ⟨rfl | hjo, hEq⟩
              · rfl
              · have hne : j ≠ i := fun h => hcan.2.1 (h ▸ hjo)
                simp only [hne, ↓reduceIte] at hEq
                exact absurd hEq.symm (hfull_not_str j hjo)
          · simp only [hvf, ↓reduceIte, hT.strId_spec v hv j, S', ActiveSet.insert_ids,
              ActiveSet.insert_strOf, Finset.mem_insert]
            constructor
            · rintro ⟨hjo, hEq⟩
              have hne : j ≠ i := fun h => hcan.2.1 (h ▸ hjo)
              exact ⟨Or.inr hjo, by simpa [hne] using hEq⟩
            · rintro ⟨rfl | hjo, hEq⟩
              · simp only [↓reduceIte] at hEq
                exact absurd (hC.label_inj v hv fullNode hfull_mem (hEq.trans hfull_lab.symm)) hvf
              · have hne : j ≠ i := fun h => hcan.2.1 (h ▸ hjo)
                exact ⟨hjo, by simpa [hne] using hEq⟩
        inTrie_spec := fun v hv => by
          rw [hpAct] at hv; dsimp only; rw [hpIn v hv]
          simpa [S', hT.inTrie_spec v hv] using (htrie_iff (label v)).symm
        desPtr_spec := fun v hv hvin => by
          rw [hpAct] at hv
          have hvin0 : st.inTrie v = true := by simpa [hpIn v hv] using hvin
          rw [hpDes v hv]
          have hvt : IsActiveTrieNode S' (label v) :=
            (htrie_iff _).mpr ((hT.inTrie_spec v hv).mp hvin0)
          split_ifs with hbet
          · refine ⟨hpAct ▸ hfull_mem, ?_⟩
            refine (activeDes_unique_of_com hvt ((hcom_iff _).mpr (Or.inr hfull_lab)) hbet.2.1
              fun z hzc hvz hzf => ?_).symm
            rcases (hcom_iff z).mp hzc with hzc0 | rfl
            · exfalso
              rcases hmid_qd z hzc0 (hbet.1.trans hvz) (hzf.trans hfd_pre) with h1 | h2
              · have := hvz.length_le; rw [h1] at this
                exact hbet.2.2 (hC.label_inj v hv q hq_mem
                  (hbet.1.eq_of_length (le_antisymm hbet.1.length_le this)).symm)
              · have := hzf.length_le; rw [h2] at this; omega
            · exact hfull_lab.symm
          · obtain ⟨hdv, hdv_lab⟩ := hT.desPtr_spec v hv hvin0
            refine ⟨hpAct ▸ hdv, ?_⟩
            have hdv_com : IsActiveComTrieNode S (label (st.desPtr v)) :=
              hdv_lab ▸ (activeDes_spec ((hT.inTrie_spec v hv).mp hvin0)).1
            have hdv_pre : label v <+: label (st.desPtr v) :=
              hdv_lab ▸ (activeDes_spec ((hT.inTrie_spec v hv).mp hvin0)).2.1
            refine (activeDes_unique_of_com hvt ((hcom_iff _).mpr (Or.inl hdv_com)) hdv_pre
              fun z hzc hvz hzd => ?_).symm
            rcases (hcom_iff z).mp hzc with hzc0 | rfl
            · have h1 := (activeDes_spec ((hT.inTrie_spec v hv).mp hvin0)).2.2 z hzc0 hvz
              rw [← hdv_lab] at h1
              exact hzd.eq_of_length (le_antisymm hzd.length_le h1)
            · exfalso; apply hbet
              rw [← hfull_lab] at hvz hzd
              have hqv : label q <+: label v := by
                by_cases hle : (label q).length ≤ (label v).length
                · exact List.prefix_of_prefix_length_le hqf_pre hvz hle
                · exfalso
                  have hvq : label v <+: label q :=
                    List.prefix_of_prefix_length_le hvz hqf_pre (by omega)
                  have h1 := (activeDes_spec ((hT.inTrie_spec v hv).mp hvin0)).2.2
                    (label q) hq_com hvq
                  rw [← hdv_lab] at h1
                  have := hzd.length_le; omega
              refine ⟨hqv, hvz, fun h => ?_⟩
              subst v
              have h1 := (activeDes_spec ((hT.inTrie_spec q hq_mem).mp hvin0)).2.2
                (label q) hq_com List.prefix_rfl
              rw [← hdv_lab] at h1
              have := hzd.length_le; omega
        comEdges_wf := fun v hv => by
          rw [hpAct] at hv; dsimp only; rw [hpCE]
          split_ifs with h1 h2
          · exact btree_isWF_leaf.insert cf d
          · subst h2; exact hwf_q.insert cq fullNode
          · exact hT.comEdges_wf v hv
        comEdges_spec := fun x hx b v => by
          rw [hpAct] at hx ⊢; dsimp only; rw [hpCE]
          by_cases hxf : x = fullNode
          · subst x
            simp only [↓reduceIte, BTree.lookup_insert btree_isWF_leaf, BTree.lookup_leaf]
            by_cases hbf : b = cf
            · subst b
              simp only [↓reduceIte, Option.some.injEq]
              constructor
              · rintro rfl
                refine ⟨(hcom_iff _).mpr (Or.inr hfull_lab), hd_mem,
                  (hcom_iff _).mpr (Or.inl hd_com), hfd_ext, fun z hzc hfz hzd => ?_⟩
                rcases (hcom_iff z).mp hzc with hzc0 | rfl
                · rcases hmid_qd z hzc0 (hqf_pre.trans hfz) hzd with h1 | h2
                  · exfalso; have := hfz.length_le; rw [h1] at this; omega
                  · exact Or.inr h2
                · exact Or.inl hfull_lab.symm
              · rintro ⟨_, hv_mem, hv_com, hpre, hmid⟩
                have hfv : label fullNode <+: label v := (List.prefix_append _ _).trans hpre
                have hqv : label q <+: label v := hqf_pre.trans hfv
                rcases (hcom_iff (label v)).mp hv_com with hvc0 | hv_eq
                · have hv_ne_q : q ≠ v := fun h => by
                    have := (h ▸ hfv).length_le; omega
                  -- `d` is the unique `ComTrie(S)` child of `q` along `cq`:
                  have hdv_p : label d <+: label v := by
                    have h1 : IsActiveComTrieNode S (label v) := hvc0
                    -- Since `label fullNode ++ [cf] <+: label d` and `label fullNode ++ [cf] <+:
                    -- label v`,
                    -- `d` and `v` are comparable or diverge below `fullNode`... wait: `d` is the
                    -- shortest `ComTrie(S)` descendant of `label fullNode`!
                    have hdes_v : activeDes S (label fullNode) = label d := hd_lab.symm
                    by_contra hnot
                    -- Wait: use `hT.comEdges_spec`! `q` has a unique `ComTrie(S)` child `c'` with
                    -- `label c' <+: label v`!
                    -- Since `label q ++ [cq] <+: label fullNode <+: label v`, `c'` must be `d`!
                    -- Let's prove `∃ a' c', BTree.lookup a' (st.comEdges q) = some c' ∧ label c'
                    -- <+: label v`:
                    -- Even shorter: let `z` be the minimum-length `ComTrie(S)` ancestor of `label
                    -- v` strictly longer than `label q`!
                    -- That is ALREADY `d` because `q` is `d`'s `comParent`! Wait: `label q ++ [cq]`
                    -- is a prefix of `label v`
                    -- AND `label d`! Look at `activeDes S (label q ++ [cq])`!
                    have hqc_trie : IsActiveTrieNode S (label q ++ [cq]) :=
                      hs_trie.of_prefix (hfull_lab ▸ hqf_ext)
                    have hdes_qc : activeDes S (label q ++ [cq]) = label d := by
                      refine activeDes_unique_of_com hqc_trie hd_com hqd_ext fun z hzc h1z h2z => ?_
                      rcases hmid_qd z hzc ((List.prefix_append _ _).trans h1z) h2z with h1 | h2
                      · exfalso; have := h1z.length_le; rw [h1] at this; simp at this
                      · exact h2
                    have hle_dv : (label d).length ≤ (label v).length := by
                      rw [← hdes_qc]; exact (activeDes_spec hqc_trie).2.2 _ hvc0 (hqf_ext.trans hfv)
                    -- Wait: if `¬ label d <+: label v`, their LCP `m` is branching in `Trie(S)`,
                    -- strictly between `q` and `d` (`label q ++ [cq] <+: m`), contradicting
                    -- `hmid_qd`!
                    have hex_div : ∃ k, k < (label d).length ∧ k < (label v).length ∧
                        (label d).take k = (label v).take k ∧ (label d)[k]? ≠ (label v)[k]? := by
                      have hna : ¬ ∀ k < (label d).length, (label d)[k]? = (label v)[k]? := by
                        intro hall; apply hnot
                        refine ⟨(label v).drop (label d).length, List.ext_getElem? fun k => ?_⟩
                        by_cases hk : k < (label d).length
                        · rw [List.getElem?_append_left hk, hall k hk]
                        · rw [List.getElem?_append_right (by omega),
                          List.getElem?_drop]; congr 1; omega
                      push Not at hna; classical
                      let k := Nat.find hna; have hk := Nat.find_spec hna
                      refine ⟨k, hk.1, by omega, List.ext_getElem? fun j => ?_, hk.2⟩
                      by_cases hj : j < k
                      · simp only [List.getElem?_take_of_lt hj]
                        by_contra hneq; exact Nat.find_min hna hj ⟨by omega, hneq⟩
                      · simp [show ¬ j < k by omega]
                    obtain ⟨k, hk1, hk2, htk, hdiff⟩ := hex_div
                    set m := (label d).take k
                    have hm_len : m.length = k := by simp [m]; omega
                    have hqm : label q ++ [cq] <+: m := by
                      have hle_k : (label q ++ [cq]).length ≤ k := by
                        by_contra hgt
                        have h1 : (label d)[k]? = (label q ++ [cq])[k]? := by
                          obtain ⟨r, hr⟩ := hqd_ext; rw [← hr, List.getElem?_append_left (by omega)]
                        have h2 : (label v)[k]? = (label q ++ [cq])[k]? := by
                          obtain ⟨r, hr⟩ := hqf_ext.trans hfv
                          rw [← hr, List.getElem?_append_left (by omega)]
                        exact hdiff (h1.trans h2.symm)
                      exact List.prefix_of_prefix_length_le hqd_ext (List.take_prefix k _)
                        (by omega)
                    have hm_com : IsActiveComTrieNode S m := by
                      set c₁ := (label d)[k]; set c₂ := (label v)[k]
                      have hcne : c₁ ≠ c₂ := fun h => hdiff (by
                        rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2]
                        exact congrArg some h)
                      have h1 : m ++ [c₁] <+: label d := by
                        have : (label d).take (k + 1) = m ++ [c₁] :=
                          List.take_succ_eq_append_getElem hk1
                        rw [← this]; exact List.take_prefix _ _
                      have h2 : m ++ [c₂] <+: label v := by
                        have : (label v).take (k + 1) = m ++ [c₂] := by
                          rw [List.take_succ_eq_append_getElem hk2, ← htk]
                        rw [← this]; exact List.take_prefix _ _
                      exact Or.inr (Or.inr ⟨c₁, c₂, hcne,
                        (mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S).2.1
                          ((obs_suffix_tree_induced S).1
                            (mem_activeComTrieNodes_iff.mpr hd_com)))).of_prefix h1,
                        (mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S).2.1
                          ((obs_suffix_tree_induced S).1
                            (mem_activeComTrieNodes_iff.mpr hvc0)))).of_prefix h2⟩)
                    rcases hmid_qd m hm_com ((List.prefix_append _ _).trans hqm)
                        (List.take_prefix k _) with h1 | h2
                    · have := hqm.length_le; rw [h1] at this; simp at this
                    · have := congrArg List.length h2; omega
                  rcases hmid (label d) ((hcom_iff _).mpr (Or.inl hd_com)) hfd_pre hdv_p with
                      h1 | h2
                  · exact absurd (hC.label_inj d hd_mem fullNode hfull_mem h1) hdeq
                  · exact hC.label_inj d hd_mem v hv_mem h2
                · exfalso; have := hpre.length_le; rw [hv_eq, hfull_lab] at this; simp at this
            · simp only [hbf, ↓reduceIte, reduceCtorEq, false_iff, not_and]
              rintro _ hv_mem hv_com hpre _
              rcases (hcom_iff (label v)).mp hv_com with hvc0 | hv_eq
              · have hfv : label fullNode <+: label v := (List.prefix_append _ _).trans hpre
                have hqc_trie : IsActiveTrieNode S (label fullNode ++ [b]) :=
                  (mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S).2.1
                    ((obs_suffix_tree_induced S).1
                      (mem_activeComTrieNodes_iff.mpr hvc0)))).of_prefix hpre
                have hcf_trie : IsActiveTrieNode S (label fullNode ++ [cf]) :=
                  (mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S).2.1
                    ((obs_suffix_tree_induced S).1
                      (mem_activeComTrieNodes_iff.mpr hd_com)))).of_prefix hfd_ext
                exact hs_not_com (Or.inr (Or.inr ⟨b, cf, hbf, hqc_trie, hcf_trie⟩))
              · have := hpre.length_le; rw [hv_eq, hfull_lab] at this; simp at this
          · simp only [hxf, ↓reduceIte]
            by_cases hxq : x = q
            · subst x
              simp only [↓reduceIte, BTree.lookup_insert hwf_q]
              by_cases hbc : b = cq
              · subst b
                simp only [↓reduceIte, Option.some.injEq]
                constructor
                · rintro rfl
                  refine ⟨(hcom_iff _).mpr (Or.inl hq_com), hfull_mem,
                    (hcom_iff _).mpr (Or.inr hfull_lab), hqf_ext, fun z hzc hqz hzf => ?_⟩
                  rcases (hcom_iff z).mp hzc with hzc0 | rfl
                  · rcases hmid_qd z hzc0 hqz (hzf.trans hfd_pre) with h1 | h2
                    · exact Or.inl h1
                    · exfalso; have := hzf.length_le; rw [h2] at this; omega
                  · exact Or.inr hfull_lab.symm
                · rintro ⟨_, hv_mem, hv_com, hpre, hmid⟩
                  by_cases hvf : v = fullNode
                  · exact hvf.symm
                  · exfalso
                    rcases (hcom_iff (label v)).mp hv_com with hvc0 | hv_eq
                    · have hqc_trie : IsActiveTrieNode S (label q ++ [cq]) :=
                        hs_trie.of_prefix (hfull_lab ▸ hqf_ext)
                      have hdes_qc : activeDes S (label q ++ [cq]) = label d := by
                        refine activeDes_unique_of_com hqc_trie hd_com hqd_ext
                          fun z hzc h1z h2z => ?_
                        rcases hmid_qd z hzc ((List.prefix_append _ _).trans h1z) h2z with h1 | h2
                        · exfalso; have := h1z.length_le; rw [h1] at this; simp at this
                        · exact h2
                      -- Just as above, `label d <+: label v`, so `label fullNode <+: label v`!
                      have hdv_p : label d <+: label v := by
                        have hle_dv : (label d).length ≤ (label v).length := by
                          rw [← hdes_qc]; exact (activeDes_spec hqc_trie).2.2 _ hvc0 hpre
                        by_contra hnot
                        have hex_div : ∃ k, k < (label d).length ∧ k < (label v).length ∧
                            (label d).take k = (label v).take k ∧
                              (label d)[k]? ≠ (label v)[k]? := by
                          have hna : ¬ ∀ k < (label d).length, (label d)[k]? = (label v)[k]? := by
                            intro hall; apply hnot
                            refine ⟨(label v).drop (label d).length, List.ext_getElem? fun k => ?_⟩
                            by_cases hk : k < (label d).length
                            · rw [List.getElem?_append_left hk, hall k hk]
                            · rw [List.getElem?_append_right (by omega), List.getElem?_drop]
                              congr 1; omega
                          push Not at hna; classical
                          let k := Nat.find hna; have hk := Nat.find_spec hna
                          refine ⟨k, hk.1, by omega, List.ext_getElem? fun j => ?_, hk.2⟩
                          by_cases hj : j < k
                          · simp only [List.getElem?_take_of_lt hj]
                            by_contra hneq; exact Nat.find_min hna hj ⟨by omega, hneq⟩
                          · simp [show ¬ j < k by omega]
                        obtain ⟨k, hk1, hk2, htk, hdiff⟩ := hex_div
                        set m := (label d).take k
                        have hm_len : m.length = k := by simp [m]; omega
                        have hqm : label q ++ [cq] <+: m := by
                          have hle_k : (label q ++ [cq]).length ≤ k := by
                            by_contra hgt
                            have h1 : (label d)[k]? = (label q ++ [cq])[k]? := by
                              obtain ⟨r, hr⟩ := hqd_ext
                              rw [← hr, List.getElem?_append_left (by omega)]
                            have h2 : (label v)[k]? = (label q ++ [cq])[k]? := by
                              obtain ⟨r, hr⟩ := hpre
                              rw [← hr, List.getElem?_append_left (by omega)]
                            exact hdiff (h1.trans h2.symm)
                          exact List.prefix_of_prefix_length_le hqd_ext (List.take_prefix k _)
                            (by omega)
                        have hm_com : IsActiveComTrieNode S m := by
                          set c₁ := (label d)[k]; set c₂ := (label v)[k]
                          have hcne : c₁ ≠ c₂ := fun h => hdiff (by
                            rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2]
                            exact congrArg some h)
                          have h1 : m ++ [c₁] <+: label d := by
                            have : (label d).take (k + 1) = m ++ [c₁] :=
                              List.take_succ_eq_append_getElem hk1
                            rw [← this]; exact List.take_prefix _ _
                          have h2 : m ++ [c₂] <+: label v := by
                            have : (label v).take (k + 1) = m ++ [c₂] := by
                              rw [List.take_succ_eq_append_getElem hk2, ← htk]
                            rw [← this]; exact List.take_prefix _ _
                          exact Or.inr (Or.inr ⟨c₁, c₂, hcne,
                            (mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S).2.1
                              ((obs_suffix_tree_induced S).1
                                (mem_activeComTrieNodes_iff.mpr hd_com)))).of_prefix h1,
                            (mem_activeTrieNodes_iff.mp ((obs_suffix_tree_induced S).2.1
                              ((obs_suffix_tree_induced S).1
                                (mem_activeComTrieNodes_iff.mpr hvc0)))).of_prefix h2⟩)
                        rcases hmid_qd m hm_com ((List.prefix_append _ _).trans hqm)
                            (List.take_prefix k _) with h1 | h2
                        · have := hqm.length_le; rw [h1] at this; simp at this
                        · have := congrArg List.length h2; omega
                      rcases hmid (label fullNode) ((hcom_iff _).mpr (Or.inr hfull_lab))
                          hqf_pre (hfd_pre.trans hdv_p) with h1 | h2
                      · exact hfq (hC.label_inj fullNode hfull_mem q hq_mem h1)
                      · exact hvf (hC.label_inj v hv_mem fullNode hfull_mem h2.symm)
                    · exact hvf
                        (hC.label_inj v hv_mem fullNode hfull_mem (hv_eq.trans hfull_lab.symm))
              · simp only [hbc, ↓reduceIte, hT.comEdges_spec q hq_mem b v]
                constructor
                · rintro ⟨hq0, hvo, hv0, hpre, hmid⟩
                  refine ⟨(hcom_iff _).mpr (Or.inl hq0), hvo, (hcom_iff _).mpr (Or.inl hv0),
                    hpre, fun z hzc hqz hzv => ?_⟩
                  rcases (hcom_iff z).mp hzc with hzc0 | rfl
                  · exact hmid z hzc0 hqz hzv
                  · exfalso
                    have := hno_strad q hq_mem b v
                      ((hT.comEdges_spec q hq_mem b v).mpr ⟨hq0, hvo, hv0, hpre, hmid⟩)
                      (hfull_lab.symm ▸ hqz) (hfull_lab.symm ▸ hzv)
                    exact hbc this.2.2
                · rintro ⟨_, hvo, hv_com, hpre, hmid⟩
                  rcases (hcom_iff (label v)).mp hv_com with hv0 | hv_eq
                  · exact ⟨hq_com, hvo, hv0, hpre,
                      fun z hzc0 hqz hzv => hmid z ((hcom_iff z).mpr (Or.inl hzc0)) hqz hzv⟩
                  · exfalso
                    obtain ⟨r₁, hr₁⟩ := hpre; obtain ⟨r₂, hr₂⟩ := hqf_ext
                    rw [hv_eq, ← hfull_lab] at hr₁
                    have hget : (label q ++ [b] ++ r₁)[(label q).length]? =
                        (label q ++ [cq] ++ r₂)[(label q).length]? := by rw [hr₁, hr₂]
                    exact hbc (by simpa [List.append_assoc] using hget)
            · simp only [hxq, ↓reduceIte, hT.comEdges_spec x hx b v]
              constructor
              · rintro ⟨hx0, hvo, hv0, hpre, hmid⟩
                refine ⟨(hcom_iff _).mpr (Or.inl hx0), hvo, (hcom_iff _).mpr (Or.inl hv0),
                  hpre, fun z hzc hxz hzv => ?_⟩
                rcases (hcom_iff z).mp hzc with hzc0 | rfl
                · exact hmid z hzc0 hxz hzv
                · exfalso
                  have := hno_strad x hx b v
                    ((hT.comEdges_spec x hx b v).mpr ⟨hx0, hvo, hv0, hpre, hmid⟩)
                    (hfull_lab.symm ▸ hxz) (hfull_lab.symm ▸ hzv)
                  exact hxq this.1
              · rintro ⟨hx_com, hvo, hv_com, hpre, hmid⟩
                have hx0 : IsActiveComTrieNode S (label x) :=
                  ((hcom_iff _).mp hx_com).resolve_right fun h =>
                    hxf (hC.label_inj x hx fullNode hfull_mem (h.trans hfull_lab.symm))
                rcases (hcom_iff (label v)).mp hv_com with hv0 | hv_eq
                · exact ⟨hx0, hvo, hv0, hpre,
                    fun z hzc0 hxz hzv => hmid z ((hcom_iff z).mpr (Or.inl hzc0)) hxz hzv⟩
                · exfalso
                  have hxf_p : label x <+: label fullNode := by
                    rw [hfull_lab, ← hv_eq]; exact (List.prefix_append _ _).trans hpre
                  have hlen_x : (label x).length < (label fullNode).length := by
                    have := hpre.length_le; rw [hv_eq, ← hfull_lab] at this; simp at this; omega
                  by_cases hle : (label x).length ≤ (label q).length
                  · have hxq_p : label x <+: label q :=
                      List.prefix_of_prefix_length_le hxf_p hqf_pre hle
                    rcases hmid (label q) ((hcom_iff _).mpr (Or.inl hq_com))
                        hxq_p (hv_eq.symm ▸ hfull_lab.symm ▸ hqf_pre) with h1 | h2
                    · exact hxq (hC.label_inj x hx q hq_mem h1.symm)
                    · exact hfq (hC.label_inj fullNode hfull_mem q hq_mem
                        (hfull_lab.trans (hv_eq.symm.trans h2.symm)))
                  · have hqx_p : label q <+: label x :=
                      List.prefix_of_prefix_length_le hqf_pre hxf_p (by omega)
                    rcases hmid_qd (label x) hx0 hqx_p (hxf_p.trans hfd_pre) with h1 | h2
                    · exact hxq (hC.label_inj x hx q hq_mem h1)
                    · rw [h2] at hlen_x; omega
        comParent_root := by
          rw [hpCP]; simp [hfull0.symm, hd0.symm, hT.comParent_root]
        comParent_spec := fun v hv hv0 hvc => by
          rw [hpAct] at hv ⊢; rw [hpCP, hpCE]
          by_cases hvf : v = fullNode
          · subst hvf
            exact ⟨q, hq_mem, cq, by simp, by simp [hfq.symm, BTree.lookup_insert hwf_q]⟩
          · by_cases hvd : v = d
            · subst hvd
              exact ⟨fullNode, hfull_mem, cf, by simp [hvf],
                by simp [BTree.lookup_insert btree_isWF_leaf]⟩
            · have hv0' : IsActiveComTrieNode S (label v) :=
                ((hcom_iff _).mp hvc).resolve_right fun h =>
                  hvf (hC.label_inj v hv fullNode hfull_mem (h.trans hfull_lab.symm))
              obtain ⟨q', hq'm, b', hcp', hlk'⟩ := hT.comParent_spec v hv hv0 hv0'
              have hq'f : q' ≠ fullNode := fun h =>
                hs_not_com (h ▸ ((hT.comEdges_spec q' hq'm b' v).mp hlk').1)
              refine ⟨q', hq'm, b', by simp [hvf, hvd, hcp'], ?_⟩
              simp only [hq'f, ↓reduceIte]
              by_cases hq'q : q' = q
              · subst hq'q
                have hbc : b' ≠ cq := fun h => by
                  rw [h, hlk_qd] at hlk'; exact hvd (Option.some.inj hlk').symm
                simp [BTree.lookup_insert hwf_q, hbc, hlk']
              · simp [hq'q, hlk']
        comEdges_nonCom := fun x hx hnc => by
          rw [hpAct] at hx; rw [hpCE]
          have hxf : x ≠ fullNode := fun h => hnc (h ▸ (hcom_iff _).mpr (Or.inr hfull_lab))
          have hxq : x ≠ q := fun h => hnc (h ▸ (hcom_iff _).mpr (Or.inl hq_com))
          simp [hxf, hxq, hT.comEdges_nonCom x hx fun h => hnc ((hcom_iff _).mpr (Or.inl h))]
        numComEdges_eq := by
          rw [hpAct, hpNCE, hpCE]
          have hsum : ∑ x ∈ st.activeNodes, (if x = fullNode then BTree.insert 2 cf d .leaf
              else if x = q then BTree.insert 2 cq fullNode (st.comEdges q)
              else st.comEdges x).size = (∑ x ∈ st.activeNodes, (st.comEdges x).size) + 1 := by
            rw [← Finset.add_sum_erase _ _ hfull_mem,
              ← Finset.add_sum_erase _ (fun x => (st.comEdges x).size) hfull_mem]
            have hf0 : (st.comEdges fullNode).size = 0 := by
              rw [hT.comEdges_nonCom fullNode hfull_mem hs_not_com]; rfl
            simp only [↓reduceIte, hsz_f, hf0, Nat.zero_add]
            have hrest : ∑ x ∈ st.activeNodes.erase fullNode,
                (if x = fullNode then BTree.insert 2 cf d .leaf
                  else if x = q then BTree.insert 2 cq fullNode (st.comEdges q)
                  else st.comEdges x).size =
                ∑ x ∈ st.activeNodes.erase fullNode, (st.comEdges x).size := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have hxf : x ≠ fullNode := (Finset.mem_erase.mp hx).1
              simp only [hxf, ↓reduceIte]
              split_ifs with hxq
              · subst hxq; exact hsz_q
              · rfl
            rw [hrest]; omega
          rw [hsum, hT.numComEdges_eq] }⟩, by omega⟩

end ComTrieInsert

end Papers.arxiv_2407_17814
