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

public import Papers.arxiv_2407_17814.SuffixTreeInsertSplit
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log

/-!
# McCreight Online Suffix-Tree Insertion for `ConcreteSTree` (Sections 3.4 & 6.1)

Implements worst-case `O(|s| (log σ + 1))` online insertion of a fresh non-empty string `(i, s)`
into a generalized Weiner suffix tree `ConcreteSTree` (`main.tex:611–617`, Theorem 3), using
`fastScan`, `slowScan`, and the atomic primitives in `SuffixTreeInsertOps`/`SuffixTreeInsertSplit`.
Throughout Phase 1, `ComTrieValid S` is preserved untouched via Observation 2
(`obs_suffix_tree_induced`); Phase 2 (`SuffixTreeInsert.lean`) updates `ComTrieValid` to
`S.insert i s hcan`.

## Main definitions

* `ConcreteSTree.fastScan`, `ConcreteSTree.scanEdgeLcp`, `ConcreteSTree.slowScan`: `O(1)`-char
  edge traversal primitives powered by `LeafOrderTree.getLeaf`.
* `ConcreteSTree.mcCreightStep`, `ConcreteSTree.mcCreightLoop`, `ConcreteSTree.streeInsertOnly`:
  full McCreight suffix-insertion loop inserting all suffixes `s.drop q` (`q = 0, …, |s| - 1`).

## Main results

* `ConcreteSTree.fastScan_spec`, `ConcreteSTree.slowScan_spec`: exact traversal correctness and
  worst-case step/comparison bounds.
* `ConcreteSTree.streeInsertOnly_spec`: establishes `CoreValidRep (activeOcc (S.insert i s hcan)) ∅`
  and preserves `ComTrieValid S` in worst-case `O(|s| (log σ + 1))` time.
-/

public section

namespace Papers.arxiv_2407_17814

open Cslib.Algorithms.Lean.AhoCorasick
open Cslib.DataStructure

section McCreight

section OccQHelpers

variable {α : Type}

/-- Partial occurrence set after inserting the first `q` suffixes `(i, 0), …, (i, q - 1)` of a new
string `(i, s)` into `S`. -/
@[expose] def occQ (S : ActiveSet α) (i q : ℕ) : Finset (ℕ × ℕ) :=
  activeOcc S ∪ (Finset.range q).image fun r => (i, r)

theorem occQ_zero (S : ActiveSet α) (i : ℕ) : occQ S i 0 = activeOcc S := by
  simp [occQ]

theorem activeOcc_subset_occQ (S : ActiveSet α) (i q : ℕ) : activeOcc S ⊆ occQ S i q :=
  Finset.subset_union_left

theorem mem_occQ_not_mem {S : ActiveSet α} {i q : ℕ} (hi : i ∉ S.ids) :
    (i, q) ∉ occQ S i q := by
  simp only [occQ, Finset.mem_union, mem_activeOcc_iff, Finset.mem_image, Finset.mem_range,
    Prod.mk.injEq, not_or, not_and, not_exists]
  exact ⟨fun h => absurd h hi, fun r hr _ hEq => by omega⟩

theorem occQ_succ (S : ActiveSet α) (i q : ℕ) :
    occQ S i (q + 1) = Insert.insert (i, q) (occQ S i q) := by
  ext p
  simp only [occQ, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_insert]
  constructor
  · rintro (h | ⟨r, hr, rfl⟩)
    · exact Or.inr (Or.inl h)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
      · exact Or.inr (Or.inr ⟨r, hlt, rfl⟩)
      · exact Or.inl rfl
  · rintro (rfl | h | ⟨r, hr, rfl⟩)
    · exact Or.inr ⟨q, Nat.lt_succ_self q, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨r, Nat.lt_succ_of_lt hr, rfl⟩

theorem occQ_length_eq {S : ActiveSet α} {i : ℕ} {s : List α} (hcan : S.CanInsert i s) :
    occQ S i s.length = activeOcc (S.insert i s hcan) := by
  ext ⟨j, r⟩
  simp only [occQ, Finset.mem_union, mem_activeOcc_iff, Finset.mem_image, Finset.mem_range,
    Prod.mk.injEq, ActiveSet.insert_ids, ActiveSet.insert_strOf, Finset.mem_insert]
  constructor
  · rintro (⟨hj, hr⟩ | ⟨r', hr', rfl, rfl⟩)
    · have hne : j ≠ i := fun h => hcan.2.1 (h ▸ hj)
      exact ⟨Or.inr hj, by simpa [hne] using hr⟩
    · exact ⟨Or.inl rfl, by simpa using hr'⟩
  · rintro ⟨rfl | hj, hr⟩
    · simp only [↓reduceIte] at hr
      exact Or.inr ⟨r, hr, rfl, rfl⟩
    · have hne : j ≠ i := fun h => hcan.2.1 (h ▸ hj)
      simp only [hne, ↓reduceIte] at hr
      exact Or.inl ⟨hj, hr⟩

theorem isPrefix_tail {x y : List α} (h : x <+: y) : x.tail <+: y.tail := by
  obtain ⟨r, rfl⟩ := h
  cases x <;> simp

theorem take_tail_eq (d : ℕ) (l : List α) : (l.take (d + 1)).tail = l.tail.take d := by
  cases l <;> simp

/-- **Suffix-tail transfer across McCreight steps**: every non-empty `OccSubstr` in `occQ S i q`
has its `.tail` as an `OccSubstr` in `occQ S i (q + 1)`. -/
theorem occSubstr_tail_occQ_succ {S : ActiveSet α} {arr : ℕ → Array α} {i q : ℕ}
    (hstr : ∀ j ∈ S.ids, (arr j).toList = S.strOf j)
    {w : List α} (hw : OccSubstr arr (occQ S i q) w) :
    OccSubstr arr (occQ S i (q + 1)) w.tail := by
  rcases hw with rfl | ⟨⟨j, r⟩, hmem, hpre⟩
  · exact Or.inl rfl
  · cases hw0 : w with
    | nil => exact Or.inl rfl
    | cons a t =>
      cases ht0 : t with
      | nil => exact Or.inl rfl
      | cons b t' =>
        rw [hw0, ht0] at hpre
        have hr1 : r + 1 < (arr j).size := by
          have := hpre.length_le
          simp only [List.length_cons, List.length_drop, Array.length_toList] at this
          omega
        have htail : b :: t' <+: (arr j).toList.drop (r + 1) := by
          have := isPrefix_tail hpre
          simpa [List.tail_drop] using this
        refine Or.inr ⟨(j, r + 1), ?_, htail⟩
        simp only [occQ, Finset.mem_union, mem_activeOcc_iff, Finset.mem_image, Finset.mem_range,
          Prod.mk.injEq] at hmem ⊢
        rcases hmem with ⟨hj, _⟩ | ⟨r', hr', rfl, rfl⟩
        · left
          refine ⟨hj, ?_⟩
          rw [← hstr j hj, Array.length_toList]
          exact hr1
        · right
          exact ⟨r' + 1, by omega, rfl, rfl⟩

end OccQHelpers

variable {α : Type} [LinearOrder α]

/-! ## `fastScan` -/

/-- Outcome of McCreight's skip/count `fastScan` to depth `targetDepth`. -/
inductive FastScanRes (α : Type) where
  /-- Landed directly on an explicit node `u` of depth `targetDepth`. -/
  | atNode (u : ℕ)
  /-- Landed strictly inside edge `(u, c)` (first char `a`, char at `targetDepth` is `chChar`). -/
  | onEdge (u c : ℕ) (a chChar : α)

/-- Skip/count traversal (`fastScan`) from explicit node `u` down to depth `targetDepth` along
`s[q..]`, returning `(result, completedHops, cost)`. -/
@[expose] def ConcreteSTree.fastScan (st : ConcreteSTree α) (s : Array α) (q targetDepth : ℕ) :
    ℕ → ℕ → FastScanRes α × ℕ × ℕ
  | 0, u => (.atNode u, 0, 0)
  | fuel + 1, u =>
    let du := st.depth u
    if du < targetDepth then
      match s[q + du]? with
      | none => (.atNode u, 0, 1)
      | some a =>
        let lq := BTree.lookupQ a (st.edges u)
        let lcost := lq.countQueries BTree.orderOracle
        match BTree.lookup a (st.edges u) with
        | none => (.atNode u, 0, lcost + 1)
        | some c =>
          if targetDepth < st.depth c then
            match st.nodeChar c targetDepth with
            | none => (.atNode u, 0, lcost + 2)
            | some ch => (.onEdge u c a ch, 0, lcost + 3)
          else
            let (res, hops, rcost) := st.fastScan s q targetDepth fuel c
            (res, hops + 1, lcost + 2 + rcost)
    else
      (.atNode u, 0, 1)

theorem ConcreteSTree.fastScan_spec [Fintype α]
    {occ pending st label sufList lN lL lC lLO lR}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ pending st label sufList lN lL lC lLO lR)
    {s : Array α} {q targetDepth : ℕ}
    (hqd : q + targetDepth ≤ s.size)
    (hsub : OccSubstr st.strArr occ ((s.toList.drop q).take targetDepth)) :
    ∀ fuel u, u ∈ st.activeNodes →
      label u <+: (s.toList.drop q).take targetDepth →
      targetDepth - st.depth u ≤ fuel →
      let target := (s.toList.drop q).take targetDepth
      let B := 4 * (Nat.log 2 (Fintype.card α) + 1) + 4
      let (res, hops, cost) := st.fastScan s q targetDepth fuel u
      match res with
      | .atNode x =>
        x ∈ st.activeNodes ∧ label x = target ∧
        st.depth u + hops ≤ st.depth x ∧ cost ≤ (hops + 1) * B
      | .onEdge x c a ch =>
        x ∈ st.activeNodes ∧ BTree.lookup a (st.edges x) = some c ∧
        st.depth x < targetDepth ∧ targetDepth < st.depth c ∧
        label x <+: target ∧ target <+: label c ∧ target ++ [ch] <+: label c ∧
        st.depth u + hops ≤ st.depth x ∧ cost ≤ (hops + 1) * B := by
  set target := (s.toList.drop q).take targetDepth
  set B := 4 * (Nat.log 2 (Fintype.card α) + 1) + 4
  have htarget_len : target.length = targetDepth := by
    simp only [target, List.length_take, List.length_drop, Array.length_toList]; omega
  intro fuel
  induction fuel with
  | zero =>
    intro u hu hpref hfuel
    have hdu : st.depth u = (label u).length := hC.depth_eq u hu
    have hle : (label u).length ≤ targetDepth := htarget_len ▸ hpref.length_le
    have heq : (label u).length = targetDepth := by omega
    have hlab : label u = target := hpref.eq_of_length (by omega)
    simp only [ConcreteSTree.fastScan]
    exact ⟨hu, hlab, by omega, Nat.zero_le _⟩
  | succ fuel ih =>
    intro u hu hpref hfuel
    have hdu : st.depth u = (label u).length := hC.depth_eq u hu
    simp only [ConcreteSTree.fastScan]
    split_ifs with hlt
    · have hqu_lt : q + st.depth u < s.size := by omega
      have hsa : s[q + st.depth u]? = some (s[q + st.depth u]) := Array.getElem?_eq_getElem hqu_lt
      rw [hsa]; dsimp only
      set a := s[q + st.depth u]
      have hua_pre : label u ++ [a] <+: target := by
        obtain ⟨r, hr⟩ := hpref
        have hrne : r ≠ [] := by
          intro h; rw [h, List.append_nil] at hr
          have := congrArg List.length hr; omega
        cases r with
        | nil => exact absurd rfl hrne
        | cons b rest =>
          have hba : b = a := by
            have h1 : target[st.depth u]? = some b := by
              rw [← hr, hdu, List.getElem?_append_right (le_refl _)]
              simp
            have h2 : target[st.depth u]? = some a := by
              simp only [target, List.getElem?_take_of_lt hlt, List.getElem?_drop]
              rw [List.getElem?_eq_getElem (by simp; omega)]; rfl
            exact Option.some.inj (h1.symm.trans h2)
          subst hba
          exact ⟨rest, by simpa [List.append_assoc] using hr⟩
      -- Since `target` is an `OccSubstr`, some active node `v` has `target <+: label v`.
      have hex_child : ∃ c, BTree.lookup a (st.edges u) = some c := by
        rcases hsub with hnil | ⟨r, hr, htr⟩
        · exfalso; rw [hnil] at htarget_len; simp at htarget_len; omega
        · obtain ⟨v, hv, hv_eq⟩ := hC.label_surj _ (Or.inr (Or.inl ⟨r, hr, rfl⟩))
          have huv : label u <+: label v := hpref.trans (hv_eq.symm ▸ htr)
          have hne_uv : u ≠ v := fun h => by
            have := (h ▸ (hv_eq.symm ▸ htr)).length_le; omega
          obtain ⟨a', c, hlk', _, hcv⟩ := hC.exists_child_prefix hu hv huv hne_uv
          have ha' : a' = a := by
            obtain ⟨r₁, hr₁⟩ := ((hC.edges_spec u hu a' c).mp hlk').2.1.trans hcv
            obtain ⟨r₂, hr₂⟩ := hua_pre.trans (hv_eq.symm ▸ htr)
            have hget : (label u ++ [a'] ++ r₁)[(label u).length]? =
                (label u ++ [a] ++ r₂)[(label u).length]? := by rw [hr₁, hr₂]
            simpa [List.append_assoc] using hget
          exact ⟨c, ha' ▸ hlk'⟩
      obtain ⟨c, hlk⟩ := hex_child
      rw [hlk]; dsimp only
      obtain ⟨hc, huc, hmid⟩ := (hC.edges_spec u hu a c).mp hlk
      have hdc : st.depth c = (label c).length := hC.depth_eq c hc
      have hcost_lk : (BTree.lookupQ a (st.edges u)).countQueries BTree.orderOracle ≤
          4 * (Nat.log 2 (Fintype.card α) + 1) :=
        btree_lookupQ_cost_le (hC.edges_wf u hu) a
      -- `label c` and `target` are prefix-comparable (no node lies strictly between `u` and `c`,
      -- and both share `label u ++ [a]` inside a common occurrence `v`).
      have hcomp : target <+: label c ∨ label c <+: target := by
        rcases hsub with hnil | ⟨r, hr, htr⟩
        · exact Or.inl (hnil ▸ List.nil_prefix)
        · obtain ⟨v, hv, hv_eq⟩ := hC.label_surj _ (Or.inr (Or.inl ⟨r, hr, rfl⟩))
          have htv : target <+: label v := hv_eq.symm ▸ htr
          have hne_uv : u ≠ v := fun h => by have := (h ▸ htv).length_le; omega
          obtain ⟨a', c', hlk', _, hc'v⟩ := hC.exists_child_prefix hu hv (hpref.trans htv) hne_uv
          have ha' : a' = a := by
            obtain ⟨r₁, hr₁⟩ := ((hC.edges_spec u hu a' c').mp hlk').2.1.trans hc'v
            obtain ⟨r₂, hr₂⟩ := hua_pre.trans htv
            have hget : (label u ++ [a'] ++ r₁)[(label u).length]? =
                (label u ++ [a] ++ r₂)[(label u).length]? := by rw [hr₁, hr₂]
            simpa [List.append_assoc] using hget
          have hc'c : c' = c := Option.some.inj ((ha' ▸ hlk').symm.trans hlk)
          have hcv : label c <+: label v := hc'c ▸ hc'v
          by_cases hle : target.length ≤ (label c).length
          · exact Or.inl (List.prefix_of_prefix_length_le htv hcv hle)
          · exact Or.inr (List.prefix_of_prefix_length_le hcv htv (by omega))
      split_ifs with htd_lt
      · have htc : target <+: label c := hcomp.elim id fun h => by
          have := h.length_le; omega
        have hch_eq : st.nodeChar c targetDepth = (label c)[targetDepth]? :=
          hC.nodeChar_eq hc htd_lt
        have hch_some : (label c)[targetDepth]? = some ((label c)[targetDepth]'(by omega)) :=
          List.getElem?_eq_getElem (by omega)
        rw [hch_eq, hch_some]; dsimp only
        refine ⟨hu, hlk, hlt, htd_lt, hpref, htc, ?_, by omega, by omega⟩
        obtain ⟨r, hr⟩ := htc
        cases r with
        | nil =>
          exfalso; rw [List.append_nil] at hr
          have := congrArg List.length hr; omega
        | cons ch rest =>
          have hcheq : (label c)[targetDepth]'(by omega) = ch := by
            have h1 : (label c)[targetDepth]? = some ch := by
              rw [← hr, ← htarget_len, List.getElem?_append_right (le_refl _)]
              simp
            exact Option.some.inj (hch_some.symm.trans h1)
          rw [hcheq]
          exact ⟨rest, by simpa [List.append_assoc] using hr⟩
      · have hct : label c <+: target := hcomp.elim (fun h => by
          have := h.length_le
          have heq : target.length = (label c).length := by omega
          rw [h.eq_of_length heq]) id
        have hdu_lt_dc : st.depth u < st.depth c := by
          have := huc.length_le; simp at this; omega
        have hrec := ih c hc hct (by omega)
        rcases hcall : st.fastScan s q targetDepth fuel c with ⟨res, hops, rcost⟩
        rw [hcall] at hrec
        dsimp only at hrec ⊢
        cases res with
        | atNode x =>
          obtain ⟨hx, hxl, hdh, hrc⟩ := hrec
          refine ⟨hx, hxl, by omega, ?_⟩
          have : (hops + 1 + 1) * B = (hops + 1) * B + B := by rw [Nat.succ_mul]
          omega
        | onEdge x c' a' ch' =>
          obtain ⟨hx, hlk', hdx, hdc', hxp, hpc', hch', hdh, hrc⟩ := hrec
          refine ⟨hx, hlk', hdx, hdc', hxp, hpc', hch', by omega, ?_⟩
          have : (hops + 1 + 1) * B = (hops + 1) * B + B := by rw [Nat.succ_mul]
          omega
    · have hle : (label u).length ≤ targetDepth := htarget_len ▸ hpref.length_le
      have heq : (label u).length = targetDepth := by omega
      exact ⟨hu, hpref.eq_of_length (by omega), by omega, by omega⟩

/-! ## `scanEdgeLcp` and `slowScan` -/

/-- Character-by-character match along edge ending at `c`, starting at depth `k`, against
`s[q + k..]`, using `O(1)` `st.nodeChar c k`. Returns `(finalDepth, cost)`. -/
@[expose] def ConcreteSTree.scanEdgeLcp (st : ConcreteSTree α) (s : Array α) (c q : ℕ) :
    ℕ → ℕ → ℕ × ℕ
  | 0, k => (k, 0)
  | fuel + 1, k =>
    if k < st.depth c then
      match s[q + k]?, st.nodeChar c k with
      | some a, some b =>
        if a = b then
          let (k', cost) := st.scanEdgeLcp s c q fuel (k + 1)
          (k', cost + 2)
        else (k, 2)
      | _, _ => (k, 1)
    else (k, 1)

theorem ConcreteSTree.scanEdgeLcp_spec
    {occ pending st label sufList lN lL lC lLO lR}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ pending st label sufList lN lL lC lLO lR)
    {s : Array α} {c q : ℕ} (hc : c ∈ st.activeNodes) :
    ∀ fuel k, k ≤ st.depth c → q + k ≤ s.size →
      (s.toList.drop q).take k <+: label c →
      st.depth c - k ≤ fuel →
      let (k', cost) := st.scanEdgeLcp s c q fuel k
      k ≤ k' ∧ k' ≤ st.depth c ∧ q + k' ≤ s.size ∧
      (s.toList.drop q).take k' <+: label c ∧
      cost ≤ 2 * (k' - k) + 2 ∧
      (k' = st.depth c ∨
        (k' < st.depth c ∧ q + k' = s.size) ∨
        (k' < st.depth c ∧ q + k' < s.size ∧ s[q + k']? ≠ (label c)[k']?)) := by
  have hdc : st.depth c = (label c).length := hC.depth_eq c hc
  intro fuel
  induction fuel with
  | zero =>
    intro k hk_le hqk hpre hfuel
    simp only [ConcreteSTree.scanEdgeLcp]
    exact ⟨le_refl _, hk_le, hqk, hpre, by omega, Or.inl (by omega)⟩
  | succ fuel ih =>
    intro k hk_le hqk hpre hfuel
    simp only [ConcreteSTree.scanEdgeLcp]
    split_ifs with hlt
    · rw [hC.nodeChar_eq hc hlt]
      have hcb_some : (label c)[k]? = some ((label c)[k]'(by omega)) :=
        List.getElem?_eq_getElem (by omega)
      rw [hcb_some]
      by_cases hqk_lt : q + k < s.size
      · rw [Array.getElem?_eq_getElem hqk_lt]; dsimp only
        by_cases heq : s[q + k] = (label c)[k]'(by omega)
        · simp only [heq, ↓reduceIte]
          have hpre' : (s.toList.drop q).take (k + 1) <+: label c := by
            have htk_len : ((s.toList.drop q).take k).length = k := by
              simp only [List.length_take, List.length_drop, Array.length_toList]; omega
            have htk_succ : (s.toList.drop q).take (k + 1) =
                (s.toList.drop q).take k ++ [s[q + k]] := by
              rw [List.take_succ_eq_append_getElem (by simp; omega)]
              simp [List.getElem_drop]
            rw [htk_succ]
            obtain ⟨r, hr⟩ := hpre
            cases r with
            | nil =>
              exfalso; rw [List.append_nil] at hr
              have := congrArg List.length hr; omega
            | cons b rest =>
              have hbe : b = (label c)[k]'(by omega) := by
                have h1 : (label c)[k]? = some b := by
                  have ha := List.getElem?_append_right (l₁ := (s.toList.drop q).take k)
                    (l₂ := b :: rest) (i := k) (by omega)
                  simp only [htk_len, Nat.sub_self, List.getElem?_cons_zero] at ha
                  rw [← hr]; exact ha
                exact Option.some.inj (h1.symm.trans hcb_some)
              exact ⟨rest, by rw [heq, ← hbe]; simpa [List.append_assoc] using hr⟩
          have hrec := ih (k + 1) (by omega) (by omega) hpre' (by omega)
          dsimp only at hrec ⊢
          rcases hcall : st.scanEdgeLcp s c q fuel (k + 1) with ⟨k', rcost⟩
          rw [hcall] at hrec
          obtain ⟨hk1, hk2, hqk', hpre'', hrc, hdisj⟩ := hrec
          exact ⟨by omega, hk2, hqk', hpre'', by omega, hdisj⟩
        · simp only [heq, ↓reduceIte]
          refine ⟨le_refl _, hk_le, hqk, hpre, by omega, Or.inr (Or.inr ⟨hlt, hqk_lt, ?_⟩)⟩
          rw [Array.getElem?_eq_getElem hqk_lt, hcb_some]
          exact fun h => heq (Option.some.inj h)
      · have hnone : s[q + k]? = none := Array.getElem?_eq_none (by omega)
        rw [hnone]; dsimp only
        exact ⟨le_refl _, hk_le, hqk, hpre, by omega, Or.inr (Or.inl ⟨hlt, by omega⟩)⟩
    · exact ⟨le_refl _, hk_le, hqk, hpre, by omega, Or.inl (by omega)⟩

/-- Outcome of `slowScan` from explicit node `u` matching `s[q + depth u..]`. -/
inductive SlowScanRes (α : Type) where
  /-- Reached end of `s.drop q` at explicit node `u` (`label u = s.drop q`). -/
  | atNodeEnd (u : ℕ)
  /-- Stopped at explicit node `u` with missing outgoing character `a`
  (`label u ++ [a] <+: s[q..]`). -/
  | atNodeNew (u : ℕ) (a : α)
  /-- Reached end of `s.drop q` strictly inside edge `(u, c)` (`chChar` continues along `c`). -/
  | onEdgeEnd (u c : ℕ) (a chChar : α)
  /-- Mismatched at depth `d` strictly inside edge `(u, c)` (`newChar ≠ chChar`). -/
  | onEdgeBranch (u c : ℕ) (a chChar newChar : α) (d : ℕ)

/-- Character-by-character descent (`slowScan`) from explicit node `u` along `s[q..]`, returning
`(result, matchedChars, cost)`. -/
@[expose] def ConcreteSTree.slowScan (st : ConcreteSTree α) (s : Array α) (q : ℕ) :
    ℕ → ℕ → SlowScanRes α × ℕ × ℕ
  | 0, u => (.atNodeEnd u, 0, 0)
  | fuel + 1, u =>
    let du := st.depth u
    match s[q + du]? with
    | none => (.atNodeEnd u, 0, 1)
    | some a =>
      let lq := BTree.lookupQ a (st.edges u)
      let lcost := lq.countQueries BTree.orderOracle
      match BTree.lookup a (st.edges u) with
      | none => (.atNodeNew u a, 0, lcost + 1)
      | some c =>
        let (k', scost) := st.scanEdgeLcp s c q (st.depth c - (du + 1)) (du + 1)
        if k' = st.depth c then
          let (res, matched, rcost) := st.slowScan s q fuel c
          (res, (k' - du) + matched, lcost + scost + 2 + rcost)
        else
          match s[q + k']?, st.nodeChar c k' with
          | none, some ch => (.onEdgeEnd u c a ch, k' - du, lcost + scost + 2)
          | some nc, some ch => (.onEdgeBranch u c a ch nc k', k' - du, lcost + scost + 2)
          | _, _ => (.atNodeEnd u, k' - du, lcost + scost + 2)

theorem ConcreteSTree.slowScan_spec [Fintype α]
    {occ pending st label sufList lN lL lC lLO lR}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ pending st label sufList lN lL lC lLO lR)
    {s : Array α} {q : ℕ} (hq_le : q ≤ s.size) :
    ∀ fuel u, u ∈ st.activeNodes →
      label u <+: s.toList.drop q →
      s.size - (q + st.depth u) + 1 ≤ fuel →
      let w := s.toList.drop q
      let B := 4 * (Nat.log 2 (Fintype.card α) + 1) + 4
      let (res, matched, cost) := st.slowScan s q fuel u
      match res with
      | .atNodeEnd x =>
        x ∈ st.activeNodes ∧ label x = w ∧
        st.depth u ≤ st.depth x ∧ st.depth u + matched = st.depth x ∧
        cost ≤ (matched + 1) * B
      | .atNodeNew x a =>
        x ∈ st.activeNodes ∧ BTree.lookup a (st.edges x) = none ∧
        label x ++ [a] <+: w ∧
        st.depth u ≤ st.depth x ∧ st.depth u + matched = st.depth x ∧
        cost ≤ (matched + 1) * B
      | .onEdgeEnd x c a ch =>
        x ∈ st.activeNodes ∧ BTree.lookup a (st.edges x) = some c ∧
        label x <+: w ∧ w <+: label c ∧ w ≠ label x ∧ w ≠ label c ∧
        w ++ [ch] <+: label c ∧
        st.depth u ≤ st.depth x ∧ st.depth u + matched = w.length ∧
        cost ≤ (matched + 1) * B
      | .onEdgeBranch x c a ch nc d =>
        x ∈ st.activeNodes ∧ BTree.lookup a (st.edges x) = some c ∧
        nc ≠ ch ∧ (label x).length < d ∧ d < (label c).length ∧
        label x <+: w.take d ∧ w.take d <+: label c ∧
        w.take d ++ [ch] <+: label c ∧ w.take d ++ [nc] <+: w ∧
        st.depth u ≤ st.depth x ∧ st.depth u + matched = d ∧
        cost ≤ (matched + 1) * B := by
  set w := s.toList.drop q
  set B := 4 * (Nat.log 2 (Fintype.card α) + 1) + 4
  intro fuel
  induction fuel with
  | zero =>
    intro u _ _ hfuel; omega
  | succ fuel ih =>
    intro u hu hpref hfuel
    have hdu : st.depth u = (label u).length := hC.depth_eq u hu
    have hqu_le : q + st.depth u ≤ s.size := by
      have := hpref.length_le; simp only [w, List.length_drop, Array.length_toList] at this; omega
    simp only [ConcreteSTree.slowScan]
    by_cases hqu_lt : q + st.depth u < s.size
    · rw [Array.getElem?_eq_getElem hqu_lt]; dsimp only
      set a := s[q + st.depth u]
      have hua_pre : label u ++ [a] <+: w := by
        obtain ⟨r, hr⟩ := hpref
        cases r with
        | nil =>
          exfalso; rw [List.append_nil] at hr
          have := congrArg List.length hr
          simp only [w, List.length_drop, Array.length_toList] at this; omega
        | cons b rest =>
          have hba : b = a := by
            have h1 : w[st.depth u]? = some b := by
              rw [← hr, hdu, List.getElem?_append_right (le_refl _)]; simp
            have h2 : w[st.depth u]? = some a := by
              simp only [w, List.getElem?_drop]
              rw [List.getElem?_eq_getElem (by simp; omega)]; rfl
            exact Option.some.inj (h1.symm.trans h2)
          subst hba
          exact ⟨rest, by simpa [List.append_assoc] using hr⟩
      have hcost_lk : (BTree.lookupQ a (st.edges u)).countQueries BTree.orderOracle ≤
          4 * (Nat.log 2 (Fintype.card α) + 1) :=
        btree_lookupQ_cost_le (hC.edges_wf u hu) a
      rcases hlk : BTree.lookup a (st.edges u) with _ | c
      · dsimp only
        exact ⟨hu, hlk, hua_pre, le_refl _, Nat.add_zero _, by omega⟩
      · dsimp only
        obtain ⟨hc, huc, _⟩ := (hC.edges_spec u hu a c).mp hlk
        have hdc : st.depth c = (label c).length := hC.depth_eq c hc
        have hdu1_le : st.depth u + 1 ≤ st.depth c := by
          have := huc.length_le; simp at this; omega
        have htake1 : w.take (st.depth u + 1) <+: label c := by
          have hEq : w.take (st.depth u + 1) = label u ++ [a] := by
            obtain ⟨r, hr⟩ := hua_pre
            rw [← hr, List.take_left' (by simp [hdu])]
          rw [hEq]; exact huc
        have hscan := ConcreteSTree.scanEdgeLcp_spec hC (s := s) (q := q) hc
          (st.depth c - (st.depth u + 1)) (st.depth u + 1) hdu1_le (by omega) htake1 (le_refl _)
        dsimp only at hscan ⊢
        rcases hsc : st.scanEdgeLcp s c q (st.depth c - (st.depth u + 1)) (st.depth u + 1) with
          ⟨k', scost⟩
        rw [hsc] at hscan
        dsimp only at hscan ⊢
        obtain ⟨hk1, hk2, hqk', hpre_k', hsc_le, hdisj⟩ := hscan
        have hstep_cost : (BTree.lookupQ a (st.edges u)).countQueries BTree.orderOracle +
            scost + 2 ≤ (k' - st.depth u) * B := by
          have h1 : 1 ≤ k' - st.depth u := by omega
          have h2 : B ≤ (k' - st.depth u) * B := Nat.le_mul_of_pos_left B h1
          have h3 : 2 * (k' - (st.depth u + 1)) ≤ (k' - st.depth u - 1) * B := by
            have hB2 : 2 ≤ B := by omega
            calc
              2 * (k' - (st.depth u + 1)) = (k' - st.depth u - 1) * 2 := by
                rw [Nat.mul_comm, Nat.sub_sub]
              _ ≤ (k' - st.depth u - 1) * B := Nat.mul_le_mul_left _ hB2
          have hmul : (k' - st.depth u - 1) * B + B = (k' - st.depth u) * B := by
            conv_rhs => rw [show k' - st.depth u = (k' - st.depth u - 1) + 1 by omega]
            rw [Nat.add_mul, Nat.one_mul]
          omega
        split_ifs with hkeq
        · have hc_pre : label c <+: w := by
            have hlen : (w.take k').length = (label c).length := by
              simp only [w, List.length_take, List.length_drop, Array.length_toList]; omega
            rw [← hpre_k'.eq_of_length hlen]
            exact List.take_prefix k' w
          have hrec := ih c hc hc_pre (by omega)
          rcases hcall : st.slowScan s q fuel c with ⟨res, matched, rcost⟩
          rw [hcall] at hrec
          dsimp only at hrec ⊢
          have hmul_add : (k' - st.depth u) * B + (matched + 1) * B =
              (k' - st.depth u + matched + 1) * B := by
            rw [← Nat.add_mul, Nat.add_assoc]
          cases res with
          | atNodeEnd x =>
            obtain ⟨hx, hxl, hdx, hdm, hrc⟩ := hrec
            exact ⟨hx, hxl, by omega, by omega, by omega⟩
          | atNodeNew x a' =>
            obtain ⟨hx, hlk', hxp, hdx, hdm, hrc⟩ := hrec
            exact ⟨hx, hlk', hxp, by omega, by omega, by omega⟩
          | onEdgeEnd x c' a' ch' =>
            obtain ⟨hx, hlk', h1, h2, h3, h4, h5, hdx, hdm, hrc⟩ := hrec
            exact ⟨hx, hlk', h1, h2, h3, h4, h5, by omega, by omega, by omega⟩
          | onEdgeBranch x c' a' ch' nc' d' =>
            obtain ⟨hx, hlk', h1, h2, h3, h4, h5, h6, h7, hdx, hdm, hrc⟩ := hrec
            exact ⟨hx, hlk', h1, h2, h3, h4, h5, h6, h7, by omega, by omega, by omega⟩
        · have hk_lt : k' < st.depth c := by omega
          have hch_eq : st.nodeChar c k' = (label c)[k']? := hC.nodeChar_eq hc hk_lt
          have hch_some : (label c)[k']? = some ((label c)[k']'(by omega)) :=
            List.getElem?_eq_getElem (by omega)
          rw [hch_eq, hch_some]
          set ch := (label c)[k']'(by omega)
          have htk_len : (w.take k').length = k' := by
            simp only [w, List.length_take, List.length_drop, Array.length_toList]; omega
          have hch_ext : w.take k' ++ [ch] <+: label c := by
            obtain ⟨r, hr⟩ := hpre_k'
            cases r with
            | nil =>
              exfalso; rw [List.append_nil] at hr
              have := congrArg List.length hr
              change (w.take k').length = (label c).length at this
              omega
            | cons b rest =>
              have hbe : b = ch := by
                have h1 : (label c)[k']? = some b := by
                  have ha := List.getElem?_append_right (l₁ := w.take k')
                    (l₂ := b :: rest) (i := k') (by omega)
                  simp only [htk_len, Nat.sub_self, List.getElem?_cons_zero] at ha
                  rw [← hr]; exact ha
                exact Option.some.inj (h1.symm.trans hch_some)
              exact ⟨rest, by rw [← hbe]; simpa [List.append_assoc] using hr⟩
          have hmul_le : (k' - st.depth u) * B ≤ (k' - st.depth u + 1) * B :=
            Nat.mul_le_mul_right B (Nat.le_succ _)
          rcases hdisj with hbad | ⟨_, hqk_eq⟩ | ⟨_, hqk_lt, hne⟩
          · exact absurd hbad hkeq
          · have hnone : s[q + k']? = none := Array.getElem?_eq_none (by omega)
            rw [hnone]; dsimp only
            have hw_eq : w.take k' = w := List.take_of_length_le (by
              simp only [w, List.length_drop, Array.length_toList]; omega)
            rw [hw_eq] at hpre_k' hch_ext
            have hw_len : w.length = k' := by rw [← hw_eq, htk_len]
            refine ⟨hu, hlk, hpref, hpre_k', fun h => by rw [h] at hw_len; omega,
              fun h => by rw [h] at hw_len; omega, hch_ext, le_refl _, by omega, by omega⟩
          · rw [Array.getElem?_eq_getElem hqk_lt]; dsimp only
            set nc := s[q + k']
            have hne_ch : nc ≠ ch := by
              intro h; apply hne
              rw [Array.getElem?_eq_getElem hqk_lt, hch_some]
              exact congrArg some h
            have hup : label u <+: w.take k' := by
              exact List.prefix_of_prefix_length_le hpref (List.take_prefix k' w) (by omega)
            have hnc_ext : w.take k' ++ [nc] <+: w := by
              have htk_succ : w.take (k' + 1) = w.take k' ++ [nc] := by
                rw [List.take_succ_eq_append_getElem (by
                  simp only [w, List.length_drop, Array.length_toList]; omega)]
                simp [w, nc, List.getElem_drop]
              rw [← htk_succ]; exact List.take_prefix (k' + 1) w
            refine ⟨hu, hlk, hne_ch, by omega, by omega, hup, hpre_k', hch_ext, hnc_ext,
              le_refl _, by omega, by omega⟩
    · have hnone : s[q + st.depth u]? = none := Array.getElem?_eq_none (by omega)
      rw [hnone]; dsimp only
      have hw_len : w.length = st.depth u := by
        simp only [w, List.length_drop, Array.length_toList]; omega
      have hlab : label u = w := hpref.eq_of_length (by omega)
      exact ⟨hu, hlab, le_refl _, Nat.add_zero _, by omega⟩

/-! ## McCreight Step and Loop (`streeInsertOnly`) -/

/-- Runtime state threaded across the `|s|` steps of McCreight's online suffix insertion. -/
structure McCreightState (α : Type) where
  /-- Current concrete generalized suffix tree. -/
  st : ConcreteSTree α
  /-- Explicit anchor node `u` whose label is a prefix of `s.drop q`. -/
  anchor : ℕ
  /-- Known `OccSubstr` prefix depth `targetDepth ≥ st.depth anchor` of `s.drop q`. -/
  targetDepth : ℕ
  /-- Pending newly-split branching internal node from step `q - 1` awaiting its `slink`. -/
  pendingHead : Option ℕ
  /-- Pending newly-created suffix node `v_{q-1}` from step `q - 1` awaiting
  `slink v_{q-1} = v_q`. -/
  pendingLeaf : Option ℕ
  /-- Node representing the full string `s = s.drop 0` (recorded at `q = 0`). -/
  fullStrNode : ℕ

/-- Resolve an optional pending suffix link `some v ↦ sv` in `O(1)`. -/
@[expose] def ConcreteSTree.resolveOptSlink (st : ConcreteSTree α) (opt : Option ℕ) (sv : ℕ) :
    ConcreteSTree α :=
  match opt with
  | none => st
  | some v => st.setSlink v sv

omit [LinearOrder α] in
@[simp] theorem ConcreteSTree.resolveOptSlink_none (st : ConcreteSTree α) (sv : ℕ) :
    st.resolveOptSlink none sv = st := rfl

omit [LinearOrder α] in
@[simp] theorem ConcreteSTree.resolveOptSlink_some (st : ConcreteSTree α) (v sv : ℕ) :
    st.resolveOptSlink (some v) sv = st.setSlink v sv := rfl

/-- Advance anchor across `slink` for the next suffix `q + 1`: `0` stays `0`, non-root `u` follows
`st.slink u`. -/
@[expose] def ConcreteSTree.nextAnchor (st : ConcreteSTree α) (u : ℕ) : ℕ :=
  if u = 0 then 0 else (st.slink u).getD 0

/-- Single McCreight step inserting suffix `(i, q)` (`q < s.size`), returning
`(nextState, fastHops, slowMatched, cost)`. -/
@[expose] def mcCreightStep (ms : McCreightState α) (i : ℕ) (s : Array α) (q : ℕ) :
    McCreightState α × ℕ × ℕ × ℕ :=
  let st := ms.st
  let remLen := s.size - q
  let (fres, hops, fcost) :=
    st.fastScan s q ms.targetDepth (ms.targetDepth - st.depth ms.anchor) ms.anchor
  match fres with
  | .onEdge x c a ch =>
    if ms.targetDepth = remLen then
      -- Op C: `s.drop q` itself lies strictly inside `(x, c)`.
      let (st1, wNode, opCost) := st.splitEdgeMark x c a ch remLen (i, q)
      let st2 := st1.resolveOptSlink ms.pendingHead wNode
      let st3 := st2.resolveOptSlink ms.pendingLeaf wNode
      let st4 := if q + 1 = s.size then st3.setSlink wNode 0 else st3
      let nextAnc := st4.nextAnchor x
      let nextTD := remLen - 1
      let nextLeaf := if q + 1 = s.size then none else some wNode
      let fnode := if q = 0 then wNode else ms.fullStrNode
      ({ st := st4, anchor := nextAnc, targetDepth := nextTD, pendingHead := none,
          pendingLeaf := nextLeaf, fullStrNode := fnode }, hops, 0, fcost + opCost + 4)
    else
      -- Op D: branching node `wNode` at `targetDepth`, new leaf `z` for `s.drop q`.
      match s[q + ms.targetDepth]? with
      | none => (ms, hops, 0, fcost + 1)
      | some nc =>
        let (st1, wNode, z, opCost) := st.splitEdgeAttach x c a ch nc ms.targetDepth remLen (i, q)
        let st2 := st1.resolveOptSlink ms.pendingHead wNode
        let st3 := st2.resolveOptSlink ms.pendingLeaf z
        let st4 := if ms.targetDepth = 1 then st3.setSlink wNode 0 else st3
        let st5 := if q + 1 = s.size then st4.setSlink z 0 else st4
        let nextAnc := if ms.targetDepth = 1 then 0 else st5.nextAnchor x
        let nextTD := ms.targetDepth - 1
        let nextHead := if ms.targetDepth = 1 then none else some wNode
        let nextLeaf := if q + 1 = s.size then none else some z
        let fnode := if q = 0 then z else ms.fullStrNode
        ({ st := st5, anchor := nextAnc, targetDepth := nextTD, pendingHead := nextHead,
            pendingLeaf := nextLeaf, fullStrNode := fnode }, hops, 0, fcost + opCost + 5)
  | .atNode x0 =>
    let st0 := st.resolveOptSlink ms.pendingHead x0
    let (sres, matched, scost) :=
      st0.slowScan s q (s.size - (q + st0.depth x0) + 1) x0
    match sres with
    | .atNodeEnd u =>
      let st1 := st0.markSufAt u (i, q)
      let st2 := st1.resolveOptSlink ms.pendingLeaf u
      let nextAnc := st2.nextAnchor u
      let nextTD := st2.depth nextAnc
      let fnode := if q = 0 then u else ms.fullStrNode
      ({ st := st2, anchor := nextAnc, targetDepth := nextTD, pendingHead := none,
          pendingLeaf := none, fullStrNode := fnode }, hops, matched, fcost + scost + 4)
    | .atNodeNew u a =>
      let (st1, z, opCost) := st0.attachLeafAt u a remLen (i, q)
      let st2 := st1.resolveOptSlink ms.pendingLeaf z
      let st3 := if q + 1 = s.size then st2.setSlink z 0 else st2
      let nextAnc := st3.nextAnchor u
      let nextTD := st3.depth nextAnc
      let nextLeaf := if q + 1 = s.size then none else some z
      let fnode := if q = 0 then z else ms.fullStrNode
      ({ st := st3, anchor := nextAnc, targetDepth := nextTD, pendingHead := none,
          pendingLeaf := nextLeaf, fullStrNode := fnode },
        hops, matched, fcost + scost + opCost + 4)
    | .onEdgeEnd u c a ch =>
      let (st1, wNode, opCost) := st0.splitEdgeMark u c a ch remLen (i, q)
      let st2 := st1.resolveOptSlink ms.pendingLeaf wNode
      let st3 := if q + 1 = s.size then st2.setSlink wNode 0 else st2
      let nextAnc := st3.nextAnchor u
      let nextTD := remLen - 1
      let nextLeaf := if q + 1 = s.size then none else some wNode
      let fnode := if q = 0 then wNode else ms.fullStrNode
      ({ st := st3, anchor := nextAnc, targetDepth := nextTD, pendingHead := none,
          pendingLeaf := nextLeaf, fullStrNode := fnode },
        hops, matched, fcost + scost + opCost + 4)
    | .onEdgeBranch u c a ch nc d =>
      let (st1, wNode, z, opCost) := st0.splitEdgeAttach u c a ch nc d remLen (i, q)
      let st2 := st1.resolveOptSlink ms.pendingLeaf z
      let st3 := if d = 1 then st2.setSlink wNode 0 else st2
      let st4 := if q + 1 = s.size then st3.setSlink z 0 else st3
      let nextAnc := if d = 1 then 0 else st4.nextAnchor u
      let nextTD := d - 1
      let nextHead := if d = 1 then none else some wNode
      let nextLeaf := if q + 1 = s.size then none else some z
      let fnode := if q = 0 then z else ms.fullStrNode
      ({ st := st4, anchor := nextAnc, targetDepth := nextTD, pendingHead := nextHead,
          pendingLeaf := nextLeaf, fullStrNode := fnode },
        hops, matched, fcost + scost + opCost + 5)

/-- Pending node set determined by `(pendingHead, pendingLeaf)`. -/
@[expose] def mcPending (pHead pLeaf : Option ℕ) : Finset ℕ :=
  pHead.toFinset ∪ pLeaf.toFinset

theorem mcPending_eq_union (pHead pLeaf : Option ℕ) :
    mcPending pHead pLeaf = pHead.toFinset ∪ pLeaf.toFinset := rfl

theorem mem_mcPending_iff {pHead pLeaf : Option ℕ} {x : ℕ} :
    x ∈ mcPending pHead pLeaf ↔ pHead = some x ∨ pLeaf = some x := by
  simp [mcPending]

@[simp] theorem mcPending_none_none : mcPending none none = ∅ := by simp [mcPending]
@[simp] theorem mcPending_some_none (a : ℕ) : mcPending (some a) none = {a} := by simp [mcPending]
@[simp] theorem mcPending_none_some (b : ℕ) : mcPending none (some b) = {b} := by simp [mcPending]
@[simp] theorem mcPending_some_some (a b : ℕ) : mcPending (some a) (some b) = {a, b} := by
  simp [mcPending]

theorem mcCreightStep_of_onEdge {ms : McCreightState α} {i q x c hops fcost : ℕ} {s : Array α}
    {a ch : α}
    (hfs : ms.st.fastScan s q ms.targetDepth (ms.targetDepth - ms.st.depth ms.anchor) ms.anchor =
      (.onEdge x c a ch, hops, fcost)) :
    mcCreightStep ms i s q =
      let st := ms.st
      let remLen := s.size - q
      if ms.targetDepth = remLen then
        let (st1, wNode, opCost) := st.splitEdgeMark x c a ch remLen (i, q)
        let st2 := st1.resolveOptSlink ms.pendingHead wNode
        let st3 := st2.resolveOptSlink ms.pendingLeaf wNode
        let st4 := if q + 1 = s.size then st3.setSlink wNode 0 else st3
        let nextAnc := st4.nextAnchor x
        let nextTD := remLen - 1
        let nextLeaf := if q + 1 = s.size then none else some wNode
        let fnode := if q = 0 then wNode else ms.fullStrNode
        ({ st := st4, anchor := nextAnc, targetDepth := nextTD, pendingHead := none,
            pendingLeaf := nextLeaf, fullStrNode := fnode }, hops, 0, fcost + opCost + 4)
      else
        match s[q + ms.targetDepth]? with
        | none => (ms, hops, 0, fcost + 1)
        | some nc =>
          let (st1, wNode, z, opCost) :=
            st.splitEdgeAttach x c a ch nc ms.targetDepth remLen (i, q)
          let st2 := st1.resolveOptSlink ms.pendingHead wNode
          let st3 := st2.resolveOptSlink ms.pendingLeaf z
          let st4 := if ms.targetDepth = 1 then st3.setSlink wNode 0 else st3
          let st5 := if q + 1 = s.size then st4.setSlink z 0 else st4
          let nextAnc := if ms.targetDepth = 1 then 0 else st5.nextAnchor x
          let nextTD := ms.targetDepth - 1
          let nextHead := if ms.targetDepth = 1 then none else some wNode
          let nextLeaf := if q + 1 = s.size then none else some z
          let fnode := if q = 0 then z else ms.fullStrNode
          ({ st := st5, anchor := nextAnc, targetDepth := nextTD, pendingHead := nextHead,
              pendingLeaf := nextLeaf, fullStrNode := fnode }, hops, 0, fcost + opCost + 5) := by
  simp [mcCreightStep, hfs]

theorem mcCreightStep_of_atNode {ms : McCreightState α} {i q x0 hops fcost : ℕ} {s : Array α}
    (hfs : ms.st.fastScan s q ms.targetDepth (ms.targetDepth - ms.st.depth ms.anchor) ms.anchor =
      (.atNode x0, hops, fcost)) :
    mcCreightStep ms i s q =
      let remLen := s.size - q
      let st0 := ms.st.resolveOptSlink ms.pendingHead x0
      let (sres, matched, scost) := st0.slowScan s q (s.size - (q + st0.depth x0) + 1) x0
      match sres with
      | .atNodeEnd u =>
        let st1 := st0.markSufAt u (i, q)
        let st2 := st1.resolveOptSlink ms.pendingLeaf u
        let nextAnc := st2.nextAnchor u
        let nextTD := st2.depth nextAnc
        let fnode := if q = 0 then u else ms.fullStrNode
        ({ st := st2, anchor := nextAnc, targetDepth := nextTD, pendingHead := none,
            pendingLeaf := none, fullStrNode := fnode }, hops, matched, fcost + scost + 4)
      | .atNodeNew u a =>
        let (st1, z, opCost) := st0.attachLeafAt u a remLen (i, q)
        let st2 := st1.resolveOptSlink ms.pendingLeaf z
        let st3 := if q + 1 = s.size then st2.setSlink z 0 else st2
        let nextAnc := st3.nextAnchor u
        let nextTD := st3.depth nextAnc
        let nextLeaf := if q + 1 = s.size then none else some z
        let fnode := if q = 0 then z else ms.fullStrNode
        ({ st := st3, anchor := nextAnc, targetDepth := nextTD, pendingHead := none,
            pendingLeaf := nextLeaf, fullStrNode := fnode },
          hops, matched, fcost + scost + opCost + 4)
      | .onEdgeEnd u c a ch =>
        let (st1, wNode, opCost) := st0.splitEdgeMark u c a ch remLen (i, q)
        let st2 := st1.resolveOptSlink ms.pendingLeaf wNode
        let st3 := if q + 1 = s.size then st2.setSlink wNode 0 else st2
        let nextAnc := st3.nextAnchor u
        let nextTD := remLen - 1
        let nextLeaf := if q + 1 = s.size then none else some wNode
        let fnode := if q = 0 then wNode else ms.fullStrNode
        ({ st := st3, anchor := nextAnc, targetDepth := nextTD, pendingHead := none,
            pendingLeaf := nextLeaf, fullStrNode := fnode },
          hops, matched, fcost + scost + opCost + 4)
      | .onEdgeBranch u c a ch nc d =>
        let (st1, wNode, z, opCost) := st0.splitEdgeAttach u c a ch nc d remLen (i, q)
        let st2 := st1.resolveOptSlink ms.pendingLeaf z
        let st3 := if d = 1 then st2.setSlink wNode 0 else st2
        let st4 := if q + 1 = s.size then st3.setSlink z 0 else st3
        let nextAnc := if d = 1 then 0 else st4.nextAnchor u
        let nextTD := d - 1
        let nextHead := if d = 1 then none else some wNode
        let nextLeaf := if q + 1 = s.size then none else some z
        let fnode := if q = 0 then z else ms.fullStrNode
        ({ st := st4, anchor := nextAnc, targetDepth := nextTD, pendingHead := nextHead,
            pendingLeaf := nextLeaf, fullStrNode := fnode },
          hops, matched, fcost + scost + opCost + 5) := by
  simp [mcCreightStep, hfs]

/-- Loop invariant holding before step `q` (`0 ≤ q ≤ s.size`) of McCreight's insertion. -/
structure McCreightInv (S : ActiveSet α) (i : ℕ) (s : Array α) (hcan : S.CanInsert i s.toList)
    (q : ℕ) (ms : McCreightState α) : Prop where
  q_le : q ≤ s.size
  activeStrIds_eq : ms.st.activeStrIds = Insert.insert i S.ids
  strArr_eq : ∀ j, (ms.st.strArr j).toList = (S.insert i s.toList hcan).strOf j
  totalStrLen_eq : ms.st.totalStrLen = S.totalLen + s.size
  exists_rep : ∃ label sufList lN lL lC lLO lR,
    ms.st.CoreValidRep (occQ S i q) (mcPending ms.pendingHead ms.pendingLeaf)
      label sufList lN lL lC lLO lR ∧
    ms.st.ComTrieValid S label ∧
    ms.anchor ∈ ms.st.activeNodes ∧
    ms.st.depth ms.anchor ≤ ms.targetDepth ∧
    ms.targetDepth ≤ s.size - q ∧
    label ms.anchor <+: (s.toList.drop q).take ms.targetDepth ∧
    OccSubstr ms.st.strArr (occQ S i q) ((s.toList.drop q).take ms.targetDepth) ∧
    (ms.pendingHead = none →
      ms.targetDepth = ms.st.depth ms.anchor ∨ ms.targetDepth = s.size - q) ∧
    (∀ w, ms.pendingHead = some w →
      w ∈ ms.st.activeNodes ∧ w ≠ 0 ∧
      q > 0 ∧ ms.targetDepth < s.size - q ∧ ms.st.depth ms.anchor < ms.targetDepth ∧
      label w = (s.toList.drop (q - 1)).take (ms.targetDepth + 1) ∧
      ∃ chOld, s[q + ms.targetDepth]? ≠ some chOld ∧
        OccSubstr ms.st.strArr (occQ S i q) ((s.toList.drop q).take ms.targetDepth ++ [chOld])) ∧
    (∀ v, ms.pendingLeaf = some v →
      v ∈ ms.st.activeNodes ∧ v ≠ 0 ∧ q > 0 ∧ q < s.size ∧
      label v = s.toList.drop (q - 1)) ∧
    (q > 0 → ms.fullStrNode ∈ ms.st.activeNodes ∧ label ms.fullStrNode = s.toList)

/-- Helper: resolving `pendingHead` on `CoreValidRep` when `pHead` and `pLeaf` have distinct
depths. -/
theorem resolveOptSlink_head
    {occ st label sufList lN lL lC lLO lR}
    {pHead pLeaf : Option ℕ} {sv : ℕ}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ (mcPending pHead pLeaf)
      st label sufList lN lL lC lLO lR)
    (hsv : sv ∈ st.activeNodes)
    (hhead : ∀ w, pHead = some w → w ≠ 0 ∧ label sv = (label w).tail ∧
      (∀ v, pLeaf = some v → w ≠ v)) :
    (st.resolveOptSlink pHead sv).CoreValidRep occ (mcPending none pLeaf)
      label sufList lN lL lC lLO lR := by
  cases pHead with
  | none => simpa [ConcreteSTree.resolveOptSlink, mcPending] using hC
  | some w =>
    obtain ⟨hw0, hlab, hne⟩ := hhead w rfl
    have hpend : (mcPending (some w) pLeaf).erase w = mcPending none pLeaf := by
      ext x
      simp only [mcPending, Finset.mem_erase, Finset.mem_union, Option.mem_toFinset,
        Option.mem_def, Option.some.injEq, reduceCtorEq, false_or]
      constructor
      · rintro ⟨hxw, hwx | hx⟩
        · exact absurd hwx.symm hxw
        · exact hx
      · intro hx
        have hxv : x ≠ w := fun h => by
          rw [h] at hx; exact hne w hx rfl
        exact ⟨hxv, Or.inr hx⟩
    rw [← hpend]
    exact ConcreteSTree.setSlink_spec hC hw0 hsv hlab

/-- Helper: resolving `pendingLeaf` on `CoreValidRep` when `pHead = none`. -/
theorem resolveOptSlink_leaf
    {occ st label sufList lN lL lC lLO lR}
    {pLeaf : Option ℕ} {sv : ℕ}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ (mcPending none pLeaf)
      st label sufList lN lL lC lLO lR)
    (hsv : sv ∈ st.activeNodes)
    (hleaf : ∀ v, pLeaf = some v → v ≠ 0 ∧ label sv = (label v).tail) :
    (st.resolveOptSlink pLeaf sv).CoreValidRep occ ∅ label sufList lN lL lC lLO lR := by
  cases pLeaf with
  | none => simpa [ConcreteSTree.resolveOptSlink, mcPending] using hC
  | some v =>
    obtain ⟨hv0, hlab⟩ := hleaf v rfl
    have hpend : (mcPending none (some v)).erase v = ∅ := by
      ext x; simp [mcPending]
    rw [← hpend]
    exact ConcreteSTree.setSlink_spec hC hv0 hsv hlab

/-- Helper: `ComTrieValid` is invariant under `setSlink` and `resolveOptSlink`. -/
theorem comTrieValid_setSlink {S : ActiveSet α} {st : ConcreteSTree α} {label}
    (hT : st.ComTrieValid S label) (v sv : ℕ) : (st.setSlink v sv).ComTrieValid S label :=
  { strNode_spec := hT.strNode_spec, strId_spec := hT.strId_spec, inTrie_spec := hT.inTrie_spec,
    desPtr_spec := hT.desPtr_spec, comEdges_wf := hT.comEdges_wf, comEdges_spec := hT.comEdges_spec,
    comParent_root := hT.comParent_root, comParent_spec := hT.comParent_spec,
    comEdges_nonCom := hT.comEdges_nonCom, numComEdges_eq := hT.numComEdges_eq }

theorem comTrieValid_resolveOptSlink {S : ActiveSet α} {st : ConcreteSTree α} {label}
    (hT : st.ComTrieValid S label) (opt : Option ℕ) (sv : ℕ) :
    (st.resolveOptSlink opt sv).ComTrieValid S label := by
  cases opt with
  | none => exact hT
  | some v => exact comTrieValid_setSlink hT v sv

/-- Helper: `nextAnchor u` has `label (nextAnchor u) = (label u).tail` whenever `u ∉ pending`. -/
theorem nextAnchor_spec
    {occ pending st label sufList lN lL lC lLO lR}
    (hC : ConcreteSTree.CoreValidRep (α := α) occ pending st label sufList lN lL lC lLO lR)
    {u : ℕ} (hu : u ∈ st.activeNodes) (hnot : u ∉ pending) :
    st.nextAnchor u ∈ st.activeNodes ∧
    label (st.nextAnchor u) = (label u).tail ∧
    st.depth (st.nextAnchor u) = st.depth u - 1 := by
  unfold ConcreteSTree.nextAnchor
  split_ifs with hu0
  · subst hu0
    refine ⟨hC.root_mem, ?_, ?_⟩
    · simp [hC.label_root]
    · simp [hC.depth_eq 0 hC.root_mem, hC.label_root]
  · obtain ⟨sv, hsv, hsl, hlab⟩ := hC.slink_spec u hu hu0 hnot
    simp only [hsl, Option.getD_some]
    refine ⟨hsv, hlab, ?_⟩
    rw [hC.depth_eq sv hsv, hlab, List.length_tail, hC.depth_eq u hu]

omit [LinearOrder α] in
/-- Helper: `label w` of length `1` has `(label w).tail = label 0`. -/
theorem tail_eq_label_root_of_length_one {label : ℕ → List α} {w : ℕ}
    (hroot : label 0 = []) (hlen : (label w).length = 1) :
    label 0 = (label w).tail := by
  rw [hroot]
  cases hw : label w with
  | nil => simp [hw] at hlen
  | cons a t =>
    simp only [hw, List.length_cons] at hlen
    have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [ht]

end McCreight

end Papers.arxiv_2407_17814
