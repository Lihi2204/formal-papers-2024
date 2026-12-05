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

public import Papers.arxiv_2407_17814.OrderedTrie
public import Papers.arxiv_2407_17814.StaticAPSP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Ordered-Alphabet Aho–Corasick Construction and Static APSP (Theorem 1, Theorem 4 & Corollary 1)

This module constructs a verified `StaticAPSPIndex α S` (carrying `AC(𝒮)`, `ComTrie(𝒮)`, and
`des`) for general ordered alphabets `[LinearOrder α] [Fintype α]` of size `σ = Fintype.card α`
in `O(n (log σ + 1))` comparison/pointer operations and `O(n)` space on top of the `BTree`-backed
trie built in `OrderedTrie.lean`:

1. **BFS failure-link construction (`buildOrderedFlinks`)**: computes `flink` level by level using
   `BTree.lookupQ`, proved exact against `Cslib.Algorithms.Lean.AhoCorasick.failure` and bounded
   by at most `‖𝒮‖` failure-link hops (`≤ 2 ‖𝒮‖` B-tree lookups total) via the telescopic edge
   potential `Δ(u, a, v) = |failure S u| + 1 - |failure S v|`.
2. **Compact trie & `des` extraction (`buildOrderedStaticIndex`)**: extracts `ComTrie(𝒮)` and
   `des` in a single `O(n)` pass over the trie, yielding a `StaticAPSPIndex.Valid` reused across
   arbitrary length thresholds `ℓ`.

## Main definitions

* `buildOrderedFlinks`: BFS failure-link constructor charging exact `BTree.lookupQ` comparisons.
* `buildOrderedStaticIndex`: builds a complete `StaticAPSPIndex α S` together with its exact
  construction operation count.

## Main results

* `theo_AC_const_ordered`: Theorem 1 (`theo:AC_const`, `main.tex:448–456`, general ordered
  alphabet): `AC(𝒮)` (together with `ComTrie(𝒮)` and `des`) is built in `O(n (log σ + 1))` time
  and `O(n)` space.
* `theo_static_ordered`: Theorem 4 (`theo:static`, `main.tex:663–671`, general ordered alphabet):
  static-APSP solved in `O(n (log σ + 1) + k²)` time and `O(n)` working space.
* `coro_static_length_ordered`: Corollary 1 (`coro:static_length`, `main.tex:705–713`, general
  ordered alphabet): length-`ℓ` static-APSP solved in `O(n (log σ + 1) + |ℒ_𝒮^{≥ ℓ}|)` time and
  `O(n)` working space, reusing the same preprocessed index for all `ℓ`.
-/

public section

namespace Papers.arxiv_2407_17814

open Cslib.Algorithms.Lean.AhoCorasick
open Cslib.DataStructure

/-! ## Private Finite-Sum Helpers -/

section SumHelpers

private theorem finset_sum_union_le {ι : Type*} [DecidableEq ι] (s t : Finset ι) (f : ι → ℕ) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  omega

private theorem finset_sum_biUnion_le {ι κ : Type*} [DecidableEq κ] (s : Finset ι)
    (g : ι → Finset κ) (f : κ → ℕ) :
    ∑ x ∈ s.biUnion g, f x ≤ ∑ i ∈ s, ∑ x ∈ g i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (finset_sum_union_le (g a) (s.biUnion g) f).trans (Nat.add_le_add_left ih _)

private theorem finset_sum_image_le {ι κ : Type*} [DecidableEq κ] (s : Finset ι)
    (g : ι → κ) (f : κ → ℕ) :
    ∑ y ∈ s.image g, f y ≤ ∑ x ∈ s, f (g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hga : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem hga]
      exact ih.trans (Nat.le_add_left _ _)
    · rw [Finset.sum_insert hga]
      exact Nat.add_le_add_left ih _

private theorem list_sum_flatMap {β : Type*} (l : List β) (g : β → List ℕ) :
    (l.flatMap g).sum = (l.map fun x => (g x).sum).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [List.flatMap_cons, List.sum_append, ih]

end SumHelpers

/-! ## Phase 2: BFS Failure-Link Construction & Telescopic Hop Potential -/

section BFSFlink

variable {α : Type} [LinearOrder α]

/-- Follow failure links from `w` looking for a transition on `a`, returning `(target, ops)`
charging exact `BTree.lookupQ` comparisons + 1 per step. -/
def followFail (st : OrderedTrieState α) (fl : ℕ → ℕ) : ℕ → ℕ → α → ℕ × ℕ
  | 0, _, _ => (0, 0)
  | fuel + 1, w, a =>
    let qCost := (BTree.lookupQ a (st.children w)).countQueries BTree.orderOracle
    match BTree.lookup a (st.children w) with
    | some t => (t, qCost + 1)
    | none =>
      if w = 0 then
        (0, qCost + 1)
      else
        let (t, restOps) := followFail st fl fuel (fl w) a
        (t, qCost + 1 + restOps)

/-- Correctness and telescopic depth-drop cost bound for `followFail`. -/
private theorem followFail_spec [Fintype α] {S : List (List α)}
    {st : OrderedTrieState α} (hI : st.Inv (IsNode S)) {fl : ℕ → ℕ} :
    ∀ (fuel w : ℕ) (a : α),
      w < st.numNodes →
      st.nodeDepth w < fuel →
      (∀ x < st.numNodes, st.nodeDepth x ≤ st.nodeDepth w →
        fl x < st.numNodes ∧ st.nodeStr (fl x) = failure S (st.nodeStr x)) →
      let (t, ops) := followFail st fl fuel w a
      t < st.numNodes ∧
      st.nodeStr t = nextMove S (st.nodeStr w) a ∧
      ops ≤ (4 * (Nat.log 2 (Fintype.card α) + 1) + 1) *
        ((st.nodeStr w).length + 1 - (nextMove S (st.nodeStr w) a).length + 1) := by
  intro fuel
  induction fuel with
  | zero => intro w _ _ hfuel _; omega
  | succ fuel ih =>
    intro w a hw hfuel hfl
    have hdw : st.nodeDepth w = (st.nodeStr w).length := hI.depth_eq w hw
    have hq := btree_lookupQ_cost_le (hI.children_wf w hw) a
    unfold followFail
    cases hlu : BTree.lookup a (st.children w) with
    | some t =>
      dsimp only
      obtain ⟨ht, htstr⟩ := (hI.children_spec w hw a t).mp hlu
      have hnode : IsNode S (st.nodeStr w ++ [a]) := htstr ▸ hI.mem_of_lt t ht
      have hnm : nextMove S (st.nodeStr w) a = st.nodeStr w ++ [a] := nextMove_of_isNode hnode
      refine ⟨ht, htstr.trans hnm.symm, ?_⟩
      rw [hnm, List.length_append, List.length_singleton]
      have h1 : (st.nodeStr w).length + 1 - ((st.nodeStr w).length + 1) + 1 = 1 := by omega
      rw [h1, Nat.mul_one]
      omega
    | none =>
      dsimp only
      have hnotnode : ¬ IsNode S (st.nodeStr w ++ [a]) := by
        intro hnode
        obtain ⟨t, ht, htstr⟩ := hI.lt_of_mem _ hnode
        have := (hI.children_spec w hw a t).mpr ⟨ht, htstr⟩
        rw [hlu] at this
        simp at this
      by_cases hw0 : w = 0
      · subst hw0
        simp only [↓reduceIte]
        have hnm : nextMove S (st.nodeStr 0) a = [] :=
          nextMove_of_not_isNode_of_eq_nil hnotnode hI.root_str
        refine ⟨hI.numNodes_pos, hI.root_str.trans hnm.symm, ?_⟩
        rw [hnm, hI.root_str]
        simp only [List.length_nil]
        have h1 : 0 + 1 - 0 + 1 = 2 := rfl
        rw [h1]
        omega
      · simp only [hw0, ↓reduceIte]
        have hstr_ne : st.nodeStr w ≠ [] := fun h0 =>
          hw0 (hI.str_inj w hw 0 hI.numNodes_pos (h0.trans hI.root_str.symm))
        obtain ⟨hfl_lt, hfl_str⟩ := hfl w hw le_rfl
        have hfl_len_lt : (st.nodeStr (fl w)).length < (st.nodeStr w).length := by
          rw [hfl_str]
          exact length_failure_lt S hstr_ne
        have hd_fl : st.nodeDepth (fl w) < st.nodeDepth w := by
          rw [hI.depth_eq (fl w) hfl_lt, hdw]; exact hfl_len_lt
        have hrec := ih (fl w) a hfl_lt (by omega)
          (fun x hx hdx => hfl x hx (le_trans hdx (le_of_lt hd_fl)))
        rcases hff : followFail st fl fuel (fl w) a with ⟨t, restOps⟩
        rw [hff] at hrec
        dsimp only
        have hnm : nextMove S (st.nodeStr w) a = nextMove S (st.nodeStr (fl w)) a := by
          rw [hfl_str]
          exact nextMove_of_not_isNode hnotnode hstr_ne
        refine ⟨hrec.1, hrec.2.1.trans hnm.symm, ?_⟩
        rw [hnm]
        have hnm_le :
            (nextMove S (st.nodeStr (fl w)) a).length ≤ (st.nodeStr (fl w)).length + 1 := by
          rw [nextMove_eq_longestNodeSuffix]
          have hsuf := longestNodeSuffix_suffix S (st.nodeStr (fl w) ++ [a])
          simpa using hsuf.length_le
        have hmul_le :
            (4 * (Nat.log 2 (Fintype.card α) + 1) + 1) *
              ((st.nodeStr (fl w)).length + 1 -
                (nextMove S (st.nodeStr (fl w)) a).length + 1) +
            (4 * (Nat.log 2 (Fintype.card α) + 1) + 1) ≤
            (4 * (Nat.log 2 (Fintype.card α) + 1) + 1) *
              ((st.nodeStr w).length + 1 -
                (nextMove S (st.nodeStr (fl w)) a).length + 1) := by
          rw [← Nat.mul_add_one]
          exact Nat.mul_le_mul_left _ (by omega)
        have hrest := hrec.2.2
        omega

/-- Compute failure links for all children of a single node `u`, updating `fl` and accumulating
the exact cost and next-layer child list. -/
def processNodeChildren (st : OrderedTrieState α) (u : ℕ) :
    List (α × ℕ) → (ℕ → ℕ) → List ℕ → ℕ → (ℕ → ℕ) × List ℕ × ℕ
  | [], fl, nextLayer, ops => (fl, nextLayer, ops)
  | (a, v) :: rest, fl, nextLayer, ops =>
    let (fv, stepOps) :=
      if u = 0 then (0, 1)
      else followFail st fl (st.nodeDepth (fl u) + 1) (fl u) a
    let fl' := fun x => if x = v then fv else fl x
    processNodeChildren st u rest fl' (v :: nextLayer) (ops + stepOps)

/-- Process one BFS layer of nodes at depth `d`. -/
def processBFSLayer (st : OrderedTrieState α) :
    List ℕ → (ℕ → ℕ) → List ℕ → ℕ → (ℕ → ℕ) × List ℕ × ℕ
  | [], fl, nextLayer, ops => (fl, nextLayer, ops)
  | u :: rest, fl, nextLayer, ops =>
    let (fl₁, next₁, ops₁) :=
      processNodeChildren st u (st.children u).toList fl nextLayer ops
    processBFSLayer st rest fl₁ next₁ (ops₁ + 1)

/-- BFS failure-link loop over `rounds` depth levels starting from layer `[0]`. -/
def buildOrderedFlinksLoop (st : OrderedTrieState α) :
    ℕ → List ℕ → (ℕ → ℕ) → ℕ → (ℕ → ℕ) × ℕ
  | 0, _, fl, ops => (fl, ops)
  | rounds + 1, layer, fl, ops =>
    let (fl', nextLayer, ops') := processBFSLayer st layer fl [] ops
    buildOrderedFlinksLoop st rounds nextLayer fl' ops'

/-- Build failure links for all nodes of `st` via BFS over `totalLen S + 1` depth rounds. -/
def buildOrderedFlinks (S : List (List α)) (st : OrderedTrieState α) : (ℕ → ℕ) × ℕ :=
  buildOrderedFlinksLoop st (totalLen S + 1) [0] (fun _ => 0) 0

/-- Edge potential for a non-root string `w` (`w = u ++ [a]`):
`|failure S (w.dropLast)| + 1 - |failure S w|`. -/
def edgeFailDrop (S : List (List α)) (w : List α) : ℕ :=
  (failure S w.dropLast).length + 1 - (failure S w).length

/-- Along any string `s`, the sum of `edgeFailDrop S (s.take (m + 1))` for `0 ≤ m < s.length`
telescopes to `s.length - (failure S s).length ≤ s.length`. -/
private theorem sum_edgeFailDrop_take_le (S : List (List α)) (s : List α) :
    ∑ m ∈ Finset.range s.length, edgeFailDrop S (s.take (m + 1)) ≤ s.length := by
  suffices h : ∀ k ≤ s.length,
      ∑ m ∈ Finset.range k, edgeFailDrop S (s.take (m + 1)) +
        (failure S (s.take k)).length = k by
    have hfull := h s.length le_rfl
    omega
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    rw [Finset.sum_range_succ]
    have hklt : k < s.length := by omega
    have hdrop : (s.take (k + 1)).dropLast = s.take k := by
      rw [List.take_succ_eq_append_getElem hklt,
        List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
      simp
    have hle : (failure S (s.take (k + 1))).length ≤ (failure S (s.take k)).length + 1 := by
      rw [List.take_succ_eq_append_getElem hklt]
      cases htk : s.take k with
      | nil =>
        simp [failure_eq_nil_of_length_le_one]
      | cons b bs =>
        rw [failure_append_singleton S (List.cons_ne_nil _ _), nextMove_eq_longestNodeSuffix]
        have hsuf := longestNodeSuffix_suffix S (failure S (b :: bs) ++ [s[k]])
        simpa using hsuf.length_le
    have hterm : edgeFailDrop S (s.take (k + 1)) =
        (failure S (s.take k)).length + 1 - (failure S (s.take (k + 1))).length := by
      rw [edgeFailDrop, hdrop]
    omega

/-- **Telescopic trie-wide failure-hop bound**: summing `edgeFailDrop S w` over all non-root
nodes `w ∈ (trieNodes S).erase []` is at most `totalLen S`. -/
private theorem sum_edgeFailDrop_trieNodes_le (S : List (List α)) :
    ∑ w ∈ (trieNodes S).erase [], edgeFailDrop S w ≤ totalLen S := by
  have hsub : (trieNodes S).erase [] ⊆
      (Finset.univ : Finset (Fin S.length)).biUnion fun i =>
        (Finset.range S[i].length).image fun m => S[i].take (m + 1) := by
    intro w hw
    obtain ⟨hwne, hwnode⟩ := Finset.mem_erase.mp hw
    rw [mem_trieNodes_iff] at hwnode
    rcases hwnode with rfl | ⟨s, hs, hws⟩
    · exact absurd rfl hwne
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
      rw [Finset.mem_biUnion]
      refine ⟨⟨i, hi⟩, Finset.mem_univ _, Finset.mem_image.mpr ⟨w.length - 1, ?_, ?_⟩⟩
      · have hpos : 0 < w.length := List.length_pos_iff.mpr hwne
        have hle := hws.length_le
        simp only [Fin.getElem_fin]
        exact Finset.mem_range.mpr (by omega)
      · have hpos : 0 < w.length := List.length_pos_iff.mpr hwne
        obtain ⟨t, ht⟩ := hws
        simp only [Fin.getElem_fin]
        rw [← ht]
        have heq : w.length - 1 + 1 = w.length := by omega
        rw [heq, List.take_left]
  calc
    ∑ w ∈ (trieNodes S).erase [], edgeFailDrop S w
        ≤ ∑ w ∈ ((Finset.univ : Finset (Fin S.length)).biUnion fun i =>
            (Finset.range S[i].length).image fun m => S[i].take (m + 1)),
            edgeFailDrop S w := Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ i : Fin S.length,
          ∑ w ∈ (Finset.range S[i].length).image (fun m => S[i].take (m + 1)),
            edgeFailDrop S w := finset_sum_biUnion_le _ _ _
    _ ≤ ∑ i : Fin S.length, ∑ m ∈ Finset.range S[i].length,
          edgeFailDrop S (S[i].take (m + 1)) :=
        Finset.sum_le_sum fun i _ => finset_sum_image_le _ _ _
    _ ≤ ∑ i : Fin S.length, S[i].length :=
        Finset.sum_le_sum fun i _ => sum_edgeFailDrop_take_le S S[i]
    _ = totalLen S := sum_fin_length_eq_totalLen S

/-- Specification for `processNodeChildren`. -/
private theorem processNodeChildren_spec [Fintype α] {S : List (List α)}
    {st : OrderedTrieState α} (hI : st.Inv (IsNode S))
    {u : ℕ} (hu : u < st.numNodes) :
    ∀ (es : List (α × ℕ)) (fl : ℕ → ℕ) (nextAcc : List ℕ) (ops : ℕ),
      es.Nodup →
      (∀ p ∈ es, p ∈ (st.children u).toList) →
      (∀ x < st.numNodes, st.nodeDepth x ≤ st.nodeDepth u →
        fl x < st.numNodes ∧ st.nodeStr (fl x) = failure S (st.nodeStr x)) →
      (∀ x ∈ nextAcc, x < st.numNodes ∧ st.nodeDepth x = st.nodeDepth u + 1 ∧
        fl x < st.numNodes ∧ st.nodeStr (fl x) = failure S (st.nodeStr x)) →
      (∀ p ∈ es, p.2 ∉ nextAcc) →
      nextAcc.Nodup →
      let (fl', next', ops') := processNodeChildren st u es fl nextAcc ops
      (∀ x < st.numNodes, st.nodeDepth x ≤ st.nodeDepth u → fl' x = fl x) ∧
      (∀ x ∈ nextAcc, fl' x = fl x) ∧
      next'.Nodup ∧
      (∀ x, x ∈ next' ↔ x ∈ nextAcc ∨ ∃ a, (a, x) ∈ es) ∧
      (∀ x ∈ next', x < st.numNodes ∧ st.nodeDepth x = st.nodeDepth u + 1 ∧
        fl' x < st.numNodes ∧ st.nodeStr (fl' x) = failure S (st.nodeStr x)) ∧
      ops' ≤ ops + (4 * (Nat.log 2 (Fintype.card α) + 1) + 1) *
        (es.map fun p => edgeFailDrop S (st.nodeStr p.2) + 1).sum := by
  intro es
  induction es with
  | nil =>
    intro fl nextAcc ops _ _ _ hacc _ hndAcc
    refine ⟨fun _ _ _ => rfl, fun _ _ => rfl, hndAcc, fun _ => by simp, hacc, by simp⟩
  | cons p rest ih =>
    intro fl nextAcc ops hnd hes hfl hacc hdisj hndAcc
    rcases p with ⟨a, v⟩
    have hnd_cons := List.nodup_cons.mp hnd
    have hp_mem : (a, v) ∈ (st.children u).toList := hes (a, v) List.mem_cons_self
    have hlu : BTree.lookup a (st.children u) = some v :=
      (btree_lookup_eq_some_iff (hI.children_wf u hu)).mpr hp_mem
    obtain ⟨hv_lt, hv_str⟩ := (hI.children_spec u hu a v).mp hlu
    have hv_depth : st.nodeDepth v = st.nodeDepth u + 1 := by
      rw [hI.depth_eq v hv_lt, hv_str, List.length_append, List.length_singleton,
        hI.depth_eq u hu]
    have hv_not_acc : v ∉ nextAcc := hdisj (a, v) List.mem_cons_self
    have hv_not_rest : ∀ q ∈ rest, q.2 ≠ v := by
      intro ⟨b, w⟩ hq hweq
      dsimp only at hweq
      subst hweq
      have hq_mem : (b, w) ∈ (st.children u).toList := hes (b, w) (List.mem_cons_of_mem _ hq)
      have hlu' : BTree.lookup b (st.children u) = some w :=
        (btree_lookup_eq_some_iff (hI.children_wf u hu)).mpr hq_mem
      obtain ⟨_, hw_str⟩ := (hI.children_spec u hu b w).mp hlu'
      have hba : b = a := by
        have := hw_str.symm.trans hv_str
        exact List.singleton_inj.mp (List.append_cancel_left this)
      subst hba
      exact hnd_cons.1 hq
    rcases hr : (if u = 0 then (0, 1)
        else followFail st fl (st.nodeDepth (fl u) + 1) (fl u) a) with ⟨fv, stepOps⟩
    have hstep :
        fv < st.numNodes ∧
        st.nodeStr fv = failure S (st.nodeStr v) ∧
        stepOps ≤ (4 * (Nat.log 2 (Fintype.card α) + 1) + 1) *
          (edgeFailDrop S (st.nodeStr v) + 1) := by
      by_cases hu0 : u = 0
      · simp only [hu0, ↓reduceIte, Prod.mk.injEq] at hr
        rcases hr with ⟨rfl, rfl⟩
        have hstr_v : st.nodeStr v = [a] := by rw [hv_str, hu0, hI.root_str, List.nil_append]
        refine ⟨hI.numNodes_pos, ?_, ?_⟩
        · rw [hI.root_str, hstr_v, failure_eq_nil_of_length_le_one S (by simp)]
        · have : 1 ≤ 4 * (Nat.log 2 (Fintype.card α) + 1) + 1 := by omega
          have : 1 ≤ edgeFailDrop S (st.nodeStr v) + 1 := by omega
          nlinarith
      · simp only [hu0, ↓reduceIte] at hr
        have hu_ne : st.nodeStr u ≠ [] := fun h0 =>
          hu0 (hI.str_inj u hu 0 hI.numNodes_pos (h0.trans hI.root_str.symm))
        obtain ⟨hflu_lt, hflu_str⟩ := hfl u hu le_rfl
        have hflu_depth_le : st.nodeDepth (fl u) ≤ st.nodeDepth u := by
          rw [hI.depth_eq (fl u) hflu_lt, hI.depth_eq u hu, hflu_str]
          exact le_of_lt (length_failure_lt S hu_ne)
        have hff := followFail_spec hI (st.nodeDepth (fl u) + 1) (fl u) a hflu_lt
          (Nat.lt_succ_self _) (fun x hx hdx => hfl x hx (le_trans hdx hflu_depth_le))
        rw [hr] at hff
        have hfail_v : failure S (st.nodeStr v) = nextMove S (st.nodeStr (fl u)) a := by
          rw [hv_str, hflu_str, failure_append_singleton S hu_ne a]
        have hdrop_v : (st.nodeStr v).dropLast = st.nodeStr u := by
          rw [hv_str, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
          simp
        refine ⟨hff.1, hff.2.1.trans hfail_v.symm, ?_⟩
        have hcost_ff := hff.2.2
        rw [← hfail_v, hflu_str] at hcost_ff
        unfold edgeFailDrop
        rw [hdrop_v]
        exact hcost_ff
    let fl₁ : ℕ → ℕ := fun x => if x = v then fv else fl x
    have hfl₁_le : ∀ x < st.numNodes, st.nodeDepth x ≤ st.nodeDepth u →
        fl₁ x < st.numNodes ∧ st.nodeStr (fl₁ x) = failure S (st.nodeStr x) := by
      intro x hx hdx
      have hne : x ≠ v := fun h => by subst h; omega
      simp only [fl₁, hne, ↓reduceIte]
      exact hfl x hx hdx
    have hacc₁ : ∀ x ∈ v :: nextAcc, x < st.numNodes ∧ st.nodeDepth x = st.nodeDepth u + 1 ∧
        fl₁ x < st.numNodes ∧ st.nodeStr (fl₁ x) = failure S (st.nodeStr x) := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨hv_lt, hv_depth, by simp [fl₁, hstep.1], by simp [fl₁, hstep.2.1]⟩
      · have hne : x ≠ v := fun h => hv_not_acc (h ▸ hx')
        simp only [fl₁, hne, ↓reduceIte]
        exact hacc x hx'
    have hdisj₁ : ∀ q ∈ rest, q.2 ∉ v :: nextAcc := by
      intro q hq hmem
      rcases List.mem_cons.mp hmem with heq | hmem'
      · exact hv_not_rest q hq heq
      · exact hdisj q (List.mem_cons_of_mem _ hq) hmem'
    have hrec := ih fl₁ (v :: nextAcc) (ops + stepOps) hnd_cons.2
      (fun q hq => hes q (List.mem_cons_of_mem _ hq)) hfl₁_le hacc₁ hdisj₁
      (List.nodup_cons.mpr ⟨hv_not_acc, hndAcc⟩)
    unfold processNodeChildren
    rw [hr]
    dsimp only
    rcases hpnc : processNodeChildren st u rest fl₁ (v :: nextAcc) (ops + stepOps) with
      ⟨fl', next', ops'⟩
    rw [hpnc] at hrec
    change (∀ x < st.numNodes, st.nodeDepth x ≤ st.nodeDepth u → fl' x = fl x) ∧ _
    refine ⟨fun x hx hdx => ?_, fun x hx => ?_, hrec.2.2.1, fun x => ?_, hrec.2.2.2.2.1, ?_⟩
    · have hne : x ≠ v := fun h => by subst h; omega
      exact (hrec.1 x hx hdx).trans (by simp [fl₁, hne])
    · have hne : x ≠ v := fun h => hv_not_acc (h ▸ hx)
      exact (hrec.2.1 x (List.mem_cons_of_mem v hx)).trans (by simp [fl₁, hne])
    · rw [hrec.2.2.2.1 x, List.mem_cons]
      constructor
      · rintro ((rfl | hxa) | ⟨b, hb⟩)
        · exact Or.inr ⟨a, List.mem_cons_self⟩
        · exact Or.inl hxa
        · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb⟩
      · rintro (hxa | ⟨b, hb⟩)
        · exact Or.inl (Or.inr hxa)
        · rcases List.mem_cons.mp hb with heq | hb'
          · injection heq with _ hvx
            exact Or.inl (Or.inl hvx)
          · exact Or.inr ⟨b, hb'⟩
    · have hc1 := hstep.2.2
      have hc2 := hrec.2.2.2.2.2
      dsimp only
      rw [List.map_cons, List.sum_cons, Nat.mul_add]
      dsimp only
      omega

/-- Specification for one BFS depth layer `d`: updates `fl` for all children of `layer`
(all nodes of depth `d + 1` reachable from `layer`) and accumulates exact cost. -/
private theorem processBFSLayer_spec [Fintype α] {S : List (List α)}
    {st : OrderedTrieState α} (hI : st.Inv (IsNode S)) (d : ℕ) :
    ∀ (layer : List ℕ) (fl : ℕ → ℕ) (nextAcc : List ℕ) (ops : ℕ),
      layer.Nodup →
      (∀ u ∈ layer, u < st.numNodes ∧ st.nodeDepth u = d) →
      (∀ x < st.numNodes, st.nodeDepth x ≤ d →
        fl x < st.numNodes ∧ st.nodeStr (fl x) = failure S (st.nodeStr x)) →
      (∀ x ∈ nextAcc, x < st.numNodes ∧ st.nodeDepth x = d + 1 ∧
        fl x < st.numNodes ∧ st.nodeStr (fl x) = failure S (st.nodeStr x)) →
      (∀ u ∈ layer, ∀ p ∈ (st.children u).toList, p.2 ∉ nextAcc) →
      nextAcc.Nodup →
      let (fl', next', ops') := processBFSLayer st layer fl nextAcc ops
      (∀ x < st.numNodes, st.nodeDepth x ≤ d → fl' x = fl x) ∧
      (∀ x ∈ nextAcc, fl' x = fl x) ∧
      next'.Nodup ∧
      (∀ x, x ∈ next' ↔ x ∈ nextAcc ∨ ∃ u ∈ layer, ∃ a, (a, x) ∈ (st.children u).toList) ∧
      (∀ x ∈ next', x < st.numNodes ∧ st.nodeDepth x = d + 1 ∧
        fl' x < st.numNodes ∧ st.nodeStr (fl' x) = failure S (st.nodeStr x)) ∧
      ops' ≤ ops + layer.length + (4 * (Nat.log 2 (Fintype.card α) + 1) + 1) *
        (layer.map fun u => ((st.children u).toList.map fun p =>
          edgeFailDrop S (st.nodeStr p.2) + 1).sum).sum := by
  intro layer
  induction layer with
  | nil =>
    intro fl nextAcc ops _ _ _ hacc _ hndAcc
    refine ⟨fun _ _ _ => rfl, fun _ _ => rfl, hndAcc, fun _ => by simp, hacc, by simp⟩
  | cons u rest ih =>
    intro fl nextAcc ops hnd hlayer hfl hacc hdisj hndAcc
    have hnd_cons := List.nodup_cons.mp hnd
    obtain ⟨hu_lt, hu_d⟩ := hlayer u List.mem_cons_self
    have h1 := processNodeChildren_spec hI hu_lt (st.children u).toList fl nextAcc ops
      (btree_toList_nodup (hI.children_wf u hu_lt)) (fun _ hp => hp)
      (by simpa [hu_d] using hfl) (by simpa [hu_d] using hacc)
      (hdisj u List.mem_cons_self) hndAcc
    rcases hp1 : processNodeChildren st u (st.children u).toList fl nextAcc ops with
      ⟨fl₁, next₁, ops₁⟩
    rw [hp1] at h1
    have hfl₁ : ∀ x < st.numNodes, st.nodeDepth x ≤ d →
        fl₁ x < st.numNodes ∧ st.nodeStr (fl₁ x) = failure S (st.nodeStr x) := by
      intro x hx hdx
      rw [h1.1 x hx (by omega)]
      exact hfl x hx hdx
    have hdisj₁ : ∀ w ∈ rest, ∀ p ∈ (st.children w).toList, p.2 ∉ next₁ := by
      intro w hw ⟨b, x⟩ hpx hxmem
      rw [h1.2.2.2.1 x] at hxmem
      rcases hxmem with hxacc | ⟨a, hax⟩
      · exact hdisj w (List.mem_cons_of_mem u hw) (b, x) hpx hxacc
      · obtain ⟨hw_lt, _⟩ := hlayer w (List.mem_cons_of_mem u hw)
        have hlu_w := (btree_lookup_eq_some_iff (hI.children_wf w hw_lt)).mpr hpx
        have hlu_u := (btree_lookup_eq_some_iff (hI.children_wf u hu_lt)).mpr hax
        obtain ⟨_, hstr_w⟩ := (hI.children_spec w hw_lt b x).mp hlu_w
        obtain ⟨_, hstr_u⟩ := (hI.children_spec u hu_lt a x).mp hlu_u
        have hwu_str : st.nodeStr w = st.nodeStr u := by
          have heq := hstr_w.symm.trans hstr_u
          have hlen := congrArg List.length heq
          simp only [List.length_append, List.length_singleton] at hlen
          exact (List.append_inj heq (by omega)).1
        exact hnd_cons.1 ((hI.str_inj w hw_lt u hu_lt hwu_str) ▸ hw)
    have h2 := ih fl₁ next₁ (ops₁ + 1) hnd_cons.2
      (fun w hw => hlayer w (List.mem_cons_of_mem u hw)) hfl₁
      (by simpa [hu_d] using h1.2.2.2.2.1) hdisj₁ h1.2.2.1
    unfold processBFSLayer
    rw [hp1]
    dsimp only
    rcases hp2 : processBFSLayer st rest fl₁ next₁ (ops₁ + 1) with ⟨fl₂, next₂, ops₂⟩
    rw [hp2] at h2
    dsimp only
    refine ⟨fun x hx hdx => (h2.1 x hx hdx).trans (h1.1 x hx (by omega)),
      fun x hx => (h2.2.1 x ((h1.2.2.2.1 x).mpr (Or.inl hx))).trans (h1.2.1 x hx),
      h2.2.2.1, fun x => ?_, h2.2.2.2.2.1, ?_⟩
    · rw [h2.2.2.2.1 x, h1.2.2.2.1 x]
      constructor
      · rintro ((hxa | ⟨a, hax⟩) | ⟨w, hw, a, hax⟩)
        · exact Or.inl hxa
        · exact Or.inr ⟨u, List.mem_cons_self, a, hax⟩
        · exact Or.inr ⟨w, List.mem_cons_of_mem u hw, a, hax⟩
      · rintro (hxa | ⟨w, hw, a, hax⟩)
        · exact Or.inl (Or.inl hxa)
        · rcases List.mem_cons.mp hw with rfl | hw'
          · exact Or.inl (Or.inr ⟨a, hax⟩)
          · exact Or.inr ⟨w, hw', a, hax⟩
    · have hc1 := h1.2.2.2.2.2
      have hc2 := h2.2.2.2.2.2
      rw [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_add]
      omega

/-- **Phase 2 summary**: `buildOrderedFlinks S st` computes the exact Aho–Corasick failure links
for every node of `st` in at most `(8 * (Nat.log 2 σ + 1) + 4) * totalLen S + 1` operations. -/
theorem buildOrderedFlinks_spec [Fintype α] {S : List (List α)}
    {st : OrderedTrieState α} (hI : st.Inv (IsNode S)) :
    let (fl, ops) := buildOrderedFlinks S st
    (∀ v < st.numNodes, fl v < st.numNodes ∧ st.nodeStr (fl v) = failure S (st.nodeStr v)) ∧
    ops ≤ (8 * (Nat.log 2 (Fintype.card α) + 1) + 4) * totalLen S + 1 := by
  have hloop : ∀ (rounds d : ℕ) (layer : List ℕ) (fl : ℕ → ℕ) (ops : ℕ),
      layer.Nodup →
      (∀ u, u ∈ layer ↔ u < st.numNodes ∧ st.nodeDepth u = d) →
      (∀ x < st.numNodes, st.nodeDepth x ≤ d →
        fl x < st.numNodes ∧ st.nodeStr (fl x) = failure S (st.nodeStr x)) →
      let (fl', ops') := buildOrderedFlinksLoop st rounds layer fl ops
      (∀ x < st.numNodes, st.nodeDepth x ≤ d + rounds →
        fl' x < st.numNodes ∧ st.nodeStr (fl' x) = failure S (st.nodeStr x)) ∧
      ops' ≤ ops +
        ((Finset.range st.numNodes).filter fun v =>
          d ≤ st.nodeDepth v ∧ st.nodeDepth v < d + rounds).card +
        (4 * (Nat.log 2 (Fintype.card α) + 1) + 1) *
          ∑ v ∈ ((Finset.range st.numNodes).filter fun v =>
              d < st.nodeDepth v ∧ st.nodeDepth v ≤ d + rounds),
            (edgeFailDrop S (st.nodeStr v) + 1) := by
    intro rounds
    induction rounds with
    | zero =>
      intro d layer fl ops _ _ hfl
      rw [buildOrderedFlinksLoop]
      refine ⟨by simpa using hfl, ?_⟩
      omega
    | succ rounds ih =>
      intro d layer fl ops hnd hlayer hfl
      have h1 := processBFSLayer_spec hI d layer fl [] ops hnd
        (fun u hu => (hlayer u).mp hu) hfl (fun _ h => absurd h (List.not_mem_nil))
        (fun _ _ _ _ h => List.not_mem_nil h) List.nodup_nil
      rcases hp : processBFSLayer st layer fl [] ops with ⟨fl₁, nextLayer, ops₁⟩
      rw [hp] at h1
      have hnext_iff : ∀ x, x ∈ nextLayer ↔ x < st.numNodes ∧ st.nodeDepth x = d + 1 := by
        intro x
        rw [h1.2.2.2.1 x]
        simp only [List.not_mem_nil, false_or]
        constructor
        · rintro ⟨u, hu, a, hax⟩
          have hu_lt := ((hlayer u).mp hu).1
          have hu_d := ((hlayer u).mp hu).2
          have hlu := (btree_lookup_eq_some_iff (hI.children_wf u hu_lt)).mpr hax
          obtain ⟨hx_lt, hx_str⟩ := (hI.children_spec u hu_lt a x).mp hlu
          refine ⟨hx_lt, ?_⟩
          rw [hI.depth_eq x hx_lt, hx_str, List.length_append, List.length_singleton,
            ← hI.depth_eq u hu_lt, hu_d]
        · rintro ⟨hx_lt, hx_d⟩
          have hx_len : (st.nodeStr x).length = d + 1 := (hI.depth_eq x hx_lt).symm.trans hx_d
          have hx_ne : st.nodeStr x ≠ [] := fun h0 => by rw [h0] at hx_len; simp at hx_len
          let p := (st.nodeStr x).dropLast
          let a := (st.nodeStr x).getLast hx_ne
          have hp_eq : p ++ [a] = st.nodeStr x := List.dropLast_append_getLast hx_ne
          have hp_node : IsNode S p :=
            (hI.mem_of_lt x hx_lt).of_prefix (hp_eq ▸ List.prefix_append _ _)
          obtain ⟨u, hu_lt, hu_str⟩ := hI.lt_of_mem p hp_node
          have hu_d : st.nodeDepth u = d := by
            rw [hI.depth_eq u hu_lt, hu_str]
            have := congrArg List.length hp_eq
            simp only [List.length_append, List.length_singleton] at this
            omega
          have hlu : BTree.lookup a (st.children u) = some x :=
            (hI.children_spec u hu_lt a x).mpr ⟨hx_lt, (hu_str.symm ▸ hp_eq).symm⟩
          exact ⟨u, (hlayer u).mpr ⟨hu_lt, hu_d⟩, a,
            (btree_lookup_eq_some_iff (hI.children_wf u hu_lt)).mp hlu⟩
      have hfl₁ : ∀ x < st.numNodes, st.nodeDepth x ≤ d + 1 →
          fl₁ x < st.numNodes ∧ st.nodeStr (fl₁ x) = failure S (st.nodeStr x) := by
        intro x hx hdx
        by_cases hle : st.nodeDepth x ≤ d
        · rw [h1.1 x hx hle]
          exact hfl x hx hle
        · have heq : st.nodeDepth x = d + 1 := by omega
          have hxm := h1.2.2.2.2.1 x ((hnext_iff x).mpr ⟨hx, heq⟩)
          exact ⟨hxm.2.2.1, hxm.2.2.2⟩
      have h2 := ih (d + 1) nextLayer fl₁ ops₁ h1.2.2.1 hnext_iff hfl₁
      unfold buildOrderedFlinksLoop
      rw [hp]
      dsimp only
      rcases hlp : buildOrderedFlinksLoop st rounds nextLayer fl₁ ops₁ with ⟨fl₂, ops₂⟩
      rw [hlp] at h2
      dsimp only
      refine ⟨fun x hx hdx => h2.1 x hx (by omega), ?_⟩
      have hlayer_card : layer.length =
          ((Finset.range st.numNodes).filter fun v => st.nodeDepth v = d).card := by
        rw [← List.toFinset_card_of_nodup hnd]
        congr 1
        ext v
        simp [List.mem_toFinset, hlayer v]
      have hchild_sum :
          (layer.map fun u => ((st.children u).toList.map fun p =>
            edgeFailDrop S (st.nodeStr p.2) + 1).sum).sum =
          ∑ v ∈ ((Finset.range st.numNodes).filter fun v => st.nodeDepth v = d + 1),
            (edgeFailDrop S (st.nodeStr v) + 1) := by
        have hnext_eq : (nextLayer.map fun v => edgeFailDrop S (st.nodeStr v) + 1).sum =
            ∑ v ∈ ((Finset.range st.numNodes).filter fun v => st.nodeDepth v = d + 1),
              (edgeFailDrop S (st.nodeStr v) + 1) := by
          rw [← List.sum_toFinset _ h1.2.2.1]
          congr 1
          ext v
          simp [List.mem_toFinset, hnext_iff v]
        rw [← hnext_eq]
        have hflat_nodup : (layer.flatMap fun u => (st.children u).toList.map Prod.snd).Nodup := by
          rw [List.nodup_flatMap]
          refine ⟨fun u hu => ?_, hnd.imp_of_mem fun {u₁ u₂} hu₁ hu₂ hne => ?_⟩
          · have hu_lt := ((hlayer u).mp hu).1
            refine List.Nodup.map_on (fun p₁ hp₁ p₂ hp₂ heq => ?_)
              (btree_toList_nodup (hI.children_wf u hu_lt))
            rcases p₁ with ⟨a₁, v₁⟩; rcases p₂ with ⟨a₂, v₂⟩
            dsimp only at heq; subst heq
            have hs1 := ((hI.children_spec u hu_lt a₁ v₁).mp
              ((btree_lookup_eq_some_iff (hI.children_wf u hu_lt)).mpr hp₁)).2
            have hs2 := ((hI.children_spec u hu_lt a₂ v₁).mp
              ((btree_lookup_eq_some_iff (hI.children_wf u hu_lt)).mpr hp₂)).2
            have ha : a₁ = a₂ :=
              List.singleton_inj.mp (List.append_cancel_left (hs1.symm.trans hs2))
            rw [ha]
          · intro v hv1 hv2
            rcases List.mem_map.mp hv1 with ⟨⟨a₁, v₁⟩, hp1, rfl⟩
            rcases List.mem_map.mp hv2 with ⟨⟨a₂, v₂⟩, hp2, heq⟩
            dsimp only at heq; subst heq
            have hu1_lt := ((hlayer u₁).mp hu₁).1
            have hu2_lt := ((hlayer u₂).mp hu₂).1
            have hs1 := ((hI.children_spec u₁ hu1_lt a₁ v₂).mp
              ((btree_lookup_eq_some_iff (hI.children_wf u₁ hu1_lt)).mpr hp1)).2
            have hs2 := ((hI.children_spec u₂ hu2_lt a₂ v₂).mp
              ((btree_lookup_eq_some_iff (hI.children_wf u₂ hu2_lt)).mpr hp2)).2
            have hstr_eq := hs1.symm.trans hs2
            have hlen := congrArg List.length hstr_eq
            simp only [List.length_append, List.length_singleton] at hlen
            exact hne (hI.str_inj u₁ hu1_lt u₂ hu2_lt (List.append_inj hstr_eq (by omega)).1)
        have hperm :
            (layer.flatMap fun u => (st.children u).toList.map Prod.snd).Perm nextLayer := by
          refine (List.perm_ext_iff_of_nodup hflat_nodup h1.2.2.1).mpr fun v => ?_
          rw [h1.2.2.2.1 v]
          simp only [List.mem_flatMap, List.mem_map, Prod.exists, exists_eq_right,
            List.not_mem_nil, false_or]
        have hsum_perm := (hperm.map (fun v => edgeFailDrop S (st.nodeStr v) + 1)).sum_eq
        rw [← hsum_perm, List.map_flatMap, list_sum_flatMap]
        congr 1
        refine List.map_congr_left fun u _ => ?_
        rw [List.map_map]; rfl
      have hcard_split :
          ((Finset.range st.numNodes).filter fun v => st.nodeDepth v = d).card +
          ((Finset.range st.numNodes).filter fun v =>
              d + 1 ≤ st.nodeDepth v ∧ st.nodeDepth v < d + 1 + rounds).card =
          ((Finset.range st.numNodes).filter fun v =>
              d ≤ st.nodeDepth v ∧ st.nodeDepth v < d + (rounds + 1)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext v
          by_cases hv : v ∈ Finset.range st.numNodes <;> simp [hv]; omega
        · rw [Finset.disjoint_left]; intro v hv1 hv2
          simp only [Finset.mem_filter] at hv1 hv2; omega
      have hsum_split :
          ∑ v ∈ ((Finset.range st.numNodes).filter fun v => st.nodeDepth v = d + 1),
            (edgeFailDrop S (st.nodeStr v) + 1) +
          ∑ v ∈ ((Finset.range st.numNodes).filter fun v =>
              d + 1 < st.nodeDepth v ∧ st.nodeDepth v ≤ d + 1 + rounds),
            (edgeFailDrop S (st.nodeStr v) + 1) =
          ∑ v ∈ ((Finset.range st.numNodes).filter fun v =>
              d < st.nodeDepth v ∧ st.nodeDepth v ≤ d + (rounds + 1)),
            (edgeFailDrop S (st.nodeStr v) + 1) := by
        rw [← Finset.sum_union]
        · congr 1; ext v
          by_cases hv : v ∈ Finset.range st.numNodes <;> simp [hv]; omega
        · rw [Finset.disjoint_left]; intro v hv1 hv2
          simp only [Finset.mem_filter] at hv1 hv2; omega
      have hc1 := h1.2.2.2.2.2
      have hc2 := h2.2
      rw [hlayer_card, hchild_sum] at hc1
      have hmul_sum :
          (4 * (Nat.log 2 (Fintype.card α) + 1) + 1) *
            ∑ v ∈ ((Finset.range st.numNodes).filter fun v => st.nodeDepth v = d + 1),
              (edgeFailDrop S (st.nodeStr v) + 1) +
          (4 * (Nat.log 2 (Fintype.card α) + 1) + 1) *
            ∑ v ∈ ((Finset.range st.numNodes).filter fun v =>
                d + 1 < st.nodeDepth v ∧ st.nodeDepth v ≤ d + 1 + rounds),
              (edgeFailDrop S (st.nodeStr v) + 1) =
          (4 * (Nat.log 2 (Fintype.card α) + 1) + 1) *
            ∑ v ∈ ((Finset.range st.numNodes).filter fun v =>
                d < st.nodeDepth v ∧ st.nodeDepth v ≤ d + (rounds + 1)),
              (edgeFailDrop S (st.nodeStr v) + 1) := by
        rw [← Nat.mul_add, hsum_split]
      omega
  have hlayer0 : ∀ u, u ∈ ([0] : List ℕ) ↔ u < st.numNodes ∧ st.nodeDepth u = 0 := by
    intro u
    simp only [List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨hI.numNodes_pos, by rw [hI.depth_eq 0 hI.numNodes_pos, hI.root_str]; rfl⟩
    · rintro ⟨hu, hd⟩
      have hlen : (st.nodeStr u).length = 0 := (hI.depth_eq u hu).symm.trans hd
      exact hI.str_inj u hu 0 hI.numNodes_pos
        ((List.eq_nil_of_length_eq_zero hlen).trans hI.root_str.symm)
  have hfl0 : ∀ x < st.numNodes, st.nodeDepth x ≤ 0 →
      (0 : ℕ) < st.numNodes ∧ st.nodeStr 0 = failure S (st.nodeStr x) := by
    intro x hx hdx
    have hx0 : x = 0 := List.mem_singleton.mp ((hlayer0 x).mpr ⟨hx, by omega⟩)
    subst hx0
    exact ⟨hI.numNodes_pos, by rw [hI.root_str, failure_nil]⟩
  have hrun := hloop (totalLen S + 1) 0 [0] (fun _ => 0) 0 (List.nodup_singleton 0) hlayer0 hfl0
  unfold buildOrderedFlinks
  rcases hlp : buildOrderedFlinksLoop st (totalLen S + 1) [0] (fun _ => 0) 0 with ⟨fl, ops⟩
  rw [hlp] at hrun
  dsimp only
  have hdepth_le : ∀ v < st.numNodes, st.nodeDepth v ≤ totalLen S := by
    intro v hv
    rw [hI.depth_eq v hv]
    rcases hI.mem_of_lt v hv with h0 | ⟨s, hs, hvs⟩
    · simp [h0]
    · exact hvs.length_le.trans (length_le_totalLen_of_mem hs)
  refine ⟨fun v hv => hrun.1 v hv (by have := hdepth_le v hv; omega), ?_⟩
  have hnum_le : st.numNodes ≤ totalLen S + 1 := by
    have hinj : Set.InjOn st.nodeStr (Finset.range st.numNodes) := fun u hu v hv heq =>
      hI.str_inj u (Finset.mem_range.mp hu) v (Finset.mem_range.mp hv) heq
    have hsub : (Finset.range st.numNodes).image st.nodeStr ⊆ trieNodes S := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
      exact mem_trieNodes_iff.mpr (hI.mem_of_lt v (Finset.mem_range.mp hv))
    have hcard : st.numNodes ≤ (trieNodes S).card := by
      calc
        st.numNodes = (Finset.range st.numNodes).card := (Finset.card_range _).symm
        _ = ((Finset.range st.numNodes).image st.nodeStr).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ (trieNodes S).card := Finset.card_le_card hsub
    exact hcard.trans (card_trieNodes_le S)
  have hcard_le : ((Finset.range st.numNodes).filter fun v =>
      0 ≤ st.nodeDepth v ∧ st.nodeDepth v < 0 + (totalLen S + 1)).card ≤ totalLen S + 1 :=
    (Finset.card_filter_le _ _).trans (by rw [Finset.card_range]; exact hnum_le)
  have hpos_sub :
      ((Finset.range st.numNodes).filter fun v =>
        0 < st.nodeDepth v ∧ st.nodeDepth v ≤ 0 + (totalLen S + 1)).image st.nodeStr ⊆
      (trieNodes S).erase [] := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
    have hv' := Finset.mem_filter.mp hv
    have hv_lt := Finset.mem_range.mp hv'.1
    have hne : st.nodeStr v ≠ [] := fun h0 => by
      have := hI.depth_eq v hv_lt; rw [h0] at this; simp at this; omega
    exact Finset.mem_erase.mpr ⟨hne, mem_trieNodes_iff.mpr (hI.mem_of_lt v hv_lt)⟩
  have hpos_inj : Set.InjOn st.nodeStr ((Finset.range st.numNodes).filter fun v =>
      0 < st.nodeDepth v ∧ st.nodeDepth v ≤ 0 + (totalLen S + 1)) := fun u hu v hv heq =>
    hI.str_inj u (Finset.mem_range.mp (Finset.mem_filter.mp hu).1)
      v (Finset.mem_range.mp (Finset.mem_filter.mp hv).1) heq
  have hsum_drop :
      ∑ v ∈ ((Finset.range st.numNodes).filter fun v =>
          0 < st.nodeDepth v ∧ st.nodeDepth v ≤ 0 + (totalLen S + 1)),
        (edgeFailDrop S (st.nodeStr v) + 1) ≤ 2 * totalLen S := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ v ∈ ((Finset.range st.numNodes).filter fun v =>
          0 < st.nodeDepth v ∧ st.nodeDepth v ≤ 0 + (totalLen S + 1)),
        edgeFailDrop S (st.nodeStr v) ≤ totalLen S := by
      rw [← Finset.sum_image hpos_inj]
      exact (Finset.sum_le_sum_of_subset hpos_sub).trans (sum_edgeFailDrop_trieNodes_le S)
    have h2 : ((Finset.range st.numNodes).filter fun v =>
          0 < st.nodeDepth v ∧ st.nodeDepth v ≤ 0 + (totalLen S + 1)).card ≤ totalLen S := by
      have hcard_er : ((trieNodes S).erase []).card ≤ totalLen S := by
        have hnil : [] ∈ trieNodes S := mem_trieNodes_iff.mpr (isNode_nil S)
        have := card_trieNodes_le S
        rw [Finset.card_erase_of_mem hnil]
        omega
      calc
        _ = (((Finset.range st.numNodes).filter fun v =>
              0 < st.nodeDepth v ∧ st.nodeDepth v ≤ 0 + (totalLen S + 1)).image
                st.nodeStr).card :=
          (Finset.card_image_of_injOn hpos_inj).symm
        _ ≤ ((trieNodes S).erase []).card := Finset.card_le_card hpos_sub
        _ ≤ totalLen S := hcard_er
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    omega
  have hrun_ops := hrun.2
  have hmul_le :
      (4 * (Nat.log 2 (Fintype.card α) + 1) + 1) *
        ∑ v ∈ ((Finset.range st.numNodes).filter fun v =>
            0 < st.nodeDepth v ∧ st.nodeDepth v ≤ 0 + (totalLen S + 1)),
          (edgeFailDrop S (st.nodeStr v) + 1) ≤
      (4 * (Nat.log 2 (Fintype.card α) + 1) + 1) * (2 * totalLen S) :=
    Nat.mul_le_mul_left _ hsum_drop
  have hfinal : (4 * (Nat.log 2 (Fintype.card α) + 1) + 1) * (2 * totalLen S) +
      (totalLen S + 1) ≤ (8 * (Nat.log 2 (Fintype.card α) + 1) + 4) * totalLen S + 1 := by
    nlinarith
  omega

end BFSFlink

/-! ## Phase 3: `ComTrie` & `des` Extraction, Theorem 1, Theorem 4 & Corollary 1 -/

section OrderedStaticAPSP

variable {α : Type} [LinearOrder α]

/-- Populate `trieId : ℕ → Option (Fin k)` from endpoint list `ends` (length `k`)
in `k` steps. -/
def buildTrieIdTable {k : ℕ} (ends : List ℕ) (he : ends.length = k) : ℕ → Option (Fin k) :=
  (List.finRange k).foldl
    (fun tbl i => fun v =>
      if v = ends[i.val]'(by omega) then some i else tbl v)
    (fun _ => none)

private theorem buildTrieIdTable_spec {k : ℕ} {ends : List ℕ} (he : ends.length = k)
    (hnd : ends.Nodup) (v : ℕ) (i : Fin k) :
    buildTrieIdTable ends he v = some i ↔
      v = ends[i.val]'(by omega) := by
  have hfold : ∀ (L : List (Fin k)) (tbl : ℕ → Option (Fin k)),
      (L.foldl (fun t j => fun w =>
          if w = ends[j.val]'(by omega) then some j else t w) tbl) v =
        match L.reverse.find?
            (fun j => decide (v = ends[j.val]'(by omega))) with
        | some j => some j
        | none => tbl v := by
    intro L
    induction L with
    | nil => intro tbl; simp
    | cons j L ih =>
      intro tbl
      rw [List.foldl_cons, ih]
      simp only [List.reverse_cons, List.find?_append]
      cases hfind : L.reverse.find?
          (fun j' => decide (v = ends[j'.val]'(by omega))) with
      | some j' => simp
      | none =>
        simp only [List.find?_cons, List.find?_nil]
        by_cases hvj : v = ends[j.val]'(by omega)
        · simp [hvj]
        · simp [hvj]
  rw [buildTrieIdTable, hfold]
  cases hfind : (List.finRange k).reverse.find?
      (fun j => decide (v = ends[j.val]'(by omega))) with
  | none =>
    simp only [reduceCtorEq, false_iff]
    intro hv
    have hmem : i ∈ (List.finRange k).reverse := List.mem_reverse.mpr (List.mem_finRange i)
    have hne := List.find?_eq_none.mp hfind i hmem
    simp [hv] at hne
  | some j =>
    have hj_eq : v = ends[j.val]'(by omega) := by
      have := List.find?_some hfind
      simpa using this
    simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact hj_eq
    · intro hv
      have hidx : ends[j.val]'(by omega) = ends[i.val]'(by omega) :=
        hj_eq.symm.trans hv
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hidx)

/-- Bottom-up `des` computation on a `BTree`-backed trie: for a trie node `v`, if `isCom v` then
`v`, else recurse on the unique child of `v` in `(st.children v).toList`. -/
def computeDesTrie (st : OrderedTrieState α) (isCom : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, v => v
  | fuel + 1, v =>
    if isCom v then v
    else match (st.children v).toList with
      | (_, c) :: _ => computeDesTrie st isCom fuel c
      | [] => v

private theorem computeDesTrie_spec {S : List (List α)} {st : OrderedTrieState α}
    (hI : st.Inv (IsNode S)) {isCom : ℕ → Bool}
    (hcom : ∀ v < st.numNodes, isCom v = true ↔ IsComTrieNode S (st.nodeStr v)) :
    ∀ (fuel v : ℕ), v < st.numNodes → totalLen S + 1 - st.nodeDepth v ≤ fuel →
      let d := computeDesTrie st isCom fuel v
      d < st.numNodes ∧ st.nodeStr d = des S (st.nodeStr v) := by
  intro fuel
  induction fuel with
  | zero =>
    intro v hv hfuel
    have hle : st.nodeDepth v ≤ totalLen S := by
      rw [hI.depth_eq v hv]
      rcases hI.mem_of_lt v hv with h0 | ⟨s, hs, hvs⟩
      · simp [h0]
      · exact hvs.length_le.trans (length_le_totalLen_of_mem hs)
    omega
  | succ fuel ih =>
    intro v hv hfuel
    unfold computeDesTrie
    by_cases hcv : isCom v = true
    · simp only [hcv, ↓reduceIte]
      exact ⟨hv, (des_of_isComTrieNode ((hcom v hv).mp hcv)).symm⟩
    · simp only [hcv]
      have hnotcom : ¬ IsComTrieNode S (st.nodeStr v) := fun hc => hcv ((hcom v hv).mpr hc)
      have hv_node : IsNode S (st.nodeStr v) := hI.mem_of_lt v hv
      have hhas_child : ∃ a c, (a, c) ∈ (st.children v).toList := by
        rcases hv_node with h0 | ⟨s, hs, hvs⟩
        · exact absurd (Or.inl h0) hnotcom
        · obtain ⟨t, ht⟩ := hvs
          cases t with
          | nil =>
            simp only [List.append_nil] at ht
            exact absurd (Or.inr (Or.inl (ht ▸ hs))) hnotcom
          | cons a t' =>
            have hva : IsNode S (st.nodeStr v ++ [a]) :=
              Or.inr ⟨s, hs, ⟨t', by simpa [List.append_assoc] using ht⟩⟩
            obtain ⟨c, hc_lt, hc_str⟩ := hI.lt_of_mem _ hva
            have hlu := (hI.children_spec v hv a c).mpr ⟨hc_lt, hc_str⟩
            exact ⟨a, c, (btree_lookup_eq_some_iff (hI.children_wf v hv)).mp hlu⟩
      cases hlist : (st.children v).toList with
      | nil =>
        rcases hhas_child with ⟨a, c, hm⟩
        rw [hlist] at hm
        simp at hm
      | cons p rest =>
        rcases p with ⟨a, c⟩
        have hpmem : (a, c) ∈ (st.children v).toList := hlist ▸ List.mem_cons_self
        have hlu := (btree_lookup_eq_some_iff (hI.children_wf v hv)).mpr hpmem
        obtain ⟨hc_lt, hc_str⟩ := (hI.children_spec v hv a c).mp hlu
        have hcd : st.nodeDepth c = st.nodeDepth v + 1 := by
          rw [hI.depth_eq c hc_lt, hc_str, List.length_append, List.length_singleton,
            hI.depth_eq v hv]
        have hrec := ih c hc_lt (by omega)
        refine ⟨hrec.1, hrec.2.trans ?_⟩
        have hv_le_des : st.nodeStr c <+: des S (st.nodeStr v) := by
          have hpref := prefix_des hv_node
          have hne_vd : st.nodeStr v ≠ des S (st.nodeStr v) := fun heq =>
            hnotcom (heq ▸ des_mem_comTrieNodes hv_node)
          obtain ⟨t, ht⟩ := hpref
          cases t with
          | nil => exact absurd (by simpa using ht) hne_vd
          | cons b t' =>
            have hvb : IsNode S (st.nodeStr v ++ [b]) :=
              (des_mem_comTrieNodes hv_node).isNode.of_prefix
                ⟨t', by simpa [List.append_assoc] using ht⟩
            have hba : b = a := by
              by_contra hne_ba
              exact hnotcom (Or.inr (Or.inr (isTrieBranching_iff.mpr
                ⟨b, a, hne_ba, hvb, hc_str ▸ hI.mem_of_lt c hc_lt⟩)))
            subst hba
            exact ⟨t', by simpa [hc_str, List.append_assoc] using ht⟩
        have hd1 : des S (st.nodeStr c) <+: des S (st.nodeStr v) :=
          des_prefix_of_comTrie (des_mem_comTrieNodes hv_node) hv_le_des
        have hd2 : des S (st.nodeStr v) <+: des S (st.nodeStr c) :=
          des_prefix_of_comTrie (des_mem_comTrieNodes (hI.mem_of_lt c hc_lt))
            ((hc_str ▸ List.prefix_append _ _).trans (prefix_des (hI.mem_of_lt c hc_lt)))
        exact hd1.eq_of_length (Nat.le_antisymm hd1.length_le hd2.length_le)

/-- Build the complete `StaticAPSPIndex α S` (carrying `AC(𝒮)`, `ComTrie(𝒮)`, and `des`) for
any `S : List (List α)` over a general ordered alphabet `[LinearOrder α]`, returning both the
index and the exact total construction cost (`Phase 1 + Phase 2 + Phase 3`). -/
def buildOrderedStaticIndex (S : List (List α)) :
    StaticAPSPIndex α S × ℕ :=
  let trieRes := buildOrderedTrie S
  let st := trieRes.1
  let ends := trieRes.2
  let hI_len : ends.length = S.length := buildOrderedTrie_length_snd S
  let hnum_pos : 0 < st.numNodes := buildOrderedTrie_numNodes_pos S
  let flRes := buildOrderedFlinks S st
  let fl := flRes.1
  let flCost := flRes.2
  let trieId := buildTrieIdTable ends hI_len
  let isCom : ℕ → Bool := fun v =>
    decide (v = 0) || (trieId v).isSome || decide (2 ≤ (st.children v).size)
  let comList := (List.range st.numNodes).filter isCom
  let h0_mem : 0 ∈ comList := by
    simp only [comList, List.mem_filter, List.mem_range, isCom, decide_true, Bool.true_or, and_true]
    exact hnum_pos
  let hcom_pos : 0 < comList.length := List.length_pos_of_mem h0_mem
  let comIdxOf : ℕ → Fin comList.length := fun v =>
    let idx := comList.findIdx (· == v)
    if h : idx < comList.length then ⟨idx, h⟩ else ⟨0, hcom_pos⟩
  let desTrie : ℕ → ℕ := fun v => computeDesTrie st isCom (totalLen S + 1) v
  let idx : StaticAPSPIndex α S := {
    numTrieNodes := st.numNodes
    numTrieNodes_pos := hnum_pos
    trieStr := fun v => st.nodeStr v.val
    trieDepth := fun v => st.nodeDepth v.val
    flink := fun v =>
      let fv := fl v.val
      if h : fv < st.numNodes then ⟨fv, h⟩ else ⟨0, hnum_pos⟩
    strNode := fun i =>
      let e := ends[i.val]'(by omega)
      if h : e < st.numNodes then ⟨e, h⟩ else ⟨0, hnum_pos⟩
    numComNodes := comList.length
    numComNodes_pos := hcom_pos
    comStr := fun u => st.nodeStr (comList[u.val]'u.isLt)
    comChildren := fun u =>
      let v := comList[u.val]'u.isLt
      ((st.children v).toList).map fun p => comIdxOf (desTrie p.2)
    comId := fun u => trieId (comList[u.val]'u.isLt)
    desNode := fun v => comIdxOf (desTrie v.val)
  }
  let phase3Cost := S.length + 3 * st.numNodes
  (idx, st.cost + flCost + phase3Cost)

/-- **Theorem 1 (`theo:AC_const`, general ordered alphabet, `main.tex:448–456`)**:
For any valid set `S` of `k` distinct non-empty strings of total length `n = ‖𝒮‖` over a finite
ordered alphabet of size `σ = Fintype.card α`, `buildOrderedStaticIndex S` constructs a valid
`StaticAPSPIndex α S` (encoding `AC(𝒮)`, `ComTrie(𝒮)`, and `des`) in `O(n (log σ + 1))`
operations (`≤ (16 * (Nat.log 2 σ + 1) + 10) * n + 4`) and `O(n)` working space (`≤ 10 * n + 6`). -/
theorem theo_AC_const_ordered [Fintype α] {S : List (List α)} (hvalid : IsValidStringSet S) :
    let (idx, buildCost) := buildOrderedStaticIndex S
    idx.Valid ∧
    idx.space ≤ 10 * totalLen S + 6 ∧
    buildCost ≤ (16 * (Nat.log 2 (Fintype.card α) + 1) + 10) * totalLen S + 4 := by
  let st := (buildOrderedTrie S).1
  let ends := (buildOrderedTrie S).2
  have htr := buildOrderedTrie_spec S
  obtain ⟨hI, ⟨hlen, hends⟩, htr_cost⟩ := htr
  change ends.length = S.length at hlen
  change ∀ i : Fin S.length, ends[i.val]'(by omega) < st.numNodes ∧
    st.nodeStr (ends[i.val]'(by omega)) = S[i] at hends
  change st.cost ≤ (8 * (Nat.log 2 (Fintype.card α) + 1) + 2) * totalLen S at htr_cost
  let fl := (buildOrderedFlinks S st).1
  let flCost := (buildOrderedFlinks S st).2
  have hfl := buildOrderedFlinks_spec hI
  obtain ⟨hfl_spec, hfl_cost⟩ := hfl
  change ∀ v < st.numNodes, fl v < st.numNodes ∧
    st.nodeStr (fl v) = failure S (st.nodeStr v) at hfl_spec
  change flCost ≤ (8 * (Nat.log 2 (Fintype.card α) + 1) + 4) * totalLen S + 1 at hfl_cost
  have hends_nodup : ends.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.val < S.length := by omega
    have hj : j.val < S.length := by omega
    have hsi := (hends ⟨i.val, hi⟩).2
    have hsj := (hends ⟨j.val, hj⟩).2
    dsimp only [Fin.getElem_fin] at hsi hsj
    have hstr_eq : S[i.val]'hi = S[j.val]'hj := by
      rw [← hsi, ← hsj]
      congr 1
    exact Fin.ext ((List.Nodup.getElem_inj_iff hvalid.1).mp hstr_eq)
  let trieId := buildTrieIdTable ends hlen
  have htrieId_spec : ∀ v < st.numNodes, ∀ j : Fin S.length,
      trieId v = some j ↔ st.nodeStr v = S[j] := by
    intro v hv j
    rw [buildTrieIdTable_spec hlen hends_nodup v j]
    constructor
    · rintro rfl
      exact (hends j).2
    · intro hstr
      exact hI.str_inj v hv (ends[j.val]'(by omega)) (hends j).1
        (hstr.trans (hends j).2.symm)
  let isCom : ℕ → Bool := fun v =>
    decide (v = 0) || (trieId v).isSome || decide (2 ≤ (st.children v).size)
  have hisCom_iff : ∀ v < st.numNodes, isCom v = true ↔ IsComTrieNode S (st.nodeStr v) := by
    intro v hv
    simp only [isCom, Bool.or_eq_true, decide_eq_true_eq, Option.isSome_iff_exists,
      isComTrieNode_iff, isTrieBranching_iff]
    constructor
    · rintro ((rfl | ⟨j, hj⟩) | hsz)
      · exact Or.inl hI.root_str
      · exact Or.inr (Or.inl (((htrieId_spec v hv j).mp hj) ▸ List.getElem_mem j.isLt))
      · right; right
        have hlen_keys : (st.children v).toList.length = (st.children v).size := BTree.length_toList
        have h2 : 1 < (st.children v).toList.toFinset.card := by
          rw [List.toFinset_card_of_nodup (btree_toList_nodup (hI.children_wf v hv)), hlen_keys]
          omega
        obtain ⟨⟨a₁, c₁⟩, ⟨a₂, c₂⟩, h1, h2, hne⟩ := Finset.one_lt_card_iff.mp h2
        have hlu1 := (btree_lookup_eq_some_iff (hI.children_wf v hv)).mpr (List.mem_toFinset.mp h1)
        have hlu2 := (btree_lookup_eq_some_iff (hI.children_wf v hv)).mpr (List.mem_toFinset.mp h2)
        obtain ⟨hc1_lt, hc1_str⟩ := (hI.children_spec v hv a₁ c₁).mp hlu1
        obtain ⟨hc2_lt, hc2_str⟩ := (hI.children_spec v hv a₂ c₂).mp hlu2
        have ha_ne : a₁ ≠ a₂ := by
          intro haeq; subst haeq
          rw [hlu1] at hlu2
          exact hne (Prod.ext rfl (Option.some.inj hlu2))
        exact ⟨a₁, a₂, ha_ne, hc1_str ▸ hI.mem_of_lt c₁ hc1_lt, hc2_str ▸ hI.mem_of_lt c₂ hc2_lt⟩
    · rintro (h0 | hmem | ⟨a₁, a₂, hne, h1, h2⟩)
      · exact Or.inl (Or.inl (hI.str_inj v hv 0 hI.numNodes_pos (h0.trans hI.root_str.symm)))
      · obtain ⟨j, hj, hstr⟩ := List.mem_iff_getElem.mp hmem
        exact Or.inl (Or.inr ⟨⟨j, hj⟩, (htrieId_spec v hv ⟨j, hj⟩).mpr hstr.symm⟩)
      · right
        obtain ⟨c₁, hc1_lt, hc1_str⟩ := hI.lt_of_mem _ h1
        obtain ⟨c₂, hc2_lt, hc2_str⟩ := hI.lt_of_mem _ h2
        have hp1 := (btree_lookup_eq_some_iff (hI.children_wf v hv)).mp
          ((hI.children_spec v hv a₁ c₁).mpr ⟨hc1_lt, hc1_str⟩)
        have hp2 := (btree_lookup_eq_some_iff (hI.children_wf v hv)).mp
          ((hI.children_spec v hv a₂ c₂).mpr ⟨hc2_lt, hc2_str⟩)
        have h1lt : 1 < (st.children v).toList.toFinset.card :=
          Finset.one_lt_card_iff.mpr ⟨(a₁, c₁), (a₂, c₂),
            List.mem_toFinset.mpr hp1, List.mem_toFinset.mpr hp2, fun h => hne (Prod.mk.inj h).1⟩
        have hlen_keys : (st.children v).toList.length = (st.children v).size := BTree.length_toList
        rw [List.toFinset_card_of_nodup (btree_toList_nodup (hI.children_wf v hv)),
          hlen_keys] at h1lt
        omega
  let comList := (List.range st.numNodes).filter isCom
  have hcomList_nodup : comList.Nodup := List.Nodup.filter _ List.nodup_range
  have hcomList_mem : ∀ v, v ∈ comList ↔ v < st.numNodes ∧ IsComTrieNode S (st.nodeStr v) := by
    intro v
    simp only [comList, List.mem_filter, List.mem_range]
    exact ⟨fun ⟨hv, hc⟩ => ⟨hv, (hisCom_iff v hv).mp hc⟩,
      fun ⟨hv, hc⟩ => ⟨hv, (hisCom_iff v hv).mpr hc⟩⟩
  have h0_mem : 0 ∈ comList := (hcomList_mem 0).mpr ⟨hI.numNodes_pos, Or.inl hI.root_str⟩
  have hcom_pos : 0 < comList.length := List.length_pos_of_mem h0_mem
  have hcomList_zero : comList[0]'hcom_pos = 0 := by
    have hrange : List.range st.numNodes = 0 :: (List.range (st.numNodes - 1)).map (· + 1) := by
      have hpos : 0 < st.numNodes := hI.numNodes_pos
      cases hn : st.numNodes with
      | zero => rw [hn] at hpos; omega
      | succ m => simp [List.range_succ_eq_map]
    have h0_isCom : isCom 0 = true := (hisCom_iff 0 hI.numNodes_pos).mpr (Or.inl hI.root_str)
    have hfilt : comList = 0 :: ((List.range (st.numNodes - 1)).map (· + 1)).filter isCom := by
      simp only [comList, hrange, List.filter_cons, h0_isCom, ↓reduceIte]
    simp [hfilt]
  have hcomIdxOf : ∀ v ∈ comList,
      let idx := comList.findIdx (· == v)
      ∃ h : idx < comList.length, comList[idx]'h = v := by
    intro v hv
    have hlt : comList.findIdx (· == v) < comList.length :=
      List.findIdx_lt_length_of_exists ⟨v, hv, beq_self_eq_true v⟩
    refine ⟨hlt, ?_⟩
    have hpred := List.findIdx_getElem (xs := comList) (p := (· == v)) (w := hlt)
    exact beq_iff_eq.mp hpred
  unfold buildOrderedStaticIndex
  dsimp only
  set idx : StaticAPSPIndex α S := {
    numTrieNodes := st.numNodes
    numTrieNodes_pos := hI.numNodes_pos
    trieStr := fun v => st.nodeStr v.val
    trieDepth := fun v => st.nodeDepth v.val
    flink := fun v =>
      let fv := fl v.val
      if h : fv < st.numNodes then ⟨fv, h⟩ else ⟨0, hI.numNodes_pos⟩
    strNode := fun i =>
      let e := ends[i.val]'(by omega)
      if h : e < st.numNodes then ⟨e, h⟩ else ⟨0, hI.numNodes_pos⟩
    numComNodes := comList.length
    numComNodes_pos := hcom_pos
    comStr := fun u => st.nodeStr (comList[u.val]'u.isLt)
    comChildren := fun u =>
      let v := comList[u.val]'u.isLt
      ((st.children v).toList).map fun p =>
        let d := computeDesTrie st isCom (totalLen S + 1) p.2
        let k := comList.findIdx (· == d)
        if h : k < comList.length then ⟨k, h⟩ else ⟨0, hcom_pos⟩
    comId := fun u => trieId (comList[u.val]'u.isLt)
    desNode := fun v =>
      let d := computeDesTrie st isCom (totalLen S + 1) v.val
      let k := comList.findIdx (· == d)
      if h : k < comList.length then ⟨k, h⟩ else ⟨0, hcom_pos⟩
  }
  have hdes_spec : ∀ v : Fin st.numNodes,
      idx.comStr (idx.desNode v) = des S (st.nodeStr v.val) := by
    intro v
    have hdt := computeDesTrie_spec hI hisCom_iff (totalLen S + 1) v.val v.isLt (by omega)
    set d := computeDesTrie st isCom (totalLen S + 1) v.val
    have hd_mem : d ∈ comList :=
      (hcomList_mem d).mpr ⟨hdt.1, hdt.2 ▸ des_mem_comTrieNodes (hI.mem_of_lt v.val v.isLt)⟩
    obtain ⟨hk_lt, hk_eq⟩ := hcomIdxOf d hd_mem
    have hfin : idx.desNode v = ⟨comList.findIdx (· == d), hk_lt⟩ := by
      change (if h : comList.findIdx (· == d) < comList.length
        then (⟨comList.findIdx (· == d), h⟩ : Fin comList.length) else ⟨0, hcom_pos⟩) = _
      simp only [hk_lt, ↓reduceDIte]
    rw [hfin]
    change st.nodeStr (comList[comList.findIdx (· == d)]'hk_lt) = des S (st.nodeStr v.val)
    rw [hk_eq, hdt.2]
  have hV : idx.Valid := {
    trieRoot := hI.root_str
    trieStr_inj := fun u v heq => Fin.ext (hI.str_inj u.val u.isLt v.val v.isLt heq)
    trieStr_mem := fun v => hI.mem_of_lt v.val v.isLt
    trieStr_surj := fun w hw => by
      obtain ⟨u, hu, heq⟩ := hI.lt_of_mem w hw
      exact ⟨⟨u, hu⟩, heq⟩
    trieDepth_eq := fun v => hI.depth_eq v.val v.isLt
    flink_spec := fun v => by
      obtain ⟨hflt, hfstr⟩ := hfl_spec v.val v.isLt
      have hfin : idx.flink v = ⟨fl v.val, hflt⟩ := by
        change (if h : fl v.val < st.numNodes then (⟨fl v.val, h⟩ : Fin st.numNodes)
          else ⟨0, hI.numNodes_pos⟩) = _
        simp only [hflt, ↓reduceDIte]
      rw [hfin]
      exact hfstr
    strNode_spec := fun i => by
      obtain ⟨helt, hestr⟩ := hends i
      have hfin : idx.strNode i = ⟨ends[i.val]'(by omega), helt⟩ := by
        change (if h : ends[i.val]'(by omega) < st.numNodes
          then (⟨ends[i.val]'(by omega), h⟩ : Fin st.numNodes)
          else ⟨0, hI.numNodes_pos⟩) = _
        simp only [helt, ↓reduceDIte]
      rw [hfin]
      exact hestr
    comRoot := by
      change st.nodeStr (comList[0]'hcom_pos) = []
      rw [hcomList_zero, hI.root_str]
    comStr_inj := fun u₁ u₂ heq => by
      have hm1 := (hcomList_mem _).mp (List.getElem_mem u₁.isLt)
      have hm2 := (hcomList_mem _).mp (List.getElem_mem u₂.isLt)
      have hveq : comList[u₁.val]'u₁.isLt = comList[u₂.val]'u₂.isLt :=
        hI.str_inj _ hm1.1 _ hm2.1 heq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hcomList_nodup).mp hveq)
    comStr_mem := fun u => ((hcomList_mem _).mp (List.getElem_mem u.isLt)).2
    comStr_surj := fun w hw => by
      obtain ⟨v, hv, hvstr⟩ := hI.lt_of_mem w hw.isNode
      have hv_mem : v ∈ comList := (hcomList_mem v).mpr ⟨hv, hvstr ▸ hw⟩
      obtain ⟨i, hi, hieq⟩ := List.mem_iff_getElem.mp hv_mem
      exact ⟨⟨i, hi⟩, by change st.nodeStr (comList[i]'hi) = w; rw [hieq, hvstr]⟩
    comChildren_nodup := fun u => by
      set v := comList[u.val]'u.isLt
      have hv_lt : v < st.numNodes := ((hcomList_mem v).mp (List.getElem_mem u.isLt)).1
      refine List.Nodup.map_on (fun p₁ hp₁ p₂ hp₂ heq => ?_)
        (btree_toList_nodup (hI.children_wf v hv_lt))
      rcases p₁ with ⟨a₁, c₁⟩; rcases p₂ with ⟨a₂, c₂⟩
      obtain ⟨hc1_lt, hc1_str⟩ := (hI.children_spec v hv_lt a₁ c₁).mp
        ((btree_lookup_eq_some_iff (hI.children_wf v hv_lt)).mpr hp₁)
      obtain ⟨hc2_lt, hc2_str⟩ := (hI.children_spec v hv_lt a₂ c₂).mp
        ((btree_lookup_eq_some_iff (hI.children_wf v hv_lt)).mpr hp₂)
      have hstr_eq : des S (st.nodeStr c₁) = des S (st.nodeStr c₂) := by
        have h1 := hdes_spec ⟨c₁, hc1_lt⟩
        have h2 := hdes_spec ⟨c₂, hc2_lt⟩
        have hcom_eq : idx.comStr (idx.desNode ⟨c₁, hc1_lt⟩) =
            idx.comStr (idx.desNode ⟨c₂, hc2_lt⟩) := congrArg idx.comStr heq
        exact h1.symm.trans (hcom_eq.trans h2)
      have hp1_des : st.nodeStr v ++ [a₁] <+: des S (st.nodeStr c₁) :=
        hc1_str ▸ prefix_des (hI.mem_of_lt c₁ hc1_lt)
      have hp2_des : st.nodeStr v ++ [a₂] <+: des S (st.nodeStr c₁) :=
        hstr_eq ▸ hc2_str ▸ prefix_des (hI.mem_of_lt c₂ hc2_lt)
      obtain ⟨t₁, ht₁⟩ := hp1_des
      obtain ⟨t₂, ht₂⟩ := hp2_des
      have hget : (st.nodeStr v ++ [a₁] ++ t₁)[(st.nodeStr v).length]? =
          (st.nodeStr v ++ [a₂] ++ t₂)[(st.nodeStr v).length]? := by rw [ht₁, ht₂]
      have ha : a₁ = a₂ := by simpa [List.append_assoc] using hget
      subst ha
      have hlu1 := (btree_lookup_eq_some_iff (hI.children_wf v hv_lt)).mpr hp₁
      have hlu2 := (btree_lookup_eq_some_iff (hI.children_wf v hv_lt)).mpr hp₂
      rw [hlu1] at hlu2
      exact Prod.ext rfl (Option.some.inj hlu2)
    comChildren_spec := fun u c => by
      set v := comList[u.val]'u.isLt
      have hv_lt : v < st.numNodes := ((hcomList_mem v).mp (List.getElem_mem u.isLt)).1
      change c ∈ ((st.children v).toList).map (fun p =>
        let d := computeDesTrie st isCom (totalLen S + 1) p.2
        let k := comList.findIdx (· == d)
        if h : k < comList.length then ⟨k, h⟩ else ⟨0, hcom_pos⟩) ↔ _
      simp only [List.mem_map, Prod.exists]
      constructor
      · rintro ⟨a, ch, hch_mem, rfl⟩
        obtain ⟨hch_lt, hch_str⟩ := (hI.children_spec v hv_lt a ch).mp
          ((btree_lookup_eq_some_iff (hI.children_wf v hv_lt)).mpr hch_mem)
        have hdes_eq : idx.comStr (idx.desNode ⟨ch, hch_lt⟩) = des S (st.nodeStr ch) :=
          hdes_spec ⟨ch, hch_lt⟩
        have hpref_ch : st.nodeStr v ++ [a] <+: des S (st.nodeStr ch) :=
          hch_str ▸ prefix_des (hI.mem_of_lt ch hch_lt)
        change idx.comStr u <+: idx.comStr (idx.desNode ⟨ch, hch_lt⟩) ∧
          idx.comStr u ≠ idx.comStr (idx.desNode ⟨ch, hch_lt⟩) ∧ _
        rw [hdes_eq]
        refine ⟨(List.prefix_append _ _).trans hpref_ch, fun heq => ?_, fun w hw huw hwc => ?_⟩
        · change st.nodeStr v = des S (st.nodeStr ch) at heq
          have := (heq ▸ hpref_ch).length_le
          simp at this
        · by_cases hwu : w = st.nodeStr v
          · exact Or.inl hwu
          · right
            have hlt : (st.nodeStr v).length < w.length :=
              lt_of_le_of_ne huw.length_le fun hlen => hwu (huw.eq_of_length hlen).symm
            have hchw : st.nodeStr ch <+: w := by
              rw [hch_str]
              exact List.prefix_of_prefix_length_le hpref_ch hwc (by simp; omega)
            have hdw : des S (st.nodeStr ch) <+: w := des_prefix_of_comTrie hw hchw
            exact hwc.eq_of_length (Nat.le_antisymm hwc.length_le hdw.length_le)
      · rintro ⟨huc, hne, hmid⟩
        have hc_com : IsComTrieNode S (idx.comStr c) :=
          ((hcomList_mem _).mp (List.getElem_mem c.isLt)).2
        obtain ⟨t, ht⟩ := huc
        cases t with
        | nil => exact absurd (by simpa using ht) hne
        | cons a t' =>
          have hva : IsNode S (st.nodeStr v ++ [a]) :=
            hc_com.isNode.of_prefix ⟨t', by simpa [List.append_assoc] using ht⟩
          obtain ⟨ch, hch_lt, hch_str⟩ := hI.lt_of_mem _ hva
          have hch_mem : (a, ch) ∈ (st.children v).toList :=
            (btree_lookup_eq_some_iff (hI.children_wf v hv_lt)).mp
              ((hI.children_spec v hv_lt a ch).mpr ⟨hch_lt, hch_str⟩)
          refine ⟨a, ch, hch_mem, ?_⟩
          have hdes_eq : idx.comStr (idx.desNode ⟨ch, hch_lt⟩) = des S (st.nodeStr ch) :=
            hdes_spec ⟨ch, hch_lt⟩
          change st.nodeStr v ++ a :: t' = idx.comStr c at ht
          have hch_pref_c : st.nodeStr ch <+: idx.comStr c :=
            ⟨t', by rw [hch_str, List.append_assoc, List.singleton_append]; exact ht⟩
          have hdes_pref_c : des S (st.nodeStr ch) <+: idx.comStr c :=
            des_prefix_of_comTrie hc_com hch_pref_c
          have hu_pref_des : st.nodeStr v <+: des S (st.nodeStr ch) :=
            (hch_str ▸ List.prefix_append _ _).trans (prefix_des (hI.mem_of_lt ch hch_lt))
          have hdes_ne_u : des S (st.nodeStr ch) ≠ st.nodeStr v := fun heq => by
            have := (heq ▸ prefix_des (hI.mem_of_lt ch hch_lt)).length_le
            rw [hch_str] at this; simp at this
          have hdes_c : des S (st.nodeStr ch) = idx.comStr c :=
            (hmid _ (des_mem_comTrieNodes (hI.mem_of_lt ch hch_lt))
              hu_pref_des hdes_pref_c).resolve_left hdes_ne_u
          have hveq : idx.comStr (idx.desNode ⟨ch, hch_lt⟩) = idx.comStr c :=
            hdes_eq.trans hdes_c
          have hm1 := (hcomList_mem _).mp (List.getElem_mem (idx.desNode ⟨ch, hch_lt⟩).isLt)
          have hm2 := (hcomList_mem _).mp (List.getElem_mem c.isLt)
          have hget_eq := hI.str_inj _ hm1.1 _ hm2.1 hveq
          exact Fin.ext ((List.Nodup.getElem_inj_iff hcomList_nodup).mp hget_eq)
    comId_spec := fun u j =>
      htrieId_spec (comList[u.val]'u.isLt) ((hcomList_mem _).mp (List.getElem_mem u.isLt)).1 j
    desNode_spec := hdes_spec
  }
  have hspace := hV.space_le hvalid.2
  have hnum_le := hV.numTrieNodes_le
  have hk_le := length_le_totalLen_of_nonempty hvalid.2
  refine ⟨hV, hspace, ?_⟩
  change st.cost + flCost + (S.length + 3 * st.numNodes) ≤ _
  have hst_num : st.numNodes ≤ totalLen S + 1 := hnum_le
  nlinarith

/-- **Theorem 4 (`theo:static`, general ordered alphabet, `main.tex:663–671`)**:
For any valid static set `S` of `k` strings of total length `n = ‖𝒮‖` over a finite ordered
alphabet of size `σ`, building `AC(𝒮)` + `ComTrie(𝒮)` + `des` and running Algorithm 1 solves
static-APSP with `O(n)` working space and exact total operation count
`≤ (16 * (Nat.log 2 σ + 1) + 25) * n + 4 * k² + 4`. -/
theorem theo_static_ordered [Fintype α] {S : List (List α)} (hvalid : IsValidStringSet S) :
    let (idx, buildCost) := buildOrderedStaticIndex S
    let (output, queryCost) := staticAPSPAlgorithm idx 0
    output = staticAPSP S ∧
    idx.space ≤ 10 * totalLen S + 6 ∧
    buildCost + queryCost ≤
      (16 * (Nat.log 2 (Fintype.card α) + 1) + 25) * totalLen S +
        4 * (S.length * S.length) + 4 := by
  have hAC := theo_AC_const_ordered hvalid
  rcases hbi : buildOrderedStaticIndex S with ⟨idx, buildCost⟩
  rw [hbi] at hAC
  obtain ⟨hV, hspace, hbc⟩ := hAC
  refine ⟨staticAPSPAlgorithm_zero_output_eq hV, hspace, ?_⟩
  have hqc := staticAPSPAlgorithm_zero_cost_le hV hvalid.2
  nlinarith

/-- **Corollary 1 (`coro:static_length`, general ordered alphabet, `main.tex:705–713`)**:
For any valid static set `S` of `k` strings of total length `n = ‖𝒮‖` over a finite ordered
alphabet of size `σ`, the *same* `O(n)`-space preprocessed index `idx` built once in
`O(n (log σ + 1))` time can be reused for **every** length threshold `ℓ ≥ 0`, computing
`ℒ_𝒮^{≥ ℓ}` in total time
`≤ (16 * (Nat.log 2 σ + 1) + 25) * n + 4 * |ℒ_𝒮^{≥ ℓ}| + 4`. -/
theorem coro_static_length_ordered [Fintype α] {S : List (List α)} (hvalid : IsValidStringSet S) :
    let (idx, buildCost) := buildOrderedStaticIndex S
    idx.space ≤ 10 * totalLen S + 6 ∧
    ∀ ℓ : ℕ,
      let (output, queryCost) := staticAPSPAlgorithm idx ℓ
      output = staticAPSPLengthBounded S ℓ ∧
      buildCost + queryCost ≤
        (16 * (Nat.log 2 (Fintype.card α) + 1) + 25) * totalLen S +
          4 * (staticAPSPLengthBounded S ℓ).card + 4 := by
  have hAC := theo_AC_const_ordered hvalid
  rcases hbi : buildOrderedStaticIndex S with ⟨idx, buildCost⟩
  rw [hbi] at hAC
  obtain ⟨hV, hspace, hbc⟩ := hAC
  refine ⟨hspace, fun ℓ => ⟨staticAPSPAlgorithm_output_eq hV ℓ, ?_⟩⟩
  have hqc := staticAPSPAlgorithm_cost_le hV hvalid.2 ℓ
  nlinarith

end OrderedStaticAPSP

end Papers.arxiv_2407_17814
