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

public import CslibFrontier.DataStructure.BTree.Basic
public import CslibFrontier.DataStructure.BTree.Comparisons.Erase
public import CslibFrontier.DataStructure.BTree.Comparisons.Insert
public import CslibFrontier.DataStructure.BTree.Comparisons.Query
public import Papers.arxiv_2407_17814.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log

/-!
# Ordered-Alphabet `BTree` Dictionary Helpers and Trie Construction

Shared `Cslib.DataStructure.BTree` (`t = 2`, 2–3–4 balanced search tree) comparison-cost bounds
over finite ordered alphabets `[LinearOrder α] [Fintype α]`, together with the `O(n (log σ + 1))`
trie construction (`buildOrderedTrie`) used by `OrderedAC.lean`, `DAWG.lean`, and `SuffixTree.lean`.

## Main definitions

* `OrderedTrieState`: concrete trie state storing per-node string labels, depths, `BTree α ℕ`
  outgoing character transitions, and exact accumulated comparison/step cost.
* `buildOrderedTrie`: inserts all strings of `S` into `OrderedTrieState`, recording endpoint ids.

## Main results

* `btree_lookupQ_cost_le`, `btree_insertQ_cost_le`, `btree_eraseQ_cost_le`:
  `≤ 4 * (Nat.log 2 σ + 1)` comparisons for `lookup`, `insert`, and `erase` on `BTree` (`t = 2`).
* `buildOrderedTrie_spec`: proves exact trie bijection with `IsNode S` and total cost
  `≤ (8 * (Nat.log 2 σ + 1) + 2) * totalLen S`.
-/

public section

namespace Papers.arxiv_2407_17814

open Cslib.Algorithms.Lean.AhoCorasick
open Cslib.DataStructure

/-! ## Shared `BTree` (`t = 2`) Ordered-Alphabet Dictionary Lemmas -/

section BTreeHelpers

variable {α β : Type} [LinearOrder α]

/-- An empty `BTree` leaf is well-formed for `t = 2`. -/
theorem btree_isWF_leaf : BTree.IsWF 2 (BTree.leaf : BTree α β) where
  two_le := le_rfl
  rootKeys_le := by simp
  rootKeys_pos h := absurd rfl h
  occupied_of_mem_children _ hc := by simp at hc
  balanced := .leaf
  sorted := by simp [BTree.toList_leaf, List.isSortedAssoc_nil]

/-- Keys in a well-formed `BTree` have no duplicates. -/
private theorem btree_keys_nodup {tr : BTree α β} (h : BTree.IsWF 2 tr) : tr.keys.Nodup := by
  simpa [BTree.keys] using h.sorted.nodup_keys

/-- Distinct pairs in `tr.toList` have distinct keys, so `tr.toList.Nodup`. -/
theorem btree_toList_nodup {tr : BTree α β} (h : BTree.IsWF 2 tr) : tr.toList.Nodup :=
  h.sorted.nodup

/-- Over a finite ordered alphabet of size `σ = Fintype.card α`, any well-formed `BTree α β`
has size at most `σ`. -/
theorem btree_size_le_card [Fintype α] {tr : BTree α β} (h : BTree.IsWF 2 tr) :
    tr.size ≤ Fintype.card α := by
  have hnd : tr.keys.Nodup := btree_keys_nodup h
  have hlen : tr.keys.length = tr.size := by
    rw [BTree.keys, List.length_map, BTree.length_toList]
  calc
    tr.size = tr.keys.length := hlen.symm
    _ = tr.keys.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Finset.univ : Finset α).card := Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card α := Finset.card_univ

/-- Exact comparison cost of `BTree.lookupQ` on a `t = 2` B-tree over a finite alphabet of size
`σ`: at most `4 * (Nat.log 2 σ + 1)` comparisons. -/
theorem btree_lookupQ_cost_le [Fintype α] {tr : BTree α β} (h : BTree.IsWF 2 tr) (k : α) :
    (BTree.lookupQ k tr).countQueries BTree.orderOracle ≤ 4 * (Nat.log 2 (Fintype.card α) + 1) := by
  have h1 := BTree.countQueries_lookupQ_le_log (oracle := BTree.orderOracle) h k
  have hsz := btree_size_le_card h
  have hdiv : (tr.size + 1) / 2 ≤ Fintype.card α := by omega
  have hlog : Nat.log 2 ((tr.size + 1) / 2) ≤ Nat.log 2 (Fintype.card α) :=
    Nat.log_mono_right hdiv
  omega

/-- Exact comparison cost of `BTree.insertQ 2` over a finite alphabet of size `σ`:
at most `4 * (Nat.log 2 σ + 1)` comparisons. -/
theorem btree_insertQ_cost_le [Fintype α] {tr : BTree α β} (h : BTree.IsWF 2 tr) (k : α) (v : β) :
    (BTree.insertQ 2 k v tr).countQueries BTree.orderOracle ≤
      4 * (Nat.log 2 (Fintype.card α) + 1) := by
  have h1 := BTree.countQueries_insertQ_le_log (oracle := BTree.orderOracle) h (k := k) (v := v)
  have hsz := btree_size_le_card h
  have hdiv : (tr.size + 1) / 2 ≤ Fintype.card α := by omega
  have hlog : Nat.log 2 ((tr.size + 1) / 2) ≤ Nat.log 2 (Fintype.card α) :=
    Nat.log_mono_right hdiv
  omega

/-- Exact comparison cost of `BTree.eraseQ 2` over a finite alphabet of size `σ`:
at most `4 * (Nat.log 2 σ + 1)` comparisons. -/
theorem btree_eraseQ_cost_le [Fintype α] {tr : BTree α β} (h : BTree.IsWF 2 tr) (k : α) :
    (BTree.eraseQ 2 k tr).countQueries BTree.orderOracle ≤
      4 * (Nat.log 2 (Fintype.card α) + 1) := by
  have h1 := BTree.countQueries_eraseQ_le_log (oracle := BTree.orderOracle) h (k := k)
  have hsz := btree_size_le_card h
  have hdiv : (tr.size + 1) / 2 ≤ Fintype.card α := by omega
  have hlog : Nat.log 2 ((tr.size + 1) / 2) ≤ Nat.log 2 (Fintype.card α) :=
    Nat.log_mono_right hdiv
  omega

/-- Membership characterization for `BTree.lookup` vs `BTree.toList`. -/
theorem btree_lookup_eq_some_iff {tr : BTree α β} (h : BTree.IsWF 2 tr) {k : α} {v : β} :
    BTree.lookup k tr = some v ↔ (k, v) ∈ tr.toList := by
  rw [BTree.lookup_eq h k]
  exact List.lookup_eq_some_iff_mem h.sorted.nodup_keys

end BTreeHelpers

/-! ## Phase 1: `BTree`-Backed Trie Construction -/

section TrieBuild

variable {α : Type} [LinearOrder α]

/-- Concrete trie state backed by `BTree α ℕ` (`t = 2`) child transition maps. -/
structure OrderedTrieState (α : Type) where
  /-- Current number of allocated trie nodes (root is `0`). -/
  numNodes : ℕ
  /-- String label `str(v)` for each node `v < numNodes`. -/
  nodeStr : ℕ → List α
  /-- Stored depth `|str(v)|` for each node `v < numNodes`. -/
  nodeDepth : ℕ → ℕ
  /-- Balanced 2–3–4 search tree of outgoing character transitions per node. -/
  children : ℕ → BTree α ℕ
  /-- Accumulated exact comparison + step cost. -/
  cost : ℕ

/-- Initial 1-node trie containing only the root `0` (`[]`). -/
def OrderedTrieState.init : OrderedTrieState α where
  numNodes := 1
  nodeStr _ := []
  nodeDepth _ := 0
  children _ := .leaf
  cost := 0

/-- Single-character step inserting `a` from trie node `u`, charging exact `BTree.lookupQ` and
(when allocating a new node) `BTree.insertQ 2` comparison counts. -/
def OrderedTrieState.stepChar (st : OrderedTrieState α) (u : ℕ) (a : α) :
    OrderedTrieState α × ℕ :=
  let qCost := (BTree.lookupQ a (st.children u)).countQueries BTree.orderOracle
  match BTree.lookup a (st.children u) with
  | some v =>
    ({ st with cost := st.cost + qCost + 1 }, v)
  | none =>
    let v := st.numNodes
    let insCost := (BTree.insertQ 2 a v (st.children u)).countQueries BTree.orderOracle
    let st' : OrderedTrieState α := {
      numNodes := v + 1
      nodeStr := fun w => if w = v then st.nodeStr u ++ [a] else st.nodeStr w
      nodeDepth := fun w => if w = v then st.nodeDepth u + 1 else st.nodeDepth w
      children := fun w =>
        if w = u then BTree.insert 2 a v (st.children u)
        else if w = v then .leaf
        else st.children w
      cost := st.cost + qCost + insCost + 2
    }
    (st', v)

/-- Insert a string `s` starting from node `u`, returning the updated trie and endpoint node. -/
def OrderedTrieState.insertFrom (st : OrderedTrieState α) (u : ℕ) :
    List α → OrderedTrieState α × ℕ
  | [] => (st, u)
  | a :: rest =>
    let (st₁, v) := st.stepChar u a
    st₁.insertFrom v rest

/-- Insert a full list of strings `S` into the trie, recording the endpoint node id for each
string in `S`. -/
def buildOrderedTrieAux :
    OrderedTrieState α → List (List α) → OrderedTrieState α × List ℕ
  | st, [] => (st, [])
  | st, s :: rest =>
    let (st₁, endNode) := st.insertFrom 0 s
    let (st₂, restNodes) := buildOrderedTrieAux st₁ rest
    (st₂, endNode :: restNodes)

/-- Build the `BTree`-backed trie for `S`, returning the final trie state and per-string
endpoints. -/
def buildOrderedTrie (S : List (List α)) : OrderedTrieState α × List ℕ :=
  buildOrderedTrieAux OrderedTrieState.init S

/-- Prefix-closedness of a string predicate `P`. -/
def PrefixClosed (P : List α → Prop) : Prop :=
  ∀ x y : List α, P y → x <+: y → P x

/-- Structural invariant for an `OrderedTrieState` representing a prefix-closed set `P`. -/
structure OrderedTrieState.Inv (st : OrderedTrieState α) (P : List α → Prop) : Prop where
  /-- Root node `0` is allocated. -/
  numNodes_pos : 0 < st.numNodes
  /-- Node `0` represents `[]`. -/
  root_str : st.nodeStr 0 = []
  /-- Node labels are injective on `< numNodes`. -/
  str_inj : ∀ u < st.numNodes, ∀ v < st.numNodes, st.nodeStr u = st.nodeStr v → u = v
  /-- Depth equals string length on `< numNodes`. -/
  depth_eq : ∀ u < st.numNodes, st.nodeDepth u = (st.nodeStr u).length
  /-- Every allocated node satisfies `P`. -/
  mem_of_lt : ∀ u < st.numNodes, P (st.nodeStr u)
  /-- Every string in `P` is represented by some allocated node. -/
  lt_of_mem : ∀ w, P w → ∃ u < st.numNodes, st.nodeStr u = w
  /-- Every node's child `BTree` is well-formed (`t = 2`). -/
  children_wf : ∀ u < st.numNodes, BTree.IsWF 2 (st.children u)
  /-- Child transitions match `str(u) ++ [a]` on `< numNodes`. -/
  children_spec : ∀ u < st.numNodes, ∀ a v,
    BTree.lookup a (st.children u) = some v ↔
      v < st.numNodes ∧ st.nodeStr v = st.nodeStr u ++ [a]

theorem OrderedTrieState.inv_init :
    (OrderedTrieState.init (α := α)).Inv (fun w => w = []) where
  numNodes_pos := Nat.zero_lt_one
  root_str := rfl
  str_inj u hu v hv _ := by simp only [init] at hu hv; omega
  depth_eq u _ := by simp [init]
  mem_of_lt _ _ := rfl
  lt_of_mem _ hw := ⟨0, Nat.zero_lt_one, hw.symm⟩
  children_wf _ _ := btree_isWF_leaf
  children_spec _ _ _ _ := by
    simp only [init, BTree.lookup_leaf, reduceCtorEq, false_iff, not_and]
    intro _ heq
    have hlen := congrArg List.length heq
    simp at hlen

/-- `stepChar` preserves `Inv` (adding `nodeStr u ++ [a]` to `P`), preserves prefix-closedness
and existing node labels, returns the node for `nodeStr u ++ [a]`, and charges at most
`8 * (Nat.log 2 σ + 1) + 2`. -/
private theorem OrderedTrieState.stepChar_spec [Fintype α]
    {st : OrderedTrieState α} {P : List α → Prop}
    (hP : PrefixClosed P) (hI : st.Inv P)
    {u : ℕ} (hu : u < st.numNodes) (a : α) :
    let (st', v) := st.stepChar u a
    PrefixClosed (fun w => P w ∨ w = st.nodeStr u ++ [a]) ∧
    st'.Inv (fun w => P w ∨ w = st.nodeStr u ++ [a]) ∧
    st.numNodes ≤ st'.numNodes ∧
    (∀ w < st.numNodes, st'.nodeStr w = st.nodeStr w) ∧
    v < st'.numNodes ∧
    st'.nodeStr v = st.nodeStr u ++ [a] ∧
    st'.cost ≤ st.cost + 8 * (Nat.log 2 (Fintype.card α) + 1) + 2 := by
  have hP' : PrefixClosed (fun w => P w ∨ w = st.nodeStr u ++ [a]) := by
    intro x y hy hxy
    rcases hy with hPy | rfl
    · exact Or.inl (hP x y hPy hxy)
    · by_cases heq : x = st.nodeStr u ++ [a]
      · exact Or.inr heq
      · left
        have hlt : x.length < (st.nodeStr u ++ [a]).length :=
          lt_of_le_of_ne hxy.length_le fun hlen => heq (hxy.eq_of_length hlen)
        have hxu : x <+: st.nodeStr u := by
          refine List.prefix_of_prefix_length_le hxy (List.prefix_append _ _) ?_
          simp only [List.length_append, List.length_singleton] at hlt
          omega
        exact hP x (st.nodeStr u) (hI.mem_of_lt u hu) hxu
  unfold stepChar
  have hq := btree_lookupQ_cost_le (hI.children_wf u hu) a
  cases hlu : BTree.lookup a (st.children u) with
  | some v =>
    dsimp only
    obtain ⟨hv, hvstr⟩ := (hI.children_spec u hu a v).mp hlu
    have hPa : P (st.nodeStr u ++ [a]) := hvstr ▸ hI.mem_of_lt v hv
    refine ⟨hP', ?_, le_rfl, fun _ _ => rfl, hv, hvstr, by omega⟩
    exact {
      numNodes_pos := hI.numNodes_pos
      root_str := hI.root_str
      str_inj := hI.str_inj
      depth_eq := hI.depth_eq
      mem_of_lt := fun w hw => Or.inl (hI.mem_of_lt w hw)
      lt_of_mem := fun w hw => hI.lt_of_mem w (hw.elim id fun h => h ▸ hPa)
      children_wf := hI.children_wf
      children_spec := hI.children_spec
    }
  | none =>
    dsimp only
    have hnotP : ¬ P (st.nodeStr u ++ [a]) := by
      intro hPa
      obtain ⟨v, hv, hvstr⟩ := hI.lt_of_mem _ hPa
      have := (hI.children_spec u hu a v).mpr ⟨hv, hvstr⟩
      rw [hlu] at this
      simp at this
    have hins := btree_insertQ_cost_le (hI.children_wf u hu) a st.numNodes
    have hne_uv : u ≠ st.numNodes := Nat.ne_of_lt hu
    have hne_0v : (0 : ℕ) ≠ st.numNodes := Nat.ne_of_lt hI.numNodes_pos
    refine ⟨hP', ?_, Nat.le_succ _, fun w hw => by simp [Nat.ne_of_lt hw],
      Nat.lt_succ_self _, by simp, by omega⟩
    exact {
      numNodes_pos := Nat.succ_pos _
      root_str := by simp [hne_0v, hI.root_str]
      str_inj := fun w₁ hw₁ w₂ hw₂ heq => by
        dsimp only at hw₁ hw₂ heq
        by_cases h1 : w₁ = st.numNodes <;> by_cases h2 : w₂ = st.numNodes
        · exact h1.trans h2.symm
        · exfalso
          have h2lt : w₂ < st.numNodes := by omega
          simp only [h1, ↓reduceIte, h2] at heq
          exact hnotP (heq ▸ hI.mem_of_lt w₂ h2lt)
        · exfalso
          have h1lt : w₁ < st.numNodes := by omega
          simp only [h1, ↓reduceIte, h2] at heq
          exact hnotP (heq.symm ▸ hI.mem_of_lt w₁ h1lt)
        · simp only [h1, h2, ↓reduceIte] at heq
          exact hI.str_inj w₁ (by omega) w₂ (by omega) heq
      depth_eq := fun w hw => by
        dsimp only at hw ⊢
        by_cases hwv : w = st.numNodes
        · simp [hwv, hI.depth_eq u hu]
        · simp [hwv, hI.depth_eq w (by omega)]
      mem_of_lt := fun w hw => by
        dsimp only at hw ⊢
        by_cases hwv : w = st.numNodes
        · simp [hwv]
        · simp [hwv, hI.mem_of_lt w (by omega)]
      lt_of_mem := fun w hw => by
        dsimp only
        rcases hw with hPw | rfl
        · obtain ⟨x, hx, hxstr⟩ := hI.lt_of_mem w hPw
          exact ⟨x, Nat.lt_succ_of_lt hx, by simp [Nat.ne_of_lt hx, hxstr]⟩
        · exact ⟨st.numNodes, Nat.lt_succ_self _, by simp⟩
      children_wf := fun w hw => by
        dsimp only at hw ⊢
        by_cases hwu : w = u
        · simp [hwu, (hI.children_wf u hu).insert a st.numNodes]
        · by_cases hwv : w = st.numNodes
          · subst hwv; simp [hwu, btree_isWF_leaf]
          · simp [hwu, hwv, hI.children_wf w (by omega)]
      children_spec := fun w hw b x => by
        dsimp only at hw ⊢
        by_cases hwu : w = u
        · subst hwu
          simp only [↓reduceIte, BTree.lookup_insert (hI.children_wf w hu) a b st.numNodes,
            hne_uv]
          by_cases hba : b = a
          · subst hba
            simp only [↓reduceIte, Option.some.injEq]
            constructor
            · rintro rfl
              exact ⟨Nat.lt_succ_self _, by simp⟩
            · rintro ⟨hxlt, hxstr⟩
              by_cases hxv : x = st.numNodes
              · exact hxv.symm
              · exfalso
                simp only [hxv, ↓reduceIte] at hxstr
                exact hnotP (hxstr ▸ hI.mem_of_lt x (by omega))
          · simp only [hba, ↓reduceIte]
            rw [hI.children_spec w hu b x]
            constructor
            · rintro ⟨hxlt, hxstr⟩
              exact ⟨Nat.lt_succ_of_lt hxlt, by simp [Nat.ne_of_lt hxlt, hxstr]⟩
            · rintro ⟨hxlt, hxstr⟩
              by_cases hxv : x = st.numNodes
              · exfalso
                simp only [hxv, ↓reduceIte, List.append_cancel_left_eq,
                  List.cons.injEq, and_true] at hxstr
                exact hba hxstr.symm
              · simp only [hxv, ↓reduceIte] at hxstr
                exact ⟨by omega, hxstr⟩
        · by_cases hwv : w = st.numNodes
          · subst hwv
            simp only [hwu, ↓reduceIte, BTree.lookup_leaf, reduceCtorEq, false_iff, not_and]
            intro hxlt hxstr
            by_cases hxv : x = st.numNodes
            · simp only [hxv, ↓reduceIte] at hxstr
              have hlen := congrArg List.length hxstr
              simp at hlen
            · simp only [hxv, ↓reduceIte] at hxstr
              have hsub : st.nodeStr u ++ [a] <+: st.nodeStr x :=
                hxstr ▸ List.prefix_append _ _
              exact hnotP (hP _ _ (hI.mem_of_lt x (by omega)) hsub)
          · simp only [hwu, hwv, ↓reduceIte]
            rw [hI.children_spec w (by omega) b x]
            constructor
            · rintro ⟨hxlt, hxstr⟩
              exact ⟨Nat.lt_succ_of_lt hxlt, by simp [Nat.ne_of_lt hxlt, hxstr]⟩
            · rintro ⟨hxlt, hxstr⟩
              by_cases hxv : x = st.numNodes
              · exfalso
                simp only [hxv, ↓reduceIte] at hxstr
                have hpref : st.nodeStr w = st.nodeStr u ∧ b = a := by
                  have hlen := congrArg List.length hxstr
                  simp only [List.length_append, List.length_singleton] at hlen
                  have hinj := List.append_inj hxstr (by omega)
                  exact ⟨hinj.1.symm, List.singleton_inj.mp hinj.2.symm⟩
                exact hwu (hI.str_inj w (by omega) u hu hpref.1)
              · simp only [hxv, ↓reduceIte] at hxstr
                exact ⟨by omega, hxstr⟩
    }

/-- `insertFrom` inserts all prefixes of `nodeStr u ++ s` in `|s|` character steps. -/
private theorem OrderedTrieState.insertFrom_spec [Fintype α]
    (s : List α) :
    ∀ {st : OrderedTrieState α} {P : List α → Prop},
      PrefixClosed P → st.Inv P → ∀ {u : ℕ}, u < st.numNodes →
      let (st', v) := st.insertFrom u s
      PrefixClosed (fun w => P w ∨ w <+: st.nodeStr u ++ s) ∧
      st'.Inv (fun w => P w ∨ w <+: st.nodeStr u ++ s) ∧
      st.numNodes ≤ st'.numNodes ∧
      (∀ w < st.numNodes, st'.nodeStr w = st.nodeStr w) ∧
      v < st'.numNodes ∧
      st'.nodeStr v = st.nodeStr u ++ s ∧
      st'.cost ≤ st.cost + (8 * (Nat.log 2 (Fintype.card α) + 1) + 2) * s.length := by
  induction s with
  | nil =>
    intro st P hP hI u hu
    have hPeq : (fun w => P w ∨ w <+: st.nodeStr u ++ []) = P := by
      funext w
      simp only [List.append_nil, eq_iff_iff, or_iff_left_iff_imp]
      exact fun hwu => hP w (st.nodeStr u) (hI.mem_of_lt u hu) hwu
    rw [insertFrom, hPeq]
    exact ⟨hP, hI, le_rfl, fun _ _ => rfl, hu, by simp, by simp⟩
  | cons a rest ih =>
    intro st P hP hI u hu
    have h1 := st.stepChar_spec hP hI hu a
    rcases hsc : st.stepChar u a with ⟨st₁, v₁⟩
    rw [hsc] at h1
    obtain ⟨hP₁, hI₁, hnum₁, hpres₁, hv₁lt, hv₁str, hcost₁⟩ := h1
    have h2 := ih hP₁ hI₁ hv₁lt
    rcases hif : st₁.insertFrom v₁ rest with ⟨st₂, v₂⟩
    rw [hif] at h2
    obtain ⟨hP₂, hI₂, hnum₂, hpres₂, hv₂lt, hv₂str, hcost₂⟩ := h2
    have hPeq : (fun w => (P w ∨ w = st.nodeStr u ++ [a]) ∨ w <+: st₁.nodeStr v₁ ++ rest) =
        (fun w => P w ∨ w <+: st.nodeStr u ++ a :: rest) := by
      funext w
      rw [hv₁str, List.append_assoc, List.singleton_append]
      refine propext ⟨?_, ?_⟩
      · rintro ((hPw | rfl) | hpref)
        · exact Or.inl hPw
        · exact Or.inr ⟨rest, by simp [List.append_assoc]⟩
        · exact Or.inr hpref
      · rintro (hPw | hpref)
        · exact Or.inl (Or.inl hPw)
        · exact Or.inr hpref
    rw [insertFrom, hsc]
    dsimp only
    rw [hif]
    dsimp only
    rw [hPeq] at hP₂ hI₂
    rw [hv₁str, List.append_assoc, List.singleton_append] at hv₂str
    refine ⟨hP₂, hI₂, hnum₁.trans hnum₂, fun w hw => (hpres₂ w (lt_of_lt_of_le hw hnum₁)).trans
      (hpres₁ w hw), hv₂lt, hv₂str, ?_⟩
    rw [List.length_cons, Nat.mul_add_one]
    omega

/-- `buildOrderedTrieAux` inserts all strings of `L`, preserving `Inv`, returning exact endpoint
nodes, and charging at most `(8 * (Nat.log 2 σ + 1) + 2) * totalLen L`. -/
private theorem buildOrderedTrieAux_spec [Fintype α]
    (L : List (List α)) :
    ∀ {st : OrderedTrieState α} {P : List α → Prop},
      PrefixClosed P → st.Inv P →
      let (st', ends) := buildOrderedTrieAux st L
      st'.Inv (fun w => P w ∨ ∃ s ∈ L, w <+: s) ∧
      st.numNodes ≤ st'.numNodes ∧
      (∀ w < st.numNodes, st'.nodeStr w = st.nodeStr w) ∧
      (∃ hlen : ends.length = L.length,
        ∀ i : Fin L.length, ends[i.val]'(lt_of_lt_of_eq i.isLt hlen.symm) < st'.numNodes ∧
          st'.nodeStr (ends[i.val]'(lt_of_lt_of_eq i.isLt hlen.symm)) = L[i]) ∧
      st'.cost ≤ st.cost + (8 * (Nat.log 2 (Fintype.card α) + 1) + 2) * totalLen L := by
  induction L with
  | nil =>
    intro st P _ hI
    have hPeq : (fun w => P w ∨ ∃ s ∈ ([] : List (List α)), w <+: s) = P := by
      funext w; simp
    rw [buildOrderedTrieAux, hPeq]
    exact ⟨hI, le_rfl, fun _ _ => rfl, ⟨rfl, fun i => Fin.elim0 i⟩, by simp⟩
  | cons s rest ih =>
    intro st P hP hI
    have h1 := st.insertFrom_spec s hP hI hI.numNodes_pos
    rcases hif : st.insertFrom 0 s with ⟨st₁, e₁⟩
    rw [hif, hI.root_str, List.nil_append] at h1
    obtain ⟨hP₁, hI₁, hnum₁, hpres₁, he₁lt, he₁str, hcost₁⟩ := h1
    have h2 := ih hP₁ hI₁
    rcases haux : buildOrderedTrieAux st₁ rest with ⟨st₂, restEnds⟩
    rw [haux] at h2
    obtain ⟨hI₂, hnum₂, hpres₂, ⟨hlen₂, hends₂⟩, hcost₂⟩ := h2
    have hPeq : (fun w => (P w ∨ w <+: s) ∨ ∃ t ∈ rest, w <+: t) =
        (fun w => P w ∨ ∃ t ∈ s :: rest, w <+: t) := by
      funext w
      refine propext ⟨?_, ?_⟩
      · rintro ((hPw | hws) | ⟨t, ht, hwt⟩)
        · exact Or.inl hPw
        · exact Or.inr ⟨s, List.mem_cons_self, hws⟩
        · exact Or.inr ⟨t, List.mem_cons_of_mem s ht, hwt⟩
      · rintro (hPw | ⟨t, ht, hwt⟩)
        · exact Or.inl (Or.inl hPw)
        · rcases List.mem_cons.mp ht with rfl | ht'
          · exact Or.inl (Or.inr hwt)
          · exact Or.inr ⟨t, ht', hwt⟩
    rw [buildOrderedTrieAux, hif]
    dsimp only
    rw [haux]
    dsimp only
    rw [hPeq] at hI₂
    have hlen_eq : (e₁ :: restEnds).length = (s :: rest).length := by simp [hlen₂]
    refine ⟨hI₂, hnum₁.trans hnum₂, fun w hw => (hpres₂ w (lt_of_lt_of_le hw hnum₁)).trans
      (hpres₁ w hw), ⟨hlen_eq, fun i => ?_⟩, ?_⟩
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact ⟨lt_of_lt_of_le he₁lt hnum₂, (hpres₂ e₁ he₁lt).trans he₁str⟩
      · simpa using hends₂ j
    · rw [totalLen_cons, Nat.mul_add]
      omega

/-- Endpoint list returned by `buildOrderedTrie S` has length `S.length`. -/
theorem buildOrderedTrie_length_snd (S : List (List α)) :
    (buildOrderedTrie S).2.length = S.length := by
  have hlen : ∀ (t : OrderedTrieState α) (L : List (List α)),
      (buildOrderedTrieAux t L).2.length = L.length := by
    intro t L
    induction L generalizing t with
    | nil => rfl
    | cons s L ih => simp [buildOrderedTrieAux, ih]
  exact hlen OrderedTrieState.init S

/-- The trie returned by `buildOrderedTrie S` always contains at least the root (`0 < numNodes`). -/
theorem buildOrderedTrie_numNodes_pos (S : List (List α)) :
    0 < (buildOrderedTrie S).1.numNodes := by
  have hsc : ∀ (t : OrderedTrieState α) u a, t.numNodes ≤ (t.stepChar u a).1.numNodes := by
    intro t u a; unfold OrderedTrieState.stepChar
    cases BTree.lookup a (t.children u) <;> simp
  have hif : ∀ (s : List α) (t : OrderedTrieState α) u,
      t.numNodes ≤ (t.insertFrom u s).1.numNodes := by
    intro s
    induction s with
    | nil => intro t u; exact le_rfl
    | cons a s ih =>
      intro t u; unfold OrderedTrieState.insertFrom
      exact (hsc t u a).trans (ih _ _)
  have hpos : ∀ (t : OrderedTrieState α) (L : List (List α)),
      0 < t.numNodes → 0 < (buildOrderedTrieAux t L).1.numNodes := by
    intro t L
    induction L generalizing t with
    | nil => intro h; exact h
    | cons s L ih =>
      intro h; unfold buildOrderedTrieAux
      exact ih _ (lt_of_lt_of_le h (hif s t 0))
  exact hpos OrderedTrieState.init S Nat.zero_lt_one

/-- **Phase 1 summary**: `buildOrderedTrie S` builds the exact `BTree`-backed trie of `S`
in at most `(8 * (Nat.log 2 σ + 1) + 2) * totalLen S` operations. -/
theorem buildOrderedTrie_spec [Fintype α] (S : List (List α)) :
    let (st, ends) := buildOrderedTrie S
    st.Inv (IsNode S) ∧
    (∃ hlen : ends.length = S.length,
      ∀ i : Fin S.length, ends[i.val]'(lt_of_lt_of_eq i.isLt hlen.symm) < st.numNodes ∧
        st.nodeStr (ends[i.val]'(lt_of_lt_of_eq i.isLt hlen.symm)) = S[i]) ∧
    st.cost ≤ (8 * (Nat.log 2 (Fintype.card α) + 1) + 2) * totalLen S := by
  have hP0 : PrefixClosed (fun w : List α => w = []) := by
    intro x y hy hxy
    subst hy
    exact List.prefix_nil.mp hxy
  have h := buildOrderedTrieAux_spec S hP0 OrderedTrieState.inv_init
  rcases htr : buildOrderedTrieAux OrderedTrieState.init S with ⟨st, ends⟩
  rw [htr] at h
  have hPeq : (fun w : List α => w = [] ∨ ∃ s ∈ S, w <+: s) = IsNode S := rfl
  rw [hPeq] at h
  rw [buildOrderedTrie, htr]
  exact ⟨h.1, h.2.2.2.1, by simpa [OrderedTrieState.init] using h.2.2.2.2⟩

end TrieBuild

end Papers.arxiv_2407_17814
