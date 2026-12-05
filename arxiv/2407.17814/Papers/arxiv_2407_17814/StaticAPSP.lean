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

public import Papers.arxiv_2407_17814.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# Static All-Pairs Suffix-Prefix Algorithm (Algorithm 1, Theorem 4 & Corollary 1)

This module formalizes Section 4 of Masaru Kikuchi and Shunsuke Inenaga,
*All-Pairs Suffix-Prefix on Fully Dynamic Set of Strings* (`arXiv:2407.17814`,
`main.tex:620–723`):

* `StaticAPSPIndex`: the concrete preprocessed data structure storing `AC(𝒮)` (`Trie(𝒮)` +
  `flink`), the compacted trie `ComTrie(𝒮)`, the `des` links, and string-id endpoints, together
  with its explicit `space` footprint (`O(n)`).
* `algorithm1ForString` and `staticAPSPAlgorithm`: exact executable formalization of Algorithm 1
  (`main.tex:636–650`) and its length-threshold variant (`main.tex:705–723`), returning both the
  reported overlap set and the exact operation count (failure-link hops, `ComTrie` node visits,
  `ComTrie` edge inspections, mark checks, and unmarking steps).
* Correctness (`algorithm1ForString_output_eq`, `staticAPSPAlgorithm_output_eq`): proves that
  Algorithm 1 reports `ℒ_𝒮^{≥ ℓ}` (and `ℒ_𝒮` when `ℓ = 0`) without duplicates or omissions.
* Sharp output-sensitive time & space complexity (`algorithm1ForString_cost_le`,
  `staticAPSPAlgorithm_cost_le`, `staticAPSPAlgorithm_unbounded_cost_le`):
  proves the exact forest-degree counting bound `cost ≤ 4 * |ℒ_𝒮^{≥ ℓ}| + 15 * ‖𝒮‖`
  (and `≤ 4 * k^2 + 15 * ‖𝒮‖` when `ℓ = 0`) using `O(‖𝒮‖)` working space, reusing the exact
  same `StaticAPSPIndex` across arbitrary length thresholds `ℓ`.
* Formalization note witness (`post_step_length_check_counterexample`): compiling counterexample
  showing why the loop termination test in `main.tex:718–719` must check `|str(v)| < ℓ` *before*
  Step (2) rather than `|str(v)| ≤ ℓ` *after* Step (2).
-/

public section

namespace Papers.arxiv_2407_17814

open Cslib.Algorithms.Lean.AhoCorasick

/-! ## Concrete Static APSP Index (`AC(𝒮)` + `ComTrie(𝒮)` + `des`) -/

section StaticIndex

variable {α : Type*}

/-- Concrete indexed representation of `AC(𝒮)`, `ComTrie(𝒮)`, and `des` for a collection of
strings `S` (`main.tex:380–456, 626–650`). Every component is a concrete finite table so its
exact working space is directly measured by `StaticAPSPIndex.space`. -/
structure StaticAPSPIndex (α : Type*) (S : List (List α)) where
  /-- Number of nodes in `Trie(𝒮)` (node `0` is the root `[]`). -/
  numTrieNodes : ℕ
  /-- The trie has at least the root node. -/
  numTrieNodes_pos : 0 < numTrieNodes
  /-- String label `str(v)` of each trie node. -/
  trieStr : Fin numTrieNodes → List α
  /-- String depth `|str(v)|` stored at each trie node. -/
  trieDepth : Fin numTrieNodes → ℕ
  /-- Failure link `flink(v)` in `AC(𝒮)`. -/
  flink : Fin numTrieNodes → Fin numTrieNodes
  /-- Pointer from string index `i` to the trie node representing `S_i`. -/
  strNode : Fin S.length → Fin numTrieNodes
  /-- Number of nodes in `ComTrie(𝒮)` (node `0` is the root `[]`). -/
  numComNodes : ℕ
  /-- `ComTrie(𝒮)` has at least the root node. -/
  numComNodes_pos : 0 < numComNodes
  /-- String label of each `ComTrie(𝒮)` node. -/
  comStr : Fin numComNodes → List α
  /-- Outgoing child list of each `ComTrie(𝒮)` node. -/
  comChildren : Fin numComNodes → List (Fin numComNodes)
  /-- Optional string id `j` stored at a `ComTrie(𝒮)` node representing `S_j`. -/
  comId : Fin numComNodes → Option (Fin S.length)
  /-- Shallowest `ComTrie(𝒮)` descendant `des(v)` for each trie node `v`. -/
  desNode : Fin numTrieNodes → Fin numComNodes

/-- Explicit working-space footprint of `StaticAPSPIndex` (counting all trie node entries,
failure/des pointers, string pointers, compact trie nodes, and compact trie edges). -/
def StaticAPSPIndex.space {S : List (List α)} (idx : StaticAPSPIndex α S) : ℕ :=
  3 * idx.numTrieNodes + S.length + 2 * idx.numComNodes +
    ∑ u : Fin idx.numComNodes, (idx.comChildren u).length

/-- Semantic validity invariant tying a concrete `StaticAPSPIndex α S` 1-to-1 to the mathematical
objects `Trie(𝒮)`, `failure S`, `ComTrie(𝒮)`, and `des S`. -/
structure StaticAPSPIndex.Valid [DecidableEq α] {S : List (List α)}
    (idx : StaticAPSPIndex α S) : Prop where
  /-- Node `0` is the trie root `[]`. -/
  trieRoot : idx.trieStr ⟨0, idx.numTrieNodes_pos⟩ = []
  /-- Trie node string labels are injective. -/
  trieStr_inj : Function.Injective idx.trieStr
  /-- Trie nodes are in bijection with `Trie(𝒮)`. -/
  trieStr_mem : ∀ v, IsNode S (idx.trieStr v)
  /-- Every trie node of `S` appears in `idx`. -/
  trieStr_surj : ∀ w, IsNode S w → ∃ v, idx.trieStr v = w
  /-- Stored depth equals string length. -/
  trieDepth_eq : ∀ v, idx.trieDepth v = (idx.trieStr v).length
  /-- Stored failure link matches `Cslib.Algorithms.Lean.AhoCorasick.failure`. -/
  flink_spec : ∀ v, idx.trieStr (idx.flink v) = failure S (idx.trieStr v)
  /-- `strNode i` represents `S[i]`. -/
  strNode_spec : ∀ i : Fin S.length, idx.trieStr (idx.strNode i) = S[i]
  /-- `ComTrie` root `0` represents `[]`. -/
  comRoot : idx.comStr ⟨0, idx.numComNodes_pos⟩ = []
  /-- `ComTrie` node labels are injective. -/
  comStr_inj : Function.Injective idx.comStr
  /-- `ComTrie` nodes are in bijection with `ComTrie(𝒮)`. -/
  comStr_mem : ∀ u, IsComTrieNode S (idx.comStr u)
  /-- Every node of `ComTrie(𝒮)` appears in `idx`. -/
  comStr_surj : ∀ w, IsComTrieNode S w → ∃ u, idx.comStr u = w
  /-- Every `ComTrie` child list has no duplicates. -/
  comChildren_nodup : ∀ u, (idx.comChildren u).Nodup
  /-- `c ∈ comChildren u` iff `u` is the immediate strict prefix ancestor of `c` in `ComTrie(𝒮)`. -/
  comChildren_spec : ∀ u c, c ∈ idx.comChildren u ↔
    idx.comStr u <+: idx.comStr c ∧ idx.comStr u ≠ idx.comStr c ∧
      ∀ w, IsComTrieNode S w → idx.comStr u <+: w → w <+: idx.comStr c →
        w = idx.comStr u ∨ w = idx.comStr c
  /-- `comId u = some j` iff `u` represents `S[j]`. -/
  comId_spec : ∀ u j, idx.comId u = some j ↔ idx.comStr u = S[j]
  /-- `desNode v` represents `des S (trieStr v)`. -/
  desNode_spec : ∀ v, idx.comStr (idx.desNode v) = des S (idx.trieStr v)

variable [DecidableEq α]

theorem StaticAPSPIndex.Valid.numTrieNodes_le {S : List (List α)}
    {idx : StaticAPSPIndex α S} (hV : idx.Valid) :
    idx.numTrieNodes ≤ totalLen S + 1 := by
  have hinj : Function.Injective idx.trieStr := hV.trieStr_inj
  have hcard : idx.numTrieNodes ≤ (trieNodes S).card := by
    have h1 : (Finset.univ.image idx.trieStr).card = idx.numTrieNodes := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hsub : Finset.univ.image idx.trieStr ⊆ trieNodes S := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨v, _, rfl⟩
      exact mem_trieNodes_iff.mpr (hV.trieStr_mem v)
    exact h1 ▸ Finset.card_le_card hsub
  exact hcard.trans (card_trieNodes_le S)

theorem StaticAPSPIndex.Valid.numComNodes_le {S : List (List α)}
    {idx : StaticAPSPIndex α S} (hV : idx.Valid) :
    idx.numComNodes ≤ 2 * S.length + 1 := by
  have hinj : Function.Injective idx.comStr := hV.comStr_inj
  have hcard : idx.numComNodes ≤ (comTrieNodes S).card := by
    have h1 : (Finset.univ.image idx.comStr).card = idx.numComNodes := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hsub : Finset.univ.image idx.comStr ⊆ comTrieNodes S := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨u, _, rfl⟩
      exact mem_comTrieNodes_iff.mpr (hV.comStr_mem u)
    exact h1 ▸ Finset.card_le_card hsub
  exact hcard.trans (card_comTrieNodes_le S)

/-- Every node in `ComTrie(𝒮)` has at most one parent in `comChildren`. -/
theorem StaticAPSPIndex.Valid.parent_unique {S : List (List α)}
    {idx : StaticAPSPIndex α S} (hV : idx.Valid)
    {u₁ u₂ c : Fin idx.numComNodes}
    (h1 : c ∈ idx.comChildren u₁) (h2 : c ∈ idx.comChildren u₂) :
    u₁ = u₂ := by
  obtain ⟨hp1, hne1, hmid1⟩ := (hV.comChildren_spec u₁ c).mp h1
  obtain ⟨hp2, hne2, hmid2⟩ := (hV.comChildren_spec u₂ c).mp h2
  have hcomp : idx.comStr u₁ <+: idx.comStr u₂ ∨ idx.comStr u₂ <+: idx.comStr u₁ := by
    by_cases hle : (idx.comStr u₁).length ≤ (idx.comStr u₂).length
    · exact Or.inl (List.prefix_of_prefix_length_le hp1 hp2 hle)
    · exact Or.inr (List.prefix_of_prefix_length_le hp2 hp1 (by omega))
  rcases hcomp with h12 | h21
  · rcases hmid1 (idx.comStr u₂) (hV.comStr_mem u₂) h12 hp2 with heq | heq
    · exact hV.comStr_inj heq.symm
    · exact absurd heq hne2
  · rcases hmid2 (idx.comStr u₁) (hV.comStr_mem u₁) h21 hp1 with heq | heq
    · exact hV.comStr_inj heq
    · exact absurd heq hne1

/-- In any tree, the sum of out-degrees over any subset `U` of nodes whose children all lie in `W`
is at most `|W|`. This single inequality powers both the `O(n)` space bound and the sharp
output-sensitive complexity bound of Corollary 1. -/
theorem StaticAPSPIndex.Valid.sum_deg_le_card {S : List (List α)}
    {idx : StaticAPSPIndex α S} (hV : idx.Valid)
    (U W : Finset (Fin idx.numComNodes))
    (hclosed : ∀ u ∈ U, ∀ c ∈ idx.comChildren u, c ∈ W) :
    ∑ u ∈ U, (idx.comChildren u).length ≤ W.card := by
  have hlen : ∀ u ∈ U, (idx.comChildren u).length = (idx.comChildren u).toFinset.card := fun u _ =>
    (List.toFinset_card_of_nodup (hV.comChildren_nodup u)).symm
  rw [Finset.sum_congr rfl hlen]
  have hdisj : (U : Set (Fin idx.numComNodes)).PairwiseDisjoint
      fun u => (idx.comChildren u).toFinset := by
    intro u₁ _ u₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    exact hne (hV.parent_unique (List.mem_toFinset.mp hc1) (List.mem_toFinset.mp hc2))
  rw [← Finset.card_biUnion hdisj]
  refine Finset.card_le_card fun c hc => ?_
  rcases Finset.mem_biUnion.mp hc with ⟨u, hu, hcu⟩
  exact hclosed u hu c (List.mem_toFinset.mp hcu)

/-- Exact `O(n)` working-space bound for any valid `StaticAPSPIndex` on non-empty strings
(`main.tex:666, 707`). -/
theorem StaticAPSPIndex.Valid.space_le {S : List (List α)}
    {idx : StaticAPSPIndex α S} (hV : idx.Valid) (hne : ∀ s ∈ S, s ≠ []) :
    idx.space ≤ 10 * totalLen S + 6 := by
  have hT := hV.numTrieNodes_le
  have hC := hV.numComNodes_le
  have hE : ∑ u : Fin idx.numComNodes, (idx.comChildren u).length ≤ idx.numComNodes := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      hV.sum_deg_le_card Finset.univ Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
  have hk := length_le_totalLen_of_nonempty hne
  unfold StaticAPSPIndex.space
  omega

/-- Every `ComTrie` edge strictly increases string length. -/
theorem StaticAPSPIndex.Valid.length_lt_of_mem_comChildren {S : List (List α)}
    {idx : StaticAPSPIndex α S} (hV : idx.Valid)
    {u c : Fin idx.numComNodes} (hc : c ∈ idx.comChildren u) :
    (idx.comStr u).length < (idx.comStr c).length := by
  obtain ⟨hpref, hne, _⟩ := (hV.comChildren_spec u c).mp hc
  exact lt_of_le_of_ne hpref.length_le fun hlen => hne (hpref.eq_of_length hlen)

/-- Every proper `ComTrie` descendant `w` of `u` descends through a unique child `c ∈ comChildren u`
with `comStr c <+: comStr w`. -/
theorem StaticAPSPIndex.Valid.exists_child_prefix {S : List (List α)}
    {idx : StaticAPSPIndex α S} (hV : idx.Valid)
    {u w : Fin idx.numComNodes} (hpref : idx.comStr u <+: idx.comStr w) (hne : u ≠ w) :
    ∃ c ∈ idx.comChildren u, idx.comStr c <+: idx.comStr w := by
  let A := (comTrieNodes S).filter fun z =>
    idx.comStr u <+: z ∧ z <+: idx.comStr w ∧ z ≠ idx.comStr u
  have hAne : A.Nonempty :=
    ⟨idx.comStr w, Finset.mem_filter.mpr ⟨mem_comTrieNodes_iff.mpr (hV.comStr_mem w),
      hpref, List.prefix_rfl, fun h => hne (hV.comStr_inj h.symm)⟩⟩
  obtain ⟨z, hzA, hmin⟩ := Finset.exists_min_image A List.length hAne
  have hz_prop := Finset.mem_filter.mp hzA
  obtain ⟨c, hc_eq⟩ := hV.comStr_surj z (mem_comTrieNodes_iff.mp hz_prop.1)
  refine ⟨c, (hV.comChildren_spec u c).mpr ⟨hc_eq.symm ▸ hz_prop.2.1,
    fun heq => hz_prop.2.2.2 (hc_eq ▸ heq.symm), fun x hx hux hxc => ?_⟩,
    hc_eq.symm ▸ hz_prop.2.2.1⟩
  by_cases hxu : x = idx.comStr u
  · exact Or.inl hxu
  · right
    have hxA : x ∈ A := Finset.mem_filter.mpr ⟨mem_comTrieNodes_iff.mpr hx, hux,
      (hc_eq ▸ hxc).trans hz_prop.2.2.1, hxu⟩
    have hle1 : z.length ≤ x.length := hmin x hxA
    have hle2 : x.length ≤ z.length := (hc_eq ▸ hxc).length_le
    exact (hc_eq ▸ hxc).eq_of_length (Nat.le_antisymm hle2 hle1) ▸ hc_eq.symm

end StaticIndex

/-! ## Section 4: Executable Algorithm 1 and Length-Bounded Variant -/

section Algorithm1

variable {α : Type*} [DecidableEq α]

/-- Result of traversing the unmarked induced subtree `T_u` in `ComTrie(𝒮)` (Algorithm 1,
Step (2), `main.tex:641–646`). Records the visited `ComTrie` nodes, reported `(i, j, len)` triples,
and exact traversal cost (1 per visited node plus 1 per inspected child edge). -/
structure SubtreeVisitResult (n : ℕ) where
  /-- Unmarked `ComTrie` nodes visited during the traversal. -/
  visited : Finset (Fin n)
  /-- Overlap triples `(i, j, len)` emitted at visited id nodes. -/
  reported : Finset (ℕ × ℕ × ℕ)
  /-- Exact operation count: visited nodes plus inspected outgoing child edges. -/
  cost : ℕ

/-- Depth-first traversal of the unmarked induced subtree `T_u` of `ComTrie(𝒮)` rooted at `u`
with fuel `fuel` (Algorithm 1 Step (2), `main.tex:643–644`). -/
def traverseUnmarked {S : List (List α)} (idx : StaticAPSPIndex α S)
    (i len : ℕ) (marked : Finset (Fin idx.numComNodes)) :
    ℕ → Fin idx.numComNodes → SubtreeVisitResult idx.numComNodes
  | 0, _ => ⟨∅, ∅, 0⟩
  | fuel + 1, u =>
    if u ∈ marked then
      ⟨∅, ∅, 0⟩
    else
      let selfRep : Finset (ℕ × ℕ × ℕ) :=
        match idx.comId u with
        | some j => {(i, j.val, len)}
        | none => ∅
      let children := idx.comChildren u
      let stepChild : SubtreeVisitResult idx.numComNodes → Fin idx.numComNodes →
          SubtreeVisitResult idx.numComNodes := fun acc c =>
        let sub := traverseUnmarked idx i len marked fuel c
        ⟨acc.visited ∪ sub.visited, acc.reported ∪ sub.reported, acc.cost + sub.cost + 1⟩
      children.foldl stepChild ⟨{u}, selfRep, 1⟩

omit [DecidableEq α] in
/-- Helper lemma unfolding `foldl` over `SubtreeVisitResult`. -/
private theorem foldl_traverseUnmarked {S : List (List α)} (idx : StaticAPSPIndex α S)
    (i len : ℕ) (marked : Finset (Fin idx.numComNodes)) (fuel : ℕ)
    (cs : List (Fin idx.numComNodes)) (init : SubtreeVisitResult idx.numComNodes) :
    let res := cs.foldl (fun acc c =>
      let sub := traverseUnmarked idx i len marked fuel c
      ⟨acc.visited ∪ sub.visited, acc.reported ∪ sub.reported, acc.cost + sub.cost + 1⟩) init
    (∀ w, w ∈ res.visited ↔ w ∈ init.visited ∨
        ∃ c ∈ cs, w ∈ (traverseUnmarked idx i len marked fuel c).visited) ∧
    (∀ e, e ∈ res.reported ↔ e ∈ init.reported ∨
        ∃ c ∈ cs, e ∈ (traverseUnmarked idx i len marked fuel c).reported) ∧
    res.cost = init.cost + cs.length +
      (cs.map fun c => (traverseUnmarked idx i len marked fuel c).cost).sum := by
  induction cs generalizing init with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, List.mem_cons, List.length_cons, List.map_cons, List.sum_cons]
    have h := ih ⟨init.visited ∪ (traverseUnmarked idx i len marked fuel c).visited,
      init.reported ∪ (traverseUnmarked idx i len marked fuel c).reported,
      init.cost + (traverseUnmarked idx i len marked fuel c).cost + 1⟩
    refine ⟨fun w => ?_, fun e => ?_, ?_⟩
    · rw [h.1 w, Finset.mem_union]
      constructor
      · rintro ((hw | hw) | ⟨c', hc', hw⟩)
        · exact Or.inl hw
        · exact Or.inr ⟨c, Or.inl rfl, hw⟩
        · exact Or.inr ⟨c', Or.inr hc', hw⟩
      · rintro (hw | ⟨c', rfl | hc', hw⟩)
        · exact Or.inl (Or.inl hw)
        · exact Or.inl (Or.inr hw)
        · exact Or.inr ⟨c', hc', hw⟩
    · rw [h.2.1 e, Finset.mem_union]
      constructor
      · rintro ((he | he) | ⟨c', hc', he⟩)
        · exact Or.inl he
        · exact Or.inr ⟨c, Or.inl rfl, he⟩
        · exact Or.inr ⟨c', Or.inr hc', he⟩
      · rintro (he | ⟨c', rfl | hc', he⟩)
        · exact Or.inl (Or.inl he)
        · exact Or.inl (Or.inr he)
        · exact Or.inr ⟨c', hc', he⟩
    · have hc := h.2.2
      dsimp only at hc
      omega

/-- A node `w` is reachable from `u` in `ComTrie` avoiding `marked` iff `comStr u <+: comStr w`
and no `ComTrie` node `z` with `comStr u <+: comStr z <+: comStr w` is in `marked`. -/
def ReachableUnmarked {S : List (List α)} (idx : StaticAPSPIndex α S)
    (marked : Finset (Fin idx.numComNodes)) (u w : Fin idx.numComNodes) : Prop :=
  idx.comStr u <+: idx.comStr w ∧
    ∀ z : Fin idx.numComNodes, idx.comStr u <+: idx.comStr z →
      idx.comStr z <+: idx.comStr w → z ∉ marked

/-- Exact characterization of `traverseUnmarked` when `fuel` exceeds the remaining height
`maxLen + 1 - |comStr u|`: visited nodes are exactly `ReachableUnmarked`, reported triples are
exactly the id nodes in that set, and exact cost equals
`∑ w ∈ visited, (1 + (comChildren w).length)`. -/
theorem traverseUnmarked_spec {S : List (List α)} {idx : StaticAPSPIndex α S} (hV : idx.Valid)
    (i len : ℕ) (marked : Finset (Fin idx.numComNodes)) :
    ∀ (fuel : ℕ) (u : Fin idx.numComNodes),
      (∀ w : Fin idx.numComNodes, idx.comStr u <+: idx.comStr w →
        (idx.comStr w).length - (idx.comStr u).length < fuel) →
      let res := traverseUnmarked idx i len marked fuel u
      (∀ w, w ∈ res.visited ↔ ReachableUnmarked idx marked u w) ∧
      (∀ e, e ∈ res.reported ↔
        ∃ w ∈ res.visited, ∃ j : Fin S.length, idx.comId w = some j ∧ e = (i, j.val, len)) ∧
      res.cost = ∑ w ∈ res.visited, (1 + (idx.comChildren w).length) := by
  intro fuel
  induction fuel with
  | zero =>
    intro u hfuel
    exfalso
    have := hfuel u List.prefix_rfl
    omega
  | succ fuel ih =>
    intro u hfuel
    unfold traverseUnmarked
    split_ifs with hum
    · refine ⟨fun w => ?_, fun e => ?_, by simp⟩
      · simp only [Finset.notMem_empty, false_iff, ReachableUnmarked, not_and, not_forall,
          Classical.not_not]
        intro hpref
        exact ⟨u, List.prefix_rfl, hpref, hum⟩
      · simp
    · let selfRep : Finset (ℕ × ℕ × ℕ) :=
        match idx.comId u with
        | some j => {(i, j.val, len)}
        | none => ∅
      let stepChild : SubtreeVisitResult idx.numComNodes → Fin idx.numComNodes →
          SubtreeVisitResult idx.numComNodes := fun acc c =>
        let sub := traverseUnmarked idx i len marked fuel c
        ⟨acc.visited ∪ sub.visited, acc.reported ∪ sub.reported, acc.cost + sub.cost + 1⟩
      let res := (idx.comChildren u).foldl stepChild ⟨{u}, selfRep, 1⟩
      have hfl := foldl_traverseUnmarked idx i len marked fuel (idx.comChildren u) ⟨{u}, selfRep, 1⟩
      have hchild_spec : ∀ c ∈ idx.comChildren u,
          let sub := traverseUnmarked idx i len marked fuel c
          (∀ w, w ∈ sub.visited ↔ ReachableUnmarked idx marked c w) ∧
          (∀ e, e ∈ sub.reported ↔
            ∃ w ∈ sub.visited, ∃ j : Fin S.length, idx.comId w = some j ∧ e = (i, j.val, len)) ∧
          sub.cost = ∑ w ∈ sub.visited, (1 + (idx.comChildren w).length) := by
        intro c hc
        refine ih c fun w hcw => ?_
        have huc := (hV.comChildren_spec u c).mp hc
        have hlt := hV.length_lt_of_mem_comChildren hc
        have huw := hfuel w (huc.1.trans hcw)
        have hle := hcw.length_le
        omega
      have hvis : ∀ w, w ∈ res.visited ↔ ReachableUnmarked idx marked u w := by
        intro w
        rw [hfl.1 w, Finset.mem_singleton]
        constructor
        · rintro (hwu | ⟨c, hc, hwc⟩)
          · rw [hwu]
            refine ⟨List.prefix_rfl, fun z huz hzu => ?_⟩
            have hzeq : z = u := hV.comStr_inj
              (hzu.eq_of_length (Nat.le_antisymm hzu.length_le huz.length_le))
            exact hzeq ▸ hum
          · obtain ⟨hcw, havoid⟩ := (hchild_spec c hc).1 w |>.mp hwc
            obtain ⟨huc, _, hmid⟩ := (hV.comChildren_spec u c).mp hc
            refine ⟨huc.trans hcw, fun z huz hzw => ?_⟩
            by_cases hzc : idx.comStr c <+: idx.comStr z
            · exact havoid z hzc hzw
            · have hzc' : idx.comStr z <+: idx.comStr c := by
                have hlt : (idx.comStr z).length < (idx.comStr c).length := by
                  by_contra hge
                  exact hzc (List.prefix_of_prefix_length_le hcw hzw (by omega))
                exact List.prefix_of_prefix_length_le hzw hcw (by omega)
              rcases hmid (idx.comStr z) (hV.comStr_mem z) huz hzc' with hzu | hzc_eq
              · exact (hV.comStr_inj hzu) ▸ hum
              · exact havoid z (hzc_eq ▸ List.prefix_rfl) (hzc_eq ▸ hcw)
        · rintro ⟨huw, havoid⟩
          by_cases hwu : w = u
          · exact Or.inl hwu
          · right
            obtain ⟨c, hc, hcw⟩ := hV.exists_child_prefix huw (Ne.symm hwu)
            refine ⟨c, hc, (hchild_spec c hc).1 w |>.mpr ⟨hcw, fun z hcz hzw => ?_⟩⟩
            exact havoid z (((hV.comChildren_spec u c).mp hc).1.trans hcz) hzw
      have hvis_eq : res.visited =
          Insert.insert u ((idx.comChildren u).toFinset.biUnion fun c =>
            (traverseUnmarked idx i len marked fuel c).visited) := by
        ext w
        rw [hfl.1 w, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion]
        simp only [List.mem_toFinset]
      have hdisj_children :
          ((idx.comChildren u).toFinset : Set (Fin idx.numComNodes)).PairwiseDisjoint
            fun c => (traverseUnmarked idx i len marked fuel c).visited := by
        intro c₁ hc₁ c₂ hc₂ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        have hp1 := ((hchild_spec c₁ (List.mem_toFinset.mp hc₁)).1 w |>.mp hw1).1
        have hp2 := ((hchild_spec c₂ (List.mem_toFinset.mp hc₂)).1 w |>.mp hw2).1
        have hcomp : idx.comStr c₁ <+: idx.comStr c₂ ∨ idx.comStr c₂ <+: idx.comStr c₁ := by
          by_cases hle : (idx.comStr c₁).length ≤ (idx.comStr c₂).length
          · exact Or.inl (List.prefix_of_prefix_length_le hp1 hp2 hle)
          · exact Or.inr (List.prefix_of_prefix_length_le hp2 hp1 (by omega))
        rcases hcomp with h12 | h21
        · obtain ⟨hu2, hne2, hmid2⟩ := (hV.comChildren_spec u c₂).mp (List.mem_toFinset.mp hc₂)
          obtain ⟨hu1, hne1, _⟩ := (hV.comChildren_spec u c₁).mp (List.mem_toFinset.mp hc₁)
          rcases hmid2 (idx.comStr c₁) (hV.comStr_mem c₁) hu1 h12 with heq | heq
          · exact hne1 heq.symm
          · exact hne (hV.comStr_inj heq)
        · obtain ⟨hu1, hne1, hmid1⟩ := (hV.comChildren_spec u c₁).mp (List.mem_toFinset.mp hc₁)
          obtain ⟨hu2, hne2, _⟩ := (hV.comChildren_spec u c₂).mp (List.mem_toFinset.mp hc₂)
          rcases hmid1 (idx.comStr c₂) (hV.comStr_mem c₂) hu2 h21 with heq | heq
          · exact hne2 heq.symm
          · exact hne (hV.comStr_inj heq).symm
      have hu_not_in_children : u ∉ (idx.comChildren u).toFinset.biUnion fun c =>
          (traverseUnmarked idx i len marked fuel c).visited := by
        intro hu_mem
        rcases Finset.mem_biUnion.mp hu_mem with ⟨c, hc, huc⟩
        have hcu := ((hchild_spec c (List.mem_toFinset.mp hc)).1 u |>.mp huc).1
        have hlt := hV.length_lt_of_mem_comChildren (List.mem_toFinset.mp hc)
        have := hcu.length_le
        omega
      refine ⟨hvis, fun e => ?_, ?_⟩
      · have hu_vis : u ∈ res.visited := (hfl.1 u).mpr (Or.inl (Finset.mem_singleton_self u))
        change e ∈ res.reported ↔ ∃ w ∈ res.visited, ∃ j : Fin S.length,
          idx.comId w = some j ∧ e = (i, j.val, len)
        rw [hfl.2.1 e]
        constructor
        · rintro (he | ⟨c, hc, hec⟩)
          · cases hid : idx.comId u with
            | none => simp [selfRep, hid] at he
            | some j =>
              simp only [selfRep, hid, Finset.mem_singleton] at he
              exact ⟨u, hu_vis, j, hid, he⟩
          · obtain ⟨w, hwc, j, hj, rfl⟩ := (hchild_spec c hc).2.1 e |>.mp hec
            exact ⟨w, (hfl.1 w).mpr (Or.inr ⟨c, hc, hwc⟩), j, hj, rfl⟩
        · rintro ⟨w, hw, j, hj, rfl⟩
          rcases (hfl.1 w).mp hw with hwu | ⟨c, hc, hwc⟩
          · rw [Finset.mem_singleton] at hwu
            subst hwu
            left; simp [selfRep, hj]
          · right
            exact ⟨c, hc, (hchild_spec c hc).2.1 _ |>.mpr ⟨w, hwc, j, hj, rfl⟩⟩
      · change res.cost = ∑ w ∈ res.visited, (1 + (idx.comChildren w).length)
        rw [hfl.2.2, hvis_eq, Finset.sum_insert hu_not_in_children,
          Finset.sum_biUnion hdisj_children]
        have hsum_eq : (List.map (fun c => (traverseUnmarked idx i len marked fuel c).cost)
            (idx.comChildren u)).sum =
            ∑ c ∈ (idx.comChildren u).toFinset,
              ∑ w ∈ (traverseUnmarked idx i len marked fuel c).visited,
                (1 + (idx.comChildren w).length) := by
          rw [← List.sum_toFinset _ (hV.comChildren_nodup u)]
          refine Finset.sum_congr rfl fun c hc => ?_
          exact (hchild_spec c (List.mem_toFinset.mp hc)).2.2
        rw [hsum_eq]

/-- Result of running Algorithm 1 for a single string `S_i` with length threshold `ℓ`. -/
structure SingleStringResult (n : ℕ) where
  /-- All `ComTrie` nodes visited across all steps of the failure-link walk. -/
  visited : Finset (Fin n)
  /-- All `ComTrie` nodes marked during the walk. -/
  marked : Finset (Fin n)
  /-- Reported overlap triples `(i, j, len)` with `len ≥ ℓ`. -/
  reported : Finset (ℕ × ℕ × ℕ)
  /-- Exact total operation count (failure-link steps + subtree traversals + unmarking). -/
  cost : ℕ

/-- Inner failure-link loop of Algorithm 1 (`main.tex:636–650`, with repaired pre-step threshold
check `trieDepth v ≥ ℓ` for Corollary 1, `main.tex:715–723`). -/
def algorithm1Loop {S : List (List α)} (idx : StaticAPSPIndex α S)
    (i ℓ dfsFuel : ℕ) :
    ℕ → Fin idx.numTrieNodes → Finset (Fin idx.numComNodes) →
      SingleStringResult idx.numComNodes
  | 0, _, marked => ⟨∅, marked, ∅, marked.card⟩
  | fuel + 1, v, marked =>
    if idx.trieDepth v < ℓ then
      ⟨∅, marked, ∅, marked.card + 1⟩
    else
      let u := idx.desNode v
      let sub := traverseUnmarked idx i (idx.trieDepth v) marked dfsFuel u
      let marked' := Insert.insert u marked
      let stepCost := sub.cost + 2
      if idx.trieDepth v = 0 then
        ⟨sub.visited, marked', sub.reported, stepCost + marked'.card⟩
      else
        let rest := algorithm1Loop idx i ℓ dfsFuel fuel (idx.flink v) marked'
        ⟨sub.visited ∪ rest.visited, rest.marked, sub.reported ∪ rest.reported,
          stepCost + rest.cost⟩

/-- Algorithm 1 (`main.tex:636–650`) for a single string `S_i` with length threshold `ℓ`
(`ℓ = 0` for static-APSP, `ℓ > 0` for length-bounded static-APSP). -/
def algorithm1ForString {S : List (List α)} (idx : StaticAPSPIndex α S)
    (i : Fin S.length) (ℓ : ℕ) : SingleStringResult idx.numComNodes :=
  let v₀ := idx.strNode i
  let maxDepth := totalLen S + 1
  algorithm1Loop idx i.val ℓ maxDepth (idx.trieDepth v₀ + 1) v₀ ∅

/-- Full static-APSP algorithm (Theorem 4 when `ℓ = 0`, Corollary 1 for general `ℓ`):
runs `algorithm1ForString` for every `i : Fin S.length` reusing the exact same `idx`. -/
def staticAPSPAlgorithm {S : List (List α)} (idx : StaticAPSPIndex α S) (ℓ : ℕ) :
    Finset (ℕ × ℕ × ℕ) × ℕ :=
  let pairs := (List.finRange S.length).map fun i => algorithm1ForString idx i ℓ
  (pairs.foldr (fun r acc => r.reported ∪ acc) ∅, (pairs.map fun r => r.cost).sum)

/-- Suffix of `flinkChain` starting at `v` restricted to nodes of length `≥ ℓ`. -/
def boundedFlinkChain (S : List (List α)) (ℓ : ℕ) (v : List α) : List (List α) :=
  (flinkChain S v).filter fun w => ℓ ≤ w.length

/-- Induction invariant for `algorithm1Loop`: given a current trie node `v` and an already-marked
set `M` of `ComTrie` nodes coming from strictly longer nodes
(`∀ m ∈ M, ∃ x, |v| < |x| ∧ m = des x`),
characterizes exact visited nodes, marked nodes, reported triples, and exact cost. -/
private theorem algorithm1Loop_spec {S : List (List α)} {idx : StaticAPSPIndex α S} (hV : idx.Valid)
    (i ℓ : ℕ) :
    ∀ (fuel : ℕ) (v : Fin idx.numTrieNodes) (marked : Finset (Fin idx.numComNodes)),
      idx.trieDepth v < fuel →
      (∀ m ∈ marked, ∃ x : List α, IsNode S x ∧ (idx.trieStr v).length < x.length ∧
        idx.comStr m = des S x) →
      let res := algorithm1Loop idx i ℓ (totalLen S + 1) fuel v marked
      let chain := boundedFlinkChain S ℓ (idx.trieStr v)
      (∀ w : Fin idx.numComNodes, w ∈ res.visited ↔
        (∀ m ∈ marked, ¬ idx.comStr m <+: idx.comStr w) ∧
        ∃ x ∈ chain, des S x <+: idx.comStr w) ∧
      (∀ w : Fin idx.numComNodes, w ∈ res.marked ↔
        w ∈ marked ∨ ∃ x ∈ chain, idx.comStr w = des S x) ∧
      (∀ e, e ∈ res.reported ↔
        ∃ w : Fin idx.numComNodes, ∃ j : Fin S.length,
          idx.comId w = some j ∧
          (∀ m ∈ marked, ¬ idx.comStr m <+: idx.comStr w) ∧
          ∃ x ∈ chain, des S x <+: idx.comStr w ∧
            (∀ y ∈ chain, des S y <+: idx.comStr w → y.length ≤ x.length) ∧
            e = (i, j.val, x.length)) ∧
      res.cost ≤ ∑ w ∈ res.visited, (1 + (idx.comChildren w).length) +
        2 * chain.length + res.marked.card + 1 := by
  intro fuel
  induction fuel with
  | zero => intro v _ hfuel; omega
  | succ fuel ih =>
    intro v marked hfuel hmarked
    have hv_node : IsNode S (idx.trieStr v) := hV.trieStr_mem v
    have hdepth : idx.trieDepth v = (idx.trieStr v).length := hV.trieDepth_eq v
    unfold algorithm1Loop
    by_cases hlt : idx.trieDepth v < ℓ
    · rw [ite_eq_left hlt]
      -- `|str(v)| < ℓ`: every node in `flinkChain S (str v)` has length `≤ |str(v)| < ℓ`,
      -- so `boundedFlinkChain` is empty.
      have hchain_nil : boundedFlinkChain S ℓ (idx.trieStr v) = [] := by
        rw [boundedFlinkChain, List.filter_eq_nil_iff]
        intro x hx
        have hxsuf := ((mem_flinkChain_iff hv_node).mp hx).1
        have hle := hxsuf.length_le
        simp only [decide_eq_true_eq]
        omega
      rw [hchain_nil]
      refine ⟨fun w => by simp, fun w => by simp, fun e => by simp, by simp⟩
    · rw [ite_eq_right hlt]
      -- `ℓ ≤ |str(v)|`: process `u = desNode v`, then continue if `|str(v)| > 0`.
      have hge : ℓ ≤ (idx.trieStr v).length := by omega
      have hu_str : idx.comStr (idx.desNode v) = des S (idx.trieStr v) := hV.desNode_spec v
      have hdfs_fuel : ∀ w : Fin idx.numComNodes,
          idx.comStr (idx.desNode v) <+: idx.comStr w →
          (idx.comStr w).length - (idx.comStr (idx.desNode v)).length < totalLen S + 1 := by
        intro w _
        have hw_node := (hV.comStr_mem w).isNode
        have hw_le : (idx.comStr w).length ≤ totalLen S := by
          rcases hw_node with heq | ⟨s, hs, hws⟩
          · simp [heq]
          · exact hws.length_le.trans (length_le_totalLen_of_mem hs)
        omega
      have hsub := traverseUnmarked_spec hV i (idx.trieDepth v) marked (totalLen S + 1)
        (idx.desNode v) hdfs_fuel
      -- Key characterization of `ReachableUnmarked`: since no `m ∈ marked` can be a strict
      -- prefix of `u = des(v)`, `ReachableUnmarked marked u w ↔ u <+: w ∧ ∀ m ∈ marked, ¬ m <+: w`.
      have hreach_iff : ∀ w : Fin idx.numComNodes,
          ReachableUnmarked idx marked (idx.desNode v) w ↔
            des S (idx.trieStr v) <+: idx.comStr w ∧
            ∀ m ∈ marked, ¬ idx.comStr m <+: idx.comStr w := by
        intro w
        rw [ReachableUnmarked, hu_str]
        constructor
        · rintro ⟨huw, havoid⟩
          refine ⟨huw, fun m hm hmw => ?_⟩
          have hcomp : des S (idx.trieStr v) <+: idx.comStr m ∨
              idx.comStr m <+: des S (idx.trieStr v) := by
            by_cases hle : (des S (idx.trieStr v)).length ≤ (idx.comStr m).length
            · exact Or.inl (List.prefix_of_prefix_length_le huw hmw hle)
            · exact Or.inr (List.prefix_of_prefix_length_le hmw huw (by omega))
          rcases hcomp with hum | hmu
          · exact havoid m hum hmw hm
          · obtain ⟨x, hxnode, hlen, hm_eq⟩ := hmarked m hm
            have heq := des_eq_of_prefix_of_length_lt hxnode hv_node hlen (hm_eq ▸ hmu)
            exact havoid m (by rw [hm_eq, heq]) hmw hm
        · rintro ⟨huw, hnom⟩
          exact ⟨huw, fun z _ hzw hzm => hnom z hzm hzw⟩
      by_cases hzero : idx.trieDepth v = 0
      · rw [ite_eq_left hzero] -- `|str(v)| = 0`, so `str(v) = []`, `boundedFlinkChain = [[]]`.
        have hv_nil : idx.trieStr v = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hchain_eq : boundedFlinkChain S ℓ (idx.trieStr v) = [[]] := by
          rw [hv_nil, boundedFlinkChain, flinkChain_nil]
          have hℓ0 : ℓ = 0 := by rw [hv_nil, List.length_nil] at hge; omega
          simp [hℓ0]
        rw [hchain_eq]
        have hvis_spec : ∀ w, w ∈ (traverseUnmarked idx i (idx.trieDepth v) marked
            (totalLen S + 1) (idx.desNode v)).visited ↔
            (∀ m ∈ marked, ¬ idx.comStr m <+: idx.comStr w) ∧
            des S [] <+: idx.comStr w := by
          intro w
          rw [hsub.1 w, hreach_iff w, hv_nil]
          tauto
        refine ⟨fun w => by simpa using hvis_spec w, fun w => ?_, fun e => ?_, ?_⟩
        · simp only [Finset.mem_insert, List.mem_singleton, exists_eq_left]
          constructor
          · rintro (rfl | hm)
            · exact Or.inr (hv_nil ▸ hu_str)
            · exact Or.inl hm
          · rintro (hm | heq)
            · exact Or.inr hm
            · exact Or.inl (hV.comStr_inj (by rw [hu_str, hv_nil, heq]))
        · rw [hsub.2.1 e]
          constructor
          · rintro ⟨w, hw, j, hj, rfl⟩
            obtain ⟨hnom, hdes⟩ := (hvis_spec w).mp hw
            exact ⟨w, j, hj, hnom, [], List.mem_singleton_self _, hdes,
              fun y hy _ => by simp [List.mem_singleton.mp hy], by rw [hdepth, hv_nil]⟩
          · rintro ⟨w, j, hj, hnom, x, hx, hdes, _, rfl⟩
            rw [List.mem_singleton] at hx
            subst hx
            exact ⟨w, (hvis_spec w).mpr ⟨hnom, hdes⟩, j, hj, by rw [hdepth, hv_nil]⟩
        · rw [hsub.2.2]
          simp only [List.length_singleton]
          omega
      · -- `|str(v)| > 0`: recurse to `flink v`.
        rw [ite_eq_right hzero]
        have hv_ne : idx.trieStr v ≠ [] := fun h => hzero (by rw [hdepth, h]; rfl)
        have hchain_cons : boundedFlinkChain S ℓ (idx.trieStr v) =
            idx.trieStr v :: boundedFlinkChain S ℓ (idx.trieStr (idx.flink v)) := by
          rw [hV.flink_spec v, boundedFlinkChain, boundedFlinkChain,
            flinkChain_of_ne_nil S hv_ne, List.filter_cons]
          simp [hge]
        have hfl_lt : (idx.trieStr (idx.flink v)).length < (idx.trieStr v).length := by
          rw [hV.flink_spec v]
          exact length_failure_lt S hv_ne
        have hfuel' : idx.trieDepth (idx.flink v) < fuel := by
          rw [hV.trieDepth_eq (idx.flink v)]
          omega
        have hmarked' : ∀ m ∈ Insert.insert (idx.desNode v) marked,
            ∃ x : List α, IsNode S x ∧ (idx.trieStr (idx.flink v)).length < x.length ∧
              idx.comStr m = des S x := by
          intro m hm
          rcases Finset.mem_insert.mp hm with rfl | hm'
          · exact ⟨idx.trieStr v, hv_node, hfl_lt, hu_str⟩
          · obtain ⟨x, hxnode, hlen, hmeq⟩ := hmarked m hm'
            exact ⟨x, hxnode, hfl_lt.trans hlen, hmeq⟩
        have hrec := ih (idx.flink v) (Insert.insert (idx.desNode v) marked) hfuel' hmarked'
        -- Disjointness between `sub.visited` and `rest.visited`!
        have hdisj : Disjoint
            (traverseUnmarked idx i (idx.trieDepth v) marked (totalLen S + 1)
              (idx.desNode v)).visited
            (algorithm1Loop idx i ℓ (totalLen S + 1) fuel (idx.flink v)
              (Insert.insert (idx.desNode v) marked)).visited := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          have h1 := ((hreach_iff w).mp ((hsub.1 w).mp hw1)).1
          have h2 := ((hrec.1 w).mp hw2).1 (idx.desNode v) (Finset.mem_insert_self _ _)
          exact h2 (hu_str.symm ▸ h1)
        rw [hchain_cons]
        refine ⟨fun w => ?_, fun w => ?_, fun e => ?_, ?_⟩
        · rw [Finset.mem_union, hsub.1 w, hreach_iff w, hrec.1 w]
          constructor
          · rintro (⟨huw, hnom⟩ | ⟨hnom', x, hx, hxw⟩)
            · exact ⟨hnom, idx.trieStr v, List.mem_cons_self, huw⟩
            · exact ⟨fun m hm => hnom' m (Finset.mem_insert_of_mem hm),
                x, List.mem_cons_of_mem _ hx, hxw⟩
          · rintro ⟨hnom, x, hx, hxw⟩
            by_cases huw : des S (idx.trieStr v) <+: idx.comStr w
            · exact Or.inl ⟨huw, hnom⟩
            · right
              refine ⟨fun m hm => ?_, ?_⟩
              · rcases Finset.mem_insert.mp hm with rfl | hm'
                · exact hu_str.symm ▸ huw
                · exact hnom m hm'
              · rcases List.mem_cons.mp hx with rfl | hx'
                · exact absurd hxw huw
                · exact ⟨x, hx', hxw⟩
        · rw [hrec.2.1 w, Finset.mem_insert]
          constructor
          · rintro ((rfl | hm) | ⟨x, hx, hxw⟩)
            · exact Or.inr ⟨idx.trieStr v, List.mem_cons_self, hu_str⟩
            · exact Or.inl hm
            · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hxw⟩
          · rintro (hm | ⟨x, hx, hxw⟩)
            · exact Or.inl (Or.inr hm)
            · rcases List.mem_cons.mp hx with rfl | hx'
              · exact Or.inl (Or.inl (hV.comStr_inj (hxw.trans hu_str.symm)))
              · exact Or.inr ⟨x, hx', hxw⟩
        · rw [Finset.mem_union, hsub.2.1 e, hrec.2.2.1 e]
          have hchain_lt : ∀ y ∈ boundedFlinkChain S ℓ (idx.trieStr (idx.flink v)),
              y.length < (idx.trieStr v).length := by
            intro y hy
            have hy_mem := (List.mem_filter.mp hy).1
            have hy_suf := ((mem_flinkChain_iff (hV.trieStr_mem (idx.flink v))).mp hy_mem).1
            exact lt_of_le_of_lt hy_suf.length_le hfl_lt
          constructor
          · rintro (⟨w, hw, j, hj, rfl⟩ | ⟨w, j, hj, hnom', x, hx, hxw, hmax, rfl⟩)
            · obtain ⟨huw, hnom⟩ := (hreach_iff w).mp ((hsub.1 w).mp hw)
              refine ⟨w, j, hj, hnom, idx.trieStr v, List.mem_cons_self, huw, fun y hy _ => ?_,
                by rw [hdepth]⟩
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact le_rfl
              · exact le_of_lt (hchain_lt y hy')
            · refine ⟨w, j, hj, fun m hm => hnom' m (Finset.mem_insert_of_mem hm),
                x, List.mem_cons_of_mem _ hx, hxw, fun y hy hyw => ?_, rfl⟩
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact absurd (hu_str ▸ hyw) (hnom' (idx.desNode v) (Finset.mem_insert_self _ _))
              · exact hmax y hy' hyw
          · rintro ⟨w, j, hj, hnom, x, hx, hxw, hmax, rfl⟩
            rcases List.mem_cons.mp hx with rfl | hx'
            · left
              exact ⟨w, (hsub.1 w).mpr ((hreach_iff w).mpr ⟨hxw, hnom⟩), j, hj, by rw [hdepth]⟩
            · right
              have hnotu : ¬ des S (idx.trieStr v) <+: idx.comStr w := fun huw => by
                have h1 := hmax (idx.trieStr v) List.mem_cons_self huw
                have h2 := hchain_lt x hx'
                omega
              refine ⟨w, j, hj, fun m hm => ?_, x, hx', hxw,
                fun y hy hyw => hmax y (List.mem_cons_of_mem _ hy) hyw, rfl⟩
              rcases Finset.mem_insert.mp hm with rfl | hm'
              · exact hu_str.symm ▸ hnotu
              · exact hnom m hm'
        · rw [Finset.sum_union hdisj]
          have hc1 := hsub.2.2
          have hc2 := hrec.2.2.2
          simp only [List.length_cons]
          omega

/-- **Correctness of Algorithm 1 for a single string `S_i` with threshold `ℓ`**
(`main.tex:636–650, 705–723`):
`algorithm1ForString idx i ℓ` reports the exact set
`{(i, j, |lspo(S_i, S_j)|) | j < |S|, |lspo(S_i, S_j)| ≥ ℓ}`. -/
theorem algorithm1ForString_reported_eq {S : List (List α)} {idx : StaticAPSPIndex α S}
    (hV : idx.Valid) (i : Fin S.length) (ℓ : ℕ) :
    (algorithm1ForString idx i ℓ).reported =
      ((Finset.range S.length).image fun j =>
        (i.val, j, (lspo (strAt S i.val) (strAt S j)).length)).filter fun e => ℓ ≤ e.2.2 := by
  unfold algorithm1ForString
  have hspec := algorithm1Loop_spec hV i.val ℓ (idx.trieDepth (idx.strNode i) + 1)
    (idx.strNode i) ∅ (Nat.lt_succ_self _) (fun _ h => absurd h (Finset.notMem_empty _))
  ext e
  rw [hspec.2.2.1 e]
  simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and, Finset.mem_filter,
    Finset.mem_image, Finset.mem_range]
  have hsi : idx.trieStr (idx.strNode i) = S[i] := hV.strNode_spec i
  have hsi_node : IsNode S S[i] := isNode_of_mem (List.getElem_mem i.isLt)
  constructor
  · rintro ⟨w, j, hj, x, hx, hxw, hmax, rfl⟩
    have hw_eq : idx.comStr w = S[j] := (hV.comId_spec w j).mp hj
    rw [hsi, boundedFlinkChain, List.mem_filter, mem_flinkChain_iff hsi_node] at hx
    have hxsuf : x <:+ S[i] := hx.1.1
    have hxnode : IsNode S x := hx.1.2
    have hxℓ : ℓ ≤ x.length := by simpa using hx.2
    have hxpref : x <+: S[j] :=
      (prefix_mem_iff_des_prefix hxnode (List.getElem_mem j.isLt)).mpr (hw_eq ▸ hxw)
    have hxlspo : x = lspo S[i] S[j] := by
      refine eq_lspo hxsuf hxpref fun u hus huj => ?_
      by_cases huℓ : ℓ ≤ u.length
      · have hu_node : IsNode S u := Or.inr ⟨S[j], List.getElem_mem j.isLt, huj⟩
        have hu_mem : u ∈ boundedFlinkChain S ℓ (idx.trieStr (idx.strNode i)) := by
          rw [hsi, boundedFlinkChain, List.mem_filter, mem_flinkChain_iff hsi_node]
          exact ⟨⟨hus, hu_node⟩, by simpa using huℓ⟩
        have hu_des : des S u <+: idx.comStr w :=
          hw_eq.symm ▸ (prefix_mem_iff_des_prefix hu_node (List.getElem_mem j.isLt)).mp huj
        exact hmax u hu_mem hu_des
      · omega
    refine ⟨⟨j.val, j.isLt, ?_⟩, hxℓ⟩
    rw [strAt_eq_getElem i.isLt, strAt_eq_getElem j.isLt, hxlspo]
    rfl
  · rintro ⟨⟨jval, hjlt, rfl⟩, hℓ⟩
    let j : Fin S.length := ⟨jval, hjlt⟩
    obtain ⟨w, hw_eq⟩ := hV.comStr_surj S[j] (Or.inr (Or.inl (List.getElem_mem hjlt)))
    have hj_id : idx.comId w = some j := (hV.comId_spec w j).mpr hw_eq
    have hstr_i : strAt S i.val = S[i] := strAt_eq_getElem i.isLt
    have hstr_j : strAt S jval = S[j] := strAt_eq_getElem hjlt
    rw [hstr_i, hstr_j] at hℓ ⊢
    set x := lspo S[i] S[j]
    have hx_node : IsNode S x := Or.inr ⟨S[j], List.getElem_mem hjlt, lspo_prefix S[i] S[j]⟩
    have hx_mem : x ∈ boundedFlinkChain S ℓ (idx.trieStr (idx.strNode i)) := by
      rw [hsi, boundedFlinkChain, List.mem_filter, mem_flinkChain_iff hsi_node]
      exact ⟨⟨lspo_suffix S[i] S[j], hx_node⟩, by simpa using hℓ⟩
    have hx_des : des S x <+: idx.comStr w :=
      hw_eq.symm ▸ (prefix_mem_iff_des_prefix hx_node (List.getElem_mem hjlt)).mp
        (lspo_prefix S[i] S[j])
    refine ⟨w, j, hj_id, x, hx_mem, hx_des, fun y hy hyw => ?_, rfl⟩
    rw [hsi, boundedFlinkChain, List.mem_filter, mem_flinkChain_iff hsi_node] at hy
    have hypref : y <+: S[j] :=
      (prefix_mem_iff_des_prefix hy.1.2 (List.getElem_mem hjlt)).mpr (hw_eq ▸ hyw)
    exact length_le_lspo hy.1.1 hypref

/-- **Output-sensitive complexity bound for Algorithm 1 on a single string `S_i`**
(`main.tex:677–696, 705–723`):
Using the 3-line tree degree-counting argument `2 |B| ≤ ∑_{w ∈ U} deg(w) ≤ |U| + |M|`,
the exact cost for `S_i` is bounded by `4 * |reported| + 5 * |S_i| + 10`. -/
theorem algorithm1ForString_cost_le {S : List (List α)} {idx : StaticAPSPIndex α S}
    (hV : idx.Valid) (i : Fin S.length) (ℓ : ℕ) :
    (algorithm1ForString idx i ℓ).cost ≤
      4 * (algorithm1ForString idx i ℓ).reported.card + 5 * S[i].length + 10 := by
  unfold algorithm1ForString
  have hspec := algorithm1Loop_spec hV i.val ℓ (idx.trieDepth (idx.strNode i) + 1)
    (idx.strNode i) ∅ (Nat.lt_succ_self _) (fun _ h => absurd h (Finset.notMem_empty _))
  set res := algorithm1Loop idx i.val ℓ (totalLen S + 1)
    (idx.trieDepth (idx.strNode i) + 1) (idx.strNode i) ∅
  set chain := boundedFlinkChain S ℓ (idx.trieStr (idx.strNode i))
  have hchain_len : chain.length ≤ S[i].length + 1 := by
    have h1 : chain.length ≤ (flinkChain S (idx.trieStr (idx.strNode i))).length :=
      List.length_filter_le _ _
    have h2 := length_flinkChain_le S (idx.trieStr (idx.strNode i))
    rw [hV.strNode_spec i] at h1 h2
    omega
  -- `|res.marked| ≤ chain.length ≤ |S_i| + 1`.
  have hM_card : res.marked.card ≤ chain.length := by
    have hsub : res.marked ⊆ (chain.toFinset).image (fun x =>
        if h : IsComTrieNode S (des S x) then
          Classical.choose (hV.comStr_surj (des S x) h)
        else ⟨0, idx.numComNodes_pos⟩) := by
      intro w hw
      have hw' := (hspec.2.1 w).mp hw
      simp only [Finset.notMem_empty, false_or] at hw'
      rcases hw' with ⟨x, hx, hwx⟩
      refine Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr hx, ?_⟩
      have hxnode : IsNode S x :=
        ((mem_flinkChain_iff (hV.trieStr_mem (idx.strNode i))).mp (List.mem_filter.mp hx).1).2
      have hcom : IsComTrieNode S (des S x) := des_mem_comTrieNodes hxnode
      rw [dite_eq_left hcom]
      exact hV.comStr_inj ((Classical.choose_spec (hV.comStr_surj (des S x) hcom)).trans hwx.symm)
    calc
      res.marked.card ≤ ((chain.toFinset).image _).card := Finset.card_le_card hsub
      _ ≤ chain.toFinset.card := Finset.card_image_le
      _ ≤ chain.length := List.toFinset_card_le chain
  -- Every child of every visited node `w ∈ res.visited` lies in `res.visited ∪ res.marked`.
  have hclosed : ∀ w ∈ res.visited, ∀ c ∈ idx.comChildren w,
      c ∈ res.visited ∪ res.marked := by
    intro w hw c hc
    obtain ⟨_, x, hx, hxw⟩ := (hspec.1 w).mp hw
    have hwc := ((hV.comChildren_spec w c).mp hc).1
    rw [Finset.mem_union]
    exact Or.inl ((hspec.1 c).mpr ⟨fun _ h => absurd h (Finset.notMem_empty _),
      x, hx, hxw.trans hwc⟩)
  -- Therefore `∑_{w ∈ res.visited} deg(w) ≤ |res.visited|`.
  have hdeg_sum : ∑ w ∈ res.visited, (idx.comChildren w).length ≤ res.visited.card := by
    have hclosed' : ∀ w ∈ res.visited, ∀ c ∈ idx.comChildren w, c ∈ res.visited := by
      intro w hw c hc
      obtain ⟨_, x, hx, hxw⟩ := (hspec.1 w).mp hw
      have hwc := ((hV.comChildren_spec w c).mp hc).1
      exact (hspec.1 c).mpr ⟨fun _ h => absurd h (Finset.notMem_empty _), x, hx, hxw.trans hwc⟩
    exact hV.sum_deg_le_card res.visited res.visited hclosed'
  -- Partition `res.visited` into `B = {w ∈ visited | 2 ≤ deg(w)}` and `A = visited \ B`.
  let B := res.visited.filter fun w => 2 ≤ (idx.comChildren w).length
  let A := res.visited.filter fun w => ¬ 2 ≤ (idx.comChildren w).length
  have hAB : res.visited.card = B.card + A.card := by
    exact (Finset.card_filter_add_card_filter_not (s := res.visited)
      (p := fun w => 2 ≤ (idx.comChildren w).length)).symm
  -- `2 * B.card ≤ ∑_{w ∈ B} deg(w) ≤ ∑_{w ∈ visited} deg(w) ≤ visited.card = B.card + A.card`.
  have h2B : 2 * B.card ≤ res.visited.card := by
    calc
      2 * B.card = ∑ _w ∈ B, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ w ∈ B, (idx.comChildren w).length :=
        Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2
      _ ≤ ∑ w ∈ res.visited, (idx.comChildren w).length :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ res.visited.card := hdeg_sum
  -- Every node in `A` is either the root `0` or an id node (contributing to `res.reported`).
  have hA_card : A.card ≤ res.reported.card + 1 := by
    let A_id := A.filter fun w => (idx.comId w).isSome
    let A_nonid := A.filter fun w => ¬ (idx.comId w).isSome
    have hA_split : A.card = A_id.card + A_nonid.card :=
      (Finset.card_filter_add_card_filter_not _).symm
    -- Every node in `A_nonid` must be the root `0` (a branching node has `≥ 2` children!).
    have hAnonid : A_nonid.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro w₁ hw₁ w₂ hw₂
      have hroot : ∀ w ∈ A_nonid, idx.comStr w = [] := by
        intro w hw
        have hwA := (Finset.mem_filter.mp hw).1
        have hw_nid := (Finset.mem_filter.mp hw).2
        have hw_deg : (idx.comChildren w).length < 2 := by
          have := (Finset.mem_filter.mp hwA).2; omega
        rcases hV.comStr_mem w with h0 | hmem | hbr
        · exact h0
        · exfalso
          obtain ⟨j, hj⟩ := List.mem_iff_getElem.mp hmem
          have hsome : idx.comId w = some ⟨j, hj.1⟩ := (hV.comId_spec w ⟨j, hj.1⟩).mpr hj.2.symm
          simp [hsome] at hw_nid
        · exfalso
          obtain ⟨c₁, c₂, hne, h1, h2⟩ := isTrieBranching_iff.mp hbr
          -- Branching in `Trie(𝒮)` gives two distinct `ComTrie` children!
          have hd1 := des_mem_comTrieNodes h1
          have hd2 := des_mem_comTrieNodes h2
          obtain ⟨d₁, hd₁_eq⟩ := hV.comStr_surj (des S (idx.comStr w ++ [c₁])) hd1
          obtain ⟨d₂, hd₂_eq⟩ := hV.comStr_surj (des S (idx.comStr w ++ [c₂])) hd2
          have hpref1 : idx.comStr w ++ [c₁] <+: idx.comStr d₁ := hd₁_eq.symm ▸ prefix_des h1
          have hpref2 : idx.comStr w ++ [c₂] <+: idx.comStr d₂ := hd₂_eq.symm ▸ prefix_des h2
          have hw_ne_d1 : w ≠ d₁ := fun heq => by
            have := (heq ▸ hpref1).length_le; simp at this
          have hw_ne_d2 : w ≠ d₂ := fun heq => by
            have := (heq ▸ hpref2).length_le; simp at this
          obtain ⟨ch₁, hch1, hch1_d1⟩ := hV.exists_child_prefix
            ((List.prefix_append _ _).trans hpref1) hw_ne_d1
          obtain ⟨ch₂, hch2, hch2_d2⟩ := hV.exists_child_prefix
            ((List.prefix_append _ _).trans hpref2) hw_ne_d2
          have hch_ne : ch₁ ≠ ch₂ := by
            intro heq
            subst heq
            have hlt1 := hV.length_lt_of_mem_comChildren hch1
            have hp1 : idx.comStr w ++ [c₁] <+: idx.comStr ch₁ :=
              List.prefix_of_prefix_length_le hpref1 hch1_d1 (by simp; omega)
            have hp2 : idx.comStr w ++ [c₂] <+: idx.comStr ch₁ :=
              List.prefix_of_prefix_length_le hpref2 hch2_d2 (by simp; omega)
            obtain ⟨t₁, ht₁⟩ := hp1
            obtain ⟨t₂, ht₂⟩ := hp2
            have hget : (idx.comStr w ++ [c₁] ++ t₁)[(idx.comStr w).length]? =
                (idx.comStr w ++ [c₂] ++ t₂)[(idx.comStr w).length]? := by rw [ht₁, ht₂]
            have hce : c₁ = c₂ := by simpa [List.append_assoc] using hget
            exact hne hce
          have h2le : 2 ≤ (idx.comChildren w).toFinset.card := by
            have h1lt : 1 < (idx.comChildren w).toFinset.card :=
              Finset.one_lt_card_iff.mpr
                ⟨ch₁, ch₂, List.mem_toFinset.mpr hch1, List.mem_toFinset.mpr hch2, hch_ne⟩
            omega
          have hlen_eq : (idx.comChildren w).toFinset.card = (idx.comChildren w).length :=
            List.toFinset_card_of_nodup (hV.comChildren_nodup w)
          omega
      exact hV.comStr_inj ((hroot w₁ hw₁).trans (hroot w₂ hw₂).symm)
    -- Every node in `A_id` maps injectively into `res.reported`!
    have hAid : A_id.card ≤ res.reported.card := by
      -- Map each `w ∈ A_id` to its unique `(i, j, len)` in `res.reported`.
      have hex : ∀ w ∈ A_id, ∃ e ∈ res.reported,
          ∃ j : Fin S.length, idx.comId w = some j ∧ e.2.1 = j.val := by
        intro w hw
        have hwA := (Finset.mem_filter.mp hw).1
        have hwsome := (Finset.mem_filter.mp hw).2
        have hw_vis : w ∈ res.visited := (Finset.mem_filter.mp hwA).1
        obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hwsome
        obtain ⟨_, x, hx, hxw⟩ := (hspec.1 w).mp hw_vis
        -- Pick the maximum-length `x ∈ chain` with `des S x <+: comStr w`.
        let Cw := chain.toFinset.filter fun y => des S y <+: idx.comStr w
        have hCw_ne : Cw.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx, hxw⟩⟩
        obtain ⟨xm, hxm, hmax⟩ := Finset.exists_max_image Cw List.length hCw_ne
        have hxm_p := Finset.mem_filter.mp hxm
        refine ⟨(i.val, j.val, xm.length), (hspec.2.2.1 _).mpr ⟨w, j, hj,
          fun _ h => absurd h (Finset.notMem_empty _), xm, List.mem_toFinset.mp hxm_p.1, hxm_p.2,
          fun y hy hyw => hmax y (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hy, hyw⟩),
          rfl⟩, j, hj, rfl⟩
      classical
      let f : Fin idx.numComNodes → ℕ × ℕ × ℕ := fun w =>
        if h : w ∈ A_id then Classical.choose (hex w h) else (0, 0, 0)
      have hf_mem : ∀ w ∈ A_id, f w ∈ res.reported := fun w hw => by
        simp only [f, dite_eq_left hw]
        exact (Classical.choose_spec (hex w hw)).1
      have hf_inj : Set.InjOn f A_id := by
        intro w₁ hw₁ w₂ hw₂ hfeq
        have hw1 : w₁ ∈ A_id := hw₁
        have hw2 : w₂ ∈ A_id := hw₂
        have hfeq' : Classical.choose (hex w₁ hw1) = Classical.choose (hex w₂ hw2) := by
          simpa only [f, dite_eq_left hw1, dite_eq_left hw2] using hfeq
        obtain ⟨_, j₁, hj₁, he1⟩ := Classical.choose_spec (hex w₁ hw1)
        obtain ⟨_, j₂, hj₂, he2⟩ := Classical.choose_spec (hex w₂ hw2)
        have hjval : j₁.val = j₂.val := by rw [← he1, hfeq', he2]
        have hjeq : j₁ = j₂ := Fin.ext hjval
        subst hjeq
        exact hV.comStr_inj
          (((hV.comId_spec w₁ j₁).mp hj₁).trans ((hV.comId_spec w₂ j₁).mp hj₂).symm)
      calc
        A_id.card = (A_id.image f).card := (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ res.reported.card := Finset.card_le_card fun e he => by
          rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
          exact hf_mem w hw
    omega
  -- Combine all pieces: `B.card ≤ A.card`, so `visited.card ≤ 2 * A.card ≤ 2 * reported.card + 2`!
  have hsum_cost : ∑ w ∈ res.visited, (1 + (idx.comChildren w).length) ≤ 2 * res.visited.card := by
    have hsplit : ∑ w ∈ res.visited, (1 + (idx.comChildren w).length) =
        res.visited.card + ∑ w ∈ res.visited, (idx.comChildren w).length := by
      simp [Finset.sum_add_distrib]
    omega
  have hcost := hspec.2.2.2
  omega

/-- **Correctness of Algorithm 1 for all pairs** (Theorem 4 when `ℓ = 0`, Corollary 1 for any
`ℓ ≥ 0`, `main.tex:663–723`):
`staticAPSPAlgorithm idx ℓ` computes the exact set `staticAPSPLengthBounded S ℓ`
(and `staticAPSP S` when `ℓ = 0`), reusing the exact same `StaticAPSPIndex` for every `ℓ`. -/
theorem staticAPSPAlgorithm_output_eq {S : List (List α)} {idx : StaticAPSPIndex α S}
    (hV : idx.Valid) (ℓ : ℕ) :
    (staticAPSPAlgorithm idx ℓ).1 = staticAPSPLengthBounded S ℓ := by
  ext e
  have hfold : ∀ (L : List (SingleStringResult idx.numComNodes)),
      e ∈ L.foldr (fun r acc => r.reported ∪ acc) ∅ ↔ ∃ r ∈ L, e ∈ r.reported := by
    intro L
    induction L with
    | nil => simp
    | cons r L ih => simp [Finset.mem_union, ih]
  rw [staticAPSPAlgorithm]
  dsimp only
  rw [hfold]
  simp only [List.mem_map, List.mem_finRange, true_and, exists_exists_eq_and]
  constructor
  · rintro ⟨i, hi⟩
    rw [algorithm1ForString_reported_eq hV i ℓ, Finset.mem_filter, Finset.mem_image] at hi
    rcases hi with ⟨⟨j, hj, rfl⟩, hℓ⟩
    exact mem_staticAPSPLengthBounded_iff.mpr ⟨i.isLt, Finset.mem_range.mp hj, rfl, hℓ⟩
  · intro he
    rcases e with ⟨i, j, len⟩
    obtain ⟨hi, hj, rfl, hℓ⟩ := mem_staticAPSPLengthBounded_iff.mp he
    refine ⟨⟨i, hi⟩, ?_⟩
    rw [algorithm1ForString_reported_eq hV ⟨i, hi⟩ ℓ, Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨j, Finset.mem_range.mpr hj, rfl⟩, hℓ⟩

/-- Unbounded specialization (`ℓ = 0`): `(staticAPSPAlgorithm idx 0).1 = staticAPSP S`. -/
theorem staticAPSPAlgorithm_zero_output_eq {S : List (List α)} {idx : StaticAPSPIndex α S}
    (hV : idx.Valid) :
    (staticAPSPAlgorithm idx 0).1 = staticAPSP S := by
  rw [staticAPSPAlgorithm_output_eq hV 0, staticAPSPLengthBounded_zero]

/-- **Sharp output-sensitive query-phase time bound (Corollary 1, `main.tex:705–723`)**:
For any valid `StaticAPSPIndex` on non-empty strings `S` and any threshold `ℓ ≥ 0`,
the query phase of Algorithm 1 runs in exact cost
`≤ 4 * |ℒ_𝒮^{≥ ℓ}| + 15 * ‖𝒮‖`. -/
theorem staticAPSPAlgorithm_cost_le {S : List (List α)} {idx : StaticAPSPIndex α S}
    (hV : idx.Valid) (hne : ∀ s ∈ S, s ≠ []) (ℓ : ℕ) :
    (staticAPSPAlgorithm idx ℓ).2 ≤ 4 * (staticAPSPLengthBounded S ℓ).card + 15 * totalLen S := by
  unfold staticAPSPAlgorithm
  dsimp only
  rw [List.map_map]
  simp only [Function.comp_def]
  have hsum_fin : (List.map (fun i : Fin S.length => (algorithm1ForString idx i ℓ).cost)
      (List.finRange S.length)).sum =
      ∑ i : Fin S.length, (algorithm1ForString idx i ℓ).cost := by
    rw [← Fin.sum_univ_def]
  rw [hsum_fin]
  have hstep : ∑ i : Fin S.length, (algorithm1ForString idx i ℓ).cost ≤
      ∑ i : Fin S.length,
        (4 * (algorithm1ForString idx i ℓ).reported.card + 5 * S[i].length + 10) :=
    Finset.sum_le_sum fun i _ => algorithm1ForString_cost_le hV i ℓ
  -- The per-string reported sets are pairwise disjoint (distinct first coordinates `i`),
  -- and their union is `staticAPSPLengthBounded S ℓ`.
  have hdisj : ((Finset.univ : Finset (Fin S.length)) : Set (Fin S.length)).PairwiseDisjoint
      fun i => (algorithm1ForString idx i ℓ).reported := by
    intro i₁ _ i₂ _ hne_i
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e he1 he2
    dsimp only at he1 he2
    rw [algorithm1ForString_reported_eq hV i₁ ℓ, Finset.mem_filter, Finset.mem_image] at he1
    rw [algorithm1ForString_reported_eq hV i₂ ℓ, Finset.mem_filter, Finset.mem_image] at he2
    rcases he1.1 with ⟨_, _, rfl⟩
    rcases he2.1 with ⟨_, _, heq⟩
    exact hne_i (Fin.ext (Prod.mk.inj heq).1.symm)
  have hunion : (Finset.univ : Finset (Fin S.length)).biUnion
      (fun i => (algorithm1ForString idx i ℓ).reported) = staticAPSPLengthBounded S ℓ := by
    ext ⟨a, b, len⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_staticAPSPLengthBounded_iff]
    constructor
    · rintro ⟨i, hi⟩
      rw [algorithm1ForString_reported_eq hV i ℓ, Finset.mem_filter, Finset.mem_image] at hi
      rcases hi with ⟨⟨j, hj, heq⟩, hℓ⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      exact ⟨i.isLt, Finset.mem_range.mp hj, rfl, hℓ⟩
    · rintro ⟨ha, hb, rfl, hℓ⟩
      refine ⟨⟨a, ha⟩, ?_⟩
      rw [algorithm1ForString_reported_eq hV ⟨a, ha⟩ ℓ, Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨b, Finset.mem_range.mpr hb, rfl⟩, hℓ⟩
  have hrep_sum : ∑ i : Fin S.length, (algorithm1ForString idx i ℓ).reported.card =
      (staticAPSPLengthBounded S ℓ).card := by
    rw [← Finset.card_biUnion hdisj, hunion]
  have hlen_sum : ∑ i : Fin S.length, S[i].length = totalLen S :=
    sum_fin_length_eq_totalLen S
  have hk_le := length_le_totalLen_of_nonempty hne
  have hexpand : ∑ i : Fin S.length,
      (4 * (algorithm1ForString idx i ℓ).reported.card + 5 * S[i].length + 10) =
      4 * (∑ i : Fin S.length, (algorithm1ForString idx i ℓ).reported.card) +
      5 * (∑ i : Fin S.length, S[i].length) + 10 * S.length := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, Nat.mul_comm S.length 10]
  rw [hexpand, hrep_sum, hlen_sum] at hstep
  omega

/-- **Unbounded query-phase time bound (Theorem 4, `main.tex:663–671`)**:
When `ℓ = 0`, the query phase runs in exact cost `≤ 4 * k^2 + 15 * ‖𝒮‖`. -/
theorem staticAPSPAlgorithm_zero_cost_le {S : List (List α)} {idx : StaticAPSPIndex α S}
    (hV : idx.Valid) (hne : ∀ s ∈ S, s ≠ []) :
    (staticAPSPAlgorithm idx 0).2 ≤ 4 * (S.length * S.length) + 15 * totalLen S := by
  have h := staticAPSPAlgorithm_cost_le hV hne 0
  rwa [staticAPSPLengthBounded_zero, card_staticAPSP] at h

end Algorithm1

/-! ## Formalization Note Witness: Corollary 1 Loop Termination Check (`main.tex:718–719`) -/

section FormalizationNoteWitness

/-- Exact simulation of the literal Step (3)/(4) modification written in `main.tex:718–719`,
which executes Step (2) *before* checking `|str(v)| ≤ ℓ` and continues to Step (2) whenever
`|str(v)| > ℓ`. -/
def literalCoro1Chain (S : List (List ℕ)) (ℓ : ℕ) (v : List ℕ) : List (List ℕ) :=
  if _h : v.length ≤ ℓ then
    [v]
  else
    v :: literalCoro1Chain S ℓ (failure S v)
termination_by v.length
decreasing_by
  have hne : v ≠ [] := by intro h0; subst h0; simp at _h
  exact length_failure_lt S hne

/-- Counterexample showing that the literal post-step check `|str(v)| ≤ ℓ` in `main.tex:718–719`
executes Step (2) on a node strictly shorter than `ℓ` (here `S = [[0,1,2], [2,3]]`, `ℓ = 2`,
starting at `v = [0,1,2]` of length `3 > 2`, taking `flink([0,1,2]) = [2]` of length `1 < 2`,
and spuriously reporting `lspo(0, 1) = 1 < 2`). Checking `|str(v)| < ℓ` *before* Step (2), as in
`algorithm1Loop`, cleanly repairs this boundary condition while preserving Corollary 1. -/
theorem post_step_length_check_counterexample :
    let S : List (List ℕ) := [[0, 1, 2], [2, 3]]
    let ℓ := 2
    ∃ w ∈ literalCoro1Chain S ℓ [0, 1, 2], w.length < ℓ ∧ w <+: [2, 3] := by
  refine ⟨[2], ?_, by decide, by decide⟩
  have hfail : failure [[0, 1, 2], [2, 3]] [0, 1, 2] = [2] := by
    symm
    refine (eq_failure_iff (P := [[0, 1, 2], [2, 3]]) (by decide)).mpr
      ⟨by decide, by decide, Or.inr ⟨[2, 3], by simp, by decide⟩, ?_⟩
    intro x hxsuf hxlt hxnode
    have hcases : x = [] ∨ x = [2] ∨ x = [1, 2] := by
      rcases x with _ | ⟨a, _ | ⟨b, _ | ⟨c, xs⟩⟩⟩
      · exact Or.inl rfl
      · rcases hxsuf with ⟨t, ht⟩
        have hlen : t.length = 2 := by
          have := congrArg List.length ht; simp at this; omega
        rcases t with _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, ts⟩⟩⟩
        · simp at hlen
        · simp at hlen
        · have h' : [t1, t2, a] = [0, 1, 2] := ht
          have ha : a = 2 := by injection h' with _ h2; injection h2 with _ h3; injection h3
          exact Or.inr (Or.inl (by rw [ha]))
        · simp at hlen
      · rcases hxsuf with ⟨t, ht⟩
        have hlen : t.length = 1 := by
          have := congrArg List.length ht; simp at this; omega
        rcases t with _ | ⟨t1, _ | ⟨t2, ts⟩⟩
        · simp at hlen
        · have h' : [t1, a, b] = [0, 1, 2] := ht
          have ha : a = 1 := by injection h' with _ h2; injection h2
          have hb : b = 2 := by injection h' with _ h2; injection h2 with _ h3; injection h3
          exact Or.inr (Or.inr (by rw [ha, hb]))
        · simp at hlen
      · simp at hxlt; omega
    rcases hcases with rfl | rfl | rfl
    · simp
    · simp
    · exfalso
      rcases hxnode with hnil | ⟨p, hp, hpref⟩
      · simp at hnil
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> exact absurd hpref (by decide)
  rw [literalCoro1Chain]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, show ¬ (3 ≤ 2) by omega,
    ↓reduceDIte, hfail]
  rw [literalCoro1Chain]
  simp

end FormalizationNoteWitness

end Papers.arxiv_2407_17814
