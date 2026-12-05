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

public import CslibFrontier.DataStructure.StateTransition.Amortized
public import Papers.arxiv_2407_17814.DAWGUpdate
public import Papers.arxiv_2407_17814.DynamicComTrieInsert
public import Papers.arxiv_2407_17814.DynamicComTrieQuery
import Mathlib.Data.List.TakeDrop

/-!
# Insert-Only Dynamic APSP Algorithm via DAWG + Compacted Trie (Section 5)

Formalization of Section 5 of Masaru Kikuchi and Shunsuke Inenaga,
*All-Pairs Suffix-Prefix on Fully Dynamic Set of Strings* (`arXiv:2407.17814`,
`main.tex`, lines 725–850).

Given a dynamic set of strings `𝒮_{i-1} = {S_1, …, S_{i-1}}` over an ordered alphabet `Σ` of
size `σ`, inserting a new non-empty string `S_i` updates:
1. `DAWG(𝒮_{i-1})` to `DAWG(𝒮_i)` via Blumer et al.'s (1987) online algorithm (`DAWGUpdate.lean`)
   in amortized `O(|S_i| (log σ + 1))` time with `O(n_i)` space;
2. `ComTrie(𝒮_{i-1})` to `ComTrie(𝒮_i)` (`DynamicComTrieInsert.lean`) in worst-case
   `O(|S_i| (log σ + 1))` time with `O(n_i)` space;
3. the trie membership indicator `inTrie` and compacted-trie pointer `des` along the path spelling
   `S_i` in `O(|S_i| (log σ + 1))` time (`main.tex:803–821`);
4. the suffix-link chain from `endPos(S_i)` (simulating `FLTree` without NMA, Remark
   `main.tex:830–836`) and DFS reporting over `ComTrie(𝒮_i)` (`DynamicComTrieQuery.lean`) in
   output-sensitive `O(|S_i| + |ℱ_i^{≥ ℓ}|) ⊆ O(|S_i| + i)` time.

Running a forward instance on `𝒮_i` and a reversed instance on `𝒮_i^R` implements
`dynamicAPSPSpec α ℓ` as a `Cslib.DataStructure.StateTransitionImpl` with an explicit
`Cslib.DataStructure.Amortized` certificate.

## Main definitions

* `DynamicForwardState`: concrete `DAWG + ComTrie + inTrie + des` data structure
  (`main.tex:787–821`).
* `DynamicForwardState.insertAndQuery`: executable insert-and-report algorithm for `ℱ_i^{≥ ℓ}`.
* `DynamicAPSPState`: paired forward/reversed state for insert-only dynamic APSP.
* `dynamicAPSPImpl`: `Cslib.DataStructure.StateTransitionImpl (dynamicAPSPSpec α ℓ)`.

## Main results

* `lem_forward`: Lemma 1 (`lem:forward`, `main.tex:824–828`) — `O(n_i)` space, exact `ℱ_i^{≥ ℓ}`,
  and amortized `O(|S_i| (log σ + 1) + |ℱ_i^{≥ ℓ}|) ⊆ O(|S_i| (log σ + 1) + i)` time.
* `coro_reverse`: Corollary in Section 5.2 (`main.tex:846–850`) — reversed structure computing
  `ℬ_i^{≥ ℓ}` in `O(n_i)` space and amortized `O(|S_i| (log σ + 1) + i)` time.
* `theo_dynamic`: Theorem 5 (`theo:dynamic`, `main.tex:733–740`) — full `StateTransitionImpl` +
  `Amortized` certificate for insert-only dynamic APSP (`ℓ = 0`) in `O(n_i)` space and amortized
  `O(|S_i| (log σ + 1) + i)` time.
* `coro_dynamic_length`: Corollary 2 (`coro:dynamic_length`, `main.tex:742–749`) — length-bounded
  `ℓ > 0` insert-only dynamic APSP in `O(n_i)` space and amortized `O(|S_i| (log σ + 1) + i)` time.
-/

public section

namespace Papers.arxiv_2407_17814

open Cslib.Algorithms.Lean.AhoCorasick Cslib.DataStructure

section ForwardState

variable {α : Type} [LinearOrder α]

/-- Concrete forward dynamic APSP data structure (`main.tex:787–821`): combines `ConcreteDAWG`,
`DynamicComTrie`, the `Trie(𝒮)` membership bitvector `inTrie`, and the `des` pointer table. -/
structure DynamicForwardState (α : Type) where
  /-- Online multi-string DAWG `DAWG(𝒮)`. -/
  dawg : ConcreteDAWG α
  /-- Dynamic compacted trie `ComTrie(𝒮)`. -/
  comTrie : DynamicComTrie α
  /-- Indicator: `inTrie v = true` iff DAWG vertex `v` belongs to `Trie(𝒮)`. -/
  inTrie : ℕ → Bool
  /-- Pointer `des(v)` from each `Trie(𝒮)` DAWG vertex `v` to a node of `ComTrie(𝒮)`. -/
  des : ℕ → ℕ
  /-- Number of strings currently stored `|𝒮|`. -/
  strCount : ℕ

/-- Initial empty forward state for `𝒮 = ∅`. -/
@[expose] def DynamicForwardState.init : DynamicForwardState α where
  dawg := ConcreteDAWG.init
  comTrie := DynamicComTrie.init
  inTrie := fun v => v == 0
  des := fun _ => 0
  strCount := 0

/-- Total working space of `DynamicForwardState`: `DAWG` space + `ComTrie` space + `2 |V(DAWG)|`
words for `inTrie` and `des`. -/
@[expose] def DynamicForwardState.space (st : DynamicForwardState α) : ℕ :=
  st.dawg.space + st.comTrie.space + 2 * st.dawg.numNodes

/-- Representation invariant witnessing that `st : DynamicForwardState α` faithfully stores `S`
with DAWG vertex map `φ : ℕ → Finset (ℕ × ℕ)`. -/
structure DynamicForwardState.ValidWith (S : List (List α)) (st : DynamicForwardState α)
    (φ : ℕ → Finset (ℕ × ℕ)) : Prop where
  /-- DAWG validity invariant. -/
  hDAWG : st.dawg.ValidWith S φ
  /-- Compacted trie validity invariant. -/
  hCT : st.comTrie.Valid S
  /-- String counter matches `|S|`. -/
  hCount : st.strCount = S.length
  /-- `inTrie v = true` iff `Long(φ v)` is a node of `Trie(S)`. -/
  hInTrie : ∀ v < st.dawg.numNodes, st.inTrie v = true ↔ IsNode S (dawgLongOf S (φ v))
  /-- Unallocated DAWG vertex ids have `inTrie v = false`. -/
  hInTrie_out : ∀ v, st.dawg.numNodes ≤ v → st.inTrie v = false
  /-- For every `Trie(S)` DAWG vertex `v`, `des v` points to `des S (Long(φ v))` in `ComTrie(S)`.
  -/
  hDes : ∀ v < st.dawg.numNodes, st.inTrie v = true →
    st.des v < st.comTrie.numNodes ∧
    st.comTrie.nodeStr (st.des v) = Papers.arxiv_2407_17814.des S (dawgLongOf S (φ v))

/-- Existential validity predicate for `DynamicForwardState α` against `S`. -/
@[expose] def DynamicForwardState.Valid (S : List (List α)) (st : DynamicForwardState α) : Prop :=
  ∃ φ, st.ValidWith S φ

/-- Helper: every trie node `x` of a non-empty set `S` is a substring with `Long([x]_S) = x`. -/
private theorem dawgLongOf_endPos_of_isNode {S : List (List α)} (hS : S ≠ []) {x : List α}
    (hx : IsNode S x) : IsSubstr S x ∧ dawgLongOf S (endPos S x) = x := by
  rcases hx with rfl | ⟨s, hs, hp⟩
  · exact ⟨isSubstr_nil S, by rw [dawgLongOf_endPos (isSubstr_nil S), dawgLong_nil hS]⟩
  · have hsub : IsSubstr S x := isSubstr_of_infix hs hp.isInfix
    exact ⟨hsub, by rw [dawgLongOf_endPos hsub]; exact (obs_LPT hS hs hp).symm⟩

/-- `DynamicForwardState.init` is valid for the empty string list `[]`. -/
theorem DynamicForwardState.init_valid :
    (DynamicForwardState.init : DynamicForwardState α).Valid [] := by
  have hlong : dawgLongOf ([] : List (List α)) ∅ = [] := by
    have hlen := (ConcreteDAWG.ValidWith.init (α := α)).len_eq 0 (by simp)
    simp only [ConcreteDAWG.init_len] at hlen
    exact List.eq_nil_of_length_eq_zero hlen.symm
  refine ⟨fun _ => ∅, {
    hDAWG := ConcreteDAWG.ValidWith.init
    hCT := DynamicComTrie.Valid.init
    hCount := rfl
    hInTrie := fun v hv => by
      have hv0 : v = 0 := by
        simp only [DynamicForwardState.init, ConcreteDAWG.init_numNodes] at hv; omega
      subst hv0
      simp [DynamicForwardState.init, hlong, isNode_nil]
    hInTrie_out := fun v hv => by
      simp only [DynamicForwardState.init, ConcreteDAWG.init_numNodes] at hv ⊢
      have hne : v ≠ 0 := by omega
      simp [hne]
    hDes := fun v hv _ => by
      have hv0 : v = 0 := by
        simp only [DynamicForwardState.init, ConcreteDAWG.init_numNodes] at hv; omega
      subst hv0
      simp [DynamicForwardState.init, hlong]
  }⟩

/-- General `O(‖S‖ + |S|)` space bound for `DynamicForwardState`. -/
theorem DynamicForwardState.Valid.space_le_general {S : List (List α)}
    {st : DynamicForwardState α} (hV : st.Valid S) :
    st.space ≤ 17 * totalLen S + 12 * S.length + 11 := by
  rcases hV with ⟨φ, hφ⟩
  have h1 : st.dawg.space ≤ 12 * totalLen S + 3 := hφ.hDAWG.space_le
  have h2 : st.comTrie.space ≤ 12 * S.length + totalLen S + 6 := hφ.hCT.space_le
  have h3 : st.dawg.numNodes ≤ 2 * totalLen S + 1 := by
    rw [hφ.hDAWG.numNodes_eq]; exact card_dawgNodes_le
  unfold DynamicForwardState.space
  omega

/-- `O(‖S‖)` space bound (`≤ 29 * totalLen S + 11`) when all strings in `S` are non-empty. -/
theorem DynamicForwardState.Valid.space_le {S : List (List α)}
    {st : DynamicForwardState α} (hV : st.Valid S) (hne : ∀ s ∈ S, s ≠ []) :
    st.space ≤ 29 * totalLen S + 11 := by
  have hlen : ∀ T : List (List α), (∀ s ∈ T, s ≠ []) → T.length ≤ totalLen T := by
    intro T
    induction T with
    | nil => intro _; simp [totalLen_nil]
    | cons s rest ih =>
      intro hT
      simp only [List.length_cons, totalLen_cons]
      have hs : 1 ≤ s.length := List.length_pos_iff.mpr (hT s List.mem_cons_self)
      have hr := ih fun t ht => hT t (List.mem_cons_of_mem s ht)
      omega
  have hSlen := hlen S hne
  have hg := hV.space_le_general
  omega

section Operations

variable [Fintype α]

/-- Trace a character list `rest` from DAWG vertex `u`, pushing each visited vertex to `acc` and
accounting for exact B-tree lookup costs (`main.tex:805–806`). -/
@[expose] def tracePathAux (d : ConcreteDAWG α) :
    ℕ → List α → Array ℕ → ℕ → Array ℕ × ℕ
  | _, [], acc, cost => (acc, cost)
  | u, a :: rest, acc, cost =>
    let qCost := (BTree.lookupQ a (d.trans u)).countQueries BTree.orderOracle
    match BTree.lookup a (d.trans u) with
    | some v => tracePathAux d v rest (acc.push v) (cost + qCost + 1)
    | none => (acc, cost + qCost + 1)

/-- Trace the path spelling `s` from root `0` on `d`, returning the `(|s| + 1)`-element vertex
array `path` and exact B-tree comparison cost. -/
@[expose] def tracePath (d : ConcreteDAWG α) (s : List α) : Array ℕ × ℕ :=
  tracePathAux d 0 s #[0] 1

/-- Mark `inTrie[path[j]] := true` for all `j < k` in `k + 1` steps. -/
@[expose] def markPathInTrie (path : Array ℕ) (inTrie : ℕ → Bool) :
    ℕ → (ℕ → Bool) × ℕ
  | 0 => (inTrie, 1)
  | k + 1 =>
    let (f, c) := markPathInTrie path inTrie k
    match path[k]? with
    | some v => (fun x => if x = v then true else f x, c + 1)
    | none => (f, c + 1)

/-- Set `des[path[idx + j]] := target` for `0 ≤ j < count` in `count + 1` steps. -/
@[expose] def updateDesRangeAux (path : Array ℕ) (target : ℕ) (des : ℕ → ℕ) :
    ℕ → ℕ → (ℕ → ℕ) × ℕ
  | _, 0 => (des, 1)
  | idx, count + 1 =>
    let (f, c) := updateDesRangeAux path target des (idx + 1) count
    match path[idx]? with
    | some v => (fun x => if x = v then target else f x, c + 1)
    | none => (f, c + 1)

/-- Apply an optional `(lo, hi, target)` range update (`lo < k ≤ hi`) to `des`. -/
@[expose] def applyDesRange (path : Array ℕ) (range : Option (ℕ × ℕ × ℕ)) (des : ℕ → ℕ) :
    (ℕ → ℕ) × ℕ :=
  match range with
  | none => (des, 1)
  | some (lo, hi, target) => updateDesRangeAux path target des (lo + 1) (hi - lo)

/-- Walk suffix links from `curOpt` while `d.len v ≥ ℓ`, collecting `(d.len v, des v)` for every
visited DAWG vertex with `inTrie v = true` (`main.tex:795–802`). -/
@[expose] def collectSlinkChainAux (d : ConcreteDAWG α) (inTrie : ℕ → Bool) (des : ℕ → ℕ)
    (ℓ : ℕ) : ℕ → Option ℕ → List (ℕ × ℕ) × ℕ
  | 0, _ => ([], 1)
  | _ + 1, none => ([], 1)
  | fuel + 1, some v =>
    if d.len v < ℓ then ([], 1)
    else
      let (rest, c) := collectSlinkChainAux d inTrie des ℓ fuel (d.slink v)
      if inTrie v then ((d.len v, des v) :: rest, c + 1) else (rest, c + 1)

/-- Collect the decreasing-length `ComTrie` query chain for the newly inserted string ending at
DAWG vertex `endNode`, filtered to length `≥ ℓ`. -/
@[expose] def collectSlinkChain (st : DynamicForwardState α) (ℓ endNode : ℕ) :
    List (ℕ × ℕ) × ℕ :=
  collectSlinkChainAux st.dawg st.inTrie st.des ℓ (st.dawg.len endNode + 1) (some endNode)

/-- **Forward insert-and-query algorithm (`main.tex:787–828`)**:
inserts new string `s` (sequential id `st.strCount`) into `DAWG` and `ComTrie`, updates `inTrie`
and `des` along the traced path of `s`, walks `slink` to simulate `FLTree` down to length `ℓ`, and
reports `ℱ_i^{≥ ℓ}` via `DynamicComTrie.queryFromChain`. Returns `(st', reported, totalCost)`. -/
@[expose] def DynamicForwardState.insertAndQuery (st : DynamicForwardState α) (ℓ : ℕ)
    (s : List α) : DynamicForwardState α × Finset (ℕ × ℕ × ℕ) × ℕ :=
  let (d', endNode, dCost) := st.dawg.insertString s
  let (path, tCost) := tracePath d' s
  let res := st.comTrie.insertString st.strCount s
  let (inTrie', mCost) := markPathInTrie path st.inTrie path.size
  let (des1, uCost1) := applyDesRange path res.splitRange st.des
  let (des2, uCost2) := applyDesRange path res.newRange des1
  let st' : DynamicForwardState α := {
    dawg := d'
    comTrie := res.ct
    inTrie := inTrie'
    des := des2
    strCount := st.strCount + 1
  }
  let (chain, cCost) := collectSlinkChain st' ℓ endNode
  let (reported, qCost) := st'.comTrie.queryFromChain st.strCount chain
  (st', reported, dCost + tCost + res.cost + mCost + uCost1 + uCost2 + cCost + qCost + 1)

/-! ### Correctness and Complexity Proofs for Forward Helpers -/

private theorem tracePathAux_spec {S : List (List α)} {d : ConcreteDAWG α}
    {φ : ℕ → Finset (ℕ × ℕ)} (hS : S ≠ []) (hV : d.ValidWith S φ) {s : List α} (hs : s ∈ S) :
    ∀ (rest p : List α) (u : ℕ) (acc : Array ℕ) (cost0 : ℕ),
      p ++ rest = s →
      u < d.numNodes →
      φ u = endPos S p →
      acc.size = p.length + 1 →
      (∀ k (hk : k < acc.size),
        acc[k] < d.numNodes ∧ φ acc[k] = endPos S (s.take k) ∧
        dawgLongOf S (φ acc[k]) = s.take k) →
      let (path, cost) := tracePathAux d u rest acc cost0
      let L := Nat.log 2 (Fintype.card α) + 1
      path.size = s.length + 1 ∧
      (∀ k (hk : k < path.size),
        path[k] < d.numNodes ∧ φ path[k] = endPos S (s.take k) ∧
        dawgLongOf S (φ path[k]) = s.take k) ∧
      cost ≤ cost0 + rest.length * (4 * L + 1) := by
  intro rest
  induction rest with
  | nil =>
    intro p u acc cost0 hps _ _ hsz hacc
    have hp : p = s := by simpa using hps
    subst hp
    simp only [tracePathAux, List.length_nil, Nat.zero_mul, Nat.add_zero]
    exact ⟨hsz, hacc, le_rfl⟩
  | cons a rest ih =>
    intro p u acc cost0 hps hu hφu hsz hacc
    set L := Nat.log 2 (Fintype.card α) + 1
    have hpa_pref : p ++ [a] <+: s := ⟨rest, by simpa [List.append_assoc] using hps⟩
    have hp_pref : p <+: s := (List.prefix_append p [a]).trans hpa_pref
    have hp_sub : IsSubstr S p := isSubstr_of_infix hs hp_pref.isInfix
    have hpa_sub : IsSubstr S (p ++ [a]) := isSubstr_of_infix hs hpa_pref.isInfix
    have hedge : (endPos S p, a, endPos S (p ++ [a])) ∈ dawgEdges S :=
      mem_dawgEdges_iff.mpr ⟨p, hp_sub, hpa_sub, rfl, rfl⟩
    obtain ⟨v, hv, hφv⟩ := hV.φ_surj (endPos S (p ++ [a]))
      (mem_dawgNodes_iff.mpr ⟨p ++ [a], hpa_sub, rfl⟩)
    have hlk : BTree.lookup a (d.trans u) = some v :=
      (hV.trans_spec u hu a v).mpr ⟨hv, by rwa [hφu, hφv]⟩
    have hqCost : (BTree.lookupQ a (d.trans u)).countQueries BTree.orderOracle ≤ 4 * L :=
      btree_lookupQ_cost_le (hV.trans_wf u hu) a
    have htake_pa : s.take (p.length + 1) = p ++ [a] := by
      rw [← hps]
      have : (p ++ a :: rest).take (p.length + 1) = (p ++ [a] ++ rest).take (p ++ [a]).length := by
        simp [List.append_assoc]
      rw [this, List.take_left]
    have hacc' : ∀ k (hk : k < (acc.push v).size),
        (acc.push v)[k] < d.numNodes ∧ φ (acc.push v)[k] = endPos S (s.take k) ∧
        dawgLongOf S (φ (acc.push v)[k]) = s.take k := by
      intro k hk
      simp only [Array.size_push] at hk
      by_cases hlt : k < acc.size
      · rw [Array.getElem_push_lt hlt]; exact hacc k hlt
      · have hkeq : k = acc.size := by omega
        subst hkeq
        rw [Array.getElem_push_eq, hsz, htake_pa, hφv]
        exact ⟨hv, rfl, (dawgLongOf_endPos_of_isNode hS (Or.inr ⟨s, hs, hpa_pref⟩)).2⟩
    have hrec := ih (p ++ [a]) v (acc.push v)
      (cost0 + (BTree.lookupQ a (d.trans u)).countQueries BTree.orderOracle + 1)
      (by simpa [List.append_assoc] using hps) hv hφv (by simp [hsz]) hacc'
    simp only [tracePathAux, hlk]
    dsimp only at hrec ⊢
    obtain ⟨h1, h2, h3⟩ := hrec
    refine ⟨h1, h2, ?_⟩
    simp only [List.length_cons]
    have hmul : (rest.length + 1) * (4 * L + 1) = rest.length * (4 * L + 1) + (4 * L + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem tracePath_spec {S : List (List α)} {d : ConcreteDAWG α}
    {φ : ℕ → Finset (ℕ × ℕ)} (hS : S ≠ []) (hV : d.ValidWith S φ) {s : List α} (hs : s ∈ S) :
    let (path, cost) := tracePath d s
    let L := Nat.log 2 (Fintype.card α) + 1
    path.size = s.length + 1 ∧
    (∀ k (hk : k < path.size),
      path[k] < d.numNodes ∧ φ path[k] = endPos S (s.take k) ∧
      dawgLongOf S (φ path[k]) = s.take k) ∧
    cost ≤ s.length * (4 * L + 1) + 1 := by
  have h0 : ∀ k (hk : k < (#[0] : Array ℕ).size),
      (#[0] : Array ℕ)[k] < d.numNodes ∧ φ (#[0] : Array ℕ)[k] = endPos S (s.take k) ∧
      dawgLongOf S (φ (#[0] : Array ℕ)[k]) = s.take k := by
    intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simp only [Array.getElem_singleton, List.take_zero]
    exact ⟨hV.numNodes_pos, hV.root_eq,
      by rw [hV.root_eq]; exact (dawgLongOf_endPos_of_isNode hS (isNode_nil S)).2⟩
  have h := tracePathAux_spec hS hV hs s [] 0 #[0] 1 rfl hV.numNodes_pos hV.root_eq rfl h0
  unfold tracePath
  rcases hcall : tracePathAux d 0 s #[0] 1 with ⟨path, cost⟩
  rw [hcall] at h
  dsimp only at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, h2, by omega⟩

omit [LinearOrder α] [Fintype α] in
private theorem markPathInTrie_spec (path : Array ℕ) (inTrie : ℕ → Bool) :
    ∀ k (hk : k ≤ path.size),
      let (f, cost) := markPathInTrie path inTrie k
      (∀ x, f x = true ↔ inTrie x = true ∨ ∃ j, ∃ hj : j < k, path[j]'(by omega) = x) ∧
      cost = k + 1 := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [markPathInTrie]
  | succ k ih =>
    intro hk
    have hrec := ih (by omega)
    simp only [markPathInTrie, Array.getElem?_eq_getElem (by omega : k < path.size)]
    rcases hcall : markPathInTrie path inTrie k with ⟨f, c⟩
    rw [hcall] at hrec
    dsimp only at hrec ⊢
    obtain ⟨hf, hc⟩ := hrec
    refine ⟨fun x => ?_, by omega⟩
    by_cases hx : x = path[k]
    · subst hx
      simp only [↓reduceIte, true_iff]
      exact Or.inr ⟨k, Nat.lt_succ_self k, rfl⟩
    · simp only [hx, ↓reduceIte, hf x]
      constructor
      · rintro (h | ⟨j, hj, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨j, by omega, rfl⟩
      · rintro (h | ⟨j, hj, hjeq⟩)
        · exact Or.inl h
        · by_cases hjk : j < k
          · exact Or.inr ⟨j, hjk, hjeq⟩
          · have hj' : j = k := by omega
            subst hj'; exact absurd hjeq.symm hx

omit [LinearOrder α] [Fintype α] in
private theorem updateDesRangeAux_spec (path : Array ℕ) (target : ℕ) (des : ℕ → ℕ) :
    ∀ (count idx : ℕ) (hle : idx + count ≤ path.size),
      let (f, cost) := updateDesRangeAux path target des idx count
      (∀ x, (∃ j, ∃ hj : idx ≤ j ∧ j < idx + count, path[j]'(by omega) = x) → f x = target) ∧
      (∀ x, (∀ j (hj : idx ≤ j ∧ j < idx + count), path[j]'(by omega) ≠ x) → f x = des x) ∧
      cost = count + 1 := by
  intro count
  induction count with
  | zero =>
    intro idx hle
    simp only [updateDesRangeAux]
    exact ⟨fun _ ⟨_, h, _⟩ => by omega, fun _ _ => trivial, trivial⟩
  | succ count ih =>
    intro idx hle
    have hrec := ih (idx + 1) (by omega)
    simp only [updateDesRangeAux, Array.getElem?_eq_getElem (by omega : idx < path.size)]
    rcases hcall : updateDesRangeAux path target des (idx + 1) count with ⟨f, c⟩
    rw [hcall] at hrec
    dsimp only at hrec ⊢
    obtain ⟨hset, hkeep, hc⟩ := hrec
    refine ⟨fun x ⟨j, hj, hjeq⟩ => ?_, fun x hnone => ?_, by omega⟩
    · by_cases hji : j = idx
      · subst hji; simp [hjeq]
      · by_cases hxi : x = path[idx]
        · simp [hxi]
        · simp only [hxi, ↓reduceIte]
          exact hset x ⟨j, ⟨by omega, by omega⟩, hjeq⟩
    · have hxi : x ≠ path[idx] := (hnone idx ⟨le_rfl, by omega⟩).symm
      simp only [hxi, ↓reduceIte]
      exact hkeep x fun j hj => hnone j ⟨by omega, by omega⟩

omit [LinearOrder α] [Fintype α] in
private theorem applyDesRange_spec (path : Array ℕ) (range : Option (ℕ × ℕ × ℕ)) (des : ℕ → ℕ)
    (hpos : 0 < path.size)
    (hvalid : ∀ lo hi target, range = some (lo, hi, target) → lo < hi ∧ hi < path.size) :
    let (f, cost) := applyDesRange path range des
    (∀ lo hi target (hr : range = some (lo, hi, target)),
      ∀ x, (∃ j, ∃ hj : lo < j ∧ j ≤ hi,
        path[j]'(by have := hvalid lo hi target hr; omega) = x) → f x = target) ∧
    (∀ x, (∀ lo hi target (hr : range = some (lo, hi, target)),
      ∀ j (hj : lo < j ∧ j ≤ hi),
        path[j]'(by have := hvalid lo hi target hr; omega) ≠ x) → f x = des x) ∧
    cost ≤ path.size := by
  cases range with
  | none =>
    simp only [applyDesRange]
    exact ⟨fun _ _ _ h => by simp at h, fun _ _ => trivial, by omega⟩
  | some p =>
    rcases p with ⟨lo, hi, target⟩
    obtain ⟨hlo, hhi⟩ := hvalid lo hi target rfl
    have h := updateDesRangeAux_spec path target des (hi - lo) (lo + 1) (by omega)
    simp only [applyDesRange]
    rcases hcall : updateDesRangeAux path target des (lo + 1) (hi - lo) with ⟨f, c⟩
    rw [hcall] at h
    dsimp only at h ⊢
    obtain ⟨hset, hkeep, hc⟩ := h
    refine ⟨fun lo' hi' t' hEq x ⟨j, hj, hjeq⟩ => ?_, fun x hnone => ?_, by omega⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl, rfl⟩ := hEq
      exact hset x ⟨j, ⟨by omega, by omega⟩, hjeq⟩
    · exact hkeep x fun j hj => hnone lo hi target rfl j ⟨by omega, by omega⟩

omit [Fintype α] in
private theorem dawgSlinkChainAux_len_le {S : List (List α)} (hS : S ≠ []) :
    ∀ (fuel : ℕ) (v : Finset (ℕ × ℕ)),
      v ∈ dawgNodes S →
      ∀ w ∈ dawgSlinkChainAux S fuel v, (dawgLongOf S w).length ≤ (dawgLongOf S v).length := by
  intro fuel
  induction fuel with
  | zero =>
    intro v _ w hw
    simp only [dawgSlinkChainAux_zero, List.mem_singleton] at hw
    rw [hw]
  | succ fuel ih =>
    intro v hv w hw
    rw [dawgSlinkChainAux_succ] at hw
    by_cases hroot : v = endPos S []
    · simp only [hroot, ↓reduceIte, List.mem_singleton] at hw
      rw [hw, hroot]
    · simp only [hroot, ↓reduceIte, List.mem_cons] at hw
      rcases hw with rfl | hw'
      · exact le_rfl
      · have hstep := dawgSlink_long_length hS hv hroot
        have hlt : (dawgLongOf S (dawgSlink S v)).length < (dawgLongOf S v).length := by
          rcases mem_dawgNodes_iff.mp hv with ⟨z, hz, rfl⟩
          have hsh_le : (dawgShortOf S (endPos S z)).length ≤
              (dawgLongOf S (endPos S z)).length := by
            rw [dawgShortOf_endPos hz, dawgLongOf_endPos hz]
            exact dawgShort_length_le
              (mem_dawgClass_iff.mp (dawgLong_mem_class hz)).1
              (mem_dawgClass_iff.mp (dawgLong_mem_class hz)).2
          omega
        exact le_trans (ih (dawgSlink S v) hstep.1 w hw') (Nat.le_of_lt hlt)

omit [Fintype α] in
private theorem collectSlinkChainAux_spec {S : List (List α)} {st : DynamicForwardState α}
    {φ : ℕ → Finset (ℕ × ℕ)} (hS : S ≠ []) (hV : st.ValidWith S φ) (ℓ : ℕ) :
    ∀ (fuel v : ℕ),
      v < st.dawg.numNodes →
      (dawgLongOf S (φ v)).length ≤ fuel →
      let (chain, cost) := collectSlinkChainAux st.dawg st.inTrie st.des ℓ (fuel + 1) (some v)
      let kept := (dawgSlinkChainAux S fuel (φ v)).filter fun w =>
        decide (IsNode S (dawgLongOf S w) ∧ ℓ ≤ (dawgLongOf S w).length)
      ∃ hlen : chain.length = kept.length,
        (∀ k (hk : k < kept.length),
          let x := dawgLongOf S kept[k]
          IsNode S x ∧ ℓ ≤ x.length ∧
          (chain[k]'(hlen ▸ hk)).1 = x.length ∧
          (chain[k]'(hlen ▸ hk)).2 < st.comTrie.numNodes ∧
          st.comTrie.nodeStr (chain[k]'(hlen ▸ hk)).2 = des S x) ∧
        cost ≤ fuel + 2 := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro v hv hlen
    have hLv0 : dawgLongOf S (φ v) = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hφv0 : φ v = endPos S [] := by
      rcases mem_dawgNodes_iff.mp (hV.hDAWG.φ_mem v hv) with ⟨z, hz, hzeq⟩
      have hLm := mem_dawgClass_iff.mp (dawgLong_mem_class hz)
      rw [← hzeq, dawgLongOf_endPos hz] at hLv0
      rw [← hzeq, ← hLm.2, hLv0]
    have hv0 : v = 0 :=
      hV.hDAWG.φ_inj v hv 0 hV.hDAWG.numNodes_pos (hφv0.trans hV.hDAWG.root_eq.symm)
    subst hv0
    have hlen0 : st.dawg.len 0 = 0 := by rw [hV.hDAWG.len_eq 0 hv, hLv0]; rfl
    have hin0 : st.inTrie 0 = true := (hV.hInTrie 0 hv).mpr (hLv0.symm ▸ isNode_nil S)
    obtain ⟨hd0_lt, hd0_eq⟩ := hV.hDes 0 hv hin0
    simp only [collectSlinkChainAux, hlen0, hin0, dawgSlinkChainAux_zero,
      List.filter_cons, List.filter_nil, hLv0, List.length_nil]
    by_cases hℓ : 0 < ℓ
    · have hnotℓ : ¬ ℓ ≤ 0 := by omega
      simp [hℓ, hnotℓ]
    · have hℓ0 : ℓ ≤ 0 := by omega
      simp only [hℓ, ↓reduceIte, isNode_nil S, hℓ0, and_self, decide_true]
      refine ⟨rfl, fun k hk => ?_, by omega⟩
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simp only [List.getElem_cons_zero, hLv0, List.length_nil]
      exact ⟨isNode_nil S, hℓ0, trivial, hd0_lt, hLv0 ▸ hd0_eq⟩
  | succ fuel ih =>
    intro v hv hlen
    have hlen_v : st.dawg.len v = (dawgLongOf S (φ v)).length := hV.hDAWG.len_eq v hv
    by_cases hltℓ : st.dawg.len v < ℓ
    · have hkept_nil : ((dawgSlinkChainAux S (fuel + 1) (φ v)).filter fun w =>
          decide (IsNode S (dawgLongOf S w) ∧ ℓ ≤ (dawgLongOf S w).length)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro w hw
        have hle_w := dawgSlinkChainAux_len_le hS (fuel + 1) (φ v) (hV.hDAWG.φ_mem v hv) w hw
        simp only [decide_eq_true_eq, not_and]
        intro _; omega
      simp only [collectSlinkChainAux, hltℓ, ↓reduceIte, hkept_nil]
      exact ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _), by omega⟩
    · have hgeℓ : ℓ ≤ (dawgLongOf S (φ v)).length := by omega
      by_cases hv0 : v = 0
      · subst hv0
        have hLv0 : dawgLongOf S (φ 0) = [] := by
          rw [hV.hDAWG.root_eq]; exact (dawgLongOf_endPos_of_isNode hS (isNode_nil S)).2
        have hin0 : st.inTrie 0 = true := (hV.hInTrie 0 hv).mpr (hLv0.symm ▸ isNode_nil S)
        obtain ⟨hd0_lt, hd0_eq⟩ := hV.hDes 0 hv hin0
        have hraw : dawgSlinkChainAux S (fuel + 1) (φ 0) = [φ 0] := by
          simp [dawgSlinkChainAux_succ, hV.hDAWG.root_eq]
        have hℓ0 : ℓ = 0 := by rw [hLv0] at hgeℓ; simp at hgeℓ; omega
        subst hℓ0
        have hlen0 : st.dawg.len 0 = 0 := by rw [hlen_v, hLv0]; rfl
        rw [collectSlinkChainAux]
        simp only [hlen0, Nat.not_lt_zero, ↓reduceIte, hV.hDAWG.slink_root, hin0, hraw,
          List.filter_cons, List.filter_nil, hLv0, isNode_nil S, Nat.zero_le, and_self,
          decide_true, collectSlinkChainAux]
        refine ⟨rfl, fun k hk => ?_, by omega⟩
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0
        simp only [List.getElem_cons_zero, hLv0, List.length_nil]
        exact ⟨isNode_nil S, trivial, trivial, hd0_lt, hLv0 ▸ hd0_eq⟩
      · have hne_root : φ v ≠ endPos S [] := fun h =>
          hv0 (hV.hDAWG.φ_inj v hv 0 hV.hDAWG.numNodes_pos (h.trans hV.hDAWG.root_eq.symm))
        obtain ⟨p, hp, hsl_v, hφp⟩ := hV.hDAWG.slink_spec v hv hv0
        have hstep := dawgSlink_long_length hS (hV.hDAWG.φ_mem v hv) hne_root
        have hp_len_lt : (dawgLongOf S (φ p)).length < (dawgLongOf S (φ v)).length := by
          rw [hφp]
          rcases mem_dawgNodes_iff.mp (hV.hDAWG.φ_mem v hv) with ⟨z, hz, hzeq⟩
          have hsh_le : (dawgShortOf S (φ v)).length ≤ (dawgLongOf S (φ v)).length := by
            rw [← hzeq, dawgShortOf_endPos hz, dawgLongOf_endPos hz]
            exact dawgShort_length_le
              (mem_dawgClass_iff.mp (dawgLong_mem_class hz)).1
              (mem_dawgClass_iff.mp (dawgLong_mem_class hz)).2
          omega
        have hrec := ih p hp (by omega)
        rw [collectSlinkChainAux]
        simp only [hltℓ, ↓reduceIte, hsl_v]
        dsimp only at hrec ⊢
        obtain ⟨hlen_r, hcorr_r, hc_r⟩ := hrec
        have hraw : dawgSlinkChainAux S (fuel + 1) (φ v) =
            φ v :: dawgSlinkChainAux S fuel (φ p) := by
          simp [dawgSlinkChainAux_succ, hne_root, hφp]
        rw [hraw, List.filter_cons]
        by_cases hin : st.inTrie v = true
        · have hv_node : IsNode S (dawgLongOf S (φ v)) := (hV.hInTrie v hv).mp hin
          obtain ⟨hdv_lt, hdv_eq⟩ := hV.hDes v hv hin
          simp only [hin, ↓reduceIte, hv_node, hgeℓ, and_self, decide_true]
          refine ⟨by simp [hlen_r], fun k hk => ?_, by omega⟩
          cases k with
          | zero =>
            simp only [List.getElem_cons_zero]
            exact ⟨hv_node, hgeℓ, hlen_v, hdv_lt, hdv_eq⟩
          | succ k =>
            simp only [List.getElem_cons_succ]
            exact hcorr_r k (by simp at hk; omega)
        · have hv_not : ¬ IsNode S (dawgLongOf S (φ v)) := fun h => hin ((hV.hInTrie v hv).mpr h)
          have hbf : st.inTrie v = false := Bool.eq_false_iff.mpr hin
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, hv_not, false_and, decide_false]
          exact ⟨hlen_r, hcorr_r, by omega⟩

/-- **Lemma 1 (`lem:forward`, `main.tex:824–828`)** in full length-bounded generality (`ℓ ≥ 0`):
inserting a new non-empty string `s ∉ S` into a valid `DynamicForwardState` for `S` produces a
valid `DynamicForwardState` for `S ++ [s]` of `O(‖S ++ [s]‖)` space (`≤ 29 ‖S ++ [s]‖ + 11`),
reports the exact set `ℱ_i^{≥ ℓ}`, and achieves amortized complexity
`≤ (96 * (Nat.log 2 σ + 1) + 61) * |s| + 4 * |reported|`
(`≤ (96 * (Nat.log 2 σ + 1) + 61) * |s| + 4 * (|S| + 1)`) with potential `dawgPotential`. -/
theorem lem_forward {S : List (List α)} {st : DynamicForwardState α}
    (hV : st.Valid S) (hS_ne : ∀ t ∈ S, t ≠ []) (ℓ : ℕ)
    {s : List α} (hs_ne : s ≠ []) (hs_not : s ∉ S) :
    let (st', reported, cost) := st.insertAndQuery ℓ s
    let L := Nat.log 2 (Fintype.card α) + 1
    st'.Valid (S ++ [s]) ∧
    st'.space ≤ 29 * totalLen (S ++ [s]) + 11 ∧
    reported = ((Finset.range (S ++ [s]).length).image fun j =>
      (S.length, j, (lspo s (strAt (S ++ [s]) j)).length)).filter (fun e => ℓ ≤ e.2.2) ∧
    cost + dawgPotential (S ++ [s]) st'.dawg ≤
      dawgPotential S st.dawg + (96 * L + 61) * s.length + 4 * reported.card ∧
    reported.card ≤ S.length + 1 := by
  classical
  rcases hV with ⟨φ, hφ⟩
  set L := Nat.log 2 (Fintype.card α) + 1
  set S' := S ++ [s]
  have hS'_ne : S' ≠ [] := by simp [S']
  have hs_mem : s ∈ S' := by simp [S']
  have hs_pos : 1 ≤ s.length := List.length_pos_iff.mpr hs_ne
  unfold DynamicForwardState.insertAndQuery
  have hd_spec := ConcreteDAWG.insertString_spec hφ.hDAWG s
  rcases hd_call : st.dawg.insertString s with ⟨d', endNode, dCost⟩
  rw [hd_call] at hd_spec
  dsimp only at hd_spec ⊢
  obtain ⟨hd_num, _, φ', hDAWG', hlong_old, hend_lt, hφ'end, _, hd_amort⟩ := hd_spec
  have ht_spec := tracePath_spec hS'_ne hDAWG' hs_mem
  rcases ht_call : tracePath d' s with ⟨path, tCost⟩
  rw [ht_call] at ht_spec
  dsimp only at ht_spec ⊢
  obtain ⟨hpath_sz, hpath_el, ht_cost⟩ := ht_spec
  have hct_spec := DynamicComTrie.insertString_spec hφ.hCT hs_not
  rw [hφ.hCount]
  set res := st.comTrie.insertString S.length s
  obtain ⟨hct_num, hCT', hct_old, _, _, hdes_spec, hct_cost⟩ := hct_spec
  obtain ⟨hsp_valid, hnw_valid, hdisj_rng, hdes_upd⟩ := hdes_spec
  have hm_spec := markPathInTrie_spec path st.inTrie path.size le_rfl
  rcases hm_call : markPathInTrie path st.inTrie path.size with ⟨inTrie', mCost⟩
  rw [hm_call] at hm_spec
  dsimp only at hm_spec ⊢
  obtain ⟨hinTrie'_iff, hm_cost⟩ := hm_spec
  have hu1_spec := applyDesRange_spec path res.splitRange st.des (by omega) fun lo hi w h => by
    obtain ⟨h1, h2, _, _⟩ := hsp_valid lo hi w h; exact ⟨h1, by omega⟩
  rcases hu1_call : applyDesRange path res.splitRange st.des with ⟨des1, uCost1⟩
  rw [hu1_call] at hu1_spec
  dsimp only at hu1_spec ⊢
  obtain ⟨hu1_set, hu1_keep, hu1_cost⟩ := hu1_spec
  have hu2_spec := applyDesRange_spec path res.newRange des1 (by omega) fun lo hi l h => by
    obtain ⟨h1, h2, _, _⟩ := hnw_valid lo hi l h; exact ⟨h1, by omega⟩
  rcases hu2_call : applyDesRange path res.newRange des1 with ⟨des2, uCost2⟩
  rw [hu2_call] at hu2_spec
  dsimp only at hu2_spec ⊢
  obtain ⟨hu2_set, hu2_keep, hu2_cost⟩ := hu2_spec
  -- Helper: any node `x` already in `Trie(S)` stays at its exact old DAWG vertex `v < d.numNodes`.
  have hnode_old_vtx : ∀ v < d'.numNodes,
      IsNode S (dawgLongOf S' (φ' v)) → v < st.dawg.numNodes := by
    intro v hv hxS
    have hx_sub_S : IsSubstr S (dawgLongOf S' (φ' v)) := by
      rcases hxS with h0 | ⟨t, ht, hp⟩
      · exact h0 ▸ isSubstr_nil S
      · exact isSubstr_of_infix ht hp.isInfix
    obtain ⟨u, hu, hφu⟩ := hφ.hDAWG.φ_surj (endPos S (dawgLongOf S' (φ' v)))
      (mem_dawgNodes_iff.mpr ⟨_, hx_sub_S, rfl⟩)
    have hu_long_S : dawgLongOf S (φ u) = dawgLongOf S' (φ' v) := by
      rw [hφu]
      by_cases hS0 : S = []
      · subst hS0
        rcases hxS with h0 | ⟨_, ht, _⟩
        · have h0' : dawgLongOf ([] : List (List α)) (endPos ([] : List (List α)) []) = [] := by
            have := (mem_dawgClass_iff.mp (dawgLong_mem_class (S := ([] : List (List α)))
              (isSubstr_nil ([] : List (List α))))).1
            rw [dawgLongOf_endPos (isSubstr_nil ([] : List (List α)))]
            rcases isSubstr_iff.mp this with h | ⟨_, h, _⟩
            · exact h
            · simp at h
          rw [h0]; exact h0'
        · simp at ht
      · exact (dawgLongOf_endPos_of_isNode hS0 hxS).2
    have hu_long_S' : dawgLongOf S' (φ' u) = dawgLongOf S' (φ' v) :=
      (hlong_old u hu).trans hu_long_S
    have hφ'_eq : φ' u = φ' v := by
      have hu_lt' : u < d'.numNodes := lt_of_lt_of_le hu hd_num
      rcases mem_dawgNodes_iff.mp (hDAWG'.φ_mem u hu_lt') with ⟨zu, hzu, hzu_eq⟩
      rcases mem_dawgNodes_iff.mp (hDAWG'.φ_mem v hv) with ⟨zv, hzv, hzv_eq⟩
      have h1 : endPos S' (dawgLongOf S' (φ' u)) = φ' u := by
        rw [← hzu_eq, dawgLongOf_endPos hzu]
        exact (mem_dawgClass_iff.mp (dawgLong_mem_class hzu)).2
      have h2 : endPos S' (dawgLongOf S' (φ' v)) = φ' v := by
        rw [← hzv_eq, dawgLongOf_endPos hzv]
        exact (mem_dawgClass_iff.mp (dawgLong_mem_class hzv)).2
      rw [← h1, hu_long_S', h2]
    have huv : u = v := hDAWG'.φ_inj u (lt_of_lt_of_le hu hd_num) v hv hφ'_eq
    exact huv ▸ hu
  -- Helper: `path[k]` is uniquely characterized by `dawgLongOf S' (φ' v) = s.take k`.
  have hv_eq_path : ∀ v < d'.numNodes, ∀ k (hk : k ≤ s.length),
      dawgLongOf S' (φ' v) = s.take k → v = path[k]'(by omega) := by
    intro v hv k hk hLv
    have hpk := hpath_el k (by omega)
    rcases mem_dawgNodes_iff.mp (hDAWG'.φ_mem v hv) with ⟨zv, hzv, hzv_eq⟩
    have hφv : φ' v = endPos S' (s.take k) := by
      rw [← hLv, ← hzv_eq, dawgLongOf_endPos hzv]
      exact (mem_dawgClass_iff.mp (dawgLong_mem_class hzv)).2.symm
    exact hDAWG'.φ_inj v hv path[k] hpk.1 (hφv.trans hpk.2.1.symm)
  have hpath_inj : ∀ j₁ (hj₁ : j₁ < path.size), ∀ j₂ (hj₂ : j₂ < path.size),
      path[j₁] = path[j₂] → j₁ = j₂ := by
    intro j₁ hj₁ j₂ hj₂ heq
    have h1 := (hpath_el j₁ hj₁).2.2
    have h2 := (hpath_el j₂ hj₂).2.2
    rw [heq] at h1
    have hlen := congrArg List.length (h1.symm.trans h2)
    simp only [List.length_take, Nat.min_eq_left (by omega : j₁ ≤ s.length),
      Nat.min_eq_left (by omega : j₂ ≤ s.length)] at hlen
    exact hlen
  let st' : DynamicForwardState α := {
    dawg := d'
    comTrie := res.ct
    inTrie := inTrie'
    des := des2
    strCount := S.length + 1
  }
  have hst'_V : st'.ValidWith S' φ' := {
    hDAWG := hDAWG'
    hCT := hCT'
    hCount := by simp [st', S']
    hInTrie := fun v hv => by
      change inTrie' v = true ↔ IsNode S' (dawgLongOf S' (φ' v))
      rw [hinTrie'_iff v]
      constructor
      · rintro (hin_old | ⟨k, hk, rfl⟩)
        · have hv_old : v < st.dawg.numNodes := by
            by_contra hge
            have := hφ.hInTrie_out v (by omega)
            rw [this] at hin_old; simp at hin_old
          have hxS := (hφ.hInTrie v hv_old).mp hin_old
          rw [hlong_old v hv_old]
          exact isNode_append_iff.mpr (Or.inl hxS)
        · rw [(hpath_el k hk).2.2]
          exact isNode_append_iff.mpr (Or.inr (List.take_prefix k s))
      · intro hxS'
        rcases isNode_append_iff.mp hxS' with hxS | hxs
        · left
          have hv_old := hnode_old_vtx v hv hxS
          exact (hφ.hInTrie v hv_old).mpr (hlong_old v hv_old ▸ hxS)
        · right
          have hlen_le : (dawgLongOf S' (φ' v)).length ≤ s.length := hxs.length_le
          have htk : dawgLongOf S' (φ' v) = s.take (dawgLongOf S' (φ' v)).length := by
            obtain ⟨t, ht⟩ := hxs; rw [← ht]; simp
          exact ⟨(dawgLongOf S' (φ' v)).length, by omega,
            (hv_eq_path v hv _ hlen_le htk).symm⟩
    hInTrie_out := fun v hv => by
      change d'.numNodes ≤ v at hv
      change inTrie' v = false
      rw [Bool.eq_false_iff]
      intro htrue
      rcases (hinTrie'_iff v).mp htrue with hin_old | ⟨k, hk, rfl⟩
      · have := hφ.hInTrie_out v (by omega)
        rw [this] at hin_old; simp at hin_old
      · have := (hpath_el k hk).1; omega
    hDes := fun v hv hin => by
      change des2 v < res.ct.numNodes ∧ res.ct.nodeStr (des2 v) = des S' (dawgLongOf S' (φ' v))
      have hxS' : IsNode S' (dawgLongOf S' (φ' v)) := by
        rcases (hinTrie'_iff v).mp hin with hin_old | ⟨k, hk, rfl⟩
        · have hv_old : v < st.dawg.numNodes := by
            by_contra hge
            have := hφ.hInTrie_out v (by omega)
            rw [this] at hin_old; simp at hin_old
          rw [hlong_old v hv_old]
          exact isNode_append_iff.mpr (Or.inl ((hφ.hInTrie v hv_old).mp hin_old))
        · rw [(hpath_el k hk).2.2]
          exact isNode_append_iff.mpr (Or.inr (List.take_prefix k s))
      set x := dawgLongOf S' (φ' v)
      obtain ⟨hsp_des, hnw_des, hkeep_des⟩ := hdes_upd x hxS'
      by_cases hnew : ∃ lo hi l, res.newRange = some (lo, hi, l) ∧
          x = s.take x.length ∧ lo < x.length ∧ x.length ≤ hi
      · rcases hnew with ⟨lo, hi, l, hr, hxtk, hgt, hle⟩
        obtain ⟨_, hhi_eq, hl_lt, _⟩ := hnw_valid lo hi l hr
        have hv_eq : v = path[x.length]'(by omega) := hv_eq_path v hv x.length (by omega) hxtk
        have hdes2_eq : des2 v = l :=
          hu2_set lo hi l hr v ⟨x.length, ⟨hgt, hle⟩, hv_eq.symm⟩
        rw [hdes2_eq]
        exact ⟨hl_lt, (hnw_des lo hi l hr hxtk hgt hle).symm⟩
      · have hnot_new_path : ∀ lo hi l (hr : res.newRange = some (lo, hi, l)),
            ∀ j (hj : lo < j ∧ j ≤ hi),
              path[j]'(by have := (hnw_valid lo hi l hr).2.1; omega) ≠ v := by
          intro lo hi l hr j hj hEq
          apply hnew
          obtain ⟨_, hhi_eq, _, _⟩ := hnw_valid lo hi l hr
          have hx_eq : x = s.take j := by
            change dawgLongOf S' (φ' v) = s.take j
            rw [← hEq]; exact (hpath_el j (by omega)).2.2
          have hx_len : x.length = j := by rw [hx_eq, List.length_take, Nat.min_eq_left (by omega)]
          exact ⟨lo, hi, l, hr, hx_len ▸ hx_eq, by omega, by omega⟩
        rw [hu2_keep v hnot_new_path]
        by_cases hsp : ∃ lo hi w, res.splitRange = some (lo, hi, w) ∧
            x = s.take x.length ∧ lo < x.length ∧ x.length ≤ hi
        · rcases hsp with ⟨lo, hi, w, hr, hxtk, hgt, hle⟩
          obtain ⟨_, hhi_le, hw_lt, _⟩ := hsp_valid lo hi w hr
          have hv_eq : v = path[x.length]'(by omega) := hv_eq_path v hv x.length (by omega) hxtk
          have hdes1_eq : des1 v = w :=
            hu1_set lo hi w hr v ⟨x.length, ⟨hgt, hle⟩, hv_eq.symm⟩
          rw [hdes1_eq]
          exact ⟨hw_lt, (hsp_des lo hi w hr hxtk hgt hle).symm⟩
        · have hnot_sp_path : ∀ lo hi w (hr : res.splitRange = some (lo, hi, w)),
              ∀ j (hj : lo < j ∧ j ≤ hi),
                path[j]'(by have := (hsp_valid lo hi w hr).2.1; omega) ≠ v := by
            intro lo hi w hr j hj hEq
            apply hsp
            obtain ⟨_, hhi_le, _, _⟩ := hsp_valid lo hi w hr
            have hx_eq : x = s.take j := by
              change dawgLongOf S' (φ' v) = s.take j
              rw [← hEq]; exact (hpath_el j (by omega)).2.2
            have hx_len : x.length = j := by
              rw [hx_eq, List.length_take, Nat.min_eq_left (by omega)]
            exact ⟨lo, hi, w, hr, hx_len ▸ hx_eq, by omega, by omega⟩
          rw [hu1_keep v hnot_sp_path]
          obtain ⟨hxS, hdes_eq⟩ := hkeep_des
            (fun lo hi w hr ⟨htk, hgt, hle⟩ => hsp ⟨lo, hi, w, hr, htk, hgt, hle⟩)
            (fun lo hi l hr ⟨htk, hgt, hle⟩ => hnew ⟨lo, hi, l, hr, htk, hgt, hle⟩)
          have hv_old : v < st.dawg.numNodes := hnode_old_vtx v hv hxS
          have hin_old : st.inTrie v = true := (hφ.hInTrie v hv_old).mpr (hlong_old v hv_old ▸ hxS)
          obtain ⟨hdv_lt, hdv_eq⟩ := hφ.hDes v hv_old hin_old
          refine ⟨lt_of_lt_of_le hdv_lt hct_num, ?_⟩
          rw [hct_old (st.des v) hdv_lt, hdv_eq, ← hlong_old v hv_old, hdes_eq]
  }
  -- Chain collection and `ComTrie` query.
  have hend_long : dawgLongOf S' (φ' endNode) = s := by
    rw [hφ'end]; exact (dawgLongOf_endPos_of_isNode hS'_ne (Or.inr ⟨s, hs_mem, List.prefix_rfl⟩)).2
  have hend_len : d'.len endNode = s.length := by
    rw [hDAWG'.len_eq endNode hend_lt, hend_long]
  have hcs_spec := collectSlinkChainAux_spec hS'_ne hst'_V ℓ s.length endNode hend_lt
    (by rw [hend_long])
  change let (chain, cCost) := collectSlinkChain st' ℓ endNode; _
  unfold collectSlinkChain
  change let (chain, cCost) :=
    collectSlinkChainAux d' inTrie' des2 ℓ (d'.len endNode + 1) (some endNode); _
  rw [hend_len]
  rcases hc_call : collectSlinkChainAux d' inTrie' des2 ℓ (s.length + 1) (some endNode)
    with ⟨chain, cCost⟩
  rw [hc_call] at hcs_spec
  dsimp only at hcs_spec ⊢
  obtain ⟨hch_len, hch_corr, hc_cost⟩ := hcs_spec
  -- Bridge `kept` to `xList = (flinkChain S' s).filter (ℓ ≤ ·.length)`.
  set kept := (dawgSlinkChainAux S' s.length (φ' endNode)).filter fun w =>
    decide (IsNode S' (dawgLongOf S' w) ∧ ℓ ≤ (dawgLongOf S' w).length)
  set xList := (flinkChain S' s).filter fun x => decide (ℓ ≤ x.length)
  have hsim := dawg_slink_simulates_flink hS'_ne (Or.inr ⟨s, hs_mem, List.prefix_rfl⟩)
  have hraw_eq : dawgSlinkChainAux S' s.length (φ' endNode) = dawgSlinkChain S' (endPos S' s) := by
    rw [dawgSlinkChain_eq_aux, ← hφ'end, hend_long]
  have hkept_eq : kept = xList.map (endPos S') := by
    have hsplit : kept = ((dawgSlinkChain S' (endPos S' s)).filter fun w =>
        decide (IsNode S' (dawgLongOf S' w))).filter fun w =>
        decide (ℓ ≤ (dawgLongOf S' w).length) := by
      rw [← hraw_eq]
      rw [List.filter_filter]
      refine List.filter_congr fun w _ => ?_
      simp [Bool.and_comm]
    rw [hsplit, hsim.2, List.filter_map]
    congr 1
    refine List.filter_congr fun x hx => ?_
    have hx_node : IsNode S' x :=
      ((mem_flinkChain_iff (Or.inr ⟨s, hs_mem, List.prefix_rfl⟩)).mp hx).2
    simp only [Function.comp_apply, (dawgLongOf_endPos_of_isNode hS'_ne hx_node).2]
  have hxList_len : xList.length = chain.length := by
    rw [hch_len, hkept_eq, List.length_map]
  have hxList_corr : ∀ k (hk : k < xList.length),
      IsNode S' xList[k] ∧ (chain[k]'(hxList_len ▸ hk)).1 = xList[k].length ∧
      (chain[k]'(hxList_len ▸ hk)).2 < res.ct.numNodes ∧
      res.ct.nodeStr (chain[k]'(hxList_len ▸ hk)).2 = des S' xList[k] := by
    intro k hk
    have hk_kept : k < kept.length := by rw [hkept_eq, List.length_map]; exact hk
    have hck := hch_corr k hk_kept
    have hxk_node : IsNode S' xList[k] :=
      ((mem_flinkChain_iff (Or.inr ⟨s, hs_mem, List.prefix_rfl⟩)).mp
        (List.mem_of_mem_filter (List.getElem_mem hk))).2
    have hkept_k : dawgLongOf S' kept[k] = xList[k] := by
      have h1 : kept[k] = endPos S' xList[k] := by
        simp only [hkept_eq, List.getElem_map]
      rw [h1]
      exact (dawgLongOf_endPos_of_isNode hS'_ne hxk_node).2
    change IsNode S' (dawgLongOf S' kept[k]) ∧ ℓ ≤ (dawgLongOf S' kept[k]).length ∧
      (chain[k]'(hch_len ▸ hk_kept)).1 = (dawgLongOf S' kept[k]).length ∧
      (chain[k]'(hch_len ▸ hk_kept)).2 < res.ct.numNodes ∧
      res.ct.nodeStr (chain[k]'(hch_len ▸ hk_kept)).2 = des S' (dawgLongOf S' kept[k]) at hck
    rw [hkept_k] at hck
    exact ⟨hck.1, hck.2.2.1, hck.2.2.2.1, hck.2.2.2.2⟩
  have hxList_pw : xList.Pairwise (fun a b => b.length < a.length) :=
    (pairwise_length_gt_flinkChain S' s).filter _
  have hS'_get : S'[S.length]'(by simp [S']) = s := by simp [S']
  have hxList_mem : ∀ x, x ∈ xList ↔ x <:+ S'[S.length]'(by simp [S']) ∧ IsNode S' x ∧
      ℓ ≤ x.length := by
    intro x
    rw [hS'_get, List.mem_filter, mem_flinkChain_iff (Or.inr ⟨s, hs_mem, List.prefix_rfl⟩)]
    simp [and_assoc]
  have hq_spec := DynamicComTrie.queryFromChain_spec hCT' (i := S.length) (by simp) ℓ
    hxList_len hxList_corr hxList_pw hxList_mem
  rcases hq_call : res.ct.queryFromChain S.length chain with ⟨reported, qCost⟩
  rw [hq_call] at hq_spec
  dsimp only at hq_spec ⊢
  obtain ⟨hrep_eq, hq_cost⟩ := hq_spec
  rw [hS'_get] at hrep_eq
  have hchain_le : chain.length ≤ s.length + 1 := by
    rw [← hxList_len]
    exact le_trans (List.length_filter_le _ _) (length_flinkChain_le S' s)
  have hrep_card : reported.card ≤ S.length + 1 := by
    rw [hrep_eq]
    calc
      (((Finset.range S'.length).image _).filter _).card
        ≤ ((Finset.range S'.length).image _).card := Finset.card_filter_le _ _
      _ ≤ (Finset.range S'.length).card := Finset.card_image_le
      _ = S.length + 1 := by simp [S']
  have hS'_all_ne : ∀ t ∈ S', t ≠ [] := by
    intro t ht
    rcases List.mem_append.mp ht with htS | hts
    · exact hS_ne t htS
    · exact (List.mem_singleton.mp hts).symm ▸ hs_ne
  refine ⟨⟨φ', hst'_V⟩, DynamicForwardState.Valid.space_le ⟨φ', hst'_V⟩ hS'_all_ne,
    hrep_eq, ?_, hrep_card⟩
  have hconst_le : 16 * L + 26 ≤ (16 * L + 26) * s.length :=
    Nat.le_mul_of_pos_right _ hs_pos
  have hmul_sum : (96 * L + 61) * s.length =
      (72 * L + 23) * s.length + s.length * (4 * L + 1) + s.length * (4 * L + 4) +
      (16 * L + 26) * s.length + 7 * s.length := by
    rw [Nat.mul_comm s.length (4 * L + 1), Nat.mul_comm s.length (4 * L + 4)]
    simp only [← Nat.add_mul]
    congr 1; omega
  change dCost + dawgPotential S' d' ≤
    dawgPotential S st.dawg + (72 * L + 23) * s.length + 1 at hd_amort
  change tCost ≤ s.length * (4 * L + 1) + 1 at ht_cost
  change res.cost ≤ s.length * (4 * L + 4) + (16 * L + 7) at hct_cost
  change _ + dawgPotential S' d' ≤ _
  omega

end Operations

end ForwardState

/-! ## Section 5.2 & Main Theorems (`coro_reverse`, `theo_dynamic`, `coro_dynamic_length`) -/

section DynamicAPSP

variable {α : Type} [LinearOrder α]

omit [LinearOrder α] in
/-- Total length is invariant under reversing every string in a list. -/
private theorem totalLen_map_reverse (S : List (List α)) :
    totalLen (S.map List.reverse) = totalLen S := by
  induction S with
  | nil => simp [totalLen_nil]
  | cons s rest ih => simp [totalLen_cons, ih]

omit [LinearOrder α] in
/-- Reversal symmetry helper: `s.reverse ∉ S.map List.reverse` when `s ∉ S`. -/
private theorem reverse_not_mem_map_reverse {S : List (List α)} {s : List α} (h : s ∉ S) :
    s.reverse ∉ S.map List.reverse := by
  intro hm
  rcases List.mem_map.mp hm with ⟨t, ht, heq⟩
  exact h (List.reverse_injective heq ▸ ht)

/-- Canonical list view of a sequentially indexed `ActiveSet α`: `[S_0, S_1, …, S_{k-1}]`. -/
@[expose] def activeToList (S : ActiveSet α) : List (List α) :=
  (List.range S.card).map S.strOf

omit [LinearOrder α] in
private theorem activeToList_empty :
    activeToList (ActiveSet.empty : ActiveSet α) = [] := by
  simp [activeToList]

omit [LinearOrder α] in
private theorem activeToList_insert {S : ActiveSet α}
    {s : List α} (hcan : S.CanInsert S.card s) :
    activeToList (S.insert S.card s hcan) = activeToList S ++ [s] := by
  unfold activeToList
  rw [ActiveSet.card_insert, List.range_succ, List.map_append, List.map_singleton]
  congr 1
  · refine List.map_congr_left fun j hj => ?_
    have hj_lt : j < S.card := List.mem_range.mp hj
    simp [Nat.ne_of_lt hj_lt]
  · simp

omit [LinearOrder α] in
private theorem activeToList_totalLen {S : ActiveSet α} (hids : S.ids = Finset.range S.card) :
    totalLen (activeToList S) = S.totalLen := by
  unfold activeToList
  rw [ActiveSet.totalLen_eq_sum, hids]
  suffices h : ∀ n : ℕ, totalLen ((List.range n).map S.strOf) =
      ∑ j ∈ Finset.range n, (S.strOf j).length from h S.card
  intro n
  induction n with
  | zero => simp [totalLen_nil]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, totalLen_append, totalLen_cons,
      totalLen_nil, Nat.add_zero, Finset.sum_range_succ, ih]

/-- Paired DAWG + ComTrie data structure solving insert-only dynamic APSP (`main.tex:733–749`). -/
structure DynamicAPSPState (α : Type) where
  /-- Forward structure maintaining `𝒮_i` for computing `ℱ_i^{≥ ℓ}`. -/
  fwd : DynamicForwardState α
  /-- Reversed structure maintaining `𝒮_i^R` for computing `ℬ_i^{≥ ℓ}`. -/
  rev : DynamicForwardState α

/-- Initial empty insert-only dynamic APSP state. -/
@[expose] def DynamicAPSPState.init : DynamicAPSPState α where
  fwd := DynamicForwardState.init
  rev := DynamicForwardState.init

/-- Total working space of `DynamicAPSPState` (`O(n_i)`). -/
@[expose] def DynamicAPSPState.space (st : DynamicAPSPState α) : ℕ :=
  st.fwd.space + st.rev.space

/-- Representation invariant linking `S : ActiveSet α` and `st : DynamicAPSPState α`. -/
@[expose] def DynamicAPSPState.Rep (S : ActiveSet α) (st : DynamicAPSPState α) : Prop :=
  S.ids = Finset.range S.card ∧
  st.fwd.Valid (activeToList S) ∧
  st.rev.Valid ((activeToList S).map List.reverse)

/-- Initial state satisfies `Rep`. -/
theorem DynamicAPSPState.init_rep :
    DynamicAPSPState.Rep (ActiveSet.empty : ActiveSet α) DynamicAPSPState.init := by
  refine ⟨by simp, ?_, ?_⟩
  · rw [activeToList_empty]; exact DynamicForwardState.init_valid
  · rw [activeToList_empty, List.map_nil]; exact DynamicForwardState.init_valid

/-- Every represented `DynamicAPSPState` uses `O(n_i)` space (`≤ 58 * S.totalLen + 22`). -/
theorem DynamicAPSPState.Rep.space_le {S : ActiveSet α} {st : DynamicAPSPState α}
    (hR : DynamicAPSPState.Rep S st) : st.space ≤ 58 * S.totalLen + 22 := by
  obtain ⟨hids, hfwd, hrev⟩ := hR
  have hne : ∀ t ∈ activeToList S, t ≠ [] := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨j, hj, rfl⟩
    exact S.nonempty j (hids ▸ Finset.mem_range.mpr (List.mem_range.mp hj))
  have hne_rev : ∀ t ∈ (activeToList S).map List.reverse, t ≠ [] := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
    exact mt List.reverse_eq_nil_iff.mp (hne u hu)
  have h1 := hfwd.space_le hne
  have h2 := hrev.space_le hne_rev
  rw [totalLen_map_reverse] at h2
  rw [activeToList_totalLen hids] at h1 h2
  unfold DynamicAPSPState.space
  omega

variable [Fintype α]

/-- **Section 5.2 Reversed Insert-and-Query Algorithm (`main.tex:838–850`)**:
maintains `DynamicForwardState` on `𝒮^R = {S_1^R, …, S_i^R}` and flips every reported triple
`(i, j, len)` to `(j, i, len)` to output `ℬ_i^{≥ ℓ}`. -/
@[expose] def DynamicForwardState.insertAndQueryRev (st : DynamicForwardState α) (ℓ : ℕ)
    (s : List α) : DynamicForwardState α × Finset (ℕ × ℕ × ℕ) × ℕ :=
  let (st', fwdRep, cost) := st.insertAndQuery ℓ s.reverse
  let backRep := fwdRep.image fun e => (e.2.1, e.1, e.2.2)
  (st', backRep, cost + s.length + fwdRep.card + 2)

/-- **Corollary (Section 5.2, `main.tex:846–850`)**:
There is a DAWG-based data structure of `O(n_i)` space (`≤ 29 n_i + 11`) which computes
`ℬ_i^{≥ ℓ}` in amortized `O(|S_i| (log σ + 1) + |ℬ_i^{≥ ℓ}|) ⊆ O(|S_i| (log σ + 1) + i)` time
per new string `S_i` inserted. -/
theorem coro_reverse {S : List (List α)} {st : DynamicForwardState α}
    (hV : st.Valid (S.map List.reverse)) (hS_ne : ∀ t ∈ S, t ≠ []) (ℓ : ℕ)
    {s : List α} (hs_ne : s ≠ []) (hs_not : s ∉ S) :
    let (st', reported, cost) := st.insertAndQueryRev ℓ s
    let L := Nat.log 2 (Fintype.card α) + 1
    st'.Valid ((S ++ [s]).map List.reverse) ∧
    st'.space ≤ 29 * totalLen (S ++ [s]) + 11 ∧
    reported = ((Finset.range (S ++ [s]).length).image fun j =>
      (j, S.length, (lspo (strAt (S ++ [s]) j) s).length)).filter (fun e => ℓ ≤ e.2.2) ∧
    cost + dawgPotential ((S ++ [s]).map List.reverse) st'.dawg ≤
      dawgPotential (S.map List.reverse) st.dawg + (96 * L + 64) * s.length + 5 * reported.card ∧
    reported.card ≤ S.length + 1 := by
  have hSrev_ne : ∀ t ∈ S.map List.reverse, t ≠ [] := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
    exact mt List.reverse_eq_nil_iff.mp (hS_ne u hu)
  have hsrev_ne : s.reverse ≠ [] := mt List.reverse_eq_nil_iff.mp hs_ne
  have hsrev_not : s.reverse ∉ S.map List.reverse := reverse_not_mem_map_reverse hs_not
  have hfwd := lem_forward hV hSrev_ne ℓ hsrev_ne hsrev_not
  unfold DynamicForwardState.insertAndQueryRev
  rcases hcall : st.insertAndQuery ℓ s.reverse with ⟨st', fwdRep, cost⟩
  rw [hcall] at hfwd
  dsimp only at hfwd ⊢
  obtain ⟨hV', hsp', hrep_f, hamort, hcard_f⟩ := hfwd
  have hmap_app : S.map List.reverse ++ [s.reverse] = (S ++ [s]).map List.reverse := by simp
  rw [hmap_app] at hV' hsp' hrep_f hamort
  rw [totalLen_map_reverse] at hsp'
  have hflip_inj : Function.Injective (fun e : ℕ × ℕ × ℕ => (e.2.1, e.1, e.2.2)) := by
    rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)
  have hcard_eq : (fwdRep.image fun e => (e.2.1, e.1, e.2.2)).card = fwdRep.card :=
    Finset.card_image_of_injective _ hflip_inj
  have hrep_eq : (fwdRep.image fun e => (e.2.1, e.1, e.2.2)) =
      ((Finset.range (S ++ [s]).length).image fun j =>
        (j, S.length, (lspo (strAt (S ++ [s]) j) s).length)).filter (fun e => ℓ ≤ e.2.2) := by
    rw [hrep_f]
    ext ⟨a, b, len⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, List.length_map,
      Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨x, y, z, ⟨⟨j, hj, rfl, rfl, rfl⟩, hℓ⟩, rfl, rfl, rfl⟩
      have hstr : strAt ((S ++ [s]).map List.reverse) j = (strAt (S ++ [s]) j).reverse := by
        rw [strAt_eq_getElem (by rw [List.length_map]; exact hj), strAt_eq_getElem hj,
          List.getElem_map]
      have hl : (lspo s.reverse (strAt ((S ++ [s]).map List.reverse) j)).length =
          (lspo (strAt (S ++ [s]) j) s).length := by
        rw [hstr, ← length_lspo_reverse (strAt (S ++ [s]) j) s]
      rw [hl] at hℓ ⊢
      exact ⟨⟨j, hj, rfl, rfl, rfl⟩, hℓ⟩
    · rintro ⟨⟨j, hj, rfl, rfl, rfl⟩, hℓ⟩
      have hstr : strAt ((S ++ [s]).map List.reverse) j = (strAt (S ++ [s]) j).reverse := by
        rw [strAt_eq_getElem (by rw [List.length_map]; exact hj), strAt_eq_getElem hj,
          List.getElem_map]
      have hl : (lspo s.reverse (strAt ((S ++ [s]).map List.reverse) j)).length =
          (lspo (strAt (S ++ [s]) j) s).length := by
        rw [hstr, ← length_lspo_reverse (strAt (S ++ [s]) j) s]
      exact ⟨S.length, j, (lspo s.reverse (strAt ((S ++ [s]).map List.reverse) j)).length,
        ⟨⟨j, hj, rfl, rfl, rfl⟩, hl.symm ▸ hℓ⟩, rfl, rfl, hl⟩
  have hs_pos : 1 ≤ s.length := List.length_pos_iff.mpr hs_ne
  have hlen_rev : s.reverse.length = s.length := List.length_reverse
  rw [hlen_rev] at hamort
  have hcard_le : (fwdRep.image fun e => (e.2.1, e.1, e.2.2)).card ≤ S.length + 1 := by
    rw [hcard_eq]; simpa using hcard_f
  refine ⟨hV', hsp', hrep_eq, ?_, hcard_le⟩
  rw [hcard_eq]
  have hmul : (96 * (Nat.log 2 (Fintype.card α) + 1) + 64) * s.length =
      (96 * (Nat.log 2 (Fintype.card α) + 1) + 61) * s.length + 3 * s.length := by
    rw [← Nat.add_mul]
  omega

/-- Concrete execution step of the insert-only dynamic APSP data structure for threshold `ℓ`. -/
@[expose] def DynamicAPSPState.stepImpl (ℓ : ℕ) (st : DynamicAPSPState α) :
    (o : DynamicAPSP.Op α) → DynamicAPSPState α × DynamicAPSP.Result o × ℕ
  | .insert s =>
    let (fwd', fwdRep, cFwd) := st.fwd.insertAndQuery ℓ s
    let (rev', backRep, cRev) := st.rev.insertAndQueryRev ℓ s
    (⟨fwd', rev'⟩, (fwdRep, backRep), cFwd + cRev)

end DynamicAPSP

/-- Native execution relation (`Cslib.DataStructure.Execution`) for `DynamicAPSPState` with
exact operation-cost trace `ℕ`. -/
@[expose] def dynamicAPSPExec (α : Type) [LinearOrder α] [Fintype α] (ℓ : ℕ) :
    Execution (dynamicAPSPSpec α ℓ) (DynamicAPSPState α) ℕ :=
  fun c o a c' cost => (c', a, cost) = c.stepImpl ℓ o

/-- Nonnegative potential function amortizing `DynamicAPSPState` (`0` on `init`). -/
@[expose] def dynamicAPSPPotential {α : Type} [Fintype α] (S : ActiveSet α)
    (st : DynamicAPSPState α) : ℕ :=
  dawgPotential (activeToList S) st.fwd.dawg +
    dawgPotential ((activeToList S).map List.reverse) st.rev.dawg

/-- Per-operation amortized charge `O(|S_i| (log σ + 1) + i)` for insert-only dynamic APSP. -/
@[expose] def dynamicAPSPCharge (α : Type) [Fintype α] (S : ActiveSet α) :
    DynamicAPSP.Op α → ℕ
  | .insert s =>
    (192 * (Nat.log 2 (Fintype.card α) + 1) + 125) * s.length + 9 * (S.card + 1)

theorem dynamicAPSPPotential_init {α : Type} [Fintype α] :
    dynamicAPSPPotential (ActiveSet.empty : ActiveSet α) DynamicAPSPState.init = 0 := by
  simp [dynamicAPSPPotential, activeToList_empty, dawgPotential_init, DynamicAPSPState.init,
    DynamicForwardState.init]

/-- Single-step correctness and amortized potential bound for `DynamicAPSPState.stepImpl`. -/
private theorem dynamicAPSP_step_spec {α : Type} [LinearOrder α] [Fintype α]
    (ℓ : ℕ) {S : ActiveSet α} {st : DynamicAPSPState α}
    {o : DynamicAPSP.Op α} {a : DynamicAPSP.Result o} {st' : DynamicAPSPState α} {cost : ℕ}
    (hR : DynamicAPSPState.Rep S st) (hv : (dynamicAPSPSpec α ℓ).valid S o)
    (he : dynamicAPSPExec α ℓ st o a st' cost) :
    let (S', res) := DynamicAPSP.stepFn ℓ S o
    a = res ∧
    DynamicAPSPState.Rep S' st' ∧
    st'.space ≤ 58 * S'.totalLen + 22 ∧
    cost + dynamicAPSPPotential S' st' ≤
      dynamicAPSPCharge α S o + dynamicAPSPPotential S st := by
  cases o with
  | insert s =>
    obtain ⟨hids, hfwd, hrev⟩ := hR
    have hcan : S.CanInsert S.card s := hv
    have hs_ne : s ≠ [] := hcan.1
    have hS_ne : ∀ t ∈ activeToList S, t ≠ [] := by
      intro t ht
      rcases List.mem_map.mp ht with ⟨j, hj, rfl⟩
      exact S.nonempty j (hids ▸ Finset.mem_range.mpr (List.mem_range.mp hj))
    have hs_not : s ∉ activeToList S := by
      intro hm
      rcases List.mem_map.mp hm with ⟨j, hj, heq⟩
      exact hcan.2.2 j (hids ▸ Finset.mem_range.mpr (List.mem_range.mp hj)) heq
    have hF := lem_forward hfwd hS_ne ℓ hs_ne hs_not
    have hB := coro_reverse hrev hS_ne ℓ hs_ne hs_not
    simp only [dynamicAPSPExec, DynamicAPSPState.stepImpl] at he
    rcases hf_call : st.fwd.insertAndQuery ℓ s with ⟨fwd', fwdRep, cFwd⟩
    rcases hb_call : st.rev.insertAndQueryRev ℓ s with ⟨rev', backRep, cRev⟩
    rw [hf_call] at hF he
    rw [hb_call] at hB he
    dsimp only at hF hB he
    rcases he with ⟨rfl, rfl, rfl⟩
    obtain ⟨hfV, _, hfRep, hfAmort, hfCard⟩ := hF
    obtain ⟨hbV, _, hbRep, hbAmort, hbCard⟩ := hB
    set S' := S.insert S.card s hcan
    have hS'_ids : S'.ids = Finset.range S'.card := by
      rw [ActiveSet.card_insert, Finset.range_add_one]
      simp [S', hids]
    have hS'_list : activeToList S' = activeToList S ++ [s] :=
      activeToList_insert hcan
    have hlen_list : (activeToList S).length = S.card := by
      simp [activeToList]
    have hR' : DynamicAPSPState.Rep S' ⟨fwd', rev'⟩ :=
      ⟨hS'_ids, hS'_list ▸ hfV, hS'_list ▸ hbV⟩
    have hf_eq : fwdRep = S'.forwardOverlapsBounded S.card ℓ := by
      rw [hfRep, ActiveSet.forwardOverlapsBounded_eq_filter, ActiveSet.forwardOverlaps_eq_image]
      rw [hS'_ids, ← hS'_list, show S'.card = (activeToList S').length by simp [activeToList],
        hlen_list]
      congr 1
      refine Finset.image_congr fun j hj => ?_
      have hj_lt : j < S'.card := Finset.mem_range.mp (by simpa [activeToList] using hj)
      have hstr_j : strAt (activeToList S') j = S'.strOf j := by
        rw [strAt_eq_getElem (by simpa [activeToList] using hj_lt)]
        simp [activeToList]
      have hstr_i : S'.strOf S.card = s := by simp [S']
      rw [hstr_j, hstr_i]
    have hb_eq : backRep = S'.backwardOverlapsBounded S.card ℓ := by
      rw [hbRep, ActiveSet.backwardOverlapsBounded_eq_filter, ActiveSet.backwardOverlaps_eq_image]
      rw [hS'_ids, ← hS'_list, show S'.card = (activeToList S').length by simp [activeToList],
        hlen_list]
      congr 1
      refine Finset.image_congr fun j hj => ?_
      have hj_lt : j < S'.card := Finset.mem_range.mp (by simpa [activeToList] using hj)
      have hstr_j : strAt (activeToList S') j = S'.strOf j := by
        rw [strAt_eq_getElem (by simpa [activeToList] using hj_lt)]
        simp [activeToList]
      have hstr_i : S'.strOf S.card = s := by simp [S']
      rw [hstr_j, hstr_i]
    rw [DynamicAPSP.stepFn_insert_of_can ℓ S hcan]
    dsimp only
    refine ⟨Prod.ext hf_eq hb_eq, hR', hR'.space_le, ?_⟩
    unfold dynamicAPSPPotential dynamicAPSPCharge
    dsimp only
    rw [hS'_list]
    rw [hlen_list] at hfCard hbCard
    have hmul : (192 * (Nat.log 2 (Fintype.card α) + 1) + 125) * s.length =
        (96 * (Nat.log 2 (Fintype.card α) + 1) + 61) * s.length +
        (96 * (Nat.log 2 (Fintype.card α) + 1) + 64) * s.length := by
      have h1 : 192 * (Nat.log 2 (Fintype.card α) + 1) + 125 =
          (96 * (Nat.log 2 (Fintype.card α) + 1) + 61) +
          (96 * (Nat.log 2 (Fintype.card α) + 1) + 64) := by omega
      rw [h1, Nat.add_mul]
    omega

/-- `Cslib.DataStructure.StateTransitionImpl` witnessing functional soundness and totality of
`DynamicAPSPState` for `dynamicAPSPSpec α ℓ` (`main.tex:733–749`). -/
def dynamicAPSPImpl (α : Type) [LinearOrder α] [Fintype α] (ℓ : ℕ) :
    StateTransitionImpl (dynamicAPSPSpec α ℓ) (dynamicAPSPExec α ℓ) where
  rep := DynamicAPSPState.Rep
  total {s c} o _ _ :=
    let res := c.stepImpl ℓ o
    ⟨res.2.1, res.1, res.2.2, rfl⟩
  correct hr hv he := by
    have h := dynamicAPSP_step_spec ℓ hr hv he
    dsimp only at h
    exact ⟨(DynamicAPSP.stepFn ℓ _ _).1, Prod.ext rfl h.1, h.2.1⟩

/-- `Cslib.DataStructure.Amortized` certificate for `dynamicAPSPImpl α ℓ` with potential
`dynamicAPSPPotential` and charge `O(|S_i| (log σ + 1) + i)`. -/
theorem dynamicAPSPAmortized (α : Type) [LinearOrder α] [Fintype α] (ℓ : ℕ) :
    Amortized (dynamicAPSPImpl α ℓ) id dynamicAPSPPotential (dynamicAPSPCharge α) where
  step hr hv he := by
    have h := dynamicAPSP_step_spec ℓ hr hv he
    dsimp only at h
    exact ⟨(DynamicAPSP.stepFn ℓ _ _).1, Prod.ext rfl h.1, h.2.1, h.2.2.2⟩

/-- **Theorem 5 (`theo:dynamic`, `main.tex:733–740`)**:
There exists a DAWG-based data structure (`DynamicAPSPState α`) of `O(n_i)` space
(`≤ 58 n_i + 22`) solving the insert-only dynamic APSP problem (`dynamicAPSPSpec α 0`) of
computing `ℱ_i` and `ℬ_i` for each newly inserted string `S_i` in amortized
`O(|S_i| (log σ + 1) + i)` time (`≤ (192 (Nat.log 2 σ + 1) + 125) |S_i| + 9 i`), packaged with
its `Cslib.DataStructure.StateTransitionImpl` and `Cslib.DataStructure.Amortized` certificates
and zero initial potential. -/
theorem theo_dynamic (α : Type) [LinearOrder α] [Fintype α] :
    (dynamicAPSPImpl α 0).rep ActiveSet.empty DynamicAPSPState.init ∧
    dynamicAPSPPotential (ActiveSet.empty : ActiveSet α) DynamicAPSPState.init = 0 ∧
    (∀ S st, (dynamicAPSPImpl α 0).rep S st → st.space ≤ 58 * S.totalLen + 22) ∧
    Amortized (dynamicAPSPImpl α 0) id dynamicAPSPPotential (dynamicAPSPCharge α) :=
  ⟨DynamicAPSPState.init_rep, dynamicAPSPPotential_init,
    fun _ _ hR => hR.space_le, dynamicAPSPAmortized α 0⟩

/-- **Corollary 2 (`coro:dynamic_length`, `main.tex:742–749`)**:
For any length threshold `ℓ > 0` (indeed any `ℓ : ℕ`), there exists a DAWG-based data structure
(`DynamicAPSPState α`) of `O(n_i)` space (`≤ 58 n_i + 22`) solving the length-bounded insert-only
dynamic APSP problem (`dynamicAPSPSpec α ℓ`) of computing `ℱ_i^{≥ ℓ}` and `ℬ_i^{≥ ℓ}` for each
newly inserted string `S_i` in amortized `O(|S_i| (log σ + 1) + i)` time, packaged with its
`Cslib.DataStructure.StateTransitionImpl` and `Cslib.DataStructure.Amortized` certificates. -/
theorem coro_dynamic_length (α : Type) [LinearOrder α] [Fintype α] (ℓ : ℕ) :
    (dynamicAPSPImpl α ℓ).rep ActiveSet.empty DynamicAPSPState.init ∧
    dynamicAPSPPotential (ActiveSet.empty : ActiveSet α) DynamicAPSPState.init = 0 ∧
    (∀ S st, (dynamicAPSPImpl α ℓ).rep S st → st.space ≤ 58 * S.totalLen + 22) ∧
    Amortized (dynamicAPSPImpl α ℓ) id dynamicAPSPPotential (dynamicAPSPCharge α) :=
  ⟨DynamicAPSPState.init_rep, dynamicAPSPPotential_init,
    fun _ _ hR => hR.space_le, dynamicAPSPAmortized α ℓ⟩

end Papers.arxiv_2407_17814
