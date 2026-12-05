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


public import Papers.arxiv_2407_17814.LinearPrep
import Mathlib.Data.List.Lex
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Trie and `revPosToNode` Construction from Lexicographically Sorted Strings

Builds `Trie(S')` and the `O(1)` lookup table `revPosToNode` in linear time from
lexicographically sorted reduced strings (`main.tex:448-456`),
providing shared array/list indexing helpers `list_getD_eq`, `array_getD_eq`, and
`array_getD_push_eq` used across the linear-time construction modules.
-/

public section

namespace Papers.arxiv_2407_17814

open Cslib.Algorithms.Lean.AhoCorasick

/-! ## Section 3: Linear-Time Trie, Compact Trie, `comChildren`, and `des` Builder -/

section LinearTrie

/-- Longest common prefix length of two lists of natural numbers. -/
def listLcpLen : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => if a = b then 1 + listLcpLen as bs else 0

theorem listLcpLen_le_left (u v : List ℕ) : listLcpLen u v ≤ u.length := by
  induction u generalizing v with
  | nil => simp [listLcpLen]
  | cons a as ih =>
    cases v with
    | nil => simp [listLcpLen]
    | cons b bs =>
      unfold listLcpLen
      split_ifs
      · have := ih bs; simp; omega
      · simp

theorem listLcpLen_le_right (u v : List ℕ) : listLcpLen u v ≤ v.length := by
  induction u generalizing v with
  | nil => simp [listLcpLen]
  | cons a as ih =>
    cases v with
    | nil => simp [listLcpLen]
    | cons b bs =>
      unfold listLcpLen
      split_ifs
      · have := ih bs; simp; omega
      · simp

theorem listLcpLen_take_eq (u v : List ℕ) :
    u.take (listLcpLen u v) = v.take (listLcpLen u v) := by
  induction u generalizing v with
  | nil => simp [listLcpLen]
  | cons a as ih =>
    cases v with
    | nil => simp [listLcpLen]
    | cons b bs =>
      unfold listLcpLen
      split_ifs with h
      · subst h
        rw [Nat.add_comm 1, List.take_succ_cons, List.take_succ_cons, ih bs]
      · simp

theorem listLcpLen_maximal (u v : List ℕ) (m : ℕ) (hm1 : m ≤ u.length) (hm2 : m ≤ v.length)
    (heq : u.take m = v.take m) : m ≤ listLcpLen u v := by
  induction u generalizing v m with
  | nil => simp at hm1; omega
  | cons a as ih =>
    cases v with
    | nil => simp at hm2; omega
    | cons b bs =>
      cases m with
      | zero => exact Nat.zero_le _
      | succ m' =>
        simp only [List.take_succ_cons, List.cons.injEq] at heq
        rcases heq with ⟨rfl, htail⟩
        unfold listLcpLen
        simp only [↓reduceIte]
        have := ih bs m' (by simpa using hm1) (by simpa using hm2) htail
        omega

theorem listLcpLen_lt_of_lex {u v : List ℕ} (h : List.Lex (· < ·) u v) :
    listLcpLen u v < v.length := by
  induction h with
  | nil => simp [listLcpLen]
  | rel hab => simp [listLcpLen, Nat.ne_of_lt hab]
  | cons _ ih => simp [listLcpLen]; omega

/-- Flat concrete state produced by linear-time trie construction from sorted strings. -/
structure LinTrieState where
  /-- Total number of trie nodes (`0` is the root `[]`). -/
  numNodes : ℕ
  /-- Parent pointer (`parent[0] = 0`, and `parent[v] < v` for `v > 0`). -/
  parent : Array ℕ
  /-- String depth `|str(v)|` of each trie node. -/
  depth : Array ℕ
  /-- Canonical witness `(strIdx, prefixLen)` representing each trie node (`(0, 0)` for root). -/
  rep : Array (ℕ × ℕ)
  /-- Exact number of trie children of each node. -/
  childCount : Array ℕ
  /-- A child pointer of each node (the unique child whenever `childCount[v] = 1`). -/
  firstChild : Array ℕ
  /-- Optional string index `i` if node `v` represents the full string `S'[i]`. -/
  strId : Array (Option ℕ)
  /-- Direct `O(1)` map from reversed-concatenation position `p` to its trie node. -/
  revPosToNode : Array ℕ
  /-- Total elementary operations performed during trie construction. -/
  cost : ℕ

/-- String label in `S'` represented by node `v` of `st`. -/
def LinTrieState.nodeStr (S' : List (List ℕ)) (st : LinTrieState) (v : ℕ) : List ℕ :=
  if v = 0 then []
  else
    let p := st.rep.getD v (0, 0)
    (S'.getD p.1 []).take p.2

/-- Equation lemma for `LinTrieState.nodeStr` at any non-root node `v ≠ 0`. -/
theorem LinTrieState.nodeStr_of_ne_zero (S' : List (List ℕ)) (st : LinTrieState) {v : ℕ}
    (hv : v ≠ 0) :
    st.nodeStr S' v = (S'.getD (st.rep.getD v (0, 0)).1 []).take (st.rep.getD v (0, 0)).2 := by
  unfold LinTrieState.nodeStr
  simp only [hv, ↓reduceIte]

/-- Record shared-prefix nodes `0 .. L` into `newPath` and `revPosToNode`. -/
def copySharedPrefix (prevPath : Array ℕ) (startPos sLen L : ℕ) :
    ℕ → Array ℕ → Array ℕ → ℕ → Array ℕ × Array ℕ × ℕ
  | 0, newPath, revMap, cost =>
    (newPath.push (prevPath.getD 0 0), revMap, cost + 1)
  | m + 1, newPath, revMap, cost =>
    let (np, rm, c) := copySharedPrefix prevPath startPos sLen L m newPath revMap cost
    let v := prevPath.getD (m + 1) 0
    (np.push v, rm.set! (startPos + (sLen - (m + 1))) v, c + 1)

/-- Allocate `rem` new trie nodes extending `cur` for prefix lengths
`mStart .. mStart + rem - 1`. -/
def allocNewTrieNodes (strIdx startPos sLen : ℕ) :
    ℕ → ℕ → ℕ → LinTrieState → Array ℕ → LinTrieState × Array ℕ
  | 0, _, _, st, path => (st, path)
  | rem + 1, m, cur, st, path =>
    let v := st.numNodes
    let st1 : LinTrieState := {
      numNodes := v + 1
      parent := st.parent.push cur
      depth := st.depth.push m
      rep := st.rep.push (strIdx, m)
      childCount := (st.childCount.set! cur (st.childCount.getD cur 0 + 1)).push 0
      firstChild := (st.firstChild.set! cur v).push 0
      strId := st.strId.push (if m = sLen then some strIdx else none)
      revPosToNode := st.revPosToNode.set! (startPos + (sLen - m)) v
      cost := st.cost + 2
    }
    allocNewTrieNodes strIdx startPos sLen rem (m + 1) v st1 (path.push v)

/-- Insert sorted strings `ord` sequentially into `LinTrieState`. -/
def buildLinearTrieAux (S' : Array (List ℕ)) (starts : Array ℕ) :
    List ℕ → List ℕ → Array ℕ → LinTrieState → LinTrieState
  | [], _, _, st => st
  | i :: rest, prevStr, prevPath, st =>
    let s := S'.getD i []
    let startPos := starts.getD i 0
    let L := listLcpLen prevStr s
    let (np0, rm0, cCopy) := copySharedPrefix prevPath startPos s.length L L #[] st.revPosToNode 0
    let st0 : LinTrieState := { st with revPosToNode := rm0, cost := st.cost + (L + 1) + cCopy }
    let (st1, np1) :=
      allocNewTrieNodes i startPos s.length (s.length - L) (L + 1) (prevPath.getD L 0) st0 np0
    buildLinearTrieAux S' starts rest s np1 st1

/-- Construct `Trie(S')` and `revPosToNode` in linear time from lexicographically sorted `ord`. -/
def buildLinearTrie (S' : List (List ℕ)) (ord : List ℕ) : LinTrieState :=
  let init : LinTrieState := {
    numNodes := 1
    parent := #[0]
    depth := #[0]
    rep := #[(0, 0)]
    childCount := #[0]
    firstChild := #[0]
    strId := #[none]
    revPosToNode := Array.replicate (totalLen S' + S'.length) 0
    cost := 1
  }
  buildLinearTrieAux S'.toArray (blockStarts 0 S').toArray ord [] #[0] init

/-- Validity invariant of `LinTrieState` relative to a processed prefix `done` of `ord`. -/
private structure LinTrieInv (S' : List (List ℕ)) (done : List ℕ) (st : LinTrieState) : Prop where
  numNodes_pos : 0 < st.numNodes
  parent_sz : st.parent.size = st.numNodes
  depth_sz : st.depth.size = st.numNodes
  rep_sz : st.rep.size = st.numNodes
  childCount_sz : st.childCount.size = st.numNodes
  firstChild_sz : st.firstChild.size = st.numNodes
  strId_sz : st.strId.size = st.numNodes
  revPos_sz : st.revPosToNode.size = totalLen S' + S'.length
  root_depth : st.depth.getD 0 0 = 0
  root_strId : st.strId.getD 0 none = none
  rep_valid : ∀ v, 0 < v → v < st.numNodes →
    let p := st.rep.getD v (0, 0)
    p.1 ∈ done ∧ p.1 < S'.length ∧ 1 ≤ p.2 ∧ p.2 ≤ (S'.getD p.1 []).length
  depth_eq : ∀ v < st.numNodes, st.depth.getD v 0 = (st.nodeStr S' v).length
  mem_done : ∀ v < st.numNodes, st.nodeStr S' v = [] ∨ ∃ i ∈ done, st.nodeStr S' v <+: S'.getD i []
  surj_done : ∀ w, (w = [] ∨ ∃ i ∈ done, w <+: S'.getD i []) →
    ∃ v < st.numNodes, st.nodeStr S' v = w
  str_inj : ∀ u < st.numNodes, ∀ v < st.numNodes, st.nodeStr S' u = st.nodeStr S' v → u = v
  parent_spec : ∀ v, 0 < v → v < st.numNodes →
    st.parent.getD v 0 < v ∧ st.nodeStr S' (st.parent.getD v 0) = (st.nodeStr S' v).dropLast
  childCount_spec : ∀ v < st.numNodes,
    st.childCount.getD v 0 =
      ((List.range st.numNodes).filter fun c => 0 < c && st.parent.getD c 0 == v).length
  firstChild_spec : ∀ v < st.numNodes, 0 < st.childCount.getD v 0 →
    v < st.firstChild.getD v 0 ∧ st.firstChild.getD v 0 < st.numNodes ∧
    st.parent.getD (st.firstChild.getD v 0) 0 = v
  strId_spec : ∀ v < st.numNodes, ∀ i,
    st.strId.getD v none = some i ↔ i ∈ done ∧ st.nodeStr S' v = S'.getD i []
  revPos_spec : ∀ i ∈ done, ∀ hi : i < S'.length, ∀ m, 1 ≤ m → m ≤ S'[i].length →
    let p := (blockStarts 0 S')[i]'(by rw [blockStarts_length]; exact hi) + (S'[i].length - m)
    st.revPosToNode.getD p 0 < st.numNodes ∧
      st.nodeStr S' (st.revPosToNode.getD p 0) = S'[i].take m

/-- Helper: `List.getD` equals `List.getElem` when in bounds. -/
theorem list_getD_eq {α : Type*} (L : List α) (i : ℕ) (d : α) (hi : i < L.length) :
    L.getD i d = L[i] := by
  simp [List.getD, hi]

/-- Helper: `Array.getD` equals `Array.getElem` when in bounds. -/
theorem array_getD_eq {α : Type*} (a : Array α) (i : ℕ) (d : α) (hi : i < a.size) :
    a.getD i d = a[i] := by
  simp [Array.getD, hi]

/-- Helper: `Array.getD` on `a.push x` at index `i < a.size`. -/
theorem array_getD_push_lt {α : Type*} (a : Array α) (x d : α) {i : ℕ} (hi : i < a.size) :
    (a.push x).getD i d = a.getD i d := by
  rw [array_getD_eq (a.push x) i d (by simp; omega), array_getD_eq a i d hi]
  exact Array.getElem_push_lt hi

/-- Helper: `Array.getD` on `a.push x` at index `a.size`. -/
theorem array_getD_push_eq {α : Type*} (a : Array α) (x d : α) :
    (a.push x).getD a.size d = x := by
  simp [Array.getD]

/-- Helper: `Array.getD` on `a.set! j x` at `j < a.size`. -/
theorem array_getD_setIfInBounds_self {α : Type*} (a : Array α) (j : ℕ) (x d : α)
    (hj : j < a.size) : (a.set! j x).getD j d = x := by
  change (a.setIfInBounds j x).getD j d = x
  rw [array_getD_eq (a.setIfInBounds j x) j d (by rw [Array.size_setIfInBounds]; exact hj)]
  unfold Array.setIfInBounds
  simp only [hj, ↓reduceDIte, Array.getElem_set_self]

/-- Helper: `Array.getD` on `a.set! j x` at `i ≠ j`. -/
theorem array_getD_setIfInBounds_ne {α : Type*} (a : Array α) (j i : ℕ) (x d : α)
    (hne : j ≠ i) : (a.set! j x).getD i d = a.getD i d := by
  change (a.setIfInBounds j x).getD i d = a.getD i d
  unfold Array.setIfInBounds
  split_ifs with hj
  · by_cases hi : i < a.size
    · rw [array_getD_eq (a.set j x hj) i d (by simp only [Array.size_set]; exact hi),
        array_getD_eq a i d hi]
      exact Array.getElem_set_ne hj hi hne
    · simp only [Array.getD, Array.size_set, hi, ↓reduceDIte]
  · rfl

private theorem copySharedPrefix_spec (prevPath : Array ℕ) (startPos sLen L : ℕ)
    (k : ℕ) (revMap : Array ℕ) (hk : k ≤ L) (hL : L ≤ sLen)
    (hsz_rm : startPos + sLen < revMap.size) (cost : ℕ) :
    let (np, rm, c) := copySharedPrefix prevPath startPos sLen L k #[] revMap cost
    np.size = k + 1 ∧
    (∀ m ≤ k, np.getD m 0 = prevPath.getD m 0) ∧
    rm.size = revMap.size ∧
    (∀ m, 1 ≤ m → m ≤ k → rm.getD (startPos + (sLen - m)) 0 = prevPath.getD m 0) ∧
    (∀ p, (∀ m, 1 ≤ m → m ≤ k → p ≠ startPos + (sLen - m)) → rm.getD p 0 = revMap.getD p 0) ∧
    c = cost + (k + 1) := by
  induction k with
  | zero =>
    unfold copySharedPrefix
    refine ⟨by simp, fun m hm => by
      have : m = 0 := by omega
      subst this; simp [Array.getD], rfl, fun m h1 h2 => by omega, fun _ _ => rfl, rfl⟩
  | succ k' ih =>
    have hrec := ih (by omega)
    unfold copySharedPrefix
    rcases hcp : copySharedPrefix prevPath startPos sLen L k' #[] revMap cost with ⟨np, rm, c⟩
    rw [hcp] at hrec
    obtain ⟨hnp_sz, hnp_get, hrm_sz, hrm_set, hrm_other, hc⟩ := hrec
    dsimp only
    have hidx_lt : startPos + (sLen - (k' + 1)) < rm.size := by omega
    refine ⟨by simp [hnp_sz], fun m hm => ?_, by simp [Array.size_setIfInBounds, hrm_sz],
      fun m hm1 hm2 => ?_, fun p hp => ?_, by omega⟩
    · by_cases hmk : m ≤ k'
      · rw [array_getD_push_lt np _ 0 (by omega)]
        exact hnp_get m hmk
      · have heq : m = k' + 1 := by omega
        subst heq
        simpa [hnp_sz] using array_getD_push_eq np (prevPath.getD (k' + 1) 0) 0
    · by_cases hmk : m = k' + 1
      · subst hmk
        exact array_getD_setIfInBounds_self rm _ _ 0 hidx_lt
      · have hne : startPos + (sLen - (k' + 1)) ≠ startPos + (sLen - m) := by omega
        rw [array_getD_setIfInBounds_ne rm _ _ _ 0 hne]
        exact hrm_set m hm1 (by omega)
    · have hne : startPos + (sLen - (k' + 1)) ≠ p := (hp (k' + 1) (by omega) le_rfl).symm
      rw [array_getD_setIfInBounds_ne rm _ _ _ 0 hne]
      exact hrm_other p fun m h1 h2 => hp m h1 (by omega)

private theorem allocNewTrieNodes_spec (S' : List (List ℕ)) (done : List ℕ)
    (L strIdx : ℕ) (hstr_lt : strIdx < S'.length) (hstr_not_done : strIdx ∉ done)
    (hstr_nonempty : 0 < S'[strIdx].length)
    (_hdone_lt : ∀ j ∈ done, j < S'.length)
    (hnew : ∀ m, L < m → m ≤ S'[strIdx].length →
      ∀ j ∈ done, ¬ S'[strIdx].take m <+: S'.getD j [])
    (rem m cur : ℕ) (st : LinTrieState) (path : Array ℕ)
    (hL_lt : L < m) (hrem_eq : m - 1 + rem = S'[strIdx].length)
    (hcur_lt : cur < st.numNodes) (hpath_sz : path.size = m)
    (hpath_get : ∀ r < m, path.getD r 0 < st.numNodes ∧
      st.nodeStr S' (path.getD r 0) = S'[strIdx].take r)
    (hcur_eq : path.getD (m - 1) 0 = cur)
    (hinv_base :
      0 < st.numNodes ∧ st.parent.size = st.numNodes ∧ st.depth.size = st.numNodes ∧
      st.rep.size = st.numNodes ∧ st.childCount.size = st.numNodes ∧
      st.firstChild.size = st.numNodes ∧ st.strId.size = st.numNodes ∧
      st.revPosToNode.size = totalLen S' + S'.length ∧
      st.depth.getD 0 0 = 0 ∧ st.strId.getD 0 none = none ∧
      (∀ v, 0 < v → v < st.numNodes →
        let p := st.rep.getD v (0, 0)
        (p.1 ∈ done ∨ p.1 = strIdx) ∧ p.1 < S'.length ∧ 1 ≤ p.2 ∧ p.2 ≤ (S'.getD p.1 []).length) ∧
      (∀ v < st.numNodes, st.depth.getD v 0 = (st.nodeStr S' v).length) ∧
      (∀ v < st.numNodes, st.nodeStr S' v = [] ∨
        (∃ i ∈ done, st.nodeStr S' v <+: S'.getD i []) ∨
        ∃ r, 1 ≤ r ∧ r < m ∧ st.nodeStr S' v = S'[strIdx].take r) ∧
      (∀ w, (w = [] ∨ (∃ i ∈ done, w <+: S'.getD i []) ∨
          ∃ r, 1 ≤ r ∧ r < m ∧ w = S'[strIdx].take r) →
        ∃ v < st.numNodes, st.nodeStr S' v = w) ∧
      (∀ u < st.numNodes, ∀ v < st.numNodes, st.nodeStr S' u = st.nodeStr S' v → u = v) ∧
      (∀ v, 0 < v → v < st.numNodes →
        st.parent.getD v 0 < v ∧ st.nodeStr S' (st.parent.getD v 0) = (st.nodeStr S' v).dropLast) ∧
      (∀ v < st.numNodes, st.childCount.getD v 0 =
        ((List.range st.numNodes).filter fun c => 0 < c && st.parent.getD c 0 == v).length) ∧
      (∀ v < st.numNodes, 0 < st.childCount.getD v 0 →
        v < st.firstChild.getD v 0 ∧ st.firstChild.getD v 0 < st.numNodes ∧
        st.parent.getD (st.firstChild.getD v 0) 0 = v) ∧
      (∀ v < st.numNodes, ∀ i,
        st.strId.getD v none = some i ↔
          (i ∈ done ∧ st.nodeStr S' v = S'.getD i []) ∨
          (i = strIdx ∧ S'[strIdx].length < m ∧ st.nodeStr S' v = S'[strIdx])) ∧
      (∀ i ∈ done, ∀ hi : i < S'.length, ∀ r, 1 ≤ r → r ≤ S'[i].length →
        let p := (blockStarts 0 S')[i]'(by rw [blockStarts_length]; exact hi) + (S'[i].length - r)
        st.revPosToNode.getD p 0 < st.numNodes ∧
          st.nodeStr S' (st.revPosToNode.getD p 0) = S'[i].take r) ∧
      (∀ r, 1 ≤ r → r < m →
        let p := (blockStarts 0 S')[strIdx]'(by rw [blockStarts_length]; exact hstr_lt) +
          (S'[strIdx].length - r)
        st.revPosToNode.getD p 0 < st.numNodes ∧
          st.nodeStr S' (st.revPosToNode.getD p 0) = S'[strIdx].take r)) :
    let startPos := (blockStarts 0 S')[strIdx]'(by rw [blockStarts_length]; exact hstr_lt)
    let (st', path') := allocNewTrieNodes strIdx startPos S'[strIdx].length rem m cur st path
    LinTrieInv S' (strIdx :: done) st' ∧
    path'.size = S'[strIdx].length + 1 ∧
    (∀ r ≤ S'[strIdx].length, path'.getD r 0 < st'.numNodes ∧
      st'.nodeStr S' (path'.getD r 0) = S'[strIdx].take r) ∧
    st'.cost = st.cost + 2 * rem := by
  induction rem generalizing m cur st path with
  | zero =>
    obtain ⟨hpos, hpar_sz, hdep_sz, hrep_sz, hcc_sz, hfc_sz, hsid_sz, hrev_sz, hdep0, hsid0,
      hrep_v, hdep_eq, hmem, hsurj, hinj, hpar, hcc, hfc, hsid, hrev_done, hrev_str⟩ := hinv_base
    have hm_eq : m = S'[strIdx].length + 1 := by omega
    dsimp only [allocNewTrieNodes]
    refine ⟨?_, by omega, fun r hr => hpath_get r (by omega), by omega⟩
    refine {
      numNodes_pos := hpos
      parent_sz := hpar_sz
      depth_sz := hdep_sz
      rep_sz := hrep_sz
      childCount_sz := hcc_sz
      firstChild_sz := hfc_sz
      strId_sz := hsid_sz
      revPos_sz := hrev_sz
      root_depth := hdep0
      root_strId := hsid0
      rep_valid := fun v hv1 hv2 => by
        have h := hrep_v v hv1 hv2
        refine ⟨?_, h.2.1, h.2.2.1, h.2.2.2⟩
        rcases h.1 with hd | heq
        · exact List.mem_cons_of_mem _ hd
        · exact heq ▸ List.mem_cons_self
      depth_eq := hdep_eq
      mem_done := fun v hv => by
        rcases hmem v hv with h0 | ⟨i, hi, hp⟩ | ⟨r, _, hr2, hstr⟩
        · exact Or.inl h0
        · exact Or.inr ⟨i, List.mem_cons_of_mem _ hi, hp⟩
        · exact Or.inr ⟨strIdx, List.mem_cons_self, by
            rw [hstr, list_getD_eq S' strIdx [] hstr_lt]; exact List.take_prefix r _⟩
      surj_done := fun w hw => by
        apply hsurj w
        rcases hw with h0 | ⟨i, hi, hp⟩
        · exact Or.inl h0
        · rcases List.mem_cons.mp hi with hi_eq | hid
          · rw [hi_eq, list_getD_eq S' strIdx [] hstr_lt] at hp
            by_cases hw0 : w = []
            · exact Or.inl hw0
            · right; right
              refine ⟨w.length, List.length_pos_of_ne_nil hw0, by
                have := hp.length_le; omega, ?_⟩
              rcases hp with ⟨t, ht⟩
              rw [← ht, List.take_left]
          · exact Or.inr (Or.inl ⟨i, hid, hp⟩)
      str_inj := hinj
      parent_spec := hpar
      childCount_spec := hcc
      firstChild_spec := hfc
      strId_spec := fun v hv i => by
        rw [hsid v hv i]
        constructor
        · rintro (⟨hd, heq⟩ | ⟨hi_eq, _, heq⟩)
          · exact ⟨List.mem_cons_of_mem _ hd, heq⟩
          · rw [hi_eq]; exact ⟨List.mem_cons_self, by rwa [list_getD_eq S' strIdx [] hstr_lt]⟩
        · rintro ⟨hi, heq⟩
          rcases List.mem_cons.mp hi with hi_eq | hd
          · rw [hi_eq] at heq ⊢
            right; exact ⟨rfl, by omega, by rwa [list_getD_eq S' strIdx [] hstr_lt] at heq⟩
          · left; exact ⟨hd, heq⟩
      revPos_spec := fun i hi hi_lt r hr1 hr2 => by
        rcases List.mem_cons.mp hi with rfl | hd
        · exact hrev_str r hr1 (by omega)
        · exact hrev_done i hd hi_lt r hr1 hr2
    }
  | succ rem' ih =>
    obtain ⟨hpos, hpar_sz, hdep_sz, hrep_sz, hcc_sz, hfc_sz, hsid_sz, hrev_sz, hdep0, hsid0,
      hrep_v, hdep_eq, hmem, hsurj, hinj, hpar, hcc, hfc, hsid, hrev_done, hrev_str⟩ := hinv_base
    set startPos := (blockStarts 0 S')[strIdx]'(by rw [blockStarts_length]; exact hstr_lt)
    set vNew := st.numNodes
    set st1 : LinTrieState := {
      numNodes := vNew + 1
      parent := st.parent.push cur
      depth := st.depth.push m
      rep := st.rep.push (strIdx, m)
      childCount := (st.childCount.set! cur (st.childCount.getD cur 0 + 1)).push 0
      firstChild := (st.firstChild.set! cur vNew).push 0
      strId := st.strId.push (if m = S'[strIdx].length then some strIdx else none)
      revPosToNode := st.revPosToNode.set! (startPos + (S'[strIdx].length - m)) vNew
      cost := st.cost + 2
    }
    have hstr1_old : ∀ u < vNew, st1.nodeStr S' u = st.nodeStr S' u := by
      intro u hu
      unfold LinTrieState.nodeStr
      split_ifs with hu0
      · rfl
      · have hrep_u : st1.rep.getD u (0, 0) = st.rep.getD u (0, 0) :=
          array_getD_push_lt st.rep _ _ (by omega)
        rw [hrep_u]
    have hstr1_new : st1.nodeStr S' vNew = S'[strIdx].take m := by
      unfold LinTrieState.nodeStr
      have hne0 : vNew ≠ 0 := by omega
      simp only [hne0, ↓reduceIte]
      have hrep_n : st1.rep.getD vNew (0, 0) = (strIdx, m) := by
        simpa [st1, hrep_sz] using array_getD_push_eq st.rep (strIdx, m) (0, 0)
      rw [hrep_n, list_getD_eq S' strIdx [] hstr_lt]
    have hnew_fresh : ∀ u < vNew, st.nodeStr S' u ≠ S'[strIdx].take m := by
      intro u hu heq
      rcases hmem u hu with h0 | ⟨j, hj, hpref⟩ | ⟨r, _, hr2, hr_eq⟩
      · have := congrArg List.length (h0.symm.trans heq)
        simp only [List.length_nil, List.length_take] at this
        omega
      · exact hnew m hL_lt (by omega) j hj (heq ▸ hpref)
      · have := congrArg List.length (hr_eq.symm.trans heq)
        simp only [List.length_take] at this
        omega
    have hm_le : m ≤ S'[strIdx].length := by omega
    have hidx_lt : startPos + (S'[strIdx].length - m) < st.revPosToNode.size := by
      have := blockStarts_getElem_add_le 0 S' strIdx hstr_lt
      omega
    have hpar1_old : ∀ c < vNew, st1.parent.getD c 0 = st.parent.getD c 0 := fun c hc =>
      array_getD_push_lt st.parent _ _ (by omega)
    have hpar1_new : st1.parent.getD vNew 0 = cur := by
      simpa [st1, hpar_sz] using array_getD_push_eq st.parent cur 0
    have hrec := ih (m + 1) vNew st1 (path.push vNew) (by omega) (by omega) (by simp [st1])
      (by simp [hpath_sz]) (fun r hr => by
        by_cases hrm : r < m
        · have hget := array_getD_push_lt path vNew 0 (i := r) (by omega)
          rw [hget, hstr1_old _ (hpath_get r hrm).1]
          exact ⟨by have := (hpath_get r hrm).1; dsimp only [st1]; omega, (hpath_get r hrm).2⟩
        · have hreq : r = m := by omega
          subst r
          have hget : (path.push vNew).getD m 0 = vNew := by
            simpa [hpath_sz] using array_getD_push_eq path vNew 0
          rw [hget, hstr1_new]
          exact ⟨by simp [st1], rfl⟩)
      (by simpa [hpath_sz] using array_getD_push_eq path vNew 0)
      ⟨by simp [st1], by simp [st1, hpar_sz], by simp [st1, hdep_sz], by simp [st1, hrep_sz],
        by simp [st1, Array.size_setIfInBounds, hcc_sz],
        by simp [st1, Array.size_setIfInBounds, hfc_sz],
        by simp [st1, hsid_sz], by simp [st1, Array.size_setIfInBounds, hrev_sz],
        by simpa [st1] using (array_getD_push_lt st.depth m 0 (by omega)).trans hdep0,
        by simpa [st1] using (array_getD_push_lt st.strId _ none (by omega)).trans hsid0,
        fun v hv1 hv2 => by
          by_cases hvo : v < vNew
          · have hget : st1.rep.getD v (0, 0) = st.rep.getD v (0, 0) :=
              array_getD_push_lt st.rep _ _ (by omega)
            rw [hget]; exact hrep_v v hv1 hvo
          · have hveq : v = vNew := by simp only [st1] at hv2; omega
            subst hveq
            have hget : st1.rep.getD vNew (0, 0) = (strIdx, m) := by
              simpa [st1, hrep_sz] using array_getD_push_eq st.rep (strIdx, m) (0, 0)
            dsimp only
            rw [hget, list_getD_eq S' strIdx [] hstr_lt]
            exact ⟨Or.inr rfl, hstr_lt, by omega, hm_le⟩,
        fun v hv => by
          by_cases hvo : v < vNew
          · rw [hstr1_old v hvo]
            exact (array_getD_push_lt st.depth m 0 (by omega)).trans (hdep_eq v hvo)
          · have hveq : v = vNew := by simp only [st1] at hv; omega
            subst hveq
            rw [hstr1_new, List.length_take, Nat.min_eq_left hm_le]
            simpa [st1, hdep_sz] using array_getD_push_eq st.depth m 0,
        fun v hv => by
          by_cases hvo : v < vNew
          · rw [hstr1_old v hvo]
            rcases hmem v hvo with h0 | h1 | ⟨r, hr1, hr2, hr3⟩
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨r, hr1, by omega, hr3⟩)
          · have hveq : v = vNew := by simp only [st1] at hv; omega
            subst hveq
            exact Or.inr (Or.inr ⟨m, by omega, by omega, hstr1_new⟩),
        fun w hw => by
          rcases hw with h0 | h1 | ⟨r, hr1, hr2, hr3⟩
          · obtain ⟨v, hv, hvs⟩ := hsurj w (Or.inl h0)
            exact ⟨v, by simp [st1]; omega, (hstr1_old v hv).trans hvs⟩
          · obtain ⟨v, hv, hvs⟩ := hsurj w (Or.inr (Or.inl h1))
            exact ⟨v, by simp [st1]; omega, (hstr1_old v hv).trans hvs⟩
          · by_cases hrm : r < m
            · obtain ⟨v, hv, hvs⟩ := hsurj w (Or.inr (Or.inr ⟨r, hr1, hrm, hr3⟩))
              exact ⟨v, by simp [st1]; omega, (hstr1_old v hv).trans hvs⟩
            · have hreq : r = m := by omega
              subst hreq
              exact ⟨vNew, by simp [st1], hstr1_new.trans hr3.symm⟩,
        fun u hu v hv heq => by
          by_cases huo : u < vNew <;> by_cases hvo : v < vNew
          · rw [hstr1_old u huo, hstr1_old v hvo] at heq
            exact hinj u huo v hvo heq
          · have hveq : v = vNew := by simp only [st1] at hv; omega
            subst hveq
            rw [hstr1_old u huo, hstr1_new] at heq
            exact absurd heq (hnew_fresh u huo)
          · have hueq : u = vNew := by simp only [st1] at hu; omega
            subst hueq
            rw [hstr1_new, hstr1_old v hvo] at heq
            exact absurd heq.symm (hnew_fresh v hvo)
          · simp only [st1] at hu hv; omega,
        fun v hv1 hv2 => by
          by_cases hvo : v < vNew
          · rw [hpar1_old v hvo]
            have hpo := hpar v hv1 hvo
            rw [hstr1_old _ (by omega), hstr1_old v hvo]
            exact hpo
          · have hveq : v = vNew := by simp only [st1] at hv2; omega
            subst hveq
            rw [hpar1_new, hstr1_old cur hcur_lt, hstr1_new]
            refine ⟨hcur_lt, ?_⟩
            have hcur_str := (hpath_get (m - 1) (by omega)).2
            rw [hcur_eq] at hcur_str
            rw [hcur_str]
            have hdl : (S'[strIdx].take m).dropLast = S'[strIdx].take (m - 1) := by
              rw [List.dropLast_eq_take, List.length_take, Nat.min_eq_left hm_le, List.take_take]
              simp
            exact hdl.symm,
        fun v hv => by
          have hfilt_eq : ((List.range (vNew + 1)).filter fun c =>
              0 < c && st1.parent.getD c 0 == v) =
              ((List.range vNew).filter fun c => 0 < c && st.parent.getD c 0 == v) ++
                if cur = v then [vNew] else [] := by
            rw [List.range_succ, List.filter_append]
            congr 1
            · refine List.filter_congr fun c hc => ?_
              rw [hpar1_old c (List.mem_range.mp hc)]
            · simp only [List.filter_cons, List.filter_nil, hpar1_new,
                show 0 < vNew by omega, decide_true, Bool.true_and]
              by_cases hcv : cur = v
              · simp [hcv]
              · simp [hcv]
          rw [show st1.numNodes = vNew + 1 from rfl, hfilt_eq, List.length_append]
          by_cases hvo : v < vNew
          · have hcc_set : st1.childCount.getD v 0 =
                (st.childCount.set! cur (st.childCount.getD cur 0 + 1)).getD v 0 :=
              array_getD_push_lt _ 0 0
                (by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hcc_sz]; exact hvo)
            rw [hcc_set]
            by_cases hcv : cur = v
            · subst hcv
              rw [array_getD_setIfInBounds_self _ _ _ _ (by omega), hcc cur hcur_lt]
              simp
            · rw [array_getD_setIfInBounds_ne _ _ _ _ _ hcv, hcc v hvo]
              simp [hcv]
          · have hveq : v = vNew := by simp only [st1] at hv; omega
            subst hveq
            have hcc_n : st1.childCount.getD vNew 0 = 0 := by
              have hsz : (st.childCount.set! cur (st.childCount.getD cur 0 + 1)).size = vNew := by
                simp [Array.size_setIfInBounds, hcc_sz]
              have h1 := array_getD_push_eq
                (st.childCount.set! cur (st.childCount.getD cur 0 + 1)) 0 0
              rw [hsz] at h1; exact h1
            have hne : cur ≠ vNew := by omega
            have hfilt0 : ((List.range vNew).filter fun c =>
                0 < c && st.parent.getD c 0 == vNew) = [] := by
              refine List.filter_eq_nil_iff.mpr fun c hc => ?_
              have hc_lt := List.mem_range.mp hc
              by_cases hc0 : 0 < c
              · have := (hpar c hc0 hc_lt).1
                have hne_p : st.parent.getD c 0 ≠ vNew := by omega
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
                exact fun h => hne_p h.2
              · simp [hc0]
            rw [hcc_n, hfilt0]; simp [hne],
        fun v hv hcc_pos => by
          by_cases hvo : v < vNew
          · have hfc_set : st1.firstChild.getD v 0 = (st.firstChild.set! cur vNew).getD v 0 :=
              array_getD_push_lt _ 0 0
                (by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hfc_sz]; exact hvo)
            rw [hfc_set]
            by_cases hcv : cur = v
            · subst hcv
              rw [array_getD_setIfInBounds_self _ _ _ _ (by omega)]
              exact ⟨hcur_lt, by simp [st1], hpar1_new⟩
            · rw [array_getD_setIfInBounds_ne _ _ _ _ _ hcv]
              have hcc_old : st1.childCount.getD v 0 = st.childCount.getD v 0 := by
                rw [array_getD_push_lt _ 0 0 (by
                  rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hcc_sz]; exact hvo)]
                exact array_getD_setIfInBounds_ne _ _ _ _ _ hcv
              rw [hcc_old] at hcc_pos
              obtain ⟨h1, h2, h3⟩ := hfc v hvo hcc_pos
              exact ⟨h1, by dsimp only [st1]; omega, (hpar1_old _ h2).trans h3⟩
          · have hveq : v = vNew := by simp only [st1] at hv; omega
            subst hveq
            have hsz : (st.childCount.set! cur (st.childCount.getD cur 0 + 1)).size = vNew := by
              simp [Array.size_setIfInBounds, hcc_sz]
            have hcc_n : st1.childCount.getD vNew 0 = 0 := by
              have h1 := array_getD_push_eq
                (st.childCount.set! cur (st.childCount.getD cur 0 + 1)) 0 0
              rw [hsz] at h1; exact h1
            omega,
        fun v hv i => by
          by_cases hvo : v < vNew
          · rw [array_getD_push_lt st.strId _ none (by omega), hstr1_old v hvo, hsid v hvo i]
            constructor
            · rintro (h | ⟨hi_eq, hlt, _⟩)
              · exact Or.inl h
              · omega
            · rintro (h | ⟨hi_eq, hlt, heq⟩)
              · exact Or.inl h
              · exfalso
                have hm_eq' : m = S'[strIdx].length := by omega
                have htake : S'[strIdx].take m = S'[strIdx] := by rw [hm_eq', List.take_length]
                exact hnew_fresh v hvo (heq.trans htake.symm)
          · have hveq : v = vNew := by simp only [st1] at hv; omega
            subst hveq
            have hget : st1.strId.getD vNew none =
                (if m = S'[strIdx].length then some strIdx else none) := by
              simpa [st1, hsid_sz] using array_getD_push_eq st.strId
                (if m = S'[strIdx].length then some strIdx else none) none
            rw [hget, hstr1_new]
            split_ifs with hmeq
            · have htake : S'[strIdx].take m = S'[strIdx] := by rw [hmeq, List.take_length]
              rw [htake]
              simp only [Option.some.injEq]
              constructor
              · intro heq; subst i; exact Or.inr ⟨rfl, by omega, trivial⟩
              · rintro (⟨hd, heq⟩ | ⟨hi_eq, _, _⟩)
                · exact absurd (by rw [htake]; exact heq ▸ List.prefix_rfl)
                    (hnew m hL_lt hm_le i hd)
                · exact hi_eq.symm
            · simp only [false_iff]
              rintro (⟨hd, heq⟩ | ⟨_, hlt, _⟩)
              · exact hnew m hL_lt hm_le i hd (heq ▸ List.prefix_rfl)
              · omega,
        fun i hi hi_lt r hr1 hr2 => by
          set pi := (blockStarts 0 S')[i]'(by rw [blockStarts_length]; exact hi_lt) +
            (S'[i].length - r)
          have hne_p : startPos + (S'[strIdx].length - m) ≠ pi := by
            have hij : i ≠ strIdx := fun h => hstr_not_done (h ▸ hi)
            rcases lt_or_gt_of_ne hij with hlt | hgt
            · have := blockStarts_mono 0 S' i strIdx hi_lt hstr_lt hlt; omega
            · have := blockStarts_mono 0 S' strIdx i hstr_lt hi_lt hgt; omega
          have hget : st1.revPosToNode.getD pi 0 = st.revPosToNode.getD pi 0 :=
            array_getD_setIfInBounds_ne _ _ _ _ _ hne_p
          change st1.revPosToNode.getD pi 0 < st1.numNodes ∧
            st1.nodeStr S' (st1.revPosToNode.getD pi 0) = S'[i].take r
          rw [hget]
          obtain ⟨h1, h2⟩ := hrev_done i hi hi_lt r hr1 hr2
          change st.revPosToNode.getD pi 0 < vNew at h1
          exact ⟨by dsimp only [st1]; omega, (hstr1_old _ h1).trans h2⟩,
        fun r hr1 hr2 => by
          by_cases hrm : r < m
          · have hne_p : startPos + (S'[strIdx].length - m) ≠
                startPos + (S'[strIdx].length - r) := by omega
            have hget : st1.revPosToNode.getD (startPos + (S'[strIdx].length - r)) 0 =
                st.revPosToNode.getD (startPos + (S'[strIdx].length - r)) 0 :=
              array_getD_setIfInBounds_ne _ _ _ _ _ hne_p
            change st1.revPosToNode.getD (startPos + (S'[strIdx].length - r)) 0 < st1.numNodes ∧
              st1.nodeStr S' (st1.revPosToNode.getD (startPos + (S'[strIdx].length - r)) 0) =
                S'[strIdx].take r
            rw [hget]
            obtain ⟨h1, h2⟩ := hrev_str r hr1 hrm
            exact ⟨by dsimp only [st1]; omega, (hstr1_old _ h1).trans h2⟩
          · have hreq : r = m := by omega
            subst r
            have hget : st1.revPosToNode.getD (startPos + (S'[strIdx].length - m)) 0 = vNew :=
              array_getD_setIfInBounds_self _ _ _ _ hidx_lt
            change st1.revPosToNode.getD (startPos + (S'[strIdx].length - m)) 0 < st1.numNodes ∧
              st1.nodeStr S' (st1.revPosToNode.getD (startPos + (S'[strIdx].length - m)) 0) =
                S'[strIdx].take m
            rw [hget, hstr1_new]
            exact ⟨by simp [st1], rfl⟩⟩
    unfold allocNewTrieNodes
    dsimp only at hrec ⊢
    rcases ha : allocNewTrieNodes strIdx startPos S'[strIdx].length rem' (m + 1) vNew st1
      (path.push vNew) with ⟨st', path'⟩
    rw [ha] at hrec
    have hst1_c : st1.cost = st.cost + 2 := rfl
    exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, by omega⟩

/-- Full specification of `buildLinearTrie`. -/
theorem buildLinearTrie_spec (S' : List (List ℕ)) (ord : List ℕ)
    (hnonempty : ∀ s ∈ S', 0 < s.length)
    (hperm : ord.Perm (List.range S'.length))
    (hlex : ord.Pairwise (fun i j =>
      ∃ (hi : i < S'.length) (hj : j < S'.length), List.Lex (· < ·) S'[i] S'[j])) :
    let st := buildLinearTrie S' ord
    0 < st.numNodes ∧
    st.parent.size = st.numNodes ∧
    st.depth.size = st.numNodes ∧
    st.rep.size = st.numNodes ∧
    st.childCount.size = st.numNodes ∧
    st.firstChild.size = st.numNodes ∧
    st.strId.size = st.numNodes ∧
    st.revPosToNode.size = totalLen S' + S'.length ∧
    st.nodeStr S' 0 = [] ∧
    (∀ v, 0 < v → v < st.numNodes →
      let p := st.rep.getD v (0, 0)
      p.1 < S'.length ∧ 1 ≤ p.2 ∧ p.2 ≤ (S'.getD p.1 []).length) ∧
    (∀ v < st.numNodes, st.depth.getD v 0 = (st.nodeStr S' v).length) ∧
    (∀ v < st.numNodes, st.nodeStr S' v = [] ∨ IsNode S' (st.nodeStr S' v)) ∧
    (∀ w, IsNode S' w → ∃ v < st.numNodes, st.nodeStr S' v = w) ∧
    (∀ u < st.numNodes, ∀ v < st.numNodes, st.nodeStr S' u = st.nodeStr S' v → u = v) ∧
    (∀ v, 0 < v → v < st.numNodes →
      st.parent.getD v 0 < v ∧ st.nodeStr S' (st.parent.getD v 0) = (st.nodeStr S' v).dropLast) ∧
    (∀ v < st.numNodes,
      st.childCount.getD v 0 =
        ((List.range st.numNodes).filter fun c => 0 < c && st.parent.getD c 0 == v).length) ∧
    (∀ v < st.numNodes, 0 < st.childCount.getD v 0 →
      v < st.firstChild.getD v 0 ∧ st.firstChild.getD v 0 < st.numNodes ∧
      st.parent.getD (st.firstChild.getD v 0) 0 = v) ∧
    (∀ v < st.numNodes, ∀ i,
      st.strId.getD v none = some i ↔ i < S'.length ∧ st.nodeStr S' v = S'.getD i []) ∧
    (∀ i (hi : i < S'.length) m, 1 ≤ m → m ≤ S'[i].length →
      let p := (blockStarts 0 S')[i]'(by rw [blockStarts_length]; exact hi) + (S'[i].length - m)
      st.revPosToNode.getD p 0 < st.numNodes ∧
        st.nodeStr S' (st.revPosToNode.getD p 0) = S'[i].take m) ∧
    st.cost ≤ 2 * totalLen S' + 2 * S'.length + 1 := by
  have haux : ∀ (rem done : List ℕ) (prevStr : List ℕ) (prevPath : Array ℕ) (st : LinTrieState),
      (done.reverse ++ rem).Nodup →
      (∀ x ∈ done, x < S'.length) →
      (∀ x ∈ rem, x < S'.length) →
      (done.reverse ++ rem).Pairwise (fun i j =>
        ∃ (hi : i < S'.length) (hj : j < S'.length), List.Lex (· < ·) S'[i] S'[j]) →
      (done = [] → prevStr = []) →
      (∀ hne : done ≠ [], prevStr = S'.getD (done.head hne) []) →
      prevPath.size = prevStr.length + 1 →
      (∀ r ≤ prevStr.length, prevPath.getD r 0 < st.numNodes ∧
        st.nodeStr S' (prevPath.getD r 0) = prevStr.take r) →
      LinTrieInv S' done st →
      let st' := buildLinearTrieAux S'.toArray (blockStarts 0 S').toArray rem prevStr prevPath st
      LinTrieInv S' (rem.reverse ++ done) st' ∧
      st'.cost = st.cost + (rem.map fun i => 2 * (S'.getD i []).length + 2).sum := by
    intro rem
    induction rem with
    | nil =>
      intro done _ _ st _ _ _ _ _ _ _ _ hinv
      simpa [buildLinearTrieAux] using hinv
    | cons i rest ih =>
      intro done prevStr prevPath st hnd hdone_lt hrem_lt hpw hnil hhead hpsz hpget hinv
      have hi_lt : i < S'.length := hrem_lt i List.mem_cons_self
      have hi_not_done : i ∉ done := by
        intro hmem
        have hnd' := List.nodup_append.mp hnd
        exact hnd'.2.2 i (List.mem_reverse.mpr hmem) i List.mem_cons_self rfl
      have hS_i : S'.toArray.getD i [] = S'[i] := by simp [Array.getD, hi_lt]
      have hst_i : (blockStarts 0 S').toArray.getD i 0 =
          (blockStarts 0 S')[i]'(by rw [blockStarts_length]; exact hi_lt) := by
        simp [Array.getD, blockStarts_length, hi_lt]
      have hdone_lex_i : ∀ j ∈ done, ∃ (hj : j < S'.length), List.Lex (· < ·) S'[j] S'[i] := by
        intro j hj
        have hpw_app := List.pairwise_append.mp hpw
        obtain ⟨hj', _, hlex_ji⟩ := hpw_app.2.2 j (List.mem_reverse.mpr hj) i List.mem_cons_self
        exact ⟨hj', hlex_ji⟩
      set L := listLcpLen prevStr S'[i]
      have hL_le_p : L ≤ prevStr.length := listLcpLen_le_left prevStr S'[i]
      have hL_lt_s : L < S'[i].length := by
        dsimp only [L]
        cases done with
        | nil =>
          rw [hnil rfl]
          simpa [listLcpLen] using hnonempty S'[i] (List.getElem_mem hi_lt)
        | cons last tail =>
          have hps : prevStr = S'.getD last [] := hhead (List.cons_ne_nil _ _)
          obtain ⟨hlast_lt, hlex_li⟩ := hdone_lex_i last List.mem_cons_self
          rw [hps, list_getD_eq S' last [] hlast_lt]
          exact listLcpLen_lt_of_lex hlex_li
      have hL_take : prevStr.take L = S'[i].take L := listLcpLen_take_eq prevStr S'[i]
      have hnew : ∀ m, L < m → m ≤ S'[i].length →
          ∀ j ∈ done, ¬ S'[i].take m <+: S'.getD j [] := by
        intro m hm1 hm2 j hj hpref
        have hj_lt := hdone_lt j hj
        rw [list_getD_eq S' j [] hj_lt] at hpref
        have hm_j : m ≤ S'[j].length := by
          have := hpref.length_le; rw [List.length_take, Nat.min_eq_left hm2] at this; exact this
        have htake_eq : S'[j].take m = S'[i].take m := by
          rcases hpref with ⟨t, ht⟩
          have hlen_t : (S'[i].take m).length = m := by rw [List.length_take, Nat.min_eq_left hm2]
          have := List.take_left' (l₁ := S'[i].take m) (l₂ := t) hlen_t
          exact (congrArg (List.take m) ht.symm).trans this
        cases done with
        | nil => simp at hj
        | cons last tail =>
          have hps : prevStr = S'.getD last [] := hhead (List.cons_ne_nil _ _)
          have hlast_lt := hdone_lt last List.mem_cons_self
          rw [list_getD_eq S' last [] hlast_lt] at hps
          rcases List.mem_cons.mp hj with rfl | hj_tail
          · have := listLcpLen_maximal prevStr S'[i] m (hps ▸ hm_j) hm2 (hps ▸ htake_eq)
            omega
          · have hpw_done : (last :: tail).reverse.Pairwise (fun a b =>
                ∃ (ha : a < S'.length) (hb : b < S'.length), List.Lex (· < ·) S'[a] S'[b]) :=
              (List.pairwise_append.mp hpw).1
            rw [List.reverse_cons] at hpw_done
            have hpw_last := (List.pairwise_append.mp hpw_done).2.2 j
              (List.mem_reverse.mpr hj_tail) last List.mem_cons_self
            obtain ⟨_, _, hlex_jl⟩ := hpw_last
            obtain ⟨_, hlex_li⟩ := hdone_lex_i last List.mem_cons_self
            have hbet := list_lex_prefix_between hlex_jl hlex_li hm_j hm2 htake_eq
            have hmax := listLcpLen_maximal prevStr S'[i] m (hps ▸ hbet.1) hm2
              (by rw [hps, hbet.2, htake_eq])
            omega
      set startPos := (blockStarts 0 S')[i]'(by rw [blockStarts_length]; exact hi_lt)
      have hcp_spec := copySharedPrefix_spec prevPath startPos S'[i].length L L st.revPosToNode
        le_rfl (le_of_lt hL_lt_s)
        (by rw [hinv.revPos_sz]; have := blockStarts_getElem_add_le 0 S' i hi_lt; omega) 0
      rcases hcp : copySharedPrefix prevPath startPos S'[i].length L L #[] st.revPosToNode 0 with
        ⟨np0, rm0, cCopy⟩
      rw [hcp] at hcp_spec
      obtain ⟨hnp0_sz, hnp0_get, hrm0_sz, hrm0_set, hrm0_other, hcCopy⟩ := hcp_spec
      set st0 : LinTrieState := { st with revPosToNode := rm0, cost := st.cost + (L + 1) + cCopy }
      have hst0_str : ∀ v, st0.nodeStr S' v = st.nodeStr S' v := fun _ => rfl
      have halloc := allocNewTrieNodes_spec S' done L i hi_lt hi_not_done
        (hnonempty S'[i] (List.getElem_mem hi_lt)) hdone_lt hnew
        (S'[i].length - L) (L + 1) (prevPath.getD L 0) st0 np0 (by omega) (by omega)
        (hpget L hL_le_p).1 hnp0_sz
        (fun r hr => by
          rw [hnp0_get r (by omega), hst0_str]
          refine ⟨(hpget r (by omega)).1, ?_⟩
          have ht := (hpget r (by omega)).2
          have hrt : prevStr.take r = S'[i].take r := by
            have := congrArg (List.take r) hL_take
            simpa [List.take_take, show min r L = r by omega] using this
          exact ht.trans hrt)
        (hnp0_get L le_rfl)
        ⟨hinv.numNodes_pos, hinv.parent_sz, hinv.depth_sz, hinv.rep_sz, hinv.childCount_sz,
          hinv.firstChild_sz, hinv.strId_sz, hrm0_sz.trans hinv.revPos_sz,
          hinv.root_depth, hinv.root_strId,
          fun v hv1 hv2 => by
            have h := hinv.rep_valid v hv1 hv2
            exact ⟨Or.inl h.1, h.2.1, h.2.2.1, h.2.2.2⟩,
          hinv.depth_eq,
          fun v hv => by
            rcases hinv.mem_done v hv with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1),
          fun w hw => by
            rcases hw with h0 | h1 | ⟨r, _, hr2, hr3⟩
            · exact hinv.surj_done w (Or.inl h0)
            · exact hinv.surj_done w (Or.inr h1)
            · refine ⟨prevPath.getD r 0, (hpget r (by omega)).1, ?_⟩
              have ht := (hpget r (by omega)).2
              have hrt : prevStr.take r = S'[i].take r := by
                have := congrArg (List.take r) hL_take
                simpa [List.take_take, show min r L = r by omega] using this
              exact ht.trans (hrt.trans hr3.symm),
          hinv.str_inj, hinv.parent_spec, hinv.childCount_spec, hinv.firstChild_spec,
          fun v hv j => by
            rw [hinv.strId_spec v hv j]
            exact ⟨Or.inl, fun h => h.elim id fun ⟨_, hlt, _⟩ => by omega⟩,
          fun j hj hj_lt r hr1 hr2 => by
            set pj := (blockStarts 0 S')[j]'(by rw [blockStarts_length]; exact hj_lt) +
              (S'[j].length - r)
            have hnot : ∀ m', 1 ≤ m' → m' ≤ L → pj ≠ startPos + (S'[i].length - m') := by
              intro m' hm1' hm2'
              have hji : j ≠ i := fun h => hi_not_done (h ▸ hj)
              rcases lt_or_gt_of_ne hji with hlt | hgt
              · have := blockStarts_mono 0 S' j i hj_lt hi_lt hlt; omega
              · have := blockStarts_mono 0 S' i j hi_lt hj_lt hgt; omega
            have hget : rm0.getD pj 0 = st.revPosToNode.getD pj 0 := hrm0_other pj hnot
            change rm0.getD pj 0 < st.numNodes ∧ st.nodeStr S' (rm0.getD pj 0) = S'[j].take r
            rw [hget]
            exact hinv.revPos_spec j hj hj_lt r hr1 hr2,
          fun r hr1 hr2 => by
            have hget : rm0.getD (startPos + (S'[i].length - r)) 0 = prevPath.getD r 0 :=
              hrm0_set r hr1 (by omega)
            change rm0.getD (startPos + (S'[i].length - r)) 0 < st.numNodes ∧
              st.nodeStr S' (rm0.getD (startPos + (S'[i].length - r)) 0) = S'[i].take r
            rw [hget]
            refine ⟨(hpget r (by omega)).1, ?_⟩
            have hrt : prevStr.take r = S'[i].take r := by
              have := congrArg (List.take r) hL_take
              simpa [List.take_take, show min r L = r by omega] using this
            exact (hpget r (by omega)).2.trans hrt⟩
      dsimp only at halloc
      rcases ha : allocNewTrieNodes i startPos S'[i].length (S'[i].length - L) (L + 1)
          (prevPath.getD L 0) st0 np0 with ⟨st1, np1⟩
      rw [ha] at halloc
      obtain ⟨hinv1, hnp1_sz, hnp1_get, hcost1⟩ := halloc
      have hrec := ih (i :: done) S'[i] np1 st1
        (by simpa [List.reverse_cons, List.append_assoc] using hnd)
        (fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hi_lt) (hdone_lt x))
        (fun x hx => hrem_lt x (List.mem_cons_of_mem _ hx))
        (by simpa [List.reverse_cons, List.append_assoc] using hpw)
        (fun h => absurd h (List.cons_ne_nil _ _))
        (fun _ => by rw [List.head_cons, list_getD_eq S' i [] hi_lt])
        hnp1_sz hnp1_get hinv1
      unfold buildLinearTrieAux
      simp only [hS_i, hst_i]
      rw [show listLcpLen prevStr S'[i] = L from rfl, hcp]
      dsimp only
      rw [show ({ st with revPosToNode := rm0, cost := st.cost + (L + 1) + cCopy } : LinTrieState) =
          st0 from rfl, ha]
      dsimp only at hrec ⊢
      refine ⟨by simpa [List.reverse_cons, List.append_assoc] using hrec.1, ?_⟩
      rw [hrec.2, hcost1]
      simp only [st0, List.map_cons, List.sum_cons, list_getD_eq S' i [] hi_lt]
      omega
  have hinit_inv : LinTrieInv S' [] {
      numNodes := 1
      parent := #[0]
      depth := #[0]
      rep := #[(0, 0)]
      childCount := #[0]
      firstChild := #[0]
      strId := #[none]
      revPosToNode := Array.replicate (totalLen S' + S'.length) 0
      cost := 1
    } := {
    numNodes_pos := Nat.zero_lt_one
    parent_sz := rfl
    depth_sz := rfl
    rep_sz := rfl
    childCount_sz := rfl
    firstChild_sz := rfl
    strId_sz := rfl
    revPos_sz := by simp
    root_depth := rfl
    root_strId := rfl
    rep_valid := fun v h1 h2 => by dsimp only at h2; omega
    depth_eq := fun v hv => by
      have : v = 0 := by dsimp only at hv; omega
      subst this; rfl
    mem_done := fun v hv => by
      have : v = 0 := by dsimp only at hv; omega
      subst this; left; rfl
    surj_done := fun w hw => by
      rcases hw with rfl | ⟨_, hi, _⟩
      · exact ⟨0, Nat.zero_lt_one, rfl⟩
      · simp at hi
    str_inj := fun u hu v hv _ => by dsimp only at hu hv; omega
    parent_spec := fun v h1 h2 => by dsimp only at h2; omega
    childCount_spec := fun v hv => by
      have : v = 0 := by dsimp only at hv; omega
      subst this; rfl
    firstChild_spec := fun v hv hpos => by
      have : v = 0 := by dsimp only at hv; omega
      subst this; simp [Array.getD] at hpos
    strId_spec := fun v hv i => by
      have : v = 0 := by dsimp only at hv; omega
      subst this; simp [Array.getD]
    revPos_spec := fun _ hi => by simp at hi
  }
  have hrun := haux ord [] [] #[0] _
    (by simpa using hperm.nodup_iff.mpr List.nodup_range)
    (fun _ h => by simp at h)
    (fun x hx => List.mem_range.mp (hperm.subset hx))
    (by simpa using hlex)
    (fun _ => rfl) (fun h => absurd rfl h) rfl
    (fun r hr => by
      have : r = 0 := by simpa using hr
      subst this; exact ⟨Nat.zero_lt_one, rfl⟩)
    hinit_inv
  unfold buildLinearTrie
  set st := buildLinearTrieAux S'.toArray (blockStarts 0 S').toArray ord [] #[0] _
  obtain ⟨hinv, hcost⟩ := hrun
  have hmem_rev : ∀ i, i ∈ ord.reverse ++ [] ↔ i < S'.length := fun i => by
    simp [hperm.mem_iff, List.mem_range]
  have hsum_cost : (ord.map fun i => 2 * (S'.getD i []).length + 2).sum =
      2 * totalLen S' + 2 * S'.length := by
    have hp : (ord.map fun i => 2 * (S'.getD i []).length + 2).Perm
        ((List.range S'.length).map fun i => 2 * (S'.getD i []).length + 2) := hperm.map _
    rw [hp.sum_eq]
    have hmap : ((List.range S'.length).map fun i => 2 * (S'.getD i []).length + 2) =
        S'.map fun s => 2 * s.length + 2 := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      have hi : i < S'.length := by simpa using hi1
      simp only [List.getElem_map, List.getElem_range, list_getD_eq S' i [] hi]
    rw [hmap]
    clear hp hmap hinv hcost haux hinit_inv st hmem_rev hperm hlex hnonempty
    induction S' with
    | nil => simp
    | cons s rest ih => simp [ih]; omega
  refine ⟨hinv.numNodes_pos, hinv.parent_sz, hinv.depth_sz, hinv.rep_sz, hinv.childCount_sz,
    hinv.firstChild_sz, hinv.strId_sz, hinv.revPos_sz, rfl,
    fun v hv1 hv2 => by have h := hinv.rep_valid v hv1 hv2; exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩,
    hinv.depth_eq,
    fun v hv => by
      rcases hinv.mem_done v hv with h0 | ⟨i, hi, hp⟩
      · exact Or.inl h0
      · right
        have hi_lt : i < S'.length := (hmem_rev i).mp hi
        rw [list_getD_eq S' i [] hi_lt] at hp
        exact (isNode_of_mem (List.getElem_mem hi_lt)).of_prefix hp,
    fun w hw => by
      rcases hw with rfl | ⟨s, hs, hp⟩
      · exact ⟨0, hinv.numNodes_pos, rfl⟩
      · rcases List.mem_iff_getElem.mp hs with ⟨i, hi, rfl⟩
        exact hinv.surj_done w (Or.inr ⟨i, (hmem_rev i).mpr hi, by
          rwa [list_getD_eq S' i [] hi]⟩),
    hinv.str_inj, hinv.parent_spec, hinv.childCount_spec, hinv.firstChild_spec,
    fun v hv i => by rw [hinv.strId_spec v hv i, hmem_rev i],
    fun i hi m hm1 hm2 => hinv.revPos_spec i ((hmem_rev i).mpr hi) hi m hm1 hm2,
    by rw [hcost, hsum_cost]; dsimp only; omega⟩


end LinearTrie

end Papers.arxiv_2407_17814
