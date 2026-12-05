module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasuko Matsui, Takeshi Naitoh, Ping Zhan,
   "A first efficient algorithm for enumerating all the extreme points of a bisubmodular
   polyhedron", arXiv:2405.01039, https://arxiv.org/abs/2405.01039. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Nodup

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Abstract Reverse Search Enumeration (Algorithm 1)

This module formalizes Section 2.3 (*Reverse search for enumeration*, Algorithm 1) of
Yasuko Matsui, Takeshi Naitoh, and Ping Zhan, *"A first efficient algorithm for enumerating all
the extreme points of a bisubmodular polyhedron"* (`arXiv:2405.01039`), following Avis and Fukuda.

## Main definitions

* `LocalSearchSystem`: A finite search graph `(V_R, Adj)` equipped with a unique root sink `s`,
  a local search parent map `g : V_R → V_R` inducing a directed spanning tree `T_R`, and a depth
  witness bounded by `maxDepth`.
* `ReverseSearchEvent`: Atomic execution steps (`reverseAccept`, `reverseReject`, `forwardStep`,
  `stop`) of the memoryless iterative state machine.
* `reverseSearchStep`, `reverseSearchIter`: Literal memoryless iterative implementation of
  Algorithm 1 operating on state `(v, idx)` without a recursion stack.
* `dfsEvents`, `reverseSearchTrace`, `reverseSearchOutputs`: Exact DFS trace decomposition and
  emitted vertex list.
* `maxDelayAux`: Exact worst-case cost between any two consecutive outputs (and to termination).

## Main results

* `reverseSearchIter_eq_reverseSearchTrace`: The memoryless iterative loop of Algorithm 1
  executes the exact DFS spanning-tree traversal and terminates at `(root, (adj root).length)`.
* `nodup_reverseSearchOutputs`, `mem_reverseSearchOutputs_iff`: Algorithm 1 outputs every vertex
  of `V_R` exactly once.
* `totalCost_reverseSearchTrace_le`: Total weighted cost bound
  `≤ |V_R| * (Δ * C_rs + C_ft) + C_stop`.
* `maxDelay_reverseSearchTrace_le`: Exact worst-case delay bound
  `≤ maxDepth * (Δ * C_rs + C_ft) + Δ * C_rs + C_stop`.
-/

public section

namespace Papers.arxiv_2405_01039

section AbstractReverseSearch

/-- An abstract local search system `(G_R, {s}, g)` for reverse search (Section 2.3),
representing adjacency via finite duplicate-free lists `adj v` and certifying that `parent`
defines a directed spanning tree rooted at `root` of depth at most `maxDepth`. -/
structure LocalSearchSystem (V : Type*) [DecidableEq V] where
  /-- Finite vertex set `V_R` of the search graph. -/
  verts : Finset V
  /-- Unique sink / root `s ∈ V_R`. -/
  root : V
  /-- The root belongs to `V_R`. -/
  root_mem : root ∈ verts
  /-- Ordered adjacency list `Adj(v)` for each vertex. -/
  adj : V → List V
  /-- Adjacency lists have no duplicates. -/
  adj_nodup : ∀ v ∈ verts, (adj v).Nodup
  /-- Every listed neighbor lies in `V_R`. -/
  adj_subset : ∀ v ∈ verts, ∀ u ∈ adj v, u ∈ verts
  /-- Adjacency lists contain no self-loops. -/
  adj_irrefl : ∀ v ∈ verts, v ∉ adj v
  /-- Local search function `g : V_R → V_R` (fixing `root`). -/
  parent : V → V
  /-- `g` fixes `root`. -/
  parent_root : parent root = root
  /-- For `v ≠ root`, `g(v) ∈ V_R`. -/
  parent_mem : ∀ v ∈ verts, v ≠ root → parent v ∈ verts
  /-- For `v ≠ root`, `v` appears in `Adj(g(v))`. -/
  parent_adj : ∀ v ∈ verts, v ≠ root → v ∈ adj (parent v)
  /-- Tree depth function witnessing acyclicity of `g`. -/
  depth : V → ℕ
  /-- The root has depth `0`. -/
  depth_root : depth root = 0
  /-- Every step along `g` from a non-root vertex strictly decreases depth. -/
  depth_parent_lt : ∀ v ∈ verts, v ≠ root → depth (parent v) < depth v
  /-- Upper bound on the depth of the spanning tree `T_R`. -/
  maxDepth : ℕ
  /-- Every vertex has depth at most `maxDepth`. -/
  depth_le : ∀ v ∈ verts, depth v ≤ maxDepth

variable {V : Type*} [DecidableEq V]

/-- A child `u ∈ adj v` with `parent u = v` cannot equal `root`. -/
theorem LocalSearchSystem.ne_root_of_parent_eq (S : LocalSearchSystem V)
    {v u : V} (hv : v ∈ S.verts) (hu : u ∈ S.adj v) (hp : S.parent u = v) :
    u ≠ S.root := by
  intro hroot
  subst hroot
  rw [S.parent_root] at hp
  subst hp
  exact S.adj_irrefl S.root hv hu

/-- If `u ∈ adj v` has `parent u = v`, then `depth v < depth u`. -/
theorem LocalSearchSystem.depth_lt_of_parent_eq (S : LocalSearchSystem V)
    {v u : V} (hv : v ∈ S.verts) (hu : u ∈ S.adj v) (hp : S.parent u = v) :
    S.depth v < S.depth u := by
  have h1 := S.depth_parent_lt u (S.adj_subset v hv u hu) (S.ne_root_of_parent_eq hv hu hp)
  rwa [hp] at h1

/-- `IsDescendant S v w` holds if `w` lies in the subtree rooted at `v` in the spanning tree
defined by `S.parent`. -/
inductive LocalSearchSystem.IsDescendant (S : LocalSearchSystem V) (v : V) : V → Prop
  | refl (hv : v ∈ S.verts) : S.IsDescendant v v
  | step {w : V} (hw : w ∈ S.verts) (hne : w ≠ S.root)
      (h : S.IsDescendant v (S.parent w)) : S.IsDescendant v w

theorem LocalSearchSystem.IsDescendant.mem_verts {S : LocalSearchSystem V} {v w : V}
    (h : S.IsDescendant v w) : w ∈ S.verts := by
  cases h with
  | refl hv => exact hv
  | step hw _ _ => exact hw

theorem LocalSearchSystem.IsDescendant.depth_le {S : LocalSearchSystem V} {v w : V}
    (h : S.IsDescendant v w) : S.depth v ≤ S.depth w := by
  induction h with
  | refl => exact le_rfl
  | step hw hne _ ih => exact le_trans ih (le_of_lt (S.depth_parent_lt _ hw hne))

theorem LocalSearchSystem.IsDescendant.trans {S : LocalSearchSystem V} {u v w : V}
    (h1 : S.IsDescendant u v) (h2 : S.IsDescendant v w) : S.IsDescendant u w := by
  induction h2 with
  | refl => exact h1
  | step hw hne _ ih => exact .step hw hne ih

theorem LocalSearchSystem.isDescendant_root (S : LocalSearchSystem V) {w : V}
    (hw : w ∈ S.verts) : S.IsDescendant S.root w := by
  suffices ∀ d, ∀ x ∈ S.verts, S.depth x = d → S.IsDescendant S.root x from
    this (S.depth w) w hw rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro x hx hd
    by_cases hxr : x = S.root
    · subst hxr; exact .refl S.root_mem
    · have hlt : S.depth (S.parent x) < d := hd ▸ S.depth_parent_lt x hx hxr
      exact .step hx hxr (ih _ hlt (S.parent x) (S.parent_mem x hx hxr) rfl)

theorem LocalSearchSystem.IsDescendant.left_mem_verts {S : LocalSearchSystem V} {v w : V}
    (h : S.IsDescendant v w) : v ∈ S.verts := by
  induction h with
  | refl hv => exact hv
  | step _ _ _ ih => exact ih

/-- If `w` is a proper descendant of `v`, then `w` lies in the subtree of some direct child `c`
of `v`. -/
theorem LocalSearchSystem.IsDescendant.exists_child_of_ne {S : LocalSearchSystem V} {v w : V}
    (h : S.IsDescendant v w) (hne : w ≠ v) :
    ∃ c ∈ S.verts, c ≠ S.root ∧ S.parent c = v ∧ S.IsDescendant c w := by
  induction h with
  | refl => exact absurd rfl hne
  | @step x hw hwr hparent ih =>
    by_cases hpv : S.parent x = v
    · exact ⟨x, hw, hwr, hpv, .refl hw⟩
    · rcases ih hpv with ⟨c, hc, hcr, hpc, hcw⟩
      exact ⟨c, hc, hcr, hpc, .step hw hwr hcw⟩

/-- Distinct children of the same parent have disjoint subtrees. -/
theorem LocalSearchSystem.disjoint_subtrees {S : LocalSearchSystem V} {v u₁ u₂ w : V}
    (hp₁ : S.parent u₁ = v) (hp₂ : S.parent u₂ = v)
    (hne₁ : u₁ ≠ S.root) (hne₂ : u₂ ≠ S.root)
    (h₁ : S.IsDescendant u₁ w) (h₂ : S.IsDescendant u₂ w) : u₁ = u₂ := by
  induction h₁ with
  | refl =>
    cases h₂ with
    | refl => rfl
    | step _ _ h2' =>
      exfalso
      have hlt := S.depth_parent_lt u₂ h2'.left_mem_verts hne₂
      have hle := h2'.depth_le
      rw [hp₁] at hle
      rw [hp₂] at hlt
      omega
  | step _ _ h1' ih =>
    cases h₂ with
    | refl =>
      exfalso
      have hlt := S.depth_parent_lt u₁ h1'.left_mem_verts hne₁
      have hle := h1'.depth_le
      rw [hp₂] at hle
      rw [hp₁] at hlt
      omega
    | step _ _ h2' => exact ih h2'

/-- Atomic execution events of Algorithm 1 (memoryless reverse search). -/
inductive ReverseSearchEvent (V : Type*) where
  /-- Reverse traverse succeeded: `next = adj(v)[idx]` satisfies `g(next) = v`,
  emitting `next` and moving to `(next, 0)`. -/
  | reverseAccept (v next : V) (idx : ℕ)
  /-- Reverse traverse rejected: `next = adj(v)[idx]` satisfies `g(next) ≠ v`,
  advancing to `(v, idx + 1)`. -/
  | reverseReject (v next : V) (idx : ℕ)
  /-- Forward traverse: exhausted `adj(v)` at `v ≠ root`, backtracking to `p = g(v)`
  with pointer placed immediately after `v`. -/
  | forwardStep (v p : V)
  /-- Termination: exhausted `adj(root)` at `root`. -/
  | stop (v : V)
  deriving DecidableEq

/-- The vertex output (if any) by a single reverse-search event. -/
def ReverseSearchEvent.output? : ReverseSearchEvent V → Option V
  | .reverseAccept _ next _ => some next
  | .reverseReject _ _ _ => none
  | .forwardStep _ _ => none
  | .stop _ => none

omit [DecidableEq V] in
theorem ReverseSearchEvent.output?_reverseAccept (v next : V) (idx : ℕ) :
    (ReverseSearchEvent.reverseAccept v next idx).output? = some next := by rfl

omit [DecidableEq V] in
theorem ReverseSearchEvent.output?_reverseReject (v next : V) (idx : ℕ) :
    (ReverseSearchEvent.reverseReject v next idx).output? = none := by rfl

omit [DecidableEq V] in
theorem ReverseSearchEvent.output?_forwardStep (v p : V) :
    (ReverseSearchEvent.forwardStep v p).output? = none := by rfl

omit [DecidableEq V] in
theorem ReverseSearchEvent.output?_stop (v : V) :
    (ReverseSearchEvent.stop v).output? = none := by rfl

/-- Single transition of the memoryless iterative state machine of Algorithm 1 on state
`(v, idx)` (no recursion stack). -/
def reverseSearchStep (S : LocalSearchSystem V) (v : V) (idx : ℕ) :
    ReverseSearchEvent V × Option (V × ℕ) :=
  if h : idx < (S.adj v).length then
    let u := (S.adj v)[idx]
    if S.parent u = v then
      (.reverseAccept v u idx, some (u, 0))
    else
      (.reverseReject v u idx, some (v, idx + 1))
  else
    if v = S.root then
      (.stop v, none)
    else
      let p := S.parent v
      (.forwardStep v p, some (p, (S.adj p).idxOf v + 1))

theorem reverseSearchStep_of_lt (S : LocalSearchSystem V) (v : V) {idx : ℕ}
    (h : idx < (S.adj v).length) :
    reverseSearchStep S v idx =
      if S.parent (S.adj v)[idx] = v then
        (.reverseAccept v (S.adj v)[idx] idx, some ((S.adj v)[idx], 0))
      else
        (.reverseReject v (S.adj v)[idx] idx, some (v, idx + 1)) := by
  simp only [reverseSearchStep, h, ↓reduceDIte]

theorem reverseSearchStep_of_not_lt (S : LocalSearchSystem V) (v : V) {idx : ℕ}
    (h : ¬ idx < (S.adj v).length) :
    reverseSearchStep S v idx =
      if v = S.root then
        (.stop v, none)
      else
        (.forwardStep v (S.parent v), some (S.parent v, (S.adj (S.parent v)).idxOf v + 1)) := by
  simp only [reverseSearchStep, h, ↓reduceDIte]

theorem reverseSearchStep_mem_verts (S : LocalSearchSystem V) {v : V} (hv : v ∈ S.verts)
    (idx : ℕ) {ev : ReverseSearchEvent V} {v' : V} {idx' : ℕ}
    (h : reverseSearchStep S v idx = (ev, some (v', idx'))) :
    v' ∈ S.verts := by
  dsimp only [reverseSearchStep] at h
  split_ifs at h with hlt hp hr
  · simp only [Prod.mk.injEq, Option.some.injEq] at h
    rw [← h.2.1]
    exact S.adj_subset v hv _ (List.getElem_mem hlt)
  · simp only [Prod.mk.injEq, Option.some.injEq] at h
    exact h.2.1 ▸ hv
  · simp at h
  · simp only [Prod.mk.injEq, Option.some.injEq] at h
    rw [← h.2.1]
    exact S.parent_mem v hv hr

/-- Run the memoryless iterative Algorithm 1 for up to `fuel` steps from state `(v, idx)`. -/
def reverseSearchIter (S : LocalSearchSystem V) : ℕ → V → ℕ → List (ReverseSearchEvent V)
  | 0, _, _ => []
  | fuel + 1, v, idx =>
    match reverseSearchStep S v idx with
    | (ev, none) => [ev]
    | (ev, some (v', idx')) => ev :: reverseSearchIter S fuel v' idx'

theorem reverseSearchIter_zero (S : LocalSearchSystem V) (v : V) (idx : ℕ) :
    reverseSearchIter S 0 v idx = [] := by rfl

theorem reverseSearchIter_succ (S : LocalSearchSystem V) (fuel : ℕ) (v : V) (idx : ℕ) :
    reverseSearchIter S (fuel + 1) v idx =
      match reverseSearchStep S v idx with
      | (ev, none) => [ev]
      | (ev, some (v', idx')) => ev :: reverseSearchIter S fuel v' idx' := by rfl

/-- Exact DFS event trace for scanning `adj v` from index `idx` to `(adj v).length` and
recursively exploring every tree child of `v`. -/
def dfsEvents (S : LocalSearchSystem V) (v : V) (hv : v ∈ S.verts) (idx : ℕ) :
    List (ReverseSearchEvent V) :=
  if h : idx < (S.adj v).length then
    if hp : S.parent (S.adj v)[idx] = v then
      have hu : (S.adj v)[idx] ∈ S.verts := S.adj_subset v hv _ (List.getElem_mem h)
      have hne : (S.adj v)[idx] ≠ S.root := S.ne_root_of_parent_eq hv (List.getElem_mem h) hp
      have hlt : S.depth v < S.depth (S.adj v)[idx] :=
        S.depth_lt_of_parent_eq hv (List.getElem_mem h) hp
      have hle : S.depth (S.adj v)[idx] ≤ S.maxDepth := S.depth_le _ hu
      .reverseAccept v (S.adj v)[idx] idx ::
        (dfsEvents S (S.adj v)[idx] hu 0 ++
          (.forwardStep (S.adj v)[idx] v :: dfsEvents S v hv (idx + 1)))
    else
      .reverseReject v (S.adj v)[idx] idx :: dfsEvents S v hv (idx + 1)
  else
    []
termination_by (S.maxDepth - S.depth v, (S.adj v).length - idx)

/-- Full execution trace of Algorithm 1 starting from `(root, 0)` through termination. -/
def reverseSearchTrace (S : LocalSearchSystem V) : List (ReverseSearchEvent V) :=
  dfsEvents S S.root S.root_mem 0 ++ [.stop S.root]

/-- Full list of vertices output by Algorithm 1 (beginning with `root` at initialization). -/
def reverseSearchOutputs (S : LocalSearchSystem V) : List V :=
  S.root :: (reverseSearchTrace S).filterMap ReverseSearchEvent.output?

theorem reverseSearchOutputs_eq (S : LocalSearchSystem V) :
    reverseSearchOutputs S =
      S.root :: (reverseSearchTrace S).filterMap ReverseSearchEvent.output? := by rfl

private lemma dfsEvents_child_props (S : LocalSearchSystem V) {v : V} (hv : v ∈ S.verts)
    {idx : ℕ} (h : idx < (S.adj v).length) (hp : S.parent (S.adj v)[idx] = v) :
    (S.adj v)[idx] ∈ S.verts ∧
    (S.adj v)[idx] ≠ S.root ∧
    S.depth v < S.depth (S.adj v)[idx] ∧
    S.depth (S.adj v)[idx] ≤ S.maxDepth := by
  have hu := S.adj_subset v hv _ (List.getElem_mem h)
  exact ⟨hu, S.ne_root_of_parent_eq hv (List.getElem_mem h) hp,
    S.depth_lt_of_parent_eq hv (List.getElem_mem h) hp, S.depth_le _ hu⟩

/-- The memoryless iterative loop of Algorithm 1 simulates `dfsEvents` step-for-step from any
state `(v, idx)` with `v ∈ S.verts`. -/
theorem reverseSearchIter_eq_dfsEvents_append (S : LocalSearchSystem V)
    (v : V) (hv : v ∈ S.verts) (idx k : ℕ) :
    reverseSearchIter S ((dfsEvents S v hv idx).length + k) v idx =
      dfsEvents S v hv idx ++ reverseSearchIter S k v (max idx (S.adj v).length) := by
  rw [dfsEvents]
  split_ifs with h hp
  · obtain ⟨hu, hne, hlt, hle⟩ := dfsEvents_child_props S hv h hp
    have hlen :
        (ReverseSearchEvent.reverseAccept v (S.adj v)[idx] idx ::
          (dfsEvents S (S.adj v)[idx] hu 0 ++
            (ReverseSearchEvent.forwardStep (S.adj v)[idx] v ::
              dfsEvents S v hv (idx + 1)))).length + k =
          ((dfsEvents S (S.adj v)[idx] hu 0).length +
            ((dfsEvents S v hv (idx + 1)).length + k + 1)) + 1 := by
      simp only [List.length_cons, List.length_append]; omega
    have hstep1 :
        reverseSearchStep S v idx =
          (.reverseAccept v (S.adj v)[idx] idx, some ((S.adj v)[idx], 0)) := by
      simp [reverseSearchStep, h, hp]
    rw [hlen, reverseSearchIter, hstep1]
    dsimp only
    rw [reverseSearchIter_eq_dfsEvents_append S (S.adj v)[idx] hu 0
      ((dfsEvents S v hv (idx + 1)).length + k + 1)]
    have hmax0 : max 0 (S.adj (S.adj v)[idx]).length = (S.adj (S.adj v)[idx]).length :=
      Nat.zero_max _
    rw [hmax0]
    have hstep2 :
        reverseSearchStep S (S.adj v)[idx] (S.adj (S.adj v)[idx]).length =
          (.forwardStep (S.adj v)[idx] v, some (v, idx + 1)) := by
      have hidx : (S.adj v).idxOf (S.adj v)[idx] = idx :=
        List.Nodup.idxOf_getElem (S.adj_nodup v hv) idx h
      simp [reverseSearchStep, hne, hp, hidx]
    rw [reverseSearchIter, hstep2]
    dsimp only
    rw [reverseSearchIter_eq_dfsEvents_append S v hv (idx + 1) k]
    have hmax_eq : max (idx + 1) (S.adj v).length = max idx (S.adj v).length := by omega
    rw [hmax_eq, List.cons_append, List.append_assoc, List.cons_append]
  · have hlen :
        (ReverseSearchEvent.reverseReject v (S.adj v)[idx] idx ::
          dfsEvents S v hv (idx + 1)).length + k =
          ((dfsEvents S v hv (idx + 1)).length + k) + 1 := by
      simp only [List.length_cons]; omega
    have hstep1 :
        reverseSearchStep S v idx =
          (.reverseReject v (S.adj v)[idx] idx, some (v, idx + 1)) := by
      simp [reverseSearchStep, h, hp]
    rw [hlen, reverseSearchIter, hstep1]
    dsimp only
    rw [reverseSearchIter_eq_dfsEvents_append S v hv (idx + 1) k]
    have hmax_eq : max (idx + 1) (S.adj v).length = max idx (S.adj v).length := by omega
    rw [hmax_eq, List.cons_append]
  · have hmax_eq : max idx (S.adj v).length = idx := Nat.max_eq_left (Nat.le_of_not_lt h)
    simp [hmax_eq]
termination_by (S.maxDepth - S.depth v, (S.adj v).length - idx)

/-- With any sufficient fuel `K ≥ (dfsEvents S S.root S.root_mem 0).length + 1`, the memoryless
iterative Algorithm 1 executes `reverseSearchTrace S` exactly and terminates cleanly. -/
theorem reverseSearchIter_eq_reverseSearchTrace (S : LocalSearchSystem V) {K : ℕ}
    (hK : (dfsEvents S S.root S.root_mem 0).length + 1 ≤ K) :
    reverseSearchIter S K S.root 0 = reverseSearchTrace S := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hK
  rw [Nat.add_assoc, reverseSearchIter_eq_dfsEvents_append S S.root S.root_mem 0 (1 + r)]
  have hmax0 : max 0 (S.adj S.root).length = (S.adj S.root).length := Nat.zero_max _
  rw [hmax0, Nat.add_comm 1 r]
  simp [reverseSearchTrace, reverseSearchIter, reverseSearchStep]

theorem reverseSearchIter_eq_reverseSearchTrace_of_length_le (S : LocalSearchSystem V) {K : ℕ}
    (hK : (reverseSearchTrace S).length ≤ K) :
    reverseSearchIter S K S.root 0 = reverseSearchTrace S := by
  refine reverseSearchIter_eq_reverseSearchTrace S ?_
  simpa [reverseSearchTrace] using hK

/-- Exact duplicate-freeness and subtree characterization of the outputs emitted during
`dfsEvents S v hv idx`. -/
theorem dfsOutputs_spec (S : LocalSearchSystem V) (v : V) (hv : v ∈ S.verts) (idx : ℕ) :
    ((dfsEvents S v hv idx).filterMap ReverseSearchEvent.output?).Nodup ∧
    ∀ w, w ∈ (dfsEvents S v hv idx).filterMap ReverseSearchEvent.output? ↔
      ∃ j, idx ≤ j ∧ ∃ hj : j < (S.adj v).length,
        S.parent ((S.adj v)[j]) = v ∧ S.IsDescendant ((S.adj v)[j]) w := by
  rw [dfsEvents]
  split_ifs with h hp
  · obtain ⟨hu, hne, hlt, hle⟩ := dfsEvents_child_props S hv h hp
    have ⟨hnod_u, hmem_u⟩ := dfsOutputs_spec S (S.adj v)[idx] hu 0
    have ⟨hnod_r, hmem_r⟩ := dfsOutputs_spec S v hv (idx + 1)
    set u := (S.adj v)[idx]
    have hfm :
        (ReverseSearchEvent.reverseAccept v u idx ::
          (dfsEvents S u hu 0 ++
            (ReverseSearchEvent.forwardStep u v :: dfsEvents S v hv (idx + 1)))).filterMap
              ReverseSearchEvent.output? =
          u :: ((dfsEvents S u hu 0).filterMap ReverseSearchEvent.output? ++
            (dfsEvents S v hv (idx + 1)).filterMap ReverseSearchEvent.output?) := by
      simp [ReverseSearchEvent.output?, List.filterMap_append, List.filterMap_cons]
    rw [hfm]
    have hmem_u_desc : ∀ w,
        w ∈ (dfsEvents S u hu 0).filterMap ReverseSearchEvent.output? ↔
          S.IsDescendant u w ∧ w ≠ u := by
      intro w
      rw [hmem_u]
      constructor
      · rintro ⟨j, _, hj, hpc, hcw⟩
        set c := (S.adj u)[j]
        have hc : c ∈ S.verts := S.adj_subset u hu c (List.getElem_mem hj)
        have hcn : c ≠ S.root := S.ne_root_of_parent_eq hu (List.getElem_mem hj) hpc
        have huc : S.IsDescendant u c := .step hc hcn (by rw [hpc]; exact .refl hu)
        have hlt_c : S.depth u < S.depth c := S.depth_lt_of_parent_eq hu (List.getElem_mem hj) hpc
        have hle_w : S.depth c ≤ S.depth w := hcw.depth_le
        exact ⟨huc.trans hcw, fun hwu => by subst hwu; omega⟩
      · rintro ⟨huw, hne_wu⟩
        rcases huw.exists_child_of_ne hne_wu with ⟨c, hc, hcr, hpc, hcw⟩
        have hcadj : c ∈ S.adj u := hpc ▸ S.parent_adj c hc hcr
        obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem hcadj
        exact ⟨j, Nat.zero_le _, hj, hcj.symm ▸ hpc, hcj.symm ▸ hcw⟩
    have hnod :
        (u :: ((dfsEvents S u hu 0).filterMap ReverseSearchEvent.output? ++
          (dfsEvents S v hv (idx + 1)).filterMap ReverseSearchEvent.output?)).Nodup := by
      rw [List.nodup_cons, List.nodup_append]
      refine ⟨?_, hnod_u, hnod_r, ?_⟩
      · intro hu_in
        rcases List.mem_append.1 hu_in with hu1 | hu2
        · exact ((hmem_u_desc u).1 hu1).2 rfl
        · rcases (hmem_r u).1 hu2 with ⟨j, hj_ge, hj_lt, hpj, hdesc⟩
          have hne_j := S.ne_root_of_parent_eq hv (List.getElem_mem hj_lt) hpj
          have heq := S.disjoint_subtrees hp hpj hne hne_j (.refl hu) hdesc
          have hidx_eq : idx = j := (List.Nodup.getElem_inj_iff (S.adj_nodup v hv)).1 heq
          omega
      · intro a ha b hb hab
        subst hab
        have ha_d := ((hmem_u_desc a).1 ha).1
        rcases (hmem_r a).1 hb with ⟨j, hj_ge, hj_lt, hpj, hdesc⟩
        have hne_j := S.ne_root_of_parent_eq hv (List.getElem_mem hj_lt) hpj
        have heq := S.disjoint_subtrees hp hpj hne hne_j ha_d hdesc
        have hidx_eq : idx = j := (List.Nodup.getElem_inj_iff (S.adj_nodup v hv)).1 heq
        omega
    refine ⟨hnod, fun w => ?_⟩
    simp only [List.mem_cons, List.mem_append, hmem_u_desc, hmem_r]
    constructor
    · rintro (rfl | ⟨hd, _⟩ | ⟨j, hj_ge, hj_lt, hpj, hd⟩)
      · exact ⟨idx, le_rfl, h, hp, .refl hu⟩
      · exact ⟨idx, le_rfl, h, hp, hd⟩
      · exact ⟨j, Nat.le_of_succ_le hj_ge, hj_lt, hpj, hd⟩
    · rintro ⟨j, hj_ge, hj_lt, hpj, hd⟩
      rcases Nat.eq_or_lt_of_le hj_ge with rfl | hlt_j
      · by_cases hwu : w = u
        · exact Or.inl hwu
        · exact Or.inr (Or.inl ⟨hd, hwu⟩)
      · exact Or.inr (Or.inr ⟨j, hlt_j, hj_lt, hpj, hd⟩)
  · have ⟨hnod_r, hmem_r⟩ := dfsOutputs_spec S v hv (idx + 1)
    simp only [List.filterMap_cons, ReverseSearchEvent.output?]
    refine ⟨hnod_r, fun w => ?_⟩
    rw [hmem_r]
    constructor
    · rintro ⟨j, hj_ge, hj_lt, hpj, hd⟩
      exact ⟨j, Nat.le_of_succ_le hj_ge, hj_lt, hpj, hd⟩
    · rintro ⟨j, hj_ge, hj_lt, hpj, hd⟩
      rcases Nat.eq_or_lt_of_le hj_ge with rfl | hlt_j
      · exact absurd hpj hp
      · exact ⟨j, hlt_j, hj_lt, hpj, hd⟩
  · simp only [List.filterMap_nil, List.nodup_nil, List.not_mem_nil, false_iff, true_and]
    intro w
    rintro ⟨j, hj_ge, hj_lt, _, _⟩
    omega
termination_by (S.maxDepth - S.depth v, (S.adj v).length - idx)

/-- Algorithm 1 outputs no duplicate vertices. -/
theorem nodup_reverseSearchOutputs (S : LocalSearchSystem V) :
    (reverseSearchOutputs S).Nodup := by
  have ⟨hnod, hmem⟩ := dfsOutputs_spec S S.root S.root_mem 0
  have hfm : (reverseSearchTrace S).filterMap ReverseSearchEvent.output? =
      (dfsEvents S S.root S.root_mem 0).filterMap ReverseSearchEvent.output? := by
    simp [reverseSearchTrace, List.filterMap_append, ReverseSearchEvent.output?]
  rw [reverseSearchOutputs, hfm, List.nodup_cons]
  refine ⟨?_, hnod⟩
  intro hroot_in
  rcases (hmem S.root).1 hroot_in with ⟨j, _, hj, hpj, hd⟩
  set c := (S.adj S.root)[j]
  have hc : c ∈ S.verts := S.adj_subset S.root S.root_mem c (List.getElem_mem hj)
  have hcn : c ≠ S.root := S.ne_root_of_parent_eq S.root_mem (List.getElem_mem hj) hpj
  have hlt := S.depth_parent_lt c hc hcn
  have hle := hd.depth_le
  rw [hpj] at hlt
  omega

/-- Algorithm 1 outputs every vertex of `V_R` and only vertices of `V_R`. -/
theorem mem_reverseSearchOutputs_iff (S : LocalSearchSystem V) (w : V) :
    w ∈ reverseSearchOutputs S ↔ w ∈ S.verts := by
  have ⟨_, hmem⟩ := dfsOutputs_spec S S.root S.root_mem 0
  have hfm : (reverseSearchTrace S).filterMap ReverseSearchEvent.output? =
      (dfsEvents S S.root S.root_mem 0).filterMap ReverseSearchEvent.output? := by
    simp [reverseSearchTrace, List.filterMap_append, ReverseSearchEvent.output?]
  rw [reverseSearchOutputs, hfm, List.mem_cons, hmem]
  constructor
  · rintro (rfl | ⟨j, _, hj, _, hd⟩)
    · exact S.root_mem
    · exact hd.mem_verts
  · intro hw
    by_cases hwr : w = S.root
    · exact Or.inl hwr
    · right
      rcases (S.isDescendant_root hw).exists_child_of_ne hwr with ⟨c, hc, hcr, hpc, hcw⟩
      have hcadj : c ∈ S.adj S.root := hpc ▸ S.parent_adj c hc hcr
      obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem hcadj
      exact ⟨j, Nat.zero_le _, hj, hcj.symm ▸ hpc, hcj.symm ▸ hcw⟩

/-- The number of outputs emitted by Algorithm 1 equals `|V_R|`. -/
theorem length_reverseSearchOutputs (S : LocalSearchSystem V) :
    (reverseSearchOutputs S).length = S.verts.card := by
  have htoFinset : (reverseSearchOutputs S).toFinset = S.verts := by
    ext w
    simp [mem_reverseSearchOutputs_iff]
  rw [← htoFinset, List.toFinset_card_of_nodup (nodup_reverseSearchOutputs S)]

/-- Exact weighted total cost bound for `dfsEvents S v hv idx`, allowing distinct bounds `C_acc`
for accepted children (once per emitted vertex) and `C_rej` for rejected candidates. -/
theorem totalCost_dfsEvents_le (S : LocalSearchSystem V)
    (cost : ReverseSearchEvent V → ℕ) (Δ C_acc C_rej C_ft : ℕ)
    (hΔ : ∀ v ∈ S.verts, (S.adj v).length ≤ Δ)
    (hacc : ∀ v u idx, cost (.reverseAccept v u idx) ≤ C_acc)
    (hrej : ∀ v u idx, cost (.reverseReject v u idx) ≤ C_rej)
    (hft : ∀ v p, cost (.forwardStep v p) ≤ C_ft)
    (v : V) (hv : v ∈ S.verts) (idx : ℕ) :
    ((dfsEvents S v hv idx).map cost).sum ≤
      ((dfsEvents S v hv idx).filterMap ReverseSearchEvent.output?).length *
          (Δ * C_rej + C_acc + C_ft) +
        ((S.adj v).length - idx) * C_rej := by
  rw [dfsEvents]
  split_ifs with h hp
  · obtain ⟨hu, _, hlt, hle⟩ := dfsEvents_child_props S hv h hp
    have ih_u := totalCost_dfsEvents_le S cost Δ C_acc C_rej C_ft hΔ hacc hrej hft
      (S.adj v)[idx] hu 0
    have ih_r := totalCost_dfsEvents_le S cost Δ C_acc C_rej C_ft hΔ hacc hrej hft v hv (idx + 1)
    have hdu : (S.adj (S.adj v)[idx]).length * C_rej ≤ Δ * C_rej :=
      Nat.mul_le_mul_right C_rej (hΔ _ hu)
    have hrem : ((S.adj v).length - (idx + 1)) * C_rej ≤ ((S.adj v).length - idx) * C_rej :=
      Nat.mul_le_mul_right C_rej (by omega)
    simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append,
      List.filterMap_cons, List.filterMap_append, ReverseSearchEvent.output?,
      List.length_cons, List.length_append, Nat.sub_zero] at ih_u ⊢
    have h1 := hacc v (S.adj v)[idx] idx
    have h2 := hft (S.adj v)[idx] v
    nlinarith
  · have ih_r := totalCost_dfsEvents_le S cost Δ C_acc C_rej C_ft hΔ hacc hrej hft v hv (idx + 1)
    have hrem : (S.adj v).length - idx = ((S.adj v).length - (idx + 1)) + 1 := by omega
    simp only [List.map_cons, List.sum_cons, List.filterMap_cons, ReverseSearchEvent.output?]
    have h1 := hrej v ((S.adj v)[idx]) idx
    rw [hrem, Nat.add_mul, Nat.one_mul]
    omega
  · simp
termination_by (S.maxDepth - S.depth v, (S.adj v).length - idx)

/-- Total weighted cost of Algorithm 1 across the entire trace is bounded by
`|V_R| * (Δ * C_rej + C_acc + C_ft) + C_stop`. -/
theorem totalCost_reverseSearchTrace_le (S : LocalSearchSystem V)
    (cost : ReverseSearchEvent V → ℕ) (Δ C_acc C_rej C_ft C_stop : ℕ)
    (hΔ : ∀ v ∈ S.verts, (S.adj v).length ≤ Δ)
    (hacc : ∀ v u idx, cost (.reverseAccept v u idx) ≤ C_acc)
    (hrej : ∀ v u idx, cost (.reverseReject v u idx) ≤ C_rej)
    (hft : ∀ v p, cost (.forwardStep v p) ≤ C_ft)
    (hstop : cost (.stop S.root) ≤ C_stop) :
    ((reverseSearchTrace S).map cost).sum ≤
      S.verts.card * (Δ * C_rej + C_acc + C_ft) + C_stop := by
  have hdfs :=
    totalCost_dfsEvents_le S cost Δ C_acc C_rej C_ft hΔ hacc hrej hft S.root S.root_mem 0
  have hout_len : ((dfsEvents S S.root S.root_mem 0).filterMap ReverseSearchEvent.output?).length +
      1 = S.verts.card := by
    have hlen := length_reverseSearchOutputs S
    simp only [reverseSearchOutputs, reverseSearchTrace, List.filterMap_append,
      ReverseSearchEvent.output?, List.filterMap_cons, List.filterMap_nil, List.append_nil,
      List.length_cons] at hlen
    exact hlen
  have hdr : (S.adj S.root).length * C_rej ≤ Δ * C_rej :=
    Nat.mul_le_mul_right C_rej (hΔ S.root S.root_mem)
  simp only [reverseSearchTrace, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
  simp only [Nat.sub_zero] at hdfs
  nlinarith

/-- Trailing cost accumulated after the last output event in `L`, starting from accumulator
`cur`. -/
def suffixCost (cost : ReverseSearchEvent V → ℕ) (cur : ℕ) : List (ReverseSearchEvent V) → ℕ
  | [] => cur
  | ev :: rest =>
    if ev.output?.isSome then suffixCost cost 0 rest
    else suffixCost cost (cur + cost ev) rest

/-- Exact worst-case delay (maximum cost between any two consecutive outputs, including the
emitting step and the trailing termination cost) along an event list `L`, starting from
accumulator `cur`. -/
def maxDelayAux (cost : ReverseSearchEvent V → ℕ) (cur : ℕ) : List (ReverseSearchEvent V) → ℕ
  | [] => cur
  | ev :: rest =>
    let cur' := cur + cost ev
    if ev.output?.isSome then
      max cur' (maxDelayAux cost 0 rest)
    else
      maxDelayAux cost cur' rest

/-- Worst-case delay along an event list `L`. -/
def maxDelayCost (cost : ReverseSearchEvent V → ℕ) (L : List (ReverseSearchEvent V)) : ℕ :=
  maxDelayAux cost 0 L

omit [DecidableEq V] in
private theorem maxDelayAux_le_of_forall_le {c₁ c₂ : ReverseSearchEvent V → ℕ}
    {L : List (ReverseSearchEvent V)} (hall : ∀ ev ∈ L, c₁ ev ≤ c₂ ev) :
    ∀ a₁ a₂, a₁ ≤ a₂ → maxDelayAux c₁ a₁ L ≤ maxDelayAux c₂ a₂ L := by
  induction L with
  | nil => intro a₁ a₂ ha; simpa [maxDelayAux] using ha
  | cons ev rest ih =>
    intro a₁ a₂ ha
    have hev := hall ev (List.mem_cons_self ..)
    have hrest := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [maxDelayAux]
    split_ifs
    · exact max_le_max (by omega) (hrest 0 0 le_rfl)
    · exact hrest (a₁ + c₁ ev) (a₂ + c₂ ev) (by omega)

omit [DecidableEq V] in
theorem maxDelayCost_le_of_forall_le {c₁ c₂ : ReverseSearchEvent V → ℕ}
    {L : List (ReverseSearchEvent V)} (hall : ∀ ev ∈ L, c₁ ev ≤ c₂ ev) :
    maxDelayCost c₁ L ≤ maxDelayCost c₂ L :=
  maxDelayAux_le_of_forall_le hall 0 0 le_rfl

/-- Every target vertex `p` of a `.forwardStep v p` event in `dfsEvents` belongs to `S.verts`. -/
private theorem forwardStep_mem_verts_of_mem_dfsEvents (S : LocalSearchSystem V)
    (v : V) (hv : v ∈ S.verts) (idx : ℕ) {w p : V}
    (hmem : ReverseSearchEvent.forwardStep w p ∈ dfsEvents S v hv idx) :
    p ∈ S.verts := by
  unfold dfsEvents at hmem
  split_ifs at hmem with hlt hp
  · rcases List.mem_cons.1 hmem with h | h
    · cases h
    · rcases List.mem_append.1 h with h1 | h2
      · have hu := S.adj_subset v hv _ (List.getElem_mem hlt)
        have hlt_d := S.depth_lt_of_parent_eq hv (List.getElem_mem hlt) hp
        have hle_d := S.depth_le _ hu
        exact forwardStep_mem_verts_of_mem_dfsEvents S (S.adj v)[idx] hu 0 h1
      · rcases List.mem_cons.1 h2 with h3 | h4
        · injection h3 with _ hpv; exact hpv ▸ hv
        · exact forwardStep_mem_verts_of_mem_dfsEvents S v hv (idx + 1) h4
  · rcases List.mem_cons.1 hmem with h | h
    · cases h
    · exact forwardStep_mem_verts_of_mem_dfsEvents S v hv (idx + 1) h
  · simp at hmem
termination_by (S.maxDepth - S.depth v, (S.adj v).length - idx)

/-- Every target vertex `p` of a `.forwardStep w p` event in `reverseSearchTrace S` belongs
to `S.verts`. -/
theorem forwardStep_mem_verts_of_mem_reverseSearchTrace (S : LocalSearchSystem V) {w p : V}
    (hmem : ReverseSearchEvent.forwardStep w p ∈ reverseSearchTrace S) :
    p ∈ S.verts := by
  simp only [reverseSearchTrace, List.mem_append, List.mem_singleton] at hmem
  rcases hmem with h | h
  · exact forwardStep_mem_verts_of_mem_dfsEvents S S.root S.root_mem 0 h
  · cases h

omit [DecidableEq V] in
theorem suffixCost_append (cost : ReverseSearchEvent V → ℕ) (cur : ℕ)
    (L₁ L₂ : List (ReverseSearchEvent V)) :
    suffixCost cost cur (L₁ ++ L₂) = suffixCost cost (suffixCost cost cur L₁) L₂ := by
  induction L₁ generalizing cur with
  | nil => rfl
  | cons ev rest ih =>
    simp only [List.cons_append, suffixCost]
    split_ifs <;> exact ih _

omit [DecidableEq V] in
theorem maxDelayAux_append (cost : ReverseSearchEvent V → ℕ) (cur : ℕ)
    (L₁ L₂ : List (ReverseSearchEvent V)) :
    maxDelayAux cost cur (L₁ ++ L₂) =
      max (maxDelayAux cost cur L₁) (maxDelayAux cost (suffixCost cost cur L₁) L₂) := by
  induction L₁ generalizing cur with
  | nil =>
    simp only [List.nil_append, maxDelayAux, suffixCost]
    have hle : cur ≤ maxDelayAux cost cur L₂ := by
      induction L₂ generalizing cur with
      | nil => exact le_rfl
      | cons ev rest ih =>
        simp only [maxDelayAux]
        split_ifs
        · exact le_trans (Nat.le_add_right _ _) (le_max_left _ _)
        · exact le_trans (Nat.le_add_right _ _) (ih _)
    exact (Nat.max_eq_right hle).symm
  | cons ev rest ih =>
    simp only [List.cons_append, maxDelayAux, suffixCost]
    split_ifs with h
    · rw [ih 0, max_assoc]
    · exact ih (cur + cost ev)

/-- Simultaneous inductive bound on `suffixCost` and `maxDelayAux` for `dfsEvents S v hv idx`,
with distinct bounds `C_acc` (accepted child) and `C_rej` (rejected candidate). -/
theorem delay_dfsEvents_le (S : LocalSearchSystem V)
    (cost : ReverseSearchEvent V → ℕ) (Δ C_acc C_rej C_ft : ℕ)
    (hΔ : ∀ v ∈ S.verts, (S.adj v).length ≤ Δ)
    (hacc : ∀ v u idx, cost (.reverseAccept v u idx) ≤ C_acc)
    (hrej : ∀ v u idx, cost (.reverseReject v u idx) ≤ C_rej)
    (hft : ∀ v p, cost (.forwardStep v p) ≤ C_ft)
    (v : V) (hv : v ∈ S.verts) (idx cur : ℕ) :
    suffixCost cost cur (dfsEvents S v hv idx) ≤
      max cur ((S.maxDepth - S.depth v) * (Δ * C_rej + C_ft)) +
        ((S.adj v).length - idx) * C_rej ∧
    maxDelayAux cost cur (dfsEvents S v hv idx) ≤
      max cur ((S.maxDepth - S.depth v) * (Δ * C_rej + C_ft)) +
        ((S.adj v).length - idx) * C_rej + C_acc := by
  rw [dfsEvents]
  split_ifs with h hp
  · obtain ⟨hu, _, hlt, hle⟩ := dfsEvents_child_props S hv h hp
    have hdepth_step : S.maxDepth - S.depth (S.adj v)[idx] + 1 ≤ S.maxDepth - S.depth v := by
      omega
    have hdu : (S.adj (S.adj v)[idx]).length * C_rej ≤ Δ * C_rej :=
      Nat.mul_le_mul_right C_rej (hΔ _ hu)
    have ih_u := delay_dfsEvents_le S cost Δ C_acc C_rej C_ft hΔ hacc hrej hft
      (S.adj v)[idx] hu 0 0
    have hB_u : (S.maxDepth - S.depth (S.adj v)[idx]) * (Δ * C_rej + C_ft) + Δ * C_rej + C_ft ≤
        (S.maxDepth - S.depth v) * (Δ * C_rej + C_ft) := by
      have hring :
          (S.maxDepth - S.depth (S.adj v)[idx]) * (Δ * C_rej + C_ft) + (Δ * C_rej + C_ft) =
            (S.maxDepth - S.depth (S.adj v)[idx] + 1) * (Δ * C_rej + C_ft) := by ring
      have hmul := Nat.mul_le_mul_right (Δ * C_rej + C_ft) hdepth_step
      omega
    have hsuf_u :
        suffixCost cost 0 (dfsEvents S (S.adj v)[idx] hu 0) +
          cost (.forwardStep (S.adj v)[idx] v) ≤
          (S.maxDepth - S.depth v) * (Δ * C_rej + C_ft) := by
      have h1 := ih_u.1
      have h2 := hft (S.adj v)[idx] v
      simp only [Nat.zero_max, Nat.sub_zero] at h1
      omega
    have hdel_u :
        maxDelayAux cost 0 (dfsEvents S (S.adj v)[idx] hu 0) ≤
          (S.maxDepth - S.depth v) * (Δ * C_rej + C_ft) + C_acc := by
      have h1 := ih_u.2
      simp only [Nat.zero_max, Nat.sub_zero] at h1
      omega
    have ih_r := delay_dfsEvents_le S cost Δ C_acc C_rej C_ft hΔ hacc hrej hft v hv (idx + 1)
      (suffixCost cost 0 (dfsEvents S (S.adj v)[idx] hu 0) +
        cost (.forwardStep (S.adj v)[idx] v))
    have hmax_r :
        max (suffixCost cost 0 (dfsEvents S (S.adj v)[idx] hu 0) +
              cost (.forwardStep (S.adj v)[idx] v))
          ((S.maxDepth - S.depth v) * (Δ * C_rej + C_ft)) =
          (S.maxDepth - S.depth v) * (Δ * C_rej + C_ft) :=
      Nat.max_eq_right hsuf_u
    have hacc_le := hacc v (S.adj v)[idx] idx
    have hle_c : ((S.adj v).length - (idx + 1)) * C_rej ≤ ((S.adj v).length - idx) * C_rej :=
      Nat.mul_le_mul_right C_rej (by omega)
    constructor
    · simp only [suffixCost, ReverseSearchEvent.output?, Option.isSome_some, ↓reduceIte,
        suffixCost_append, Option.isSome_none, Bool.false_eq_true]
      have h1 := ih_r.1
      rw [hmax_r] at h1
      have hle_m : (S.maxDepth - S.depth v) * (Δ * C_rej + C_ft) ≤
          max cur ((S.maxDepth - S.depth v) * (Δ * C_rej + C_ft)) := le_max_right _ _
      omega
    · simp only [maxDelayAux, ReverseSearchEvent.output?, Option.isSome_some, ↓reduceIte,
        maxDelayAux_append, Option.isSome_none, Bool.false_eq_true]
      have h1 := ih_r.2
      rw [hmax_r] at h1
      have hstep1 : cur + cost (.reverseAccept v (S.adj v)[idx] idx) ≤
          max cur ((S.maxDepth - S.depth v) * (Δ * C_rej + C_ft)) +
            ((S.adj v).length - idx) * C_rej + C_acc := by
        have := le_max_left cur ((S.maxDepth - S.depth v) * (Δ * C_rej + C_ft))
        omega
      have hstep2 : maxDelayAux cost 0 (dfsEvents S (S.adj v)[idx] hu 0) ≤
          max cur ((S.maxDepth - S.depth v) * (Δ * C_rej + C_ft)) +
            ((S.adj v).length - idx) * C_rej + C_acc := by
        have := le_max_right cur ((S.maxDepth - S.depth v) * (Δ * C_rej + C_ft))
        omega
      have hstep3 :
          maxDelayAux cost
            (suffixCost cost 0 (dfsEvents S (S.adj v)[idx] hu 0) +
              cost (.forwardStep (S.adj v)[idx] v))
            (dfsEvents S v hv (idx + 1)) ≤
          max cur ((S.maxDepth - S.depth v) * (Δ * C_rej + C_ft)) +
            ((S.adj v).length - idx) * C_rej + C_acc := by
        have := le_max_right cur ((S.maxDepth - S.depth v) * (Δ * C_rej + C_ft))
        omega
      exact max_le hstep1 (max_le hstep2 hstep3)
  · have ih_r := delay_dfsEvents_le S cost Δ C_acc C_rej C_ft hΔ hacc hrej hft v hv (idx + 1)
      (cur + cost (.reverseReject v (S.adj v)[idx] idx))
    have hrem : (S.adj v).length - idx = ((S.adj v).length - (idx + 1)) + 1 := by omega
    have hrej_le := hrej v (S.adj v)[idx] idx
    have hmax_step :
        max (cur + cost (.reverseReject v (S.adj v)[idx] idx))
          ((S.maxDepth - S.depth v) * (Δ * C_rej + C_ft)) +
          ((S.adj v).length - (idx + 1)) * C_rej ≤
          max cur ((S.maxDepth - S.depth v) * (Δ * C_rej + C_ft)) +
            ((S.adj v).length - idx) * C_rej := by
      rw [hrem, Nat.add_mul, Nat.one_mul]
      have h1 : cur + cost (.reverseReject v (S.adj v)[idx] idx) ≤
          max cur ((S.maxDepth - S.depth v) * (Δ * C_rej + C_ft)) + C_rej := by
        have := le_max_left cur ((S.maxDepth - S.depth v) * (Δ * C_rej + C_ft))
        omega
      have h2 : (S.maxDepth - S.depth v) * (Δ * C_rej + C_ft) ≤
          max cur ((S.maxDepth - S.depth v) * (Δ * C_rej + C_ft)) + C_rej := by
        have := le_max_right cur ((S.maxDepth - S.depth v) * (Δ * C_rej + C_ft))
        omega
      have := max_le h1 h2
      omega
    constructor
    · simp only [suffixCost, ReverseSearchEvent.output?, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte]
      exact le_trans ih_r.1 hmax_step
    · simp only [maxDelayAux, ReverseSearchEvent.output?, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte]
      have := ih_r.2
      omega
  · simp only [suffixCost, maxDelayAux]
    have := le_max_left cur ((S.maxDepth - S.depth v) * (Δ * C_rej + C_ft))
    omega
termination_by (S.maxDepth - S.depth v, (S.adj v).length - idx)

/-- Exact worst-case delay bound for Algorithm 1: the cost between any two consecutive outputs
(as well as from the last output to termination) is at most
`maxDepth * (Δ * C_rej + C_ft) + Δ * C_rej + max C_acc C_stop`. -/
theorem maxDelay_reverseSearchTrace_le (S : LocalSearchSystem V)
    (cost : ReverseSearchEvent V → ℕ) (Δ C_acc C_rej C_ft C_stop : ℕ)
    (hΔ : ∀ v ∈ S.verts, (S.adj v).length ≤ Δ)
    (hacc : ∀ v u idx, cost (.reverseAccept v u idx) ≤ C_acc)
    (hrej : ∀ v u idx, cost (.reverseReject v u idx) ≤ C_rej)
    (hft : ∀ v p, cost (.forwardStep v p) ≤ C_ft)
    (hstop : cost (.stop S.root) ≤ C_stop) :
    maxDelayCost cost (reverseSearchTrace S) ≤
      S.maxDepth * (Δ * C_rej + C_ft) + Δ * C_rej + C_acc + C_stop := by
  have h := delay_dfsEvents_le S cost Δ C_acc C_rej C_ft hΔ hacc hrej hft S.root S.root_mem 0 0
  have hdr : (S.adj S.root).length * C_rej ≤ Δ * C_rej :=
    Nat.mul_le_mul_right C_rej (hΔ S.root S.root_mem)
  simp only [S.depth_root, Nat.sub_zero, Nat.zero_max] at h
  simp only [maxDelayCost, reverseSearchTrace, maxDelayAux_append, maxDelayAux,
    ReverseSearchEvent.output?, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  exact max_le (by omega) (by omega)

end AbstractReverseSearch

end Papers.arxiv_2405_01039
