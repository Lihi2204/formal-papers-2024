module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill V. Kaymakov, Dmitry S. Malyshev,
   "Efficient Online Sensitivity Analysis For The Injective Bottleneck Path Problem",
   arXiv:2408.09443, https://arxiv.org/abs/2408.09443. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.DisjointSet.Spec
public import CslibFrontier.DataStructure.DisjointSet.Tarjan
public import CslibFrontier.DataStructure.StateTransition.Resource
public import Papers.arxiv_2408_09443.RootedTreeLCA
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# MSTP Sensitivity Analysis Algorithms (Algorithms 1 and 2)

Formalization of Subsection 2.3 and Subsection 2.4 (`main.tex:185-307`) of `arXiv:2408.09443`:
* **Algorithm 1** (`main.tex:221-248`): computing all MSTP upper-tolerance replacement edges `U[]`
  in `O(m log n)` time using the binary-lifting path-minimum structure (`RootedTreeLCA`).
* **Multigraph ancestor-descendant split** (`main.tex:252`): replacing each non-tree edge
  `xy ∈ E_G \ E_T` by two parallel-safe ancestor-descendant half-edges `(x, LCA(x, y))` and
  `(y, LCA(x, y))` preserving all lower-tolerance replacement edges.
* **Algorithm 2** (`main.tex:259-307`): computing all MSTP lower-tolerance replacement edges `L[]`
  by sorting the split half-edges in decreasing capacity order and contracting tree paths via
  `Cslib.DataStructure.DisjointSet.spec` (`CslibFrontier.DataStructure.DisjointSet.Spec`), with
  concrete execution and two-parameter inverse-Ackermann step bound via
  `Cslib.DataStructure.DisjointSet.UnionFind.tarjan_run_two_param`
  (`CslibFrontier.DataStructure.DisjointSet.Tarjan`) and `O(m log n)` total complexity.

## Main definitions

* `alg1UpperEdge`, `alg1TotalCost`: Algorithm 1 (`main.tex:221-248`) and its operation count.
* `HalfEdge`, `splitToHalfEdges`: multigraph ancestor-descendant split (`main.tex:252`).
* `mergeSortDesc`, `mergeSortCost`: merge sort in decreasing capacity order and exact comparison
  bound `O(|L| log |L|)`.
* `contractPathClient`, `alg2ScanClient`, `alg2Client`, `alg2LowerTable`: Algorithm 2
  (`main.tex:259-307`) as a `(DisjointSet.spec n).Client`.

## Main results

* `alg1UpperEdge_spec`, `alg1UpperEdge_eq_some_iff`, `alg1TotalCost_le`: correctness and
  `O(m log n)` complexity of Algorithm 1.
* `halfEdges_cover_iff`: exact equivalence between non-tree coverage and ancestor-descendant
  half-edge coverage (`main.tex:252`).
* `alg2LowerTable_spec`, `alg2LowerTable_eq_some_iff`: exact correctness of Algorithm 2 on all
  edges of `G`.
* `alg2_tarjan_step_bound`, `alg2TotalCost_le`: exact `UnionFind.tarjan_run_two_param` step bound
  and `O(m log n)` total complexity of Algorithm 2.
-/

public section

namespace Papers.arxiv_2408_09443

open SimpleGraph
open Cslib.DataStructure
open Cslib.DataStructure.DisjointSet

section Algorithm1

variable {V : Type*}

/-- **Algorithm 1** (`main.tex:221-248`): compute the MSTP upper-tolerance replacement edge `U[e]`
for an edge `e` of `G` using binary-lifting jump pointers (`RootedTreeLCA.jumpPathMinEdge`).
Returns `none` (`'No'`) if `e ∈ E_T`, and `some e'` with `e' = argmin_{T(x, y)} c` otherwise. -/
noncomputable def alg1UpperEdge [Fintype V] [LinearOrder V] (T : SimpleGraph V) (hT : T.IsTree)
    (r : V) (c : Sym2 V → ℝ) (e : Sym2 V) : Option (Sym2 V) := by
  classical
  exact if e ∈ T.edgeSet then none
    else Sym2.lift ⟨fun u v ↦
      if u ≤ v then
        jumpPathMinEdge (hT.parent r) (treeDepth hT r) r c (Nat.log 2 (Fintype.card V)) u v
      else
        jumpPathMinEdge (hT.parent r) (treeDepth hT r) r c (Nat.log 2 (Fintype.card V)) v u,
      by
        intro u v
        by_cases h : u ≤ v
        · by_cases h' : v ≤ u
          · have heq : u = v := le_antisymm h h'
            subst heq; simp
          · simp [h, h']
        · have h' : v ≤ u := le_of_not_ge h
          simp [h, h']⟩ e

/-- Algorithm 1 outputs `none` (`'No'`) on every tree edge `e ∈ E_T` (`main.tex:236-238`). -/
theorem alg1UpperEdge_of_mem [Fintype V] [LinearOrder V] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) (c : Sym2 V → ℝ) {e : Sym2 V} (he : e ∈ T.edgeSet) :
    alg1UpperEdge T hT r c e = none := by
  unfold alg1UpperEdge
  simp [he]

/-- **Correctness of Algorithm 1** (`main.tex:221-248`): for every non-tree edge `e ∈ E_G \ E_T`,
`alg1UpperEdge` returns `some e'` where `e'` is an MSTP upper-tolerance replacement edge for `e`. -/
theorem alg1UpperEdge_spec [Fintype V] [LinearOrder V] {G T : SimpleGraph V} (hT : T.IsTree)
    (r : V) (c : Sym2 V → ℝ) {e : Sym2 V} (heG : e ∈ G.edgeSet) (heT : e ∉ T.edgeSet) :
    ∃ e', alg1UpperEdge T hT r c e = some e' ∧ IsUpperReplacement G c hT e e' := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := G.ne_of_adj (G.mem_edgeSet.mp heG)
    unfold alg1UpperEdge
    simp only [heT, ↓reduceIte, Sym2.lift_mk]
    split_ifs with hle
    · have hspec := jumpPathMinEdge_spec hT r c u v
      cases hres : jumpPathMinEdge (hT.parent r) (treeDepth hT r) r c
          (Nat.log 2 (Fintype.card V)) u v with
      | none =>
        rw [hres, isOptMinEdge_none_iff] at hspec
        have hlen : (treePath hT u v).length = 0 := by
          simpa [Walk.length_edges] using congrArg List.length hspec
        exact absurd (Walk.eq_of_length_eq_zero hlen) huv
      | some e' =>
        rw [hres, isOptMinEdge_some_iff] at hspec
        refine ⟨e', rfl, isUpperReplacement_iff.mpr
          ⟨heG, heT, (mem_treePathEdgeSet_mk hT).mpr hspec.1, fun e'' he'' ↦
            hspec.2 e'' ((mem_treePathEdgeSet_mk hT).mp he'')⟩⟩
    · have hspec := jumpPathMinEdge_spec hT r c v u
      cases hres : jumpPathMinEdge (hT.parent r) (treeDepth hT r) r c
          (Nat.log 2 (Fintype.card V)) v u with
      | none =>
        rw [hres, isOptMinEdge_none_iff] at hspec
        have hlen : (treePath hT v u).length = 0 := by
          simpa [Walk.length_edges] using congrArg List.length hspec
        exact absurd (Walk.eq_of_length_eq_zero hlen) huv.symm
      | some e' =>
        rw [hres, isOptMinEdge_some_iff] at hspec
        have hrev : ∀ x : Sym2 V, x ∈ (treePath hT u v).edges ↔ x ∈ (treePath hT v u).edges := by
          intro x
          rw [← treePath_reverse hT u v, Walk.edges_reverse, List.mem_reverse]
        refine ⟨e', rfl, isUpperReplacement_iff.mpr
          ⟨heG, heT, (mem_treePathEdgeSet_mk hT).mpr ((hrev e').mpr hspec.1),
            fun e'' he'' ↦ hspec.2 e'' ((hrev e'').mp ((mem_treePathEdgeSet_mk hT).mp he''))⟩⟩

/-- Under injective capacities on `G.edgeSet`, `alg1UpperEdge` uniquely characterizes
`IsUpperReplacement` on every edge of `G`. -/
theorem alg1UpperEdge_eq_some_iff [Fintype V] [LinearOrder V] {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) (r : V) {c : Sym2 V → ℝ} (hinj : Set.InjOn c G.edgeSet)
    {e e' : Sym2 V} (heG : e ∈ G.edgeSet) :
    alg1UpperEdge T hT r c e = some e' ↔ IsUpperReplacement G c hT e e' := by
  constructor
  · intro h
    by_cases heT : e ∈ T.edgeSet
    · rw [alg1UpperEdge_of_mem hT r c heT] at h
      exact absurd h (by simp)
    · obtain ⟨e₀, he₀, hrep⟩ := alg1UpperEdge_spec hT r c heG heT
      rw [he₀] at h
      cases h
      exact hrep
  · intro hrep
    obtain ⟨e₀, he₀, hrep₀⟩ := alg1UpperEdge_spec hT r c hrep.mem_graph hrep.notMem_tree
    rw [he₀, hrep₀.unique_of_injOn hTG hinj hrep]

/-- Total operation count of Algorithm 1 on an `(n, m)`-graph: jump-pointer preprocessing plus
one membership test and binary-lifting query per edge (`main.tex:219`). -/
def alg1TotalCost (n m : ℕ) : ℕ :=
  jumpPreprocessCost n + m * (jumpQueryCost n + 1)

/-- **Complexity of Algorithm 1** (`main.tex:219`): on a connected `(n, m)`-graph (`n ≤ m + 1`),
`alg1TotalCost n m ≤ (3 * m + 1) * Nat.log 2 n + (5 * m + 1)`, i.e., `O(m log n)`. -/
theorem alg1TotalCost_le {n m : ℕ} (hconn : n ≤ m + 1) :
    alg1TotalCost n m ≤ (3 * m + 1) * Nat.log 2 n + (5 * m + 1) := by
  unfold alg1TotalCost
  rw [jumpPreprocessCost_eq, jumpQueryCost_eq]
  have h1 : n * (Nat.log 2 n + 1) ≤ (m + 1) * (Nat.log 2 n + 1) :=
    Nat.mul_le_mul_right _ hconn
  calc n * (Nat.log 2 n + 1) + m * (2 * Nat.log 2 n + 3 + 1)
      ≤ (m + 1) * (Nat.log 2 n + 1) + m * (2 * Nat.log 2 n + 3 + 1) :=
        Nat.add_le_add_right h1 _
    _ = (3 * m + 1) * Nat.log 2 n + (5 * m + 1) := by ring

end Algorithm1

section MergeSortDesc

/-- Merge two lists sorted in non-increasing order of `key`. -/
noncomputable def mergeDesc {α : Type*} (key : α → ℝ) : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if key y ≤ key x then x :: mergeDesc key xs (y :: ys)
    else y :: mergeDesc key (x :: xs) ys

private theorem mergeDesc_perm {α : Type*} (key : α → ℝ) :
    ∀ xs ys : List α, (mergeDesc key xs ys).Perm (xs ++ ys)
  | [], ys => by simp [mergeDesc]
  | x :: xs, [] => by simp [mergeDesc]
  | x :: xs, y :: ys => by
    unfold mergeDesc
    split_ifs
    · exact (mergeDesc_perm key xs (y :: ys)).cons x
    · exact ((mergeDesc_perm key (x :: xs) ys).cons y).trans List.perm_middle.symm

private theorem mergeDesc_pairwise {α : Type*} (key : α → ℝ) :
    ∀ xs ys : List α,
      xs.Pairwise (fun a b ↦ key b ≤ key a) → ys.Pairwise (fun a b ↦ key b ≤ key a) →
      (mergeDesc key xs ys).Pairwise (fun a b ↦ key b ≤ key a)
  | [], ys, _, hys => by simpa [mergeDesc] using hys
  | x :: xs, [], hxs, _ => by simpa [mergeDesc] using hxs
  | x :: xs, y :: ys, hxs, hys => by
    unfold mergeDesc
    rw [List.pairwise_cons] at hxs hys
    split_ifs with hxy
    · rw [List.pairwise_cons]
      refine ⟨fun z hz ↦ ?_, mergeDesc_pairwise key xs (y :: ys) hxs.2 (List.pairwise_cons.mpr hys)⟩
      have hmem := (mergeDesc_perm key xs (y :: ys)).mem_iff.mp hz
      rcases List.mem_append.mp hmem with h1 | h2
      · exact hxs.1 z h1
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · exact hxy
        · exact (hys.1 z h2').trans hxy
    · have hyx : key x ≤ key y := le_of_not_ge hxy
      rw [List.pairwise_cons]
      refine ⟨fun z hz ↦ ?_, mergeDesc_pairwise key (x :: xs) ys (List.pairwise_cons.mpr hxs) hys.2⟩
      have hmem := (mergeDesc_perm key (x :: xs) ys).mem_iff.mp hz
      rcases List.mem_append.mp hmem with h1 | h2
      · rcases List.mem_cons.mp h1 with rfl | h1'
        · exact hyx
        · exact (hxs.1 z h1').trans hyx
      · exact hys.1 z h2

/-- Top-down merge sort in non-increasing order of `key : α → ℝ` (`main.tex:282`). -/
noncomputable def mergeSortDesc {α : Type*} (key : α → ℝ) : List α → List α
  | [] => []
  | [x] => [x]
  | a :: b :: xs =>
    let half := (xs.length + 2) / 2
    mergeDesc key (mergeSortDesc key ((a :: b :: xs).take half))
      (mergeSortDesc key ((a :: b :: xs).drop half))
termination_by xs => xs.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

theorem mergeSortDesc_perm {α : Type*} (key : α → ℝ) :
    ∀ xs : List α, (mergeSortDesc key xs).Perm xs
  | [] => by simp [mergeSortDesc]
  | [x] => by simp [mergeSortDesc]
  | a :: b :: xs => by
    unfold mergeSortDesc
    set half := (xs.length + 2) / 2
    have h1 := mergeSortDesc_perm key ((a :: b :: xs).take half)
    have h2 := mergeSortDesc_perm key ((a :: b :: xs).drop half)
    exact (mergeDesc_perm key _ _).trans
      ((h1.append h2).trans (by rw [List.take_append_drop]))
termination_by xs => xs.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

theorem mergeSortDesc_pairwise {α : Type*} (key : α → ℝ) :
    ∀ xs : List α, (mergeSortDesc key xs).Pairwise (fun a b ↦ key b ≤ key a)
  | [] => by simp [mergeSortDesc]
  | [x] => by simp [mergeSortDesc]
  | a :: b :: xs => by
    unfold mergeSortDesc
    set half := (xs.length + 2) / 2
    exact mergeDesc_pairwise key _ _
      (mergeSortDesc_pairwise key ((a :: b :: xs).take half))
      (mergeSortDesc_pairwise key ((a :: b :: xs).drop half))
termination_by xs => xs.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

/-- Exact worst-case comparison count recurrence for `mergeSortDesc` on a list of length `L`. -/
def mergeSortCost : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | k + 2 =>
    let half := (k + 2) / 2
    mergeSortCost half + mergeSortCost (k + 2 - half) + (k + 2)
termination_by k => k
decreasing_by all_goals omega

/-- Exact `L * Nat.clog 2 L` comparison bound for top-down merge sort (`O(L log L)`). -/
theorem mergeSortCost_le : ∀ L : ℕ, mergeSortCost L ≤ L * Nat.clog 2 L := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    match L with
    | 0 => simp [mergeSortCost]
    | 1 => simp [mergeSortCost]
    | k + 2 =>
      unfold mergeSortCost
      set half := (k + 2) / 2
      have h1 : half < k + 2 := by omega
      have h2 : k + 2 - half < k + 2 := by omega
      have hc1 : Nat.clog 2 half + 1 ≤ Nat.clog 2 (k + 2) := by
        have hle : half ≤ (k + 2 + 1) / 2 := by omega
        have hmono : Nat.clog 2 half ≤ Nat.clog 2 ((k + 2 + 1) / 2) :=
          Nat.clog_mono_right 2 hle
        have hclog : Nat.clog 2 (k + 2) = Nat.clog 2 ((k + 2 + 1) / 2) + 1 :=
          Nat.clog_of_one_lt (by norm_num) (by omega)
        omega
      have hc2 : Nat.clog 2 (k + 2 - half) + 1 ≤ Nat.clog 2 (k + 2) := by
        have hle : k + 2 - half ≤ (k + 2 + 1) / 2 := by omega
        have hmono : Nat.clog 2 (k + 2 - half) ≤ Nat.clog 2 ((k + 2 + 1) / 2) :=
          Nat.clog_mono_right 2 hle
        have hclog : Nat.clog 2 (k + 2) = Nat.clog 2 ((k + 2 + 1) / 2) + 1 :=
          Nat.clog_of_one_lt (by norm_num) (by omega)
        omega
      have ih1 := ih half h1
      have ih2 := ih (k + 2 - half) h2
      have hm1 : half * Nat.clog 2 half + half ≤ half * Nat.clog 2 (k + 2) := by
        calc half * Nat.clog 2 half + half = half * (Nat.clog 2 half + 1) := by ring
          _ ≤ half * Nat.clog 2 (k + 2) := Nat.mul_le_mul_left half hc1
      have hm2 : (k + 2 - half) * Nat.clog 2 (k + 2 - half) + (k + 2 - half) ≤
          (k + 2 - half) * Nat.clog 2 (k + 2) := by
        calc (k + 2 - half) * Nat.clog 2 (k + 2 - half) + (k + 2 - half)
            = (k + 2 - half) * (Nat.clog 2 (k + 2 - half) + 1) := by ring
          _ ≤ (k + 2 - half) * Nat.clog 2 (k + 2) := Nat.mul_le_mul_left _ hc2
      have hsplit : half + (k + 2 - half) = k + 2 := by omega
      calc mergeSortCost half + mergeSortCost (k + 2 - half) + (k + 2)
          ≤ half * Nat.clog 2 half + (k + 2 - half) * Nat.clog 2 (k + 2 - half) +
              (half + (k + 2 - half)) := by omega
        _ = (half * Nat.clog 2 half + half) +
              ((k + 2 - half) * Nat.clog 2 (k + 2 - half) + (k + 2 - half)) := by ring
        _ ≤ half * Nat.clog 2 (k + 2) + (k + 2 - half) * Nat.clog 2 (k + 2) :=
              Nat.add_le_add hm1 hm2
        _ = (half + (k + 2 - half)) * Nat.clog 2 (k + 2) := by ring
        _ = (k + 2) * Nat.clog 2 (k + 2) := by rw [hsplit]

end MergeSortDesc

section Algorithm2

/-- Ancestor-descendant multigraph edge produced by splitting a non-tree edge `orig = s(x, y)`
at `z = LCA(x, y)` (`main.tex:252`). Tagging each half-edge with `orig` preserves parallel
copies to edges of `T` in the multigraph `G'`. -/
@[ext]
structure HalfEdge (n : ℕ) where
  /-- Descendant endpoint (`x` or `y`). -/
  desc : Fin n
  /-- Ancestor endpoint (`LCA(x, y)`). -/
  anc : Fin n
  /-- Original non-tree edge `s(x, y) ∈ E_G \ E_T`. -/
  orig : Sym2 (Fin n)
  deriving DecidableEq

/-- Split a list of oriented non-tree edges into the ancestor-descendant multigraph edge list
`E' = E_{G'} \ E_T` (`main.tex:252, 273-282`). -/
def splitToHalfEdges {n : ℕ} (lcaFn : Fin n → Fin n → Fin n) :
    List (Fin n × Fin n) → List (HalfEdge n)
  | [] => []
  | (x, y) :: es =>
    let z := lcaFn x y
    ⟨x, z, s(x, y)⟩ :: ⟨y, z, s(x, y)⟩ :: splitToHalfEdges lcaFn es

theorem length_splitToHalfEdges {n : ℕ} (lcaFn : Fin n → Fin n → Fin n)
    (es : List (Fin n × Fin n)) :
    (splitToHalfEdges lcaFn es).length = 2 * es.length := by
  induction es with
  | nil => simp [splitToHalfEdges]
  | cons p es ih =>
    rcases p with ⟨x, y⟩
    simp [splitToHalfEdges, ih]
    omega

theorem mem_splitToHalfEdges {n : ℕ} (lcaFn : Fin n → Fin n → Fin n)
    (es : List (Fin n × Fin n)) (h : HalfEdge n) :
    h ∈ splitToHalfEdges lcaFn es ↔
      ∃ x y : Fin n, (x, y) ∈ es ∧
        (h = ⟨x, lcaFn x y, s(x, y)⟩ ∨ h = ⟨y, lcaFn x y, s(x, y)⟩) := by
  induction es with
  | nil => simp [splitToHalfEdges]
  | cons p es ih =>
    rcases p with ⟨a, b⟩
    simp only [splitToHalfEdges, List.mem_cons, ih]
    constructor
    · rintro (rfl | rfl | ⟨x, y, hxy, hEq⟩)
      · exact ⟨a, b, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨a, b, Or.inl rfl, Or.inr rfl⟩
      · exact ⟨x, y, Or.inr hxy, hEq⟩
    · rintro ⟨x, y, hmem, hEq⟩
      rcases hmem with hhead | htail
      · cases hhead
        rcases hEq with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨x, y, htail, hEq⟩)

/-- **Multigraph split equivalence** (`main.tex:252`): if `nonTreePairs` enumerates all non-tree
edges `E_G \ E_T`, then a tree edge `e` lies on the vertical path `T(h.desc, h.anc)` of some
half-edge `h` with `h.orig = e'` iff `e' ∈ E_G \ E_T` and `e ∈ T(e')`. -/
theorem halfEdges_cover_iff {n : ℕ} {G T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    {nonTreePairs : List (Fin n × Fin n)}
    (hpairs : ∀ e' : Sym2 (Fin n),
      (∃ x y, (x, y) ∈ nonTreePairs ∧ s(x, y) = e') ↔ e' ∈ G.edgeSet ∧ e' ∉ T.edgeSet)
    (e e' : Sym2 (Fin n)) :
    (∃ h ∈ splitToHalfEdges (lca hT r) nonTreePairs,
      e ∈ (treePath hT h.desc h.anc).edges ∧ h.orig = e') ↔
      e' ∈ G.edgeSet ∧ e' ∉ T.edgeSet ∧ e ∈ treePathEdgeSet hT e' := by
  constructor
  · rintro ⟨h, hh, he_on, rfl⟩
    obtain ⟨x, y, hxy, hcase⟩ := (mem_splitToHalfEdges _ _ _).mp hh
    have hnt : s(x, y) ∈ G.edgeSet ∧ s(x, y) ∉ T.edgeSet := (hpairs s(x, y)).mp ⟨x, y, hxy, rfl⟩
    rcases hcase with rfl | rfl
    · refine ⟨hnt.1, hnt.2, (mem_treePathEdgeSet_mk hT).mpr ?_⟩
      exact (mem_treePath_edges_iff_lca_union hT r x y e).mpr (Or.inl he_on)
    · refine ⟨hnt.1, hnt.2, (mem_treePathEdgeSet_mk hT).mpr ?_⟩
      exact (mem_treePath_edges_iff_lca_union hT r x y e).mpr (Or.inr he_on)
  · rintro ⟨he'G, he'T, he_on⟩
    obtain ⟨x, y, hxy, rfl⟩ := (hpairs e').mpr ⟨he'G, he'T⟩
    have hmem :=
      (mem_treePath_edges_iff_lca_union hT r x y e).mp ((mem_treePathEdgeSet_mk hT).mp he_on)
    rcases hmem with hx | hy
    · exact ⟨⟨x, lca hT r x y, s(x, y)⟩,
        (mem_splitToHalfEdges _ _ _).mpr ⟨x, y, hxy, Or.inl rfl⟩, hx, rfl⟩
    · exact ⟨⟨y, lca hT r x y, s(x, y)⟩,
        (mem_splitToHalfEdges _ _ _).mpr ⟨x, y, hxy, Or.inr rfl⟩, hy, rfl⟩

/-- Inner contraction loop of **Algorithm 2** (`main.tex:288-302`) as a
`(DisjointSet.spec n).Client`: walks up the contracted tree `T'` from `top z` to `anc`, assigning
`orig` to every uncontracted tree edge `s(cur, par cur)` and merging `cur` with `par cur` in DJS. -/
def contractPathClient {n : ℕ} (par : Fin n → Fin n) (orig : Sym2 (Fin n)) (anc : Fin n) :
    ℕ → Fin n → (Fin n → Fin n) → (Sym2 (Fin n) → Option (Sym2 (Fin n))) →
    (DisjointSet.spec n).Client ((Fin n → Fin n) × (Sym2 (Fin n) → Option (Sym2 (Fin n))))
  | 0, _, top, L => pure (top, L)
  | fuel + 1, z, top, L => do
    let cur := top z
    let eq ← DisjointSet.same cur anc
    if eq then
      pure (top, L)
    else
      let pz := par cur
      let _ ← DisjointSet.union cur pz
      let L' := Function.update L s(cur, pz) (some orig)
      let topPz := top pz
      let top' := fun w ↦ if top w = cur then topPz else top w
      contractPathClient par orig anc fuel pz top' L'

/-- Outer scan loop of **Algorithm 2** (`main.tex:286-303`) as a `(DisjointSet.spec n).Client`:
scans sorted half-edges in decreasing capacity order. -/
def alg2ScanClient {n : ℕ} (par : Fin n → Fin n) :
    List (HalfEdge n) → (Fin n → Fin n) → (Sym2 (Fin n) → Option (Sym2 (Fin n))) →
    (DisjointSet.spec n).Client ((Fin n → Fin n) × (Sym2 (Fin n) → Option (Sym2 (Fin n))))
  | [], top, L => pure (top, L)
  | h :: hs, top, L => do
    let (top', L') ← contractPathClient par h.orig h.anc n h.desc top L
    alg2ScanClient par hs top' L'

/-- Full **Algorithm 2** (`main.tex:259-307`) DJS client: splits `nonTreePairs` via `lcaFn`,
sorts the resulting half-edges in decreasing capacity order, and runs `alg2ScanClient` from
the discrete initial partition and `L = fun _ ↦ none`. -/
noncomputable def alg2Client {n : ℕ} (par : Fin n → Fin n) (lcaFn : Fin n → Fin n → Fin n)
    (c : Sym2 (Fin n) → ℝ) (nonTreePairs : List (Fin n × Fin n)) :
    (DisjointSet.spec n).Client (Sym2 (Fin n) → Option (Sym2 (Fin n))) := do
  let sorted := mergeSortDesc (fun h : HalfEdge n ↦ c h.orig) (splitToHalfEdges lcaFn nonTreePairs)
  let (_, L) ← alg2ScanClient par sorted id (fun _ ↦ none)
  pure L

/-- Output replacement-edge table `L[]` produced by concrete Tarjan Union-Find execution of
Algorithm 2 (`main.tex:259-307`). -/
noncomputable def alg2LowerTable {n : ℕ} (par : Fin n → Fin n) (lcaFn : Fin n → Fin n → Fin n)
    (c : Sym2 (Fin n) → ℝ) (nonTreePairs : List (Fin n × Fin n)) :
    Sym2 (Fin n) → Option (Sym2 (Fin n)) :=
  (UnionFind.run (UnionFind.init n) (alg2Client par lcaFn c nonTreePairs)).value

/-- Inner-loop contraction invariant of Algorithm 2 (`main.tex:254-256`). -/
private structure Alg2InnerInv {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    (c : Sym2 (Fin n) → ℝ) (processed : List (HalfEdge n)) (curEdge : Option (HalfEdge n))
    (stopAt : Fin n) (p : Partition n) (top : Fin n → Fin n)
    (L : Sym2 (Fin n) → Option (Sym2 (Fin n))) : Prop where
  rel_iff : ∀ u v : Fin n, p.rel u v = true ↔ top u = top v
  top_anc : ∀ v : Fin n, IsAncestor hT r (top v) v
  top_idem : ∀ v : Fin n, top (top v) = top v
  convex : ∀ v w : Fin n, IsAncestor hT r (top v) w → IsAncestor hT r w v → top w = top v
  assigned_iff : ∀ v : Fin n, v ≠ r → (L s(v, hT.parent r v) = none ↔ top v = v)
  covered_iff : ∀ v : Fin n, v ≠ r →
    (top v ≠ v ↔
      (∃ h ∈ processed, s(v, hT.parent r v) ∈ (treePath hT h.desc h.anc).edges) ∨
      (∃ h, curEdge = some h ∧ s(v, hT.parent r v) ∈ (treePath hT h.desc stopAt).edges))
  opt_L : ∀ v : Fin n, v ≠ r → ∀ e' : Sym2 (Fin n), L s(v, hT.parent r v) = some e' →
    ((∃ h ∈ processed, s(v, hT.parent r v) ∈ (treePath hT h.desc h.anc).edges ∧ h.orig = e') ∨
     (∃ h, curEdge = some h ∧
        s(v, hT.parent r v) ∈ (treePath hT h.desc stopAt).edges ∧ h.orig = e')) ∧
    (∀ h ∈ processed, s(v, hT.parent r v) ∈ (treePath hT h.desc h.anc).edges → c h.orig ≤ c e') ∧
    (∀ h, curEdge = some h →
        s(v, hT.parent r v) ∈ (treePath hT h.desc stopAt).edges → c h.orig ≤ c e')
  L_none_outside : ∀ e : Sym2 (Fin n), e ∉ T.edgeSet → L e = none

private theorem parent_edge_eq_iff {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    {u v : Fin n} (hu : u ≠ r) (hv : v ≠ r) :
    s(u, hT.parent r u) = s(v, hT.parent r v) ↔ u = v := by
  constructor
  · intro heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · have hdu := treeDepth_parent hT r hu
      have hdv := treeDepth_parent hT r hv
      rw [h2, h1] at hdu
      omega
  · rintro rfl; rfl

private theorem mem_treePath_parent_edge_iff {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (r : Fin n) {a d v : Fin n} (had : IsAncestor hT r a d) (hv : v ≠ r) :
    s(v, hT.parent r v) ∈ (treePath hT d a).edges ↔
      IsAncestor hT r v d ∧ IsAncestor hT r a (hT.parent r v) := by
  rw [mem_treePath_edges_iff_edgeSide hT (hT.adj_parent r hv)]
  have hdv : treeDepth hT r v = treeDepth hT r (hT.parent r v) + 1 :=
    (treeDepth_parent hT r hv).symm
  have hside := mem_edgeSide_iff_isAncestor hT r (hT.adj_parent r hv).symm hdv
  rw [hside d, hside a]
  constructor
  · intro hiff
    by_cases hvd : IsAncestor hT r v d
    · have hna : ¬IsAncestor hT r v a := hiff.mp hvd
      have hd_lt : treeDepth hT r a < treeDepth hT r v := by
        by_contra hge
        exact hna (isAncestor_of_isAncestor_of_depth_le hT r hvd had (by omega))
      have hda_le : treeDepth hT r a ≤ treeDepth hT r (hT.parent r v) := by omega
      have hpa_d : IsAncestor hT r (hT.parent r v) d :=
        isAncestor_trans hT r (parent_isAncestor hT r v) hvd
      exact ⟨hvd, isAncestor_of_isAncestor_of_depth_le hT r had hpa_d hda_le⟩
    · exfalso
      have hva : IsAncestor hT r v a := by
        by_contra hna; exact hvd (hiff.mpr hna)
      exact hvd (isAncestor_trans hT r hva had)
  · rintro ⟨hvd, hapv⟩
    have hna : ¬IsAncestor hT r v a := by
      intro hva
      have h1 := depth_le_of_isAncestor hT r hva
      have h2 := depth_le_of_isAncestor hT r hapv
      omega
    exact ⟨fun _ ↦ hna, fun _ ↦ hvd⟩

private theorem alg2InnerInv_init {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    (c : Sym2 (Fin n) → ℝ) :
    Alg2InnerInv hT r c [] none r (Partition.discrete n) id (fun _ ↦ none) where
  rel_iff u v := Partition.rel_discrete_eq_true
  top_anc v := isAncestor_refl hT r v
  top_idem _ := rfl
  convex v w h1 h2 := isAncestor_antisymm hT r h2 h1
  assigned_iff _ _ := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  covered_iff _ _ := by simp
  opt_L _ _ _ h := by simp at h
  L_none_outside _ _ := rfl

private theorem alg2InnerInv_start_edge {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (r : Fin n) (c : Sym2 (Fin n) → ℝ) {processed : List (HalfEdge n)} (h : HalfEdge n)
    {p : Partition n} {top : Fin n → Fin n} {L : Sym2 (Fin n) → Option (Sym2 (Fin n))}
    (hinv : Alg2InnerInv hT r c processed none r p top L) :
    Alg2InnerInv hT r c processed (some h) h.desc p top L := by
  have hnil : (treePath hT h.desc h.desc).edges = [] := by
    have : treePath hT h.desc h.desc = Walk.nil := (eq_treePath hT Walk.IsPath.nil).symm
    simp [this]
  refine ⟨hinv.rel_iff, hinv.top_anc, hinv.top_idem, hinv.convex, hinv.assigned_iff, ?_, ?_,
    hinv.L_none_outside⟩
  · intro v hv
    rw [hinv.covered_iff v hv]
    simp [hnil]
  · intro v hv e' hL
    obtain ⟨h1, h2, _⟩ := hinv.opt_L v hv e' hL
    refine ⟨by simpa [hnil] using h1, h2, fun h' hh' hem ↦ ?_⟩
    cases hh'
    simp [hnil] at hem

private theorem alg2InnerInv_finish_edge {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (r : Fin n) (c : Sym2 (Fin n) → ℝ) {processed : List (HalfEdge n)} {h : HalfEdge n}
    (hge : ∀ h' ∈ processed, c h.orig ≤ c h'.orig)
    {z : Fin n} (hz_anc : IsAncestor hT r h.anc z) (hz_desc : IsAncestor hT r z h.desc)
    {p : Partition n} {top : Fin n → Fin n} {L : Sym2 (Fin n) → Option (Sym2 (Fin n))}
    (hinv : Alg2InnerInv hT r c processed (some h) z p top L)
    (hdone : p.rel (top z) h.anc = true) :
    Alg2InnerInv hT r c (h :: processed) none r p top L := by
  have htop_eq : top z = top h.anc := by
    have := (hinv.rel_iff (top z) h.anc).mp hdone
    rwa [hinv.top_idem] at this
  have htopz_anc : IsAncestor hT r (top z) h.anc := by
    rw [htop_eq]; exact hinv.top_anc h.anc
  have hanc_desc : IsAncestor hT r h.anc h.desc := isAncestor_trans hT r hz_anc hz_desc
  have hcover_upper : ∀ v : Fin n, v ≠ r →
      s(v, hT.parent r v) ∈ (treePath hT h.desc h.anc).edges →
      s(v, hT.parent r v) ∉ (treePath hT h.desc z).edges → top v ≠ v := by
    intro v hv hon hnot
    obtain ⟨hvd, hapv⟩ := (mem_treePath_parent_edge_iff hT r hanc_desc hv).mp hon
    have hvz : IsAncestor hT r v z := by
      have hdv_le : treeDepth hT r v ≤ treeDepth hT r z := by
        by_contra hgt
        have hzp : IsAncestor hT r z (hT.parent r v) := by
          have hdp := treeDepth_parent hT r hv
          exact isAncestor_of_isAncestor_of_depth_le hT r hz_desc
            (isAncestor_trans hT r (parent_isAncestor hT r v) hvd) (by omega)
        exact hnot ((mem_treePath_parent_edge_iff hT r hz_desc hv).mpr ⟨hvd, hzp⟩)
      exact isAncestor_of_isAncestor_of_depth_le hT r hvd hz_desc hdv_le
    have htopz_v : IsAncestor hT r (top z) v :=
      isAncestor_trans hT r htopz_anc (isAncestor_trans hT r hapv (parent_isAncestor hT r v))
    have htopv : top v = top z := hinv.convex z v htopz_v hvz
    intro hfix
    rw [hfix] at htopv
    have h1 := depth_le_of_isAncestor hT r htopz_anc
    have h2 := depth_le_of_isAncestor hT r hapv
    have h3 := treeDepth_parent hT r hv
    rw [← htopv] at h1
    omega
  refine ⟨hinv.rel_iff, hinv.top_anc, hinv.top_idem, hinv.convex, hinv.assigned_iff, ?_, ?_,
    hinv.L_none_outside⟩
  · intro v hv
    rw [hinv.covered_iff v hv]
    simp only [List.mem_cons, Option.some.injEq, reduceCtorEq, false_and,
      exists_false, or_false]
    constructor
    · rintro (⟨h', hh', hon⟩ | ⟨h', rfl, hon⟩)
      · exact ⟨h', Or.inr hh', hon⟩
      · obtain ⟨hvd, hzp⟩ := (mem_treePath_parent_edge_iff hT r hz_desc hv).mp hon
        exact ⟨h, Or.inl rfl, (mem_treePath_parent_edge_iff hT r hanc_desc hv).mpr
          ⟨hvd, isAncestor_trans hT r hz_anc hzp⟩⟩
    · rintro ⟨h', hh' | hh', hon⟩
      · subst h'
        by_cases hz : s(v, hT.parent r v) ∈ (treePath hT h.desc z).edges
        · exact Or.inr ⟨h, rfl, hz⟩
        · have hne := hcover_upper v hv hon hz
          have hcov := (hinv.covered_iff v hv).mp hne
          rcases hcov with h1 | ⟨h', hh', hon'⟩
          · exact Or.inl h1
          · cases hh'; exact absurd hon' hz
      · exact Or.inl ⟨h', hh', hon⟩
  · intro v hv e' hL
    obtain ⟨h1, h2, h3⟩ := hinv.opt_L v hv e' hL
    refine ⟨?_, ?_, fun _ hh' _ ↦ absurd hh' (by simp)⟩
    · left
      rcases h1 with ⟨h', hh', hon, rfl⟩ | ⟨h', hh', hon, rfl⟩
      · exact ⟨h', List.mem_cons_of_mem _ hh', hon, rfl⟩
      · cases hh'
        obtain ⟨hvd, hzp⟩ := (mem_treePath_parent_edge_iff hT r hz_desc hv).mp hon
        exact ⟨h, List.mem_cons_self,
          (mem_treePath_parent_edge_iff hT r hanc_desc hv).mpr
            ⟨hvd, isAncestor_trans hT r hz_anc hzp⟩, rfl⟩
    · intro h' hh' hon
      rcases List.mem_cons.mp hh' with rfl | hh'
      · rcases h1 with ⟨h₀, hh₀, _, rfl⟩ | ⟨h₀, hh₀, _, rfl⟩
        · exact hge h₀ hh₀
        · cases hh₀; exact le_rfl
      · exact h2 h' hh' hon

private theorem alg2InnerInv_step {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    (c : Sym2 (Fin n) → ℝ) {processed : List (HalfEdge n)} {h : HalfEdge n}
    (hge : ∀ h' ∈ processed, c h.orig ≤ c h'.orig)
    {z : Fin n} (hz_anc : IsAncestor hT r h.anc z) (hz_desc : IsAncestor hT r z h.desc)
    {p : Partition n} {top : Fin n → Fin n} {L : Sym2 (Fin n) → Option (Sym2 (Fin n))}
    (hinv : Alg2InnerInv hT r c processed (some h) z p top L)
    (hneq : p.rel (top z) h.anc = false) :
    let cur := top z
    let pz := hT.parent r cur
    let L' := Function.update L s(cur, pz) (some h.orig)
    let topPz := top pz
    let top' := fun w ↦ if top w = cur then topPz else top w
    cur ≠ r ∧ p.rel cur pz = false ∧
      IsAncestor hT r h.anc pz ∧ IsAncestor hT r pz h.desc ∧
      treeDepth hT r (top' pz) < treeDepth hT r cur ∧
      Alg2InnerInv hT r c processed (some h) pz (p.merge cur pz) top' L' := by
  intro cur pz L' topPz top'
  have hcur_idem : top cur = cur := hinv.top_idem z
  have hcur_anc_z : IsAncestor hT r cur z := hinv.top_anc z
  have hcur_desc : IsAncestor hT r cur h.desc := isAncestor_trans hT r hcur_anc_z hz_desc
  have hd_anc_lt_cur : treeDepth hT r h.anc < treeDepth hT r cur := by
    by_contra hge_d
    have hcur_le_anc : IsAncestor hT r cur h.anc :=
      isAncestor_of_isAncestor_of_depth_le hT r hcur_anc_z hz_anc (by omega)
    have htop_anc : top h.anc = cur := hinv.convex z h.anc hcur_le_anc hz_anc
    have hrel : p.rel cur h.anc = true :=
      (hinv.rel_iff cur h.anc).mpr (hcur_idem.trans htop_anc.symm)
    rw [hrel] at hneq
    exact Bool.noConfusion hneq
  have hcur_ne_r : cur ≠ r := by
    intro hr; rw [hr, treeDepth_root] at hd_anc_lt_cur; omega
  have hdpz : treeDepth hT r pz + 1 = treeDepth hT r cur := treeDepth_parent hT r hcur_ne_r
  have hpz_ne_cur : topPz ≠ cur := by
    intro heq
    have h1 := depth_le_of_isAncestor hT r (hinv.top_anc pz)
    change treeDepth hT r topPz ≤ treeDepth hT r pz at h1
    rw [heq] at h1
    omega
  have hrel_cur_pz : p.rel cur pz = false := by
    rw [Bool.eq_false_iff]
    intro htrue
    have heq := (hinv.rel_iff cur pz).mp htrue
    rw [hcur_idem] at heq
    exact hpz_ne_cur heq.symm
  have hanc_pz : IsAncestor hT r h.anc pz :=
    isAncestor_of_isAncestor_of_depth_le hT r hz_anc
      (isAncestor_trans hT r (parent_isAncestor hT r cur) hcur_anc_z) (by omega)
  have hpz_desc : IsAncestor hT r pz h.desc :=
    isAncestor_trans hT r (parent_isAncestor hT r cur) hcur_desc
  have htop'_pz : top' pz = topPz := by
    simp only [top']
    split_ifs with h'
    · exact absurd h' hpz_ne_cur
    · rfl
  have hdepth_lt : treeDepth hT r (top' pz) < treeDepth hT r cur := by
    rw [htop'_pz]
    have h1 := depth_le_of_isAncestor hT r (hinv.top_anc pz)
    change treeDepth hT r topPz ≤ treeDepth hT r pz at h1
    omega
  have hcur_not_cov : ¬((∃ h' ∈ processed, s(cur, pz) ∈ (treePath hT h'.desc h'.anc).edges) ∨
      (∃ h', some h = some h' ∧ s(cur, pz) ∈ (treePath hT h'.desc z).edges)) := by
    rw [← hinv.covered_iff cur hcur_ne_r]
    exact not_not.mpr hcur_idem
  have hcur_on_pz : s(cur, pz) ∈ (treePath hT h.desc pz).edges :=
    (mem_treePath_parent_edge_iff hT r hpz_desc hcur_ne_r).mpr ⟨hcur_desc, isAncestor_refl hT r pz⟩
  have hinv' : Alg2InnerInv hT r c processed (some h) pz (p.merge cur pz) top' L' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v
      rw [Partition.rel_merge_eq_true, hinv.rel_iff, hinv.rel_iff, hinv.rel_iff,
        hinv.rel_iff, hinv.rel_iff, hcur_idem]
      change (top u = top v ∨ (top u = cur ∧ topPz = top v) ∨ (top u = topPz ∧ cur = top v)) ↔
        (if top u = cur then topPz else top u) = (if top v = cur then topPz else top v)
      split_ifs with hu hv hv
      · exact ⟨fun _ ↦ rfl, fun _ ↦ Or.inl (hu.trans hv.symm)⟩
      · constructor
        · rintro (h1 | ⟨_, h2⟩ | ⟨h1, _⟩)
          · exact absurd (hu.symm.trans h1) (Ne.symm hv)
          · exact h2
          · exact absurd (hu.symm.trans h1) hpz_ne_cur.symm
        · intro heq
          exact Or.inr (Or.inl ⟨hu, heq⟩)
      · constructor
        · rintro (h1 | ⟨h1, _⟩ | ⟨h1, _⟩)
          · exact absurd (h1.trans hv) hu
          · exact absurd h1 hu
          · exact h1
        · intro heq
          exact Or.inr (Or.inr ⟨heq, hv.symm⟩)
      · constructor
        · rintro (h1 | ⟨h1, _⟩ | ⟨_, h2⟩)
          · exact h1
          · exact absurd h1 hu
          · exact absurd h2.symm hv
        · exact Or.inl
    · intro v
      simp only [top']
      split_ifs with hv
      · exact isAncestor_trans hT r (hinv.top_anc pz)
          (isAncestor_trans hT r (parent_isAncestor hT r cur) (hv ▸ hinv.top_anc v))
      · exact hinv.top_anc v
    · intro v
      simp only [top']
      split_ifs with hv h1 h2
      · rfl
      · exact hinv.top_idem pz
      · rw [hinv.top_idem v] at h2
        exact absurd h2 hv
      · exact hinv.top_idem v
    · intro v w h1 h2
      simp only [top'] at h1 ⊢
      split_ifs at h1 with hv
      · by_cases hcur_w : treeDepth hT r cur ≤ treeDepth hT r w
        · have hcw : IsAncestor hT r cur w :=
            isAncestor_of_isAncestor_of_depth_le hT r (hv ▸ hinv.top_anc v) h2 hcur_w
          have htw : top w = cur := hv ▸ hinv.convex v w (hv.symm ▸ hcw) h2
          simp [htw, hv]
        · have hwp : IsAncestor hT r w pz :=
            isAncestor_of_isAncestor_of_depth_le hT r h2
              (isAncestor_trans hT r (parent_isAncestor hT r cur) (hv ▸ hinv.top_anc v)) (by omega)
          have htw : top w = topPz := hinv.convex pz w h1 hwp
          simp [htw, hpz_ne_cur, hv]
      · have htw : top w = top v := hinv.convex v w h1 h2
        simp [htw, hv]
    · intro v hv
      by_cases hvc : v = cur
      · subst hvc
        change L' s(cur, pz) = none ↔ top' cur = cur
        rw [show L' s(cur, pz) = some h.orig from Function.update_self _ _ _]
        simp only [reduceCtorEq, false_iff, top', hcur_idem, ↓reduceIte]
        exact hpz_ne_cur
      · have hne_e : s(v, hT.parent r v) ≠ s(cur, pz) :=
          mt (parent_edge_eq_iff hT r hv hcur_ne_r).mp hvc
        rw [show L' s(v, hT.parent r v) = L s(v, hT.parent r v) from
          Function.update_of_ne hne_e _ _]
        rw [hinv.assigned_iff v hv]
        simp only [top']
        split_ifs with htv
        · constructor
          · intro hvv; rw [hvv] at htv; exact absurd htv hvc
          · intro hvpz
            exfalso
            have h1 := depth_le_of_isAncestor hT r (hinv.top_anc v)
            have h2 := depth_le_of_isAncestor hT r (hinv.top_anc pz)
            change treeDepth hT r topPz ≤ treeDepth hT r pz at h2
            rw [htv] at h1
            rw [hvpz] at h2
            omega
        · exact Iff.rfl
    · intro v hv
      have hmem_pz_iff :
          s(v, hT.parent r v) ∈ (treePath hT h.desc pz).edges ↔
            s(v, hT.parent r v) ∈ (treePath hT h.desc z).edges ∨
            s(v, hT.parent r v) ∈ (treePath hT z cur).edges ∨ v = cur := by
        rw [mem_treePath_parent_edge_iff hT r hpz_desc hv,
          mem_treePath_parent_edge_iff hT r hz_desc hv,
          mem_treePath_parent_edge_iff hT r hcur_anc_z hv]
        constructor
        · rintro ⟨hvd, hpzv⟩
          by_cases hvc : v = cur
          · exact Or.inr (Or.inr hvc)
          · have hdv_gt : treeDepth hT r cur < treeDepth hT r v := by
              have h1 := depth_le_of_isAncestor hT r hpzv
              have h2 := treeDepth_parent hT r hv
              by_contra hle
              have heq : treeDepth hT r (hT.parent r v) = treeDepth hT r pz := by omega
              have hpv_eq : hT.parent r v = pz := by
                have := iter_parent_eq_of_isAncestor hT r hpzv
                rw [heq, Nat.sub_self] at this
                exact this
              have hvd_c : IsAncestor hT r cur v ∨ IsAncestor hT r v cur := by
                by_cases h' : treeDepth hT r cur ≤ treeDepth hT r v
                · exact Or.inl (isAncestor_of_isAncestor_of_depth_le hT r hcur_desc hvd h')
                · exact Or.inr (isAncestor_of_isAncestor_of_depth_le hT r hvd hcur_desc (by omega))
              rcases hvd_c with hcv | hvc'
              · have hcv_eq : cur = v := by
                  have h1' := iter_parent_eq_of_isAncestor hT r hcv
                  have hdeq : treeDepth hT r v = treeDepth hT r cur := by omega
                  rw [hdeq, Nat.sub_self] at h1'
                  exact h1'.symm
                exact hvc hcv_eq.symm
              · have hvc_eq : v = cur := by
                  have h1' := iter_parent_eq_of_isAncestor hT r hvc'
                  have hdeq : treeDepth hT r cur = treeDepth hT r v := by omega
                  rw [hdeq, Nat.sub_self] at h1'
                  exact h1'.symm
                exact hvc hvc_eq
            have hcur_pv : IsAncestor hT r cur (hT.parent r v) := by
              have hdp := treeDepth_parent hT r hv
              exact isAncestor_of_isAncestor_of_depth_le hT r hcur_desc
                (isAncestor_trans hT r (parent_isAncestor hT r v) hvd) (by omega)
            by_cases hvz : treeDepth hT r v ≤ treeDepth hT r z
            · exact Or.inr (Or.inl
                ⟨isAncestor_of_isAncestor_of_depth_le hT r hvd hz_desc hvz, hcur_pv⟩)
            · have hdp := treeDepth_parent hT r hv
              exact Or.inl ⟨hvd, isAncestor_of_isAncestor_of_depth_le hT r hz_desc
                (isAncestor_trans hT r (parent_isAncestor hT r v) hvd) (by omega)⟩
        · rintro (⟨hvd, hzp⟩ | ⟨hvz, hcp⟩ | rfl)
          · exact ⟨hvd, isAncestor_trans hT r (parent_isAncestor hT r cur)
              (isAncestor_trans hT r hcur_anc_z hzp)⟩
          · exact ⟨isAncestor_trans hT r hvz hz_desc,
              isAncestor_trans hT r (parent_isAncestor hT r cur) hcp⟩
          · exact ⟨hcur_desc, isAncestor_refl hT r pz⟩
      have hmid_cov : ∀ w : Fin n, w ≠ r →
          s(w, hT.parent r w) ∈ (treePath hT z cur).edges → top w ≠ w := by
        intro w hw hon
        obtain ⟨hwz, hcpw⟩ := (mem_treePath_parent_edge_iff hT r hcur_anc_z hw).mp hon
        have hcw : IsAncestor hT r cur w := isAncestor_trans hT r hcpw (parent_isAncestor hT r w)
        have htw : top w = cur := hinv.convex z w hcw hwz
        intro hfix
        rw [hfix] at htw
        have h1 := depth_le_of_isAncestor hT r hcpw
        have h2 := treeDepth_parent hT r hw
        rw [← htw] at h1
        omega
      by_cases hvc : v = cur
      · subst hvc
        have hne : top' cur ≠ cur := by simp [top', hcur_idem, hpz_ne_cur]
        exact ⟨fun _ ↦ Or.inr ⟨h, rfl, hcur_on_pz⟩, fun _ ↦ hne⟩
      · have htop'_eq : top' v ≠ v ↔ top v ≠ v := by
          simp only [top']
          split_ifs with htv
          · constructor
            · intro _ hvv; rw [hvv] at htv; exact hvc htv
            · intro _ hvpz
              have h1 := depth_le_of_isAncestor hT r (hinv.top_anc v)
              have h2 := depth_le_of_isAncestor hT r (hinv.top_anc pz)
              change treeDepth hT r topPz ≤ treeDepth hT r pz at h2
              rw [htv] at h1
              rw [hvpz] at h2
              omega
          · exact Iff.rfl
        rw [htop'_eq, hinv.covered_iff v hv]
        constructor
        · rintro (h1 | ⟨h', hh', hon⟩)
          · exact Or.inl h1
          · cases hh'
            exact Or.inr ⟨h, rfl, hmem_pz_iff.mpr (Or.inl hon)⟩
        · rintro (h1 | ⟨h', hh', hon⟩)
          · exact Or.inl h1
          · cases hh'
            rcases hmem_pz_iff.mp hon with hz | hmid | rfl
            · exact Or.inr ⟨h, rfl, hz⟩
            · exact (hinv.covered_iff v hv).mp (hmid_cov v hv hmid)
            · exact absurd rfl hvc
    · intro v hv e' hL'
      by_cases hvc : v = cur
      · subst hvc
        change L' s(cur, pz) = some e' at hL'
        rw [show L' s(cur, pz) = some h.orig from Function.update_self _ _ _] at hL'
        injection hL' with heq
        subst heq
        refine ⟨Or.inr ⟨h, rfl, hcur_on_pz, rfl⟩, ?_, ?_⟩
        · intro h' hh' hon
          exact absurd (Or.inl ⟨h', hh', hon⟩) hcur_not_cov
        · intro h' hh' _
          cases hh'; exact le_rfl
      · have hne_e : s(v, hT.parent r v) ≠ s(cur, pz) :=
          mt (parent_edge_eq_iff hT r hv hcur_ne_r).mp hvc
        rw [show L' s(v, hT.parent r v) = L s(v, hT.parent r v) from
          Function.update_of_ne hne_e _ _] at hL'
        obtain ⟨h1, h2, h3⟩ := hinv.opt_L v hv e' hL'
        refine ⟨?_, h2, ?_⟩
        · rcases h1 with hp1 | ⟨h', hh', hon, rfl⟩
          · exact Or.inl hp1
          · cases hh'
            obtain ⟨hvd, hzp⟩ := (mem_treePath_parent_edge_iff hT r hz_desc hv).mp hon
            exact Or.inr ⟨h, rfl, (mem_treePath_parent_edge_iff hT r hpz_desc hv).mpr
              ⟨hvd, isAncestor_trans hT r (parent_isAncestor hT r cur)
                (isAncestor_trans hT r hcur_anc_z hzp)⟩, rfl⟩
        · intro h' hh' _
          cases hh'
          rcases h1 with ⟨h₀, hh₀, _, rfl⟩ | ⟨h₀, hh₀, _, rfl⟩
          · exact hge h₀ hh₀
          · cases hh₀; exact le_rfl
    · intro e he
      have hcurT : s(cur, pz) ∈ T.edgeSet := T.mem_edgeSet.mpr (hT.adj_parent r hcur_ne_r)
      have hne : e ≠ s(cur, pz) := fun heq ↦ he (heq ▸ hcurT)
      rw [show L' e = L e from Function.update_of_ne hne _ _]
      exact hinv.L_none_outside e he
  exact ⟨hcur_ne_r, hrel_cur_pz, hanc_pz, hpz_desc, hdepth_lt, hinv'⟩

private theorem runClient_pure' {n : ℕ} {α : Type} (p : Partition n) (a : α) :
    (DisjointSet.spec n).runClient p (pure a) = (a, p, []) := rfl

private theorem runClient_bind' {n : ℕ} {α β : Type} (p : Partition n)
    (c₁ : (DisjointSet.spec n).Client α) (c₂ : α → (DisjointSet.spec n).Client β) :
    (DisjointSet.spec n).runClient p (c₁ >>= c₂) =
      let r₁ := (DisjointSet.spec n).runClient p c₁
      let r₂ := (DisjointSet.spec n).runClient r₁.2.1 (c₂ r₁.1)
      (r₂.1, r₂.2.1, r₁.2.2 ++ r₂.2.2) :=
  StateTransitionSpec.runClient_bind c₁ c₂ p

private theorem runClient_same {n : ℕ} {α : Type} (p : Partition n) (x y : Fin n)
    (k : Bool → (DisjointSet.spec n).Client α) :
    (DisjointSet.spec n).runClient p (DisjointSet.same x y >>= k) =
      let r := (DisjointSet.spec n).runClient p (k (p.rel x y))
      (r.1, r.2.1, DisjointSet.Op.same x y :: r.2.2) := rfl

private theorem runClient_union {n : ℕ} {α : Type} (p : Partition n) (x y : Fin n)
    (k : Bool → (DisjointSet.spec n).Client α) :
    (DisjointSet.spec n).runClient p (DisjointSet.union x y >>= k) =
      let r := (DisjointSet.spec n).runClient (p.merge x y) (k (!p.rel x y))
      (r.1, r.2.1, DisjointSet.Op.union x y :: r.2.2) := rfl

private theorem runClient_contractPathClient {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (r : Fin n) (c : Sym2 (Fin n) → ℝ) {processed : List (HalfEdge n)} {h : HalfEdge n}
    (hge : ∀ h' ∈ processed, c h.orig ≤ c h'.orig) :
    ∀ fuel : ℕ, ∀ z : Fin n, ∀ p : Partition n, ∀ top : Fin n → Fin n,
      ∀ L : Sym2 (Fin n) → Option (Sym2 (Fin n)),
      treeDepth hT r (top z) < fuel →
      IsAncestor hT r h.anc z → IsAncestor hT r z h.desc →
      Alg2InnerInv hT r c processed (some h) z p top L →
      let res := (DisjointSet.spec n).runClient p
        (contractPathClient (hT.parent r) h.orig h.anc fuel z top L)
      Alg2InnerInv hT r c (h :: processed) none r res.2.1 res.1.1 res.1.2 ∧
        res.2.1.numComponents ≤ p.numComponents ∧
        res.2.2.length = 1 + 2 * (p.numComponents - res.2.1.numComponents) := by
  intro fuel
  induction fuel with
  | zero => intro z _ _ _ hlt; omega
  | succ fuel ih =>
    intro z p top L hfuel hz_anc hz_desc hinv
    unfold contractPathClient
    rw [runClient_same]
    by_cases hrel : p.rel (top z) h.anc = true
    · simp only [hrel, ↓reduceIte, runClient_pure', List.length_singleton]
      exact ⟨alg2InnerInv_finish_edge hT r c hge hz_anc hz_desc hinv hrel, le_rfl, by omega⟩
    · have hrelf : p.rel (top z) h.anc = false := Bool.eq_false_iff.mpr hrel
      simp only [hrelf, Bool.false_eq_true, ↓reduceIte]
      rw [runClient_union]
      dsimp only
      obtain ⟨hcur_ne, hrel_cp, hanc_pz, hpz_desc, hdepth_lt, hinv'⟩ :=
        alg2InnerInv_step hT r c hge hz_anc hz_desc hinv hrelf
      have hnum : (p.merge (top z) (hT.parent r (top z))).numComponents + 1 = p.numComponents :=
        Partition.numComponents_merge_of_not_rel hrel_cp
      have hfuel' : treeDepth hT r
          ((fun w ↦ if top w = top z then top (hT.parent r (top z)) else top w)
            (hT.parent r (top z))) < fuel := by omega
      obtain ⟨hinv_end, hle_num, hlen⟩ := ih (hT.parent r (top z))
        (p.merge (top z) (hT.parent r (top z)))
        (fun w ↦ if top w = top z then top (hT.parent r (top z)) else top w)
        (Function.update L s(top z, hT.parent r (top z)) (some h.orig))
        hfuel' hanc_pz hpz_desc hinv'
      refine ⟨hinv_end, by omega, ?_⟩
      simp only [List.length_cons]
      omega

private theorem runClient_alg2ScanClient {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (r : Fin n) (c : Sym2 (Fin n) → ℝ) :
    ∀ hs processed : List (HalfEdge n), ∀ p : Partition n, ∀ top : Fin n → Fin n,
      ∀ L : Sym2 (Fin n) → Option (Sym2 (Fin n)),
      (∀ h ∈ hs, IsAncestor hT r h.anc h.desc) →
      hs.Pairwise (fun a b ↦ c b.orig ≤ c a.orig) →
      (∀ h ∈ hs, ∀ h' ∈ processed, c h.orig ≤ c h'.orig) →
      Alg2InnerInv hT r c processed none r p top L →
      let res := (DisjointSet.spec n).runClient p (alg2ScanClient (hT.parent r) hs top L)
      Alg2InnerInv hT r c (hs.reverse ++ processed) none r res.2.1 res.1.1 res.1.2 ∧
        res.2.1.numComponents ≤ p.numComponents ∧
        res.2.2.length = hs.length + 2 * (p.numComponents - res.2.1.numComponents) := by
  intro hs
  induction hs with
  | nil =>
    intro processed p top L _ _ _ hinv
    simp only [alg2ScanClient, runClient_pure', List.reverse_nil, List.nil_append,
      List.length_nil, Nat.sub_self, mul_zero, add_zero]
    exact ⟨hinv, le_rfl, trivial⟩
  | cons h hs ih =>
    intro processed p top L hanc hpw hge hinv
    rw [List.pairwise_cons] at hpw
    have hh_anc : IsAncestor hT r h.anc h.desc := hanc h List.mem_cons_self
    have hh_ge : ∀ h' ∈ processed, c h.orig ≤ c h'.orig := hge h List.mem_cons_self
    have hfuel : treeDepth hT r (top h.desc) < n := by
      simpa using treeDepth_lt_card hT r (top h.desc)
    have hstart := alg2InnerInv_start_edge hT r c h hinv
    set r1 := (DisjointSet.spec n).runClient p
      (contractPathClient (hT.parent r) h.orig h.anc n h.desc top L)
    obtain ⟨hinv1, hnum1, hlen1⟩ := runClient_contractPathClient hT r c hh_ge n h.desc p top L
      hfuel hh_anc (isAncestor_refl hT r h.desc) hstart
    unfold alg2ScanClient
    rw [runClient_bind']
    dsimp only
    have hge_next : ∀ h' ∈ hs, ∀ h₀ ∈ h :: processed, c h'.orig ≤ c h₀.orig := by
      intro h' hh' h₀ hh₀
      rcases List.mem_cons.mp hh₀ with rfl | hh₀
      · exact hpw.1 h' hh'
      · exact hge h' (List.mem_cons_of_mem _ hh') h₀ hh₀
    set r2 := (DisjointSet.spec n).runClient r1.2.1 (alg2ScanClient (hT.parent r) hs r1.1.1 r1.1.2)
    obtain ⟨hinv2, hnum2, hlen2⟩ := ih (h :: processed) r1.2.1 r1.1.1 r1.1.2
      (fun h' hh' ↦ hanc h' (List.mem_cons_of_mem _ hh')) hpw.2 hge_next hinv1
    refine ⟨?_, hnum2.trans hnum1, ?_⟩
    · simpa [List.reverse_cons, List.append_assoc] using hinv2
    · change (r1.2.2 ++ r2.2.2).length =
          (h :: hs).length + 2 * (p.numComponents - r2.2.1.numComponents)
      have h1 : r1.2.1.numComponents ≤ p.numComponents := hnum1
      have h2 : r2.2.1.numComponents ≤ r1.2.1.numComponents := hnum2
      have hl1 : r1.2.2.length = 1 + 2 * (p.numComponents - r1.2.1.numComponents) := hlen1
      have hl2 : r2.2.2.length = hs.length + 2 * (r1.2.1.numComponents - r2.2.1.numComponents) :=
        hlen2
      rw [List.length_append, hl1, hl2, List.length_cons]
      omega

/-- **Correctness and Tarjan Union-Find complexity of Algorithm 2** (`main.tex:259-307`):
given a simple graph `G` on `Fin n`, a tree `T ≤ G` rooted at `r`, capacities `c`, and a list
`nonTreePairs` enumerating all non-tree edges `E_G \ E_T`:
1. The concrete Tarjan Union-Find execution `alg2LowerTable` returns `none` on every non-tree edge
   and on every bridge tree edge, and returns `some e'` with `IsLowerReplacement G c hT e e'` on
   every covered tree edge `e ∈ E_T`.
2. The total number of DJS operations issued is at most `2 * nonTreePairs.length + 2 * n`.
3. By `Cslib.DataStructure.DisjointSet.UnionFind.tarjan_run_two_param`, the concrete Union-Find
   pointer/link step count is at most `H * (5 * Nat.inverseAckermannTwo H n + 2)` where
   `H ≤ 2 * nonTreePairs.length + 2 * n`. -/
theorem alg2_correct_and_tarjan_bound {n : ℕ} {G T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (r : Fin n) (c : Sym2 (Fin n) → ℝ) {nonTreePairs : List (Fin n × Fin n)}
    (hpairs : ∀ e' : Sym2 (Fin n),
      (∃ x y, (x, y) ∈ nonTreePairs ∧ s(x, y) = e') ↔ e' ∈ G.edgeSet ∧ e' ∉ T.edgeSet) :
    let L := alg2LowerTable (hT.parent r) (lca hT r) c nonTreePairs
    let client := alg2Client (hT.parent r) (lca hT r) c nonTreePairs
    let history := ((DisjointSet.spec n).runClient (Partition.discrete n) client).2.2
    (∀ e : Sym2 (Fin n), e ∉ T.edgeSet → L e = none) ∧
    (∀ e : Sym2 (Fin n), e ∈ T.edgeSet →
      (L e = none ↔ ∀ e' ∈ G.edgeSet, e' ∉ T.edgeSet → e ∉ treePathEdgeSet hT e') ∧
      (∀ e' : Sym2 (Fin n), L e = some e' → IsLowerReplacement G c hT e e')) ∧
    history.length ≤ 2 * nonTreePairs.length + 2 * n ∧
    total id (UnionFind.run (UnionFind.init n) client).traces ≤
      history.length * (5 * Nat.inverseAckermannTwo history.length n + 2) := by
  intro L client history
  have htarjan := UnionFind.tarjan_run_two_param client
  dsimp only at htarjan
  have hL_eq : L = ((DisjointSet.spec n).runClient (Partition.discrete n) client).1 := htarjan.1
  set raw := splitToHalfEdges (lca hT r) nonTreePairs
  set sorted := mergeSortDesc (fun h : HalfEdge n ↦ c h.orig) raw
  have hperm : sorted.Perm raw := mergeSortDesc_perm _ raw
  have hpw : sorted.Pairwise (fun a b ↦ c b.orig ≤ c a.orig) := mergeSortDesc_pairwise _ raw
  have hanc : ∀ h ∈ sorted, IsAncestor hT r h.anc h.desc := by
    intro h hh
    obtain ⟨x, y, _, hcase⟩ := (mem_splitToHalfEdges _ _ _).mp (hperm.mem_iff.mp hh)
    rcases hcase with rfl | rfl
    · exact lca_isAncestor_left hT r x y
    · exact lca_isAncestor_right hT r x y
  have hscan := runClient_alg2ScanClient hT r c sorted [] (Partition.discrete n) id (fun _ ↦ none)
    hanc hpw (by simp) (alg2InnerInv_init hT r c)
  have hclient_eq : (DisjointSet.spec n).runClient (Partition.discrete n) client =
      let res := (DisjointSet.spec n).runClient (Partition.discrete n)
        (alg2ScanClient (hT.parent r) sorted id (fun _ ↦ none))
      (res.1.2, res.2.1, res.2.2) := by
    unfold client alg2Client
    simp only [runClient_bind', runClient_pure', List.append_nil]
    rfl
  obtain ⟨hinv, _, hlen⟩ := hscan
  rw [List.append_nil] at hinv
  have hL_val : L = ((DisjointSet.spec n).runClient (Partition.discrete n)
      (alg2ScanClient (hT.parent r) sorted id (fun _ ↦ none))).1.2 := by
    rw [hL_eq, hclient_eq]
  have hhist_len : history.length =
      sorted.length + 2 * ((Partition.discrete n).numComponents -
        ((DisjointSet.spec n).runClient (Partition.discrete n)
          (alg2ScanClient (hT.parent r) sorted id (fun _ ↦ none))).2.1.numComponents) := by
    change ((DisjointSet.spec n).runClient (Partition.discrete n) client).2.2.length = _
    rw [hclient_eq]
    exact hlen
  have hmem_rev : ∀ h : HalfEdge n, h ∈ sorted.reverse ↔ h ∈ raw := fun h ↦ by
    rw [List.mem_reverse, hperm.mem_iff]
  have hlen_bound : history.length ≤ 2 * nonTreePairs.length + 2 * n := by
    rw [hhist_len, hperm.length_eq, length_splitToHalfEdges, Partition.numComponents_discrete]
    omega
  refine ⟨?_, ?_, hlen_bound, htarjan.2.2⟩
  · intro e he
    rw [hL_val]
    exact hinv.L_none_outside e he
  · intro e he
    have hex_v : ∃ v : Fin n, v ≠ r ∧ e = s(v, hT.parent r v) := by
      induction e using Sym2.ind with
      | _ u v =>
        rcases (hT.adj_iff_parent r).mp (T.mem_edgeSet.mp he) with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
        · exact ⟨u, hu, rfl⟩
        · exact ⟨v, hv, Sym2.eq_swap⟩
    obtain ⟨v, hv, rfl⟩ := hex_v
    rw [hL_val]
    constructor
    · rw [hinv.assigned_iff v hv]
      have hcov := hinv.covered_iff v hv
      simp only [reduceCtorEq, false_and, exists_false, or_false] at hcov
      constructor
      · intro htop e' he'G he'T he_on
        obtain ⟨h, hh, hon, _⟩ := (halfEdges_cover_iff hT r hpairs _ e').mpr ⟨he'G, he'T, he_on⟩
        exact (hcov.mpr ⟨h, (hmem_rev h).mpr hh, hon⟩) htop
      · intro hnone
        by_contra hne
        obtain ⟨h, hh, hon⟩ := hcov.mp hne
        obtain ⟨he'G, he'T, he_on⟩ :=
          (halfEdges_cover_iff hT r hpairs _ h.orig).mp ⟨h, (hmem_rev h).mp hh, hon, rfl⟩
        exact hnone h.orig he'G he'T he_on
    · intro e' hLe'
      obtain ⟨h1, h2, _⟩ := hinv.opt_L v hv e' hLe'
      simp only [reduceCtorEq, false_and, exists_false, or_false] at h1
      obtain ⟨h, hh, hon, rfl⟩ := h1
      obtain ⟨he'G, he'T, he_on⟩ :=
        (halfEdges_cover_iff hT r hpairs _ h.orig).mp ⟨h, (hmem_rev h).mp hh, hon, rfl⟩
      rw [isLowerReplacement_iff]
      refine ⟨he, he'G, he'T, he_on, fun e'' he''G he''T he''_on ↦ ?_⟩
      obtain ⟨h'', hh'', hon'', rfl⟩ :=
        (halfEdges_cover_iff hT r hpairs _ e'').mpr ⟨he''G, he''T, he''_on⟩
      exact h2 h'' ((hmem_rev h'').mpr hh'') hon''

/-- Under injective edge capacities, `alg2LowerTable` uniquely characterizes `IsLowerReplacement`
on every edge `e` of `G` (`main.tex:259-307`). -/
theorem alg2LowerTable_eq_some_iff {n : ℕ} {G T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (r : Fin n) {c : Sym2 (Fin n) → ℝ} (hinj : Set.InjOn c G.edgeSet)
    {nonTreePairs : List (Fin n × Fin n)}
    (hpairs : ∀ e' : Sym2 (Fin n),
      (∃ x y, (x, y) ∈ nonTreePairs ∧ s(x, y) = e') ↔ e' ∈ G.edgeSet ∧ e' ∉ T.edgeSet)
    (e e' : Sym2 (Fin n)) :
    alg2LowerTable (hT.parent r) (lca hT r) c nonTreePairs e = some e' ↔
      IsLowerReplacement G c hT e e' := by
  obtain ⟨hnotT, hTspec, _, _⟩ := alg2_correct_and_tarjan_bound hT r c hpairs
  constructor
  · intro hsome
    by_cases heT : e ∈ T.edgeSet
    · exact (hTspec e heT).2 e' hsome
    · rw [hnotT e heT] at hsome
      exact absurd hsome (by simp)
  · intro hrep
    cases hval : alg2LowerTable (hT.parent r) (lca hT r) c nonTreePairs e with
    | none =>
      exfalso
      exact (hTspec e hrep.mem_tree).1.mp hval e' hrep.mem_graph hrep.notMem_tree
        hrep.mem_treePathEdgeSet
    | some e₀ =>
      have hrep₀ := (hTspec e hrep.mem_tree).2 e₀ hval
      rw [hrep₀.unique_of_injOn hinj hrep]

/-- Total worst-case operation count of Algorithm 2 on an `(n, m)`-graph with `O(n)` LCA
preprocessing + `m` `O(1)` LCA queries + `mergeSortCost (2 * m)` sorting comparisons +
Tarjan DJS step bound (`main.tex:257`). -/
def alg2TotalCost (n m : ℕ) : ℕ :=
  n + m + mergeSortCost (2 * m) +
    (2 * m + 2 * n) * (5 * Nat.inverseAckermannTwo (2 * m + 2 * n) n + 2)

/-- Single-parameter inverse Ackermann is bounded by `Nat.log 2 n + 1`. -/
theorem inverseAckermann_le_log_add_one (n : ℕ) :
    Nat.inverseAckermann n ≤ Nat.log 2 n + 1 := by
  rw [Nat.inverseAckermann_le_iff (by omega)]
  have := Nat.add_lt_ackermann (Nat.log 2 n + 1) le_rfl
  omega

/-- Concrete `O(m log n)` upper bound for `alg2TotalCost n m` (`main.tex:257`). -/
theorem alg2TotalCost_le {n m : ℕ} (hconn : n ≤ m + 1) (hm : 1 ≤ m) :
    alg2TotalCost n m ≤
      2 * m * Nat.clog 2 (2 * m) + 30 * m * Nat.log 2 n + 50 * m + 16 := by
  unfold alg2TotalCost
  have hsort := mergeSortCost_le (2 * m)
  have hα : Nat.inverseAckermannTwo (2 * m + 2 * n) n ≤ Nat.log 2 n + 1 :=
    (Nat.inverseAckermannTwo_le_inverseAckermann _ n).trans (inverseAckermann_le_log_add_one n)
  have hlen : 2 * m + 2 * n ≤ 4 * m + 2 := by omega
  have hmul : (2 * m + 2 * n) * (5 * Nat.inverseAckermannTwo (2 * m + 2 * n) n + 2) ≤
      (4 * m + 2) * (5 * Nat.log 2 n + 7) :=
    Nat.mul_le_mul hlen (by omega)
  have hprod : (4 * m + 2) * (5 * Nat.log 2 n + 7) =
      20 * m * Nat.log 2 n + 10 * Nat.log 2 n + 28 * m + 14 := by ring
  have h10log : 10 * Nat.log 2 n ≤ 10 * m * Nat.log 2 n := by
    have : 10 ≤ 10 * m := by omega
    nlinarith
  have h30 : 20 * m * Nat.log 2 n + 10 * m * Nat.log 2 n = 30 * m * Nat.log 2 n := by ring
  omega

end Algorithm2

end Papers.arxiv_2408_09443
