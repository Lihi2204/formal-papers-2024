module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Helmut Prodinger, "k-non-crossing trees and edge statistics modulo k", arXiv:2403.13937v1
(2024-03-20), https://arxiv.org/abs/2403.13937v1. Original paper copyright (c) 2024 Helmut
Prodinger, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2403_13937.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Sort

/-!
# Subtree Convexity and Butterfly Decomposition of Non-Crossing Trees

Establishes the discrete Jordan walk-intersection property on rooted non-crossing trees,
deduces interval convexity and in-order partitioning of non-root subtrees, and constructs the
forward butterfly decomposition map `toKNoncrossingTree : NoncrossingTree n → KNoncrossingTree 2`
together with node-count and left/right edge-count preservation under standard Lean axioms.

## Main declarations

- **Sorted child lists**: `rootChildrenList`, `leftChildrenList`, `rightChildrenList`, and their
  membership and pairwise-order characterizations.
- **Discrete Jordan property and subtree intervals**: `jordan_walk_intersect`, `subtreeFinset`,
  `subtreeFinset_convex`, `sortSubtree`, `sortSubtree_nonroot`, `finRange_eq_cons_flatMap`, and
  `sortSubtree_getElem_val`.
- **Forward butterfly map and statistics**: `toButterfly`, `toButterfly_apply`,
  `toKNoncrossingTree`, `toKNoncrossingTree_def`, `toKNoncrossingTree_numNodes`,
  `toKNoncrossingTree_edgeCountOfType_zero`, and `toKNoncrossingTree_edgeCountOfType_one`.

## Source correspondence

- `main.tex` (`arXiv:2403.13937v1`), Section 1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_13937

/-! ### 1. Distance Bounds and Sorted Child Lists -/

/-- Every graph distance in a rooted non-crossing tree on `n` vertices is strictly less than `n`. -/
theorem NoncrossingTree.dist_lt_card {n : ℕ} (T : NoncrossingTree n) (v w : Fin n) :
    T.graph.dist v w < n := by
  obtain ⟨p, hp, hlen⟩ := T.isTree.connected.exists_path_of_dist v w
  have hnodup := hp.support_nodup.length_le_card
  rw [p.length_support, hlen, Fintype.card_fin] at hnodup; omega

/-- Moving from a non-root vertex to its parent strictly decreases graph distance to `0`. -/
theorem NoncrossingTree.dist_parent_lt {n : ℕ} [NeZero n] (T : NoncrossingTree n) {v : Fin n}
    (hv : v ≠ 0) : T.graph.dist (T.parent v) 0 < T.graph.dist v 0 := by
  have h := T.isTree.dist_rootParent_add_one hv; rw [← NoncrossingTree.parent_def] at h; omega

/-- Passing from `v` to a non-root child `u` strictly decreases `n - T.graph.dist · 0`. -/
theorem NoncrossingTree.sub_dist_lt_of_parent {n : ℕ} [NeZero n] (T : NoncrossingTree n)
    {v u : Fin n} (hu : u ≠ 0) (hp : T.parent u = v) :
    n - T.graph.dist u 0 < n - T.graph.dist v 0 := by
  have hd := T.dist_parent_lt hu
  have hc := T.dist_lt_card u 0
  rw [hp] at hd; omega

private lemma iterate_parent_zero {n : ℕ} [NeZero n] (T : NoncrossingTree n) (k : ℕ) :
    T.parent^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, NoncrossingTree.parent_zero]

private lemma dist_iterate_parent_le {n : ℕ} [NeZero n] (T : NoncrossingTree n) (k : ℕ)
    (v : Fin n) : T.graph.dist (T.parent^[k] v) 0 ≤ T.graph.dist v 0 := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases hv : v = 0
    · subst hv; simp [iterate_parent_zero]
    · exact (ih (T.parent v)).trans (Nat.le_of_lt (T.dist_parent_lt hv))

private lemma iterate_parent_dist_zero {n : ℕ} [NeZero n] (T : NoncrossingTree n) (w : Fin n) :
    T.parent^[T.graph.dist w 0] w = 0 := by
  have hfun : T.parent = T.isTree.rootParent 0 := funext T.parent_def
  rw [hfun]; exact T.isTree.iterate_rootParent_dist 0 w

private lemma pairwise_finset_sort {n : ℕ} (s : Finset (Fin n)) :
    (s.sort (· ≤ ·)).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hle := List.pairwise_iff_getElem.mp (s.pairwise_sort (· ≤ ·)) i j hi hj hij
  have hne := List.nodup_iff_injective_getElem.mp (s.sort_nodup (· ≤ ·))
  exact lt_of_le_of_ne hle fun heq ↦ Nat.ne_of_lt hij (Fin.val_eq_of_eq (@hne ⟨i, hi⟩ ⟨j, hj⟩ heq))

private lemma finset_sort_eq_of_pairwise {n : ℕ} (s : Finset (Fin n)) {l : List (Fin n)}
    (hpw : l.Pairwise (· < ·)) (hmem : ∀ u, u ∈ l ↔ u ∈ s) :
    s.sort (· ≤ ·) = l := by
  have hset : s = l.toFinset := by ext u; simp [hmem]
  rw [hset]
  exact (List.toFinset_sort (· ≤ ·) hpw.nodup).mpr (hpw.imp le_of_lt)

/-- Strictly increasing list of non-root children of the root vertex `0` in `T`. -/
noncomputable def rootChildrenList {n : ℕ} [NeZero n] (T : NoncrossingTree n) : List (Fin n) := by
  classical exact (Finset.univ.filter fun u : Fin n ↦ u ≠ 0 ∧ T.parent u = 0).sort (· ≤ ·)

/-- Strictly increasing list of left children (`u < v`) of vertex `v` in `T`. -/
noncomputable def leftChildrenList {n : ℕ} [NeZero n] (T : NoncrossingTree n) (v : Fin n) :
    List (Fin n) := by
  classical exact (Finset.univ.filter fun u : Fin n ↦ u ≠ 0 ∧ T.parent u = v ∧ u < v).sort (· ≤ ·)

/-- Strictly increasing list of right children (`v < u`) of vertex `v` in `T`. -/
noncomputable def rightChildrenList {n : ℕ} [NeZero n] (T : NoncrossingTree n) (v : Fin n) :
    List (Fin n) := by
  classical exact (Finset.univ.filter fun u : Fin n ↦ u ≠ 0 ∧ T.parent u = v ∧ v < u).sort (· ≤ ·)

/-- Membership in `rootChildrenList T` characterizes non-root vertices with parent `0`. -/
@[simp] theorem mem_rootChildrenList {n : ℕ} [NeZero n] (T : NoncrossingTree n) (u : Fin n) :
    u ∈ rootChildrenList T ↔ u ≠ 0 ∧ T.parent u = 0 := by
  classical simp [rootChildrenList, Finset.mem_sort]

/-- Membership in `leftChildrenList T v` characterizes non-root children `u < v` of `v`. -/
@[simp] theorem mem_leftChildrenList {n : ℕ} [NeZero n] (T : NoncrossingTree n) (v u : Fin n) :
    u ∈ leftChildrenList T v ↔ u ≠ 0 ∧ T.parent u = v ∧ u < v := by
  classical simp [leftChildrenList, Finset.mem_sort]

/-- Membership in `rightChildrenList T v` characterizes non-root children `v < u` of `v`. -/
@[simp] theorem mem_rightChildrenList {n : ℕ} [NeZero n] (T : NoncrossingTree n) (v u : Fin n) :
    u ∈ rightChildrenList T v ↔ u ≠ 0 ∧ T.parent u = v ∧ v < u := by
  classical simp [rightChildrenList, Finset.mem_sort]

/-- The list `rootChildrenList T` is strictly increasing. -/
theorem pairwise_rootChildrenList {n : ℕ} [NeZero n] (T : NoncrossingTree n) :
    (rootChildrenList T).Pairwise (· < ·) := by
  classical exact pairwise_finset_sort _

/-- The list `leftChildrenList T v` is strictly increasing. -/
theorem pairwise_leftChildrenList {n : ℕ} [NeZero n] (T : NoncrossingTree n) (v : Fin n) :
    (leftChildrenList T v).Pairwise (· < ·) := by
  classical exact pairwise_finset_sort _

/-- The list `rightChildrenList T v` is strictly increasing. -/
theorem pairwise_rightChildrenList {n : ℕ} [NeZero n] (T : NoncrossingTree n) (v : Fin n) :
    (rightChildrenList T v).Pairwise (· < ·) := by
  classical exact pairwise_finset_sort _

/-- Uniqueness characterization of `rootChildrenList T` as a strictly increasing list. -/
theorem rootChildrenList_eq_of_pairwise {n : ℕ} [NeZero n] (T : NoncrossingTree n)
    {l : List (Fin n)} (hpw : l.Pairwise (· < ·))
    (hmem : ∀ u, u ∈ l ↔ u ≠ 0 ∧ T.parent u = 0) :
    rootChildrenList T = l := by
  classical exact finset_sort_eq_of_pairwise _ hpw fun u ↦ by simp [hmem]

/-- Uniqueness characterization of `leftChildrenList T v` as a strictly increasing list. -/
theorem leftChildrenList_eq_of_pairwise {n : ℕ} [NeZero n] (T : NoncrossingTree n) (v : Fin n)
    {l : List (Fin n)} (hpw : l.Pairwise (· < ·))
    (hmem : ∀ u, u ∈ l ↔ u ≠ 0 ∧ T.parent u = v ∧ u < v) :
    leftChildrenList T v = l := by
  classical exact finset_sort_eq_of_pairwise _ hpw fun u ↦ by simp [hmem]

/-- Uniqueness characterization of `rightChildrenList T v` as a strictly increasing list. -/
theorem rightChildrenList_eq_of_pairwise {n : ℕ} [NeZero n] (T : NoncrossingTree n) (v : Fin n)
    {l : List (Fin n)} (hpw : l.Pairwise (· < ·))
    (hmem : ∀ u, u ∈ l ↔ u ≠ 0 ∧ T.parent u = v ∧ v < u) :
    rightChildrenList T v = l := by
  classical exact finset_sort_eq_of_pairwise _ hpw fun u ↦ by simp [hmem]

/-! ### 2. Forward Butterfly Map -/

/-- Recursively constructs the `2`-butterfly of the subtree of `T` rooted at `v`. -/
noncomputable def toButterfly {n : ℕ} [NeZero n] (T : NoncrossingTree n) (v : Fin n) :
    KButterfly 2 :=
  .node fun i : Fin 2 ↦
    if i = 0 then
      (leftChildrenList T v).attach.map fun ⟨u, hu⟩ ↦
        have _hlt : n - T.graph.dist u 0 < n - T.graph.dist v 0 := by
          obtain ⟨hu0, hp, _⟩ := (mem_leftChildrenList T v u).mp hu
          exact T.sub_dist_lt_of_parent hu0 hp
        toButterfly T u
    else
      (rightChildrenList T v).attach.map fun ⟨u, hu⟩ ↦
        have _hlt : n - T.graph.dist u 0 < n - T.graph.dist v 0 := by
          obtain ⟨hu0, hp, _⟩ := (mem_rightChildrenList T v u).mp hu
          exact T.sub_dist_lt_of_parent hu0 hp
        toButterfly T u
termination_by n - T.graph.dist v 0

/-- Recursive unfolding of `toButterfly T v` into left and right child butterfly lists. -/
theorem toButterfly_apply {n : ℕ} [NeZero n] (T : NoncrossingTree n) (v : Fin n) :
    toButterfly T v =
      .node fun i : Fin 2 ↦
        if i = 0 then (leftChildrenList T v).map (toButterfly T)
        else (rightChildrenList T v).map (toButterfly T) := by
  rw [toButterfly]; congr 1; ext i; split_ifs <;> simp

/-- Converts a rooted non-crossing tree on `Fin n` into a `2`-non-crossing tree. -/
noncomputable def toKNoncrossingTree {n : ℕ} [NeZero n] (T : NoncrossingTree n) :
    KNoncrossingTree 2 where
  rootChildren := (rootChildrenList T).map (toButterfly T)

/-- Unfolding of `toKNoncrossingTree` in terms of `rootChildrenList` and `toButterfly`. -/
theorem toKNoncrossingTree_def {n : ℕ} [NeZero n] (T : NoncrossingTree n) :
    toKNoncrossingTree T = ⟨(rootChildrenList T).map (toButterfly T)⟩ := by rfl

/-! ### 3. Discrete Jordan Crossing Property and Subtree Convexity -/

/-- Finset of vertices in the rooted subtree of `T` below `v` (including `v`). -/
noncomputable def subtreeFinset {n : ℕ} [NeZero n] (T : NoncrossingTree n) (v : Fin n) :
    Finset (Fin n) := by
  classical exact Finset.univ.filter fun u ↦ ∃ k : ℕ, T.parent^[k] u = v

/-- Membership in `subtreeFinset T v` holds iff some iterate of `T.parent` sends `u` to `v`. -/
@[simp] theorem mem_subtreeFinset {n : ℕ} [NeZero n] (T : NoncrossingTree n) (v u : Fin n) :
    u ∈ subtreeFinset T v ↔ ∃ k : ℕ, T.parent^[k] u = v := by
  classical simp [subtreeFinset]

private lemma self_mem_subtreeFinset {n : ℕ} [NeZero n] (T : NoncrossingTree n) (v : Fin n) :
    v ∈ subtreeFinset T v :=
  (mem_subtreeFinset T v v).mpr ⟨0, rfl⟩

private lemma zero_not_mem_subtreeFinset {n : ℕ} [NeZero n] (T : NoncrossingTree n) {v : Fin n}
    (hv : v ≠ 0) : (0 : Fin n) ∉ subtreeFinset T v := by
  rw [mem_subtreeFinset]; rintro ⟨k, hk⟩; rw [iterate_parent_zero] at hk; exact hv hk.symm

private lemma walk_in_subtree {n : ℕ} [NeZero n] (T : NoncrossingTree n) {v u : Fin n}
    (hu : u ∈ subtreeFinset T v) :
    ∃ p : T.graph.Walk u v, ∀ w ∈ p.support, w ∈ subtreeFinset T v := by
  obtain ⟨k, hk⟩ := (mem_subtreeFinset T v u).mp hu
  induction k generalizing u with
  | zero =>
    subst hk
    exact ⟨.nil, fun w hw ↦ (List.mem_singleton.mp hw) ▸ self_mem_subtreeFinset T u⟩
  | succ k ih =>
    by_cases huv : u = v
    · subst huv
      exact ⟨.nil, fun w hw ↦ (List.mem_singleton.mp hw) ▸ self_mem_subtreeFinset T u⟩
    · have hu0 : u ≠ 0 := by
        rintro rfl
        rw [Function.iterate_succ_apply', iterate_parent_zero, NoncrossingTree.parent_zero] at hk
        exact huv hk
      rw [Function.iterate_succ_apply] at hk
      obtain ⟨p, hp⟩ := ih ((mem_subtreeFinset T v (T.parent u)).mpr ⟨k, hk⟩) hk
      refine ⟨.cons (T.adj_parent_of_ne_zero hu0) p, fun w hw ↦ ?_⟩
      rcases List.mem_cons.mp hw with rfl | hmem
      · exact hu
      · exact hp w hmem

private lemma walk_outside_subtree {n : ℕ} [NeZero n] (T : NoncrossingTree n) {v w : Fin n}
    (hw : w ∉ subtreeFinset T v) :
    ∃ q : T.graph.Walk w 0, ∀ x ∈ q.support, x ∉ subtreeFinset T v := by
  have hk := iterate_parent_dist_zero T w
  generalize T.graph.dist w 0 = d at hk
  induction d generalizing w with
  | zero => subst hk; exact ⟨.nil, fun x hx ↦ (List.mem_singleton.mp hx) ▸ hw⟩
  | succ d ih =>
    by_cases hw0 : w = 0
    · subst hw0; exact ⟨.nil, fun x hx ↦ (List.mem_singleton.mp hx) ▸ hw⟩
    · rw [Function.iterate_succ_apply] at hk
      have hpar : T.parent w ∉ subtreeFinset T v := by
        rw [mem_subtreeFinset] at hw ⊢
        rintro ⟨m, hm⟩; exact hw ⟨m + 1, by rw [Function.iterate_succ_apply]; exact hm⟩
      obtain ⟨q, hq⟩ := ih hpar hk
      refine ⟨.cons (T.adj_parent_of_ne_zero hw0) q, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hw
      · exact hq x hmem

private def betweenFin {n : ℕ} (x y z : Fin n) : Bool :=
  decide ((x < z ∧ z < y) ∨ (y < z ∧ z < x))

private lemma betweenFin_step_eq {n : ℕ} (T : NoncrossingTree n) {u v x y : Fin n}
    (hadj1 : T.graph.Adj u v) (hadj2 : T.graph.Adj x y)
    (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y) :
    betweenFin x y u = betweenFin x y v := by
  have huv := Fin.val_ne_of_ne hadj1.ne; have hxy := Fin.val_ne_of_ne hadj2.ne
  have hux' := Fin.val_ne_of_ne hux; have huy' := Fin.val_ne_of_ne huy
  have hvx' := Fin.val_ne_of_ne hvx; have hvy' := Fin.val_ne_of_ne hvy
  by_cases hxu : (x < u ∧ u < y) ∨ (y < u ∧ u < x) <;>
    by_cases hxv : (x < v ∧ v < y) ∨ (y < v ∧ v < x)
  · simp [betweenFin, hxu, hxv]
  · exfalso; simp only [Fin.lt_def] at hxu hxv
    have hc : (x.1 < u.1 ∧ u.1 < y.1 ∧ y.1 < v.1) ∨ (v.1 < x.1 ∧ x.1 < u.1 ∧ u.1 < y.1) ∨
        (y.1 < u.1 ∧ u.1 < x.1 ∧ x.1 < v.1) ∨ (v.1 < y.1 ∧ y.1 < u.1 ∧ u.1 < x.1) := by omega
    rcases hc with h | h | h | h
    · exact T.noncrossing h.1 h.2.1 h.2.2 ⟨hadj2, hadj1⟩
    · exact T.noncrossing h.1 h.2.1 h.2.2 ⟨hadj1.symm, hadj2⟩
    · exact T.noncrossing h.1 h.2.1 h.2.2 ⟨hadj2.symm, hadj1⟩
    · exact T.noncrossing h.1 h.2.1 h.2.2 ⟨hadj1.symm, hadj2.symm⟩
  · exfalso; simp only [Fin.lt_def] at hxu hxv
    have hc : (u.1 < x.1 ∧ x.1 < v.1 ∧ v.1 < y.1) ∨ (x.1 < v.1 ∧ v.1 < y.1 ∧ y.1 < u.1) ∨
        (u.1 < y.1 ∧ y.1 < v.1 ∧ v.1 < x.1) ∨ (y.1 < v.1 ∧ v.1 < x.1 ∧ x.1 < u.1) := by omega
    rcases hc with h | h | h | h
    · exact T.noncrossing h.1 h.2.1 h.2.2 ⟨hadj1, hadj2⟩
    · exact T.noncrossing h.1 h.2.1 h.2.2 ⟨hadj2, hadj1.symm⟩
    · exact T.noncrossing h.1 h.2.1 h.2.2 ⟨hadj1, hadj2.symm⟩
    · exact T.noncrossing h.1 h.2.1 h.2.2 ⟨hadj2.symm, hadj1.symm⟩
  · simp [betweenFin, hxu, hxv]

private lemma betweenFin_walk_eq {n : ℕ} (T : NoncrossingTree n) {a₀ a₁ x y : Fin n}
    (p : T.graph.Walk a₀ a₁) (hadj : T.graph.Adj x y)
    (hx : x ∉ p.support) (hy : y ∉ p.support) :
    betweenFin x y a₀ = betweenFin x y a₁ := by
  induction p with
  | nil => rfl
  | @cons u v w hadj1 p ih =>
    exact (betweenFin_step_eq T hadj1 hadj
      (by rintro rfl; exact hx List.mem_cons_self)
      (by rintro rfl; exact hy List.mem_cons_self)
      (by rintro rfl; exact hx (List.mem_cons_of_mem _ p.start_mem_support))
      (by rintro rfl; exact hy (List.mem_cons_of_mem _ p.start_mem_support))).trans
      (ih (fun h ↦ hx (List.mem_cons_of_mem _ h)) (fun h ↦ hy (List.mem_cons_of_mem _ h)))

private lemma betweenFin_endpoints_iff {n : ℕ} {a₀ a₁ x y : Fin n} (ha : a₀ < a₁)
    (hxa₀ : x ≠ a₀) (hxa₁ : x ≠ a₁) (hya₀ : y ≠ a₀) (hya₁ : y ≠ a₁) :
    (betweenFin x y a₀ = betweenFin x y a₁) ↔
      (decide (a₀ < x ∧ x < a₁) = decide (a₀ < y ∧ y < a₁)) := by
  have hx0 := Fin.val_ne_of_ne hxa₀; have hx1 := Fin.val_ne_of_ne hxa₁
  have hy0 := Fin.val_ne_of_ne hya₀; have hy1 := Fin.val_ne_of_ne hya₁
  simp only [betweenFin, decide_eq_decide, Fin.lt_def] at *; omega

/-- Discrete Jordan walk-intersection property: in a non-crossing tree, two walks whose
endpoints interleave as `a₀ < b₀ < a₁ < b₁` must share a common support vertex. -/
theorem jordan_walk_intersect {n : ℕ} (T : NoncrossingTree n) {a₀ b₀ a₁ b₁ : Fin n}
    (h1 : a₀ < b₀) (h2 : b₀ < a₁) (h3 : a₁ < b₁)
    (p : T.graph.Walk a₀ a₁) (q : T.graph.Walk b₀ b₁) :
    ∃ x, x ∈ p.support ∧ x ∈ q.support := by
  by_contra hdisj; push Not at hdisj
  have ha : a₀ < a₁ := lt_trans h1 h2
  have hwalk : ∀ {u v : Fin n} (r : T.graph.Walk u v),
      (∀ z ∈ r.support, z ∉ p.support) →
      decide (a₀ < u ∧ u < a₁) = decide (a₀ < v ∧ v < a₁) := by
    intro u v r hr
    induction r with
    | nil => rfl
    | @cons x y z hadj r ih =>
      have hx := hr x List.mem_cons_self
      have hy := hr y (List.mem_cons_of_mem _ r.start_mem_support)
      exact ((betweenFin_endpoints_iff ha
        (by rintro rfl; exact hx p.start_mem_support)
        (by rintro rfl; exact hx p.end_mem_support)
        (by rintro rfl; exact hy p.start_mem_support)
        (by rintro rfl; exact hy p.end_mem_support)).mp
        (betweenFin_walk_eq T p hadj hx hy)).trans
        (ih fun w hw ↦ hr w (List.mem_cons_of_mem _ hw))
  have hb := hwalk q fun z hz hzp ↦ hdisj z hzp hz
  rw [decide_eq_true ⟨h1, h2⟩, decide_eq_false fun h ↦ lt_asymm h3 h.2] at hb; nomatch hb

/-- Every non-root subtree of a non-crossing tree is order-convex in `Fin n`. -/
theorem subtreeFinset_convex {n : ℕ} [NeZero n] (T : NoncrossingTree n) {v : Fin n}
    (hv : v ≠ 0) {u₁ w u₂ : Fin n}
    (hu₁ : u₁ ∈ subtreeFinset T v) (hu₂ : u₂ ∈ subtreeFinset T v)
    (h1 : u₁ < w) (h2 : w < u₂) : w ∈ subtreeFinset T v := by
  by_contra hw
  obtain ⟨p₁, hp₁⟩ := walk_in_subtree T hu₁
  obtain ⟨p₂, hp₂⟩ := walk_in_subtree T hu₂
  obtain ⟨q, hq⟩ := walk_outside_subtree T hw
  have h0u₁ : (0 : Fin n) < u₁ :=
    Fin.pos_iff_ne_zero.mpr fun h ↦ zero_not_mem_subtreeFinset T hv (h ▸ hu₁)
  obtain ⟨x, hxq, hxp⟩ := jordan_walk_intersect T h0u₁ h1 h2 q.reverse (p₁.append p₂.reverse)
  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hxq
  rw [SimpleGraph.Walk.support_append, List.mem_append] at hxp
  rcases hxp with hx1 | hx2
  · exact hq x hxq (hp₁ x hx1)
  · have hx2' := List.mem_of_mem_tail hx2
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx2'
    exact hq x hxq (hp₂ x hx2')

private lemma subtreeFinset_disjoint_children {n : ℕ} [NeZero n] (T : NoncrossingTree n)
    {v c₁ c₂ : Fin n} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hp₁ : T.parent c₁ = v) (hp₂ : T.parent c₂ = v) (hne : c₁ ≠ c₂) :
    Disjoint (subtreeFinset T c₁) (subtreeFinset T c₂) := by
  rw [Finset.disjoint_left]; intro u hu₁ hu₂
  obtain ⟨k₁, hk₁⟩ := (mem_subtreeFinset T c₁ u).mp hu₁
  obtain ⟨k₂, hk₂⟩ := (mem_subtreeFinset T c₂ u).mp hu₂
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    rw [add_assoc, add_comm k₁, Function.iterate_add_apply, hk₁,
      Function.iterate_succ_apply, hp₁] at hk₂
    have h1 := dist_iterate_parent_le T m v; rw [hk₂] at h1
    have hd2 := T.dist_parent_lt hc₂; rw [hp₂] at hd2; omega
  · exact hne (hk₁.symm.trans hk₂)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    rw [add_assoc, add_comm k₂, Function.iterate_add_apply, hk₂,
      Function.iterate_succ_apply, hp₂] at hk₁
    have h1 := dist_iterate_parent_le T m v; rw [hk₁] at h1
    have hd2 := T.dist_parent_lt hc₁; rw [hp₁] at hd2; omega

private lemma subtreeFinset_lt_of_child_lt {n : ℕ} [NeZero n] (T : NoncrossingTree n)
    {v c₁ c₂ : Fin n} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hp₁ : T.parent c₁ = v) (hp₂ : T.parent c₂ = v) (hlt : c₁ < c₂)
    {u₁ u₂ : Fin n} (hu₁ : u₁ ∈ subtreeFinset T c₁) (hu₂ : u₂ ∈ subtreeFinset T c₂) :
    u₁ < u₂ := by
  by_contra hle; push Not at hle
  have hdisj := subtreeFinset_disjoint_children T hc₁ hc₂ hp₁ hp₂ (ne_of_lt hlt)
  rcases eq_or_lt_of_le hle with rfl | hgt
  · exact Finset.disjoint_left.mp hdisj hu₁ hu₂
  · by_cases hu₁c₂ : u₁ ≤ c₂
    · rcases eq_or_lt_of_le hu₁c₂ with heq | hu₁lt
      · exact Finset.disjoint_left.mp hdisj hu₁ (heq ▸ self_mem_subtreeFinset T c₂)
      · exact Finset.disjoint_left.mp hdisj hu₁
          (subtreeFinset_convex T hc₂ hu₂ (self_mem_subtreeFinset T c₂) hgt hu₁lt)
    · push Not at hu₁c₂
      exact Finset.disjoint_left.mp hdisj
        (subtreeFinset_convex T hc₁ (self_mem_subtreeFinset T c₁) hu₁ hlt hu₁c₂)
        (self_mem_subtreeFinset T c₂)

private lemma parent_not_mem_child_subtree {n : ℕ} [NeZero n] (T : NoncrossingTree n)
    {v c : Fin n} (hc : c ≠ 0) (hp : T.parent c = v) : v ∉ subtreeFinset T c := by
  intro hv; obtain ⟨k, hk⟩ := (mem_subtreeFinset T c v).mp hv
  have h1 := dist_iterate_parent_le T k v; rw [hk] at h1
  have hd2 := T.dist_parent_lt hc; rw [hp] at hd2; omega

private lemma subtreeFinset_lt_parent_of_leftChild {n : ℕ} [NeZero n] (T : NoncrossingTree n)
    {v c : Fin n} (hc : c ≠ 0) (hp : T.parent c = v) (hcv : c < v)
    {u : Fin n} (hu : u ∈ subtreeFinset T c) : u < v := by
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hgt
  · exact parent_not_mem_child_subtree T hc hp hu
  · exact parent_not_mem_child_subtree T hc hp
      (subtreeFinset_convex T hc (self_mem_subtreeFinset T c) hu hcv hgt)

private lemma parent_lt_subtreeFinset_of_rightChild {n : ℕ} [NeZero n] (T : NoncrossingTree n)
    {v c : Fin n} (hc : c ≠ 0) (hp : T.parent c = v) (hvc : v < c)
    {u : Fin n} (hu : u ∈ subtreeFinset T c) : v < u := by
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact parent_not_mem_child_subtree T hc hp hu
  · exact parent_not_mem_child_subtree T hc hp
      (subtreeFinset_convex T hc hu (self_mem_subtreeFinset T c) hlt hvc)

private lemma subtreeFinset_partition_nonroot {n : ℕ} [NeZero n] (T : NoncrossingTree n)
    {v : Fin n} (hv : v ≠ 0) (u : Fin n) :
    u ∈ subtreeFinset T v ↔
      u = v ∨ (∃ c ∈ leftChildrenList T v, u ∈ subtreeFinset T c) ∨
        (∃ c ∈ rightChildrenList T v, u ∈ subtreeFinset T c) := by
  constructor
  · intro hu
    by_cases huv : u = v
    · exact Or.inl huv
    · obtain ⟨k, hk⟩ := (mem_subtreeFinset T v u).mp hu
      cases k with
      | zero => exact Or.inl hk
      | succ m =>
        set c := T.parent^[m] u
        have hpc : T.parent c = v := (Function.iterate_succ_apply' T.parent m u).symm.trans hk
        have hc0 : c ≠ 0 := fun h ↦ hv (by rw [← hpc, h, NoncrossingTree.parent_zero])
        have huc : u ∈ subtreeFinset T c := (mem_subtreeFinset T c u).mpr ⟨m, rfl⟩
        rcases lt_trichotomy c v with hlt | rfl | hgt
        · exact Or.inr (Or.inl ⟨c, (mem_leftChildrenList T v c).mpr ⟨hc0, hpc, hlt⟩, huc⟩)
        · exact absurd hpc (T.parent_ne_self_of_ne_zero hc0)
        · exact Or.inr (Or.inr ⟨c, (mem_rightChildrenList T v c).mpr ⟨hc0, hpc, hgt⟩, huc⟩)
  · rintro (rfl | ⟨c, hc, huc⟩ | ⟨c, hc, huc⟩)
    · exact self_mem_subtreeFinset T u
    · obtain ⟨_, hpc, _⟩ := (mem_leftChildrenList T v c).mp hc
      obtain ⟨m, hm⟩ := (mem_subtreeFinset T c u).mp huc
      exact (mem_subtreeFinset T v u).mpr ⟨m + 1, by rw [Function.iterate_succ_apply', hm, hpc]⟩
    · obtain ⟨_, hpc, _⟩ := (mem_rightChildrenList T v c).mp hc
      obtain ⟨m, hm⟩ := (mem_subtreeFinset T c u).mp huc
      exact (mem_subtreeFinset T v u).mpr ⟨m + 1, by rw [Function.iterate_succ_apply', hm, hpc]⟩

private lemma univ_partition_root {n : ℕ} [NeZero n] (T : NoncrossingTree n) (u : Fin n) :
    u = 0 ∨ ∃ c ∈ rootChildrenList T, u ∈ subtreeFinset T c := by
  by_cases hu0 : u = 0
  · exact Or.inl hu0
  · refine Or.inr ?_
    have hk := iterate_parent_dist_zero T u
    have hdpos : 0 < T.graph.dist u 0 := Nat.pos_iff_ne_zero.mpr fun h0 ↦ by
      rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0 with rfl | hnr
      · exact hu0 rfl
      · exact hnr (T.isTree.connected u 0)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdpos)
    rw [hm, Function.iterate_succ_apply'] at hk
    have hiter : ∀ j : ℕ, j ≤ T.graph.dist u 0 →
        T.graph.dist (T.parent^[j] u) 0 + j = T.graph.dist u 0 := by
      intro j hj; induction j with
      | zero => simp
      | succ j ih =>
        have hj0 : T.parent^[j] u ≠ 0 := fun h0 ↦ by
          have := ih (Nat.le_of_succ_le hj); rw [h0, SimpleGraph.dist_self] at this; omega
        have hd := T.isTree.dist_rootParent_add_one hj0
        rw [← NoncrossingTree.parent_def] at hd; rw [Function.iterate_succ_apply']
        have := ih (Nat.le_of_succ_le hj); omega
    have h1 : T.graph.dist (T.parent^[m] u) 0 = 1 := by have := hiter m (by omega); omega
    have hc0 : T.parent^[m] u ≠ 0 := fun hc ↦ by rw [hc, SimpleGraph.dist_self] at h1; omega
    exact ⟨T.parent^[m] u, (mem_rootChildrenList T _).mpr ⟨hc0, hk⟩,
      (mem_subtreeFinset T _ u).mpr ⟨m, rfl⟩⟩

/-! ### 4. Sorted Subtree Intervals and Partitioning -/

/-- Strictly increasing list of vertices in the subtree of `T` rooted at `v`. -/
noncomputable def sortSubtree {n : ℕ} [NeZero n] (T : NoncrossingTree n) (v : Fin n) :
    List (Fin n) :=
  (subtreeFinset T v).sort (· ≤ ·)

/-- Membership in `sortSubtree T v` agrees with `subtreeFinset T v`. -/
@[simp] theorem mem_sortSubtree {n : ℕ} [NeZero n] (T : NoncrossingTree n) (v u : Fin n) :
    u ∈ sortSubtree T v ↔ u ∈ subtreeFinset T v :=
  Finset.mem_sort (· ≤ ·)

/-- The list `sortSubtree T v` is strictly increasing. -/
theorem pairwise_sortSubtree {n : ℕ} [NeZero n] (T : NoncrossingTree n) (v : Fin n) :
    (sortSubtree T v).Pairwise (· < ·) :=
  pairwise_finset_sort _

/-- Every subtree list `sortSubtree T v` is nonempty because it contains `v`. -/
theorem sortSubtree_ne_nil {n : ℕ} [NeZero n] (T : NoncrossingTree n) (v : Fin n) :
    sortSubtree T v ≠ [] := by
  intro h
  have hmem : v ∈ sortSubtree T v := (mem_sortSubtree T v v).mpr (self_mem_subtreeFinset T v)
  rw [h] at hmem; cases hmem

/-- In-order decomposition of `sortSubtree T v` for a non-root vertex `v` into left child
subtrees, `v` itself, and right child subtrees. -/
theorem sortSubtree_nonroot {n : ℕ} [NeZero n] (T : NoncrossingTree n) {v : Fin n}
    (hv : v ≠ 0) :
    sortSubtree T v =
      ((leftChildrenList T v).flatMap (sortSubtree T)) ++ [v] ++
        ((rightChildrenList T v).flatMap (sortSubtree T)) := by
  let L := (leftChildrenList T v).flatMap (sortSubtree T)
  let R := (rightChildrenList T v).flatMap (sortSubtree T)
  have hmemL : ∀ u, u ∈ L ↔ ∃ c ∈ leftChildrenList T v, u ∈ subtreeFinset T c := by
    intro u; simp [L, List.mem_flatMap]
  have hmemR : ∀ u, u ∈ R ↔ ∃ c ∈ rightChildrenList T v, u ∈ subtreeFinset T c := by
    intro u; simp [R, List.mem_flatMap]
  have hpwL : L.Pairwise (· < ·) := by
    rw [List.pairwise_flatMap]; refine ⟨fun c _ ↦ pairwise_sortSubtree T c, ?_⟩
    refine (pairwise_leftChildrenList T v).imp_of_mem fun {c₁ c₂} hc₁ hc₂ hlt u₁ hu₁ u₂ hu₂ ↦ ?_
    obtain ⟨hc₁0, hp₁, _⟩ := (mem_leftChildrenList T v c₁).mp hc₁
    obtain ⟨hc₂0, hp₂, _⟩ := (mem_leftChildrenList T v c₂).mp hc₂
    exact subtreeFinset_lt_of_child_lt T hc₁0 hc₂0 hp₁ hp₂ hlt
      ((mem_sortSubtree T c₁ u₁).mp hu₁) ((mem_sortSubtree T c₂ u₂).mp hu₂)
  have hpwR : R.Pairwise (· < ·) := by
    rw [List.pairwise_flatMap]; refine ⟨fun c _ ↦ pairwise_sortSubtree T c, ?_⟩
    refine (pairwise_rightChildrenList T v).imp_of_mem fun {c₁ c₂} hc₁ hc₂ hlt u₁ hu₁ u₂ hu₂ ↦ ?_
    obtain ⟨hc₁0, hp₁, _⟩ := (mem_rightChildrenList T v c₁).mp hc₁
    obtain ⟨hc₂0, hp₂, _⟩ := (mem_rightChildrenList T v c₂).mp hc₂
    exact subtreeFinset_lt_of_child_lt T hc₁0 hc₂0 hp₁ hp₂ hlt
      ((mem_sortSubtree T c₁ u₁).mp hu₁) ((mem_sortSubtree T c₂ u₂).mp hu₂)
  have hLv : ∀ u ∈ L, u < v := fun u hu ↦ by
    obtain ⟨c, hc, huc⟩ := (hmemL u).mp hu
    obtain ⟨hc0, hpc, hcv⟩ := (mem_leftChildrenList T v c).mp hc
    exact subtreeFinset_lt_parent_of_leftChild T hc0 hpc hcv huc
  have hvR : ∀ u ∈ R, v < u := fun u hu ↦ by
    obtain ⟨c, hc, huc⟩ := (hmemR u).mp hu
    obtain ⟨hc0, hpc, hvc⟩ := (mem_rightChildrenList T v c).mp hc
    exact parent_lt_subtreeFinset_of_rightChild T hc0 hpc hvc huc
  have hpw : (L ++ [v] ++ R).Pairwise (· < ·) := by
    rw [List.append_assoc, List.pairwise_append]
    refine ⟨hpwL, List.pairwise_cons.mpr ⟨hvR, hpwR⟩, fun u hu w hw ↦ ?_⟩
    rcases List.mem_cons.mp hw with rfl | hwR
    · exact hLv u hu
    · exact lt_trans (hLv u hu) (hvR w hwR)
  refine finset_sort_eq_of_pairwise (subtreeFinset T v) hpw fun u ↦ ?_
  rw [List.append_assoc, List.mem_append, List.singleton_append, List.mem_cons, hmemL, hmemR,
    subtreeFinset_partition_nonroot T hv]
  exact or_left_comm

/-- Partition of `List.finRange n` into `0` followed by the sorted subtrees of all root children. -/
theorem finRange_eq_cons_flatMap {n : ℕ} [NeZero n] (T : NoncrossingTree n) :
    List.finRange n = 0 :: (rootChildrenList T).flatMap (sortSubtree T) := by
  let R := (rootChildrenList T).flatMap (sortSubtree T)
  have hmemR : ∀ u, u ∈ R ↔ ∃ c ∈ rootChildrenList T, u ∈ subtreeFinset T c := by
    intro u; simp [R, List.mem_flatMap]
  have hpwR : R.Pairwise (· < ·) := by
    rw [List.pairwise_flatMap]; refine ⟨fun c _ ↦ pairwise_sortSubtree T c, ?_⟩
    refine (pairwise_rootChildrenList T).imp_of_mem fun {c₁ c₂} hc₁ hc₂ hlt u₁ hu₁ u₂ hu₂ ↦ ?_
    obtain ⟨hc₁0, hp₁⟩ := (mem_rootChildrenList T c₁).mp hc₁
    obtain ⟨hc₂0, hp₂⟩ := (mem_rootChildrenList T c₂).mp hc₂
    exact subtreeFinset_lt_of_child_lt T hc₁0 hc₂0 hp₁ hp₂ hlt
      ((mem_sortSubtree T c₁ u₁).mp hu₁) ((mem_sortSubtree T c₂ u₂).mp hu₂)
  have h0R : ∀ u ∈ R, (0 : Fin n) < u := fun u hu ↦ by
    obtain ⟨c, hc, huc⟩ := (hmemR u).mp hu
    obtain ⟨hc0, hpc⟩ := (mem_rootChildrenList T c).mp hc
    exact parent_lt_subtreeFinset_of_rightChild T hc0 hpc (Fin.pos_iff_ne_zero.mpr hc0) huc
  have hpw : (0 :: R).Pairwise (· < ·) := List.pairwise_cons.mpr ⟨h0R, hpwR⟩
  have hsort1 : (Finset.univ : Finset (Fin n)).sort (· ≤ ·) = 0 :: R :=
    finset_sort_eq_of_pairwise _ hpw fun u ↦ by
      rw [List.mem_cons, hmemR]; simp only [Finset.mem_univ, iff_true]
      exact univ_partition_root T u
  have hpwFin : (List.finRange n).Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by simp [Fin.lt_def, hij]
  have hsort2 : (Finset.univ : Finset (Fin n)).sort (· ≤ ·) = List.finRange n :=
    finset_sort_eq_of_pairwise _ hpwFin fun u ↦ by simp
  exact hsort2.symm.trans hsort1

/-- Contiguous interval property: for `v ≠ 0`, the `j`-th vertex of `sortSubtree T v` equals the
initial vertex plus `j`. -/
theorem sortSubtree_getElem_val {n : ℕ} [NeZero n] (T : NoncrossingTree n) {v : Fin n}
    (hv : v ≠ 0) (j : ℕ) (hj : j < (sortSubtree T v).length) :
    ((sortSubtree T v)[j]).1 = ((sortSubtree T v)[0]'(List.length_pos_iff.mpr
      (sortSubtree_ne_nil T v))).1 + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj0 : j < (sortSubtree T v).length := by omega
    have hlt : (sortSubtree T v)[j] < (sortSubtree T v)[j + 1] :=
      List.pairwise_iff_getElem.mp (pairwise_sortSubtree T v) j (j + 1) hj0 hj (Nat.lt_succ_self j)
    have hprev := ih hj0
    by_contra hne
    have hgap : ((sortSubtree T v)[j]).1 + 1 < ((sortSubtree T v)[j + 1]).1 := by
      rw [Fin.lt_def] at hlt; omega
    let w : Fin n := ⟨((sortSubtree T v)[j]).1 + 1, by
      have := ((sortSubtree T v)[j + 1]).isLt; omega⟩
    have hxj : (sortSubtree T v)[j] ∈ subtreeFinset T v :=
      (mem_sortSubtree T v _).mp (List.getElem_mem hj0)
    have hxj1 : (sortSubtree T v)[j + 1] ∈ subtreeFinset T v :=
      (mem_sortSubtree T v _).mp (List.getElem_mem hj)
    have hw_mem : w ∈ sortSubtree T v := (mem_sortSubtree T v w).mpr
      (subtreeFinset_convex T hv hxj hxj1
        (by simp [Fin.lt_def, w]) (by simp [Fin.lt_def, w]; omega))
    obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hw_mem
    by_cases hkj : k ≤ j
    · rcases eq_or_lt_of_le hkj with rfl | hklt
      · have := congrArg Fin.val hk_eq; dsimp [w] at this; omega
      · have hle := List.pairwise_iff_getElem.mp (pairwise_sortSubtree T v) k j hk_lt hj0 hklt
        rw [hk_eq, Fin.lt_def] at hle; dsimp [w] at hle; omega
    · have hkgt : j + 1 ≤ k := by omega
      rcases eq_or_lt_of_le hkgt with rfl | hklt
      · have := congrArg Fin.val hk_eq; dsimp [w] at this; omega
      · have hle := List.pairwise_iff_getElem.mp (pairwise_sortSubtree T v) (j + 1) k hj hk_lt hklt
        rw [hk_eq, Fin.lt_def] at hle; dsimp [w] at hle; omega

/-! ### 5. Node and Edge-Count Preservation of the Forward Map -/

/-- For a non-root vertex `v`, the node count of `toButterfly T v` equals the length of
`sortSubtree T v`. -/
theorem toButterfly_numNodes_eq {n : ℕ} [NeZero n] (T : NoncrossingTree n) {v : Fin n}
    (hv : v ≠ 0) : (toButterfly T v).numNodes = (sortSubtree T v).length := by
  have hrec : ∀ d : ℕ, ∀ v : Fin n, v ≠ 0 → n - T.graph.dist v 0 = d →
      (toButterfly T v).numNodes = (sortSubtree T v).length := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro v hv hd
      rw [toButterfly_apply, KButterfly.numNodes_node, Fin.sum_univ_two, sortSubtree_nonroot T hv]
      simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, List.length_append,
        List.length_singleton, List.length_flatMap, List.map_map, Function.comp_def]
      have hL : ((leftChildrenList T v).map fun u ↦ (toButterfly T u).numNodes).sum =
          ((leftChildrenList T v).map fun u ↦ (sortSubtree T u).length).sum :=
        congrArg List.sum (List.map_congr_left fun u hu ↦ by
          obtain ⟨hu0, hpu, _⟩ := (mem_leftChildrenList T v u).mp hu
          exact ih _ (hd ▸ T.sub_dist_lt_of_parent hu0 hpu) u hu0 rfl)
      have hR : ((rightChildrenList T v).map fun u ↦ (toButterfly T u).numNodes).sum =
          ((rightChildrenList T v).map fun u ↦ (sortSubtree T u).length).sum :=
        congrArg List.sum (List.map_congr_left fun u hu ↦ by
          obtain ⟨hu0, hpu, _⟩ := (mem_rightChildrenList T v u).mp hu
          exact ih _ (hd ▸ T.sub_dist_lt_of_parent hu0 hpu) u hu0 rfl)
      rw [hL, hR]; omega
  exact hrec _ v hv rfl

/-- The `2`-non-crossing tree associated with `T : NoncrossingTree n` has `n` nodes. -/
theorem toKNoncrossingTree_numNodes {n : ℕ} [NeZero n] (T : NoncrossingTree n) :
    (toKNoncrossingTree T).numNodes = n := by
  rw [toKNoncrossingTree_def, KNoncrossingTree.numNodes_def, List.map_map, Function.comp_def]
  have hsum : ((rootChildrenList T).map fun c ↦ (toButterfly T c).numNodes).sum =
      ((rootChildrenList T).map fun c ↦ (sortSubtree T c).length).sum :=
    congrArg List.sum (List.map_congr_left fun c hc ↦
      toButterfly_numNodes_eq T ((mem_rootChildrenList T c).mp hc).1)
  rw [hsum, ← List.length_flatMap]
  have hlen := congrArg List.length (finRange_eq_cons_flatMap T)
  rw [List.length_finRange, List.length_cons] at hlen; omega

private lemma filter_ne_add_ite {α : Type*} [DecidableEq α] (l : List α) (c : α) (hc : c ∈ l)
    (hnd : l.Nodup) (q : α → Bool) :
    (l.filter fun w ↦ decide (w ≠ c) && q w).length + (if q c then 1 else 0) =
      (l.filter q).length := by
  induction l with
  | nil => cases hc
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hc with rfl | hmem
    · have htail : (l.filter fun w ↦ decide (w ≠ c) && q w) = l.filter q :=
        List.filter_congr fun w hw ↦ by have hwc : w ≠ c := fun h ↦ hnd.1 (h ▸ hw); simp [hwc]
      rw [List.filter_cons_of_neg (by simp), htail, List.filter_cons]
      cases q c <;> simp
    · have hac : a ≠ c := fun h ↦ hnd.1 (h ▸ hmem)
      have ih' := ih hmem hnd.2
      simp only [List.filter_cons, hac, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
      cases hqa : q a <;> cases hqc : q c <;> simp_all

private lemma toButterfly_edgeCountOfType_zero {n : ℕ} [NeZero n] (T : NoncrossingTree n)
    [DecidablePred T.isLeftEdge] {v : Fin n} (hv : v ≠ 0) :
    (toButterfly T v).edgeCountOfType 0 =
      ((sortSubtree T v).filter fun u ↦ decide (u ≠ v ∧ T.isLeftEdge u)).length := by
  have hrec : ∀ d : ℕ, ∀ v : Fin n, v ≠ 0 → n - T.graph.dist v 0 = d →
      (toButterfly T v).edgeCountOfType 0 =
        ((sortSubtree T v).filter fun u ↦ decide (u ≠ v ∧ T.isLeftEdge u)).length := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro v hv hd
      rw [toButterfly_apply, KButterfly.edgeCountOfType_node, Fin.sum_univ_two,
        sortSubtree_nonroot T hv]
      simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, List.map_map,
        Function.comp_def, List.filter_append, List.length_append, List.filter_cons, ne_eq,
        not_true_eq_false, false_and, decide_false, Bool.false_eq_true, List.filter_nil,
        List.length_nil, add_zero, List.length_map]
      have hL : ((leftChildrenList T v).map fun u ↦ (toButterfly T u).edgeCountOfType 0).sum =
          ((leftChildrenList T v).map fun u ↦
            ((sortSubtree T u).filter fun w ↦ decide (w ≠ u ∧ T.isLeftEdge w)).length).sum :=
        congrArg List.sum (List.map_congr_left fun u hu ↦ by
          obtain ⟨hu0, hpu, _⟩ := (mem_leftChildrenList T v u).mp hu
          exact ih _ (hd ▸ T.sub_dist_lt_of_parent hu0 hpu) u hu0 rfl)
      have hR : ((rightChildrenList T v).map fun u ↦ (toButterfly T u).edgeCountOfType 0).sum =
          ((rightChildrenList T v).map fun u ↦
            ((sortSubtree T u).filter fun w ↦ decide (w ≠ u ∧ T.isLeftEdge w)).length).sum :=
        congrArg List.sum (List.map_congr_left fun u hu ↦ by
          obtain ⟨hu0, hpu, _⟩ := (mem_rightChildrenList T v u).mp hu
          exact ih _ (hd ▸ T.sub_dist_lt_of_parent hu0 hpu) u hu0 rfl)
      have hL_split : (((leftChildrenList T v).flatMap (sortSubtree T)).filter
          fun w ↦ decide (w ≠ v ∧ T.isLeftEdge w)).length =
          (leftChildrenList T v).length +
            ((leftChildrenList T v).map fun u ↦
              ((sortSubtree T u).filter fun w ↦ decide (w ≠ u ∧ T.isLeftEdge w)).length).sum := by
        have hmemL : ∀ u ∈ leftChildrenList T v, u ≠ 0 ∧ T.parent u = v ∧ u < v :=
          fun u hu ↦ (mem_leftChildrenList T v u).mp hu
        generalize hl : leftChildrenList T v = l at hmemL ⊢; clear hl
        induction l with
        | nil => simp
        | cons c cs ihcs =>
          obtain ⟨hc0, hpc, hcv⟩ := hmemL c List.mem_cons_self
          have hfc : ((sortSubtree T c).filter fun w ↦ decide (w ≠ v ∧ T.isLeftEdge w)).length =
              1 + ((sortSubtree T c).filter fun w ↦ decide (w ≠ c ∧ T.isLeftEdge w)).length := by
            have hcongr : (sortSubtree T c).filter (fun w ↦ decide (w ≠ v ∧ T.isLeftEdge w)) =
                (sortSubtree T c).filter (fun w ↦ decide (T.isLeftEdge w)) :=
              List.filter_congr fun w hw ↦ by
                have hw' := (mem_sortSubtree T c w).mp hw
                simp [ne_of_lt (subtreeFinset_lt_parent_of_leftChild T hc0 hpc hcv hw')]
            rw [hcongr]
            have hmemc : c ∈ sortSubtree T c :=
              (mem_sortSubtree T c c).mpr (self_mem_subtreeFinset T c)
            have hstep := filter_ne_add_ite (sortSubtree T c) c hmemc
              (pairwise_sortSubtree T c).nodup (fun w ↦ decide (T.isLeftEdge w))
            have hleft : T.isLeftEdge c := ⟨hc0, hpc ▸ hcv⟩
            simp only [hleft, decide_true, ↓reduceIte] at hstep
            have hcongr2 : ((sortSubtree T c).filter fun w ↦ decide (w ≠ c) &&
                decide (T.isLeftEdge w)) =
                (sortSubtree T c).filter fun w ↦ decide (w ≠ c ∧ T.isLeftEdge w) :=
              List.filter_congr fun w _ ↦ by simp [Bool.decide_and]
            rw [hcongr2] at hstep; omega
          simp only [List.flatMap_cons, List.filter_append, List.length_append, List.length_cons,
            List.map_cons, List.sum_cons, hfc,
            ihcs fun u hu ↦ hmemL u (List.mem_cons_of_mem _ hu)]; omega
      have hR_split : (((rightChildrenList T v).flatMap (sortSubtree T)).filter
          fun w ↦ decide (w ≠ v ∧ T.isLeftEdge w)).length =
          ((rightChildrenList T v).map fun u ↦
            ((sortSubtree T u).filter fun w ↦ decide (w ≠ u ∧ T.isLeftEdge w)).length).sum := by
        have hmemR : ∀ u ∈ rightChildrenList T v, u ≠ 0 ∧ T.parent u = v ∧ v < u :=
          fun u hu ↦ (mem_rightChildrenList T v u).mp hu
        generalize hr : rightChildrenList T v = r at hmemR ⊢; clear hr
        induction r with
        | nil => simp
        | cons c cs ihcs =>
          obtain ⟨hc0, hpc, hvc⟩ := hmemR c List.mem_cons_self
          have hfc : ((sortSubtree T c).filter fun w ↦ decide (w ≠ v ∧ T.isLeftEdge w)).length =
              ((sortSubtree T c).filter fun w ↦ decide (w ≠ c ∧ T.isLeftEdge w)).length := by
            congr 1; refine List.filter_congr fun w hw ↦ ?_
            have hw' := (mem_sortSubtree T c w).mp hw
            have hwv := ne_of_gt (parent_lt_subtreeFinset_of_rightChild T hc0 hpc hvc hw')
            by_cases hwc : w = c
            · subst hwc; simp [hwv, hpc, not_lt_of_ge (le_of_lt hvc)]
            · simp [hwv, hwc]
          simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons,
            List.sum_cons, hfc, ihcs fun u hu ↦ hmemR u (List.mem_cons_of_mem _ hu)]
      rw [hL, hR, hL_split, hR_split]; omega
  exact hrec _ v hv rfl

/-- The number of type-`0` edges in `toKNoncrossingTree T` equals `T.leftEdgeCount`. -/
theorem toKNoncrossingTree_edgeCountOfType_zero {n : ℕ} [NeZero n] (T : NoncrossingTree n) :
    (toKNoncrossingTree T).edgeCountOfType 0 = T.leftEdgeCount := by
  classical
  rw [toKNoncrossingTree_def, KNoncrossingTree.edgeCountOfType_def,
    KNoncrossingTree.edgeCountOfTypeAt_def]
  have h01 : ¬ ((0 : Fin 2) = ⟨2 - 1, by decide⟩) := by decide
  simp only [h01, ↓reduceIte, zero_add, List.map_map, Function.comp_def]
  have hsum : ((rootChildrenList T).map fun c ↦ (toButterfly T c).edgeCountOfType 0).sum =
      ((rootChildrenList T).map fun c ↦
        ((sortSubtree T c).filter fun w ↦ decide (w ≠ c ∧ T.isLeftEdge w)).length).sum :=
    congrArg List.sum (List.map_congr_left fun c hc ↦
      toButterfly_edgeCountOfType_zero T ((mem_rootChildrenList T c).mp hc).1)
  have hsplit : (((rootChildrenList T).flatMap (sortSubtree T)).filter
      fun w ↦ decide (T.isLeftEdge w)).length =
      ((rootChildrenList T).map fun c ↦
        ((sortSubtree T c).filter fun w ↦ decide (w ≠ c ∧ T.isLeftEdge w)).length).sum := by
    have hmem0 : ∀ u ∈ rootChildrenList T, u ≠ 0 ∧ T.parent u = 0 :=
      fun u hu ↦ (mem_rootChildrenList T u).mp hu
    generalize hrc : rootChildrenList T = rc at hmem0 ⊢; clear hrc
    induction rc with
    | nil => simp
    | cons c cs ihcs =>
      obtain ⟨_, hpc⟩ := hmem0 c List.mem_cons_self
      have hfc : ((sortSubtree T c).filter fun w ↦ decide (T.isLeftEdge w)).length =
          ((sortSubtree T c).filter fun w ↦ decide (w ≠ c ∧ T.isLeftEdge w)).length := by
        congr 1; refine List.filter_congr fun w _ ↦ ?_
        by_cases hwc : w = c
        · subst hwc; simp [hpc]
        · simp [hwc]
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons,
        List.sum_cons, hfc, ihcs fun u hu ↦ hmem0 u (List.mem_cons_of_mem _ hu)]
  rw [hsum, ← hsplit]
  have hfin := congrArg (fun l ↦ (l.filter fun w ↦ decide (T.isLeftEdge w)).length)
    (finRange_eq_cons_flatMap T)
  rw [List.filter_cons_of_neg (by simp)] at hfin
  rw [← hfin, T.leftEdgeCount_eq_card_filter, ← Finset.length_sort (· ≤ ·)]
  have hpw : ((List.finRange n).filter fun w ↦ decide (T.isLeftEdge w)).Pairwise (· < ·) :=
    (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by simp [Fin.lt_def, hij]).filter _
  rw [finset_sort_eq_of_pairwise _ hpw fun u ↦ by simp]

/-- The number of type-`1` edges in `toKNoncrossingTree T` equals `T.rightEdgeCount`. -/
theorem toKNoncrossingTree_edgeCountOfType_one {n : ℕ} [NeZero n] (T : NoncrossingTree n) :
    (toKNoncrossingTree T).edgeCountOfType 1 = T.rightEdgeCount := by
  have hsumK := (toKNoncrossingTree T).sum_edgeCountOfType
  rw [Fin.sum_univ_two, toKNoncrossingTree_edgeCountOfType_zero] at hsumK
  have := toKNoncrossingTree_numNodes T
  have := (toKNoncrossingTree T).numEdges_add_one
  have := T.leftEdgeCount_add_rightEdgeCount; omega

end Papers.arxiv_2403_13937
