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

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.EdgeSide
public import Papers.arxiv_2408_09443.BottleneckPathMST
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Rooted Trees, Lowest Common Ancestors, Edge-on-Path Queries, and Jump Pointers

Formalization of Subsection 2.2 (`main.tex:174-184`) of `arXiv:2408.09443`:
rooted tree depths, ancestor partial order, lowest common ancestors `LCA(x, y)`,
the `O(1)` LCA-based test for checking `xy ∈ T(s, t)` (`main.tex:181-183`),
LCA path decomposition (`main.tex:252`), and concrete binary-lifting jump pointers
([BF04], [KM24], `main.tex:177, 232, 395`) for `O(log n)` tree-path minimum-edge queries
with `O(n log n)` preprocessing.

Upstream carriers reused from `CslibFrontier`:
* `SimpleGraph.IsTree.pathTo`, `SimpleGraph.IsTree.parent`, `SimpleGraph.IsTree.adj_parent`,
  `SimpleGraph.IsTree.length_pathTo_parent`, `SimpleGraph.IsTree.adj_iff_parent`
  (`CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic`),
* `SimpleGraph.edgeSide`, `SimpleGraph.mem_edgeSide`, `SimpleGraph.mem_edgeSide_swap`
  (`CslibFrontier.Foundations.Combinatorics.SimpleGraph.EdgeSide`).

## Main definitions

* `treeDepth`: depth `d_T(x) = |T(r, x)|` of `x` in `T` rooted at `r`.
* `IsAncestor`: ancestor relation `a ∈ T(r, x)`.
* `upEdges`: list of upward parent edges along `k` parent steps from `v`.
* `lca`: lowest common ancestor `LCA_r(x, y)` in a rooted tree `(T, r)`.
* `edgeOnPathViaLCA`: `O(1)` Boolean test for `s(u, v) ∈ T(s, t)` using 2 LCA calls.
* `jumpUp`, `jumpMinEdge`, `jumpPathMinEdge`, `jumpPreprocessCost`, `jumpQueryCost`:
  concrete binary-lifting tables and `O(log n)` path minimum-edge query.

## Main results

* `isAncestor_lca_iff`: universal property `a ⪯ lca x y ↔ a ⪯ x ∧ a ⪯ y`.
* `mem_treePath_edges_iff_lca_union`: path decomposition `T(u, v) = T(u, z) ∪ T(v, z)` at
  `z = LCA(u, v)` (`main.tex:252`).
* `mem_edgeSide_iff_lca`, `mem_treePath_edges_iff_lca`, `edgeOnPathViaLCA_eq_true_iff`:
  exact `O(1)` LCA characterization of `xy ∈ T(s, t)` (`main.tex:181-183`).
* `jumpPathMinEdge_spec`, `jumpQueryCost_eq`: correctness and `O(log n)` query / `O(n log n)`
  preprocessing cost of binary-lifting path-minimum queries (`main.tex:177, 232, 395`).
-/

public section

namespace Papers.arxiv_2408_09443

open SimpleGraph

section DepthAndAncestors

variable {V : Type*}

/-- Depth `d_T(x) = |T(r, x)|` of a vertex `x` in a tree `T` rooted at `r` (`main.tex:181`). -/
noncomputable def treeDepth {T : SimpleGraph V} (hT : T.IsTree) (r x : V) : ℕ :=
  (hT.pathTo r x).length

/-- `a` is an ancestor of `x` in `T` rooted at `r` iff `a` lies on the path `T(x, r)`. -/
def IsAncestor {T : SimpleGraph V} (hT : T.IsTree) (r a x : V) : Prop :=
  a ∈ (hT.pathTo r x).support

@[simp]
theorem treeDepth_root {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    treeDepth hT r r = 0 := by
  unfold treeDepth
  simp

theorem treeDepth_eq_zero_iff {T : SimpleGraph V} (hT : T.IsTree) (r x : V) :
    treeDepth hT r x = 0 ↔ x = r := by
  unfold treeDepth
  constructor
  · intro h
    exact Walk.eq_of_length_eq_zero h
  · rintro rfl
    simp

theorem treeDepth_parent {T : SimpleGraph V} (hT : T.IsTree) (r : V) {x : V} (hx : x ≠ r) :
    treeDepth hT r (hT.parent r x) + 1 = treeDepth hT r x :=
  hT.length_pathTo_parent r hx

theorem treeDepth_parent_lt {T : SimpleGraph V} (hT : T.IsTree) (r : V) {x : V} (hx : x ≠ r) :
    treeDepth hT r (hT.parent r x) < treeDepth hT r x := by
  have := treeDepth_parent hT r hx
  omega

theorem pathTo_eq_cons_parent {T : SimpleGraph V} (hT : T.IsTree) (r : V) {x : V} (hx : x ≠ r) :
    hT.pathTo r x = Walk.cons (hT.adj_parent r hx) (hT.pathTo r (hT.parent r x)) := by
  cases hp : hT.pathTo r x with
  | nil => exact absurd rfl hx
  | @cons _ w _ hadj rest =>
    have hrest_path : rest.IsPath := by
      have hp' := hT.isPath_pathTo r x
      rw [hp, Walk.cons_isPath_iff] at hp'
      exact hp'.1
    have hrest_eq : rest = hT.pathTo r w := hT.eq_pathTo r hrest_path
    have hdw : treeDepth hT r w + 1 = treeDepth hT r x := by
      unfold treeDepth
      rw [hp, Walk.length_cons, hrest_eq]
    have hpar : hT.parent r x = w := by
      rcases (hT.adj_iff_parent r).mp hadj with ⟨_, hpx⟩ | ⟨hwr, hpw⟩
      · exact hpx
      · have := treeDepth_parent hT r hwr
        rw [hpw] at this
        omega
    subst hpar
    rw [hrest_eq]

theorem treeDepth_iter_parent {T : SimpleGraph V} (hT : T.IsTree) (r : V) (k : ℕ) (x : V) :
    treeDepth hT r ((hT.parent r)^[k] x) = treeDepth hT r x - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases hr : (hT.parent r)^[k] x = r
    · rw [hr, SimpleGraph.IsTree.parent_self, treeDepth_root]
      rw [hr, treeDepth_root] at ih
      omega
    · have h1 := treeDepth_parent hT r hr
      omega

theorem iter_parent_treeDepth {T : SimpleGraph V} (hT : T.IsTree) (r x : V) :
    (hT.parent r)^[treeDepth hT r x] x = r := by
  rw [← treeDepth_eq_zero_iff hT r, treeDepth_iter_parent, Nat.sub_self]

theorem iter_parent_eq_root_of_ge {T : SimpleGraph V} (hT : T.IsTree) (r x : V) {k : ℕ}
    (hk : treeDepth hT r x ≤ k) :
    (hT.parent r)^[k] x = r := by
  rw [← treeDepth_eq_zero_iff hT r, treeDepth_iter_parent]
  omega

theorem treeDepth_lt_card [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r x : V) :
    treeDepth hT r x < Fintype.card V := by
  have hnodup : (hT.pathTo r x).support.Nodup := (hT.isPath_pathTo r x).support_nodup
  have hle : (hT.pathTo r x).support.length ≤ Fintype.card V := hnodup.length_le_card
  have hlen : (hT.pathTo r x).support.length = treeDepth hT r x + 1 := Walk.length_support _
  omega

/-- Ancestor characterization via iterated parent steps. -/
theorem isAncestor_iff_exists_iter {T : SimpleGraph V} (hT : T.IsTree) (r a x : V) :
    IsAncestor hT r a x ↔ ∃ k, (hT.parent r)^[k] x = a := by
  unfold IsAncestor
  suffices h : ∀ d : ℕ, ∀ x : V, treeDepth hT r x = d →
      (a ∈ (hT.pathTo r x).support ↔ ∃ k ≤ d, (hT.parent r)^[k] x = a) by
    constructor
    · intro ha
      obtain ⟨k, _, hk⟩ := (h (treeDepth hT r x) x rfl).mp ha
      exact ⟨k, hk⟩
    · rintro ⟨k, rfl⟩
      by_cases hk : k ≤ treeDepth hT r x
      · exact (h (treeDepth hT r x) x rfl).mpr ⟨k, hk, rfl⟩
      · have hroot : (hT.parent r)^[k] x = r := iter_parent_eq_root_of_ge hT r x (by omega)
        rw [hroot]
        exact Walk.end_mem_support _
  intro d
  induction d with
  | zero =>
    intro x hx
    have hxr : x = r := (treeDepth_eq_zero_iff hT r x).mp hx
    subst hxr
    simp [SimpleGraph.IsTree.pathTo_self, eq_comm]
  | succ d ih =>
    intro x hx
    have hxr : x ≠ r := by
      intro h; subst h; simp at hx
    have hdp : treeDepth hT r (hT.parent r x) = d := by
      have := treeDepth_parent hT r hxr
      omega
    rw [pathTo_eq_cons_parent hT r hxr, Walk.support_cons, List.mem_cons]
    constructor
    · rintro (rfl | ha)
      · exact ⟨0, Nat.zero_le _, rfl⟩
      · obtain ⟨k, hk, heq⟩ := (ih (hT.parent r x) hdp).mp ha
        exact ⟨k + 1, by omega, by rwa [Function.iterate_succ_apply]⟩
    · rintro ⟨k, hk, heq⟩
      cases k with
      | zero => exact Or.inl heq.symm
      | succ k =>
        rw [Function.iterate_succ_apply] at heq
        exact Or.inr ((ih (hT.parent r x) hdp).mpr ⟨k, by omega, heq⟩)

theorem depth_le_of_isAncestor {T : SimpleGraph V} (hT : T.IsTree) (r : V) {a x : V}
    (h : IsAncestor hT r a x) :
    treeDepth hT r a ≤ treeDepth hT r x := by
  obtain ⟨k, rfl⟩ := (isAncestor_iff_exists_iter hT r a x).mp h
  rw [treeDepth_iter_parent]
  exact Nat.sub_le _ _

theorem iter_parent_eq_of_isAncestor {T : SimpleGraph V} (hT : T.IsTree) (r : V) {a x : V}
    (h : IsAncestor hT r a x) :
    (hT.parent r)^[treeDepth hT r x - treeDepth hT r a] x = a := by
  obtain ⟨k, rfl⟩ := (isAncestor_iff_exists_iter hT r a x).mp h
  rw [treeDepth_iter_parent]
  by_cases hk : k ≤ treeDepth hT r x
  · have hsub : treeDepth hT r x - (treeDepth hT r x - k) = k := by omega
    rw [hsub]
  · rw [iter_parent_eq_root_of_ge hT r x (by omega),
      iter_parent_eq_root_of_ge hT r x (by omega)]

theorem isAncestor_iff_depth_iter {T : SimpleGraph V} (hT : T.IsTree) (r a x : V) :
    IsAncestor hT r a x ↔
      treeDepth hT r a ≤ treeDepth hT r x ∧
        (hT.parent r)^[treeDepth hT r x - treeDepth hT r a] x = a :=
  ⟨fun h ↦ ⟨depth_le_of_isAncestor hT r h, iter_parent_eq_of_isAncestor hT r h⟩,
   fun ⟨_, heq⟩ ↦ (isAncestor_iff_exists_iter hT r a x).mpr ⟨_, heq⟩⟩

theorem isAncestor_refl {T : SimpleGraph V} (hT : T.IsTree) (r x : V) :
    IsAncestor hT r x x :=
  (isAncestor_iff_exists_iter hT r x x).mpr ⟨0, rfl⟩

theorem isAncestor_trans {T : SimpleGraph V} (hT : T.IsTree) (r : V) {a b c : V}
    (hab : IsAncestor hT r a b) (hbc : IsAncestor hT r b c) :
    IsAncestor hT r a c := by
  obtain ⟨k₁, rfl⟩ := (isAncestor_iff_exists_iter hT r a b).mp hab
  obtain ⟨k₂, rfl⟩ := (isAncestor_iff_exists_iter hT r b c).mp hbc
  exact (isAncestor_iff_exists_iter hT r _ c).mpr
    ⟨k₁ + k₂, by rw [Function.iterate_add_apply]⟩

theorem isAncestor_antisymm {T : SimpleGraph V} (hT : T.IsTree) (r : V) {a b : V}
    (hab : IsAncestor hT r a b) (hba : IsAncestor hT r b a) :
    a = b := by
  have hd1 := depth_le_of_isAncestor hT r hab
  have hd2 := depth_le_of_isAncestor hT r hba
  have heq : treeDepth hT r b - treeDepth hT r a = 0 := by omega
  have h1 := iter_parent_eq_of_isAncestor hT r hab
  rw [heq] at h1
  exact h1.symm

theorem root_isAncestor {T : SimpleGraph V} (hT : T.IsTree) (r x : V) :
    IsAncestor hT r r x :=
  (isAncestor_iff_exists_iter hT r r x).mpr ⟨treeDepth hT r x, iter_parent_treeDepth hT r x⟩

theorem parent_isAncestor {T : SimpleGraph V} (hT : T.IsTree) (r x : V) :
    IsAncestor hT r (hT.parent r x) x :=
  (isAncestor_iff_exists_iter hT r _ x).mpr ⟨1, rfl⟩

theorem isAncestor_of_isAncestor_of_depth_le {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    {a b x : V} (ha : IsAncestor hT r a x) (hb : IsAncestor hT r b x)
    (hd : treeDepth hT r a ≤ treeDepth hT r b) :
    IsAncestor hT r a b := by
  have hdx_b := depth_le_of_isAncestor hT r hb
  have ha_eq := iter_parent_eq_of_isAncestor hT r ha
  have hb_eq := iter_parent_eq_of_isAncestor hT r hb
  rw [isAncestor_iff_exists_iter]
  refine ⟨treeDepth hT r b - treeDepth hT r a, ?_⟩
  have hsum : treeDepth hT r b - treeDepth hT r a + (treeDepth hT r x - treeDepth hT r b) =
      treeDepth hT r x - treeDepth hT r a := by omega
  calc (hT.parent r)^[treeDepth hT r b - treeDepth hT r a] b
      = (hT.parent r)^[treeDepth hT r b - treeDepth hT r a]
          ((hT.parent r)^[treeDepth hT r x - treeDepth hT r b] x) := by rw [hb_eq]
    _ = (hT.parent r)^[treeDepth hT r b - treeDepth hT r a +
          (treeDepth hT r x - treeDepth hT r b)] x := (Function.iterate_add_apply _ _ _ _).symm
    _ = (hT.parent r)^[treeDepth hT r x - treeDepth hT r a] x := by rw [hsum]
    _ = a := ha_eq

/-- The list of `k` upward parent edges starting at `v` under parent map `par`. -/
def upEdges (par : V → V) : ℕ → V → List (Sym2 V)
  | 0, _ => []
  | k + 1, v => s(v, par v) :: upEdges par k (par v)

@[simp]
theorem upEdges_zero (par : V → V) (v : V) : upEdges par 0 v = [] := by
  unfold upEdges; rfl

@[simp]
theorem upEdges_succ (par : V → V) (k : ℕ) (v : V) :
    upEdges par (k + 1) v = s(v, par v) :: upEdges par k (par v) := by
  conv_lhs => unfold upEdges

theorem upEdges_add (par : V → V) (k₁ k₂ : ℕ) (v : V) :
    upEdges par (k₁ + k₂) v = upEdges par k₁ v ++ upEdges par k₂ (par^[k₁] v) := by
  induction k₁ generalizing v with
  | zero => simp
  | succ k₁ ih =>
    rw [Nat.succ_add, upEdges_succ, upEdges_succ, List.cons_append, Function.iterate_succ_apply]
    exact congrArg _ (ih (par v))

private theorem treePath_edges_congr {T : SimpleGraph V} (hT : T.IsTree) {u v₁ v₂ : V}
    (h : v₁ = v₂) : (treePath hT u v₁).edges = (treePath hT u v₂).edges := by
  subst h; rfl

private theorem treePath_support_congr {T : SimpleGraph V} (hT : T.IsTree) {u v₁ v₂ : V}
    (h : v₁ = v₂) : (treePath hT u v₁).support = (treePath hT u v₂).support := by
  subst h; rfl

/-- The `k`-step upward walk from `v` to `parent^[k] v` when `k ≤ depth v`, proved to equal
`treePath hT v (parent^[k] v)` with exact edge list `upEdges (hT.parent r) k v`. -/
theorem treePath_iter_parent_edges {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    ∀ k : ℕ, ∀ v : V, k ≤ treeDepth hT r v →
      (treePath hT v ((hT.parent r)^[k] v)).edges = upEdges (hT.parent r) k v ∧
      ∀ w ∈ (treePath hT v ((hT.parent r)^[k] v)).support,
        treeDepth hT r v - k ≤ treeDepth hT r w ∧ treeDepth hT r w ≤ treeDepth hT r v := by
  intro k
  induction k with
  | zero =>
    intro v _
    have hnil : treePath hT v v = Walk.nil := (eq_treePath hT Walk.IsPath.nil).symm
    simp [hnil]
  | succ k ih =>
    intro v hk
    have hvr : v ≠ r := by
      intro h; subst h; simp at hk
    have hdp : treeDepth hT r (hT.parent r v) + 1 = treeDepth hT r v := treeDepth_parent hT r hvr
    have hk' : k ≤ treeDepth hT r (hT.parent r v) := by omega
    obtain ⟨hedges, hsupp⟩ := ih (hT.parent r v) hk'
    have hv_notMem :
        v ∉ (treePath hT (hT.parent r v) ((hT.parent r)^[k] (hT.parent r v))).support :=
      fun hm ↦ by
        have hle := (hsupp v hm).2
        omega
    let q : T.Walk v ((hT.parent r)^[k] (hT.parent r v)) :=
      Walk.cons (hT.adj_parent r hvr)
        (treePath hT (hT.parent r v) ((hT.parent r)^[k] (hT.parent r v)))
    have hq_path : q.IsPath := (treePath_isPath hT _ _).cons hv_notMem
    have hq_eq : treePath hT v ((hT.parent r)^[k] (hT.parent r v)) = q :=
      (eq_treePath hT hq_path).symm
    rw [Function.iterate_succ_apply, hq_eq]
    constructor
    · rw [Walk.edges_cons, hedges, upEdges_succ]
    · intro w hw
      rw [Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact ⟨Nat.sub_le _ _, le_rfl⟩
      · have h1 := hsupp w hw
        omega

/-- Edge characterization for an ancestor-descendant tree path: `T(v, a)` has edges
`upEdges (hT.parent r) (depth v - depth a) v`. -/
theorem treePath_edges_of_isAncestor {T : SimpleGraph V} (hT : T.IsTree) (r : V) {a v : V}
    (ha : IsAncestor hT r a v) :
    (treePath hT v a).edges = upEdges (hT.parent r) (treeDepth hT r v - treeDepth hT r a) v := by
  have hiter := iter_parent_eq_of_isAncestor hT r ha
  rw [← treePath_edges_congr hT hiter]
  exact (treePath_iter_parent_edges hT r (treeDepth hT r v - treeDepth hT r a) v (Nat.sub_le _ _)).1

end DepthAndAncestors

section LowestCommonAncestor

variable {V : Type*} [DecidableEq V]

/-- Lockstep upward scan finding the lowest common ancestor of two equal-depth vertices. -/
def lcaAux (par : V → V) : ℕ → V → V → V
  | 0, x, _ => x
  | k + 1, x, y => if x = y then x else lcaAux par k (par x) (par y)

/-- Lowest common ancestor `LCA_r(x, y)` of `x` and `y` in `T` rooted at `r` (`main.tex:177`). -/
noncomputable def lca {T : SimpleGraph V} (hT : T.IsTree) (r x y : V) : V :=
  let dx := treeDepth hT r x
  let dy := treeDepth hT r y
  if dy ≤ dx then
    lcaAux (hT.parent r) dy ((hT.parent r)^[dx - dy] x) y
  else
    lcaAux (hT.parent r) dx x ((hT.parent r)^[dy - dx] y)

private theorem lcaAux_spec {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    ∀ d : ℕ, ∀ x y : V, treeDepth hT r x = d → treeDepth hT r y = d →
      let z := lcaAux (hT.parent r) d x y
      IsAncestor hT r z x ∧ IsAncestor hT r z y ∧
        ∀ a : V, IsAncestor hT r a x → IsAncestor hT r a y → IsAncestor hT r a z := by
  intro d
  induction d with
  | zero =>
    intro x y hx hy
    have hxr : x = r := (treeDepth_eq_zero_iff hT r x).mp hx
    have hyr : y = r := (treeDepth_eq_zero_iff hT r y).mp hy
    rw [hxr, hyr]
    exact ⟨isAncestor_refl hT r r, isAncestor_refl hT r r, fun a ha _ ↦ ha⟩
  | succ d ih =>
    intro x y hx hy
    simp only [lcaAux]
    split_ifs with hxy
    · rw [hxy]
      exact ⟨isAncestor_refl hT r y, isAncestor_refl hT r y, fun _ ha _ ↦ ha⟩
    · have hxr : x ≠ r := fun h ↦ by subst h; simp at hx
      have hyr : y ≠ r := fun h ↦ by subst h; simp at hy
      have hdxp : treeDepth hT r (hT.parent r x) = d := by
        have := treeDepth_parent hT r hxr; omega
      have hdyp : treeDepth hT r (hT.parent r y) = d := by
        have := treeDepth_parent hT r hyr; omega
      obtain ⟨hzx, hzy, hmax⟩ := ih (hT.parent r x) (hT.parent r y) hdxp hdyp
      refine ⟨isAncestor_trans hT r hzx (parent_isAncestor hT r x),
        isAncestor_trans hT r hzy (parent_isAncestor hT r y), fun a hax hay ↦ ?_⟩
      have hax_ne : a ≠ x := by
        intro h
        subst h
        have hiter := iter_parent_eq_of_isAncestor hT r hay
        rw [hx, hy, Nat.sub_self] at hiter
        exact hxy hiter.symm
      have hda_lt_x : treeDepth hT r a < d + 1 := by
        have hle := depth_le_of_isAncestor hT r hax
        by_contra hge
        have heq : treeDepth hT r a = treeDepth hT r x := by omega
        have hiter := iter_parent_eq_of_isAncestor hT r hax
        rw [heq, Nat.sub_self] at hiter
        exact hax_ne hiter.symm
      have haxp : IsAncestor hT r a (hT.parent r x) :=
        isAncestor_of_isAncestor_of_depth_le hT r hax (parent_isAncestor hT r x) (by omega)
      have hayp : IsAncestor hT r a (hT.parent r y) :=
        isAncestor_of_isAncestor_of_depth_le hT r hay (parent_isAncestor hT r y) (by omega)
      exact hmax a haxp hayp

/-- `LCA_r(x, y)` is an ancestor of `x`. -/
theorem lca_isAncestor_left {T : SimpleGraph V} (hT : T.IsTree) (r x y : V) :
    IsAncestor hT r (lca hT r x y) x := by
  unfold lca
  dsimp only
  split_ifs with hle
  · have hdx' : treeDepth hT r ((hT.parent r)^[treeDepth hT r x - treeDepth hT r y] x) =
        treeDepth hT r y := by
      rw [treeDepth_iter_parent]; omega
    have h1 := (lcaAux_spec hT r (treeDepth hT r y) _ y hdx' rfl).1
    exact isAncestor_trans hT r h1
      ((isAncestor_iff_exists_iter hT r _ x).mpr ⟨_, rfl⟩)
  · have hdy' : treeDepth hT r ((hT.parent r)^[treeDepth hT r y - treeDepth hT r x] y) =
        treeDepth hT r x := by
      rw [treeDepth_iter_parent]; omega
    exact (lcaAux_spec hT r (treeDepth hT r x) x _ rfl hdy').1

/-- `LCA_r(x, y)` is an ancestor of `y`. -/
theorem lca_isAncestor_right {T : SimpleGraph V} (hT : T.IsTree) (r x y : V) :
    IsAncestor hT r (lca hT r x y) y := by
  unfold lca
  dsimp only
  split_ifs with hle
  · have hdx' : treeDepth hT r ((hT.parent r)^[treeDepth hT r x - treeDepth hT r y] x) =
        treeDepth hT r y := by
      rw [treeDepth_iter_parent]; omega
    exact (lcaAux_spec hT r (treeDepth hT r y) _ y hdx' rfl).2.1
  · have hdy' : treeDepth hT r ((hT.parent r)^[treeDepth hT r y - treeDepth hT r x] y) =
        treeDepth hT r x := by
      rw [treeDepth_iter_parent]; omega
    have h2 := (lcaAux_spec hT r (treeDepth hT r x) x _ rfl hdy').2.1
    exact isAncestor_trans hT r h2
      ((isAncestor_iff_exists_iter hT r _ y).mpr ⟨_, rfl⟩)

/-- Universal property of the lowest common ancestor: `a` is an ancestor of `LCA_r(x, y)` iff
`a` is a common ancestor of `x` and `y` (`main.tex:177`). -/
theorem isAncestor_lca_iff {T : SimpleGraph V} (hT : T.IsTree) (r a x y : V) :
    IsAncestor hT r a (lca hT r x y) ↔ IsAncestor hT r a x ∧ IsAncestor hT r a y := by
  constructor
  · intro ha
    exact ⟨isAncestor_trans hT r ha (lca_isAncestor_left hT r x y),
      isAncestor_trans hT r ha (lca_isAncestor_right hT r x y)⟩
  · rintro ⟨hax, hay⟩
    unfold lca
    dsimp only
    split_ifs with hle
    · have hdx' : treeDepth hT r ((hT.parent r)^[treeDepth hT r x - treeDepth hT r y] x) =
          treeDepth hT r y := by
        rw [treeDepth_iter_parent]; omega
      have hda := depth_le_of_isAncestor hT r hay
      have hax' : IsAncestor hT r a ((hT.parent r)^[treeDepth hT r x - treeDepth hT r y] x) :=
        isAncestor_of_isAncestor_of_depth_le hT r hax
          ((isAncestor_iff_exists_iter hT r _ x).mpr ⟨_, rfl⟩) (by omega)
      exact (lcaAux_spec hT r (treeDepth hT r y) _ y hdx' rfl).2.2 a hax' hay
    · have hdy' : treeDepth hT r ((hT.parent r)^[treeDepth hT r y - treeDepth hT r x] y) =
          treeDepth hT r x := by
        rw [treeDepth_iter_parent]; omega
      have hda := depth_le_of_isAncestor hT r hax
      have hay' : IsAncestor hT r a ((hT.parent r)^[treeDepth hT r y - treeDepth hT r x] y) :=
        isAncestor_of_isAncestor_of_depth_le hT r hay
          ((isAncestor_iff_exists_iter hT r _ y).mpr ⟨_, rfl⟩) (by omega)
      exact (lcaAux_spec hT r (treeDepth hT r x) x _ rfl hdy').2.2 a hax hay'

theorem lca_comm {T : SimpleGraph V} (hT : T.IsTree) (r x y : V) :
    lca hT r x y = lca hT r y x :=
  isAncestor_antisymm hT r
    ((isAncestor_lca_iff hT r _ y x).mpr
      ⟨lca_isAncestor_right hT r x y, lca_isAncestor_left hT r x y⟩)
    ((isAncestor_lca_iff hT r _ x y).mpr
      ⟨lca_isAncestor_right hT r y x, lca_isAncestor_left hT r y x⟩)

theorem lca_eq_right_iff {T : SimpleGraph V} (hT : T.IsTree) (r x y : V) :
    lca hT r x y = y ↔ IsAncestor hT r y x := by
  constructor
  · intro h
    rw [← h]
    exact lca_isAncestor_left hT r x y
  · intro hyx
    exact isAncestor_antisymm hT r (lca_isAncestor_right hT r x y)
      ((isAncestor_lca_iff hT r y x y).mpr ⟨hyx, isAncestor_refl hT r y⟩)

theorem lca_eq_left_iff {T : SimpleGraph V} (hT : T.IsTree) (r x y : V) :
    lca hT r x y = x ↔ IsAncestor hT r x y := by
  rw [lca_comm, lca_eq_right_iff]

omit [DecidableEq V] in
private theorem walk_start_notMem_support_tail {T : SimpleGraph V} {u v : V}
    {p : T.Walk u v} (hp : p.IsPath) :
    u ∉ p.support.tail := by
  have hnd : p.support.Nodup := hp.support_nodup
  cases p with
  | nil => simp
  | cons _ _ =>
    rw [Walk.support_cons, List.tail_cons]
    rw [Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1

omit [DecidableEq V] in
private theorem treePath_append_pathTo_of_isAncestor {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) {z u : V} (hzu : IsAncestor hT r z u) :
    (treePath hT u z).append (hT.pathTo r z) = hT.pathTo r u := by
  have hiter := iter_parent_eq_of_isAncestor hT r hzu
  have hdz_le := depth_le_of_isAncestor hT r hzu
  apply hT.eq_pathTo r
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  refine ⟨(treePath_isPath hT u z).support_nodup, (hT.isPath_pathTo r z).support_nodup.tail,
    fun a ha b hb hab ↦ ?_⟩
  subst hab
  have ha' : a ∈ (treePath hT u ((hT.parent r)^[treeDepth hT r u - treeDepth hT r z] u)).support :=
    (treePath_support_congr hT hiter).symm ▸ ha
  have h1 := (treePath_iter_parent_edges hT r (treeDepth hT r u - treeDepth hT r z) u
    (Nat.sub_le _ _)).2 a ha'
  have hba : IsAncestor hT r a z := List.mem_of_mem_tail hb
  have h2 := depth_le_of_isAncestor hT r hba
  have haz : a = z := by
    have hda : treeDepth hT r a = treeDepth hT r z := by omega
    have hiter_a := iter_parent_eq_of_isAncestor hT r hba
    rw [hda, Nat.sub_self] at hiter_a
    exact hiter_a.symm
  subst haz
  exact walk_start_notMem_support_tail (hT.isPath_pathTo r a) hb

/-- **LCA path decomposition** (`main.tex:252`): for any `u, v` with `z = LCA_r(u, v)`,
`T(u, v)` is the edge-disjoint concatenation of `T(u, z)` and `T(z, v)`. -/
theorem treePath_eq_append_lca {T : SimpleGraph V} (hT : T.IsTree) (r u v : V) :
    treePath hT u v =
      (treePath hT u (lca hT r u v)).append (treePath hT (lca hT r u v) v) := by
  set z := lca hT r u v
  have hzu : IsAncestor hT r z u := lca_isAncestor_left hT r u v
  have hzv : IsAncestor hT r z v := lca_isAncestor_right hT r u v
  have hpath : ((treePath hT u z).append (treePath hT z v)).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨(treePath_isPath hT u z).support_nodup, (treePath_isPath hT z v).support_nodup.tail,
      fun w hwu b hwv hwb ↦ ?_⟩
    subst hwb
    have hwu_anc : IsAncestor hT r w u := by
      unfold IsAncestor
      rw [← treePath_append_pathTo_of_isAncestor hT r hzu, Walk.support_append]
      exact List.mem_append_left _ hwu
    have hwv_anc : IsAncestor hT r w v := by
      have hwv' : w ∈ (treePath hT v z).support := by
        rw [← treePath_reverse hT z v, Walk.support_reverse, List.mem_reverse]
        exact List.mem_of_mem_tail hwv
      unfold IsAncestor
      rw [← treePath_append_pathTo_of_isAncestor hT r hzv, Walk.support_append]
      exact List.mem_append_left _ hwv'
    have hiter := iter_parent_eq_of_isAncestor hT r hzu
    have hdz_le := depth_le_of_isAncestor hT r hzu
    have hwu' :
        w ∈ (treePath hT u ((hT.parent r)^[treeDepth hT r u - treeDepth hT r z] u)).support :=
      (treePath_support_congr hT hiter).symm ▸ hwu
    have h1 := (treePath_iter_parent_edges hT r (treeDepth hT r u - treeDepth hT r z) u
      (Nat.sub_le _ _)).2 w hwu'
    have hwz : IsAncestor hT r w z := (isAncestor_lca_iff hT r w u v).mpr ⟨hwu_anc, hwv_anc⟩
    have h2 := depth_le_of_isAncestor hT r hwz
    have hw_eq_z : w = z := by
      have hdw : treeDepth hT r w = treeDepth hT r z := by omega
      have hiter_w := iter_parent_eq_of_isAncestor hT r hwz
      rw [hdw, Nat.sub_self] at hiter_w
      exact hiter_w.symm
    subst hw_eq_z
    exact walk_start_notMem_support_tail (treePath_isPath hT z v) hwv
  exact (eq_treePath hT hpath).symm

/-- Edge-membership decomposition at the LCA (`main.tex:252`):
`e ∈ T(u, v)` iff `e ∈ T(u, LCA(u, v))` or `e ∈ T(v, LCA(u, v))`. -/
theorem mem_treePath_edges_iff_lca_union {T : SimpleGraph V} (hT : T.IsTree) (r u v : V)
    (e : Sym2 V) :
    e ∈ (treePath hT u v).edges ↔
      e ∈ (treePath hT u (lca hT r u v)).edges ∨ e ∈ (treePath hT v (lca hT r u v)).edges := by
  rw [treePath_eq_append_lca hT r u v, Walk.edges_append, List.mem_append]
  rw [← treePath_reverse hT (lca hT r u v) v, Walk.edges_reverse, List.mem_reverse]

end LowestCommonAncestor

section EdgeOnPathViaLCA

variable {V : Type*}

/-- If `T.Adj x y` and `d_T(y) = d_T(x) + 1`, then `y ≠ r` and `x` is the parent of `y`. -/
theorem parent_eq_of_adj_depth {T : SimpleGraph V} (hT : T.IsTree) (r : V) {x y : V}
    (hxy : T.Adj x y) (hd : treeDepth hT r y = treeDepth hT r x + 1) :
    y ≠ r ∧ hT.parent r y = x := by
  have hyr : y ≠ r := fun h ↦ by subst h; simp at hd
  rcases (hT.adj_iff_parent r).mp hxy with ⟨hxr, hpx⟩ | ⟨_, hpy⟩
  · have := treeDepth_parent hT r hxr
    rw [hpx] at this
    omega
  · exact ⟨hyr, hpy⟩

/-- Subsection 2.2 (`main.tex:182-183`): for `T.Adj x y` with `d_T(y) = d_T(x) + 1`, the subtree
component `T_y = edgeSide T y x` consists precisely of the descendants of `y` in `(T, r)`. -/
theorem mem_edgeSide_iff_isAncestor [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    {x y : V} (hxy : T.Adj x y) (hd : treeDepth hT r y = treeDepth hT r x + 1) (z : V) :
    z ∈ T.edgeSide y x ↔ IsAncestor hT r y z := by
  classical
  obtain ⟨hyr, hpy⟩ := parent_eq_of_adj_depth hT r hxy hd
  have hS_eq : T.edgeSide y x = Finset.univ.filter (fun w ↦ IsAncestor hT r y w) := by
    apply SimpleGraph.edgeSide_eq_of_forall_adj hT hxy.symm
    · simp [isAncestor_refl]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro hyx
      have := depth_le_of_isAncestor hT r hyx
      omega
    · intro a b hab hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases (hT.adj_iff_parent r).mp hab with ⟨har, hpa⟩ | ⟨hbr, hpb⟩
      · have ha_ne_y : a ≠ y := fun h ↦ by
          subst h; exact hne (by rw [← hpa, hpy])
        constructor
        · intro hya
          have hd_lt : treeDepth hT r y ≤ treeDepth hT r b := by
            have hle := depth_le_of_isAncestor hT r hya
            have hdp := treeDepth_parent hT r har
            rw [hpa] at hdp
            by_contra hgt
            have heq : treeDepth hT r y = treeDepth hT r a := by omega
            have hiter := iter_parent_eq_of_isAncestor hT r hya
            rw [heq, Nat.sub_self] at hiter
            exact ha_ne_y hiter
          exact isAncestor_of_isAncestor_of_depth_le hT r hya
            (hpa ▸ parent_isAncestor hT r a) hd_lt
        · intro hyb
          exact isAncestor_trans hT r hyb (hpa ▸ parent_isAncestor hT r a)
      · have hb_ne_y : b ≠ y := fun h ↦ by
          subst h; exact hne (by rw [← hpb, hpy, Sym2.eq_swap])
        constructor
        · intro hya
          exact isAncestor_trans hT r hya (hpb ▸ parent_isAncestor hT r b)
        · intro hyb
          have hd_lt : treeDepth hT r y ≤ treeDepth hT r a := by
            have hle := depth_le_of_isAncestor hT r hyb
            have hdp := treeDepth_parent hT r hbr
            rw [hpb] at hdp
            by_contra hgt
            have heq : treeDepth hT r y = treeDepth hT r b := by omega
            have hiter := iter_parent_eq_of_isAncestor hT r hyb
            rw [heq, Nat.sub_self] at hiter
            exact hb_ne_y hiter
          exact isAncestor_of_isAncestor_of_depth_le hT r hyb
            (hpb ▸ parent_isAncestor hT r b) hd_lt
  rw [hS_eq]
  simp

/-- Subsection 2.2 (`main.tex:183`): `z ∈ T_y ↔ LCA(z, y) = y`. -/
theorem mem_edgeSide_iff_lca [Fintype V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) {x y : V} (hxy : T.Adj x y) (hd : treeDepth hT r y = treeDepth hT r x + 1) (z : V) :
    z ∈ T.edgeSide y x ↔ lca hT r z y = y := by
  rw [mem_edgeSide_iff_isAncestor hT r hxy hd, lca_eq_right_iff]

/-- Subsection 2.2 (`main.tex:182`): `r ∈ T_x` when `d_T(y) = d_T(x) + 1`. -/
theorem root_mem_edgeSide_parent [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    {x y : V} (hxy : T.Adj x y) (hd : treeDepth hT r y = treeDepth hT r x + 1) :
    r ∈ T.edgeSide x y := by
  have hnot : r ∉ T.edgeSide y x := by
    rw [mem_edgeSide_iff_isAncestor hT r hxy hd]
    intro hyr
    have := depth_le_of_isAncestor hT r hyr
    simp at this
    omega
  exact (SimpleGraph.mem_edgeSide_swap hT hxy.symm r).mpr hnot

/-- **Subsection 2.2 edge-on-path criterion** (`main.tex:183`): for any tree edge `s(x, y)` with
`d_T(y) = d_T(x) + 1`, `s(x, y) ∈ T(s, t)` iff exactly one of `s, t` satisfies `LCA(z, y) = y`. -/
theorem mem_treePath_edges_iff_lca [Finite V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) {x y : V} (hxy : T.Adj x y) (hd : treeDepth hT r y = treeDepth hT r x + 1)
    (s t : V) :
    s(x, y) ∈ (treePath hT s t).edges ↔ (lca hT r s y = y ↔ lca hT r t y ≠ y) := by
  have := Fintype.ofFinite V
  rw [Sym2.eq_swap, mem_treePath_edges_iff_edgeSide hT hxy.symm,
    mem_edgeSide_iff_lca hT r hxy hd, mem_edgeSide_iff_lca hT r hxy hd]

/-- Computable `O(1)` edge-on-path test (`main.tex:181-183`): given LCA oracle `lcaFn` and vertex
depths `dep`, checks whether tree edge `s(u, v)` lies on `T(s, t)` using 2 LCA calls and 1 depth
comparison. -/
def edgeOnPathViaLCA [DecidableEq V] (lcaFn : V → V → V) (dep : V → ℕ) (s t u v : V) : Bool :=
  let child := if dep u < dep v then v else u
  (lcaFn s child == child) != (lcaFn t child == child)

/-- Correctness of `edgeOnPathViaLCA` for every tree edge `s(u, v) ∈ E_T`. -/
theorem edgeOnPathViaLCA_eq_true_iff [Finite V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) {u v : V} (huv : T.Adj u v) (s t : V) :
    edgeOnPathViaLCA (lca hT r) (treeDepth hT r) s t u v = true ↔
      s(u, v) ∈ (treePath hT s t).edges := by
  unfold edgeOnPathViaLCA
  rcases (hT.adj_iff_parent r).mp huv with ⟨hur, hpu⟩ | ⟨hvr, hpv⟩
  · have hdu : treeDepth hT r u = treeDepth hT r v + 1 := by
      have := treeDepth_parent hT r hur; rw [hpu] at this; omega
    have hlt : ¬treeDepth hT r u < treeDepth hT r v := by omega
    simp only [hlt, ↓reduceIte, bne_iff_ne, ne_eq]
    rw [Sym2.eq_swap, mem_treePath_edges_iff_lca hT r huv.symm hdu s t]
    by_cases hs : lca hT r s u = u <;> by_cases ht : lca hT r t u = u <;> simp [hs, ht]
  · have hdv : treeDepth hT r v = treeDepth hT r u + 1 := by
      have := treeDepth_parent hT r hvr; rw [hpv] at this; omega
    have hlt : treeDepth hT r u < treeDepth hT r v := by omega
    simp only [hlt, ↓reduceIte, bne_iff_ne, ne_eq]
    rw [mem_treePath_edges_iff_lca hT r huv hdv s t]
    by_cases hs : lca hT r s v = v <;> by_cases ht : lca hT r t v = v <;> simp [hs, ht]

/-- Symmetric `Sym2 V` wrapper for `edgeOnPathViaLCA`: checks in `O(1)` time (2 LCA queries)
whether a tree edge `e ∈ E_T` lies on `T(s, t)` (`main.tex:181-183`). -/
def sym2EdgeOnPathViaLCA [DecidableEq V] (lcaFn : V → V → V) (dep : V → ℕ) (s t : V) :
    Sym2 V → Bool :=
  Sym2.lift ⟨fun u v ↦
    if dep u < dep v then (lcaFn s v == v) != (lcaFn t v == v)
    else if dep v < dep u then (lcaFn s u == u) != (lcaFn t u == u)
    else false,
    fun u v ↦ by
      by_cases h1 : dep u < dep v
      · have h2 : ¬dep v < dep u := by omega
        simp [h1, h2]
      · by_cases h2 : dep v < dep u
        · simp [h1, h2]
        · simp [h1, h2]⟩

/-- Correctness of `sym2EdgeOnPathViaLCA` on every tree edge `e ∈ E_T`. -/
theorem sym2EdgeOnPathViaLCA_eq_true_iff [Finite V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (s t : V) {e : Sym2 V} (heT : e ∈ T.edgeSet) :
    sym2EdgeOnPathViaLCA (lca hT r) (treeDepth hT r) s t e = true ↔
      e ∈ (treePath hT s t).edges := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : T.Adj u v := T.mem_edgeSet.mp heT
    rw [← edgeOnPathViaLCA_eq_true_iff hT r huv s t]
    unfold sym2EdgeOnPathViaLCA edgeOnPathViaLCA
    simp only [Sym2.lift_mk]
    rcases (hT.adj_iff_parent r).mp huv with ⟨hur, hpu⟩ | ⟨hvr, hpv⟩
    · have hdu : treeDepth hT r u = treeDepth hT r v + 1 := by
        have := treeDepth_parent hT r hur; rw [hpu] at this; omega
      have h1 : ¬treeDepth hT r u < treeDepth hT r v := by omega
      have h2 : treeDepth hT r v < treeDepth hT r u := by omega
      simp [h1, h2]
    · have hdv : treeDepth hT r v = treeDepth hT r u + 1 := by
        have := treeDepth_parent hT r hvr; rw [hpv] at this; omega
      have h1 : treeDepth hT r u < treeDepth hT r v := by omega
      simp [h1]

end EdgeOnPathViaLCA

section BinaryLiftingCore

variable {V : Type*}

/-- Pick the smaller-capacity optional edge (`none` acts as `+∞`). -/
noncomputable def pickMinEdge (c : Sym2 V → ℝ) :
    Option (Sym2 V) → Option (Sym2 V) → Option (Sym2 V)
  | none, b => b
  | some a, none => some a
  | some a, some b => if c a ≤ c b then some a else some b

theorem pickMinEdge_none_left (c : Sym2 V → ℝ) (b : Option (Sym2 V)) :
    pickMinEdge c none b = b := by
  unfold pickMinEdge; rfl

theorem pickMinEdge_none_right (c : Sym2 V → ℝ) (a : Option (Sym2 V)) :
    pickMinEdge c a none = a := by
  cases a <;> unfold pickMinEdge <;> rfl

/-- `IsOptMinEdge c es res` asserts that `res` is `none` if `es = []`, or `some e` for a
minimum-capacity edge `e ∈ es`. -/
def IsOptMinEdge (c : Sym2 V → ℝ) (es : List (Sym2 V)) : Option (Sym2 V) → Prop
  | none => es = []
  | some e => e ∈ es ∧ ∀ e' ∈ es, c e ≤ c e'

theorem isOptMinEdge_nil (c : Sym2 V → ℝ) : IsOptMinEdge c [] none := by
  unfold IsOptMinEdge; rfl

theorem isOptMinEdge_none_iff {c : Sym2 V → ℝ} {es : List (Sym2 V)} :
    IsOptMinEdge c es none ↔ es = [] := by
  unfold IsOptMinEdge; rfl

theorem isOptMinEdge_some_iff {c : Sym2 V → ℝ} {es : List (Sym2 V)} {e : Sym2 V} :
    IsOptMinEdge c es (some e) ↔ e ∈ es ∧ ∀ e' ∈ es, c e ≤ c e' := by
  unfold IsOptMinEdge; rfl

theorem isOptMinEdge_singleton (c : Sym2 V → ℝ) (e : Sym2 V) :
    IsOptMinEdge c [e] (some e) := by
  refine ⟨List.mem_singleton_self e, fun e' he' ↦ ?_⟩
  rw [List.mem_singleton.mp he']

theorem isOptMinEdge_congr {c : Sym2 V → ℝ} {es₁ es₂ : List (Sym2 V)}
    {r : Option (Sym2 V)} (heq : ∀ x, x ∈ es₁ ↔ x ∈ es₂) (h : IsOptMinEdge c es₁ r) :
    IsOptMinEdge c es₂ r := by
  cases r with
  | none =>
    have hnil : es₁ = [] := h
    exact List.eq_nil_iff_forall_not_mem.mpr fun x hx ↦ by
      have := (heq x).mpr hx; rw [hnil] at this; exact List.not_mem_nil this
  | some e =>
    exact ⟨(heq e).mp h.1, fun e' he' ↦ h.2 e' ((heq e').mpr he')⟩

theorem isOptMinEdge_pickMinEdge {c : Sym2 V → ℝ} {es₁ es₂ : List (Sym2 V)}
    {r₁ r₂ : Option (Sym2 V)} (h₁ : IsOptMinEdge c es₁ r₁) (h₂ : IsOptMinEdge c es₂ r₂) :
    IsOptMinEdge c (es₁ ++ es₂) (pickMinEdge c r₁ r₂) := by
  cases r₁ with
  | none =>
    rw [pickMinEdge_none_left]
    have h1 : es₁ = [] := h₁
    rw [h1, List.nil_append]
    exact h₂
  | some a =>
    cases r₂ with
    | none =>
      rw [pickMinEdge_none_right]
      have h2 : es₂ = [] := h₂
      rw [h2, List.append_nil]
      exact h₁
    | some b =>
      dsimp only [pickMinEdge]
      split_ifs with hle
      · refine ⟨List.mem_append_left _ h₁.1, fun e' he' ↦ ?_⟩
        rcases List.mem_append.mp he' with h | h
        · exact h₁.2 e' h
        · exact hle.trans (h₂.2 e' h)
      · refine ⟨List.mem_append_right _ h₂.1, fun e' he' ↦ ?_⟩
        rcases List.mem_append.mp he' with h | h
        · exact (le_of_not_ge hle).trans (h₁.2 e' h)
        · exact h₂.2 e' h

/-- Binary-lifting ancestor table `up[j][v] = par^[2^j] v` ([BF04], [KM24]). -/
def jumpUp (par : V → V) : ℕ → V → V
  | 0, v => par v
  | j + 1, v => jumpUp par j (jumpUp par j v)

theorem jumpUp_eq_iterate (par : V → V) (j : ℕ) (v : V) :
    jumpUp par j v = par^[2 ^ j] v := by
  induction j generalizing v with
  | zero => simp [jumpUp]
  | succ j ih =>
    rw [jumpUp, ih, ih, ← Function.iterate_add_apply, Nat.pow_succ, Nat.mul_two]

end BinaryLiftingCore

section BinaryLiftingJumpPointers

variable {V : Type*} [DecidableEq V]

/-- Binary-lifting path-minimum table `minEdge[j][v]`: minimum-capacity edge on the first
`min (2^j) (depth v)` parent steps from `v` ([KM24], `main.tex:177, 232`). -/
noncomputable def jumpMinEdge (par : V → V) (r : V) (c : Sym2 V → ℝ) :
    ℕ → V → Option (Sym2 V)
  | 0, v => if v = r then none else some s(v, par v)
  | j + 1, v =>
    pickMinEdge c (jumpMinEdge par r c j v) (jumpMinEdge par r c j (jumpUp par j v))

theorem jumpMinEdge_spec {T : SimpleGraph V} (hT : T.IsTree) (r : V) (c : Sym2 V → ℝ) :
    ∀ j : ℕ, ∀ v : V,
      IsOptMinEdge c (upEdges (hT.parent r) (min (2 ^ j) (treeDepth hT r v)) v)
        (jumpMinEdge (hT.parent r) r c j v) := by
  intro j
  induction j with
  | zero =>
    intro v
    unfold jumpMinEdge
    split_ifs with hvr
    · subst hvr; simp [IsOptMinEdge]
    · have hpos : 0 < treeDepth hT r v := by
        by_contra h0
        exact hvr ((treeDepth_eq_zero_iff hT r v).mp (by omega))
      have hmin : min (2 ^ 0) (treeDepth hT r v) = 1 := by omega
      rw [hmin]
      exact isOptMinEdge_singleton c _
  | succ j ih =>
    intro v
    rw [jumpMinEdge, jumpUp_eq_iterate]
    set k₁ := min (2 ^ j) (treeDepth hT r v)
    set k₂ := min (2 ^ j) (treeDepth hT r ((hT.parent r)^[2 ^ j] v))
    have hsum : min (2 ^ (j + 1)) (treeDepth hT r v) = k₁ + k₂ := by
      simp only [k₁, k₂, treeDepth_iter_parent, Nat.pow_succ]
      omega
    have hcombine : IsOptMinEdge c
        (upEdges (hT.parent r) k₁ v ++ upEdges (hT.parent r) k₂ ((hT.parent r)^[2 ^ j] v))
        (pickMinEdge c (jumpMinEdge (hT.parent r) r c j v)
          (jumpMinEdge (hT.parent r) r c j ((hT.parent r)^[2 ^ j] v))) :=
      isOptMinEdge_pickMinEdge (ih v) (ih ((hT.parent r)^[2 ^ j] v))
    by_cases hle : 2 ^ j ≤ treeDepth hT r v
    · have hk₁ : k₁ = 2 ^ j := Nat.min_eq_left hle
      rw [hsum, upEdges_add, hk₁]
      rwa [hk₁] at hcombine
    · have hk₂ : k₂ = 0 := by
        simp only [k₂, treeDepth_iter_parent]
        omega
      have hk₁ : k₁ = treeDepth hT r v := Nat.min_eq_right (by omega)
      have htot : min (2 ^ (j + 1)) (treeDepth hT r v) = k₁ := by omega
      rw [htot]
      have hnil : upEdges (hT.parent r) k₂ ((hT.parent r)^[2 ^ j] v) = [] := by simp [hk₂]
      rw [hnil, List.append_nil] at hcombine
      exact hcombine

/-- Lift `v` upward by `rem` steps using bits `j, j-1, ..., 0`, accumulating the minimum edge. -/
noncomputable def liftByBits (par : V → V) (r : V) (c : Sym2 V → ℝ) :
    ℕ → ℕ → V → Option (Sym2 V) → V × Option (Sym2 V)
  | 0, rem, v, acc =>
    if 1 ≤ rem then (par v, pickMinEdge c acc (jumpMinEdge par r c 0 v))
    else (v, acc)
  | j + 1, rem, v, acc =>
    if 2 ^ (j + 1) ≤ rem then
      liftByBits par r c j (rem - 2 ^ (j + 1)) (jumpUp par (j + 1) v)
        (pickMinEdge c acc (jumpMinEdge par r c (j + 1) v))
    else
      liftByBits par r c j rem v acc

/-- Step counter for `liftByBits`: always exactly `j + 1` bit checks. -/
def liftByBitsSteps (j : ℕ) : ℕ :=
  j + 1

private theorem liftByBits_spec {T : SimpleGraph V} (hT : T.IsTree) (r : V) (c : Sym2 V → ℝ) :
    ∀ j rem : ℕ, ∀ v : V, ∀ es : List (Sym2 V), ∀ acc : Option (Sym2 V),
      rem < 2 ^ (j + 1) → rem ≤ treeDepth hT r v → IsOptMinEdge c es acc →
      let res := liftByBits (hT.parent r) r c j rem v acc
      res.1 = (hT.parent r)^[rem] v ∧
        IsOptMinEdge c (es ++ upEdges (hT.parent r) rem v) res.2 := by
  intro j
  induction j with
  | zero =>
    intro rem v es acc hlt hdep hacc
    unfold liftByBits
    split_ifs with h1
    · have hrem : rem = 1 := by omega
      subst hrem
      refine ⟨rfl, ?_⟩
      have hmin : min (2 ^ 0) (treeDepth hT r v) = 1 := by omega
      have hj := jumpMinEdge_spec hT r c 0 v
      rw [hmin] at hj
      exact isOptMinEdge_pickMinEdge hacc hj
    · have hrem : rem = 0 := by omega
      subst hrem
      simpa using hacc
  | succ j ih =>
    intro rem v es acc hlt hdep hacc
    unfold liftByBits
    split_ifs with hle
    · rw [jumpUp_eq_iterate]
      have hrem' : rem - 2 ^ (j + 1) < 2 ^ (j + 1) := by
        rw [Nat.pow_succ] at hlt; omega
      have hdep' : rem - 2 ^ (j + 1) ≤ treeDepth hT r ((hT.parent r)^[2 ^ (j + 1)] v) := by
        rw [treeDepth_iter_parent]; omega
      have hmin : min (2 ^ (j + 1)) (treeDepth hT r v) = 2 ^ (j + 1) :=
        Nat.min_eq_left (hle.trans hdep)
      have hj := jumpMinEdge_spec hT r c (j + 1) v
      rw [hmin] at hj
      have hacc' := isOptMinEdge_pickMinEdge hacc hj
      obtain ⟨hv', he'⟩ := ih (rem - 2 ^ (j + 1)) ((hT.parent r)^[2 ^ (j + 1)] v)
        (es ++ upEdges (hT.parent r) (2 ^ (j + 1)) v)
        (pickMinEdge c acc (jumpMinEdge (hT.parent r) r c (j + 1) v)) hrem' hdep' hacc'
      refine ⟨?_, ?_⟩
      · rw [hv', ← Function.iterate_add_apply]
        have : rem - 2 ^ (j + 1) + 2 ^ (j + 1) = rem := Nat.sub_add_cancel hle
        rw [this]
      · rw [List.append_assoc, ← upEdges_add] at he'
        have : 2 ^ (j + 1) + (rem - 2 ^ (j + 1)) = rem := Nat.add_sub_cancel' hle
        rwa [this] at he'
    · exact ih rem v es acc (by omega) hdep hacc

/-- Lockstep binary-lifting loop lifting two equal-depth distinct vertices up to the children
just below their LCA, accumulating the minimum edge along both upward segments. -/
noncomputable def lcaJumpLoop (par : V → V) (r : V) (c : Sym2 V → ℝ) :
    ℕ → V → V → Option (Sym2 V) → V × V × Option (Sym2 V)
  | 0, u, v, acc =>
    if jumpUp par 0 u ≠ jumpUp par 0 v then
      (jumpUp par 0 u, jumpUp par 0 v,
        pickMinEdge c (pickMinEdge c acc (jumpMinEdge par r c 0 u)) (jumpMinEdge par r c 0 v))
    else (u, v, acc)
  | j + 1, u, v, acc =>
    if jumpUp par (j + 1) u ≠ jumpUp par (j + 1) v then
      lcaJumpLoop par r c j (jumpUp par (j + 1) u) (jumpUp par (j + 1) v)
        (pickMinEdge c (pickMinEdge c acc (jumpMinEdge par r c (j + 1) u))
          (jumpMinEdge par r c (j + 1) v))
    else
      lcaJumpLoop par r c j u v acc

private theorem iter_eq_iff_ge_lca_dist {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    {u v : V} (hd : treeDepth hT r u = treeDepth hT r v) (k : ℕ) :
    (hT.parent r)^[k] u = (hT.parent r)^[k] v ↔
      treeDepth hT r u - treeDepth hT r (lca hT r u v) ≤ k := by
  set z := lca hT r u v
  have hzu := lca_isAncestor_left hT r u v
  have hzv := lca_isAncestor_right hT r u v
  have hdz_le : treeDepth hT r z ≤ treeDepth hT r u := depth_le_of_isAncestor hT r hzu
  constructor
  · intro heq
    have hanc_u : IsAncestor hT r ((hT.parent r)^[k] u) u :=
      (isAncestor_iff_exists_iter hT r _ u).mpr ⟨k, rfl⟩
    have hanc_v : IsAncestor hT r ((hT.parent r)^[k] u) v :=
      (isAncestor_iff_exists_iter hT r _ v).mpr ⟨k, heq.symm⟩
    have hanc_z : IsAncestor hT r ((hT.parent r)^[k] u) z :=
      (isAncestor_lca_iff hT r _ u v).mpr ⟨hanc_u, hanc_v⟩
    have hdep := depth_le_of_isAncestor hT r hanc_z
    rw [treeDepth_iter_parent] at hdep
    omega
  · intro hk
    have h1 := iter_parent_eq_of_isAncestor hT r hzu
    have h2 := iter_parent_eq_of_isAncestor hT r hzv
    rw [← hd] at h2
    have hsplit : k = (k - (treeDepth hT r u - treeDepth hT r z)) +
        (treeDepth hT r u - treeDepth hT r z) := by omega
    rw [hsplit, Function.iterate_add_apply, Function.iterate_add_apply, h1, h2]

private theorem lcaJumpLoop_spec {T : SimpleGraph V} (hT : T.IsTree) (r : V) (c : Sym2 V → ℝ) :
    ∀ j : ℕ, ∀ u v : V, ∀ es : List (Sym2 V), ∀ acc : Option (Sym2 V),
      treeDepth hT r u = treeDepth hT r v → u ≠ v →
      treeDepth hT r u - treeDepth hT r (lca hT r u v) ≤ 2 ^ (j + 1) →
      IsOptMinEdge c es acc →
      let res := lcaJumpLoop (hT.parent r) r c j u v acc
      let rem := treeDepth hT r u - treeDepth hT r (lca hT r u v) - 1
      res.1 = (hT.parent r)^[rem] u ∧ res.2.1 = (hT.parent r)^[rem] v ∧
        IsOptMinEdge c (es ++ upEdges (hT.parent r) rem u ++ upEdges (hT.parent r) rem v)
          res.2.2 := by
  intro j
  induction j with
  | zero =>
    intro u v es acc hd hne hbound hacc
    set dist := treeDepth hT r u - treeDepth hT r (lca hT r u v)
    have hdist_pos : 1 ≤ dist := by
      by_contra h0
      exact hne ((iter_eq_iff_ge_lca_dist hT r hd 0).mpr (by omega))
    have hdist_le : dist ≤ 2 := by simpa using hbound
    unfold lcaJumpLoop
    rw [jumpUp_eq_iterate, jumpUp_eq_iterate]
    split_ifs with hstep
    · have hge2 : 2 ≤ dist := by
        by_contra hlt
        exact hstep ((iter_eq_iff_ge_lca_dist hT r hd 1).mpr (by omega))
      have hrem1 : dist - 1 = 1 := by omega
      rw [hrem1]
      have hdu_ge : 1 ≤ treeDepth hT r u := by omega
      have hdv_ge : 1 ≤ treeDepth hT r v := by omega
      have hju := jumpMinEdge_spec hT r c 0 u
      have hjv := jumpMinEdge_spec hT r c 0 v
      rw [Nat.min_eq_left (by simpa using hdu_ge)] at hju
      rw [Nat.min_eq_left (by simpa using hdv_ge)] at hjv
      exact ⟨rfl, rfl, isOptMinEdge_pickMinEdge (isOptMinEdge_pickMinEdge hacc hju) hjv⟩
    · push Not at hstep
      have hdist1 : dist ≤ 1 := (iter_eq_iff_ge_lca_dist hT r hd 1).mp hstep
      have hrem0 : dist - 1 = 0 := by omega
      rw [hrem0]
      simpa using hacc
  | succ j ih =>
    intro u v es acc hd hne hbound hacc
    set dist := treeDepth hT r u - treeDepth hT r (lca hT r u v)
    have hdist_pos : 1 ≤ dist := by
      by_contra h0
      exact hne ((iter_eq_iff_ge_lca_dist hT r hd 0).mpr (by omega))
    unfold lcaJumpLoop
    rw [jumpUp_eq_iterate, jumpUp_eq_iterate]
    split_ifs with hstep
    · have hgt : 2 ^ (j + 1) < dist := by
        by_contra hle
        exact hstep ((iter_eq_iff_ge_lca_dist hT r hd (2 ^ (j + 1))).mpr (by omega))
      set u' := (hT.parent r)^[2 ^ (j + 1)] u
      set v' := (hT.parent r)^[2 ^ (j + 1)] v
      have hd' : treeDepth hT r u' = treeDepth hT r v' := by
        simp only [u', v', treeDepth_iter_parent, hd]
      have hlca' : lca hT r u' v' = lca hT r u v := by
        apply isAncestor_antisymm hT r
        · refine (isAncestor_lca_iff hT r _ u v).mpr ⟨?_, ?_⟩
          · exact isAncestor_trans hT r (lca_isAncestor_left hT r u' v')
              ((isAncestor_iff_exists_iter hT r _ u).mpr ⟨_, rfl⟩)
          · exact isAncestor_trans hT r (lca_isAncestor_right hT r u' v')
              ((isAncestor_iff_exists_iter hT r _ v).mpr ⟨_, rfl⟩)
        · refine (isAncestor_lca_iff hT r _ u' v').mpr ⟨?_, ?_⟩
          · exact isAncestor_of_isAncestor_of_depth_le hT r (lca_isAncestor_left hT r u v)
              ((isAncestor_iff_exists_iter hT r _ u).mpr ⟨_, rfl⟩)
              (by simp only [u', treeDepth_iter_parent]; omega)
          · exact isAncestor_of_isAncestor_of_depth_le hT r (lca_isAncestor_right hT r u v)
              ((isAncestor_iff_exists_iter hT r _ v).mpr ⟨_, rfl⟩)
              (by simp only [v', treeDepth_iter_parent, ← hd]; omega)
      have hdist' : treeDepth hT r u' - treeDepth hT r (lca hT r u' v') = dist - 2 ^ (j + 1) := by
        rw [hlca']; simp only [u', treeDepth_iter_parent]; omega
      have hbound' : treeDepth hT r u' - treeDepth hT r (lca hT r u' v') ≤ 2 ^ (j + 1) := by
        rw [hdist']; rw [Nat.pow_succ] at hbound; omega
      have hdu_ge : 2 ^ (j + 1) ≤ treeDepth hT r u := by omega
      have hdv_ge : 2 ^ (j + 1) ≤ treeDepth hT r v := by omega
      have hju := jumpMinEdge_spec hT r c (j + 1) u
      have hjv := jumpMinEdge_spec hT r c (j + 1) v
      rw [Nat.min_eq_left hdu_ge] at hju
      rw [Nat.min_eq_left hdv_ge] at hjv
      have hacc' := isOptMinEdge_pickMinEdge (isOptMinEdge_pickMinEdge hacc hju) hjv
      obtain ⟨hu_eq, hv_eq, he_opt⟩ := ih u' v'
        ((es ++ upEdges (hT.parent r) (2 ^ (j + 1)) u) ++ upEdges (hT.parent r) (2 ^ (j + 1)) v)
        (pickMinEdge c (pickMinEdge c acc (jumpMinEdge (hT.parent r) r c (j + 1) u))
          (jumpMinEdge (hT.parent r) r c (j + 1) v))
        hd' hstep hbound' hacc'
      rw [hdist'] at hu_eq hv_eq he_opt
      have hrem_eq : dist - 2 ^ (j + 1) - 1 + 2 ^ (j + 1) = dist - 1 := by omega
      have hrem_eq' : 2 ^ (j + 1) + (dist - 2 ^ (j + 1) - 1) = dist - 1 := by omega
      refine ⟨?_, ?_, ?_⟩
      · rw [hu_eq]; dsimp only [u']; rw [← Function.iterate_add_apply, hrem_eq]
      · rw [hv_eq]; dsimp only [v']; rw [← Function.iterate_add_apply, hrem_eq]
      · refine isOptMinEdge_congr (fun x ↦ ?_) he_opt
        rw [← hrem_eq', upEdges_add, upEdges_add]
        simp only [List.mem_append, u', v']
        tauto
    · push Not at hstep
      have hbound' : dist ≤ 2 ^ (j + 1) := (iter_eq_iff_ge_lca_dist hT r hd (2 ^ (j + 1))).mp hstep
      exact ih u v es acc hd hne hbound' hacc

/-- Concrete binary-lifting path-minimum-edge query ([KM24], `main.tex:177, 232, 395`):
given parent map `par`, depth map `dep`, root `r`, capacities `c`, and height bound `maxLog`,
returns the minimum-capacity edge on `T(u, v)` (or `none` if `u = v`). -/
noncomputable def jumpPathMinEdge (par : V → V) (dep : V → ℕ) (r : V) (c : Sym2 V → ℝ)
    (maxLog : ℕ) (u v : V) : Option (Sym2 V) :=
  if dep v ≤ dep u then
    let lifted := liftByBits par r c maxLog (dep u - dep v) u none
    if lifted.1 = v then lifted.2
    else
      let res := lcaJumpLoop par r c maxLog lifted.1 v lifted.2
      pickMinEdge c (pickMinEdge c res.2.2 (jumpMinEdge par r c 0 res.1))
        (jumpMinEdge par r c 0 res.2.1)
  else
    let lifted := liftByBits par r c maxLog (dep v - dep u) v none
    if u = lifted.1 then lifted.2
    else
      let res := lcaJumpLoop par r c maxLog u lifted.1 lifted.2
      pickMinEdge c (pickMinEdge c res.2.2 (jumpMinEdge par r c 0 res.1))
        (jumpMinEdge par r c 0 res.2.1)

/-- Table-construction operation count for binary lifting on an `n`-vertex tree (`O(n log n)`). -/
def jumpPreprocessCost (n : ℕ) : ℕ :=
  n * (Nat.log 2 n + 1)

theorem jumpPreprocessCost_eq (n : ℕ) :
    jumpPreprocessCost n = n * (Nat.log 2 n + 1) := by
  unfold jumpPreprocessCost; rfl

/-- Per-query operation count for `jumpPathMinEdge` on an `n`-vertex tree (`O(log n)`). -/
def jumpQueryCost (n : ℕ) : ℕ :=
  2 * (Nat.log 2 n + 1) + 1

theorem jumpQueryCost_eq (n : ℕ) :
    jumpQueryCost n = 2 * Nat.log 2 n + 3 := by
  unfold jumpQueryCost; omega

private theorem jumpPathMinEdge_spec_le {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (c : Sym2 V → ℝ) {maxLog : ℕ} {u v : V}
    (hlog : treeDepth hT r u < 2 ^ (maxLog + 1)) (hle : treeDepth hT r v ≤ treeDepth hT r u) :
    IsOptMinEdge c (treePath hT u v).edges
      (jumpPathMinEdge (hT.parent r) (treeDepth hT r) r c maxLog u v) := by
  unfold jumpPathMinEdge
  simp only [hle, ↓reduceIte]
  have hrem_lt : treeDepth hT r u - treeDepth hT r v < 2 ^ (maxLog + 1) := by omega
  obtain ⟨hlift_v, hlift_opt⟩ := liftByBits_spec hT r c maxLog
    (treeDepth hT r u - treeDepth hT r v) u [] none hrem_lt (Nat.sub_le _ _) (isOptMinEdge_nil c)
  rw [List.nil_append] at hlift_opt
  split_ifs with heq
  · have hvu : IsAncestor hT r v u :=
      (isAncestor_iff_exists_iter hT r v u).mpr ⟨_, hlift_v.symm.trans heq⟩
    rw [treePath_edges_of_isAncestor hT r hvu]
    exact hlift_opt
  · set u₁ := (liftByBits (hT.parent r) r c maxLog (treeDepth hT r u - treeDepth hT r v) u none).1
    have hdu₁ : treeDepth hT r u₁ = treeDepth hT r v := by
      rw [hlift_v, treeDepth_iter_parent]; omega
    have hlca_eq : lca hT r u₁ v = lca hT r u v := by
      apply isAncestor_antisymm hT r
      · exact (isAncestor_lca_iff hT r _ u v).mpr
          ⟨isAncestor_trans hT r (lca_isAncestor_left hT r u₁ v)
            ((isAncestor_iff_exists_iter hT r _ u).mpr ⟨_, hlift_v.symm⟩),
           lca_isAncestor_right hT r u₁ v⟩
      · exact (isAncestor_lca_iff hT r _ u₁ v).mpr
          ⟨isAncestor_of_isAncestor_of_depth_le hT r (lca_isAncestor_left hT r u v)
            ((isAncestor_iff_exists_iter hT r _ u).mpr ⟨_, hlift_v.symm⟩)
            (by rw [hdu₁]; exact depth_le_of_isAncestor hT r (lca_isAncestor_right hT r u v)),
           lca_isAncestor_right hT r u v⟩
    have hdist_le : treeDepth hT r u₁ - treeDepth hT r (lca hT r u₁ v) ≤ 2 ^ (maxLog + 1) := by
      omega
    obtain ⟨hr1, hr2, hropt⟩ := lcaJumpLoop_spec hT r c maxLog u₁ v
      (upEdges (hT.parent r) (treeDepth hT r u - treeDepth hT r v) u)
      (liftByBits (hT.parent r) r c maxLog (treeDepth hT r u - treeDepth hT r v) u none).2
      hdu₁ heq hdist_le hlift_opt
    set dist := treeDepth hT r u₁ - treeDepth hT r (lca hT r u₁ v)
    have hdist_pos : 1 ≤ dist := by
      by_contra h0
      exact heq ((iter_eq_iff_ge_lca_dist hT r hdu₁ 0).mpr (by omega))
    have hdz_le_v : treeDepth hT r (lca hT r u v) ≤ treeDepth hT r v :=
      depth_le_of_isAncestor hT r (lca_isAncestor_right hT r u v)
    have hdlca : treeDepth hT r (lca hT r u₁ v) = treeDepth hT r (lca hT r u v) :=
      congrArg (treeDepth hT r) hlca_eq
    have hdu_r1 : 1 ≤ treeDepth hT r ((hT.parent r)^[dist - 1] u₁) := by
      rw [treeDepth_iter_parent]; omega
    have hdv_r2 : 1 ≤ treeDepth hT r ((hT.parent r)^[dist - 1] v) := by
      rw [treeDepth_iter_parent]; omega
    have hj1 := jumpMinEdge_spec hT r c 0 ((hT.parent r)^[dist - 1] u₁)
    have hj2 := jumpMinEdge_spec hT r c 0 ((hT.parent r)^[dist - 1] v)
    rw [Nat.min_eq_left (by simpa using hdu_r1), Nat.pow_zero, ← hr1] at hj1
    rw [Nat.min_eq_left (by simpa using hdv_r2), Nat.pow_zero, ← hr2] at hj2
    have hcomb := isOptMinEdge_pickMinEdge (isOptMinEdge_pickMinEdge hropt hj1) hj2
    refine isOptMinEdge_congr (fun x ↦ ?_) hcomb
    rw [mem_treePath_edges_iff_lca_union hT r u v,
      treePath_edges_of_isAncestor hT r (lca_isAncestor_left hT r u v),
      treePath_edges_of_isAncestor hT r (lca_isAncestor_right hT r u v)]
    have hdu_split : treeDepth hT r u - treeDepth hT r (lca hT r u v) =
        (treeDepth hT r u - treeDepth hT r v) + (dist - 1) + 1 := by
      have : dist = treeDepth hT r v - treeDepth hT r (lca hT r u v) := by
        simp only [dist, hdu₁, hdlca]
      omega
    have hdv_split : treeDepth hT r v - treeDepth hT r (lca hT r u v) = (dist - 1) + 1 := by
      have : dist = treeDepth hT r v - treeDepth hT r (lca hT r u v) := by
        simp only [dist, hdu₁, hdlca]
      omega
    rw [hdu_split, hdv_split, upEdges_add, upEdges_add, upEdges_add, hr1, hr2]
    have hpar_eq : (hT.parent r)^[treeDepth hT r u - treeDepth hT r v + (dist - 1)] u =
        (hT.parent r)^[dist - 1] u₁ := by
      rw [Nat.add_comm, Function.iterate_add_apply, ← hlift_v]
    rw [← hlift_v, hpar_eq]
    simp only [List.mem_append]
    tauto

/-- **Correctness of binary-lifting path-minimum queries** ([KM24], `main.tex:177, 232, 395`):
on any finite tree `T` with `maxLog = Nat.log 2 (Fintype.card V)`, `jumpPathMinEdge` returns the
exact minimum-capacity edge along `T(u, v)` (or `none` if `u = v`). -/
theorem jumpPathMinEdge_spec [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (c : Sym2 V → ℝ) (u v : V) :
    IsOptMinEdge c (treePath hT u v).edges
      (jumpPathMinEdge (hT.parent r) (treeDepth hT r) r c (Nat.log 2 (Fintype.card V)) u v) := by
  have hlog_pow : Fintype.card V < 2 ^ (Nat.log 2 (Fintype.card V) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) (Fintype.card V)
  by_cases hle : treeDepth hT r v ≤ treeDepth hT r u
  · exact jumpPathMinEdge_spec_le hT r c ((treeDepth_lt_card hT r u).trans hlog_pow) hle
  · unfold jumpPathMinEdge
    simp only [hle, ↓reduceIte]
    have hrem_lt : treeDepth hT r v - treeDepth hT r u <
        2 ^ (Nat.log 2 (Fintype.card V) + 1) := by
      have := treeDepth_lt_card hT r v; omega
    obtain ⟨hlift_v, hlift_opt⟩ := liftByBits_spec hT r c (Nat.log 2 (Fintype.card V))
      (treeDepth hT r v - treeDepth hT r u) v [] none hrem_lt (Nat.sub_le _ _) (isOptMinEdge_nil c)
    rw [List.nil_append] at hlift_opt
    split_ifs with heq
    · have huv : IsAncestor hT r u v :=
        (isAncestor_iff_exists_iter hT r u v).mpr ⟨_, hlift_v.symm.trans heq.symm⟩
      refine isOptMinEdge_congr (fun x ↦ ?_) hlift_opt
      rw [← treePath_edges_of_isAncestor hT r huv, ← treePath_reverse hT u v,
        Walk.edges_reverse, List.mem_reverse]
    · set v₁ := (liftByBits (hT.parent r) r c (Nat.log 2 (Fintype.card V))
          (treeDepth hT r v - treeDepth hT r u) v none).1
      have hdv₁ : treeDepth hT r u = treeDepth hT r v₁ := by
        rw [hlift_v, treeDepth_iter_parent]; omega
      have hlca_eq : lca hT r u v₁ = lca hT r u v := by
        apply isAncestor_antisymm hT r
        · exact (isAncestor_lca_iff hT r _ u v).mpr
            ⟨lca_isAncestor_left hT r u v₁,
             isAncestor_trans hT r (lca_isAncestor_right hT r u v₁)
              ((isAncestor_iff_exists_iter hT r _ v).mpr ⟨_, hlift_v.symm⟩)⟩
        · exact (isAncestor_lca_iff hT r _ u v₁).mpr
            ⟨lca_isAncestor_left hT r u v,
             isAncestor_of_isAncestor_of_depth_le hT r (lca_isAncestor_right hT r u v)
              ((isAncestor_iff_exists_iter hT r _ v).mpr ⟨_, hlift_v.symm⟩)
              (by rw [← hdv₁]; exact depth_le_of_isAncestor hT r (lca_isAncestor_left hT r u v))⟩
      have hdist_le : treeDepth hT r u - treeDepth hT r (lca hT r u v₁) ≤
          2 ^ (Nat.log 2 (Fintype.card V) + 1) := by
        have := treeDepth_lt_card hT r u; omega
      obtain ⟨hr1, hr2, hropt⟩ := lcaJumpLoop_spec hT r c (Nat.log 2 (Fintype.card V)) u v₁
        (upEdges (hT.parent r) (treeDepth hT r v - treeDepth hT r u) v)
        (liftByBits (hT.parent r) r c (Nat.log 2 (Fintype.card V))
          (treeDepth hT r v - treeDepth hT r u) v none).2
        hdv₁ heq hdist_le hlift_opt
      set dist := treeDepth hT r u - treeDepth hT r (lca hT r u v₁)
      have hdist_pos : 1 ≤ dist := by
        by_contra h0
        exact heq ((iter_eq_iff_ge_lca_dist hT r hdv₁ 0).mpr (by omega))
      have hdlca : treeDepth hT r (lca hT r u v₁) = treeDepth hT r (lca hT r u v) :=
        congrArg (treeDepth hT r) hlca_eq
      have hdz_le_u : treeDepth hT r (lca hT r u v) ≤ treeDepth hT r u :=
        depth_le_of_isAncestor hT r (lca_isAncestor_left hT r u v)
      have hdu_r1 : 1 ≤ treeDepth hT r ((hT.parent r)^[dist - 1] u) := by
        rw [treeDepth_iter_parent]; omega
      have hdv_r2 : 1 ≤ treeDepth hT r ((hT.parent r)^[dist - 1] v₁) := by
        rw [treeDepth_iter_parent, ← hdv₁]; omega
      have hj1 := jumpMinEdge_spec hT r c 0 ((hT.parent r)^[dist - 1] u)
      have hj2 := jumpMinEdge_spec hT r c 0 ((hT.parent r)^[dist - 1] v₁)
      rw [Nat.min_eq_left (by simpa using hdu_r1), Nat.pow_zero, ← hr1] at hj1
      rw [Nat.min_eq_left (by simpa using hdv_r2), Nat.pow_zero, ← hr2] at hj2
      have hcomb := isOptMinEdge_pickMinEdge (isOptMinEdge_pickMinEdge hropt hj1) hj2
      refine isOptMinEdge_congr (fun x ↦ ?_) hcomb
      rw [mem_treePath_edges_iff_lca_union hT r u v,
        treePath_edges_of_isAncestor hT r (lca_isAncestor_left hT r u v),
        treePath_edges_of_isAncestor hT r (lca_isAncestor_right hT r u v)]
      have hdu_split : treeDepth hT r u - treeDepth hT r (lca hT r u v) = (dist - 1) + 1 := by
        have : dist = treeDepth hT r u - treeDepth hT r (lca hT r u v) := by
          simp only [dist, hdlca]
        omega
      have hdv_split : treeDepth hT r v - treeDepth hT r (lca hT r u v) =
          (treeDepth hT r v - treeDepth hT r u) + (dist - 1) + 1 := by
        have : dist = treeDepth hT r u - treeDepth hT r (lca hT r u v) := by
          simp only [dist, hdlca]
        omega
      rw [hdu_split, hdv_split, upEdges_add, upEdges_add, upEdges_add, hr1, hr2]
      have hpar_eq : (hT.parent r)^[treeDepth hT r v - treeDepth hT r u + (dist - 1)] v =
          (hT.parent r)^[dist - 1] v₁ := by
        rw [Nat.add_comm, Function.iterate_add_apply, ← hlift_v]
      rw [← hlift_v, hpar_eq]
      simp only [List.mem_append]
      tauto

end BinaryLiftingJumpPointers

end Papers.arxiv_2408_09443
