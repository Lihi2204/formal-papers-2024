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

public import Papers.arxiv_2408_09443.CombinatorialTolerances
public import Papers.arxiv_2408_09443.BottleneckPathMST
public import Papers.arxiv_2408_09443.RootedTreeLCA
public import Papers.arxiv_2408_09443.MSTSensitivityAlgs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Online Sensitivity Analysis for the Injective Bottleneck Path Problem

This module formalizes Section 2.4 ("Combining all together", `main.tex:309-399`) and the headline
correctness, complexity, and asymptotic comparison theorems of Kaymakov and Malyshev
(`arXiv:2408.09443`, `main.tex:74-79, 149-152, 312-405`).

## Main definitions

* `bppUpperTolerance`, `bppLowerTolerance`: edge upper and lower tolerances in the Bottleneck Path
  Problem (`st`-paths, `max-min` objective) with respect to an optimal path `P*`.
* `IsBottleneckEdge`: `e* = argmin_{e ∈ T(s, t)} c(e)` on the unique MST path `T(s, t)`.
* `alg3Query`, `alg3MultiQuery`: Algorithm 3 (`main.tex:331-399`) answering online BPP sensitivity
  queries for one pair `(s, t)` or `k` pairs `(s_1, t_1), ..., (s_k, t_k)`.
* `alg3QueryCost`, `alg3MultiQueryCost`, `alg3BottleneckPreprocCost`, `alg3TotalPreprocCost`,
  `alg3AllEdgesCost`: exact operation-count models for Algorithm 3's single-pair, multi-pair, and
  all-edges modes.

## Main results

* `bppUpperTolerance_of_mem_mst`, `bppLowerTolerance_of_notMem_treePath`,
  `bppLowerTolerance_of_mem_treePath_bridge`, `bppLowerTolerance_of_mem_treePath_replacement`,
  `bppUpperTolerance_of_notMem_treePath_rep_notMem`, `bppUpperTolerance_of_notMem_treePath_rep_ne`,
  `bppUpperTolerance_of_notMem_treePath_rep_eq`, `bppUpperTolerance_eq_of_lt_top`: exact
  case-by-case characterization of all BPP edge tolerances with respect to `P* = T(s, t)`
  (`main.tex:312-328`).
* `alg3Query_correct`, `alg3Query_end_to_end`, `alg3MultiQuery_correct`: full correctness of
  Algorithm 3 (both parameterized by any valid MSTP sensitivity tables `U, L` and instantiated
  end-to-end with `alg1UpperEdge`, `alg2LowerTable`, `jumpPathMinEdge`, and `lca`).
* `alg3BottleneckPreprocCost_le_log`, `alg3BottleneckPreprocCost_le_km`, `alg3AllEdgesCost_le`,
  `inverseAckermann_o_log`, `alg3_improves_ROC_sparse`: preprocessing bound
  `O(m α(m, n) + min((n + k) log n, k m))`, per-edge query bound `O(k)`, all-edges bound
  `O(m α(m, n) + k m)`, and strict asymptotic improvement over Ramaswamy–Orlin–Chakravarty
  `O(k (m + n log n))` for sparse graphs (`k = 1`, `m = O(n)`).

## References

* Kirill V. Kaymakov, Dmitry S. Malyshev, *Efficient Online Sensitivity Analysis For The Injective
  Bottleneck Path Problem*, `arXiv:2408.09443`.
-/

public section

namespace Papers.arxiv_2408_09443

open SimpleGraph

section BPPTolerancesCore

/-- Real `min` commutes with the coercion `ℝ → EReal`. -/
theorem coe_min_ereal (a b : ℝ) : ((min a b : ℝ) : EReal) = min (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (EReal.coe_le_coe_iff.mpr h)]
  · rw [min_eq_right h, min_eq_right (EReal.coe_le_coe_iff.mpr h)]

/-- Upper tolerance `u_{P*}(e)` of an edge `e` in the `s`-`t` Bottleneck Path Problem with respect
to a path edge set `P*` (`main.tex:145-146, 314`). -/
noncomputable def bppUpperTolerance {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (c : Sym2 V → ℝ) (s t : V) (P : Finset (Sym2 V)) (e : Sym2 V) : EReal :=
  upperToleranceMax minObj (stPathEdges G s t) c P e

theorem bppUpperTolerance_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (c : Sym2 V → ℝ) (s t : V) (P : Finset (Sym2 V)) (e : Sym2 V) :
    bppUpperTolerance G c s t P e = upperToleranceMax minObj (stPathEdges G s t) c P e := by
  unfold bppUpperTolerance; rfl

/-- Lower tolerance `l_{P*}(e)` of an edge `e` in the `s`-`t` Bottleneck Path Problem with respect
to a path edge set `P*` (`main.tex:145-146, 314`). -/
noncomputable def bppLowerTolerance {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (c : Sym2 V → ℝ) (s t : V) (P : Finset (Sym2 V)) (e : Sym2 V) : EReal :=
  lowerToleranceMax minObj (stPathEdges G s t) c P e

theorem bppLowerTolerance_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (c : Sym2 V → ℝ) (s t : V) (P : Finset (Sym2 V)) (e : Sym2 V) :
    bppLowerTolerance G c s t P e = lowerToleranceMax minObj (stPathEdges G s t) c P e := by
  unfold bppLowerTolerance; rfl

/-- `eStar` is a minimum-capacity (bottleneck) edge along the tree path `T(s, t)`
(`main.tex:313`). -/
def IsBottleneckEdge {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (c : Sym2 V → ℝ)
    (s t : V) (eStar : Sym2 V) : Prop :=
  eStar ∈ (treePath hT s t).edges ∧ ∀ e' ∈ (treePath hT s t).edges, c eStar ≤ c e'

theorem isBottleneckEdge_iff {V : Type*} {T : SimpleGraph V} {hT : T.IsTree} {c : Sym2 V → ℝ}
    {s t : V} {eStar : Sym2 V} :
    IsBottleneckEdge hT c s t eStar ↔
      eStar ∈ (treePath hT s t).edges ∧ ∀ e' ∈ (treePath hT s t).edges, c eStar ≤ c e' := by
  unfold IsBottleneckEdge; rfl

theorem IsBottleneckEdge.mem_edges {V : Type*} {T : SimpleGraph V} {hT : T.IsTree}
    {c : Sym2 V → ℝ} {s t : V} {eStar : Sym2 V} (h : IsBottleneckEdge hT c s t eStar) :
    eStar ∈ (treePath hT s t).edges := h.1

theorem IsBottleneckEdge.le_of_mem {V : Type*} {T : SimpleGraph V} {hT : T.IsTree}
    {c : Sym2 V → ℝ} {s t : V} {eStar : Sym2 V} (h : IsBottleneckEdge hT c s t eStar)
    {e' : Sym2 V} (he' : e' ∈ (treePath hT s t).edges) : c eStar ≤ c e' := h.2 e' he'

theorem IsBottleneckEdge.mem_tree {V : Type*} {T : SimpleGraph V} {hT : T.IsTree}
    {c : Sym2 V → ℝ} {s t : V} {eStar : Sym2 V} (h : IsBottleneckEdge hT c s t eStar) :
    eStar ∈ T.edgeSet :=
  (treePath hT s t).edges_subset_edgeSet h.1

/-- Under injective capacities on `G.edgeSet`, the bottleneck edge `e*` of `T(s, t)` is unique
(`main.tex:313-314`). -/
theorem IsBottleneckEdge.unique_of_injOn {V : Type*} {G T : SimpleGraph V} {hT : T.IsTree}
    (hTG : T ≤ G) {c : Sym2 V → ℝ} (hinj : Set.InjOn c G.edgeSet) {s t : V} {e₁ e₂ : Sym2 V}
    (h₁ : IsBottleneckEdge hT c s t e₁) (h₂ : IsBottleneckEdge hT c s t e₂) :
    e₁ = e₂ :=
  hinj (edgeSet_mono hTG h₁.mem_tree) (edgeSet_mono hTG h₂.mem_tree)
    (le_antisymm (h₁.le_of_mem h₂.mem_edges) (h₂.le_of_mem h₁.mem_edges))

/-- Every distinct pair `s ≠ t` in a tree `T` admits a bottleneck edge `e*` on `T(s, t)`. -/
theorem exists_isBottleneckEdge {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (c : Sym2 V → ℝ)
    {s t : V} (hst : s ≠ t) : ∃ eStar, IsBottleneckEdge hT c s t eStar := by
  classical
  have hne : (treePath hT s t).edges.toFinset.Nonempty := by
    cases hp : treePath hT s t with
    | nil => exact absurd rfl hst
    | @cons _ w _ _ _ => exact ⟨s(s, w), List.mem_toFinset.mpr (by simp)⟩
  obtain ⟨eStar, heStar, hmin⟩ := Finset.exists_min_image _ c hne
  exact ⟨eStar, List.mem_toFinset.mp heStar, fun e' he' ↦ hmin e' (List.mem_toFinset.mpr he')⟩

theorem IsBottleneckEdge.minObj_eq {V : Type*} [DecidableEq V] {T : SimpleGraph V} {hT : T.IsTree}
    {c : Sym2 V → ℝ} {s t : V} {eStar : Sym2 V} (h : IsBottleneckEdge hT c s t eStar) :
    minObj c (treePath hT s t).edges.toFinset = (c eStar : EReal) := by
  apply le_antisymm
  · exact minObj_le_of_mem (List.mem_toFinset.mpr h.mem_edges)
  · rw [le_minObj_iff]
    intro e' he'
    exact EReal.coe_le_coe_iff.mpr (h.le_of_mem (List.mem_toFinset.mp he'))

/-- Transfer a simple walk into another graph `H` containing all of its edges, preserving `IsPath`,
`edges`, and `support`. -/
private theorem walk_transfer_isPath {W : Type*} {G H : SimpleGraph W} {u v : W}
    (p : G.Walk u v) (hp : p.IsPath) (hsub : ∀ e ∈ p.edges, e ∈ H.edgeSet) :
    ∃ q : H.Walk u v, q.IsPath ∧ q.edges = p.edges ∧ q.support = p.support := by
  induction p with
  | nil => exact ⟨Walk.nil, Walk.IsPath.nil, rfl, rfl⟩
  | @cons a b d hab rest ih =>
    have hadjH : H.Adj a b := H.mem_edgeSet.mp (hsub s(a, b) (by simp))
    have hrest_sub : ∀ e ∈ rest.edges, e ∈ H.edgeSet := fun e he ↦
      hsub e (List.mem_cons_of_mem _ he)
    obtain ⟨q, hq_path, hq_edges, hq_supp⟩ := ih hp.of_cons hrest_sub
    refine ⟨Walk.cons hadjH q, ?_, by simp [hq_edges], by simp [hq_supp]⟩
    rw [Walk.isPath_def] at hp ⊢
    simpa [Walk.support_cons, hq_supp] using hp

/-- All vertices on a tree walk avoiding edge `s(a, b)` lie on the same side of `edgeSide a b`. -/
private theorem support_mem_edgeSide_iff_of_notMem {V : Type*} [Fintype V] {T : SimpleGraph V}
    {a b u v : V} (p : T.Walk u v) (hnot : s(a, b) ∉ p.edges) :
    ∀ w ∈ p.support, w ∈ T.edgeSide a b ↔ u ∈ T.edgeSide a b := by
  induction p with
  | nil =>
    intro w hw
    rw [Walk.support_nil, List.mem_singleton] at hw
    rw [hw]
  | @cons x y z hxy rest ih =>
    have hne : s(x, y) ≠ s(a, b) := fun h ↦ hnot (by simp [h])
    have hnot_rest : s(a, b) ∉ rest.edges := fun h ↦ hnot (List.mem_cons_of_mem _ h)
    have hreach : (T.deleteEdges {s(a, b)}).Reachable x y :=
      SimpleGraph.Adj.reachable (deleteEdges_adj.mpr ⟨hxy, hne⟩)
    have hxy_side : y ∈ T.edgeSide a b ↔ x ∈ T.edgeSide a b := by
      simp only [SimpleGraph.mem_edgeSide]
      exact ⟨fun h ↦ h.trans hreach.symm, fun h ↦ h.trans hreach⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hwr
    · exact Iff.rfl
    · exact (ih hnot_rest w hwr).trans hxy_side

/-- Swapping `e₀` for `s(x, y)` leaves `T(s, t)` unchanged whenever `e₀ ∉ T(s, t)`. -/
private theorem swap_treePath_edges_of_notMem {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {x y : V} (hxy : x ≠ y) (hnotT : s(x, y) ∉ T.edgeSet)
    {e₀ : Sym2 V} (he₀ : e₀ ∈ (treePath hT x y).edges) {s t : V}
    (hnot_st : e₀ ∉ (treePath hT s t).edges) :
    let T' := (T ⊔ SimpleGraph.edge x y).deleteEdges {e₀}
    let hT' : T'.IsTree := (swap_edge_isTree hT hxy hnotT he₀ (fun _ ↦ 0)).1
    (treePath hT' s t).edges = (treePath hT s t).edges := by
  intro T' hT'
  have hsub : ∀ e ∈ (treePath hT s t).edges, e ∈ T'.edgeSet := by
    intro e he
    rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨edgeSet_mono le_sup_left ((treePath hT s t).edges_subset_edgeSet he), ?_⟩
    rintro rfl
    exact hnot_st he
  obtain ⟨q, hq_path, hq_edges, _⟩ := walk_transfer_isPath (treePath hT s t)
    (treePath_isPath hT s t) hsub
  rw [← eq_treePath hT' hq_path, hq_edges]

/-- Oriented swapped-tree path decomposition when `s` and `x` lie on the same side of `s(a, b)`. -/
private theorem swap_treePath_edges_of_mem_oriented {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {x y a b s t : V} (hxy : x ≠ y) (hnotT : s(x, y) ∉ T.edgeSet)
    (hab : T.Adj a b) (hsx : s ∈ T.edgeSide a b ↔ x ∈ T.edgeSide a b)
    (hst : s ∈ T.edgeSide a b ↔ t ∉ T.edgeSide a b)
    (hxy_sep : x ∈ T.edgeSide a b ↔ y ∉ T.edgeSide a b) :
    let T' := (T ⊔ SimpleGraph.edge x y).deleteEdges {s(a, b)}
    let hT' : T'.IsTree :=
      (swap_edge_isTree hT hxy hnotT
        ((mem_treePath_edges_iff_edgeSide hT hab x y).mpr hxy_sep) (fun _ ↦ 0)).1
    (treePath hT' s t).edges = (treePath hT s x).edges ++ s(x, y) :: (treePath hT y t).edges ∧
    (∀ e₁ ∈ (treePath hT s x).edges,
      (e₁ ∈ (treePath hT s t).edges ∨ e₁ ∈ (treePath hT x y).edges) ∧ e₁ ≠ s(a, b)) ∧
    (∀ e₁ ∈ (treePath hT y t).edges,
      (e₁ ∈ (treePath hT s t).edges ∨ e₁ ∈ (treePath hT x y).edges) ∧ e₁ ≠ s(a, b)) := by
  intro T' hT'
  have hyt : y ∈ T.edgeSide a b ↔ t ∈ T.edgeSide a b := by
    by_cases hx : x ∈ T.edgeSide a b <;> simp_all
  have hnot_sx : s(a, b) ∉ (treePath hT s x).edges := by
    rw [mem_treePath_edges_iff_edgeSide hT hab]; tauto
  have hnot_yt : s(a, b) ∉ (treePath hT y t).edges := by
    rw [mem_treePath_edges_iff_edgeSide hT hab]; tauto
  have hsub_T' : ∀ {u v : V}, s(a, b) ∉ (treePath hT u v).edges →
      ∀ e ∈ (treePath hT u v).edges, e ∈ T'.edgeSet := by
    intro u v hnot e he
    rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨edgeSet_mono le_sup_left ((treePath hT u v).edges_subset_edgeSet he), ?_⟩
    rintro rfl; exact hnot he
  obtain ⟨q₁, hq₁_path, hq₁_edges, hq₁_supp⟩ :=
    walk_transfer_isPath (treePath hT s x) (treePath_isPath hT s x) (hsub_T' hnot_sx)
  obtain ⟨q₂, hq₂_path, hq₂_edges, hq₂_supp⟩ :=
    walk_transfer_isPath (treePath hT y t) (treePath_isPath hT y t) (hsub_T' hnot_yt)
  have hxy_ne_ab : s(x, y) ≠ s(a, b) := fun h ↦ hnotT (h ▸ T.mem_edgeSet.mpr hab)
  have hT'xy : T'.Adj x y := by
    rw [deleteEdges_adj]
    refine ⟨(sup_adj _ _ _ _).mpr (.inr ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl, rfl⟩, hxy⟩)),
      hxy_ne_ab⟩
  let w : T'.Walk s t := q₁.append (Walk.cons hT'xy q₂)
  have hw_path : w.IsPath := by
    rw [Walk.isPath_def]
    have hsupp : w.support = q₁.support ++ q₂.support := by
      simp [w, Walk.support_append, Walk.support_cons]
    rw [hsupp, List.nodup_append]
    refine ⟨hq₁_path.support_nodup, hq₂_path.support_nodup, fun u hu v hv heq ↦ ?_⟩
    subst heq
    have h1 := support_mem_edgeSide_iff_of_notMem (treePath hT s x) hnot_sx u (hq₁_supp ▸ hu)
    have h2 := support_mem_edgeSide_iff_of_notMem (treePath hT y t) hnot_yt u (hq₂_supp ▸ hv)
    tauto
  have hpath_eq : (treePath hT' s t).edges =
      (treePath hT s x).edges ++ s(x, y) :: (treePath hT y t).edges := by
    rw [← eq_treePath hT' hw_path]
    simp [w, Walk.edges_append, Walk.edges_cons, hq₁_edges, hq₂_edges]
  have hdisj_edges : ∀ e₁ : Sym2 V,
      e₁ ∈ (treePath hT s x).edges → e₁ ∈ (treePath hT y t).edges → False := by
    intro e₁ h1 h2
    induction e₁ using Sym2.ind with
    | _ u v =>
      have hu1 : u ∈ (treePath hT s x).support :=
        Walk.fst_mem_support_of_mem_edges (treePath hT s x) h1
      have hu2 : u ∈ (treePath hT y t).support :=
        Walk.fst_mem_support_of_mem_edges (treePath hT y t) h2
      have hs1 := support_mem_edgeSide_iff_of_notMem (treePath hT s x) hnot_sx u hu1
      have hs2 := support_mem_edgeSide_iff_of_notMem (treePath hT y t) hnot_yt u hu2
      tauto
  refine ⟨hpath_eq, ?_, ?_⟩
  · intro e₁ he₁
    refine ⟨?_, fun h ↦ hnot_sx (h ▸ he₁)⟩
    rcases mem_treePath_edges_of_trans hT (v := y) he₁ with hsy | hyx
    · rcases mem_treePath_edges_of_trans hT (v := t) hsy with hst' | hty
      · exact Or.inl hst'
      · exfalso
        rw [← treePath_reverse hT y t, Walk.edges_reverse, List.mem_reverse] at hty
        exact hdisj_edges e₁ he₁ hty
    · rw [← treePath_reverse hT x y, Walk.edges_reverse, List.mem_reverse] at hyx
      exact Or.inr hyx
  · intro e₁ he₁
    refine ⟨?_, fun h ↦ hnot_yt (h ▸ he₁)⟩
    rcases mem_treePath_edges_of_trans hT (v := s) he₁ with hys | hst'
    · rcases mem_treePath_edges_of_trans hT (v := x) hys with hyx | hsx'
      · rw [← treePath_reverse hT x y, Walk.edges_reverse, List.mem_reverse] at hyx
        exact Or.inr hyx
      · rw [← treePath_reverse hT s x, Walk.edges_reverse, List.mem_reverse] at hsx'
        exact absurd hsx' (fun h ↦ hdisj_edges e₁ h he₁)
    · exact Or.inl hst'

private theorem treePath_edges_congr {V : Type*} {T₁ T₂ : SimpleGraph V} (hEq : T₁ = T₂)
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (s t : V) :
    (treePath hT₁ s t).edges = (treePath hT₂ s t).edges := by
  subst hEq; rfl

/-- **Swapped-tree path characterization** (`main.tex:317, 326`): if `e₀ ∈ T(s, t)` and
`e₀ ∈ T(x, y)` for `s(x, y) ∉ T`, then in `T' = (T ⊔ edge x y) \ {e₀}`:
1. `s(x, y) ∈ T'(s, t)` and `e₀ ∉ T'(s, t)`,
2. every `e₁ ∈ T'(s, t)` is either `s(x, y)`, an edge of `T(s, t) \ {e₀}`, or an edge of
   `T(x, y) \ {e₀}`,
3. every edge `e₁ ∈ T(s, t) \ {e₀}` outside `T(x, y)` still lies on `T'(s, t)`. -/
private theorem swap_treePath_edges_of_mem {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {x y : V} (hxy : x ≠ y) (hnotT : s(x, y) ∉ T.edgeSet)
    {e₀ : Sym2 V} (he₀_xy : e₀ ∈ (treePath hT x y).edges) {s t : V}
    (he₀_st : e₀ ∈ (treePath hT s t).edges) :
    let T' := (T ⊔ SimpleGraph.edge x y).deleteEdges {e₀}
    let hT' : T'.IsTree := (swap_edge_isTree hT hxy hnotT he₀_xy (fun _ ↦ 0)).1
    s(x, y) ∈ (treePath hT' s t).edges ∧
    e₀ ∉ (treePath hT' s t).edges ∧
    (∀ e₁ ∈ (treePath hT' s t).edges,
      e₁ = s(x, y) ∨ (e₁ ∈ (treePath hT s t).edges ∧ e₁ ≠ e₀) ∨
        (e₁ ∈ (treePath hT x y).edges ∧ e₁ ≠ e₀)) ∧
    (∀ e₁ ∈ (treePath hT s t).edges, e₁ ≠ e₀ → e₁ ∉ (treePath hT x y).edges →
      e₁ ∈ (treePath hT' s t).edges) := by
  have := Fintype.ofFinite V
  have he₀T : e₀ ∈ T.edgeSet := (treePath hT x y).edges_subset_edgeSet he₀_xy
  induction e₀ using Sym2.ind with
  | _ a b =>
    intro T' hT'
    have hab : T.Adj a b := T.mem_edgeSet.mp he₀T
    have hst_sep := (mem_treePath_edges_iff_edgeSide hT hab s t).mp he₀_st
    have hxy_sep := (mem_treePath_edges_iff_edgeSide hT hab x y).mp he₀_xy
    by_cases hsx : s ∈ T.edgeSide a b ↔ x ∈ T.edgeSide a b
    · obtain ⟨hedges, h1, h2⟩ :=
        swap_treePath_edges_of_mem_oriented hT hxy hnotT hab hsx hst_sep hxy_sep
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hedges]; simp
      · rw [hedges]
        intro hmem
        rcases List.mem_append.mp hmem with hL | hR
        · exact (h1 _ hL).2 rfl
        · rcases List.mem_cons.mp hR with hEq | hR'
          · exact hnotT (hEq ▸ he₀T)
          · exact (h2 _ hR').2 rfl
      · intro e₁ he₁
        rw [hedges] at he₁
        rcases List.mem_append.mp he₁ with hL | hR
        · rcases (h1 e₁ hL).1 with h | h
          · exact Or.inr (Or.inl ⟨h, (h1 e₁ hL).2⟩)
          · exact Or.inr (Or.inr ⟨h, (h1 e₁ hL).2⟩)
        · rcases List.mem_cons.mp hR with rfl | hR'
          · exact Or.inl rfl
          · rcases (h2 e₁ hR').1 with h | h
            · exact Or.inr (Or.inl ⟨h, (h2 e₁ hR').2⟩)
            · exact Or.inr (Or.inr ⟨h, (h2 e₁ hR').2⟩)
      · intro e₁ he₁_st _ he₁_not_xy
        rw [hedges]
        rcases mem_treePath_edges_of_trans hT (v := x) he₁_st with hsx' | hxt
        · exact List.mem_append_left _ hsx'
        · rcases mem_treePath_edges_of_trans hT (v := y) hxt with hxy' | hyt'
          · exact absurd hxy' he₁_not_xy
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hyt')
    · have hsy : s ∈ T.edgeSide a b ↔ y ∈ T.edgeSide a b := by
        by_cases hx : x ∈ T.edgeSide a b <;> simp_all
      have hyx_sep : y ∈ T.edgeSide a b ↔ x ∉ T.edgeSide a b := by
        by_cases hx : x ∈ T.edgeSide a b <;> simp_all
      have hnotT' : s(y, x) ∉ T.edgeSet := by rwa [Sym2.eq_swap]
      have hedge_comm : SimpleGraph.edge y x = SimpleGraph.edge x y := by
        ext u v; simp only [SimpleGraph.edge_adj]; tauto
      have hT'_eq : T' = (T ⊔ SimpleGraph.edge y x).deleteEdges {s(a, b)} := by
        simp only [T', hedge_comm]
      obtain ⟨hedges, h1, h2⟩ :=
        swap_treePath_edges_of_mem_oriented hT hxy.symm hnotT' hab hsy hst_sep hyx_sep
      have hedges' : (treePath hT' s t).edges =
          (treePath hT s y).edges ++ s(x, y) :: (treePath hT x t).edges := by
        have hEq := treePath_edges_congr hT'_eq hT'
          (swap_edge_isTree hT hxy.symm hnotT'
            ((mem_treePath_edges_iff_edgeSide hT hab y x).mpr hyx_sep) (fun _ ↦ 0)).1 s t
        rw [hEq, hedges, Sym2.eq_swap]
      have hrev_xy : ∀ e₁, e₁ ∈ (treePath hT y x).edges ↔ e₁ ∈ (treePath hT x y).edges :=
        fun e₁ ↦ by rw [← treePath_reverse hT x y, Walk.edges_reverse, List.mem_reverse]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hedges']; simp
      · rw [hedges']
        intro hmem
        rcases List.mem_append.mp hmem with hL | hR
        · exact (h1 _ hL).2 rfl
        · rcases List.mem_cons.mp hR with hEq | hR'
          · exact hnotT (hEq ▸ he₀T)
          · exact (h2 _ hR').2 rfl
      · intro e₁ he₁
        rw [hedges'] at he₁
        rcases List.mem_append.mp he₁ with hL | hR
        · rcases (h1 e₁ hL).1 with h | h
          · exact Or.inr (Or.inl ⟨h, (h1 e₁ hL).2⟩)
          · exact Or.inr (Or.inr ⟨(hrev_xy e₁).mp h, (h1 e₁ hL).2⟩)
        · rcases List.mem_cons.mp hR with rfl | hR'
          · exact Or.inl rfl
          · rcases (h2 e₁ hR').1 with h | h
            · exact Or.inr (Or.inl ⟨h, (h2 e₁ hR').2⟩)
            · exact Or.inr (Or.inr ⟨(hrev_xy e₁).mp h, (h2 e₁ hR').2⟩)
      · intro e₁ he₁_st _ he₁_not_xy
        rw [hedges']
        rcases mem_treePath_edges_of_trans hT (v := y) he₁_st with hsy' | hyt
        · exact List.mem_append_left _ hsy'
        · rcases mem_treePath_edges_of_trans hT (v := x) hyt with hyx' | hxt'
          · exact absurd ((hrev_xy e₁).mp hyx') he₁_not_xy
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hxt')

end BPPTolerancesCore

section MainToleranceCharacterizations

private theorem isMaxST_perturbCost_of_mem_ge {V : Type*} [Finite V] [DecidableEq V]
    {G T : SimpleGraph V} {c : Sym2 V → ℝ} (hT : IsMaxST G c T) {e : Sym2 V} (he : e ∈ T.edgeSet)
    {α : ℝ} (hα : 0 ≤ α) :
    IsMaxST G (perturbCost c e α) T := by
  rw [isMaxST_iff]
  refine ⟨⟨hT.le, hT.isTree⟩, fun S hS ↦ ?_⟩
  rw [← sumObj_graphEdgeFinset S, ← sumObj_graphEdgeFinset T,
    sumObj_perturbCost_of_mem c (mem_graphEdgeFinset.mpr he), sumObj_graphEdgeFinset T]
  by_cases heS : e ∈ S.edgeSet
  · rw [sumObj_perturbCost_of_mem c (mem_graphEdgeFinset.mpr heS), sumObj_graphEdgeFinset S]
    linarith [(isMaxST_iff.mp hT).2 S hS]
  · rw [sumObj_perturbCost_of_notMem c (mem_graphEdgeFinset.not.mpr heS), sumObj_graphEdgeFinset S]
    linarith [(isMaxST_iff.mp hT).2 S hS]

private theorem isMaxST_perturbCost_of_upperRep_le {V : Type*} [Finite V] [DecidableEq V]
    {G T : SimpleGraph V} {c : Sym2 V → ℝ} (hT : IsMaxST G c T) {e e' : Sym2 V}
    (hrep : IsUpperReplacement G c hT.isTree e e') {α : ℝ} (hα : α ≤ c e' - c e) :
    IsMaxST G (perturbCost c e α) T := by
  induction e using Sym2.ind with
  | _ x y =>
    obtain ⟨_, _, hweight, hmax_with, _⟩ := swap_upperReplacement_isMaxST_with hT hrep
    rw [isMaxST_iff]
    refine ⟨⟨hT.le, hT.isTree⟩, fun S hS ↦ ?_⟩
    rw [← sumObj_graphEdgeFinset S, ← sumObj_graphEdgeFinset T,
      sumObj_perturbCost_of_notMem c (mem_graphEdgeFinset.not.mpr hrep.notMem_tree),
      sumObj_graphEdgeFinset T]
    by_cases hxyS : s(x, y) ∈ S.edgeSet
    · rw [sumObj_perturbCost_of_mem c (mem_graphEdgeFinset.mpr hxyS), sumObj_graphEdgeFinset S]
      linarith [hmax_with S hS hxyS]
    · rw [sumObj_perturbCost_of_notMem c (mem_graphEdgeFinset.not.mpr hxyS),
        sumObj_graphEdgeFinset S]
      exact (isMaxST_iff.mp hT).2 S hS

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem feasibleWithout_stPathEdges_eq_deleteEdges (G : SimpleGraph V) (s t : V)
    (e : Sym2 V) :
    feasibleWithout (stPathEdges G s t) e = stPathEdges (G.deleteEdges {e}) s t := by
  ext S
  simp only [mem_feasibleWithout, mem_stPathEdges]
  constructor
  · rintro ⟨⟨⟨p, hp⟩, rfl⟩, he_not⟩
    have hsub : ∀ e' ∈ p.edges, e' ∈ (G.deleteEdges {e}).edgeSet := by
      intro e' he'
      rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
      refine ⟨p.edges_subset_edgeSet he', fun hEq ↦ he_not (List.mem_toFinset.mpr (hEq ▸ he'))⟩
    obtain ⟨q, hq_path, hq_edges, _⟩ := walk_transfer_isPath p hp hsub
    exact ⟨⟨q, hq_path⟩, by rw [hq_edges]⟩
  · rintro ⟨⟨q, hq⟩, rfl⟩
    refine ⟨⟨⟨q.mapLe (deleteEdges_le _), hq.mapLe (deleteEdges_le _)⟩, by simp⟩, ?_⟩
    intro hmem
    have hmemG := q.edges_subset_edgeSet (List.mem_toFinset.mp hmem)
    simp [edgeSet_deleteEdges] at hmemG

/-- **BPP upper tolerance for MST edges** (`main.tex:314, 316, 320`): for any `e ∈ E_T`,
increasing `c(e)` preserves `IsMaxST G c T`, hence by Statement 2 `u_{T(s, t)}(e) = +∞`. -/
theorem bppUpperTolerance_of_mem_mst {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    (hT : IsMaxST G c T) {s t : V} (hst : s ≠ t) {e : Sym2 V} (he : e ∈ T.edgeSet) :
    bppUpperTolerance G c s t (treePath hT.isTree s t).edges.toFinset e = ⊤ := by
  rw [bppUpperTolerance_eq]
  exact upperToleranceMax_eq_top_of_forall fun α hα ↦
    statement2_mst_isMaxOpt (isMaxST_perturbCost_of_mem_ge hT he hα) hst

/-- **BPP upper tolerance for edges on `T(s, t)`** (`main.tex:316, 351`):
for every `e ∈ T(s, t)`, `u_{T(s, t)}(e) = +∞`. -/
theorem bppUpperTolerance_of_mem_treePath {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    (hT : IsMaxST G c T) {s t : V} (hst : s ≠ t) {e : Sym2 V}
    (he : e ∈ (treePath hT.isTree s t).edges) :
    bppUpperTolerance G c s t (treePath hT.isTree s t).edges.toFinset e = ⊤ :=
  bppUpperTolerance_of_mem_mst hT hst ((treePath hT.isTree s t).edges_subset_edgeSet he)

/-- **BPP lower tolerance for edges outside `T(s, t)`** (`main.tex:320, 367`):
for every `e ∉ T(s, t)`, `l_{T(s, t)}(e) = +∞`. -/
theorem bppLowerTolerance_of_notMem_treePath {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    (hT : IsMaxST G c T) {s t : V} (hst : s ≠ t) {e : Sym2 V}
    (he : e ∉ (treePath hT.isTree s t).edges) :
    bppLowerTolerance G c s t (treePath hT.isTree s t).edges.toFinset e = ⊤ := by
  rw [bppLowerTolerance_eq,
    lowerToleranceMax_min (fun S hS ↦ stPathEdges_nonempty_mem hst hS)
      (statement2_mst_isMaxOpt hT hst)]
  have hnot : e ∉ (treePath hT.isTree s t).edges.toFinset := by simpa using he
  simp [hnot]

/-- **BPP lower tolerance for bridge edges on `T(s, t)`** (`main.tex:316, 353-355`):
if `e ∈ T(s, t)` has no covering non-tree edge in `G` (`L[e] = 'No'`), then
`l_{T(s, t)}(e) = +∞`. -/
theorem bppLowerTolerance_of_mem_treePath_bridge {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    (hT : IsMaxST G c T) {s t : V} (hst : s ≠ t) {e : Sym2 V}
    (he : e ∈ (treePath hT.isTree s t).edges)
    (hbridge : ∀ e' ∈ G.edgeSet, e' ∉ T.edgeSet → e ∉ treePathEdgeSet hT.isTree e') :
    bppLowerTolerance G c s t (treePath hT.isTree s t).edges.toFinset e = ⊤ := by
  rw [bppLowerTolerance_eq,
    lowerToleranceMax_min (fun S hS ↦ stPathEdges_nonempty_mem hst hS)
      (statement2_mst_isMaxOpt hT hst)]
  have hmem : e ∈ (treePath hT.isTree s t).edges.toFinset := List.mem_toFinset.mpr he
  simp only [hmem, ↓reduceIte]
  have hempty : feasibleWithout (stPathEdges G s t) e = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro S hS
    obtain ⟨hS_st, heS⟩ := mem_feasibleWithout.mp hS
    obtain ⟨⟨q, _⟩, rfl⟩ := mem_stPathEdges.mp hS_st
    have heT : e ∈ T.edgeSet := (treePath hT.isTree s t).edges_subset_edgeSet he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : T.Adj a b := T.mem_edgeSet.mp heT
      have hsep := (mem_treePath_edges_iff_edgeSide hT.isTree hab s t).mp he
      have hcross : ∃ d_e ∈ q.edges, s(a, b) ∈ treePathEdgeSet hT.isTree d_e ∧
          d_e ∈ G.edgeSet ∧ d_e ∉ T.edgeSet := by
        have cross_from : ∀ {u v : V} (w : G.Walk u v),
            u ∈ T.edgeSide a b → v ∉ T.edgeSide a b → s(a, b) ∉ w.edges →
            ∃ d_e ∈ w.edges, s(a, b) ∈ treePathEdgeSet hT.isTree d_e ∧
              d_e ∈ G.edgeSet ∧ d_e ∉ T.edgeSet := by
          intro u v w hu hv hnot_w
          obtain ⟨d, hd, hdfst, hdsnd⟩ :=
            w.exists_boundary_dart (T.edgeSide a b : Set V)
              (Finset.mem_coe.mpr hu) (Finset.mem_coe.not.mpr hv)
          have hd_edges : d.edge ∈ w.edges := List.mem_map_of_mem hd
          have hd_ne : d.edge ≠ s(a, b) := fun h' ↦ hnot_w (h' ▸ hd_edges)
          have hd_notT : d.edge ∉ T.edgeSet := by
            intro hTmem
            have hreach : (T.deleteEdges {s(a, b)}).Reachable d.fst d.snd :=
              SimpleGraph.Adj.reachable (deleteEdges_adj.mpr ⟨T.mem_edgeSet.mp hTmem, hd_ne⟩)
            exact (Finset.mem_coe.not.mp hdsnd)
              (SimpleGraph.mem_edgeSide.mpr
                ((SimpleGraph.mem_edgeSide.mp (Finset.mem_coe.mp hdfst)).trans hreach))
          have hab_on : s(a, b) ∈ treePathEdgeSet hT.isTree d.edge := by
            change s(a, b) ∈ treePathEdgeSet hT.isTree s(d.fst, d.snd)
            rw [mem_treePathEdgeSet_mk, mem_treePath_edges_iff_edgeSide hT.isTree hab]
            exact ⟨fun _ ↦ Finset.mem_coe.not.mp hdsnd, fun _ ↦ Finset.mem_coe.mp hdfst⟩
          exact ⟨d.edge, hd_edges, hab_on, w.edges_subset_edgeSet hd_edges, hd_notT⟩
        have hnot_q : s(a, b) ∉ q.edges := fun h' ↦ heS (List.mem_toFinset.mpr h')
        by_cases hs : s ∈ T.edgeSide a b
        · exact cross_from q hs (hsep.mp hs) hnot_q
        · have ht : t ∈ T.edgeSide a b := by by_contra h'; exact hs (hsep.mpr h')
          have hnot_rev : s(a, b) ∉ q.reverse.edges := by
            rwa [Walk.edges_reverse, List.mem_reverse]
          obtain ⟨d_e, hd_e, hon, hdG, hdT⟩ := cross_from q.reverse ht hs hnot_rev
          rw [Walk.edges_reverse, List.mem_reverse] at hd_e
          exact ⟨d_e, hd_e, hon, hdG, hdT⟩
      obtain ⟨d_e, _, hon, hdG, hdT⟩ := hcross
      exact hbridge d_e hdG hdT hon
  rw [hempty, maxVal_empty, EReal.coe_sub_bot]

/-- **BPP lower tolerance for non-bridge edges on `T(s, t)`** (`main.tex:316-318, 358-362`):
if `e ∈ T(s, t)` has MSTP lower-replacement edge `e' = L[e]` and `eStar` is the bottleneck edge
of `T(s, t)`, then `l_{T(s, t)}(e) = c(e) - min(c(e'), c(eStar))`. -/
theorem bppLowerTolerance_of_mem_treePath_replacement {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    (hT : IsMaxST G c T) {s t : V} (hst : s ≠ t) {e e' eStar : Sym2 V}
    (he : e ∈ (treePath hT.isTree s t).edges)
    (hrep : IsLowerReplacement G c hT.isTree e e')
    (heStar : IsBottleneckEdge hT.isTree c s t eStar) :
    bppLowerTolerance G c s t (treePath hT.isTree s t).edges.toFinset e =
      (c e : EReal) - (min (c e') (c eStar) : EReal) := by
  induction e' using Sym2.ind with
  | _ x' y' =>
    obtain ⟨_, _, _, _, hMaxDel⟩ := swap_lowerReplacement_isMaxST_without hT hrep
    rw [bppLowerTolerance_eq,
      lowerToleranceMax_min (fun S hS ↦ stPathEdges_nonempty_mem hst hS)
        (statement2_mst_isMaxOpt hT hst)]
    have hmem : e ∈ (treePath hT.isTree s t).edges.toFinset := List.mem_toFinset.mpr he
    simp only [hmem, ↓reduceIte]
    rw [feasibleWithout_stPathEdges_eq_deleteEdges]
    have hstat2 := maxVal_eq_of_isMaxOpt (statement2_mst_isMaxOpt hMaxDel hst)
    rw [hstat2]
    set T' := (T ⊔ SimpleGraph.edge x' y').deleteEdges {e}
    have hadj' : G.Adj x' y' := G.mem_edgeSet.mp hrep.mem_graph
    have he_xy : e ∈ (treePath hT.isTree x' y').edges :=
      (mem_treePathEdgeSet_mk hT.isTree).mp hrep.mem_treePathEdgeSet
    obtain ⟨hxy'_on, _, hdecomp, _⟩ :=
      swap_treePath_edges_of_mem hT.isTree hadj'.ne hrep.notMem_tree he_xy he
    have hT'_eq : (treePath hMaxDel.isTree s t).edges =
        (treePath ((swap_edge_isTree hT.isTree hadj'.ne hrep.notMem_tree he_xy (fun _ ↦ 0)).1)
          s t).edges := rfl
    have hmin_eq : minObj c (treePath hMaxDel.isTree s t).edges.toFinset =
        ((min (c s(x', y')) (c eStar) : ℝ) : EReal) := by
      apply le_antisymm
      · rw [coe_min_ereal]
        apply le_min
        · exact minObj_le_of_mem (List.mem_toFinset.mpr (hT'_eq.symm ▸ hxy'_on))
        · have hpathG : (treePath hMaxDel.isTree s t).edges.toFinset ∈ stPathEdges G s t := by
            rw [mem_stPathEdges]
            have hleG : T' ≤ G := hMaxDel.le.trans (deleteEdges_le _)
            exact ⟨⟨(treePath hMaxDel.isTree s t).mapLe hleG,
              (treePath_isPath hMaxDel.isTree s t).mapLe hleG⟩, by simp⟩
          calc minObj c (treePath hMaxDel.isTree s t).edges.toFinset
              ≤ minObj c (treePath hT.isTree s t).edges.toFinset :=
                (isMaxOpt_iff.mp (statement2_mst_isMaxOpt hT hst)).2 _ hpathG
            _ = (c eStar : EReal) := heStar.minObj_eq
      · rw [le_minObj_iff]
        intro e₁ he₁
        have he₁' := List.mem_toFinset.mp he₁
        rw [hT'_eq] at he₁'
        rw [EReal.coe_le_coe_iff]
        rcases hdecomp e₁ he₁' with rfl | ⟨hst', _⟩ | ⟨hxy', _⟩
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (heStar.le_of_mem hst')
        · exact (min_le_left _ _).trans
            (hT.le_of_mem_treePath hadj' hrep.notMem_tree hxy')
    rw [hmin_eq, coe_min_ereal]

/-- **BPP upper tolerance for non-tree edges whose replacement edge lies off `T(s, t)`**
(`main.tex:320, 377-379`): if `IsUpperReplacement G c hT.isTree e e'` and `e' ∉ T(s, t)`,
then `u_{T(s, t)}(e) = +∞`. -/
theorem bppUpperTolerance_of_notMem_treePath_rep_notMem {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    (hT : IsMaxST G c T) {s t : V} (hst : s ≠ t) {e e' : Sym2 V}
    (hrep : IsUpperReplacement G c hT.isTree e e')
    (he'_not : e' ∉ (treePath hT.isTree s t).edges) :
    bppUpperTolerance G c s t (treePath hT.isTree s t).edges.toFinset e = ⊤ := by
  induction e using Sym2.ind with
  | _ x y =>
    have hadj : G.Adj x y := G.mem_edgeSet.mp hrep.mem_graph
    have he'_xy : e' ∈ (treePath hT.isTree x y).edges :=
      (mem_treePathEdgeSet_mk hT.isTree).mp hrep.mem_treePathEdgeSet
    obtain ⟨_, _, _, _, hperturb⟩ := swap_upperReplacement_isMaxST_with hT hrep
    have hsame := swap_treePath_edges_of_notMem hT.isTree hadj.ne hrep.notMem_tree he'_xy he'_not
    rw [bppUpperTolerance_eq]
    refine upperToleranceMax_eq_top_of_forall fun α _ ↦ ?_
    by_cases hle : α ≤ c e' - c s(x, y)
    · exact statement2_mst_isMaxOpt (isMaxST_perturbCost_of_upperRep_le hT hrep hle) hst
    · have hMax' := hperturb α (le_of_not_ge hle)
      have hopt' := statement2_mst_isMaxOpt hMax' hst
      have hEq : (treePath hMax'.isTree s t).edges = (treePath hT.isTree s t).edges := hsame
      rwa [hEq] at hopt'

/-- **BPP upper tolerance for non-tree edges with `e' ∈ T(s, t)` and `c(e') ≠ c(eStar)`**
(`main.tex:321-327, 377-379`): `u_{T(s, t)}(e) = +∞`. -/
theorem bppUpperTolerance_of_notMem_treePath_rep_ne {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    (hT : IsMaxST G c T) {s t : V} (hst : s ≠ t) {e e' eStar : Sym2 V}
    (hrep : IsUpperReplacement G c hT.isTree e e')
    (he'_st : e' ∈ (treePath hT.isTree s t).edges)
    (heStar : IsBottleneckEdge hT.isTree c s t eStar)
    (hne : c e' ≠ c eStar) :
    bppUpperTolerance G c s t (treePath hT.isTree s t).edges.toFinset e = ⊤ := by
  induction e using Sym2.ind with
  | _ x y =>
    have hadj : G.Adj x y := G.mem_edgeSet.mp hrep.mem_graph
    have he'_xy : e' ∈ (treePath hT.isTree x y).edges :=
      (mem_treePathEdgeSet_mk hT.isTree).mp hrep.mem_treePathEdgeSet
    have hlt : c eStar < c e' := lt_of_le_of_ne (heStar.le_of_mem he'_st) hne.symm
    have heStar_ne_e' : eStar ≠ e' := fun h ↦ hne (congrArg c h.symm)
    have heStar_not_xy : eStar ∉ (treePath hT.isTree x y).edges := by
      intro hmem
      have hle := hrep.le_of_mem_treePathEdgeSet ((mem_treePathEdgeSet_mk hT.isTree).mpr hmem)
      linarith
    obtain ⟨_, _, _, _, hperturb⟩ := swap_upperReplacement_isMaxST_with hT hrep
    obtain ⟨_, _, _, hstay⟩ :=
      swap_treePath_edges_of_mem hT.isTree hadj.ne hrep.notMem_tree he'_xy he'_st
    have heStar_in_T' := hstay eStar heStar.mem_edges heStar_ne_e' heStar_not_xy
    have hxy_not_P : s(x, y) ∉ (treePath hT.isTree s t).edges.toFinset := fun h ↦
      hrep.notMem_tree ((treePath hT.isTree s t).edges_subset_edgeSet (List.mem_toFinset.mp h))
    have heStar_ne_xy : eStar ≠ s(x, y) := fun h ↦ hrep.notMem_tree (h ▸ heStar.mem_tree)
    rw [bppUpperTolerance_eq]
    refine upperToleranceMax_eq_top_of_forall fun α _ ↦ ?_
    by_cases hle : α ≤ c e' - c s(x, y)
    · exact statement2_mst_isMaxOpt (isMaxST_perturbCost_of_upperRep_le hT hrep hle) hst
    · have hMax' := hperturb α (le_of_not_ge hle)
      have hopt' := statement2_mst_isMaxOpt hMax' hst
      rw [isMaxOpt_iff]
      refine ⟨(isMaxOpt_iff.mp (statement2_mst_isMaxOpt hT hst)).1, fun Q hQ ↦ ?_⟩
      have hleT' := (isMaxOpt_iff.mp hopt').2 Q hQ
      have hT'_le_eStar :
          minObj (perturbCost c s(x, y) α) (treePath hMax'.isTree s t).edges.toFinset ≤
            (c eStar : EReal) := by
        have hmem' : eStar ∈ (treePath hMax'.isTree s t).edges.toFinset :=
          List.mem_toFinset.mpr heStar_in_T'
        calc minObj (perturbCost c s(x, y) α) (treePath hMax'.isTree s t).edges.toFinset
            ≤ (perturbCost c s(x, y) α eStar : EReal) := minObj_le_of_mem hmem'
          _ = (c eStar : EReal) := by rw [perturbCost_ne c heStar_ne_xy α]
      rw [minObj_perturbCost_of_notMem c hxy_not_P α, heStar.minObj_eq]
      exact hleT'.trans hT'_le_eStar

/-- **BPP upper tolerance for non-tree edges with `e' ∈ T(s, t)` and `c(e') = c(eStar)`**
(`main.tex:321-327, 383-385`): under injective capacities on `G.edgeSet`,
`u_{T(s, t)}(e) = c(eStar) - c(e)`. -/
theorem bppUpperTolerance_of_notMem_treePath_rep_eq {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    (hT : IsMaxST G c T) (hinj : Set.InjOn c G.edgeSet) {s t : V} (hst : s ≠ t)
    {e e' eStar : Sym2 V} (hrep : IsUpperReplacement G c hT.isTree e e')
    (he'_st : e' ∈ (treePath hT.isTree s t).edges)
    (heStar : IsBottleneckEdge hT.isTree c s t eStar)
    (heq : c e' = c eStar) :
    bppUpperTolerance G c s t (treePath hT.isTree s t).edges.toFinset e =
      (c eStar : EReal) - (c e : EReal) := by
  induction e using Sym2.ind with
  | _ x y =>
    have he'_eq : e' = eStar :=
      hinj (edgeSet_mono hT.le hrep.mem_tree) (edgeSet_mono hT.le heStar.mem_tree) heq
    subst he'_eq
    have hadj : G.Adj x y := G.mem_edgeSet.mp hrep.mem_graph
    have he'_xy : e' ∈ (treePath hT.isTree x y).edges :=
      (mem_treePathEdgeSet_mk hT.isTree).mp hrep.mem_treePathEdgeSet
    have hce_le : c s(x, y) ≤ c e' := hT.le_of_mem_treePath hadj hrep.notMem_tree he'_xy
    have hM_nonneg : 0 ≤ c e' - c s(x, y) := sub_nonneg.mpr hce_le
    obtain ⟨hST', _, _, _, hperturb⟩ := swap_upperReplacement_isMaxST_with hT hrep
    obtain ⟨_, _, hdecomp, _⟩ :=
      swap_treePath_edges_of_mem hT.isTree hadj.ne hrep.notMem_tree he'_xy he'_st
    have hxy_not_P : s(x, y) ∉ (treePath hT.isTree s t).edges.toFinset := fun h ↦
      hrep.notMem_tree ((treePath hT.isTree s t).edges_subset_edgeSet (List.mem_toFinset.mp h))
    rw [bppUpperTolerance_eq, ← EReal.coe_sub]
    refine upperToleranceMax_eq_coe_of_iff hM_nonneg fun α _ ↦ ?_
    constructor
    · intro hopt
      by_contra hgt
      have hgt' : c e' < c s(x, y) + α := by linarith
      have hMax' := hperturb α (by linarith)
      have hpathG : (treePath hMax'.isTree s t).edges.toFinset ∈ stPathEdges G s t := by
        rw [mem_stPathEdges]
        exact ⟨⟨(treePath hMax'.isTree s t).mapLe hMax'.le,
          (treePath_isPath hMax'.isTree s t).mapLe hMax'.le⟩, by simp⟩
      have hne' : (treePath hMax'.isTree s t).edges.toFinset.Nonempty :=
        stPathEdges_nonempty_mem hst hpathG
      obtain ⟨e_min, he_min_mem, he_min_eq⟩ :=
        Finset.exists_mem_eq_inf' hne' (perturbCost c s(x, y) α)
      have hT'_val :
          minObj (perturbCost c s(x, y) α) (treePath hMax'.isTree s t).edges.toFinset =
            (perturbCost c s(x, y) α e_min : EReal) := by
        rw [minObj_eq_inf' hne', he_min_eq]
      have hgt_min : c e' < perturbCost c s(x, y) α e_min := by
        have hmem_list : e_min ∈
            (treePath ((swap_edge_isTree hT.isTree hadj.ne hrep.notMem_tree he'_xy
              (fun _ ↦ 0)).1) s t).edges := List.mem_toFinset.mp he_min_mem
        rcases hdecomp e_min hmem_list with rfl | ⟨hst', hne_e'⟩ | ⟨hxy', hne_e'⟩
        · rwa [perturbCost_same]
        · have he_min_T : e_min ∈ T.edgeSet :=
            (treePath hT.isTree s t).edges_subset_edgeSet hst'
          have hne_xy : e_min ≠ s(x, y) := fun h ↦ hrep.notMem_tree (h ▸ he_min_T)
          rw [perturbCost_ne c hne_xy α]
          exact lt_of_le_of_ne (heStar.le_of_mem hst') fun heq' ↦
            hne_e' (hinj (edgeSet_mono hT.le he_min_T) (edgeSet_mono hT.le heStar.mem_tree)
              heq'.symm)
        · have he_min_T : e_min ∈ T.edgeSet :=
            (treePath hT.isTree x y).edges_subset_edgeSet hxy'
          have hne_xy : e_min ≠ s(x, y) := fun h ↦ hrep.notMem_tree (h ▸ he_min_T)
          rw [perturbCost_ne c hne_xy α]
          have hle' := hrep.le_of_mem_treePathEdgeSet ((mem_treePathEdgeSet_mk hT.isTree).mpr hxy')
          exact lt_of_le_of_ne hle' fun heq' ↦
            hne_e' (hinj (edgeSet_mono hT.le he_min_T) (edgeSet_mono hT.le heStar.mem_tree)
              heq'.symm)
      have hle_opt := (isMaxOpt_iff.mp hopt).2 _ hpathG
      rw [hT'_val, minObj_perturbCost_of_notMem c hxy_not_P α, heStar.minObj_eq,
        EReal.coe_le_coe_iff] at hle_opt
      linarith
    · intro hle
      exact statement2_mst_isMaxOpt (isMaxST_perturbCost_of_upperRep_le hT hrep hle) hst

/-- **Finite upper-tolerance dichotomy** (`main.tex:314`): under injective capacities on
`G.edgeSet`, for any `e ∈ E_G`, whenever `u_{T(s, t)}(e) < +∞`, we have
`u_{T(s, t)}(e) = c(eStar) - c(e)`. -/
theorem bppUpperTolerance_eq_of_lt_top {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    (hT : IsMaxST G c T) (hinj : Set.InjOn c G.edgeSet) {s t : V} (hst : s ≠ t)
    {e eStar : Sym2 V} (heG : e ∈ G.edgeSet) (heStar : IsBottleneckEdge hT.isTree c s t eStar)
    (hlt : bppUpperTolerance G c s t (treePath hT.isTree s t).edges.toFinset e < ⊤) :
    bppUpperTolerance G c s t (treePath hT.isTree s t).edges.toFinset e =
      (c eStar : EReal) - (c e : EReal) := by
  by_cases heT : e ∈ T.edgeSet
  · rw [bppUpperTolerance_of_mem_mst hT hst heT] at hlt
    exact absurd hlt (lt_irrefl _)
  · obtain ⟨e', hrep⟩ := exists_isUpperReplacement c heG heT
    by_cases he'_st : e' ∈ (treePath hT.isTree s t).edges
    · by_cases heq : c e' = c eStar
      · exact bppUpperTolerance_of_notMem_treePath_rep_eq hT hinj hst hrep he'_st heStar heq
      · rw [bppUpperTolerance_of_notMem_treePath_rep_ne hT hst hrep he'_st heStar heq] at hlt
        exact absurd hlt (lt_irrefl _)
    · rw [bppUpperTolerance_of_notMem_treePath_rep_notMem hT hst hrep he'_st] at hlt
      exact absurd hlt (lt_irrefl _)

end MainToleranceCharacterizations

section Algorithm3AndMultiPair

variable {V : Type*} [DecidableEq V]

/-- **Algorithm 3** (`main.tex:331-392`): online BPP tolerance query returning
`(l_{P*}(e), u_{P*}(e))` in `O(1)` time from an `O(1)` tree-membership oracle `isTreeEdge`, an
`O(1)` LCA oracle `lcaFn`, depth array `dep`, MSTP replacement tables `U, L`, and the precomputed
bottleneck edge `eStar` of `T(s, t)`. -/
noncomputable def alg3Query (isTreeEdge : Sym2 V → Bool) (lcaFn : V → V → V) (dep : V → ℕ)
    (c : Sym2 V → ℝ) (U L : Sym2 V → Option (Sym2 V)) (s t : V) (eStar : Sym2 V)
    (e : Sym2 V) : EReal × EReal :=
  if isTreeEdge e && sym2EdgeOnPathViaLCA lcaFn dep s t e then
    match L e with
    | none => (⊤, ⊤)
    | some e' => ((c e : EReal) - (min (c e') (c eStar) : EReal), ⊤)
  else
    match U e with
    | none => (⊤, ⊤)
    | some e' =>
      if !sym2EdgeOnPathViaLCA lcaFn dep s t e' || decide (c e' ≠ c eStar) then (⊤, ⊤)
      else (⊤, (c eStar : EReal) - (c e : EReal))

/-- **Multi-pair Algorithm 3** (`main.tex:394-398`): computes `(l_{P*_i}(e), u_{P*_i}(e))` for
every source-target pair `(s_i, t_i)` with precomputed bottleneck edge `eStar_i` in `O(k)` time. -/
noncomputable def alg3MultiQuery {k : ℕ} (isTreeEdge : Sym2 V → Bool) (lcaFn : V → V → V)
    (dep : V → ℕ) (c : Sym2 V → ℝ) (U L : Sym2 V → Option (Sym2 V)) (pairs : Fin k → V × V)
    (eStars : Fin k → Sym2 V) (e : Sym2 V) : Fin k → EReal × EReal :=
  fun i ↦ alg3Query isTreeEdge lcaFn dep c U L (pairs i).1 (pairs i).2 (eStars i) e

/-- **Correctness of Algorithm 3** (`main.tex:312-392`): given a maximum spanning tree `T` of
`(G, c)` with injective capacities, root `r`, distinct vertices `s ≠ t`, bottleneck edge `eStar`
of `T(s, t)`, tree-membership oracle `isTreeEdge`, and valid MSTP replacement tables `U` and `L`,
`alg3Query` returns the exact pair `(l_{T(s, t)}(e), u_{T(s, t)}(e))` for every edge `e ∈ E_G`. -/
theorem alg3Query_correct [Fintype V] {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    (hT : IsMaxST G c T) (hinj : Set.InjOn c G.edgeSet) (r : V) {s t : V} (hst : s ≠ t)
    {eStar : Sym2 V} (heStar : IsBottleneckEdge hT.isTree c s t eStar)
    {isTreeEdge : Sym2 V → Bool} (hisT : ∀ e : Sym2 V, isTreeEdge e = true ↔ e ∈ T.edgeSet)
    {U L : Sym2 V → Option (Sym2 V)}
    (hU : ∀ e ∈ G.edgeSet,
      (U e = none ↔ e ∈ T.edgeSet) ∧
      (∀ e', U e = some e' → IsUpperReplacement G c hT.isTree e e'))
    (hL : ∀ e ∈ T.edgeSet,
      (L e = none ↔ ∀ e' ∈ G.edgeSet, e' ∉ T.edgeSet → e ∉ treePathEdgeSet hT.isTree e') ∧
      (∀ e', L e = some e' → IsLowerReplacement G c hT.isTree e e'))
    {e : Sym2 V} (heG : e ∈ G.edgeSet) :
    alg3Query isTreeEdge (lca hT.isTree r) (treeDepth hT.isTree r) c U L s t eStar e =
      (bppLowerTolerance G c s t (treePath hT.isTree s t).edges.toFinset e,
       bppUpperTolerance G c s t (treePath hT.isTree s t).edges.toFinset e) := by
  unfold alg3Query
  by_cases hon : e ∈ (treePath hT.isTree s t).edges
  · have heT : e ∈ T.edgeSet := (treePath hT.isTree s t).edges_subset_edgeSet hon
    have ht1 : isTreeEdge e = true := (hisT e).mpr heT
    have ht2 : sym2EdgeOnPathViaLCA (lca hT.isTree r) (treeDepth hT.isTree r) s t e = true :=
      (sym2EdgeOnPathViaLCA_eq_true_iff hT.isTree r s t heT).mpr hon
    simp only [ht1, ht2, Bool.and_self, ↓reduceIte]
    have hu := bppUpperTolerance_of_mem_treePath hT hst hon
    cases hLe : L e with
    | none =>
      have hbridge := (hL e heT).1.mp hLe
      rw [hu, bppLowerTolerance_of_mem_treePath_bridge hT hst hon hbridge]
    | some e' =>
      have hrep := (hL e heT).2 e' hLe
      rw [hu, bppLowerTolerance_of_mem_treePath_replacement hT hst hon hrep heStar]
  · have htest :
        (isTreeEdge e && sym2EdgeOnPathViaLCA (lca hT.isTree r) (treeDepth hT.isTree r) s t e) =
          false := by
      rw [Bool.eq_false_iff]
      intro hboth
      rw [Bool.and_eq_true] at hboth
      have heT := (hisT e).mp hboth.1
      exact hon ((sym2EdgeOnPathViaLCA_eq_true_iff hT.isTree r s t heT).mp hboth.2)
    simp only [htest, Bool.false_eq_true, ↓reduceIte]
    have hl := bppLowerTolerance_of_notMem_treePath hT hst hon
    cases hUe : U e with
    | none =>
      have heT := (hU e heG).1.mp hUe
      rw [hl, bppUpperTolerance_of_mem_mst hT hst heT]
    | some e' =>
      have hrep := (hU e heG).2 e' hUe
      have he'T : e' ∈ T.edgeSet := hrep.mem_tree
      by_cases he'_st : e' ∈ (treePath hT.isTree s t).edges
      · have hlca' :
            sym2EdgeOnPathViaLCA (lca hT.isTree r) (treeDepth hT.isTree r) s t e' = true :=
          (sym2EdgeOnPathViaLCA_eq_true_iff hT.isTree r s t he'T).mpr he'_st
        by_cases hceq : c e' = c eStar
        · simp only [hlca', Bool.not_true, Bool.false_or, hceq, ne_eq, not_true_eq_false,
            decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [hl, bppUpperTolerance_of_notMem_treePath_rep_eq hT hinj hst hrep he'_st heStar hceq]
        · have hdec : decide (c e' ≠ c eStar) = true := decide_eq_true hceq
          simp only [hlca', Bool.not_true, Bool.false_or, hdec, ↓reduceIte]
          rw [hl, bppUpperTolerance_of_notMem_treePath_rep_ne hT hst hrep he'_st heStar hceq]
      · have hlca' :
            sym2EdgeOnPathViaLCA (lca hT.isTree r) (treeDepth hT.isTree r) s t e' = false :=
          Bool.eq_false_iff.mpr fun h ↦
            he'_st ((sym2EdgeOnPathViaLCA_eq_true_iff hT.isTree r s t he'T).mp h)
        simp only [hlca', Bool.not_false, Bool.true_or, ↓reduceIte]
        rw [hl, bppUpperTolerance_of_notMem_treePath_rep_notMem hT hst hrep he'_st]

/-- **End-to-end instantiation of Algorithm 3** (`main.tex:331-392`): plugs the concrete
Algorithm 1 (`alg1UpperEdge`), Algorithm 2 (`alg2LowerTable` backed by Tarjan Union-Find),
binary-lifting `jumpPathMinEdge`, and `lca` directly into `alg3Query` on `Fin n`. -/
theorem alg3Query_end_to_end {n : ℕ} {G T : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → ℝ}
    (hT : IsMaxST G c T) (hinj : Set.InjOn c G.edgeSet) (r : Fin n) {s t : Fin n} (hst : s ≠ t)
    {nonTreePairs : List (Fin n × Fin n)}
    (hpairs : ∀ e' : Sym2 (Fin n),
      (∃ x y, (x, y) ∈ nonTreePairs ∧ s(x, y) = e') ↔ e' ∈ G.edgeSet ∧ e' ∉ T.edgeSet)
    {isTreeEdge : Sym2 (Fin n) → Bool}
    (hisT : ∀ e : Sym2 (Fin n), isTreeEdge e = true ↔ e ∈ T.edgeSet)
    {e : Sym2 (Fin n)} (heG : e ∈ G.edgeSet) :
    ∃ eStar : Sym2 (Fin n),
      jumpPathMinEdge (hT.isTree.parent r) (treeDepth hT.isTree r) r c (Nat.log 2 n) s t =
        some eStar ∧
      alg3Query isTreeEdge (lca hT.isTree r) (treeDepth hT.isTree r) c
        (alg1UpperEdge T hT.isTree r c)
        (alg2LowerTable (hT.isTree.parent r) (lca hT.isTree r) c nonTreePairs)
        s t eStar e =
      (bppLowerTolerance G c s t (treePath hT.isTree s t).edges.toFinset e,
       bppUpperTolerance G c s t (treePath hT.isTree s t).edges.toFinset e) := by
  have hj := jumpPathMinEdge_spec hT.isTree r c s t
  rw [Fintype.card_fin] at hj
  cases hres : jumpPathMinEdge (hT.isTree.parent r) (treeDepth hT.isTree r) r c
      (Nat.log 2 n) s t with
  | none =>
    rw [hres, isOptMinEdge_none_iff] at hj
    have hlen : (treePath hT.isTree s t).length = 0 := by
      simpa [Walk.length_edges] using congrArg List.length hj
    exact absurd (Walk.eq_of_length_eq_zero hlen) hst
  | some eStar =>
    rw [hres, isOptMinEdge_some_iff] at hj
    have heStar : IsBottleneckEdge hT.isTree c s t eStar := isBottleneckEdge_iff.mpr hj
    obtain ⟨_, hLspec, _, _⟩ := alg2_correct_and_tarjan_bound hT.isTree r c hpairs
    have hUspec : ∀ e' ∈ G.edgeSet,
        (alg1UpperEdge T hT.isTree r c e' = none ↔ e' ∈ T.edgeSet) ∧
        (∀ e'', alg1UpperEdge T hT.isTree r c e' = some e'' →
          IsUpperReplacement G c hT.isTree e' e'') := by
      intro e' he'G
      constructor
      · constructor
        · intro hnone
          by_contra hnot
          obtain ⟨e₀, he₀, _⟩ := alg1UpperEdge_spec hT.isTree r c he'G hnot
          rw [he₀] at hnone
          cases hnone
        · exact alg1UpperEdge_of_mem hT.isTree r c
      · intro e'' hsome
        exact (alg1UpperEdge_eq_some_iff hT.le hT.isTree r hinj he'G).mp hsome
    exact ⟨eStar, rfl, alg3Query_correct hT hinj r hst heStar hisT hUspec hLspec heG⟩

/-- **Multi-pair correctness of Algorithm 3** (`main.tex:394-398`): for any `k` distinct
source-target pairs `(s_i, t_i)` with bottleneck edges `eStar_i`, `alg3MultiQuery` simultaneously
computes all `2k` tolerances `(l_{T(s_i, t_i)}(e), u_{T(s_i, t_i)}(e))` for every `e ∈ E_G`. -/
theorem alg3MultiQuery_correct [Fintype V] {k : ℕ} {G T : SimpleGraph V} {c : Sym2 V → ℝ}
    (hT : IsMaxST G c T) (hinj : Set.InjOn c G.edgeSet) (r : V)
    {pairs : Fin k → V × V} (hdist : ∀ i : Fin k, (pairs i).1 ≠ (pairs i).2)
    {eStars : Fin k → Sym2 V}
    (heStars : ∀ i : Fin k, IsBottleneckEdge hT.isTree c (pairs i).1 (pairs i).2 (eStars i))
    {isTreeEdge : Sym2 V → Bool} (hisT : ∀ e : Sym2 V, isTreeEdge e = true ↔ e ∈ T.edgeSet)
    {U L : Sym2 V → Option (Sym2 V)}
    (hU : ∀ e ∈ G.edgeSet,
      (U e = none ↔ e ∈ T.edgeSet) ∧
      (∀ e', U e = some e' → IsUpperReplacement G c hT.isTree e e'))
    (hL : ∀ e ∈ T.edgeSet,
      (L e = none ↔ ∀ e' ∈ G.edgeSet, e' ∉ T.edgeSet → e ∉ treePathEdgeSet hT.isTree e') ∧
      (∀ e', L e = some e' → IsLowerReplacement G c hT.isTree e e'))
    {e : Sym2 V} (heG : e ∈ G.edgeSet) (i : Fin k) :
    alg3MultiQuery isTreeEdge (lca hT.isTree r) (treeDepth hT.isTree r) c U L pairs eStars e i =
      (bppLowerTolerance G c (pairs i).1 (pairs i).2
          (treePath hT.isTree (pairs i).1 (pairs i).2).edges.toFinset e,
       bppUpperTolerance G c (pairs i).1 (pairs i).2
          (treePath hT.isTree (pairs i).1 (pairs i).2).edges.toFinset e) :=
  alg3Query_correct hT hinj r (hdist i) (heStars i) hisT hU hL heG

end Algorithm3AndMultiPair

section ComplexityAndAsymptotics

/-- Per-pair query cost of `alg3Query`: at most `2` calls to `sym2EdgeOnPathViaLCA` (each `2` LCA
queries), i.e., `O(1)` (`main.tex:329`). -/
def alg3QueryCost : ℕ := 4

/-- Multi-pair query cost of `alg3MultiQuery` across `k` pairs: `4 * k = O(k)` (`main.tex:396`). -/
def alg3MultiQueryCost (k : ℕ) : ℕ := k * alg3QueryCost

/-- Preprocessing cost for finding `e*_1, ..., e*_k` via the better of binary lifting
(`jumpPreprocessCost n + k * jumpQueryCost n = O((n + k) log n)`) and `k` linear tree scans
(`k * m = O(k m)`) (`main.tex:395-396`). -/
def alg3BottleneckPreprocCost (n m k : ℕ) : ℕ :=
  min (jumpPreprocessCost n + k * jumpQueryCost n) (k * m)

/-- Total preprocessing cost of multi-pair Algorithm 3 combining `O(m α(m, n))` MST + MSTP
sensitivity preprocessing (`[Ch00]`, `[FH06]`, `[P15]`) with `alg3BottleneckPreprocCost`
(`main.tex:77-79, 396`). -/
def alg3TotalPreprocCost (n m k : ℕ) : ℕ :=
  m * Nat.inverseAckermannTwo m n + alg3BottleneckPreprocCost n m k

/-- All-edges total cost of Algorithm 3 across `k` pairs: preprocessing plus `m` online queries
(`main.tex:397`). -/
def alg3AllEdgesCost (n m k : ℕ) : ℕ :=
  alg3TotalPreprocCost n m k + m * alg3MultiQueryCost k

/-- Binary-lifting branch upper bound: `alg3BottleneckPreprocCost n m k = O((n + k) log n)`
(`main.tex:395`). -/
theorem alg3BottleneckPreprocCost_le_log (n m k : ℕ) :
    alg3BottleneckPreprocCost n m k ≤ (n + 2 * k) * Nat.log 2 n + (n + 3 * k) := by
  unfold alg3BottleneckPreprocCost
  calc min (jumpPreprocessCost n + k * jumpQueryCost n) (k * m)
      ≤ jumpPreprocessCost n + k * jumpQueryCost n := Nat.min_le_left _ _
    _ = n * (Nat.log 2 n + 1) + k * (2 * Nat.log 2 n + 3) := by
        rw [jumpPreprocessCost_eq, jumpQueryCost_eq]
    _ = (n + 2 * k) * Nat.log 2 n + (n + 3 * k) := by ring

/-- Linear-scan branch upper bound: `alg3BottleneckPreprocCost n m k ≤ k * m` (`main.tex:395`). -/
theorem alg3BottleneckPreprocCost_le_km (n m k : ℕ) :
    alg3BottleneckPreprocCost n m k ≤ k * m := by
  unfold alg3BottleneckPreprocCost
  exact Nat.min_le_right _ _

/-- **All-edges complexity bound** (`main.tex:397, 404`): computing both tolerances of all `m`
edges for `k` pairs takes at most `m * α(m, n) + 5 * k * m = O(m α(m, n) + k m)` operations. -/
theorem alg3AllEdgesCost_le (n m k : ℕ) :
    alg3AllEdgesCost n m k ≤ m * Nat.inverseAckermannTwo m n + 5 * k * m := by
  unfold alg3AllEdgesCost alg3TotalPreprocCost alg3MultiQueryCost alg3QueryCost
  have h1 := alg3BottleneckPreprocCost_le_km n m k
  have h2 : k * m + m * (k * 4) = 5 * k * m := by ring
  omega

/-- Exponential lower bound on the diagonal Ackermann hierarchy: `2 ^ k ≤ Nat.ackermann k 1`. -/
theorem two_pow_le_ackermann_one : ∀ k : ℕ, 2 ^ k ≤ Nat.ackermann k 1
  | 0 => by simp [Nat.ackermann_zero]
  | 1 => by rw [Nat.ackermann_one]; norm_num
  | 2 => by rw [Nat.ackermann_two]; norm_num
  | k + 3 => by
    have ih := two_pow_le_ackermann_one (k + 2)
    have hstep : Nat.ackermann (k + 3) 1 =
        Nat.ackermann (k + 2) (Nat.ackermann (k + 2) 1) := by
      rw [Nat.ackermann_succ, Function.iterate_succ_apply', Function.iterate_one]
    have hge1 : 2 * Nat.ackermann (k + 2) 1 + 1 ≤
        Nat.ackermann (k + 2) (Nat.ackermann (k + 2) 1) := by
      rw [← Nat.ackermann_one]
      exact Nat.ackermann_monotone_left _ (by omega)
    rw [hstep, Nat.pow_succ']
    omega

/-- **Little-o separation `α(n) = o(log n)`**: for every constant `C`, `C * α(n) ≤ Nat.log 2 n`
for all sufficiently large `n`. -/
theorem inverseAckermann_o_log (C : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C * Nat.inverseAckermann n ≤ Nat.log 2 n := by
  have hex_k : ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → C * (k + 1) + 1 ≤ 2 ^ k := by
    refine ⟨C + 5, fun k hk ↦ ?_⟩
    have hsq : ∀ j : ℕ, (j + 5) * (j + 6) + 1 ≤ 2 ^ (j + 5) := by
      intro j
      induction j with
      | zero => norm_num
      | succ j ihj =>
        have hlin : 2 * (j + 6) ≤ (j + 5) * (j + 6) + 1 := by nlinarith
        rw [show j + 1 + 5 = (j + 5) + 1 by omega, Nat.pow_succ']
        nlinarith
    have h2 := hsq (k - 5)
    have hsub5 : k - 5 + 5 = k := by omega
    have hsub6 : k - 5 + 6 = k + 1 := by omega
    rw [hsub5, hsub6] at h2
    have hCk : C ≤ k := by omega
    have hmul : C * (k + 1) ≤ k * (k + 1) := Nat.mul_le_mul_right _ hCk
    omega
  obtain ⟨k₀, hk₀⟩ := hex_k
  refine ⟨2 ^ (Nat.ackermann k₀ 1), fun n hn ↦ ?_⟩
  have hlog_ge : Nat.ackermann k₀ 1 ≤ Nat.log 2 n := by
    rw [Nat.le_log_iff_pow_le (by norm_num) (by
      have hpos : 0 < 2 ^ (Nat.ackermann k₀ 1) := Nat.pos_of_ne_zero (by positivity)
      omega)]
    exact hn
  have hα_gt : k₀ < Nat.inverseAckermann n := by
    by_contra hle
    push Not at hle
    have hk₀_pos : 1 ≤ k₀ := by
      have := Nat.one_le_inverseAckermann n
      omega
    have hlt := (Nat.inverseAckermann_le_iff hk₀_pos).mp hle
    omega
  set k := Nat.inverseAckermann n - 1
  have hk_ge : k₀ ≤ k := by omega
  have hα_eq : Nat.inverseAckermann n = k + 1 := by
    have := Nat.one_le_inverseAckermann n; omega
  have hnot_le : ¬Nat.inverseAckermann n ≤ k := by omega
  have hlog_lb : Nat.ackermann k 1 ≤ Nat.log 2 n + 1 := by
    by_cases hk1 : 1 ≤ k
    · rw [Nat.inverseAckermann_le_iff hk1] at hnot_le
      omega
    · have hk0 : k = 0 := by omega
      rw [hk0, Nat.ackermann_zero]
      have h2 : 2 ^ 1 ≤ n := by
        calc 2 ^ 1 ≤ 2 ^ (Nat.ackermann k₀ 1) :=
              Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt (Nat.lt_ackermann k₀ 1))
          _ ≤ n := hn
      have : 1 ≤ Nat.log 2 n :=
        (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr h2
      omega
  have hpow := two_pow_le_ackermann_one k
  have hC_bound := hk₀ k hk_ge
  rw [hα_eq]
  omega

/-- **Asymptotic improvement over Ramaswamy–Orlin–Chakravarty** (`main.tex:398, 404`):
for any sparse edge-density factor `D ≥ 1` (`m ≤ D * n`) and any speedup factor `C ≥ 1`, there
exists `N` such that for all `n ≥ N` and all `m ≤ D * n`, single-pair all-edges Algorithm 3
strictly beats `O(m + n log n)` by a factor of `C`:
`C * alg3AllEdgesCost n m 1 ≤ m + n * Nat.log 2 n`. -/
theorem alg3_improves_ROC_sparse (D C : ℕ) :
    ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → m ≤ D * n →
      C * alg3AllEdgesCost n m 1 ≤ m + n * Nat.log 2 n := by
  obtain ⟨N₀, hN₀⟩ := inverseAckermann_o_log (C * D * 6)
  refine ⟨max N₀ 1, fun n m hn hm ↦ ?_⟩
  have hN : N₀ ≤ n := (le_max_left N₀ 1).trans hn
  have hα_o : C * D * 6 * Nat.inverseAckermann n ≤ Nat.log 2 n := hN₀ n hN
  have hα_two : Nat.inverseAckermannTwo m n ≤ Nat.inverseAckermann n :=
    Nat.inverseAckermannTwo_le_inverseAckermann m n
  have hα_pos : 1 ≤ Nat.inverseAckermann n := Nat.one_le_inverseAckermann n
  have hcost := alg3AllEdgesCost_le n m 1
  have hcost' : alg3AllEdgesCost n m 1 ≤ 6 * m * Nat.inverseAckermann n := by
    have h1 : m * Nat.inverseAckermannTwo m n ≤ m * Nat.inverseAckermann n :=
      Nat.mul_le_mul_left m hα_two
    have h2 : 5 * 1 * m ≤ 5 * m * Nat.inverseAckermann n := by nlinarith
    nlinarith
  have hmul : C * alg3AllEdgesCost n m 1 ≤ n * Nat.log 2 n := by
    calc C * alg3AllEdgesCost n m 1
        ≤ C * (6 * m * Nat.inverseAckermann n) := Nat.mul_le_mul_left C hcost'
      _ = m * (C * 6 * Nat.inverseAckermann n) := by ring
      _ ≤ (D * n) * (C * 6 * Nat.inverseAckermann n) := Nat.mul_le_mul_right _ hm
      _ = n * (C * D * 6 * Nat.inverseAckermann n) := by ring
      _ ≤ n * Nat.log 2 n := Nat.mul_le_mul_left n hα_o
  omega

end ComplexityAndAsymptotics

end Papers.arxiv_2408_09443
