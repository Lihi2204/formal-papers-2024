module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo A. Akitaya, Ahmad Biniaz, Erik D.
   Demaine, Linda Kleist, Frederick Stock, Csaba D. Tóth, "Minimum Plane Bichromatic Spanning
   Trees", arXiv:2409.11614, https://arxiv.org/abs/2409.11614. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11614.Defs

import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import PaperLib.Geometry.Euclidean.AnnulusTrilateration

/-!
# Crossing Patterns in Euclidean Minimum Bichromatic Spanning Trees

This module formalizes Section 3 (`\label{com-sec}`, `main.tex:426-538`) of Akitaya, Biniaz,
Demaine, Kleist, Stock, and Tóth, *Minimum Plane Bichromatic Spanning Trees* (`arXiv:2409.11614`):

## Main definitions

* `OnSideOfEdge`: membership in the `a`-component of `T \ {s(a, b)}` for an edge `s(a, b)` of `T`.
* `IsShortestEdgePath`: the unique shortest path $\delta(e_1, e_2)$ between two distinct edges of a
  tree (`main.tex:433`).

## Main results

* `minBST_crossing_path_endpoints_diff_color`, `minBST_crossing_sides_diff_color`: **Lemma 5**
  (`\label{endpoint-lemma}`, `main.tex:442-449`): for any two crossing edges $e_1, e_2$ in a
  MinBST, the endpoints of $\delta(e_1, e_2)$ have different colors.
* `isQuasiPlane_of_isMinBST`: **Theorem 2** (`\label{three-planar}`, `main.tex:465-488`): every
  Euclidean MinBST on a general-position bichromatic point set is quasi-plane (no three pairwise
  crossing edges).
* `exists_closest_bichromatic_edge_of_isMinBST`, `closest_bichromatic_edge_crossing_free`,
  `exists_crossing_free_edge_of_isMinBST`: **Proposition 1** (`\label{pp:shortest-edge}`,
  `main.tex:496-504`).
* `crossingCount_le_of_isMinBST`, `crossingCount_le_prod_of_isMinBST`,
  `crossingCount_le_int_of_isMinBST`: upper bound of **Proposition 2** (`\label{pp:crossings}`,
  `main.tex:509-527`): at most $\lfloor n^2/4 \rfloor - n + 1 = (\lfloor n/2 \rfloor - 1)(\lceil n/2
  \rceil - 1)$ crossings.
* `edgeCrossingCount_le_of_isMinBST`: upper bound of **Proposition 3**
  (`\label{pp:localcrossings}`, `main.tex:530-537`): every edge crosses at most $n - 3$ others.
-/

public section

open SimpleGraph Set

namespace Papers.arxiv_2409_11614

/-! ### Tree Edge Separation and Shortest Path Between Edges -/

section TreeSeparation

variable {V : Type*}

/-- Vertex `x` lies on the `a`-side of edge `s(a, b)` in graph `T`, i.e., `x` is reachable from
`a` after deleting edge `s(a, b)`. -/
def OnSideOfEdge (T : SimpleGraph V) (a b x : V) : Prop :=
  (T.deleteEdges {s(a, b)}).Reachable x a

/-- Characterization of `OnSideOfEdge`. -/
theorem onSideOfEdge_iff {T : SimpleGraph V} {a b x : V} :
    OnSideOfEdge T a b x ↔ (T.deleteEdges {s(a, b)}).Reachable x a :=
  Iff.rfl

/-- Endpoint `a` always lies on its own side of `s(a, b)`. -/
theorem onSideOfEdge_self (T : SimpleGraph V) (a b : V) : OnSideOfEdge T a b a :=
  SimpleGraph.Reachable.refl a

/-- In a tree, the two endpoints of an edge `s(a, b)` lie on opposite sides of `s(a, b)`. -/
theorem not_onSideOfEdge_other {T : SimpleGraph V} (hT : T.IsTree) {a b : V} (hab : T.Adj a b) :
    ¬ OnSideOfEdge T a b b := by
  classical
  rintro ⟨w⟩
  let q := w.toPath
  have hsub : T.deleteEdges {s(a, b)} ≤ T := SimpleGraph.deleteEdges_le _
  let qT : T.Walk b a := q.1.mapLe hsub
  have hqT_path : qT.IsPath := q.2.mapLe hsub
  have hnot_mem : s(a, b) ∉ qT.edges := by
    intro hmem
    have hmem' : s(a, b) ∈ q.1.edges := by simpa [qT] using hmem
    have hadj : (T.deleteEdges {s(a, b)}).Adj a b := q.1.edges_subset_edgeSet hmem'
    simp at hadj
  have he_path : (SimpleGraph.Walk.cons hab.symm SimpleGraph.Walk.nil).IsPath :=
    SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hab.ne.symm])
  have heq : qT = SimpleGraph.Walk.cons hab.symm SimpleGraph.Walk.nil :=
    (hT.existsUnique_path b a).unique hqT_path he_path
  have hmem : s(a, b) ∈ qT.edges := by
    rw [heq]; simp [Sym2.eq_swap]
  exact hnot_mem hmem

/-- In a tree, every vertex lies on the `a`-side or the `b`-side of any edge `s(a, b)`. -/
theorem onSideOfEdge_or {T : SimpleGraph V} (hT : T.IsTree) {a b : V} (hab : T.Adj a b) (x : V) :
    OnSideOfEdge T a b x ∨ OnSideOfEdge T b a x := by
  classical
  let T₁ := T.deleteEdges {s(a, b)}
  obtain ⟨p⟩ := hT.connected x a
  let q := p.toPath
  by_cases he : s(a, b) ∈ q.1.edges
  · have hb_supp : b ∈ q.1.support :=
      SimpleGraph.Walk.fst_mem_support_of_mem_edges _ (by rwa [Sym2.eq_swap])
    let q1 := q.1.takeUntil b hb_supp
    have hnot_e : s(a, b) ∉ q1.edges := by
      intro hmem1
      have ha_in_q1 : a ∈ q1.support :=
        SimpleGraph.Walk.fst_mem_support_of_mem_edges _ hmem1
      have hq_eq : q1.append (q.1.dropUntil b hb_supp) = q.1 :=
        SimpleGraph.Walk.take_spec q.1 hb_supp
      have hnodup : q.1.support.Nodup := q.2.support_nodup
      have hsupp_eq := congrArg SimpleGraph.Walk.support hq_eq
      rw [SimpleGraph.Walk.support_append] at hsupp_eq
      have ha_tail : a ∈ (q.1.dropUntil b hb_supp).support.tail := by
        cases hd : q.1.dropUntil b hb_supp with
        | nil => exact (hab.ne rfl).elim
        | cons _ rest => exact SimpleGraph.Walk.end_mem_support rest
      rw [← hsupp_eq] at hnodup
      exact (List.nodup_append.mp hnodup).2.2 a ha_in_q1 a ha_tail rfl
    right
    rw [onSideOfEdge_iff, Sym2.eq_swap]
    exact ⟨q1.transfer T₁ fun e' he' ↦ by
      have heT : e' ∈ T.edgeSet := q1.edges_subset_edgeSet he'
      have hne' : e' ≠ s(a, b) := fun h ↦ hnot_e (h ▸ he')
      simpa [T₁, SimpleGraph.edgeSet_deleteEdges] using And.intro heT hne'⟩
  · left
    exact ⟨q.1.transfer T₁ fun e' he' ↦ by
      have heT : e' ∈ T.edgeSet := q.1.edges_subset_edgeSet he'
      have hne' : e' ≠ s(a, b) := fun h ↦ he (h ▸ he')
      simpa [T₁, SimpleGraph.edgeSet_deleteEdges] using And.intro heT hne'⟩

/-- In a tree, lying on the `a`-side of `s(a, b)` is equivalent to not lying on the `b`-side. -/
theorem onSideOfEdge_iff_not_symm {T : SimpleGraph V} (hT : T.IsTree) {a b : V} (hab : T.Adj a b)
    (x : V) : OnSideOfEdge T a b x ↔ ¬ OnSideOfEdge T b a x := by
  constructor
  · intro ha hb
    rw [onSideOfEdge_iff, Sym2.eq_swap] at hb
    exact not_onSideOfEdge_other hT hab (hb.symm.trans ha)
  · intro hnot
    exact (onSideOfEdge_or hT hab x).resolve_right hnot

/-- Endpoints of any edge distinct from `s(a, b)` lie on the same side of `s(a, b)`. -/
theorem onSideOfEdge_of_adj {T : SimpleGraph V} {a b u v : V}
    (huv : T.Adj u v) (hne : s(u, v) ≠ s(a, b)) :
    OnSideOfEdge T a b u ↔ OnSideOfEdge T a b v := by
  have hadj : (T.deleteEdges {s(a, b)}).Adj u v := by
    rw [SimpleGraph.deleteEdges_adj]; exact ⟨huv, hne⟩
  exact ⟨fun hu ↦ hadj.symm.reachable.trans hu, fun hv ↦ hadj.reachable.trans hv⟩

/-- Any path between vertices on opposite sides of `s(a, b)` must traverse `s(a, b)`. -/
theorem mem_edges_of_opposite_sides {T : SimpleGraph V} (hT : T.IsTree) {a b u v : V}
    (hab : T.Adj a b) (hu : OnSideOfEdge T a b u) (hv : OnSideOfEdge T b a v)
    (p : T.Walk u v) : s(a, b) ∈ p.edges := by
  by_contra hnot
  have hreach : (T.deleteEdges {s(a, b)}).Reachable u v :=
    ⟨p.transfer _ fun e he ↦ by
      have heT : e ∈ T.edgeSet := p.edges_subset_edgeSet he
      have hne : e ≠ s(a, b) := fun h ↦ hnot (h ▸ he)
      simpa [SimpleGraph.edgeSet_deleteEdges] using And.intro heT hne⟩
  rw [onSideOfEdge_iff, Sym2.eq_swap] at hv
  exact not_onSideOfEdge_other hT hab (hv.symm.trans (hreach.symm.trans hu))

/-- A path `p` from `a₁` to `a₂` in `T` is the shortest path $\delta(e_1, e_2)$ between edges
$e_1 = (a_1, b_1)$ and $e_2 = (a_2, b_2)$ if `p` is a path avoiding both $e_1$ and $e_2$
(`main.tex:433`). -/
def IsShortestEdgePath (T : SimpleGraph V) (a₁ b₁ a₂ b₂ : V) (p : T.Walk a₁ a₂) : Prop :=
  p.IsPath ∧ s(a₁, b₁) ∉ p.edges ∧ s(a₂, b₂) ∉ p.edges

/-- Characterization of `IsShortestEdgePath`. -/
theorem isShortestEdgePath_iff {T : SimpleGraph V} {a₁ b₁ a₂ b₂ : V} {p : T.Walk a₁ a₂} :
    IsShortestEdgePath T a₁ b₁ a₂ b₂ p ↔
      p.IsPath ∧ s(a₁, b₁) ∉ p.edges ∧ s(a₂, b₂) ∉ p.edges :=
  Iff.rfl

/-- If `p` is the shortest edge path between `(a₁, b₁)` and `(a₂, b₂)`, then `a₂` lies on the
`a₁`-side of `(a₁, b₁)` and `a₁` lies on the `a₂`-side of `(a₂, b₂)`. -/
theorem onSideOfEdge_of_isShortestEdgePath {T : SimpleGraph V} {a₁ b₁ a₂ b₂ : V}
    {p : T.Walk a₁ a₂} (hp : IsShortestEdgePath T a₁ b₁ a₂ b₂ p) :
    OnSideOfEdge T a₁ b₁ a₂ ∧ OnSideOfEdge T a₂ b₂ a₁ := by
  have hparts := isShortestEdgePath_iff.mp hp
  constructor
  · exact ⟨(p.transfer (T.deleteEdges {s(a₁, b₁)}) fun e he ↦ by
      have heT : e ∈ T.edgeSet := p.edges_subset_edgeSet he
      have hne : e ≠ s(a₁, b₁) := fun h ↦ hparts.2.1 (h ▸ he)
      simpa [SimpleGraph.edgeSet_deleteEdges] using And.intro heT hne).reverse⟩
  · exact ⟨p.transfer (T.deleteEdges {s(a₂, b₂)}) fun e he ↦ by
      have heT : e ∈ T.edgeSet := p.edges_subset_edgeSet he
      have hne : e ≠ s(a₂, b₂) := fun h ↦ hparts.2.2 (h ▸ he)
      simpa [SimpleGraph.edgeSet_deleteEdges] using And.intro heT hne⟩

end TreeSeparation

/-! ### Private Helpers for Edge Swaps and Elementary 3-Crossing Inequality -/

section CrossingHelpers

private lemma not_adj_of_not_reachable {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : ¬ G.Reachable u v) : ¬ G.Adj u v :=
  fun hadj ↦ h hadj.reachable

private lemma not_reachable_of_cut {V : Type*} {G : SimpleGraph V} (U : Set V)
    (hcut : ∀ x y : V, G.Adj x y → (x ∈ U ↔ y ∈ U)) {u v : V} (hu : u ∈ U) (hv : v ∉ U) :
    ¬ G.Reachable u v := by
  rintro ⟨w⟩
  have haux : ∀ {x y : V}, G.Walk x y → x ∈ U → y ∈ U := by
    intro x y p
    induction p with
    | nil => exact id
    | @cons r s _ hrs _ ih => intro hr; exact ih ((hcut r s hrs).mp hr)
  exact hv (haux w hu)

private lemma dist_add_lt_of_planarCross_ne_zero_local {x y : EuclideanSpace ℝ (Fin 2)}
    (h : EuclideanGeometry.planarCross x y ≠ 0) :
    ‖x + y‖ < ‖x‖ + ‖y‖ := by
  have hnorm_sq : ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := fun z ↦ by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hid : (‖x‖ * ‖y‖) ^ 2 - (x 0 * y 0 + x 1 * y 1) ^ 2 =
      EuclideanGeometry.planarCross x y ^ 2 := by
    rw [mul_pow, hnorm_sq x, hnorm_sq y, EuclideanGeometry.planarCross_def]
    ring
  have hcross_pos : 0 < EuclideanGeometry.planarCross x y ^ 2 := sq_pos_of_ne_zero h
  have hdot_lt : x 0 * y 0 + x 1 * y 1 < ‖x‖ * ‖y‖ := by
    have hnn : 0 ≤ ‖x‖ * ‖y‖ := mul_nonneg (norm_nonneg x) (norm_nonneg y)
    nlinarith
  have hsum_sq : ‖x + y‖ ^ 2 < (‖x‖ + ‖y‖) ^ 2 := by
    rw [hnorm_sq (x + y), add_sq, hnorm_sq x, hnorm_sq y]
    simp only [PiLp.add_apply]
    nlinarith
  have hnn_sum : 0 ≤ ‖x‖ + ‖y‖ := add_nonneg (norm_nonneg x) (norm_nonneg y)
  nlinarith [norm_nonneg (x + y)]

private lemma dist_lt_via_crossing {a b c d p : EuclideanSpace ℝ (Fin 2)}
    (hacd : ¬ Collinear ℝ ({a, c, d} : Set (EuclideanSpace ℝ (Fin 2))))
    (hp_ab : p ∈ openSegment ℝ a b) (hp_cd : p ∈ openSegment ℝ c d) :
    dist a d < dist a p + dist p d := by
  rw [openSegment_eq_image] at hp_ab hp_cd
  obtain ⟨α, ⟨hα0, _⟩, hpα⟩ := hp_ab
  obtain ⟨β, ⟨_, hβ1⟩, hpβ⟩ := hp_cd
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hp_eq : α • (b - a) = (1 - β) • (c - a) + β • (d - a) := by
    have heq : (1 - α) • a + α • b = (1 - β) • c + β • d := hpα.trans hpβ.symm
    calc
      α • (b - a) = ((1 - α) • a + α • b) - a := by module
      _ = ((1 - β) • c + β • d) - a := by rw [heq]
      _ = (1 - β) • (c - a) + β • (d - a) := by module
  have hacd_cross : EuclideanGeometry.planarCross (c - a) (d - a) ≠ 0 :=
    (EuclideanGeometry.planarCross_ne_zero_iff_not_collinear a c d).mpr hacd
  have hcross_eq : EuclideanGeometry.planarCross (c - a) (d - c) =
      EuclideanGeometry.planarCross (c - a) (d - a) := by
    simp only [EuclideanGeometry.planarCross_def, PiLp.sub_apply]; ring
  have hbd_ac_cross : EuclideanGeometry.planarCross (b - a) (d - c) ≠ 0 := by
    intro hzero
    have hrel : α • (b - a) = (c - a) + β • (d - c) := by rw [hp_eq]; module
    have hc := congrArg (fun z ↦ EuclideanGeometry.planarCross z (d - c)) hrel
    rw [EuclideanGeometry.planarCross_smul_left, hzero, mul_zero,
      EuclideanGeometry.planarCross_add_left, EuclideanGeometry.planarCross_smul_left,
      EuclideanGeometry.planarCross_self, mul_zero, add_zero, hcross_eq] at hc
    exact hacd_cross hc.symm
  have hap : a - p = (-α) • (b - a) := by rw [← hpα]; module
  have hpd : p - d = (-(1 - β)) • (d - c) := by rw [← hpβ]; module
  have hcr : EuclideanGeometry.planarCross (a - p) (p - d) ≠ 0 := by
    rw [hap, hpd, EuclideanGeometry.planarCross_smul_left, EuclideanGeometry.planarCross_smul_right]
    exact mul_ne_zero (neg_ne_zero.mpr hα0.ne')
      (mul_ne_zero (neg_ne_zero.mpr h1β.ne') hbd_ac_cross)
  rw [show dist a d = ‖(a - p) + (p - d)‖ by rw [dist_eq_norm]; congr 1; abel,
    dist_eq_norm, dist_eq_norm]
  exact dist_add_lt_of_planarCross_ne_zero_local hcr

private lemma openSegment_two_points_order {a b p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ openSegment ℝ a b) (hq : q ∈ openSegment ℝ a b) :
    dist a p + dist p q + dist q b = dist a b ∨
      dist a q + dist q p + dist p b = dist a b := by
  rw [openSegment_eq_image] at hp hq
  obtain ⟨α, ⟨hα0, hα1⟩, hpα⟩ := hp
  obtain ⟨β, ⟨hβ0, hβ1⟩, hqβ⟩ := hq
  have hap : dist a p = α * dist a b := by
    rw [dist_eq_norm, dist_eq_norm, ← hpα, show a - ((1 - α) • a + α • b) = α • (a - b) by module,
      norm_smul, Real.norm_of_nonneg hα0.le]
  have haq : dist a q = β * dist a b := by
    rw [dist_eq_norm, dist_eq_norm, ← hqβ, show a - ((1 - β) • a + β • b) = β • (a - b) by module,
      norm_smul, Real.norm_of_nonneg hβ0.le]
  have hpb : dist p b = (1 - α) * dist a b := by
    rw [dist_eq_norm, dist_eq_norm, ← hpα,
      show (1 - α) • a + α • b - b = (1 - α) • (a - b) by module,
      norm_smul, Real.norm_of_nonneg (sub_pos.mpr hα1).le]
  have hqb : dist q b = (1 - β) * dist a b := by
    rw [dist_eq_norm, dist_eq_norm, ← hqβ,
      show (1 - β) • a + β • b - b = (1 - β) • (a - b) by module,
      norm_smul, Real.norm_of_nonneg (sub_pos.mpr hβ1).le]
  have hpq : dist p q = |β - α| * dist a b := by
    rw [dist_eq_norm, dist_eq_norm, ← hpα, ← hqβ,
      show ((1 - α) • a + α • b) - ((1 - β) • a + β • b) = (β - α) • (a - b) by module,
      norm_smul, Real.norm_eq_abs]
  rcases le_total α β with hle | hle
  · left
    rw [hap, hpq, hqb, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
  · right
    rw [haq, dist_comm q p, hpq, hpb, abs_of_nonpos (sub_nonpos.mpr hle)]; ring

private lemma dist_lt_three_step {r₁ b₁ r₂ b₂ r₃ b₃ p₁₂ p₂₃ : EuclideanSpace ℝ (Fin 2)}
    (hnc₁₂ : ¬ Collinear ℝ ({r₁, r₂, b₂} : Set (EuclideanSpace ℝ (Fin 2))))
    (hnc₁₃ : ¬ Collinear ℝ ({r₁, r₃, b₃} : Set (EuclideanSpace ℝ (Fin 2))))
    (hp12_1 : p₁₂ ∈ openSegment ℝ r₁ b₁) (hp12_2 : p₁₂ ∈ openSegment ℝ r₂ b₂)
    (hp23_2 : p₂₃ ∈ openSegment ℝ r₂ b₂) (hp23_3 : p₂₃ ∈ openSegment ℝ r₃ b₃) :
    dist r₁ b₃ < dist r₁ p₁₂ + dist p₁₂ p₂₃ + dist p₂₃ b₃ := by
  by_cases heq : p₁₂ = p₂₃
  · subst heq
    have hlt := dist_lt_via_crossing hnc₁₃ hp12_1 hp23_3
    linarith [dist_self p₁₂]
  · rw [openSegment_eq_image] at hp12_2 hp23_2
    obtain ⟨s₁, _, hs₁⟩ := hp12_2
    obtain ⟨s₂, _, hs₂⟩ := hp23_2
    have hs_ne : s₂ - s₁ ≠ 0 := by
      intro h0
      have hs_eq : s₁ = s₂ := by linarith
      exact heq (hs₁.symm.trans (by rw [hs_eq]; exact hs₂))
    have hdiff : p₂₃ - p₁₂ = (s₂ - s₁) • (b₂ - r₂) := by rw [← hs₁, ← hs₂]; module
    have hvec : p₁₂ - r₁ = (r₂ - r₁) + s₁ • (b₂ - r₂) := by rw [← hs₁]; module
    have hcr0 : EuclideanGeometry.planarCross (r₂ - r₁) (b₂ - r₁) ≠ 0 :=
      (EuclideanGeometry.planarCross_ne_zero_iff_not_collinear r₁ r₂ b₂).mpr hnc₁₂
    have hcr_eq : EuclideanGeometry.planarCross (r₂ - r₁) (b₂ - r₂) =
        EuclideanGeometry.planarCross (r₂ - r₁) (b₂ - r₁) := by
      simp only [EuclideanGeometry.planarCross_def, PiLp.sub_apply]; ring
    have hcr : EuclideanGeometry.planarCross (r₁ - p₁₂) (p₁₂ - p₂₃) ≠ 0 := by
      have hneg : EuclideanGeometry.planarCross (r₁ - p₁₂) (p₁₂ - p₂₃) =
          EuclideanGeometry.planarCross (p₁₂ - r₁) (p₂₃ - p₁₂) := by
        simp only [EuclideanGeometry.planarCross_def, PiLp.sub_apply]; ring
      rw [hneg, hvec, hdiff, EuclideanGeometry.planarCross_smul_right,
        EuclideanGeometry.planarCross_add_left, EuclideanGeometry.planarCross_smul_left,
        EuclideanGeometry.planarCross_self, mul_zero, add_zero, hcr_eq]
      exact mul_ne_zero hs_ne hcr0
    have hlt1 : dist r₁ p₂₃ < dist r₁ p₁₂ + dist p₁₂ p₂₃ := by
      rw [show dist r₁ p₂₃ = ‖(r₁ - p₁₂) + (p₁₂ - p₂₃)‖ by rw [dist_eq_norm]; congr 1; abel,
        dist_eq_norm, dist_eq_norm]
      exact dist_add_lt_of_planarCross_ne_zero_local hcr
    linarith [dist_triangle r₁ p₂₃ b₃]

/-- Elementary 3-crossing matching inequality (replaces the citation to Biniaz–Maheshwari–Smid
2021 in Theorem 2, `main.tex:478`): if three segments $(r_1, b_1), (r_2, b_2), (r_3, b_3)$ in
general position pairwise cross, then the cyclic rematching $(r_1, b_3), (r_3, b_2), (r_2, b_1)$
has strictly smaller total Euclidean length. -/
private lemma three_pairwise_crossing_matching_lt {V : Type*}
    {pos : V → EuclideanSpace ℝ (Fin 2)} (hp : EuclideanSpace.InGeneralPosition pos)
    {r₁ b₁ r₂ b₂ r₃ b₃ : V}
    (h₁ : r₁ ≠ b₁) (h₂ : r₂ ≠ b₂) (h₃ : r₃ ≠ b₃)
    (h12 : EdgesCross pos s(r₁, b₁) s(r₂, b₂))
    (h23 : EdgesCross pos s(r₂, b₂) s(r₃, b₃))
    (h31 : EdgesCross pos s(r₃, b₃) s(r₁, b₁)) :
    dist (pos r₁) (pos b₃) + dist (pos r₃) (pos b₂) + dist (pos r₂) (pos b₁) <
      dist (pos r₁) (pos b₁) + dist (pos r₂) (pos b₂) + dist (pos r₃) (pos b₃) := by
  obtain ⟨hr12, hr1b2, hb1r2, hb12⟩ := h12.disjoint_endpoints_of_inGeneralPosition hp h₁ h₂
  obtain ⟨hr23, hr2b3, hb2r3, hb23⟩ := h23.disjoint_endpoints_of_inGeneralPosition hp h₂ h₃
  obtain ⟨hr31, hr3b1, hb3r1, hb31⟩ := h31.disjoint_endpoints_of_inGeneralPosition hp h₃ h₁
  obtain ⟨_, p₁₂, hp12_1, hp12_2⟩ := edgesCross_iff.mp h12
  obtain ⟨_, p₂₃, hp23_2, hp23_3⟩ := edgesCross_iff.mp h23
  obtain ⟨_, p₃₁, hp31_3, hp31_1⟩ := edgesCross_iff.mp h31
  rw [edgeOpenSegment_mk] at hp12_1 hp12_2 hp23_2 hp23_3 hp31_3 hp31_1
  have hnc13 : ¬ Collinear ℝ ({pos r₁, pos r₃, pos b₃} : Set _) :=
    inGeneralPosition_not_collinear hp hr31.symm hb3r1.symm h₃
  have hnc32 : ¬ Collinear ℝ ({pos r₃, pos r₂, pos b₂} : Set _) :=
    inGeneralPosition_not_collinear hp hr23.symm hb2r3.symm h₂
  have hnc21 : ¬ Collinear ℝ ({pos r₂, pos r₁, pos b₁} : Set _) :=
    inGeneralPosition_not_collinear hp hr12.symm hb1r2.symm h₁
  have hnc12 : ¬ Collinear ℝ ({pos r₁, pos r₂, pos b₂} : Set _) :=
    inGeneralPosition_not_collinear hp hr12 hr1b2 h₂
  have hlt13 : dist (pos r₁) (pos b₃) < dist (pos r₁) p₃₁ + dist p₃₁ (pos b₃) :=
    dist_lt_via_crossing hnc13 hp31_1 hp31_3
  have hlt32 : dist (pos r₃) (pos b₂) < dist (pos r₃) p₂₃ + dist p₂₃ (pos b₂) :=
    dist_lt_via_crossing hnc32 hp23_3 hp23_2
  have hlt21 : dist (pos r₂) (pos b₁) < dist (pos r₂) p₁₂ + dist p₁₂ (pos b₁) :=
    dist_lt_via_crossing hnc21 hp12_2 hp12_1
  have hord1 := openSegment_two_points_order hp31_1 hp12_1
  have hord2 := openSegment_two_points_order hp12_2 hp23_2
  have hord3 := openSegment_two_points_order hp23_3 hp31_3
  have hx_tri : dist p₃₁ p₁₂ ≤ dist p₁₂ p₂₃ + dist p₂₃ p₃₁ := by
    rw [dist_comm p₃₁ p₁₂]; exact dist_triangle p₁₂ p₂₃ p₃₁
  have hy_tri : dist p₁₂ p₂₃ ≤ dist p₂₃ p₃₁ + dist p₃₁ p₁₂ := by
    rw [dist_comm p₁₂ p₂₃]; exact dist_triangle p₂₃ p₃₁ p₁₂
  have hz_tri : dist p₂₃ p₃₁ ≤ dist p₃₁ p₁₂ + dist p₁₂ p₂₃ := by
    rw [dist_comm p₂₃ p₃₁]; exact dist_triangle p₃₁ p₁₂ p₂₃
  have hdn1 : 0 ≤ dist p₃₁ p₁₂ := dist_nonneg
  have hdn2 : 0 ≤ dist p₁₂ p₂₃ := dist_nonneg
  have hdn3 : 0 ≤ dist p₂₃ p₃₁ := dist_nonneg
  have h3_1 : dist (pos r₁) (pos b₃) ≤ dist (pos r₁) p₁₂ + dist p₁₂ p₂₃ + dist p₂₃ (pos b₃) := by
    linarith [dist_triangle (pos r₁) p₂₃ (pos b₃), dist_triangle (pos r₁) p₁₂ p₂₃]
  have h3_2 : dist (pos r₃) (pos b₂) ≤ dist (pos r₃) p₃₁ + dist p₃₁ p₁₂ + dist p₁₂ (pos b₂) := by
    linarith [dist_triangle (pos r₃) p₁₂ (pos b₂), dist_triangle (pos r₃) p₃₁ p₁₂]
  have h3_3 : dist (pos r₂) (pos b₁) ≤ dist (pos r₂) p₂₃ + dist p₂₃ p₃₁ + dist p₃₁ (pos b₁) := by
    linarith [dist_triangle (pos r₂) p₃₁ (pos b₁), dist_triangle (pos r₂) p₂₃ p₃₁]
  have h3_1_lt : dist (pos r₁) (pos b₃) < dist (pos r₁) p₁₂ + dist p₁₂ p₂₃ + dist p₂₃ (pos b₃) :=
    dist_lt_three_step hnc12 hnc13 hp12_1 hp12_2 hp23_2 hp23_3
  rcases hord1 with hA1 | hB1 <;> rcases hord2 with hA2 | hB2 <;> rcases hord3 with hA3 | hB3
  · -- (A₁, A₂, A₃)
    linarith
  · -- (A₁, A₂, B₃)
    rw [dist_comm p₃₁ p₂₃] at hB3
    have htri_r3 : dist (pos r₃) p₂₃ ≤ dist (pos r₃) p₃₁ + dist p₂₃ p₃₁ := by
      rw [dist_comm p₂₃ p₃₁]; exact dist_triangle (pos r₃) p₃₁ p₂₃
    have htri_b3 : dist p₃₁ (pos b₃) ≤ dist p₂₃ p₃₁ + dist p₂₃ (pos b₃) := by
      rw [dist_comm p₂₃ p₃₁]; exact dist_triangle p₃₁ p₂₃ (pos b₃)
    linarith
  · -- (A₁, B₂, A₃)
    rw [dist_comm p₂₃ p₁₂] at hB2
    have htri_r2 : dist (pos r₂) p₁₂ ≤ dist (pos r₂) p₂₃ + dist p₁₂ p₂₃ := by
      rw [dist_comm p₁₂ p₂₃]; exact dist_triangle (pos r₂) p₂₃ p₁₂
    have htri_b2 : dist p₂₃ (pos b₂) ≤ dist p₁₂ p₂₃ + dist p₁₂ (pos b₂) := by
      rw [dist_comm p₁₂ p₂₃]; exact dist_triangle p₂₃ p₁₂ (pos b₂)
    linarith
  · -- (A₁, B₂, B₃): use hlt21 + h3_1 + h3_2? Check: h3_1 uses y, hlt21 uses 0? No:
    -- Route: r₁ → p₃₁ → b₃ (strict via p₃₁: r₁-p₃₁ + p₃₁-p₂₃ + p₂₃-b₃ = s_r1 + z + s_b3),
    -- r₃ → p₃₁ → p₁₂ → b₂ (s_r3 + x + s_b2),
    -- r₂ → p₂₃ → p₁₂ → b₁ = r₂ → p₁₂ → b₁ (via p₁₂: s_r2 + y + s_b1)!
    rw [dist_comm p₂₃ p₁₂] at hB2
    rw [dist_comm p₃₁ p₂₃] at hB3
    have htri_b3 : dist p₃₁ (pos b₃) ≤ dist p₂₃ p₃₁ + dist p₂₃ (pos b₃) := by
      rw [dist_comm p₂₃ p₃₁]; exact dist_triangle p₃₁ p₂₃ (pos b₃)
    have htri_r2 : dist (pos r₂) p₁₂ ≤ dist (pos r₂) p₂₃ + dist p₁₂ p₂₃ := by
      rw [dist_comm p₁₂ p₂₃]; exact dist_triangle (pos r₂) p₂₃ p₁₂
    linarith
  · -- (B₁, A₂, A₃)
    rw [dist_comm p₁₂ p₃₁] at hB1
    have htri_r1 : dist (pos r₁) p₃₁ ≤ dist (pos r₁) p₁₂ + dist p₃₁ p₁₂ := by
      rw [dist_comm p₃₁ p₁₂]; exact dist_triangle (pos r₁) p₁₂ p₃₁
    have htri_b1 : dist p₁₂ (pos b₁) ≤ dist p₃₁ p₁₂ + dist p₃₁ (pos b₁) := by
      rw [dist_comm p₃₁ p₁₂]; exact dist_triangle p₁₂ p₃₁ (pos b₁)
    linarith
  · -- (B₁, A₂, B₃)
    rw [dist_comm p₁₂ p₃₁] at hB1
    rw [dist_comm p₃₁ p₂₃] at hB3
    have htri_r3 : dist (pos r₃) p₂₃ ≤ dist (pos r₃) p₃₁ + dist p₂₃ p₃₁ := by
      rw [dist_comm p₂₃ p₃₁]; exact dist_triangle (pos r₃) p₃₁ p₂₃
    have htri_b1 : dist p₁₂ (pos b₁) ≤ dist p₃₁ p₁₂ + dist p₃₁ (pos b₁) := by
      rw [dist_comm p₃₁ p₁₂]; exact dist_triangle p₁₂ p₃₁ (pos b₁)
    linarith
  · -- (B₁, B₂, A₃)
    rw [dist_comm p₁₂ p₃₁] at hB1
    rw [dist_comm p₂₃ p₁₂] at hB2
    have htri_r1 : dist (pos r₁) p₃₁ ≤ dist (pos r₁) p₁₂ + dist p₃₁ p₁₂ := by
      rw [dist_comm p₃₁ p₁₂]; exact dist_triangle (pos r₁) p₁₂ p₃₁
    have htri_b2 : dist p₂₃ (pos b₂) ≤ dist p₁₂ p₂₃ + dist p₁₂ (pos b₂) := by
      rw [dist_comm p₁₂ p₂₃]; exact dist_triangle p₂₃ p₁₂ (pos b₂)
    linarith
  · -- (B₁, B₂, B₃)
    rw [dist_comm p₁₂ p₃₁] at hB1
    rw [dist_comm p₂₃ p₁₂] at hB2
    rw [dist_comm p₃₁ p₂₃] at hB3
    linarith

end CrossingHelpers

/-! ### Lemma 5 and Theorem 2: Quasi-Planarity of MinBST -/

section QuasiPlanarity

variable {V : Type*}

/-- **Lemma 5 (`\label{endpoint-lemma}`, `main.tex:442-449`, side-of-edge form)**:
If two edges `(u₁, v₁)` and `(u₂, v₂)` of a MinBST `T` cross, and `u₂` lies on the `u₁`-side of
`(u₁, v₁)` while `u₁` lies on the `u₂`-side of `(u₂, v₂)`, then `u₁` and `u₂` have opposite colors.
-/
theorem minBST_crossing_sides_diff_color [Fintype V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {c : V → Bool} {T : SimpleGraph V}
    (hp : EuclideanSpace.InGeneralPosition pos) (hT : IsMinBST pos c T)
    {u₁ v₁ u₂ v₂ : V} (h₁ : T.Adj u₁ v₁) (h₂ : T.Adj u₂ v₂)
    (hcross : EdgesCross pos s(u₁, v₁) s(u₂, v₂))
    (hs1 : OnSideOfEdge T u₁ v₁ u₂) (hs2 : OnSideOfEdge T u₂ v₂ u₁) :
    c u₁ ≠ c u₂ := by
  intro hcol_eq
  have hT_min := isMinProperST_iff.mp (isMinBST_iff.mp hT)
  have hT_st := isProperSpanningTree_iff.mp hT_min.1
  have hT_tree : T.IsTree := hT_st.1
  have hT_prop : IsProperlyColored c T := hT_st.2
  have hc1 : c u₁ ≠ c v₁ := hT_prop.ne_color h₁
  have hc2 : c u₂ ≠ c v₂ := hT_prop.ne_color h₂
  have hc_v1_u2 : c v₁ ≠ c u₂ := fun h ↦ hc1 (hcol_eq.trans h.symm)
  have hc_u1_v2 : c u₁ ≠ c v₂ := fun h ↦ hc2 (hcol_eq.symm.trans h)
  obtain ⟨_, hu1v2, hv1u2, _⟩ :=
    hcross.disjoint_endpoints_of_inGeneralPosition hp h₁.ne h₂.ne
  -- Step 1: replace `e₁ = s(u₁, v₁)` with `s(v₁, u₂)`.
  let T₁ := (T.deleteEdges {s(u₁, v₁)}) ⊔ SimpleGraph.edge v₁ u₂
  have hon1 : ∀ p : T.Walk v₁ u₂, p.IsPath → s(u₁, v₁) ∈ p.edges := by
    intro p _
    rw [Sym2.eq_swap]
    exact mem_edges_of_opposite_sides hT_tree h₁.symm (onSideOfEdge_self T v₁ u₁) hs1 p
  have hT₁_tree : T₁.IsTree := isTree_edgeReplace hT_tree hv1u2 h₁ hon1
  have hnot_adj1 : ¬ (T.deleteEdges {s(u₁, v₁)}).Adj v₁ u₂ := by
    intro hadj
    exact not_onSideOfEdge_other hT_tree h₁ (hadj.reachable.trans hs1)
  have hT₁_wt : graphWeight pos T₁ + dist (pos u₁) (pos v₁) =
      graphWeight pos T + dist (pos v₁) (pos u₂) := by
    dsimp only [T₁]
    rw [graphWeight_sup_edge pos _ hv1u2 hnot_adj1]
    have hdel := graphWeight_deleteEdges_singleton pos T h₁
    linarith
  -- Step 2: replace `e₂ = s(u₂, v₂)` with `s(u₁, v₂)` in `T₁`.
  have hne12 : s(u₁, v₁) ≠ s(u₂, v₂) := (edgesCross_iff.mp hcross).1
  have h₂_T₁ : T₁.Adj u₂ v₂ := Or.inl (by rw [SimpleGraph.deleteEdges_adj]; exact ⟨h₂, hne12.symm⟩)
  let U : Set V := {x : V | OnSideOfEdge T u₂ v₂ x}
  have hv1_U : v₁ ∈ U := (onSideOfEdge_of_adj h₁ hne12).mp hs2
  have hu2_U : u₂ ∈ U := onSideOfEdge_self T u₂ v₂
  have hv2_notU : v₂ ∉ U := not_onSideOfEdge_other hT_tree h₂
  have hcut : ∀ x y : V, (T₁.deleteEdges {s(u₂, v₂)}).Adj x y → (x ∈ U ↔ y ∈ U) := by
    intro x y hxy
    rw [SimpleGraph.deleteEdges_adj] at hxy
    rcases hxy with ⟨(hdel | hedge), hne2⟩
    · rw [SimpleGraph.deleteEdges_adj] at hdel
      exact onSideOfEdge_of_adj hdel.1 hne2
    · rw [SimpleGraph.edge_adj] at hedge
      rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact iff_of_true hv1_U hu2_U
      · exact iff_of_true hu2_U hv1_U
  have hnr2 : ¬ (T₁.deleteEdges {s(u₂, v₂)}).Reachable u₁ v₂ :=
    not_reachable_of_cut U hcut hs2 hv2_notU
  have hon2 : ∀ p : T₁.Walk u₁ v₂, p.IsPath → s(u₂, v₂) ∈ p.edges := by
    intro p _
    by_contra hnot
    exact hnr2 ⟨p.transfer _ fun e he ↦ by
      have heT : e ∈ T₁.edgeSet := p.edges_subset_edgeSet he
      have hne : e ≠ s(u₂, v₂) := fun h ↦ hnot (h ▸ he)
      simpa [SimpleGraph.edgeSet_deleteEdges] using And.intro heT hne⟩
  let T₂ := (T₁.deleteEdges {s(u₂, v₂)}) ⊔ SimpleGraph.edge u₁ v₂
  have hT₂_tree : T₂.IsTree := isTree_edgeReplace hT₁_tree hu1v2 h₂_T₁ hon2
  have hT₂_prop : IsProperlyColored c T₂ := by
    rw [isProperlyColored_iff]
    intro x y hxy
    rcases hxy with hdel | hedge
    · rw [SimpleGraph.deleteEdges_adj] at hdel
      rcases hdel.1 with hdel1 | hedge1
      · rw [SimpleGraph.deleteEdges_adj] at hdel1
        exact hT_prop.ne_color hdel1.1
      · rw [SimpleGraph.edge_adj] at hedge1
        rcases hedge1.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hc_v1_u2
        · exact hc_v1_u2.symm
    · rw [SimpleGraph.edge_adj] at hedge
      rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hc_u1_v2
      · exact hc_u1_v2.symm
  have hT₂_wt : graphWeight pos T₂ + dist (pos u₂) (pos v₂) =
      graphWeight pos T₁ + dist (pos u₁) (pos v₂) := by
    dsimp only [T₂]
    rw [graphWeight_sup_edge pos _ hu1v2 (not_adj_of_not_reachable hnr2)]
    have hdel := graphWeight_deleteEdges_singleton pos T₁ h₂_T₁
    linarith
  have hswap := (edgesCross_swap_dist_lt hp h₁.ne h₂.ne hcross).1
  have hmin := hT_min.2 T₂ (isProperSpanningTree_iff.mpr ⟨hT₂_tree, hT₂_prop⟩)
  linarith

/-- **Lemma 5 (`\label{endpoint-lemma}`, `main.tex:442-449`)**:
Let $e_1 = (u_1, v_1)$ and $e_2 = (u_2, v_2)$ be two crossing edges of a MinBST $T$, and let
$p = \delta(e_1, e_2)$ be the unique shortest path in $T$ between $e_1$ and $e_2$ with endpoints
$u_1$ and $u_2$. Then $u_1$ and $u_2$ have different colors. -/
theorem minBST_crossing_path_endpoints_diff_color [Fintype V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {c : V → Bool} {T : SimpleGraph V}
    (hp : EuclideanSpace.InGeneralPosition pos) (hT : IsMinBST pos c T)
    {u₁ v₁ u₂ v₂ : V} (h₁ : T.Adj u₁ v₁) (h₂ : T.Adj u₂ v₂)
    (hcross : EdgesCross pos s(u₁, v₁) s(u₂, v₂))
    {p : T.Walk u₁ u₂} (hp_sp : IsShortestEdgePath T u₁ v₁ u₂ v₂ p) :
    c u₁ ≠ c u₂ := by
  obtain ⟨hs1, hs2⟩ := onSideOfEdge_of_isShortestEdgePath hp_sp
  exact minBST_crossing_sides_diff_color hp hT h₁ h₂ hcross hs1 hs2

private lemma minBST_no_separating_three_cross [Fintype V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {c : V → Bool} {T : SimpleGraph V}
    (hp : EuclideanSpace.InGeneralPosition pos) (hT : IsMinBST pos c T)
    {r₁ b₁ r₂ b₂ r₃ b₃ : V}
    (hr₁ : c r₁ = true) (hb₁ : c b₁ = false)
    (hr₂ : c r₂ = true) (hb₂ : c b₂ = false)
    (hr₃ : c r₃ = true) (hb₃ : c b₃ = false)
    (h₁ : T.Adj r₁ b₁) (h₂ : T.Adj r₂ b₂) (h₃ : T.Adj r₃ b₃)
    (h12 : EdgesCross pos s(r₁, b₁) s(r₂, b₂))
    (h23 : EdgesCross pos s(r₂, b₂) s(r₃, b₃))
    (h31 : EdgesCross pos s(r₃, b₃) s(r₁, b₁))
    (h1_r3 : OnSideOfEdge T r₃ b₃ r₁) (h2_b3 : OnSideOfEdge T b₃ r₃ r₂) :
    False := by
  classical
  have hT_min := isMinProperST_iff.mp (isMinBST_iff.mp hT)
  have hT_st := isProperSpanningTree_iff.mp hT_min.1
  have hT_tree : T.IsTree := hT_st.1
  have hT_prop : IsProperlyColored c T := hT_st.2
  have hne12 : s(r₁, b₁) ≠ s(r₂, b₂) := (edgesCross_iff.mp h12).1
  have hne23 : s(r₂, b₂) ≠ s(r₃, b₃) := (edgesCross_iff.mp h23).1
  have hne31 : s(r₃, b₃) ≠ s(r₁, b₁) := (edgesCross_iff.mp h31).1
  -- Deduce exact relative side positions from Lemma 5.
  have h1b_r3 : OnSideOfEdge T r₃ b₃ b₁ := (onSideOfEdge_of_adj h₁ hne31.symm).mp h1_r3
  have h2b_b3 : OnSideOfEdge T b₃ r₃ b₂ :=
    (onSideOfEdge_of_adj h₂ (by rwa [Sym2.eq_swap (a := b₃) (b := r₃)])).mp h2_b3
  have h3_b1 : OnSideOfEdge T b₁ r₁ r₃ := by
    rcases onSideOfEdge_or hT_tree h₁ r₃ with hr | hb
    · exact ((minBST_crossing_sides_diff_color hp hT h₁ h₃ h31.symm hr h1_r3)
        (hr₁.trans hr₃.symm)).elim
    · exact hb
  have h3b_b1 : OnSideOfEdge T b₁ r₁ b₃ :=
    (onSideOfEdge_of_adj h₃ (by rwa [Sym2.eq_swap (a := b₁) (b := r₁)])).mp h3_b1
  have h3_r2 : OnSideOfEdge T r₂ b₂ b₃ := by
    rcases onSideOfEdge_or hT_tree h₂ b₃ with hr | hb
    · exact hr
    · exact ((minBST_crossing_sides_diff_color hp hT h₂.symm h₃.symm
        (by rw [Sym2.eq_swap (a := b₂) (b := r₂), Sym2.eq_swap (a := b₃) (b := r₃)]; exact h23)
        hb h2b_b3) (hb₂.trans hb₃.symm)).elim
  have h3r_r2 : OnSideOfEdge T r₂ b₂ r₃ := (onSideOfEdge_of_adj h₃ hne23.symm).mpr h3_r2
  -- Show `e₁` is on the `r₂`-side of `e₂`, and `e₂` is on the `b₁`-side of `e₁`.
  have h1_r2 : OnSideOfEdge T r₂ b₂ r₁ := by
    have hnot_b2 : ¬ OnSideOfEdge T b₂ r₂ r₁ := by
      intro hb2
      obtain ⟨w⟩ := id h1_r3
      have hstay : ∀ {x y : V} (p : (T.deleteEdges {s(r₃, b₃)}).Walk x y),
          OnSideOfEdge T r₃ b₃ x → s(r₂, b₂) ∉ p.edges := by
        intro x y p hx hmem
        have hr2_supp : r₂ ∈ p.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges _ hmem
        have hreach_r2 : (T.deleteEdges {s(r₃, b₃)}).Reachable x r₂ := ⟨p.takeUntil r₂ hr2_supp⟩
        have hr2_r3 : OnSideOfEdge T r₃ b₃ r₂ := hreach_r2.symm.trans hx
        exact (onSideOfEdge_iff_not_symm hT_tree h₃ r₂).mp hr2_r3 h2_b3
      have hno_e2 : s(r₂, b₂) ∉ w.edges := hstay w h1_r3
      have hreach_e2 : (T.deleteEdges {s(r₂, b₂)}).Reachable r₁ r₃ :=
        ⟨w.transfer _ fun e he ↦ by
          have heT : e ∈ T.edgeSet :=
            SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _) (w.edges_subset_edgeSet he)
          have hne : e ≠ s(r₂, b₂) := fun h ↦ hno_e2 (h ▸ he)
          simpa [SimpleGraph.edgeSet_deleteEdges] using And.intro heT hne⟩
      exact (onSideOfEdge_iff_not_symm hT_tree h₂ r₁).mp (hreach_e2.trans h3r_r2) hb2
    exact (onSideOfEdge_or hT_tree h₂ r₁).resolve_right hnot_b2
  have h1b_r2 : OnSideOfEdge T r₂ b₂ b₁ := (onSideOfEdge_of_adj h₁ hne12).mp h1_r2
  have h2_b1 : OnSideOfEdge T b₁ r₁ r₂ := by
    obtain ⟨w⟩ := id h2_b3
    have hno_e1 : s(r₁, b₁) ∉ w.edges := by
      intro hmem
      have hr1_supp : r₁ ∈ w.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges _ hmem
      have hreach_r1 : (T.deleteEdges {s(b₃, r₃)}).Reachable r₂ r₁ := ⟨w.takeUntil r₁ hr1_supp⟩
      have hr1_b3 : OnSideOfEdge T b₃ r₃ r₁ := hreach_r1.symm.trans h2_b3
      exact (onSideOfEdge_iff_not_symm hT_tree h₃ r₁).mp h1_r3 hr1_b3
    have hreach_e1 : (T.deleteEdges {s(b₁, r₁)}).Reachable r₂ b₃ :=
      ⟨w.transfer _ fun e he ↦ by
        have heT : e ∈ T.edgeSet :=
          SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _) (w.edges_subset_edgeSet he)
        have hne : e ≠ s(b₁, r₁) := fun h ↦ hno_e1 (by rw [Sym2.eq_swap] at h; exact h ▸ he)
        simpa [SimpleGraph.edgeSet_deleteEdges] using And.intro heT hne⟩
    exact hreach_e1.trans h3b_b1
  have hr1b3_ne : r₁ ≠ b₃ := (h31.disjoint_endpoints_of_inGeneralPosition hp h₃.ne h₁.ne).2.2.1.symm
  have hr3b2_ne : r₃ ≠ b₂ := (h23.disjoint_endpoints_of_inGeneralPosition hp h₂.ne h₃.ne).2.2.1.symm
  have hr2b1_ne : r₂ ≠ b₁ := (h12.disjoint_endpoints_of_inGeneralPosition hp h₁.ne h₂.ne).2.2.1.symm
  -- Step 1: Replace `e₁ = s(r₁, b₁)` with `s(r₁, b₃)`.
  let T₁ := (T.deleteEdges {s(r₁, b₁)}) ⊔ SimpleGraph.edge r₁ b₃
  have hon1 : ∀ p : T.Walk r₁ b₃, p.IsPath → s(r₁, b₁) ∈ p.edges := fun p _ ↦
    mem_edges_of_opposite_sides hT_tree h₁ (onSideOfEdge_self T r₁ b₁) h3b_b1 p
  have hT₁_tree : T₁.IsTree := isTree_edgeReplace hT_tree hr1b3_ne h₁ hon1
  have hnot1 : ¬ (T.deleteEdges {s(r₁, b₁)}).Adj r₁ b₃ := fun hadj ↦
    (onSideOfEdge_iff_not_symm hT_tree h₁ b₃).mp (hadj.symm.reachable) h3b_b1
  have hwt1 : graphWeight pos T₁ + dist (pos r₁) (pos b₁) =
      graphWeight pos T + dist (pos r₁) (pos b₃) := by
    dsimp only [T₁]
    rw [graphWeight_sup_edge pos _ hr1b3_ne hnot1]
    linarith [graphWeight_deleteEdges_singleton pos T h₁]
  -- Step 2: Replace `e₂ = s(r₂, b₂)` with `s(r₃, b₂)` in `T₁`.
  have h₂_T₁ : T₁.Adj r₂ b₂ := Or.inl (by rw [SimpleGraph.deleteEdges_adj]; exact ⟨h₂, hne12.symm⟩)
  let U₂ : Set V := {x : V | OnSideOfEdge T r₂ b₂ x}
  have hcut2 : ∀ x y : V, (T₁.deleteEdges {s(r₂, b₂)}).Adj x y → (x ∈ U₂ ↔ y ∈ U₂) := by
    intro x y hxy
    rw [SimpleGraph.deleteEdges_adj] at hxy
    rcases hxy with ⟨(hdel | hedge), hne2⟩
    · rw [SimpleGraph.deleteEdges_adj] at hdel
      exact onSideOfEdge_of_adj hdel.1 hne2
    · rw [SimpleGraph.edge_adj] at hedge
      rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact iff_of_true h1_r2 h3_r2
      · exact iff_of_true h3_r2 h1_r2
  have hnr2 : ¬ (T₁.deleteEdges {s(r₂, b₂)}).Reachable r₃ b₂ :=
    not_reachable_of_cut U₂ hcut2 h3r_r2 (not_onSideOfEdge_other hT_tree h₂)
  have hon2 : ∀ p : T₁.Walk r₃ b₂, p.IsPath → s(r₂, b₂) ∈ p.edges := by
    intro p _
    by_contra hnot
    exact hnr2 ⟨p.transfer _ fun e he ↦ by
      have heT : e ∈ T₁.edgeSet := p.edges_subset_edgeSet he
      have hne : e ≠ s(r₂, b₂) := fun h ↦ hnot (h ▸ he)
      simpa [SimpleGraph.edgeSet_deleteEdges] using And.intro heT hne⟩
  let T₂ := (T₁.deleteEdges {s(r₂, b₂)}) ⊔ SimpleGraph.edge r₃ b₂
  have hT₂_tree : T₂.IsTree := isTree_edgeReplace hT₁_tree hr3b2_ne h₂_T₁ hon2
  have hwt2 : graphWeight pos T₂ + dist (pos r₂) (pos b₂) =
      graphWeight pos T₁ + dist (pos r₃) (pos b₂) := by
    dsimp only [T₂]
    rw [graphWeight_sup_edge pos _ hr3b2_ne (not_adj_of_not_reachable hnr2)]
    linarith [graphWeight_deleteEdges_singleton pos T₁ h₂_T₁]
  -- Step 3: Replace `e₃ = s(r₃, b₃)` with `s(r₂, b₁)` in `T₂`.
  have h₃_T₂ : T₂.Adj r₃ b₃ := Or.inl (by
    rw [SimpleGraph.deleteEdges_adj]
    exact ⟨Or.inl (by rw [SimpleGraph.deleteEdges_adj]; exact ⟨h₃, hne31⟩), hne23.symm⟩)
  let U₃ : Set V := {x : V | OnSideOfEdge T r₁ b₁ x ∨
    (OnSideOfEdge T b₃ r₃ x ∧ OnSideOfEdge T r₂ b₂ x)}
  have hr1_U₃ : r₁ ∈ U₃ := Or.inl (onSideOfEdge_self T r₁ b₁)
  have hb3_U₃ : b₃ ∈ U₃ := Or.inr ⟨onSideOfEdge_self T b₃ r₃, h3_r2⟩
  have hr2_U₃ : r₂ ∈ U₃ := Or.inr ⟨h2_b3, onSideOfEdge_self T r₂ b₂⟩
  have hr3_notU₃ : r₃ ∉ U₃ := by
    rintro (h | ⟨h, _⟩)
    · exact (onSideOfEdge_iff_not_symm hT_tree h₁ r₃).mp h h3_b1
    · exact not_onSideOfEdge_other hT_tree h₃.symm h
  have hb2_notU₃ : b₂ ∉ U₃ := by
    rintro (h | ⟨_, h⟩)
    · exact (onSideOfEdge_iff_not_symm hT_tree h₁ b₂).mp h
        ((onSideOfEdge_of_adj h₂
          (by rw [Sym2.eq_swap (a := b₁) (b := r₁)]; exact hne12.symm)).mp h2_b1)
    · exact not_onSideOfEdge_other hT_tree h₂ h
  have hb1_notU₃ : b₁ ∉ U₃ := by
    rintro (h | ⟨h, _⟩)
    · exact not_onSideOfEdge_other hT_tree h₁ h
    · exact (onSideOfEdge_iff_not_symm hT_tree h₃ b₁).mp h1b_r3 h
  have hcut3 : ∀ x y : V, (T₂.deleteEdges {s(r₃, b₃)}).Adj x y → (x ∈ U₃ ↔ y ∈ U₃) := by
    intro x y hxy
    rw [SimpleGraph.deleteEdges_adj] at hxy
    rcases hxy with ⟨(hdel2 | hedge2), hne3⟩
    · rw [SimpleGraph.deleteEdges_adj] at hdel2
      rcases hdel2 with ⟨(hdel1 | hedge1), hne2⟩
      · rw [SimpleGraph.deleteEdges_adj] at hdel1
        have hs1_iff := onSideOfEdge_of_adj hdel1.1 hdel1.2
        have hs2_iff := onSideOfEdge_of_adj hdel1.1 hne2
        have hs3_iff := onSideOfEdge_of_adj hdel1.1 (by rwa [Sym2.eq_swap (a := b₃) (b := r₃)])
        simp only [U₃, Set.mem_ofPred_eq, hs1_iff, hs2_iff, hs3_iff]
      · rw [SimpleGraph.edge_adj] at hedge1
        rcases hedge1.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact iff_of_true hr1_U₃ hb3_U₃
        · exact iff_of_true hb3_U₃ hr1_U₃
    · rw [SimpleGraph.edge_adj] at hedge2
      rcases hedge2.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact iff_of_false hr3_notU₃ hb2_notU₃
      · exact iff_of_false hb2_notU₃ hr3_notU₃
  have hnr3 : ¬ (T₂.deleteEdges {s(r₃, b₃)}).Reachable r₂ b₁ :=
    not_reachable_of_cut U₃ hcut3 hr2_U₃ hb1_notU₃
  have hon3 : ∀ p : T₂.Walk r₂ b₁, p.IsPath → s(r₃, b₃) ∈ p.edges := by
    intro p _
    by_contra hnot
    exact hnr3 ⟨p.transfer _ fun e he ↦ by
      have heT : e ∈ T₂.edgeSet := p.edges_subset_edgeSet he
      have hne : e ≠ s(r₃, b₃) := fun h ↦ hnot (h ▸ he)
      simpa [SimpleGraph.edgeSet_deleteEdges] using And.intro heT hne⟩
  let T₃ := (T₂.deleteEdges {s(r₃, b₃)}) ⊔ SimpleGraph.edge r₂ b₁
  have hT₃_tree : T₃.IsTree := isTree_edgeReplace hT₂_tree hr2b1_ne h₃_T₂ hon3
  have hT₃_prop : IsProperlyColored c T₃ := by
    rw [isProperlyColored_iff]
    intro x y hxy
    rcases hxy with hdel3 | hedge3
    · rw [SimpleGraph.deleteEdges_adj] at hdel3
      rcases hdel3.1 with hdel2 | hedge2
      · rw [SimpleGraph.deleteEdges_adj] at hdel2
        rcases hdel2.1 with hdel1 | hedge1
        · rw [SimpleGraph.deleteEdges_adj] at hdel1
          exact hT_prop.ne_color hdel1.1
        · rw [SimpleGraph.edge_adj] at hedge1
          rcases hedge1.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hr₁, hb₃]; decide
          · rw [hr₁, hb₃]; decide
      · rw [SimpleGraph.edge_adj] at hedge2
        rcases hedge2.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hr₃, hb₂]; decide
        · rw [hr₃, hb₂]; decide
    · rw [SimpleGraph.edge_adj] at hedge3
      rcases hedge3.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hr₂, hb₁]; decide
      · rw [hr₂, hb₁]; decide
  have hwt3 : graphWeight pos T₃ + dist (pos r₃) (pos b₃) =
      graphWeight pos T₂ + dist (pos r₂) (pos b₁) := by
    dsimp only [T₃]
    rw [graphWeight_sup_edge pos _ hr2b1_ne (not_adj_of_not_reachable hnr3)]
    linarith [graphWeight_deleteEdges_singleton pos T₂ h₃_T₂]
  have hlt := three_pairwise_crossing_matching_lt hp h₁.ne h₂.ne h₃.ne h12 h23 h31
  have hmin := hT_min.2 T₃ (isProperSpanningTree_iff.mpr ⟨hT₃_tree, hT₃_prop⟩)
  linarith

/-- **Theorem 2 (`\label{three-planar}`, `main.tex:465-488`)**:
Every Euclidean minimum bichromatic spanning tree on a finite general-position bichromatic point
set in the plane is quasi-plane (no three edges pairwise cross). -/
theorem isQuasiPlane_of_isMinBST [Fintype V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {c : V → Bool} {T : SimpleGraph V}
    (hp : EuclideanSpace.InGeneralPosition pos) (hT : IsMinBST pos c T) :
    IsQuasiPlane pos T := by
  classical
  rw [isQuasiPlane_iff]
  intro s hs
  obtain ⟨e₁, e₂, e₃, he12, he13, he23, rfl⟩ := Finset.card_eq_three.mp hs.2
  have hc12 : EdgesCross pos e₁.1 e₂.1 := crossingGraph_adj.mp (hs.1 (by simp) (by simp) he12)
  have hc23 : EdgesCross pos e₂.1 e₃.1 := crossingGraph_adj.mp (hs.1 (by simp) (by simp) he23)
  have hc31 : EdgesCross pos e₃.1 e₁.1 := crossingGraph_adj.mp (hs.1 (by simp) (by simp) he13.symm)
  have hT_st := isProperSpanningTree_iff.mp (isMinProperST_iff.mp (isMinBST_iff.mp hT)).1
  have hT_tree : T.IsTree := hT_st.1
  have hT_prop : IsProperlyColored c T := hT_st.2
  -- Orient each edge as `(r_i, b_i)` with `c r_i = true` and `c b_i = false`.
  have horient : ∀ e : T.edgeSet,
      ∃ r b : V, e.1 = s(r, b) ∧ T.Adj r b ∧ c r = true ∧ c b = false := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at he
    have hne := hT_prop.ne_color he
    cases hu : c u <;> cases hv : c v
    · exact (hne (hu.trans hv.symm)).elim
    · exact ⟨v, u, Sym2.eq_swap, he.symm, hv, hu⟩
    · exact ⟨u, v, rfl, he, hu, hv⟩
    · exact (hne (hu.trans hv.symm)).elim
  obtain ⟨r₁, b₁, heq1, hadj1, hr1, hb1⟩ := horient e₁
  obtain ⟨r₂, b₂, heq2, hadj2, hr2, hb2⟩ := horient e₂
  obtain ⟨r₃, b₃, heq3, hadj3, hr3, hb3⟩ := horient e₃
  rw [heq1, heq2] at hc12
  rw [heq2, heq3] at hc23
  rw [heq3, heq1] at hc31
  -- Case split on whether any edge separates the other two; Case 2 gives a parity contradiction.
  rcases onSideOfEdge_or hT_tree hadj3 r₁ with h1_r3 | h1_b3 <;>
    rcases onSideOfEdge_or hT_tree hadj3 r₂ with h2_r3 | h2_b3
  · -- Both `e₁` and `e₂` on `r₃`-side of `e₃`. Check `e₁` and `e₂`:
    have h3_b1 : OnSideOfEdge T b₁ r₁ r₃ := by
      rcases onSideOfEdge_or hT_tree hadj1 r₃ with h | h
      · exact ((minBST_crossing_sides_diff_color hp hT hadj1 hadj3 hc31.symm h h1_r3)
          (hr1.trans hr3.symm)).elim
      · exact h
    have h3_b2 : OnSideOfEdge T b₂ r₂ r₃ := by
      rcases onSideOfEdge_or hT_tree hadj2 r₃ with h | h
      · exact ((minBST_crossing_sides_diff_color hp hT hadj2 hadj3 hc23 h h2_r3)
          (hr2.trans hr3.symm)).elim
      · exact h
    rcases onSideOfEdge_or hT_tree hadj1 r₂ with h2_r1 | h2_b1
    · exact minBST_no_separating_three_cross hp hT hr2 hb2 hr3 hb3 hr1 hb1 hadj2 hadj3 hadj1
        hc23 hc31 hc12 h2_r1 h3_b1
    · rcases onSideOfEdge_or hT_tree hadj2 r₁ with h1_r2 | h1_b2
      · exact minBST_no_separating_three_cross hp hT hr1 hb1 hr3 hb3 hr2 hb2 hadj1 hadj3 hadj2
          hc31.symm hc23.symm hc12.symm h1_r2 h3_b2
      · exact minBST_crossing_sides_diff_color hp hT hadj1.symm hadj2.symm
          (by rw [Sym2.eq_swap (a := b₁) (b := r₁), Sym2.eq_swap (a := b₂) (b := r₂)]; exact hc12)
          ((onSideOfEdge_of_adj hadj2
            (by rw [Sym2.eq_swap (a := b₁) (b := r₁)]; exact (edgesCross_iff.mp hc12).1.symm)).mp
            h2_b1)
          ((onSideOfEdge_of_adj hadj1
            (by rw [Sym2.eq_swap (a := b₂) (b := r₂)]; exact (edgesCross_iff.mp hc12).1)).mp
            h1_b2)
          (hb1.trans hb2.symm)
  · exact minBST_no_separating_three_cross hp hT hr1 hb1 hr2 hb2 hr3 hb3 hadj1 hadj2 hadj3
      hc12 hc23 hc31 h1_r3 h2_b3
  · exact minBST_no_separating_three_cross hp hT hr2 hb2 hr1 hb1 hr3 hb3 hadj2 hadj1 hadj3
      hc12.symm hc31.symm hc23.symm h2_r3 h1_b3
  · -- Both `e₁` and `e₂` on `b₃`-side of `e₃`.
    have h1b_b3 : OnSideOfEdge T b₃ r₃ b₁ :=
      (onSideOfEdge_of_adj hadj1
        (by rw [Sym2.eq_swap (a := b₃) (b := r₃)]; exact (edgesCross_iff.mp hc31).1.symm)).mp h1_b3
    have h2b_b3 : OnSideOfEdge T b₃ r₃ b₂ :=
      (onSideOfEdge_of_adj hadj2
        (by rw [Sym2.eq_swap (a := b₃) (b := r₃)]; exact (edgesCross_iff.mp hc23).1)).mp h2_b3
    have h3_r1 : OnSideOfEdge T r₁ b₁ b₃ := by
      rcases onSideOfEdge_or hT_tree hadj1 b₃ with h | h
      · exact h
      · exact ((minBST_crossing_sides_diff_color hp hT hadj1.symm hadj3.symm
          (by
            rw [Sym2.eq_swap (a := b₁) (b := r₁), Sym2.eq_swap (a := b₃) (b := r₃)]
            exact hc31.symm)
          h h1b_b3)
          (hb1.trans hb3.symm)).elim
    have h3r_r1 : OnSideOfEdge T r₁ b₁ r₃ :=
      (onSideOfEdge_of_adj hadj3 (edgesCross_iff.mp hc31).1).mpr h3_r1
    have h3_r2 : OnSideOfEdge T r₂ b₂ b₃ := by
      rcases onSideOfEdge_or hT_tree hadj2 b₃ with h | h
      · exact h
      · exact ((minBST_crossing_sides_diff_color hp hT hadj2.symm hadj3.symm
          (by
            rw [Sym2.eq_swap (a := b₂) (b := r₂), Sym2.eq_swap (a := b₃) (b := r₃)]
            exact hc23)
          h h2b_b3)
          (hb2.trans hb3.symm)).elim
    have h3r_r2 : OnSideOfEdge T r₂ b₂ r₃ :=
      (onSideOfEdge_of_adj hadj3 (edgesCross_iff.mp hc23).1.symm).mpr h3_r2
    rcases onSideOfEdge_or hT_tree hadj1 r₂ with h2_r1 | h2_b1
    · rcases onSideOfEdge_or hT_tree hadj2 r₁ with h1_r2 | h1_b2
      · exact minBST_crossing_sides_diff_color hp hT hadj1 hadj2 hc12 h2_r1 h1_r2
          (hr1.trans hr2.symm)
      · exact minBST_no_separating_three_cross hp hT hr3 hb3 hr1 hb1 hr2 hb2 hadj3 hadj1 hadj2
          hc31 hc12 hc23 h3r_r2 h1_b2
    · exact minBST_no_separating_three_cross hp hT hr3 hb3 hr2 hb2 hr1 hb1 hadj3 hadj2 hadj1
        hc23.symm hc12.symm hc31.symm h3r_r1 h2_b1

end QuasiPlanarity

/-! ### Propositions 1, 2 (Upper Bound), and 3 (Upper Bound) -/

section CrossingBounds

variable {V : Type*}

/-- **Proposition 1, Part 1 (`\label{pp:shortest-edge}`, `main.tex:496-501`)**:
For every finite set of bichromatic points in general position in the plane, every MinBST contains
a closest bichromatic pair as an edge. -/
theorem exists_closest_bichromatic_edge_of_isMinBST [Fintype V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {c : V → Bool} {T : SimpleGraph V}
    (hcol : HasBothColors c) (hT : IsMinBST pos c T) :
    ∃ r b : V, T.Adj r b ∧ c r ≠ c b ∧
      ∀ u v : V, c u ≠ c v → dist (pos r) (pos b) ≤ dist (pos u) (pos v) := by
  classical
  have hT_min := isMinProperST_iff.mp (isMinBST_iff.mp hT)
  have hT_st := isProperSpanningTree_iff.mp hT_min.1
  let pairs : Finset (V × V) := Finset.univ.filter fun p ↦ c p.1 ≠ c p.2
  have hpairs_ne : pairs.Nonempty := by
    obtain ⟨u, v, huv⟩ := hasTwoColors_iff.mp (hasBothColors_iff_hasTwoColors.mp hcol)
    exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
  obtain ⟨⟨r, b⟩, hrb_mem, hrb_min⟩ :=
    pairs.exists_min_image (fun p ↦ dist (pos p.1) (pos p.2)) hpairs_ne
  have hcrb : c r ≠ c b := (Finset.mem_filter.mp hrb_mem).2
  have hmin_all : ∀ u v : V, c u ≠ c v → dist (pos r) (pos b) ≤ dist (pos u) (pos v) :=
    fun u v huv ↦ hrb_min (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)
  by_contra hnone
  push Not at hnone
  -- Every edge of `T` is strictly longer than `dist (pos r) (pos b)`.
  have hedge_gt : ∀ x y : V, T.Adj x y → dist (pos r) (pos b) < dist (pos x) (pos y) := by
    intro x y hxy
    have hcxy : c x ≠ c y := hT_st.2.ne_color hxy
    have hle := hmin_all x y hcxy
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    obtain ⟨u, v, huv, hlt⟩ := hnone x y hxy hcxy
    have := hmin_all u v huv
    linarith
  have hnot_adj : ¬ T.Adj r b := fun hadj ↦ lt_irrefl _ (hedge_gt r b hadj)
  have hrb_ne : r ≠ b := fun h ↦ hcrb (congrArg c h)
  obtain ⟨w⟩ := hT_st.1.connected r b
  let p := w.toPath
  have hp_ne : p.1.edges ≠ [] := by
    intro hemp
    have hnil := SimpleGraph.Walk.edges_eq_nil.mp hemp
    cases h : p.1 with
    | nil => exact hrb_ne rfl
    | cons _ _ => rw [h] at hnil; cases hnil
  obtain ⟨e, he_mem⟩ := List.exists_mem_of_ne_nil p.1.edges hp_ne
  induction e using Sym2.ind with | _ x y =>
  have hxy : T.Adj x y := p.1.edges_subset_edgeSet he_mem
  have hon : ∀ q : T.Walk r b, q.IsPath → s(x, y) ∈ q.edges := by
    intro q hq
    have heq_w : q = p.1 := (hT_st.1.existsUnique_path r b).unique hq p.2
    rwa [heq_w]
  let T' := (T.deleteEdges {s(x, y)}) ⊔ SimpleGraph.edge r b
  have hT'_tree : T'.IsTree := isTree_edgeReplace hT_st.1 hrb_ne hxy hon
  have hT'_prop : IsProperlyColored c T' := by
    rw [isProperlyColored_iff]
    intro u v huv
    rcases huv with hdel | hedge
    · rw [SimpleGraph.deleteEdges_adj] at hdel
      exact hT_st.2.ne_color hdel.1
    · rw [SimpleGraph.edge_adj] at hedge
      rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcrb
      · exact hcrb.symm
  have hnot_adj_del : ¬ (T.deleteEdges {s(x, y)}).Adj r b := fun h ↦
    hnot_adj (SimpleGraph.deleteEdges_le _ h)
  have hwt' : graphWeight pos T' + dist (pos x) (pos y) =
      graphWeight pos T + dist (pos r) (pos b) := by
    dsimp only [T']
    rw [graphWeight_sup_edge pos _ hrb_ne hnot_adj_del]
    linarith [graphWeight_deleteEdges_singleton pos T hxy]
  have hmin_T := hT_min.2 T' (isProperSpanningTree_iff.mpr ⟨hT'_tree, hT'_prop⟩)
  linarith [hedge_gt x y hxy]

/-- **Proposition 1, Part 2 (`\label{pp:shortest-edge}`, `main.tex:497-504`)**:
No closest bichromatic pair edge in a MinBST is crossed by any other edge of the MinBST. -/
theorem closest_bichromatic_edge_crossing_free [Fintype V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {c : V → Bool} {T : SimpleGraph V}
    (hp : EuclideanSpace.InGeneralPosition pos) (hT : IsMinBST pos c T)
    {r₁ b₁ : V} (h₁ : T.Adj r₁ b₁)
    (hmin_pair : ∀ u v : V, c u ≠ c v → dist (pos r₁) (pos b₁) ≤ dist (pos u) (pos v)) :
    ∀ u v : V, T.Adj u v → ¬ EdgesCross pos s(r₁, b₁) s(u, v) := by
  intro u v h₂ hcr
  have hT_min := isMinProperST_iff.mp (isMinBST_iff.mp hT)
  have hT_st := isProperSpanningTree_iff.mp hT_min.1
  have hT_tree : T.IsTree := hT_st.1
  have hT_prop : IsProperlyColored c T := hT_st.2
  have hcr1b1 : c r₁ ≠ c b₁ := hT_prop.ne_color h₁
  have hcuv : c u ≠ c v := hT_prop.ne_color h₂
  -- Orient `(u, v)` as `(r₂, b₂)` with `c r₂ = c r₁` and `c b₂ = c b₁`.
  have haux : ∀ {r₂ b₂ : V}, T.Adj r₂ b₂ → c r₂ = c r₁ → c b₂ = c b₁ →
      EdgesCross pos s(r₁, b₁) s(r₂, b₂) → False := by
    intro r₂ b₂ h₂' hr2 hb2 hcr'
    have hdisj := hcr'.disjoint_endpoints_of_inGeneralPosition hp h₁.ne h₂'.ne
    have hswap := (edgesCross_swap_dist_lt hp h₁.ne h₂'.ne hcr').1
    have h1_le : dist (pos r₁) (pos b₁) ≤ dist (pos r₁) (pos b₂) :=
      hmin_pair r₁ b₂ (hb2 ▸ hcr1b1)
    have h2_le : dist (pos r₁) (pos b₁) ≤ dist (pos b₁) (pos r₂) := by
      rw [dist_comm (pos b₁) (pos r₂)]
      exact hmin_pair r₂ b₁ (hr2 ▸ hcr1b1)
    rcases onSideOfEdge_or hT_tree h₂' r₁ with hr_side | hb_side
    · -- `e₁` is on the `r₂`-side of `e₂`. By Lemma 5, `e₂` must be on the `b₁`-side of `e₁`.
      -- Replace `e₂ = s(r₂, b₂)` with `s(r₁, b₂)` (`r₁` on `r₂`-side, `b₂` on `b₂`-side)!
      have hr1b2_ne : r₁ ≠ b₂ := hdisj.2.1
      have hon : ∀ p : T.Walk r₁ b₂, p.IsPath → s(r₂, b₂) ∈ p.edges := fun p _ ↦
        mem_edges_of_opposite_sides hT_tree h₂' hr_side (onSideOfEdge_self T b₂ r₂) p
      let T' := (T.deleteEdges {s(r₂, b₂)}) ⊔ SimpleGraph.edge r₁ b₂
      have hT'_tree : T'.IsTree := isTree_edgeReplace hT_tree hr1b2_ne h₂' hon
      have hT'_prop : IsProperlyColored c T' := by
        rw [isProperlyColored_iff]
        intro x y hxy
        rcases hxy with hdel | hedge
        · rw [SimpleGraph.deleteEdges_adj] at hdel; exact hT_prop.ne_color hdel.1
        · rw [SimpleGraph.edge_adj] at hedge
          rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hb2 ▸ hcr1b1
          · exact (hb2 ▸ hcr1b1).symm
      have hnot_del : ¬ (T.deleteEdges {s(r₂, b₂)}).Adj r₁ b₂ := fun h ↦
        not_onSideOfEdge_other hT_tree h₂' (h.symm.reachable.trans hr_side)
      have hwt' : graphWeight pos T' + dist (pos r₂) (pos b₂) =
          graphWeight pos T + dist (pos r₁) (pos b₂) := by
        dsimp only [T']
        rw [graphWeight_sup_edge pos _ hr1b2_ne hnot_del]
        linarith [graphWeight_deleteEdges_singleton pos T h₂']
      have hmin_T := hT_min.2 T' (isProperSpanningTree_iff.mpr ⟨hT'_tree, hT'_prop⟩)
      -- Wait: `dist r₂ b₂ ≤ dist r₁ b₂` and `dist r₁ b₁ ≤ dist b₁ r₂ = dist r₂ b₁`!
      linarith
    · -- `e₁` is on the `b₂`-side of `e₂`, so `b₁` is on the `b₂`-side of `e₂`.
      -- Replace `e₂ = s(r₂, b₂)` with `s(r₂, b₁)` (`r₂` on `r₂`-side, `b₁` on `b₂`-side)!
      have hb1_side : OnSideOfEdge T b₂ r₂ b₁ :=
        (onSideOfEdge_of_adj h₁
          (by rw [Sym2.eq_swap (a := b₂) (b := r₂)]; exact (edgesCross_iff.mp hcr').1)).mp hb_side
      have hr2b1_ne : r₂ ≠ b₁ := hdisj.2.2.1.symm
      have hon : ∀ p : T.Walk r₂ b₁, p.IsPath → s(r₂, b₂) ∈ p.edges := fun p _ ↦
        mem_edges_of_opposite_sides hT_tree h₂' (onSideOfEdge_self T r₂ b₂) hb1_side p
      let T' := (T.deleteEdges {s(r₂, b₂)}) ⊔ SimpleGraph.edge r₂ b₁
      have hT'_tree : T'.IsTree := isTree_edgeReplace hT_tree hr2b1_ne h₂' hon
      have hT'_prop : IsProperlyColored c T' := by
        rw [isProperlyColored_iff]
        intro x y hxy
        rcases hxy with hdel | hedge
        · rw [SimpleGraph.deleteEdges_adj] at hdel; exact hT_prop.ne_color hdel.1
        · rw [SimpleGraph.edge_adj] at hedge
          rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hr2 ▸ hcr1b1
          · exact (hr2 ▸ hcr1b1).symm
      have hnot_del : ¬ (T.deleteEdges {s(r₂, b₂)}).Adj r₂ b₁ := fun h ↦ by
        rw [Sym2.eq_swap] at h
        exact not_onSideOfEdge_other hT_tree h₂'.symm (h.reachable.trans hb1_side)
      have hwt' : graphWeight pos T' + dist (pos r₂) (pos b₂) =
          graphWeight pos T + dist (pos r₂) (pos b₁) := by
        dsimp only [T']
        rw [graphWeight_sup_edge pos _ hr2b1_ne hnot_del]
        linarith [graphWeight_deleteEdges_singleton pos T h₂']
      have hmin_T := hT_min.2 T' (isProperSpanningTree_iff.mpr ⟨hT'_tree, hT'_prop⟩)
      rw [dist_comm (pos r₂) (pos b₁)] at hwt'
      linarith
  cases hu : c u <;> cases hv : c v <;> cases hr1 : c r₁ <;> cases hb1 : c b₁
  · exact (hcuv (hu.trans hv.symm)).elim
  · exact (hcuv (hu.trans hv.symm)).elim
  · exact (hcuv (hu.trans hv.symm)).elim
  · exact (hcuv (hu.trans hv.symm)).elim
  · exact (hcr1b1 (hr1.trans hb1.symm)).elim
  · exact haux h₂ (hu.trans hr1.symm) (hv.trans hb1.symm) hcr
  · exact haux h₂.symm (hv.trans hr1.symm) (hu.trans hb1.symm)
      (by rw [Sym2.eq_swap (a := v) (b := u)]; exact hcr)
  · exact (hcr1b1 (hr1.trans hb1.symm)).elim
  · exact (hcr1b1 (hr1.trans hb1.symm)).elim
  · exact haux h₂.symm (hv.trans hr1.symm) (hu.trans hb1.symm)
      (by rw [Sym2.eq_swap (a := v) (b := u)]; exact hcr)
  · exact haux h₂ (hu.trans hr1.symm) (hv.trans hb1.symm) hcr
  · exact (hcr1b1 (hr1.trans hb1.symm)).elim
  · exact (hcuv (hu.trans hv.symm)).elim
  · exact (hcuv (hu.trans hv.symm)).elim
  · exact (hcuv (hu.trans hv.symm)).elim
  · exact (hcuv (hu.trans hv.symm)).elim

/-- **Proposition 1 (Combined, `main.tex:496-504`)**:
Every MinBST on a finite bichromatic general-position point set has a crossing-free edge (namely a
closest bichromatic pair). -/
theorem exists_crossing_free_edge_of_isMinBST [Fintype V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {c : V → Bool} {T : SimpleGraph V}
    (hp : EuclideanSpace.InGeneralPosition pos) (hcol : HasBothColors c) (hT : IsMinBST pos c T) :
    ∃ e₀ : T.edgeSet, ∀ e : T.edgeSet, ¬ (crossingGraph pos T).Adj e₀ e := by
  obtain ⟨r, b, hrb, _, hmin⟩ := exists_closest_bichromatic_edge_of_isMinBST hcol hT
  refine ⟨⟨s(r, b), hrb⟩, ?_⟩
  rintro ⟨e, he⟩ hcr
  induction e using Sym2.ind with | _ u v =>
  rw [SimpleGraph.mem_edgeSet] at he
  exact closest_bichromatic_edge_crossing_free hp hT hrb hmin u v he (crossingGraph_adj.mp hcr)

/-- Exact arithmetic identity for the Proposition 2 crossing bound (`n ≥ 2`). -/
theorem crossingBound_eq_sub_two_sq_div_four {n : ℕ} (hn : 2 ≤ n) :
    (n - 2) ^ 2 / 4 = (n ^ 2 / 4 + 1) - n ∧
      (n - 2) ^ 2 / 4 = (n / 2 - 1) * ((n + 1) / 2 - 1) ∧
      (((n - 2) ^ 2 / 4 : ℕ) : ℤ) = (n : ℤ) ^ 2 / 4 - (n : ℤ) + 1 := by
  obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hq : 1 ≤ q := by omega
    have h1 : (2 * q - 2) ^ 2 / 4 = (q - 1) ^ 2 := by
      have : (2 * q - 2) ^ 2 = 4 * (q - 1) ^ 2 := by
        zify [show 2 ≤ 2 * q by omega, hq]; ring
      rw [this, Nat.mul_div_cancel_left _ (by decide)]
    have h2 : ((2 * q) ^ 2 / 4 + 1) - 2 * q = (q - 1) ^ 2 := by
      have : (2 * q) ^ 2 = 4 * q ^ 2 := by ring
      rw [this, Nat.mul_div_cancel_left _ (by decide)]
      zify [hq, show 2 * q ≤ q ^ 2 + 1 by nlinarith]; ring
    have h3 : (2 * q / 2 - 1) * ((2 * q + 1) / 2 - 1) = (q - 1) ^ 2 := by
      have ha : 2 * q / 2 = q := by omega
      have hb : (2 * q + 1) / 2 = q := by omega
      rw [ha, hb, sq]
    refine ⟨h1.trans h2.symm, h1.trans h3.symm, ?_⟩
    rw [h1]
    have hdiv : ((2 * q : ℕ) : ℤ) ^ 2 / 4 = (q : ℤ) ^ 2 := by
      have : ((2 * q : ℕ) : ℤ) ^ 2 = 4 * (q : ℤ) ^ 2 := by push_cast; ring
      rw [this, Int.mul_ediv_cancel_left _ (by decide)]
    rw [hdiv]
    zify [hq]; ring
  · have hq : 1 ≤ q := by omega
    have h1 : (2 * q + 1 - 2) ^ 2 / 4 = (q - 1) * q := by
      have hsq : (2 * q + 1 - 2) ^ 2 = 4 * ((q - 1) * q) + 1 := by
        zify [show 2 ≤ 2 * q + 1 by omega, hq]; ring
      rw [hsq]
      omega
    have h2 : ((2 * q + 1) ^ 2 / 4 + 1) - (2 * q + 1) = (q - 1) * q := by
      have hsq : (2 * q + 1) ^ 2 = 4 * (q ^ 2 + q) + 1 := by ring
      rw [hsq]
      have hdiv : (4 * (q ^ 2 + q) + 1) / 4 = q ^ 2 + q := by omega
      rw [hdiv]
      zify [hq, show 2 * q + 1 ≤ q ^ 2 + q + 1 by nlinarith]; ring
    have h3 : ((2 * q + 1) / 2 - 1) * ((2 * q + 1 + 1) / 2 - 1) = (q - 1) * q := by
      have ha : (2 * q + 1) / 2 = q := by omega
      have hb : (2 * q + 1 + 1) / 2 = q + 1 := by omega
      rw [ha, hb]; simp
    refine ⟨h1.trans h2.symm, h1.trans h3.symm, ?_⟩
    rw [h1]
    have hdiv : ((2 * q + 1 : ℕ) : ℤ) ^ 2 / 4 = (q : ℤ) ^ 2 + (q : ℤ) := by
      have : ((2 * q + 1 : ℕ) : ℤ) ^ 2 = 1 + 4 * ((q : ℤ) ^ 2 + (q : ℤ)) := by push_cast; ring
      rw [this, Int.add_mul_ediv_left _ _ (by decide)]
      norm_num
    rw [hdiv]
    zify [hq]; ring

/-- **Proposition 2, Upper Bound (`\label{pp:crossings}`, `main.tex:509-527`)**:
For every set of $n \ge 2$ bichromatic points in general position in the plane, every MinBST has
at most $\lfloor n^2/4 \rfloor - n + 1 = (n - 2)^2 / 4$ crossings. -/
theorem crossingCount_le_of_isMinBST [Fintype V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {c : V → Bool} {T : SimpleGraph V}
    (hp : EuclideanSpace.InGeneralPosition pos) (hcol : HasBothColors c) (hT : IsMinBST pos c T) :
    crossingCount pos T ≤ (Fintype.card V ^ 2 / 4 + 1) - Fintype.card V := by
  classical
  have hn : 2 ≤ Fintype.card V := (hasBothColors_iff_hasTwoColors.mp hcol).two_le_card
  have hT_tree : T.IsTree :=
    (isProperSpanningTree_iff.mp (isMinProperST_iff.mp (isMinBST_iff.mp hT)).1).1
  obtain ⟨e₀, he₀_free⟩ := exists_crossing_free_edge_of_isMinBST hp hcol hT
  have hcf3 : (crossingGraph pos T).CliqueFree 3 :=
    isQuasiPlane_iff.mp (isQuasiPlane_of_isMinBST hp hT)
  let S : Set T.edgeSet := {e | e ≠ e₀}
  let H : SimpleGraph S := (crossingGraph pos T).induce S
  have hH_cf3 : H.CliqueFree 3 := by
    intro t ht
    let f : S ↪ T.edgeSet := Function.Embedding.subtype _
    refine hcf3 (t.map f) ⟨?_, by rw [Finset.card_map]; exact ht.2⟩
    intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
    exact ht.1 ha' hb' (fun h ↦ hab (congrArg f h))
  have hcard_edges : crossingCount pos T = H.edgeFinset.card := by
    rw [crossingCount_eq pos T]
    symm
    refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rw [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact he
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      induction e using Sym2.ind with | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      have ha : a ≠ e₀ := fun h ↦ he₀_free b (h ▸ he)
      have hb : b ≠ e₀ := fun h ↦ he₀_free a (h ▸ he.symm)
      refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact he
  have hcard_S : Fintype.card S = Fintype.card V - 2 := by
    have hE_card : Fintype.card T.edgeSet = Fintype.card V - 1 := by
      have h1 := hT_tree.card_edgeFinset
      have h2 : Fintype.card T.edgeSet = T.edgeFinset.card := (Set.toFinset_card T.edgeSet).symm
      omega
    have hS_eq : Fintype.card S = Fintype.card T.edgeSet - 1 := by
      have : Fintype.card {e : T.edgeSet // e ≠ e₀} = Fintype.card T.edgeSet - 1 :=
        Fintype.card_subtype_compl (fun e : T.edgeSet ↦ e = e₀) |>.trans (by simp)
      exact this
    omega
  have hturan : H.edgeFinset.card ≤ SimpleGraph.turanNumber (Fintype.card S) 2 :=
    hH_cf3.card_edgeFinset_le
  rw [SimpleGraph.turanNumber_two, hcard_S] at hturan
  rw [hcard_edges, ← (crossingBound_eq_sub_two_sq_div_four hn).1]
  exact hturan

/-- **Proposition 2, Upper Bound (product form, `main.tex:524`)**:
Every MinBST has at most $(\lfloor n/2 \rfloor - 1)(\lceil n/2 \rceil - 1)$ crossings. -/
theorem crossingCount_le_prod_of_isMinBST [Fintype V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {c : V → Bool} {T : SimpleGraph V}
    (hp : EuclideanSpace.InGeneralPosition pos) (hcol : HasBothColors c) (hT : IsMinBST pos c T) :
    crossingCount pos T ≤ (Fintype.card V / 2 - 1) * ((Fintype.card V + 1) / 2 - 1) := by
  have hn : 2 ≤ Fintype.card V := (hasBothColors_iff_hasTwoColors.mp hcol).two_le_card
  have h := crossingCount_le_of_isMinBST hp hcol hT
  have hid := crossingBound_eq_sub_two_sq_div_four hn
  omega

/-- **Proposition 2, Upper Bound (integer form, `main.tex:511`)**:
In $\mathbb{Z}$, `crossingCount pos T ≤ n ^ 2 / 4 - n + 1`. -/
theorem crossingCount_le_int_of_isMinBST [Fintype V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {c : V → Bool} {T : SimpleGraph V}
    (hp : EuclideanSpace.InGeneralPosition pos) (hcol : HasBothColors c) (hT : IsMinBST pos c T) :
    (crossingCount pos T : ℤ) ≤ (Fintype.card V : ℤ) ^ 2 / 4 - (Fintype.card V : ℤ) + 1 := by
  have hn : 2 ≤ Fintype.card V := (hasBothColors_iff_hasTwoColors.mp hcol).two_le_card
  have h := crossingCount_le_of_isMinBST hp hcol hT
  have hid := crossingBound_eq_sub_two_sq_div_four hn
  rw [← hid.1] at h
  have hcast : (crossingCount pos T : ℤ) ≤ (((Fintype.card V - 2) ^ 2 / 4 : ℕ) : ℤ) := by
    exact_mod_cast h
  linarith [hid.2.2]

/-- **Proposition 3, Upper Bound (`\label{pp:localcrossings}`, `main.tex:530-537`)**:
For every set of $n \ge 3$ bichromatic points in general position in the plane, every edge of a
MinBST crosses at most $n - 3$ other edges. -/
theorem edgeCrossingCount_le_of_isMinBST [Fintype V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {c : V → Bool} {T : SimpleGraph V}
    (hp : EuclideanSpace.InGeneralPosition pos) (hcol : HasBothColors c) (hT : IsMinBST pos c T)
    (e : T.edgeSet) :
    edgeCrossingCount pos T e ≤ Fintype.card V - 3 := by
  classical
  have hT_tree : T.IsTree :=
    (isProperSpanningTree_iff.mp (isMinProperST_iff.mp (isMinBST_iff.mp hT)).1).1
  obtain ⟨e₀, he₀_free⟩ := exists_crossing_free_edge_of_isMinBST hp hcol hT
  rw [edgeCrossingCount_eq pos T e, SimpleGraph.degree]
  by_cases he : e = e₀
  · subst he
    have hemp : (crossingGraph pos T).neighborFinset e = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e' he'
      rw [SimpleGraph.mem_neighborFinset] at he'
      exact he₀_free e' he'
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _
  · have hsub : (crossingGraph pos T).neighborFinset e ⊆
        (Finset.univ.erase e).erase e₀ := by
      intro e' he'
      rw [SimpleGraph.mem_neighborFinset] at he'
      refine Finset.mem_erase.mpr ⟨fun h ↦ he₀_free e (h ▸ he'.symm),
        Finset.mem_erase.mpr ⟨he'.ne.symm, Finset.mem_univ _⟩⟩
    have hE_card : Fintype.card T.edgeSet = Fintype.card V - 1 := by
      have h1 := hT_tree.card_edgeFinset
      have h2 : Fintype.card T.edgeSet = T.edgeFinset.card := (Set.toFinset_card T.edgeSet).symm
      omega
    have hcard_er : ((Finset.univ.erase e).erase e₀).card = Fintype.card T.edgeSet - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm he, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ]
      omega
    have hle := Finset.card_le_card hsub
    omega

end CrossingBounds

end Papers.arxiv_2409_11614
