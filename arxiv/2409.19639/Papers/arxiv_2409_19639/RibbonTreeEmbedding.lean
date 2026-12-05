module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Lis, "Zeros of Planar Ising Models
   via Flat SU(2) Connections", arXiv:2409.19639, https://arxiv.org/abs/2409.19639, DOI:
   https://doi.org/10.1007/s00220-025-05516-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SurfaceEmbedding.DualRibbonTree
public import Papers.arxiv_2409_19639.SubdividedDecomposition

import Mathlib.Analysis.Convex.Segment
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spanning Forest Existence and Rooted Ribbon-Tree Box Layouts

This module builds the combinatorial and 2D box-layout infrastructure used to construct a
subdivided planar decomposition of any oriented immersion of a planar triangulation for
`arXiv:2409.19639` (*Zeros of Planar Ising Models via Flat SU(2) Connections* by Marcin Lis) under
standard Lean axioms:

1. **Spanning forest existence**: `exists_spanningAcyclic_le` extracts an acyclic spanning
   subgraph `T ≤ G` with `T.Reachable = G.Reachable`.
2. **Rooted dual spanning tree & contour intervals (`TreeBoxLayout`)**: given a spanning tree `T`
   of the primal graph `G` and a root dual dart `e₀`, develops parent/child dart classification on
   the dual complementary spanning tree `T_dual`, the contiguous subtree contour-interval theorem
   `TreeBoxLayout.subtree_contour_interval`, the injective vertex split index
   `TreeBoxLayout.splitIdx`, and the exact index ordering at root and non-root faces.
3. **2D box layout & open-segment separation**: defines `xCenter`, `yCenter`, `xSlot`, `archY`,
   and `closedBox` parameterized by radius `R > 0` and orientation sign `cwSign = ±1`, provides
   coordinate open-segment disjointness criteria (`openSegment_disjoint_of_re_lt`,
   `openSegment_disjoint_of_im_lt`, `openSegment_disjoint_of_re_eq_ne`,
   `openSegment_disjoint_of_im_eq_ne`), and proves pairwise box disjointness, equal-depth subtree
   strip separation, port depth separation, and non-crossing port-arch separation lemmas.

## Source correspondence

* `3d.tex`, lines 307–325: existence of a planar decomposition via
  a scaled planar drawing of the dual graph `G*` with disjoint face boxes and non-intersecting
  piecewise-linear edge connections.
-/

public section

universe u w

namespace Papers.arxiv_2409_19639

open SimpleGraph

/-! ### 1. Spanning forest existence -/

/-- Every simple graph `G` admits an acyclic subgraph `T ≤ G` with the same connected components
(`T.Reachable = G.Reachable`). -/
theorem exists_spanningAcyclic_le {V : Type*} (G : SimpleGraph V) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsAcyclic ∧ T.Reachable = G.Reachable :=
  G.exists_isAcyclic_reachable_eq_le

/-! ### 2. Pure 2D open-segment coordinate helper lemmas -/

section SegmentHelpers

/-- Real-part strict bounds on an open segment in `ℂ`. -/
theorem openSegment_re_mem_Ioo {a b z : ℂ} (hab : a.re < b.re) (hz : z ∈ openSegment ℝ a b) :
    a.re < z.re ∧ z.re < b.re := by
  rcases hz with ⟨s, t, hs, ht, hst, rfl⟩
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have h1 : s * a.re + t * b.re - a.re = t * (b.re - a.re) := by linear_combination a.re * hst
  have h2 : b.re - (s * a.re + t * b.re) = s * (b.re - a.re) := by linear_combination -b.re * hst
  exact ⟨by linarith [mul_pos ht (sub_pos.mpr hab)], by linarith [mul_pos hs (sub_pos.mpr hab)]⟩

/-- Real-part equality on a vertical open segment in `ℂ`. -/
theorem openSegment_re_eq {a b z : ℂ} (hab : a.re = b.re) (hz : z ∈ openSegment ℝ a b) :
    z.re = a.re := by
  rcases hz with ⟨s, t, _, _, hst, rfl⟩
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rw [← hab]; linear_combination a.re * hst

/-- Real-part closed bounds on an open segment in `ℂ`. -/
theorem openSegment_re_bounds {a b z : ℂ} (hz : z ∈ openSegment ℝ a b) :
    min a.re b.re ≤ z.re ∧ z.re ≤ max a.re b.re := by
  rcases hz with ⟨s, t, hs, ht, hst, rfl⟩
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have h1 : s * a.re + t * b.re - min a.re b.re =
      s * (a.re - min a.re b.re) + t * (b.re - min a.re b.re) := by
    linear_combination (min a.re b.re) * hst
  have h2 : max a.re b.re - (s * a.re + t * b.re) =
      s * (max a.re b.re - a.re) + t * (max a.re b.re - b.re) := by
    linear_combination -(max a.re b.re) * hst
  exact ⟨by linarith [mul_nonneg hs.le (sub_nonneg.mpr (min_le_left a.re b.re)),
      mul_nonneg ht.le (sub_nonneg.mpr (min_le_right a.re b.re))],
    by linarith [mul_nonneg hs.le (sub_nonneg.mpr (le_max_left a.re b.re)),
      mul_nonneg ht.le (sub_nonneg.mpr (le_max_right a.re b.re))]⟩

/-- Imaginary-part strict bounds on an open segment in `ℂ`. -/
theorem openSegment_im_mem_Ioo {a b z : ℂ} (hab : a.im < b.im) (hz : z ∈ openSegment ℝ a b) :
    a.im < z.im ∧ z.im < b.im := by
  rcases hz with ⟨s, t, hs, ht, hst, rfl⟩
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  have h1 : s * a.im + t * b.im - a.im = t * (b.im - a.im) := by linear_combination a.im * hst
  have h2 : b.im - (s * a.im + t * b.im) = s * (b.im - a.im) := by linear_combination -b.im * hst
  exact ⟨by linarith [mul_pos ht (sub_pos.mpr hab)], by linarith [mul_pos hs (sub_pos.mpr hab)]⟩

/-- Imaginary-part equality on a horizontal open segment in `ℂ`. -/
theorem openSegment_im_eq {a b z : ℂ} (hab : a.im = b.im) (hz : z ∈ openSegment ℝ a b) :
    z.im = a.im := by
  rcases hz with ⟨s, t, _, _, hst, rfl⟩
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  rw [← hab]; linear_combination a.im * hst

/-- Imaginary-part closed bounds on an open segment in `ℂ`. -/
theorem openSegment_im_bounds {a b z : ℂ} (hz : z ∈ openSegment ℝ a b) :
    min a.im b.im ≤ z.im ∧ z.im ≤ max a.im b.im := by
  rcases hz with ⟨s, t, hs, ht, hst, rfl⟩
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  have h1 : s * a.im + t * b.im - min a.im b.im =
      s * (a.im - min a.im b.im) + t * (b.im - min a.im b.im) := by
    linear_combination (min a.im b.im) * hst
  have h2 : max a.im b.im - (s * a.im + t * b.im) =
      s * (max a.im b.im - a.im) + t * (max a.im b.im - b.im) := by
    linear_combination -(max a.im b.im) * hst
  exact ⟨by linarith [mul_nonneg hs.le (sub_nonneg.mpr (min_le_left a.im b.im)),
      mul_nonneg ht.le (sub_nonneg.mpr (min_le_right a.im b.im))],
    by linarith [mul_nonneg hs.le (sub_nonneg.mpr (le_max_left a.im b.im)),
      mul_nonneg ht.le (sub_nonneg.mpr (le_max_right a.im b.im))]⟩

/-- Disjointness of two open segments separated by a vertical line (`<` vs `≤`). -/
theorem openSegment_disjoint_of_re_lt {a b p q : ℂ} {c : ℝ}
    (h1 : ∀ z ∈ openSegment ℝ a b, z.re < c) (h2 : ∀ w ∈ openSegment ℝ p q, c ≤ w.re) :
    Disjoint (openSegment ℝ a b) (openSegment ℝ p q) :=
  Set.disjoint_left.mpr fun z hz1 hz2 ↦ not_lt_of_ge (h2 z hz2) (h1 z hz1)

/-- Disjointness of two open segments separated by a horizontal line (`<` vs `≤`). -/
theorem openSegment_disjoint_of_im_lt {a b p q : ℂ} {c : ℝ}
    (h1 : ∀ z ∈ openSegment ℝ a b, z.im < c) (h2 : ∀ w ∈ openSegment ℝ p q, c ≤ w.im) :
    Disjoint (openSegment ℝ a b) (openSegment ℝ p q) :=
  Set.disjoint_left.mpr fun z hz1 hz2 ↦ not_lt_of_ge (h2 z hz2) (h1 z hz1)

/-- Disjointness of two open segments lying on distinct vertical lines. -/
theorem openSegment_disjoint_of_re_eq_ne {a b p q : ℂ}
    (h1 : a.re = b.re) (h2 : p.re = q.re) (hne : a.re ≠ p.re) :
    Disjoint (openSegment ℝ a b) (openSegment ℝ p q) :=
  Set.disjoint_left.mpr fun _ hz1 hz2 ↦
    hne ((openSegment_re_eq h1 hz1).symm.trans (openSegment_re_eq h2 hz2))

/-- Disjointness of two open segments lying on distinct horizontal lines. -/
theorem openSegment_disjoint_of_im_eq_ne {a b p q : ℂ}
    (h1 : a.im = b.im) (h2 : p.im = q.im) (hne : a.im ≠ p.im) :
    Disjoint (openSegment ℝ a b) (openSegment ℝ p q) :=
  Set.disjoint_left.mpr fun _ hz1 hz2 ↦
    hne ((openSegment_im_eq h1 hz1).symm.trans (openSegment_im_eq h2 hz2))

end SegmentHelpers

/-! ### 3. Tree distance and subtree helpers -/

section TreeHelpers

private lemma isTree_dist_eq_path_length {U : Type*} {T : SimpleGraph U}
    (hT : T.IsTree) (u v : U) (p : T.Walk u v) (hp : p.IsPath) : T.dist u v = p.length := by
  classical
  apply le_antisymm (T.dist_le p)
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist u v
  rw [← hq, ← (hT.existsUnique_path u v).unique q.toPath.2 hp]
  exact SimpleGraph.Walk.length_bypass_le_length q

private lemma isTree_dist_lt_natCard {U : Type*} [Finite U] {T : SimpleGraph U}
    (hT : T.IsTree) (u v : U) : T.dist u v < Nat.card U := by
  classical
  have _ : Fintype U := Fintype.ofFinite U
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path u v
  rw [isTree_dist_eq_path_length hT u v p hp, Nat.card_eq_fintype_card]
  have hlen : p.support.length ≤ Fintype.card U := hp.support_nodup.length_le_card
  rw [SimpleGraph.Walk.length_support] at hlen; omega

private lemma isTree_adj_dist_cases {U : Type*} {T : SimpleGraph U}
    (hT : T.IsTree) (u₀ a b : U) (hab : T.Adj a b) :
    T.dist u₀ b = T.dist u₀ a + 1 ∨ T.dist u₀ a = T.dist u₀ b + 1 := by
  classical
  obtain ⟨pa, hpa, hpa_u⟩ := hT.existsUnique_path u₀ a
  obtain ⟨pb, hpb, hpb_u⟩ := hT.existsUnique_path u₀ b
  rw [isTree_dist_eq_path_length hT u₀ a pa hpa, isTree_dist_eq_path_length hT u₀ b pb hpb]
  by_cases hba : b ∈ pa.support
  · have hpb_eq : pb = pa.takeUntil b hba := (hpb_u _ (hpa.takeUntil hba)).symm
    have hab_notMem : a ∉ pb.support := by
      rw [hpb_eq]; intro ha_in
      have hpos : 0 < (pa.dropUntil b hba).length := by
        rcases hd : pa.dropUntil b hba with _ | ⟨_, _⟩
        · exact absurd rfl hab.ne
        · simp
      have hsum := congrArg SimpleGraph.Walk.length (pa.take_spec hba)
      rw [SimpleGraph.Walk.length_append] at hsum
      have hpa_eq := (hpa_u _ ((hpa.takeUntil hba).takeUntil ha_in)).symm
      have hle := SimpleGraph.Walk.length_takeUntil_le_length (pa.takeUntil b hba) ha_in
      rw [← hpa_eq] at hle; omega
    right
    rw [(hpa_u _ (hpb.concat hab_notMem hab.symm)).symm, SimpleGraph.Walk.length_concat]
  · left
    rw [(hpb_u _ (hpa.concat hba hab)).symm, SimpleGraph.Walk.length_concat]

private lemma isTree_existsUnique_parent {U : Type*} {T : SimpleGraph U}
    (hT : T.IsTree) (u₀ u : U) (hu : u ≠ u₀) :
    ∃! p : U, T.Adj u p ∧ T.dist u₀ p + 1 = T.dist u₀ u := by
  classical
  obtain ⟨q, hq, hq_u⟩ := hT.existsUnique_path u u₀
  cases q with
  | nil => exact absurd rfl hu
  | @cons _ p _ hadj rest =>
    have hdist_u : T.dist u₀ u = rest.length + 1 := by
      rw [SimpleGraph.dist_comm, isTree_dist_eq_path_length hT u u₀ _ hq]; rfl
    have hdist_p : T.dist u₀ p = rest.length := by
      rw [SimpleGraph.dist_comm, isTree_dist_eq_path_length hT p u₀ rest hq.of_cons]
    refine ⟨p, ⟨hadj, by omega⟩, fun p' ⟨hadj', hdist'⟩ ↦ ?_⟩
    obtain ⟨q', hq', _⟩ := hT.existsUnique_path p' u₀
    have hq'_len : q'.length = T.dist u₀ p' := by
      rw [SimpleGraph.dist_comm, isTree_dist_eq_path_length hT p' u₀ q' hq']
    have hu_notMem' : u ∉ q'.support := fun hu_in ↦ by
      have hdist_le : T.dist u₀ u ≤ (q'.dropUntil u hu_in).length := by
        rw [SimpleGraph.dist_comm]; exact T.dist_le _
      have hsum := congrArg SimpleGraph.Walk.length (q'.take_spec hu_in)
      rw [SimpleGraph.Walk.length_append] at hsum; omega
    have hsup := congrArg (fun w ↦ w.support.tail.head?)
      (hq_u (SimpleGraph.Walk.cons hadj' q') (SimpleGraph.Walk.IsPath.cons hq' hu_notMem'))
    simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hsup
    rw [List.head?_eq_some_head (SimpleGraph.Walk.support_ne_nil q'),
      List.head?_eq_some_head (SimpleGraph.Walk.support_ne_nil rest),
      SimpleGraph.Walk.head_support, SimpleGraph.Walk.head_support] at hsup
    exact Option.some.inj hsup

private lemma isTree_deleteEdges_not_reachable_symm {U : Type*} {T : SimpleGraph U}
    (hT : T.IsTree) {a b : U} (hab : T.Adj a b) :
    ¬ (T.deleteEdges {s(a, b)}).Reachable b a := by
  rw [Sym2.eq_swap]
  exact SimpleGraph.isBridge_iff.mp
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hab.symm)

private lemma walk_reachable_deleteEdges_of_notMem {U : Type*} {T : SimpleGraph U}
    {a b x y : U} (q : T.Walk x y) (hnb : ∀ z ∈ q.support, z ≠ b) :
    (T.deleteEdges {s(a, b)}).Reachable x y := by
  induction q with
  | nil => exact Reachable.refl _
  | @cons x m _ hadj _ ih =>
    have hne : s(x, m) ≠ s(a, b) := fun heq ↦ by
      rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_right a b) with rfl | rfl <;>
        exact hnb b (by simp) rfl
    exact (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hne⟩).reachable.trans
      (ih fun z hz ↦ hnb z (by simp [hz]))

private lemma isTree_deleteEdges_not_reachable_root {U : Type*} {T : SimpleGraph U}
    (hT : T.IsTree) {u₀ a b : U} (hab : T.Adj a b)
    (hdist : T.dist u₀ b = T.dist u₀ a + 1) :
    ¬ (T.deleteEdges {s(a, b)}).Reachable b u₀ := by
  classical
  obtain ⟨pa, hpa, _⟩ := hT.existsUnique_path u₀ a
  have hpa_len : pa.length = T.dist u₀ a := (isTree_dist_eq_path_length hT u₀ a pa hpa).symm
  have hb_notMem : b ∉ pa.support := fun hb_in ↦ by
    have hle1 : T.dist u₀ b ≤ (pa.takeUntil b hb_in).length := T.dist_le _
    have hle2 := SimpleGraph.Walk.length_takeUntil_le_length pa hb_in; omega
  intro hbu₀
  exact isTree_deleteEdges_not_reachable_symm hT hab
    (hbu₀.trans (walk_reachable_deleteEdges_of_notMem pa fun z hz hzb ↦ hb_notMem (hzb ▸ hz)))

private lemma isTree_subtree_dist_ge {U : Type*} {T : SimpleGraph U}
    (hT : T.IsTree) {u₀ a b v : U} (hab : T.Adj a b)
    (hdist : T.dist u₀ b = T.dist u₀ a + 1)
    (hv : (T.deleteEdges {s(a, b)}).Reachable b v) :
    T.dist u₀ b ≤ T.dist u₀ v ∧ (T.dist u₀ v = T.dist u₀ b → v = b) := by
  classical
  have hbridge := isTree_deleteEdges_not_reachable_symm hT hab
  obtain ⟨pa, hpa, _⟩ := hT.existsUnique_path u₀ a
  have hpa_len : pa.length = T.dist u₀ a := (isTree_dist_eq_path_length hT u₀ a pa hpa).symm
  have hb_notMem : b ∉ pa.support := fun hb_in ↦ by
    have hle1 : T.dist u₀ b ≤ (pa.takeUntil b hb_in).length := T.dist_le _
    have hle2 := SimpleGraph.Walk.length_takeUntil_le_length pa hb_in; omega
  have hpa_del : ∀ w ∈ pa.support, (T.deleteEdges {s(a, b)}).Reachable w a := fun w hw ↦
    walk_reachable_deleteEdges_of_notMem (pa.dropUntil w hw) fun z hz hzb ↦
      hb_notMem (hzb ▸ SimpleGraph.Walk.support_dropUntil_subset_support pa hw hz)
  obtain ⟨r0⟩ := hv; let r := r0.toPath
  have hr_map : (r.1.mapLe (SimpleGraph.deleteEdges_le _)).IsPath :=
    r.2.mapLe (SimpleGraph.deleteEdges_le _)
  have hfull_path : ((pa.concat hab).append (r.1.mapLe (SimpleGraph.deleteEdges_le _))).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
    refine ⟨(hpa.concat hb_notMem hab).support_nodup, hr_map.support_nodup.tail,
      fun z hz1 w hz2 hzw ↦ ?_⟩
    subst hzw
    have hz2_full := List.mem_of_mem_tail hz2
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz1
    rcases hz1 with hzpa | rfl
    · have hz2' : z ∈ r.1.support := by
        simpa [SimpleGraph.Walk.mapLe, SimpleGraph.Walk.support_map] using hz2_full
      exact hbridge ((r.1.takeUntil z hz2').reachable.trans (hpa_del z hzpa))
    · cases hs : (r.1.mapLe (SimpleGraph.deleteEdges_le _)).support with
      | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil _)
      | cons x tl =>
        have hx : x = z := by
          have h1 := congrArg List.head? hs
          rw [List.head?_eq_some_head (SimpleGraph.Walk.support_ne_nil _),
            SimpleGraph.Walk.head_support] at h1
          exact (Option.some.inj h1).symm
        have hnd := hr_map.support_nodup
        rw [hs, hx, List.nodup_cons] at hnd
        rw [hs, List.tail_cons] at hz2; exact hnd.1 hz2
  have hdist_v : T.dist u₀ v = T.dist u₀ b + r.1.length := by
    rw [isTree_dist_eq_path_length hT u₀ v _ hfull_path, SimpleGraph.Walk.length_append,
      SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_mapLe, hpa_len, hdist]
  exact ⟨by omega, fun heq ↦ (SimpleGraph.Walk.eq_of_length_eq_zero (p := r.1) (by omega)).symm⟩

end TreeHelpers

/-! ### 4. Rooted ribbon-tree box layout `TreeBoxLayout` -/

/-- A rooted ribbon-tree layout on the dual complementary spanning tree of a triangulated planar
surface embedding `Φ`, parameterized by a primal spanning tree `primalTree`, a root dual dart
`rootDart`, a positive radius scale `radius`, and a horizontal orientation sign `cwSign = ±1`. -/
structure TreeBoxLayout {V : Type u} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})
    (htri : Φ.IsTriangulation) (ho : Φ.IsConsistentOrientation)
    (hχ : Φ.eulerChar = 2) (hsd : Φ.IsSimpleDual) where
  /-- Spanning acyclic subgraph `T ≤ G` of the primal graph. -/
  primalTree : SimpleGraph V
  /-- `primalTree` is a subgraph of `G`. -/
  primalTree_le : primalTree ≤ G
  /-- `primalTree` is acyclic. -/
  primalTree_acyc : primalTree.IsAcyclic
  /-- `primalTree` preserves reachability of `G`. -/
  primalTree_reach : primalTree.Reachable = G.Reachable
  /-- Base dual dart `e₀` whose source face is the tree root `u₀ = e₀.fst`. -/
  rootDart : Φ.dualGraph.Dart
  /-- Positive radius scale `R > 0` enclosing each face box's inner ring. -/
  radius : ℝ
  /-- Strict positivity of `radius`. -/
  radius_pos : 0 < radius
  /-- Horizontal orientation sign (`±1`) aligning contour order with face spoke directions. -/
  cwSign : ℝ
  /-- Unit-sign condition `cwSign ^ 2 = 1`. -/
  cwSign_sq : cwSign ^ 2 = 1

namespace TreeBoxLayout

variable {V : Type u} {G : SimpleGraph V} {Φ : G.SurfaceEmbedding.{u, w}}
  {htri : Φ.IsTriangulation} {ho : Φ.IsConsistentOrientation}
  {hχ : Φ.eulerChar = 2} {hsd : Φ.IsSimpleDual}

/-- Strongness extracted from `htri`. -/
theorem isStrong (_L : TreeBoxLayout Φ htri ho hχ hsd) : Φ.IsStrong :=
  (Φ.isTriangulation_iff.mp htri).1

section API
variable (L : TreeBoxLayout Φ htri ho hχ hsd)

/-- The dual complementary spanning tree on `Φ.Face`. -/
def dualTree : SimpleGraph Φ.Face := Φ.dualComplSpanningTree L.isStrong ho hsd L.primalTree
theorem dualTree_def : L.dualTree = Φ.dualComplSpanningTree L.isStrong ho hsd L.primalTree := by rfl
theorem dualTree_isTree : L.dualTree.IsTree :=
  Φ.dualComplSpanningTree_isTree L.isStrong ho hχ hsd
    L.primalTree_le L.primalTree_acyc L.primalTree_reach
theorem dualTree_le : L.dualTree ≤ Φ.dualGraph :=
  Φ.dualComplSpanningTree_le L.isStrong ho hsd L.primalTree

/-- The root face `u₀ = L.rootDart.fst`. -/
def root : Φ.Face := L.rootDart.fst
theorem root_def : L.root = L.rootDart.fst := by rfl

/-- The dual vertex-rotation permutation `dualVertRotPerm`. -/
noncomputable def rot : Equiv.Perm Φ.dualGraph.Dart := Φ.dualVertRotPerm L.isStrong ho hsd
theorem rot_def : L.rot = Φ.dualVertRotPerm L.isStrong ho hsd := by rfl
@[simp, grind =] theorem rot_fst (e : Φ.dualGraph.Dart) : (L.rot e).fst = e.fst :=
  Φ.dualVertRotPerm_fst L.isStrong ho hsd e

/-- On a triangulation, `L.rot ^ 3 = 1` at every dual dart. -/
theorem rot_cubed (e : Φ.dualGraph.Dart) : L.rot (L.rot (L.rot e)) = e := by
  have hper : Function.IsPeriodicPt L.rot 3 e := by
    rw [← Φ.dualVertRotPerm_minimalPeriod_of_isTriangulation htri ho hsd e]
    exact Function.isPeriodicPt_minimalPeriod _ _
  simpa [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply'] using hper

/-- Distinctness of the three darts `e, L.rot e, L.rot (L.rot e)` around a triangular face. -/
theorem rot_three_ne (e : Φ.dualGraph.Dart) :
    e ≠ L.rot e ∧ e ≠ L.rot (L.rot e) ∧ L.rot e ≠ L.rot (L.rot e) := by
  have hmin : Function.minimalPeriod L.rot e = 3 :=
    Φ.dualVertRotPerm_minimalPeriod_of_isTriangulation htri ho hsd e
  have h1 : L.rot e ≠ e := fun h ↦ by
    have := (show Function.IsPeriodicPt L.rot 1 e from h).minimalPeriod_le (by omega); omega
  have h2 : L.rot (L.rot e) ≠ e := fun h ↦ by
    have := (show Function.IsPeriodicPt L.rot 2 e from h).minimalPeriod_le (by omega); omega
  exact ⟨h1.symm, h2.symm, fun h ↦ h1 (L.rot.injective h.symm)⟩

/-- Every dart `d` with `d.fst = e.fst` equals one of `e`, `L.rot e`, or `L.rot (L.rot e)`. -/
theorem eq_rot_cases {e d : Φ.dualGraph.Dart} (hfst : d.fst = e.fst) :
    d = e ∨ d = L.rot e ∨ d = L.rot (L.rot e) := by
  have h3 : (L.rot ^ 3) e = e := by simpa [pow_succ', Equiv.Perm.mul_apply] using L.rot_cubed e
  have hmul : ∀ m : ℕ, (L.rot ^ (3 * m)) e = e := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, h3, ih]
  have hfin : ∀ k : ℕ, ∃ r < 3, (L.rot ^ k) e = (L.rot ^ r) e := fun k ↦ by
    refine ⟨k % 3, Nat.mod_lt k (by omega), ?_⟩
    conv_lhs => rw [show k = k % 3 + 3 * (k / 3) by omega, pow_add]
    rw [Equiv.Perm.mul_apply, hmul (k / 3)]
  obtain ⟨z, rfl⟩ := (Φ.dualVertRotPerm_sameCycle_iff L.isStrong ho hsd).mpr hfst.symm
  have hex : ∃ r < 3, (L.rot ^ z) e = (L.rot ^ r) e := by
    cases z with
    | ofNat k => exact hfin k
    | negSucc k =>
      have hpos : (L.rot ^ Int.negSucc k) e = (L.rot ^ (2 * (k + 1))) e := by
        apply (L.rot ^ (k + 1)).injective
        rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add,
          show ((k + 1 : ℕ) : ℤ) + Int.negSucc k = 0 by omega, zpow_zero, Equiv.Perm.one_apply,
          zpow_natCast, ← Equiv.Perm.mul_apply, ← pow_add,
          show k + 1 + 2 * (k + 1) = 3 * (k + 1) by omega, hmul (k + 1)]
      obtain ⟨r, hr, hrm⟩ := hfin (2 * (k + 1)); exact ⟨r, hr, hpos.trans hrm⟩
  obtain ⟨r, hr, heq⟩ := hex
  rw [← L.rot_def, heq]
  have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases this with rfl | rfl | rfl
  · left; simp
  · right; left; simp
  · right; right; simp [pow_succ', Equiv.Perm.mul_apply]

/-- The ribbon-tree contour permutation on `Φ.dualGraph.Dart`. -/
noncomputable def contourPerm : Equiv.Perm Φ.dualGraph.Dart :=
  Φ.dualTreeContourPerm L.isStrong ho hsd L.primalTree
theorem contourPerm_def : L.contourPerm = Φ.dualTreeContourPerm L.isStrong ho hsd L.primalTree := by
  rfl

/-- The contour equivalence `Fin (Nat.card Φ.dualGraph.Dart) ≃ Φ.dualGraph.Dart`. -/
noncomputable def contourEquiv : Fin (Nat.card Φ.dualGraph.Dart) ≃ Φ.dualGraph.Dart :=
  Φ.dualTreeContourEquiv L.isStrong ho hχ hsd L.primalTree_le L.primalTree_acyc
    L.primalTree_reach L.rootDart
theorem contourEquiv_def :
    L.contourEquiv = Φ.dualTreeContourEquiv L.isStrong ho hχ hsd L.primalTree_le
      L.primalTree_acyc L.primalTree_reach L.rootDart := by rfl

/-- The contour index equivalence `Φ.dualGraph.Dart ≃ Fin (Nat.card Φ.dualGraph.Dart)`. -/
noncomputable def contourIdx : Φ.dualGraph.Dart ≃ Fin (Nat.card Φ.dualGraph.Dart) :=
  Φ.dualTreeContourIdx L.isStrong ho hχ hsd L.primalTree_le L.primalTree_acyc
    L.primalTree_reach L.rootDart
theorem contourIdx_def :
    L.contourIdx = Φ.dualTreeContourIdx L.isStrong ho hχ hsd L.primalTree_le
      L.primalTree_acyc L.primalTree_reach L.rootDart := by rfl

@[simp, grind =] theorem contourEquiv_contourIdx (e : Φ.dualGraph.Dart) :
    L.contourEquiv (L.contourIdx e) = e :=
  Φ.dualTreeContourEquiv_dualTreeContourIdx L.isStrong ho hχ hsd L.primalTree_le
    L.primalTree_acyc L.primalTree_reach L.rootDart e

@[simp, grind =] theorem contourIdx_contourEquiv (i : Fin (Nat.card Φ.dualGraph.Dart)) :
    L.contourIdx (L.contourEquiv i) = i :=
  Φ.dualTreeContourIdx_dualTreeContourEquiv L.isStrong ho hχ hsd L.primalTree_le
    L.primalTree_acyc L.primalTree_reach L.rootDart i

@[simp, grind =] theorem contourIdx_rootDart : (L.contourIdx L.rootDart : ℕ) = 0 := by
  have hpos : 0 < Nat.card Φ.dualGraph.Dart :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) (L.contourIdx L.rootDart).2
  have h0 : L.contourEquiv ⟨0, hpos⟩ = L.rootDart := by
    rw [contourEquiv_def, Φ.dualTreeContourEquiv_apply]; simp
  have := congrArg L.contourIdx h0
  rw [contourIdx_contourEquiv] at this; exact congrArg Fin.val this.symm

/-- Tree depth `L.dualTree.dist L.root u` of a face `u`. -/
noncomputable def depth (u : Φ.Face) : ℕ := L.dualTree.dist L.root u
theorem depth_def (u : Φ.Face) : L.depth u = L.dualTree.dist L.root u := by rfl
@[simp, grind =] theorem depth_root : L.depth L.root = 0 := by
  rw [depth_def, SimpleGraph.dist_self]

theorem depth_pos_of_ne_root {u : Φ.Face} (hu : u ≠ L.root) : 0 < L.depth u := by
  rw [depth_def]; by_contra h0
  rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp (Nat.eq_zero_of_not_pos h0) with
    h | h
  · exact hu h.symm
  · exact h (L.dualTree_isTree.connected.preconnected L.root u)

theorem depth_lt_card_face (u : Φ.Face) : L.depth u < Nat.card Φ.Face := by
  have _ : Finite Φ.Face := Φ.finite_face
  exact isTree_dist_lt_natCard L.dualTree_isTree L.root u

/-- Predicate holding when a dual dart `e` belongs to `L.dualTree`. -/
def isTreeDart (e : Φ.dualGraph.Dart) : Prop := e.edge ∈ L.dualTree.edgeSet
theorem isTreeDart_def (e : Φ.dualGraph.Dart) :
    L.isTreeDart e = (e.edge ∈ L.dualTree.edgeSet) := by rfl
@[simp, grind =] theorem isTreeDart_iff (e : Φ.dualGraph.Dart) :
    L.isTreeDart e ↔ e.edge ∈ L.dualTree.edgeSet := Iff.rfl
@[grind =] theorem isTreeDart_symm (e : Φ.dualGraph.Dart) :
    L.isTreeDart e.symm ↔ L.isTreeDart e := by simp [isTreeDart_iff, Dart.edge_symm]

theorem contourPerm_apply_of_isTreeDart {e : Φ.dualGraph.Dart} (h : L.isTreeDart e) :
    L.contourPerm e = L.rot e.symm :=
  Φ.dualTreeContourPerm_apply_of_notMem L.isStrong ho hsd
    ((Φ.dualComplSpanningTree_edge_mem_iff L.isStrong ho hsd L.primalTree e).mp h)

theorem contourPerm_apply_of_not_isTreeDart {e : Φ.dualGraph.Dart} (h : ¬ L.isTreeDart e) :
    L.contourPerm e = L.rot e :=
  Φ.dualTreeContourPerm_apply_of_mem L.isStrong ho hsd
    (not_not.mp (mt (Φ.dualComplSpanningTree_edge_mem_iff L.isStrong ho hsd L.primalTree e).mpr h))

/-- Predicate holding when `e` is a tree dart pointing away from `L.root`. -/
def isChildDart (e : Φ.dualGraph.Dart) : Prop :=
  L.isTreeDart e ∧ L.depth e.snd = L.depth e.fst + 1
theorem isChildDart_def (e : Φ.dualGraph.Dart) :
    L.isChildDart e = (L.isTreeDart e ∧ L.depth e.snd = L.depth e.fst + 1) := by rfl
@[simp, grind =] theorem isChildDart_iff (e : Φ.dualGraph.Dart) :
    L.isChildDart e ↔ L.isTreeDart e ∧ L.depth e.snd = L.depth e.fst + 1 := Iff.rfl

/-- Predicate holding when `e` is a tree dart pointing toward `L.root`. -/
def isParentDart (e : Φ.dualGraph.Dart) : Prop :=
  L.isTreeDart e ∧ L.depth e.snd + 1 = L.depth e.fst
theorem isParentDart_def (e : Φ.dualGraph.Dart) :
    L.isParentDart e = (L.isTreeDart e ∧ L.depth e.snd + 1 = L.depth e.fst) := by rfl
@[simp, grind =] theorem isParentDart_iff (e : Φ.dualGraph.Dart) :
    L.isParentDart e ↔ L.isTreeDart e ∧ L.depth e.snd + 1 = L.depth e.fst := Iff.rfl
@[grind =] theorem isParentDart_symm_iff (e : Φ.dualGraph.Dart) :
    L.isParentDart e.symm ↔ L.isChildDart e := by simp [isParentDart_iff, isChildDart_iff, eq_comm]
@[grind =] theorem isChildDart_symm_iff (e : Φ.dualGraph.Dart) :
    L.isChildDart e.symm ↔ L.isParentDart e := by simp [isParentDart_iff, isChildDart_iff, eq_comm]

theorem isChildDart_or_isParentDart {e : Φ.dualGraph.Dart} (h : L.isTreeDart e) :
    L.isChildDart e ∨ L.isParentDart e := by
  rcases isTree_adj_dist_cases L.dualTree_isTree L.root e.fst e.snd
      (L.dualTree.mem_edgeSet.mp h) with h1 | h2
  · exact Or.inl ⟨h, h1⟩
  · exact Or.inr ⟨h, h2.symm⟩

/-- Unique parent dart of a non-root face `u ≠ L.root`. -/
noncomputable def parentDart {u : Φ.Face} (hu : u ≠ L.root) : Φ.dualGraph.Dart :=
  let h := isTree_existsUnique_parent L.dualTree_isTree L.root u hu
  ⟨(u, h.choose), L.dualTree_le h.choose_spec.1.1⟩

theorem parentDart_fst {u : Φ.Face} (hu : u ≠ L.root) : (L.parentDart hu).fst = u := by rfl

theorem isParentDart_parentDart {u : Φ.Face} (hu : u ≠ L.root) :
    L.isParentDart (L.parentDart hu) := by
  let h := isTree_existsUnique_parent L.dualTree_isTree L.root u hu
  exact ⟨L.dualTree.mem_edgeSet.mpr h.choose_spec.1.1, h.choose_spec.1.2⟩

theorem eq_parentDart_of_isParentDart {u : Φ.Face} (hu : u ≠ L.root) {e : Φ.dualGraph.Dart}
    (hfst : e.fst = u) (hp : L.isParentDart e) : e = L.parentDart hu := by
  let h := isTree_existsUnique_parent L.dualTree_isTree L.root u hu
  have hsnd := h.choose_spec.2 e.snd ⟨hfst ▸ L.dualTree.mem_edgeSet.mp hp.1, hfst ▸ hp.2⟩
  exact Dart.ext _ _ (Prod.ext hfst hsnd)

/-- Distinguished vertical dart at `u`: `L.rot L.rootDart` at `L.root`, `L.parentDart hu` else. -/
noncomputable def distDart (u : Φ.Face) : Φ.dualGraph.Dart :=
  @dite _ (u = L.root) (Classical.propDecidable _)
    (fun _ ↦ L.rot L.rootDart) (fun hu ↦ L.parentDart hu)
theorem distDart_def (u : Φ.Face) :
    L.distDart u = @dite _ (u = L.root) (Classical.propDecidable _)
      (fun _ ↦ L.rot L.rootDart) (fun hu ↦ L.parentDart hu) := by rfl
@[simp, grind =] theorem distDart_root : L.distDart L.root = L.rot L.rootDart := by
  rw [distDart_def]; split_ifs with h <;> first | rfl | exact absurd rfl h
theorem distDart_of_ne_root {u : Φ.Face} (hu : u ≠ L.root) : L.distDart u = L.parentDart hu := by
  rw [distDart_def]; split_ifs with h <;> first | exact absurd h hu | rfl
@[simp, grind =] theorem distDart_fst (u : Φ.Face) : (L.distDart u).fst = u := by
  by_cases hu : u = L.root
  · subst hu; rw [distDart_root, rot_fst, root_def]
  · rw [distDart_of_ne_root L hu, parentDart_fst]

/-- Right outgoing dart at `u`: `L.rootDart` at `L.root`, `L.rot (L.parentDart hu)` else. -/
noncomputable def rightDart (u : Φ.Face) : Φ.dualGraph.Dart :=
  @dite _ (u = L.root) (Classical.propDecidable _)
    (fun _ ↦ L.rootDart) (fun hu ↦ L.rot (L.parentDart hu))
theorem rightDart_def (u : Φ.Face) :
    L.rightDart u = @dite _ (u = L.root) (Classical.propDecidable _)
      (fun _ ↦ L.rootDart) (fun hu ↦ L.rot (L.parentDart hu)) := by rfl
@[simp, grind =] theorem rightDart_root : L.rightDart L.root = L.rootDart := by
  rw [rightDart_def]; split_ifs with h <;> first | rfl | exact absurd rfl h
theorem rightDart_of_ne_root {u : Φ.Face} (hu : u ≠ L.root) :
    L.rightDart u = L.rot (L.parentDart hu) := by
  rw [rightDart_def]; split_ifs with h <;> first | exact absurd h hu | rfl
@[simp, grind =] theorem rightDart_fst (u : Φ.Face) : (L.rightDart u).fst = u := by
  by_cases hu : u = L.root
  · subst hu; rw [rightDart_root, root_def]
  · rw [rightDart_of_ne_root L hu, rot_fst, parentDart_fst]

/-- Left outgoing dart at `u`: `L.rot (L.rot L.rootDart)` at `L.root`,
`L.rot (L.rot (L.parentDart hu))` else. -/
noncomputable def leftDart (u : Φ.Face) : Φ.dualGraph.Dart :=
  @dite _ (u = L.root) (Classical.propDecidable _)
    (fun _ ↦ L.rot (L.rot L.rootDart)) (fun hu ↦ L.rot (L.rot (L.parentDart hu)))
theorem leftDart_def (u : Φ.Face) :
    L.leftDart u = @dite _ (u = L.root) (Classical.propDecidable _)
      (fun _ ↦ L.rot (L.rot L.rootDart)) (fun hu ↦ L.rot (L.rot (L.parentDart hu))) := by rfl
@[simp, grind =] theorem leftDart_root : L.leftDart L.root = L.rot (L.rot L.rootDart) := by
  rw [leftDart_def]; split_ifs with h <;> first | rfl | exact absurd rfl h
theorem leftDart_of_ne_root {u : Φ.Face} (hu : u ≠ L.root) :
    L.leftDart u = L.rot (L.rot (L.parentDart hu)) := by
  rw [leftDart_def]; split_ifs with h <;> first | exact absurd h hu | rfl
@[simp, grind =] theorem leftDart_fst (u : Φ.Face) : (L.leftDart u).fst = u := by
  by_cases hu : u = L.root
  · subst hu; rw [leftDart_root, rot_fst, rot_fst, root_def]
  · rw [leftDart_of_ne_root L hu, rot_fst, rot_fst, parentDart_fst]

theorem dart_eq_dist_or_right_or_left (e : Φ.dualGraph.Dart) :
    e = L.distDart e.fst ∨ e = L.rightDart e.fst ∨ e = L.leftDart e.fst := by
  by_cases hu : e.fst = L.root
  · rcases L.eq_rot_cases (e := L.rootDart) (d := e) (hu.trans L.root_def) with h0 | h1 | h2
    · exact Or.inr (Or.inl (by rw [hu, rightDart_root]; exact h0))
    · exact Or.inl (by rw [hu, distDart_root]; exact h1)
    · exact Or.inr (Or.inr (by rw [hu, leftDart_root]; exact h2))
  · rcases L.eq_rot_cases (e := L.parentDart hu) (d := e) rfl with h0 | h1 | h2
    · exact Or.inl (by rw [distDart_of_ne_root L hu]; exact h0)
    · exact Or.inr (Or.inl (by rw [rightDart_of_ne_root L hu]; exact h1))
    · exact Or.inr (Or.inr (by rw [leftDart_of_ne_root L hu]; exact h2))

theorem dist_right_left_ne (u : Φ.Face) :
    L.distDart u ≠ L.rightDart u ∧ L.distDart u ≠ L.leftDart u ∧
      L.rightDart u ≠ L.leftDart u := by
  by_cases hu : u = L.root
  · subst hu; obtain ⟨h1, h2, h3⟩ := L.rot_three_ne L.rootDart
    rw [distDart_root, rightDart_root, leftDart_root]; exact ⟨h1.symm, h3, h2⟩
  · obtain ⟨h1, h2, h3⟩ := L.rot_three_ne (L.parentDart hu)
    rw [distDart_of_ne_root L hu, rightDart_of_ne_root L hu, leftDart_of_ne_root L hu]
    exact ⟨h1, h2, h3⟩

theorem isChildDart_of_ne_parent {e : Φ.dualGraph.Dart}
    (ht : L.isTreeDart e) (hnp : ¬ L.isParentDart e) : L.isChildDart e :=
  (L.isChildDart_or_isParentDart ht).resolve_right hnp

theorem isChildDart_rightDart {u : Φ.Face} (ht : L.isTreeDart (L.rightDart u)) :
    L.isChildDart (L.rightDart u) := by
  refine L.isChildDart_of_ne_parent ht fun hp ↦ ?_
  by_cases hu : u = L.root
  · have := hp.2; rw [rightDart_fst, hu, depth_root] at this; omega
  · exact (L.dist_right_left_ne u).1
      ((L.distDart_of_ne_root hu).trans
        (L.eq_parentDart_of_isParentDart hu (L.rightDart_fst u) hp).symm)

theorem isChildDart_leftDart {u : Φ.Face} (ht : L.isTreeDart (L.leftDart u)) :
    L.isChildDart (L.leftDart u) := by
  refine L.isChildDart_of_ne_parent ht fun hp ↦ ?_
  by_cases hu : u = L.root
  · have := hp.2; rw [leftDart_fst, hu, depth_root] at this; omega
  · exact (L.dist_right_left_ne u).2.1
      ((L.distDart_of_ne_root hu).trans
        (L.eq_parentDart_of_isParentDart hu (L.leftDart_fst u) hp).symm)

theorem isChildDart_distDart_root (ht : L.isTreeDart (L.distDart L.root)) :
    L.isChildDart (L.distDart L.root) := by
  refine L.isChildDart_of_ne_parent ht fun hp ↦ ?_
  have := hp.2; rw [distDart_fst, depth_root] at this; omega

end API

/-! ### 5. Subtree contour intervals and injective split indices -/

/-- The set of faces in the subtree below a tree dart `e`. -/
def subtreeVerts (L : TreeBoxLayout Φ htri ho hχ hsd) (e : Φ.dualGraph.Dart) : Set Φ.Face :=
  {v | (L.dualTree.deleteEdges {e.edge}).Reachable e.snd v}
theorem subtreeVerts_def (L : TreeBoxLayout Φ htri ho hχ hsd) (e : Φ.dualGraph.Dart) :
    L.subtreeVerts e = {v | (L.dualTree.deleteEdges {e.edge}).Reachable e.snd v} := by rfl
@[simp, grind =] theorem mem_subtreeVerts_iff (L : TreeBoxLayout Φ htri ho hχ hsd)
    (e : Φ.dualGraph.Dart) (v : Φ.Face) :
    v ∈ L.subtreeVerts e ↔ (L.dualTree.deleteEdges {e.edge}).Reachable e.snd v := Iff.rfl

theorem subtreeVerts_depth_ge (L : TreeBoxLayout Φ htri ho hχ hsd)
    {e : Φ.dualGraph.Dart} (he : L.isChildDart e) {v : Φ.Face} (hv : v ∈ L.subtreeVerts e) :
    L.depth e.snd ≤ L.depth v ∧ (L.depth v = L.depth e.snd → v = e.snd) :=
  isTree_subtree_dist_ge L.dualTree_isTree (L.dualTree.mem_edgeSet.mp he.1) he.2 hv

/-- **Subtree Contour Interval Theorem**: for any child dart `e`,
`contourIdx e < contourIdx e.symm`, and `d` lies in `(contourIdx e, contourIdx e.symm]` iff
`d.fst ∈ L.subtreeVerts e`. -/
theorem subtree_contour_interval (L : TreeBoxLayout Φ htri ho hχ hsd)
    {e : Φ.dualGraph.Dart} (he : L.isChildDart e) :
    L.contourIdx e < L.contourIdx e.symm ∧
      ∀ d : Φ.dualGraph.Dart,
        (L.contourIdx e < L.contourIdx d ∧ L.contourIdx d ≤ L.contourIdx e.symm) ↔
          d.fst ∈ L.subtreeVerts e := by
  let S : Set Φ.Face := L.subtreeVerts e
  let T' := L.dualTree.deleteEdges {e.edge}
  let seq := L.contourEquiv
  let idx := L.contourIdx
  let σ := L.contourPerm
  let N := Nat.card Φ.dualGraph.Dart
  have hadj : L.dualTree.Adj e.fst e.snd := L.dualTree.mem_edgeSet.mp he.1
  have hsnd_mem : e.snd ∈ S := Reachable.refl _
  have hfst_notMem : e.fst ∉ S :=
    isTree_deleteEdges_not_reachable_symm L.dualTree_isTree hadj
  have hroot_notMem : L.root ∉ S :=
    isTree_deleteEdges_not_reachable_root L.dualTree_isTree hadj he.2
  have hstep_inv : ∀ d : Φ.dualGraph.Dart, d ≠ e → d ≠ e.symm →
      ((σ d).fst ∈ S ↔ d.fst ∈ S) := fun d hde hdes ↦ by
    by_cases hdt : L.isTreeDart d
    · rw [L.contourPerm_apply_of_isTreeDart hdt, rot_fst]
      have hedge_ne : d.edge ≠ e.edge := fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hde (Dart.ext _ _ (Prod.ext h1 h2))
        · exact hdes (Dart.ext _ _ (Prod.ext h1 h2))
      have hadj' : T'.Adj d.fst d.snd :=
        SimpleGraph.deleteEdges_adj.mpr ⟨L.dualTree.mem_edgeSet.mp hdt, hedge_ne⟩
      exact ⟨fun h ↦ h.trans hadj'.symm.reachable, fun h ↦ h.trans hadj'.reachable⟩
    · rw [L.contourPerm_apply_of_not_isTreeDart hdt, rot_fst]
  have hseq_step : ∀ (k : ℕ) (hk : k + 1 < N),
      seq ⟨k + 1, hk⟩ = σ (seq ⟨k, Nat.lt_of_succ_lt hk⟩) := fun k _ ↦ by
    dsimp only [seq, σ]
    rw [contourEquiv_def, contourPerm_def, Φ.dualTreeContourEquiv_apply,
      Φ.dualTreeContourEquiv_apply, pow_succ', Equiv.Perm.mul_apply]
  have hwalk_inv : ∀ (p q : ℕ) (hq : q < N) (hpq : p ≤ q),
      (∀ r (_ : r < N), p ≤ r → r < q → r ≠ (idx e).1 ∧ r ≠ (idx e.symm).1) →
      ((seq ⟨q, hq⟩).fst ∈ S ↔ (seq ⟨p, lt_of_le_of_lt hpq hq⟩).fst ∈ S) := by
    intro p q; induction q with
    | zero =>
      intro _ hpq _
      have hp0 : p = 0 := by omega
      subst hp0; exact Iff.rfl
    | succ q ih =>
      intro hq hpq hno
      rcases eq_or_lt_of_le hpq with rfl | hlt
      · exact Iff.rfl
      · have hqN : q < N := Nat.lt_of_succ_lt hq
        obtain ⟨hne1, hne2⟩ := hno q hqN (Nat.le_of_lt_succ hlt) (Nat.lt_succ_self q)
        have hde : seq ⟨q, hqN⟩ ≠ e := fun h ↦ hne1 <| by
          have h1 := congrArg idx h; rw [L.contourIdx_contourEquiv] at h1; exact congrArg Fin.val h1
        have hdes : seq ⟨q, hqN⟩ ≠ e.symm := fun h ↦ hne2 <| by
          have h1 := congrArg idx h; rw [L.contourIdx_contourEquiv] at h1; exact congrArg Fin.val h1
        rw [hseq_step q hq, hstep_inv _ hde hdes]
        exact ih hqN (Nat.le_of_lt_succ hlt) fun r hr hpr hrq ↦ hno r hr hpr (by omega)
  have he_lt : idx e < idx e.symm := by
    by_contra hge; push Not at hge
    have hlt : idx e.symm < idx e :=
      lt_of_le_of_ne hge (fun h ↦ e.symm_ne (idx.injective h.symm).symm)
    have hiff := hwalk_inv 0 (idx e.symm).1 (idx e.symm).2 (Nat.zero_le _) fun r _ _ hr ↦
      ⟨by have : (idx e.symm).1 < (idx e).1 := hlt; omega, by omega⟩
    have h0 : (seq ⟨0, lt_of_le_of_lt (Nat.zero_le _) (idx e.symm).2⟩).fst = L.root := by
      dsimp only [seq]; rw [contourEquiv_def, Φ.dualTreeContourEquiv_apply]; simp [root_def]
    have h1 : (seq ⟨(idx e.symm).1, (idx e.symm).2⟩).fst = e.snd :=
      congrArg (fun d : Φ.dualGraph.Dart ↦ d.fst) (L.contourEquiv_contourIdx e.symm)
    rw [h0, h1] at hiff; exact hroot_notMem (hiff.mp hsnd_mem)
  refine ⟨he_lt, fun d ↦ ?_⟩
  have hseq_d := L.contourEquiv_contourIdx d
  have hseq_e := L.contourEquiv_contourIdx e
  have hseq_es := L.contourEquiv_contourIdx e.symm
  by_cases hm1 : idx d ≤ idx e
  · refine ⟨fun h ↦ absurd hm1 (not_le.mpr h.1), fun hdS ↦ ?_⟩
    have hiff : (seq (idx e)).fst ∈ S ↔ (seq (idx d)).fst ∈ S :=
      hwalk_inv (idx d).1 (idx e).1 (idx e).2 hm1 fun r _ _ hr ↦
        ⟨by omega, by have : (idx e).1 < (idx e.symm).1 := he_lt; omega⟩
    rw [hseq_e, hseq_d] at hiff; exact absurd (hiff.mpr hdS) hfst_notMem
  · push Not at hm1
    by_cases hm2 : idx d ≤ idx e.symm
    · refine ⟨fun _ ↦ ?_, fun _ ↦ ⟨hm1, hm2⟩⟩
      have he1_lt : (idx e).1 + 1 < N := by
        have := (idx e.symm).2; have : (idx e).1 < (idx e.symm).1 := he_lt; omega
      have h1 : (seq (idx d)).fst ∈ S ↔ (seq ⟨(idx e).1 + 1, he1_lt⟩).fst ∈ S :=
        hwalk_inv ((idx e).1 + 1) (idx d).1 (idx d).2 hm1 fun r _ _ _ ↦
          ⟨by omega, by have : (idx d).1 ≤ (idx e.symm).1 := hm2; omega⟩
      rw [hseq_d, hseq_step (idx e).1 he1_lt,
        show (⟨(idx e).1, Nat.lt_of_succ_lt he1_lt⟩ : Fin N) = idx e from rfl, hseq_e,
        L.contourPerm_apply_of_isTreeDart he.1, rot_fst] at h1
      exact h1.mpr hsnd_mem
    · push Not at hm2
      refine ⟨fun h ↦ absurd h.2 (not_le.mpr hm2), fun hdS ↦ ?_⟩
      have hes1_lt : (idx e.symm).1 + 1 < N := by
        have := (idx d).2; have : (idx e.symm).1 < (idx d).1 := hm2; omega
      have h1 : (seq (idx d)).fst ∈ S ↔ (seq ⟨(idx e.symm).1 + 1, hes1_lt⟩).fst ∈ S :=
        hwalk_inv ((idx e.symm).1 + 1) (idx d).1 (idx d).2 hm2 fun r _ _ _ ↦
          ⟨by have : (idx e).1 < (idx e.symm).1 := he_lt; omega, by omega⟩
      rw [hseq_d, hseq_step (idx e.symm).1 hes1_lt,
        show (⟨(idx e.symm).1, Nat.lt_of_succ_lt hes1_lt⟩ : Fin N) = idx e.symm from rfl,
        hseq_es, L.contourPerm_apply_of_isTreeDart ((L.isTreeDart_symm e).mpr he.1),
        Dart.symm_symm, rot_fst] at h1
      exact absurd (h1.mp hdS) hfst_notMem

theorem contourIdx_contourPerm_of_ne_rootDart (L : TreeBoxLayout Φ htri ho hχ hsd)
    {d : Φ.dualGraph.Dart} (hne : L.contourPerm d ≠ L.rootDart) :
    (L.contourIdx (L.contourPerm d) : ℕ) = (L.contourIdx d : ℕ) + 1 := by
  let N := Nat.card Φ.dualGraph.Dart
  have hseq_d : (L.contourPerm ^ (L.contourIdx d : ℕ)) L.rootDart = d := by
    have h := L.contourEquiv_contourIdx d
    rwa [contourEquiv_def, Φ.dualTreeContourEquiv_apply, ← contourPerm_def] at h
  have hlt : (L.contourIdx d : ℕ) + 1 < N := by
    have hle := (L.contourIdx d).2
    by_contra hge
    have hper : (L.contourPerm ^ N) L.rootDart = L.rootDart := by
      have hmin := Φ.dualTreeContourPerm_minimalPeriod L.isStrong ho hχ hsd
        L.primalTree_le L.primalTree_acyc L.primalTree_reach L.rootDart
      rw [← contourPerm_def] at hmin
      change (L.contourPerm ^ Nat.card Φ.dualGraph.Dart) L.rootDart = L.rootDart
      rw [← hmin]; exact Function.isPeriodicPt_minimalPeriod _ _
    exact hne (by rw [← hseq_d, ← Equiv.Perm.mul_apply, ← pow_succ',
      show (L.contourIdx d : ℕ) + 1 = N by omega, hper])
  have hstep : L.contourEquiv ⟨(L.contourIdx d : ℕ) + 1, hlt⟩ = L.contourPerm d := by
    rw [contourEquiv_def, Φ.dualTreeContourEquiv_apply, ← contourPerm_def, pow_succ',
      Equiv.Perm.mul_apply, hseq_d]
  have := congrArg L.contourIdx hstep
  rw [L.contourIdx_contourEquiv] at this; exact congrArg Fin.val this.symm

/-- The dart immediately preceding `L.leftDart u` in contour order for `u ≠ L.root`. -/
noncomputable def splitDart (L : TreeBoxLayout Φ htri ho hχ hsd) {u : Φ.Face}
    (_hu : u ≠ L.root) : Φ.dualGraph.Dart :=
  @ite _ (L.isTreeDart (L.rightDart u)) (Classical.propDecidable _)
    (L.rightDart u).symm (L.rightDart u)

theorem splitDart_def (L : TreeBoxLayout Φ htri ho hχ hsd) {u : Φ.Face} (hu : u ≠ L.root) :
    L.splitDart hu = @ite _ (L.isTreeDart (L.rightDart u)) (Classical.propDecidable _)
      (L.rightDart u).symm (L.rightDart u) := by rfl

theorem contourPerm_splitDart (L : TreeBoxLayout Φ htri ho hχ hsd)
    {u : Φ.Face} (hu : u ≠ L.root) : L.contourPerm (L.splitDart hu) = L.leftDart u := by
  rw [splitDart_def]; split_ifs with ht
  · rw [L.contourPerm_apply_of_isTreeDart ((L.isTreeDart_symm _).mpr ht), Dart.symm_symm,
      L.rightDart_of_ne_root hu, L.leftDart_of_ne_root hu]
  · rw [L.contourPerm_apply_of_not_isTreeDart ht,
      L.rightDart_of_ne_root hu, L.leftDart_of_ne_root hu]

/-- The contour split index `splitIdx hu = contourIdx (splitDart hu)` for `u ≠ L.root`. -/
noncomputable def splitIdx (L : TreeBoxLayout Φ htri ho hχ hsd) {u : Φ.Face}
    (hu : u ≠ L.root) : ℕ :=
  (L.contourIdx (L.splitDart hu) : ℕ)

theorem splitIdx_def (L : TreeBoxLayout Φ htri ho hχ hsd) {u : Φ.Face} (hu : u ≠ L.root) :
    L.splitIdx hu = (L.contourIdx (L.splitDart hu) : ℕ) := by rfl

theorem splitIdx_injective (L : TreeBoxLayout Φ htri ho hχ hsd) {u v : Φ.Face}
    (hu : u ≠ L.root) (hv : v ≠ L.root) (heq : L.splitIdx hu = L.splitIdx hv) : u = v := by
  have hd : L.splitDart hu = L.splitDart hv := L.contourIdx.injective (Fin.ext heq)
  have hl : L.leftDart u = L.leftDart v := by
    rw [← L.contourPerm_splitDart hu, ← L.contourPerm_splitDart hv, hd]
  simpa only [L.leftDart_fst] using congrArg (fun d : Φ.dualGraph.Dart ↦ d.fst) hl

/-- Key index ordering at any non-root face `u ≠ L.root`. -/
theorem nonroot_idx_order (L : TreeBoxLayout Φ htri ho hχ hsd) {u : Φ.Face}
    (hu : u ≠ L.root) :
    (L.contourIdx (L.parentDart hu).symm : ℕ) + 1 = (L.contourIdx (L.rightDart u) : ℕ) ∧
      (L.contourIdx (L.rightDart u) : ℕ) ≤ L.splitIdx hu ∧
      L.splitIdx hu + 1 = (L.contourIdx (L.leftDart u) : ℕ) ∧
      (L.contourIdx (L.leftDart u) : ℕ) < (L.contourIdx (L.parentDart hu) : ℕ) ∧
      (L.isTreeDart (L.rightDart u) → L.splitIdx hu = (L.contourIdx (L.rightDart u).symm : ℕ)) ∧
      (¬ L.isTreeDart (L.rightDart u) → L.splitIdx hu = (L.contourIdx (L.rightDart u) : ℕ)) ∧
      (L.isTreeDart (L.leftDart u) →
        (L.contourIdx (L.leftDart u).symm : ℕ) + 1 = (L.contourIdx (L.parentDart hu) : ℕ)) ∧
      (¬ L.isTreeDart (L.leftDart u) →
        (L.contourIdx (L.leftDart u) : ℕ) + 1 = (L.contourIdx (L.parentDart hu) : ℕ)) := by
  have hchild0 : L.isChildDart (L.parentDart hu).symm :=
    (L.isChildDart_symm_iff _).mpr (L.isParentDart_parentDart hu)
  have hne_root : ∀ d : Φ.dualGraph.Dart, d.fst = u → d ≠ L.rootDart := fun d hfst h ↦
    hu (hfst.symm.trans (congrArg (fun x : Φ.dualGraph.Dart ↦ x.fst) h))
  have hstep1 : L.contourPerm (L.parentDart hu).symm = L.rightDart u := by
    rw [L.contourPerm_apply_of_isTreeDart hchild0.1, Dart.symm_symm, L.rightDart_of_ne_root hu]
  have h1 : (L.contourIdx (L.parentDart hu).symm : ℕ) + 1 = (L.contourIdx (L.rightDart u) : ℕ) := by
    rw [← hstep1]
    exact (L.contourIdx_contourPerm_of_ne_rootDart
      (hne_root _ (by rw [hstep1]; exact L.rightDart_fst u))).symm
  have hsplit_t : L.isTreeDart (L.rightDart u) →
      L.splitIdx hu = (L.contourIdx (L.rightDart u).symm : ℕ) := fun ht ↦ by
    rw [splitIdx_def, splitDart_def]; split_ifs; rfl
  have hsplit_nt : ¬ L.isTreeDart (L.rightDart u) →
      L.splitIdx hu = (L.contourIdx (L.rightDart u) : ℕ) := fun hnt ↦ by
    rw [splitIdx_def, splitDart_def]; split_ifs; rfl
  have h2 : (L.contourIdx (L.rightDart u) : ℕ) ≤ L.splitIdx hu := by
    by_cases ht : L.isTreeDart (L.rightDart u)
    · rw [hsplit_t ht]; exact le_of_lt (L.subtree_contour_interval (L.isChildDart_rightDart ht)).1
    · rw [hsplit_nt ht]
  have h3 : L.splitIdx hu + 1 = (L.contourIdx (L.leftDart u) : ℕ) := by
    rw [splitIdx_def, ← L.contourPerm_splitDart hu]
    exact (L.contourIdx_contourPerm_of_ne_rootDart
      (hne_root _ (by rw [L.contourPerm_splitDart hu]; exact L.leftDart_fst u))).symm
  have h4_t : L.isTreeDart (L.leftDart u) →
      (L.contourIdx (L.leftDart u).symm : ℕ) + 1 = (L.contourIdx (L.parentDart hu) : ℕ) := by
    intro ht
    have hst : L.contourPerm (L.leftDart u).symm = L.parentDart hu := by
      rw [L.contourPerm_apply_of_isTreeDart ((L.isTreeDart_symm _).mpr ht), Dart.symm_symm,
        L.leftDart_of_ne_root hu, L.rot_cubed]
    rw [← hst]
    exact (L.contourIdx_contourPerm_of_ne_rootDart
      (hne_root _ (by rw [hst]; exact L.parentDart_fst hu))).symm
  have h4_nt : ¬ L.isTreeDart (L.leftDart u) →
      (L.contourIdx (L.leftDart u) : ℕ) + 1 = (L.contourIdx (L.parentDart hu) : ℕ) := by
    intro hnt
    have hst : L.contourPerm (L.leftDart u) = L.parentDart hu := by
      rw [L.contourPerm_apply_of_not_isTreeDart hnt, L.leftDart_of_ne_root hu, L.rot_cubed]
    rw [← hst]
    exact (L.contourIdx_contourPerm_of_ne_rootDart
      (hne_root _ (by rw [hst]; exact L.parentDart_fst hu))).symm
  have h4 : (L.contourIdx (L.leftDart u) : ℕ) < (L.contourIdx (L.parentDart hu) : ℕ) := by
    by_cases ht : L.isTreeDart (L.leftDart u)
    · have : (L.contourIdx (L.leftDart u) : ℕ) < (L.contourIdx (L.leftDart u).symm : ℕ) :=
        (L.subtree_contour_interval (L.isChildDart_leftDart ht)).1
      have := h4_t ht; omega
    · have := h4_nt ht; omega
  exact ⟨h1, h2, h3, h4, hsplit_t, hsplit_nt, h4_t, h4_nt⟩

/-- Key index ordering at the root face `L.root`. -/
theorem root_idx_order (L : TreeBoxLayout Φ htri ho hχ hsd) :
    (L.contourIdx (L.rightDart L.root) : ℕ) = 0 ∧
      (L.isTreeDart (L.rightDart L.root) →
        (L.contourIdx (L.rightDart L.root).symm : ℕ) + 1 =
          (L.contourIdx (L.distDart L.root) : ℕ)) ∧
      (¬ L.isTreeDart (L.rightDart L.root) → 1 = (L.contourIdx (L.distDart L.root) : ℕ)) ∧
      (L.isTreeDart (L.distDart L.root) →
        (L.contourIdx (L.distDart L.root).symm : ℕ) + 1 =
          (L.contourIdx (L.leftDart L.root) : ℕ)) ∧
      (¬ L.isTreeDart (L.distDart L.root) →
        (L.contourIdx (L.distDart L.root) : ℕ) + 1 = (L.contourIdx (L.leftDart L.root) : ℕ)) := by
  have h0 : (L.contourIdx (L.rightDart L.root) : ℕ) = 0 := by
    rw [rightDart_root]; exact L.contourIdx_rootDart
  have hne1 : L.distDart L.root ≠ L.rootDart := by
    rw [← L.rightDart_root]; exact (L.dist_right_left_ne L.root).1
  have hne2 : L.leftDart L.root ≠ L.rootDart := by
    rw [← L.rightDart_root]; exact (L.dist_right_left_ne L.root).2.2.symm
  refine ⟨h0, ?_, ?_, ?_, ?_⟩
  · intro ht
    have hst : L.contourPerm (L.rightDart L.root).symm = L.distDart L.root := by
      rw [L.contourPerm_apply_of_isTreeDart ((L.isTreeDart_symm _).mpr ht), Dart.symm_symm,
        rightDart_root, distDart_root]
    rw [← hst]; exact (L.contourIdx_contourPerm_of_ne_rootDart (hst.symm ▸ hne1)).symm
  · intro hnt
    have hst : L.contourPerm (L.rightDart L.root) = L.distDart L.root := by
      rw [L.contourPerm_apply_of_not_isTreeDart hnt, rightDart_root, distDart_root]
    rw [← hst, ← zero_add 1, ← h0]
    exact (L.contourIdx_contourPerm_of_ne_rootDart (hst.symm ▸ hne1)).symm
  · intro ht
    have hst : L.contourPerm (L.distDart L.root).symm = L.leftDart L.root := by
      rw [L.contourPerm_apply_of_isTreeDart ((L.isTreeDart_symm _).mpr ht), Dart.symm_symm,
        distDart_root, leftDart_root]
    rw [← hst]; exact (L.contourIdx_contourPerm_of_ne_rootDart (hst.symm ▸ hne2)).symm
  · intro hnt
    have hst : L.contourPerm (L.distDart L.root) = L.leftDart L.root := by
      rw [L.contourPerm_apply_of_not_isTreeDart hnt, distDart_root, leftDart_root]
    rw [← hst]; exact (L.contourIdx_contourPerm_of_ne_rootDart (hst.symm ▸ hne2)).symm

private lemma child_snd_ne_root (L : TreeBoxLayout Φ htri ho hχ hsd) {e : Φ.dualGraph.Dart}
    (hch : L.isChildDart e) : e.snd ≠ L.root := fun h ↦ by
  have := hch.2; rw [h, depth_root] at this; omega

theorem splitIdx_mem_subtree_interval (L : TreeBoxLayout Φ htri ho hχ hsd)
    {e : Φ.dualGraph.Dart} (he : L.isChildDart e) {v : Φ.Face} (hv : v ∈ L.subtreeVerts e)
    (hv_ne : v ≠ L.root) :
    (L.contourIdx e : ℕ) < L.splitIdx hv_ne ∧ L.splitIdx hv_ne < (L.contourIdx e.symm : ℕ) := by
  have hord := L.nonroot_idx_order hv_ne
  have hint := (L.subtree_contour_interval he).2
  have h1 : (L.contourIdx e : ℕ) < (L.contourIdx (L.rightDart v) : ℕ) :=
    ((hint (L.rightDart v)).mpr (by rw [L.rightDart_fst]; exact hv)).1
  have h2 : (L.contourIdx (L.leftDart v) : ℕ) ≤ (L.contourIdx e.symm : ℕ) :=
    ((hint (L.leftDart v)).mpr (by rw [L.leftDart_fst]; exact hv)).2
  have h3 := hord.2.1; have h4 := hord.2.2.1; omega

/-- Equal-depth non-root faces `u ≠ v` have strictly disjoint subtree contour intervals. -/
theorem disjoint_subtree_intervals_of_same_depth (L : TreeBoxLayout Φ htri ho hχ hsd)
    {u v : Φ.Face} (hu : u ≠ L.root) (hv : v ≠ L.root) (hne : u ≠ v)
    (hdep : L.depth u = L.depth v) :
    (L.contourIdx (L.parentDart hu) : ℕ) < (L.contourIdx (L.parentDart hv).symm : ℕ) ∨
      (L.contourIdx (L.parentDart hv) : ℕ) < (L.contourIdx (L.parentDart hu).symm : ℕ) := by
  have heu : L.isChildDart (L.parentDart hu).symm :=
    (L.isChildDart_symm_iff _).mpr (L.isParentDart_parentDart hu)
  have hev : L.isChildDart (L.parentDart hv).symm :=
    (L.isChildDart_symm_iff _).mpr (L.isParentDart_parentDart hv)
  have hiu := L.subtree_contour_interval heu
  have hiv := L.subtree_contour_interval hev
  have hu_not_v : u ∉ L.subtreeVerts (L.parentDart hv).symm := fun h ↦
    hne ((L.subtreeVerts_depth_ge hev h).2 (by simpa [parentDart_fst] using hdep))
  have hv_not_u : v ∉ L.subtreeVerts (L.parentDart hu).symm := fun h ↦
    hne.symm ((L.subtreeVerts_depth_ge heu h).2 (by simpa [parentDart_fst] using hdep.symm))
  have h1 : ¬ ((L.contourIdx (L.parentDart hv).symm : ℕ) < (L.contourIdx (L.parentDart hu) : ℕ) ∧
      (L.contourIdx (L.parentDart hu) : ℕ) ≤ (L.contourIdx (L.parentDart hv) : ℕ)) := fun h ↦
    hu_not_v <| by
      have hm := (hiv.2 (L.parentDart hu)).mp
        ⟨h.1, by simpa [Dart.symm_symm] using
          (show (L.contourIdx (L.parentDart hu) : ℕ) ≤ _ from h.2)⟩
      simpa [parentDart_fst] using hm
  have h2 : ¬ ((L.contourIdx (L.parentDart hu).symm : ℕ) < (L.contourIdx (L.parentDart hv) : ℕ) ∧
      (L.contourIdx (L.parentDart hv) : ℕ) ≤ (L.contourIdx (L.parentDart hu) : ℕ)) := fun h ↦
    hv_not_u <| by
      have hm := (hiu.2 (L.parentDart hv)).mp
        ⟨h.1, by simpa [Dart.symm_symm] using
          (show (L.contourIdx (L.parentDart hv) : ℕ) ≤ _ from h.2)⟩
      simpa [parentDart_fst] using hm
  have hne_uv :
      (L.contourIdx (L.parentDart hu) : ℕ) ≠ (L.contourIdx (L.parentDart hv).symm : ℕ) := by
    intro h
    have hf := congrArg (fun d : Φ.dualGraph.Dart ↦ L.depth d.fst)
      (L.contourIdx.injective (Fin.ext h))
    have hd := (L.isParentDart_parentDart hv).2
    simp only [parentDart_fst, Dart.fst_symm] at hf hd; omega
  have hne_vu :
      (L.contourIdx (L.parentDart hv) : ℕ) ≠ (L.contourIdx (L.parentDart hu).symm : ℕ) := by
    intro h
    have hf := congrArg (fun d : Φ.dualGraph.Dart ↦ L.depth d.fst)
      (L.contourIdx.injective (Fin.ext h))
    have hd := (L.isParentDart_parentDart hu).2
    simp only [parentDart_fst, Dart.fst_symm] at hf hd; omega
  have ha_u : (L.contourIdx (L.parentDart hu).symm : ℕ) < (L.contourIdx (L.parentDart hu) : ℕ) := by
    simpa [Dart.symm_symm] using hiu.1
  have ha_v : (L.contourIdx (L.parentDart hv).symm : ℕ) < (L.contourIdx (L.parentDart hv) : ℕ) := by
    simpa [Dart.symm_symm] using hiv.1
  omega

/-! ### 6. Box layout coordinates (`xCenter`, `yCenter`, `xSlot`, `archY`, `closedBox`) -/

section Coords
variable (L : TreeBoxLayout Φ htri ho hχ hsd)

/-- Unit half-width `W = R + 2` of each vertex box. -/
def unitStep : ℝ := L.radius + 2
theorem unitStep_def : L.unitStep = L.radius + 2 := by rfl
/-- Horizontal grid unit `Δx = 10 * W`. -/
def stepX : ℝ := 10 * L.unitStep
theorem stepX_def : L.stepX = 10 * L.unitStep := by rfl
/-- Vertical level spacing `Δy = 10 * W`. -/
def stepY : ℝ := 10 * L.unitStep
theorem stepY_def : L.stepY = 10 * L.unitStep := by rfl
/-- Bottom baseline `H_bottom = (|Φ.Face| + 2) * Δy` strictly below all face boxes. -/
noncomputable def bottomH : ℝ := ((Nat.card Φ.Face + 2 : ℕ) : ℝ) * L.stepY
theorem bottomH_def : L.bottomH = ((Nat.card Φ.Face + 2 : ℕ) : ℝ) * L.stepY := by rfl
theorem unitStep_pos : 0 < L.unitStep := by rw [unitStep_def]; linarith [L.radius_pos]
theorem stepX_pos : 0 < L.stepX := by rw [stepX_def]; linarith [L.unitStep_pos]
theorem stepY_pos : 0 < L.stepY := by rw [stepY_def]; linarith [L.unitStep_pos]

/-- Integer horizontal grid coordinate of each face `u`. -/
noncomputable def xCenterIdx (u : Φ.Face) : ℕ :=
  @dite _ (u = L.root) (Classical.propDecidable _)
    (fun _ ↦
      @dite _ (L.isTreeDart (L.distDart L.root)) (Classical.propDecidable _)
        (fun ht ↦ 2 * L.splitIdx (L.child_snd_ne_root (L.isChildDart_distDart_root ht)) + 1)
        (fun _ ↦ 2 * (L.contourIdx (L.distDart L.root) : ℕ)))
    (fun hu ↦ 2 * L.splitIdx hu + 1)
theorem xCenterIdx_of_ne_root {u : Φ.Face} (hu : u ≠ L.root) :
    L.xCenterIdx u = 2 * L.splitIdx hu + 1 := by
  rw [xCenterIdx]; split_ifs with h <;> first | exact absurd h hu | rfl
theorem xCenterIdx_root_of_isTree (ht : L.isTreeDart (L.distDart L.root)) :
    L.xCenterIdx L.root = L.xCenterIdx (L.distDart L.root).snd := by
  rw [L.xCenterIdx_of_ne_root (L.child_snd_ne_root (L.isChildDart_distDart_root ht)), xCenterIdx]
  split_ifs with h1 <;> first | rfl | exact absurd rfl h1
theorem xCenterIdx_root_of_not_isTree (hnt : ¬ L.isTreeDart (L.distDart L.root)) :
    L.xCenterIdx L.root = 2 * (L.contourIdx (L.distDart L.root) : ℕ) := by
  rw [xCenterIdx]; split_ifs with h1 <;> first | rfl | exact absurd rfl h1

/-- Integer horizontal grid coordinate of a dart's target. -/
noncomputable def targetIdx (e : Φ.dualGraph.Dart) : ℕ :=
  @ite _ (L.isTreeDart e) (Classical.propDecidable _)
    (L.xCenterIdx e.snd) (2 * (L.contourIdx e : ℕ))
theorem targetIdx_of_isTree {e : Φ.dualGraph.Dart} (ht : L.isTreeDart e) :
    L.targetIdx e = L.xCenterIdx e.snd := by rw [targetIdx]; split_ifs; rfl
theorem targetIdx_of_not_isTree {e : Φ.dualGraph.Dart} (hnt : ¬ L.isTreeDart e) :
    L.targetIdx e = 2 * (L.contourIdx e : ℕ) := by rw [targetIdx]; split_ifs; rfl

/-- Horizontal slot coordinate of a port dart `e`: `cwSign * Δx * (2 * idx e)`. -/
noncomputable def xSlot (e : Φ.dualGraph.Dart) : ℝ :=
  L.cwSign * L.stepX * ((2 * (L.contourIdx e : ℕ) : ℕ) : ℝ)
theorem xSlot_def (e : Φ.dualGraph.Dart) :
    L.xSlot e = L.cwSign * L.stepX * ((2 * (L.contourIdx e : ℕ) : ℕ) : ℝ) := by rfl
/-- Horizontal center coordinate of face `u`: `cwSign * Δx * xCenterIdx u`. -/
noncomputable def xCenter (u : Φ.Face) : ℝ := L.cwSign * L.stepX * (L.xCenterIdx u : ℝ)
theorem xCenter_def (u : Φ.Face) : L.xCenter u = L.cwSign * L.stepX * (L.xCenterIdx u : ℝ) := by rfl
/-- Horizontal target coordinate of dart `e`. -/
noncomputable def xTarget (e : Φ.dualGraph.Dart) : ℝ := L.cwSign * L.stepX * (L.targetIdx e : ℝ)
theorem xTarget_def (e : Φ.dualGraph.Dart) :
    L.xTarget e = L.cwSign * L.stepX * (L.targetIdx e : ℝ) := by rfl
theorem xTarget_of_isTree {e : Φ.dualGraph.Dart} (ht : L.isTreeDart e) :
    L.xTarget e = L.xCenter e.snd := by rw [xTarget_def, L.targetIdx_of_isTree ht, xCenter_def]
theorem xTarget_of_not_isTree {e : Φ.dualGraph.Dart} (hnt : ¬ L.isTreeDart e) :
    L.xTarget e = L.xSlot e := by rw [xTarget_def, L.targetIdx_of_not_isTree hnt, xSlot_def]
/-- Vertical center coordinate of face `u`: `-(depth u + 1) * Δy`. -/
noncomputable def yCenter (u : Φ.Face) : ℝ := -((L.depth u + 1 : ℕ) : ℝ) * L.stepY
theorem yCenter_def (u : Φ.Face) : L.yCenter u = -((L.depth u + 1 : ℕ) : ℝ) * L.stepY := by rfl
/-- Horizontal arch height of a port dart `e`: strictly below `-bottomH`, symmetric in `e, e.symm`,
and strictly decreasing with `|idx e - idx e.symm|`. -/
noncomputable def archY (e : Φ.dualGraph.Dart) : ℝ :=
  -L.bottomH - ((Int.natAbs (((L.contourIdx e : ℕ) : ℤ) -
    ((L.contourIdx e.symm : ℕ) : ℤ)) : ℕ) : ℝ) * L.unitStep
theorem archY_def (e : Φ.dualGraph.Dart) :
    L.archY e = -L.bottomH - ((Int.natAbs (((L.contourIdx e : ℕ) : ℤ) -
      ((L.contourIdx e.symm : ℕ) : ℤ)) : ℕ) : ℝ) * L.unitStep := by rfl
@[simp, grind =] theorem archY_symm (e : Φ.dualGraph.Dart) : L.archY e.symm = L.archY e := by
  rw [archY_def, archY_def, Dart.symm_symm]
  have hneg : (((L.contourIdx e.symm : ℕ) : ℤ) - ((L.contourIdx e : ℕ) : ℤ)) =
      -(((L.contourIdx e : ℕ) : ℤ) - ((L.contourIdx e.symm : ℕ) : ℤ)) := by ring
  rw [hneg, Int.natAbs_neg]
/-- Closed box `[xCenter u - W, xCenter u + W] × [yCenter u - R, yCenter u + R]` for face `u`. -/
def closedBox (u : Φ.Face) : Set ℂ :=
  {z | |z.re - L.xCenter u| ≤ L.unitStep ∧ |z.im - L.yCenter u| ≤ L.radius}
theorem closedBox_def (u : Φ.Face) :
    L.closedBox u =
      {z | |z.re - L.xCenter u| ≤ L.unitStep ∧ |z.im - L.yCenter u| ≤ L.radius} := by rfl
@[simp, grind =] theorem mem_closedBox_iff (u : Φ.Face) (z : ℂ) :
    z ∈ L.closedBox u ↔ |z.re - L.xCenter u| ≤ L.unitStep ∧ |z.im - L.yCenter u| ≤ L.radius :=
  Iff.rfl

end Coords

/-! ### 7. Index inequalities and geometric separation theorems -/

theorem xCenterIdx_ne_of_ne_root (L : TreeBoxLayout Φ htri ho hχ hsd) {u v : Φ.Face}
    (hu : u ≠ L.root) (hv : v ≠ L.root) (hne : u ≠ v) : L.xCenterIdx u ≠ L.xCenterIdx v := by
  rw [L.xCenterIdx_of_ne_root hu, L.xCenterIdx_of_ne_root hv]
  intro h; exact hne (L.splitIdx_injective hu hv (by omega))
theorem xCenterIdx_odd_of_ne_root (L : TreeBoxLayout Φ htri ho hχ hsd) {u : Φ.Face}
    (hu : u ≠ L.root) : L.xCenterIdx u % 2 = 1 := by rw [L.xCenterIdx_of_ne_root hu]; omega
theorem xCenterIdx_ne_two_mul_slot (L : TreeBoxLayout Φ htri ho hχ hsd) {u : Φ.Face}
    (hu : u ≠ L.root) (q : Φ.dualGraph.Dart) : L.xCenterIdx u ≠ 2 * (L.contourIdx q : ℕ) := by
  have := L.xCenterIdx_odd_of_ne_root hu; omega

private lemma child_xCenterIdx_bounds (L : TreeBoxLayout Φ htri ho hχ hsd)
    {e : Φ.dualGraph.Dart} (hch : L.isChildDart e) :
    2 * (L.contourIdx e : ℕ) + 2 ≤ L.xCenterIdx e.snd ∧
      L.xCenterIdx e.snd ≤ 2 * (L.contourIdx e.symm : ℕ) - 1 := by
  have hc := L.child_snd_ne_root hch
  have hsp := L.splitIdx_mem_subtree_interval hch (Reachable.refl _) hc
  rw [L.xCenterIdx_of_ne_root hc]; omega

theorem targetIdx_right_lt_xCenterIdx (L : TreeBoxLayout Φ htri ho hχ hsd) (u : Φ.Face) :
    L.targetIdx (L.rightDart u) < L.xCenterIdx u := by
  by_cases hu : u = L.root
  · subst hu; have hro := L.root_idx_order
    have hr_bound : L.targetIdx (L.rightDart L.root) <
        2 * (L.contourIdx (L.distDart L.root) : ℕ) := by
      by_cases ht : L.isTreeDart (L.rightDart L.root)
      · have hch := L.isChildDart_rightDart ht
        have hb := L.child_xCenterIdx_bounds hch; have h1 := hro.2.1 ht
        rw [L.targetIdx_of_isTree ht]; omega
      · rw [L.targetIdx_of_not_isTree ht, hro.1]; have h1 := hro.2.2.1 ht; omega
    by_cases ht1 : L.isTreeDart (L.distDart L.root)
    · have hb := L.child_xCenterIdx_bounds (L.isChildDart_distDart_root ht1)
      rw [L.xCenterIdx_root_of_isTree ht1]; omega
    · rw [L.xCenterIdx_root_of_not_isTree ht1]; exact hr_bound
  · have hno := L.nonroot_idx_order hu; rw [L.xCenterIdx_of_ne_root hu]
    by_cases ht : L.isTreeDart (L.rightDart u)
    · have hb := L.child_xCenterIdx_bounds (L.isChildDart_rightDart ht)
      have hs := hno.2.2.2.2.1 ht; rw [L.targetIdx_of_isTree ht]; omega
    · have hs := hno.2.2.2.2.2.1 ht; rw [L.targetIdx_of_not_isTree ht]; omega

theorem xCenterIdx_lt_targetIdx_left (L : TreeBoxLayout Φ htri ho hχ hsd) (u : Φ.Face) :
    L.xCenterIdx u < L.targetIdx (L.leftDart u) := by
  by_cases hu : u = L.root
  · subst hu; have hro := L.root_idx_order
    have hl_ge : 2 * (L.contourIdx (L.leftDart L.root) : ℕ) ≤
        L.targetIdx (L.leftDart L.root) := by
      by_cases ht : L.isTreeDart (L.leftDart L.root)
      · have hb := L.child_xCenterIdx_bounds (L.isChildDart_leftDart ht)
        rw [L.targetIdx_of_isTree ht]; omega
      · rw [L.targetIdx_of_not_isTree ht]
    by_cases ht1 : L.isTreeDart (L.distDart L.root)
    · have hb := L.child_xCenterIdx_bounds (L.isChildDart_distDart_root ht1)
      have h2 := hro.2.2.2.1 ht1; rw [L.xCenterIdx_root_of_isTree ht1]; omega
    · have h2 := hro.2.2.2.2 ht1; rw [L.xCenterIdx_root_of_not_isTree ht1]; omega
  · have hno := L.nonroot_idx_order hu; rw [L.xCenterIdx_of_ne_root hu]
    by_cases ht : L.isTreeDart (L.leftDart u)
    · have hb := L.child_xCenterIdx_bounds (L.isChildDart_leftDart ht)
      have h3 := hno.2.2.1; rw [L.targetIdx_of_isTree ht]; omega
    · have h3 := hno.2.2.1; rw [L.targetIdx_of_not_isTree ht]; omega

theorem targetIdx_distDart_root (L : TreeBoxLayout Φ htri ho hχ hsd) :
    L.targetIdx (L.distDart L.root) = L.xCenterIdx L.root := by
  by_cases ht : L.isTreeDart (L.distDart L.root)
  · rw [L.targetIdx_of_isTree ht, L.xCenterIdx_root_of_isTree ht]
  · rw [L.targetIdx_of_not_isTree ht, L.xCenterIdx_root_of_not_isTree ht]

/-- Subtree index range for any non-root face `u ≠ L.root`. -/
theorem nonroot_indices_in_subtree_strip (L : TreeBoxLayout Φ htri ho hχ hsd)
    {u : Φ.Face} (hu : u ≠ L.root) :
    let a := (L.contourIdx (L.parentDart hu).symm : ℕ)
    let b := (L.contourIdx (L.parentDart hu) : ℕ)
    2 * a + 2 ≤ L.targetIdx (L.rightDart u) ∧
      L.targetIdx (L.rightDart u) < L.xCenterIdx u ∧
      L.xCenterIdx u < L.targetIdx (L.leftDart u) ∧
      L.targetIdx (L.leftDart u) ≤ 2 * b - 1 := by
  intro a b; have hno := L.nonroot_idx_order hu
  have hlo : 2 * a + 2 ≤ L.targetIdx (L.rightDart u) := by
    by_cases ht : L.isTreeDart (L.rightDart u)
    · have hb := L.child_xCenterIdx_bounds (L.isChildDart_rightDart ht)
      rw [L.targetIdx_of_isTree ht]; omega
    · rw [L.targetIdx_of_not_isTree ht]; omega
  have hhi : L.targetIdx (L.leftDart u) ≤ 2 * b - 1 := by
    by_cases ht : L.isTreeDart (L.leftDart u)
    · have hb := L.child_xCenterIdx_bounds (L.isChildDart_leftDart ht)
      have h4 := hno.2.2.2.2.2.2.1 ht; rw [L.targetIdx_of_isTree ht]; omega
    · have h4 := hno.2.2.2.2.2.2.2 ht; rw [L.targetIdx_of_not_isTree ht]; omega
  exact ⟨hlo, L.targetIdx_right_lt_xCenterIdx u, L.xCenterIdx_lt_targetIdx_left u, hhi⟩

/-- **Same-depth subtree strip separation**: for equal-depth faces `u ≠ v`, the entire index range
`[targetIdx (rightDart u), targetIdx (leftDart u)]` of `u` is separated by at least `3` from that
of `v`. -/
theorem same_depth_strip_sep (L : TreeBoxLayout Φ htri ho hχ hsd) {u v : Φ.Face}
    (hne : u ≠ v) (hdep : L.depth u = L.depth v) :
    L.targetIdx (L.leftDart u) + 3 ≤ L.targetIdx (L.rightDart v) ∨
      L.targetIdx (L.leftDart v) + 3 ≤ L.targetIdx (L.rightDart u) := by
  have hu : u ≠ L.root := fun h ↦ by
    subst h; rw [depth_root] at hdep
    have := L.depth_pos_of_ne_root hne.symm; omega
  have hv : v ≠ L.root := fun h ↦ by
    subst h; rw [depth_root] at hdep
    have := L.depth_pos_of_ne_root hne; omega
  have su := L.nonroot_indices_in_subtree_strip hu
  have sv := L.nonroot_indices_in_subtree_strip hv
  rcases L.disjoint_subtree_intervals_of_same_depth hu hv hne hdep with h | h <;> omega

/-- **Port Depth Separation**: if `q` is a port dart whose scaled index `2 * idx q` lies strictly
between `xCenterIdx u` and `targetIdx e` for `e ∈ {rightDart u, leftDart u}`, then
`depth u < depth q.fst`. -/
theorem port_depth_gt_of_between (L : TreeBoxLayout Φ htri ho hχ hsd) {u : Φ.Face}
    {e q : Φ.dualGraph.Dart} (he : e = L.rightDart u ∨ e = L.leftDart u)
    (hq : ¬ L.isTreeDart q)
    (hbet : (L.targetIdx e < 2 * (L.contourIdx q : ℕ) ∧ 2 * (L.contourIdx q : ℕ) < L.xCenterIdx u) ∨
      (L.xCenterIdx u < 2 * (L.contourIdx q : ℕ) ∧ 2 * (L.contourIdx q : ℕ) < L.targetIdx e)) :
    L.depth u < L.depth q.fst := by
  by_cases hu : u = L.root
  · subst hu; rw [depth_root]; apply L.depth_pos_of_ne_root; intro hqf
    have hro := L.root_idx_order
    rcases L.dart_eq_dist_or_right_or_left q with hqd | hqr | hql
    · rw [hqf] at hqd; subst hqd; rw [L.xCenterIdx_root_of_not_isTree hq] at hbet; omega
    · rw [hqf] at hqr; subst hqr; rw [hro.1] at hbet; omega
    · rw [hqf] at hql; subst hql
      rcases he with rfl | rfl
      · have := L.targetIdx_right_lt_xCenterIdx L.root
        have := L.xCenterIdx_lt_targetIdx_left L.root
        rw [L.targetIdx_of_not_isTree hq] at this; omega
      · rw [L.targetIdx_of_not_isTree hq] at hbet; omega
  · have hno := L.nonroot_idx_order hu
    rcases he with rfl | rfl
    · by_cases ht : L.isTreeDart (L.rightDart u)
      · have hch := L.isChildDart_rightDart ht
        have hb := L.child_xCenterIdx_bounds hch; have hs := hno.2.2.2.2.1 ht
        rw [L.targetIdx_of_isTree ht, L.xCenterIdx_of_ne_root hu] at hbet
        have hq_in : L.contourIdx (L.rightDart u) < L.contourIdx q ∧
            L.contourIdx q ≤ L.contourIdx (L.rightDart u).symm :=
          ⟨show (L.contourIdx (L.rightDart u) : ℕ) < (L.contourIdx q : ℕ) by omega,
            show (L.contourIdx q : ℕ) ≤ (L.contourIdx (L.rightDart u).symm : ℕ) by omega⟩
        have hmem := ((L.subtree_contour_interval hch).2 q).mp hq_in
        have hge := (L.subtreeVerts_depth_ge hch hmem).1
        have hdep := hch.2; rw [rightDart_fst] at hdep; omega
      · have hs := hno.2.2.2.2.2.1 ht
        rw [L.targetIdx_of_not_isTree ht, L.xCenterIdx_of_ne_root hu] at hbet; omega
    · by_cases ht : L.isTreeDart (L.leftDart u)
      · have hch := L.isChildDart_leftDart ht
        have hb := L.child_xCenterIdx_bounds hch; have h3 := hno.2.2.1
        rw [L.targetIdx_of_isTree ht, L.xCenterIdx_of_ne_root hu] at hbet
        have hne_val : (L.contourIdx (L.leftDart u) : ℕ) ≠ (L.contourIdx q : ℕ) := fun h ↦
          hq (L.contourIdx.injective (Fin.ext h) ▸ ht)
        have hq_in : L.contourIdx (L.leftDart u) < L.contourIdx q ∧
            L.contourIdx q ≤ L.contourIdx (L.leftDart u).symm :=
          ⟨show (L.contourIdx (L.leftDart u) : ℕ) < (L.contourIdx q : ℕ) by omega,
            show (L.contourIdx q : ℕ) ≤ (L.contourIdx (L.leftDart u).symm : ℕ) by omega⟩
        have hmem := ((L.subtree_contour_interval hch).2 q).mp hq_in
        have hge := (L.subtreeVerts_depth_ge hch hmem).1
        have hdep := hch.2; rw [leftDart_fst] at hdep; omega
      · have h3 := hno.2.2.1
        rw [L.targetIdx_of_not_isTree ht, L.xCenterIdx_of_ne_root hu] at hbet; omega

/-- Every port arch height `archY e` lies strictly below `yCenter u - radius - 2`. -/
theorem archY_lt_yCenter_sub (L : TreeBoxLayout Φ htri ho hχ hsd)
    (e : Φ.dualGraph.Dart) (u : Φ.Face) : L.archY e < L.yCenter u - L.radius - 2 := by
  have hdep := L.depth_lt_card_face u
  have hW := L.unitStep_pos; have hY := L.stepY_pos; have hR := L.radius_pos
  have hspan : (0 : ℝ) ≤ ((Int.natAbs (((L.contourIdx e : ℕ) : ℤ) -
      ((L.contourIdx e.symm : ℕ) : ℤ)) : ℕ) : ℝ) * L.unitStep := by positivity
  have hcard : ((L.depth u + 1 : ℕ) : ℝ) + 1 ≤ ((Nat.card Φ.Face + 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : L.depth u + 1 + 1 ≤ Nat.card Φ.Face + 2)
  rw [archY_def, yCenter_def, bottomH_def, stepY_def, unitStep_def] at *
  nlinarith

/-- Pairwise disjointness of vertex closed boxes `L.closedBox u`. -/
theorem closedBox_disjoint (L : TreeBoxLayout Φ htri ho hχ hsd) {u v : Φ.Face} (hne : u ≠ v) :
    Disjoint (L.closedBox u) (L.closedBox v) := by
  refine Set.disjoint_left.mpr fun z hzu hzv ↦ ?_
  rw [mem_closedBox_iff] at hzu hzv
  have hW := L.unitStep_pos; have hR := L.radius_pos; have hY := L.stepY_pos
  have hcw : L.cwSign = 1 ∨ L.cwSign = -1 := sq_eq_one_iff.mp L.cwSign_sq
  have hroot_sep : ∀ {w : Φ.Face}, w ≠ L.root →
      |z.im - L.yCenter L.root| ≤ L.radius → |z.im - L.yCenter w| ≤ L.radius → False := by
    intro w hw h1 h2
    have hw_pos : 1 ≤ L.depth w := L.depth_pos_of_ne_root hw
    have hle : (2 : ℝ) ≤ (L.depth w : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (L.depth w : ℝ) := by exact_mod_cast hw_pos
      linarith
    have hdiff : L.stepY ≤ L.yCenter L.root - L.yCenter w := by
      rw [yCenter_def, yCenter_def, depth_root]; push_cast; nlinarith
    have ha1 := abs_le.mp h1; have ha2 := abs_le.mp h2
    rw [stepY_def, unitStep_def] at hdiff; linarith
  by_cases hu : u = L.root
  · subst hu; exact hroot_sep hne.symm hzu.2 hzv.2
  · by_cases hv : v = L.root
    · subst hv; exact hroot_sep hu hzv.2 hzu.2
    · have hne_idx := L.xCenterIdx_ne_of_ne_root hu hv hne
      have hgap : (1 : ℝ) ≤ |((L.xCenterIdx u : ℝ) - (L.xCenterIdx v : ℝ))| := by
        rcases lt_or_gt_of_ne hne_idx with hlt | hgt
        · rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hlt)), neg_sub]
          have : (L.xCenterIdx u : ℝ) + 1 ≤ (L.xCenterIdx v : ℝ) := by
            exact_mod_cast (by omega : L.xCenterIdx u + 1 ≤ L.xCenterIdx v)
          linarith
        · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hgt))]
          have : (L.xCenterIdx v : ℝ) + 1 ≤ (L.xCenterIdx u : ℝ) := by
            exact_mod_cast (by omega : L.xCenterIdx v + 1 ≤ L.xCenterIdx u)
          linarith
      have hxdiff : L.stepX ≤ |L.xCenter u - L.xCenter v| := by
        rw [xCenter_def, xCenter_def, ← mul_sub, abs_mul, abs_mul]
        have habs_cw : |L.cwSign| = 1 := by rcases hcw with h | h <;> simp [h]
        rw [habs_cw, one_mul, abs_of_pos L.stepX_pos]; nlinarith [L.stepX_pos]
      have h1 := abs_le.mp hzu.1; have h2 := abs_le.mp hzv.1
      have htri : |L.xCenter u - L.xCenter v| ≤ 2 * L.unitStep :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      rw [stepX_def] at hxdiff; linarith

private lemma xSlot_sign_mul_lt_iff (L : TreeBoxLayout Φ htri ho hχ hsd)
    (a b : Φ.dualGraph.Dart) :
    L.cwSign * L.xSlot a < L.cwSign * L.xSlot b ↔ L.contourIdx a < L.contourIdx b := by
  have hX := L.stepX_pos
  have h1 : L.cwSign * L.xSlot a = L.stepX * ((2 * (L.contourIdx a : ℕ) : ℕ) : ℝ) := by
    rw [xSlot_def]; linear_combination L.cwSign_sq * L.stepX * ((2 * (L.contourIdx a : ℕ) : ℕ) : ℝ)
  have h2 : L.cwSign * L.xSlot b = L.stepX * ((2 * (L.contourIdx b : ℕ) : ℕ) : ℝ) := by
    rw [xSlot_def]; linear_combination L.cwSign_sq * L.stepX * ((2 * (L.contourIdx b : ℕ) : ℕ) : ℝ)
  rw [h1, h2, mul_lt_mul_iff_right₀ hX, Nat.cast_lt]
  exact ⟨fun h ↦ show (L.contourIdx a : ℕ) < (L.contourIdx b : ℕ) by omega,
    fun h ↦ by have : (L.contourIdx a : ℕ) < (L.contourIdx b : ℕ) := h; omega⟩

private lemma openSegment_sign_re_mem_Ioo (L : TreeBoxLayout Φ htri ho hχ hsd)
    {a b : Φ.dualGraph.Dart} {y : ℝ} (hab : L.contourIdx a < L.contourIdx b)
    {z : ℂ} (hz : z ∈ openSegment ℝ (⟨L.xSlot a, y⟩ : ℂ) (⟨L.xSlot b, y⟩ : ℂ)) :
    L.cwSign * L.xSlot a < L.cwSign * z.re ∧ L.cwSign * z.re < L.cwSign * L.xSlot b := by
  have hlt := (L.xSlot_sign_mul_lt_iff a b).mpr hab
  rcases sq_eq_one_iff.mp L.cwSign_sq with hc | hc
  · simp only [hc, one_mul] at hlt ⊢
    simpa using openSegment_re_mem_Ioo (a := (⟨L.xSlot a, y⟩ : ℂ)) (b := (⟨L.xSlot b, y⟩ : ℂ))
      hlt hz
  · rw [hc] at hlt ⊢
    have hba : L.xSlot b < L.xSlot a := by linarith
    rw [openSegment_symm] at hz
    have hb := openSegment_re_mem_Ioo (a := (⟨L.xSlot b, y⟩ : ℂ)) (b := (⟨L.xSlot a, y⟩ : ℂ))
      hba hz
    simp only at hb; constructor <;> linarith

/-- Non-crossing trichotomy for two external port darts `a, b` crossing distinct primal edges. -/
theorem port_noncrossing_cases (L : TreeBoxLayout Φ htri ho hχ hsd)
    {a b : Φ.dualGraph.Dart} (ha : ¬ L.isTreeDart a) (hb : ¬ L.isTreeDart b)
    (hne : a.edge ≠ b.edge)
    (ha_lt : L.contourIdx a < L.contourIdx a.symm)
    (hb_lt : L.contourIdx b < L.contourIdx b.symm) :
    (L.contourIdx a.symm < L.contourIdx b) ∨
      (L.contourIdx b.symm < L.contourIdx a) ∨
      (L.contourIdx a < L.contourIdx b ∧ L.contourIdx b.symm < L.contourIdx a.symm ∧
        L.archY a < L.archY b) ∨
      (L.contourIdx b < L.contourIdx a ∧ L.contourIdx a.symm < L.contourIdx b.symm ∧
        L.archY b < L.archY a) := by
  have haT : (Φ.dualDartEquiv L.isStrong ho hsd a).edge ∈ L.primalTree.edgeSet :=
    not_not.mp (mt (Φ.dualComplSpanningTree_edge_mem_iff L.isStrong ho hsd L.primalTree a).mpr ha)
  have hbT : (Φ.dualDartEquiv L.isStrong ho hsd b).edge ∈ L.primalTree.edgeSet :=
    not_not.mp (mt (Φ.dualComplSpanningTree_edge_mem_iff L.isStrong ho hsd L.primalTree b).mpr hb)
  have hnc_a := Φ.dualTreeContourPerm_ports_noncrossing L.isStrong ho hχ hsd
    L.primalTree_le L.primalTree_acyc L.primalTree_reach L.rootDart haT hbT hne ha_lt
  have hnc_b := Φ.dualTreeContourPerm_ports_noncrossing L.isStrong ho hχ hsd
    L.primalTree_le L.primalTree_acyc L.primalTree_reach L.rootDart hbT haT hne.symm hb_lt
  have hne_ab : L.contourIdx a ≠ L.contourIdx b := fun h ↦
    hne (congrArg Dart.edge (L.contourIdx.injective h))
  have hne_abs : L.contourIdx a ≠ L.contourIdx b.symm := fun h ↦
    hne ((congrArg Dart.edge (L.contourIdx.injective h)).trans (Dart.edge_symm b))
  have hne_asb : L.contourIdx a.symm ≠ L.contourIdx b := fun h ↦
    hne ((Dart.edge_symm a).symm.trans (congrArg Dart.edge (L.contourIdx.injective h)))
  have harch_lt : ∀ {x y : Φ.dualGraph.Dart},
      L.contourIdx x < L.contourIdx y → L.contourIdx y < L.contourIdx y.symm →
      L.contourIdx y.symm < L.contourIdx x.symm → L.archY x < L.archY y := by
    intro x y h1 h2 h3; rw [archY_def, archY_def]
    have h1' : (L.contourIdx x : ℕ) < (L.contourIdx y : ℕ) := h1
    have h2' : (L.contourIdx y : ℕ) < (L.contourIdx y.symm : ℕ) := h2
    have h3' : (L.contourIdx y.symm : ℕ) < (L.contourIdx x.symm : ℕ) := h3
    have hcast : ((Int.natAbs (((L.contourIdx y : ℕ) : ℤ) -
        ((L.contourIdx y.symm : ℕ) : ℤ)) : ℕ) : ℝ) <
      ((Int.natAbs (((L.contourIdx x : ℕ) : ℤ) -
        ((L.contourIdx x.symm : ℕ) : ℤ)) : ℕ) : ℝ) :=
      Nat.cast_lt.mpr (by omega)
    nlinarith [L.unitStep_pos]
  rcases lt_or_gt_of_ne hne_ab with hab | hba
  · rcases lt_or_gt_of_ne hne_asb with hasb | hbas
    · exact Or.inl hasb
    · have hbs := (hnc_a.mp ⟨hab, hbas⟩).2
      exact Or.inr (Or.inr (Or.inl ⟨hab, hbs, harch_lt hab hb_lt hbs⟩))
  · rcases lt_or_gt_of_ne hne_abs with habs | hbsa
    · have has := (hnc_b.mp ⟨hba, habs⟩).2
      exact Or.inr (Or.inr (Or.inr ⟨hba, has, harch_lt hba ha_lt has⟩))
    · exact Or.inr (Or.inl hbsa)

/-- Horizontal separation between distinct port arch bars. -/
theorem port_arch_disjoint (L : TreeBoxLayout Φ htri ho hχ hsd)
    {a b : Φ.dualGraph.Dart} (ha : ¬ L.isTreeDart a) (hb : ¬ L.isTreeDart b)
    (hne : a.edge ≠ b.edge) :
    Disjoint (openSegment ℝ (⟨L.xSlot a, L.archY a⟩ : ℂ) ⟨L.xSlot a.symm, L.archY a⟩)
      (openSegment ℝ (⟨L.xSlot b, L.archY b⟩ : ℂ) ⟨L.xSlot b.symm, L.archY b⟩) := by
  have hmain : ∀ {x y : Φ.dualGraph.Dart}, ¬ L.isTreeDart x → ¬ L.isTreeDart y →
      x.edge ≠ y.edge → L.contourIdx x < L.contourIdx x.symm →
      L.contourIdx y < L.contourIdx y.symm →
      Disjoint (openSegment ℝ (⟨L.xSlot x, L.archY x⟩ : ℂ) ⟨L.xSlot x.symm, L.archY x⟩)
        (openSegment ℝ (⟨L.xSlot y, L.archY y⟩ : ℂ) ⟨L.xSlot y.symm, L.archY y⟩) := by
    intro x y hx hy hxy hxlt hylt
    rcases L.port_noncrossing_cases hx hy hxy hxlt hylt with h1 | h2 | ⟨_, _, h3⟩ | ⟨_, _, h4⟩
    · refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
      have b1 := (L.openSegment_sign_re_mem_Ioo hxlt hz1).2
      have b2 := (L.openSegment_sign_re_mem_Ioo hylt hz2).1
      have hmid := (L.xSlot_sign_mul_lt_iff x.symm y).mpr h1; linarith
    · refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
      have b1 := (L.openSegment_sign_re_mem_Ioo hxlt hz1).1
      have b2 := (L.openSegment_sign_re_mem_Ioo hylt hz2).2
      have hmid := (L.xSlot_sign_mul_lt_iff y.symm x).mpr h2; linarith
    · exact openSegment_disjoint_of_im_eq_ne rfl rfl h3.ne
    · exact openSegment_disjoint_of_im_eq_ne rfl rfl h4.ne'
  have hord : ∀ d : Φ.dualGraph.Dart, L.contourIdx d < L.contourIdx d.symm ∨
      L.contourIdx d.symm < L.contourIdx d := fun d ↦
    lt_or_gt_of_ne fun h ↦ d.symm_ne (L.contourIdx.injective h).symm
  rcases hord a with ha' | ha' <;> rcases hord b with hb' | hb'
  · exact hmain ha hb hne ha' hb'
  · rw [openSegment_symm ℝ (⟨L.xSlot b, L.archY b⟩ : ℂ)]
    simpa [Dart.symm_symm, L.archY_symm] using
      hmain ha ((L.isTreeDart_symm b).not.mpr hb) (by rwa [Dart.edge_symm]) ha'
        (by simpa [Dart.symm_symm] using hb')
  · rw [openSegment_symm ℝ (⟨L.xSlot a, L.archY a⟩ : ℂ)]
    simpa [Dart.symm_symm, L.archY_symm] using
      hmain ((L.isTreeDart_symm a).not.mpr ha) hb (by rwa [Dart.edge_symm])
        (by simpa [Dart.symm_symm] using ha') hb'
  · rw [openSegment_symm ℝ (⟨L.xSlot a, L.archY a⟩ : ℂ),
        openSegment_symm ℝ (⟨L.xSlot b, L.archY b⟩ : ℂ)]
    simpa [Dart.symm_symm, L.archY_symm] using
      hmain ((L.isTreeDart_symm a).not.mpr ha) ((L.isTreeDart_symm b).not.mpr hb)
        (by rwa [Dart.edge_symm, Dart.edge_symm])
        (by simpa [Dart.symm_symm] using ha') (by simpa [Dart.symm_symm] using hb')

/-- No point `(xSlot q, y)` with `y ≥ archY q` lies in any port arch open segment. -/
theorem port_point_notMem_arch (L : TreeBoxLayout Φ htri ho hχ hsd)
    {a q : Φ.dualGraph.Dart} (ha : ¬ L.isTreeDart a) (hq : ¬ L.isTreeDart q)
    {y : ℝ} (hy : L.archY q ≤ y) :
    (⟨L.xSlot q, y⟩ : ℂ) ∉
      openSegment ℝ (⟨L.xSlot a, L.archY a⟩ : ℂ) ⟨L.xSlot a.symm, L.archY a⟩ := by
  intro hz2
  have hz_im : y = L.archY a := by
    simpa using openSegment_im_eq (a := (⟨L.xSlot a, L.archY a⟩ : ℂ))
      (b := (⟨L.xSlot a.symm, L.archY a⟩ : ℂ)) rfl hz2
  have hstep : ∀ {x : Φ.dualGraph.Dart}, ¬ L.isTreeDart x →
      L.contourIdx x < L.contourIdx x.symm →
      (⟨L.xSlot q, y⟩ : ℂ) ∈
        openSegment ℝ (⟨L.xSlot x, L.archY x⟩ : ℂ) ⟨L.xSlot x.symm, L.archY x⟩ →
      L.archY x < L.archY q := by
    intro x hx hxlt hmem
    have hre := L.openSegment_sign_re_mem_Ioo hxlt hmem
    have h1 : L.contourIdx x < L.contourIdx q := (L.xSlot_sign_mul_lt_iff x q).mp hre.1
    have h2 : L.contourIdx q < L.contourIdx x.symm := (L.xSlot_sign_mul_lt_iff q x.symm).mp hre.2
    have hne : x.edge ≠ q.edge := fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have : x = q := Dart.ext _ _ (Prod.ext e1 e2); rw [this] at h1; exact lt_irrefl _ h1
      · have : x.symm = q := Dart.ext _ _ (Prod.ext e2 e1); rw [this] at h2; exact lt_irrefl _ h2
    rcases lt_or_gt_of_ne (fun h ↦ q.symm_ne (L.contourIdx.injective h).symm) with hqlt | hqlt
    · rcases L.port_noncrossing_cases hx hq hne hxlt hqlt with h | h | ⟨_, _, h⟩ | ⟨h, _, _⟩
      · exact absurd (h2.trans h) (lt_irrefl _)
      · exact absurd (hqlt.trans (h.trans h1)) (lt_irrefl _)
      · exact h
      · exact absurd (h.trans h1) (lt_irrefl _)
    · have hqlt' : L.contourIdx q.symm < L.contourIdx q.symm.symm := by
        simpa [Dart.symm_symm] using hqlt
      rcases L.port_noncrossing_cases hx ((L.isTreeDart_symm q).not.mpr hq)
          (by rwa [Dart.edge_symm]) hxlt hqlt' with h | h | ⟨_, _, h⟩ | ⟨_, h, _⟩
      · exact absurd (h2.trans (h.trans hqlt)) (lt_irrefl _)
      · simp only [Dart.symm_symm] at h; exact absurd (h.trans h1) (lt_irrefl _)
      · simpa [L.archY_symm] using h
      · simp only [Dart.symm_symm] at h; exact absurd (h2.trans h) (lt_irrefl _)
  rcases lt_or_gt_of_ne (fun h ↦ a.symm_ne (L.contourIdx.injective h).symm) with halt | halt
  · linarith [hstep ha halt hz2]
  · rw [openSegment_symm] at hz2
    have := hstep ((L.isTreeDart_symm a).not.mpr ha) (by simpa [Dart.symm_symm] using halt)
      (by simpa [Dart.symm_symm, L.archY_symm] using hz2)
    rw [L.archY_symm] at this; linarith

/-- Disjointness of a vertical port drop at `xSlot q` (with `archY q ≤ yTop`) from any horizontal
port arch bar. -/
theorem port_drop_arch_disjoint (L : TreeBoxLayout Φ htri ho hχ hsd)
    {a q : Φ.dualGraph.Dart} (ha : ¬ L.isTreeDart a) (hq : ¬ L.isTreeDart q)
    {yTop : ℝ} (hy : L.archY q ≤ yTop) :
    Disjoint (openSegment ℝ (⟨L.xSlot q, L.archY q⟩ : ℂ) ⟨L.xSlot q, yTop⟩)
      (openSegment ℝ (⟨L.xSlot a, L.archY a⟩ : ℂ) ⟨L.xSlot a.symm, L.archY a⟩) := by
  refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
  have hz_re : z.re = L.xSlot q := by
    simpa using openSegment_re_eq (a := (⟨L.xSlot q, L.archY q⟩ : ℂ))
      (b := (⟨L.xSlot q, yTop⟩ : ℂ)) rfl hz1
  have hz_im : L.archY q ≤ z.im := by
    have := (openSegment_im_bounds hz1).1; rwa [min_eq_left hy] at this
  have hzeq : z = ⟨L.xSlot q, z.im⟩ := Complex.ext hz_re rfl
  rw [hzeq] at hz2
  exact L.port_point_notMem_arch ha hq hz_im hz2

end TreeBoxLayout

end Papers.arxiv_2409_19639
