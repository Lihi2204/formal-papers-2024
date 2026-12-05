module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Grošelj, Hendrik Speleers, "Using
   Geometric Symmetries to Achieve Super-Smoothness for Cubic Powell-Sabin Splines",
   arXiv:2411.05170 (v1), https://arxiv.org/abs/2411.05170. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05170.Triangulation

/-!
# Powell--Sabin 6-Split Refinements and Local Conformality

This module defines Powell--Sabin 6-split refinements `PowellSabinRefinement` on conformal planar
triangulations, their subtriangle indexing `SubTriIdx`, convex edge/interior split ratios,
subtriangle barycentric formulas, global conformality (`isConformalTriangulation_psTriangle`), and
domain preservation (`triDomain_psTriangle`) under standard Lean axioms.

## Main declarations (`namespace Papers.arxiv_2411_05170`)

- `PowellSabinRefinement` ($\Delta_{\mathrm{PS}}$), `SubTriIdx`, `otherIdx`, `card_subTriIdx`.
- `PowellSabinRefinement.edgeSplitRatio` ($\lambda_{i,j}$),
  `PowellSabinRefinement.triSplitEdgeRatio` ($\mu$), `PowellSabinRefinement.triSplitBary`.
- `PowellSabinRefinement.psTriangle`, `PowellSabinRefinement.subTriangle`,
  `PowellSabinRefinement.isConformalTriangulation_psTriangle`,
  `PowellSabinRefinement.triDomain_psTriangle`,
  `PowellSabinRefinement.subTriangle_closedSimplex_inter_of_shared_edge`,
  `PowellSabinRefinement.subTriangle_closedSimplex_inter_same_tri`,
  `PowellSabinRefinement.other_vertex_notMem_affineSpan_vertex_triSplit`.

## Source correspondence

- `ps3_symmetries.tex` (arXiv:2411.05170v1):
  - Section 2.1 (`\label{sec:c1_space}`, lines 95--128): Powell--Sabin refinement definition,
    6-split subtriangles $\Delta_{\mathrm{PS}}$, convexity ratios $\lambda_{i,j}, \mu$, and
    conformality of the refined triangulation.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2411_05170

private lemma sum_fin3_perm {M : Type*} [AddCommMonoid M] (f : Fin 3 → M)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ m : Fin 3, f m = f i + f j + f k := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hk : Finset.erase (Finset.erase Finset.univ i) j = {k} := by
    ext m; simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_singleton, and_true]
    revert hij hik hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> decide
  rw [hk, Finset.sum_singleton, add_assoc]

private lemma fin3_mem_perm {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (m : Fin 3) : m = i ∨ m = j ∨ m = k := by
  revert hij hik hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> decide

/-! ### 2. Powell--Sabin Refinement -/

/-- A Powell--Sabin 6-split refinement $\Delta_{\mathrm{PS}}$ of a conformal planar triangulation
`F`: each macro-triangle `F t` has an interior split point `triSplit t` ($v_{ijk}$), each edge
`s(u, v)` has an open-segment split point `edgeSplit s(u, v)` ($v_{ij}$), and for every shared
edge of distinct triangles `t₁ ≠ t₂`, `edgeSplit e` lies on the open segment between
`triSplit t₁` and `triSplit t₂`. -/
@[ext]
structure PowellSabinRefinement {ι : Type*} [Fintype ι]
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) where
  /-- The underlying planar triangulation `F` is conformal. -/
  conformal : SimplexSpline.IsConformalTriangulation F
  /-- Triangle split point $v_{ijk}$ inside each macro-triangle `F t`. -/
  triSplit : ι → EuclideanSpace ℝ (Fin 2)
  /-- Each triangle split point lies strictly inside `(F t).openSimplex`. -/
  triSplit_mem_openSimplex : ∀ t : ι, triSplit t ∈ (F t).openSimplex
  /-- Edge split point $v_{ij}$ on each edge of `F`. -/
  edgeSplit : Sym2 (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2)
  /-- Each edge split point lies in the open segment of its edge. -/
  edgeSplit_mem_openSegment : ∀ {u v : EuclideanSpace ℝ (Fin 2)},
    s(u, v) ∈ SimplexSpline.triEdges F → edgeSplit s(u, v) ∈ openSegment ℝ u v
  /-- For an interior edge shared by `t₁ ≠ t₂`, the edge split point lies strictly between
  `triSplit t₁` and `triSplit t₂`. -/
  edgeSplit_mem_openSegment_triSplit : ∀ {t₁ t₂ : ι} {e : Sym2 (EuclideanSpace ℝ (Fin 2))},
    t₁ ≠ t₂ → e ∈ SimplexSpline.triEdgeSet (F t₁) → e ∈ SimplexSpline.triEdgeSet (F t₂) →
      edgeSplit e ∈ openSegment ℝ (triSplit t₁) (triSplit t₂)

/-- Ordered pairs `(i, j)` of distinct indices in `Fin 3`, indexing the 6 subtriangles of a
6-split. -/
abbrev SubTriIdx := {p : Fin 3 × Fin 3 // p.1 ≠ p.2}

/-- There are exactly 6 subtriangles in each macro-triangle 6-split. -/
theorem card_subTriIdx : Fintype.card SubTriIdx = 6 := by decide

/-- The unique third vertex index in `Fin 3` distinct from `p.1.1` and `p.1.2`. -/
def otherIdx (p : SubTriIdx) : Fin 3 := -(p.1.1 + p.1.2)

/-- Definitional unfolding of `otherIdx`. -/
theorem otherIdx_def (p : SubTriIdx) : otherIdx p = -(p.1.1 + p.1.2) := rfl

/-- `otherIdx p` is distinct from `p.1.1`. -/
theorem otherIdx_ne_fst (p : SubTriIdx) : otherIdx p ≠ p.1.1 := by
  rcases p with ⟨⟨i, j⟩, hij⟩; revert hij; fin_cases i <;> fin_cases j <;> decide

/-- `otherIdx p` is distinct from `p.1.2`. -/
theorem otherIdx_ne_snd (p : SubTriIdx) : otherIdx p ≠ p.1.2 := by
  rcases p with ⟨⟨i, j⟩, hij⟩; revert hij; fin_cases i <;> fin_cases j <;> decide

/-- Characterization of `otherIdx p = k` as `k ≠ p.1.1 ∧ k ≠ p.1.2`. -/
theorem otherIdx_eq_iff (p : SubTriIdx) {k : Fin 3} :
    otherIdx p = k ↔ k ≠ p.1.1 ∧ k ≠ p.1.2 := by
  rcases p with ⟨⟨i, j⟩, hij⟩; revert hij; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

/-- Every index in `Fin 3` equals `p.1.1`, `p.1.2`, or `otherIdx p`. -/
theorem fin_three_eq_of_subTriIdx (p : SubTriIdx) (k : Fin 3) :
    k = p.1.1 ∨ k = p.1.2 ∨ k = otherIdx p := by
  rcases p with ⟨⟨i, j⟩, hij⟩; revert hij; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

/-- Swapping `p.1.1` and `p.1.2` leaves `otherIdx` unchanged. -/
@[simp, grind =]
theorem otherIdx_swap (p : SubTriIdx) :
    otherIdx ⟨(p.1.2, p.1.1), p.2.symm⟩ = otherIdx p := by simp [otherIdx_def, add_comm]

namespace PowellSabinRefinement

section RefinementAPI

variable {ι : Type*} [Fintype ι]
variable {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
variable (Δ : PowellSabinRefinement F)

/-- Variant of `edgeSplit_mem_openSegment` taking `e ∈ SimplexSpline.triEdgeSet (F t)`. -/
theorem edgeSplit_mem_openSegment_of_triEdgeSet {t : ι} {u v : EuclideanSpace ℝ (Fin 2)}
    (h : s(u, v) ∈ SimplexSpline.triEdgeSet (F t)) :
    Δ.edgeSplit s(u, v) ∈ openSegment ℝ u v :=
  Δ.edgeSplit_mem_openSegment ((SimplexSpline.mem_triEdges_iff F).mpr ⟨t, h⟩)

/-- Every edge split point `Δ.edgeSplit e` for `e ∈ triEdges F` is not a macro-vertex. -/
theorem edgeSplit_notMem_triVertices {e : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (he : e ∈ SimplexSpline.triEdges F) : Δ.edgeSplit e ∉ SimplexSpline.triVertices F := by
  intro hv
  obtain ⟨t, hte⟩ := (SimplexSpline.mem_triEdges_iff F).mp he
  obtain ⟨t', hvt'⟩ := (SimplexSpline.mem_triVertices_iff F).mp hv
  induction e using Sym2.ind with
  | _ u v =>
    have hsplit := Δ.edgeSplit_mem_openSegment he
    obtain ⟨i, j, k, hij, hik, hjk, hu, hv⟩ := exists_perm_of_mem_triEdgeSet (F t) hte
    have hpos := triBary_edge_openSegment_pos (F t) hij (hu ▸ hv ▸ hsplit)
    have not_v_of_t : Δ.edgeSplit s(u, v) ∉ SimplexSpline.triVertexSet (F t) := fun hvt ↦ by
      obtain ⟨m, hm⟩ := (SimplexSpline.mem_triVertexSet_iff_exists (F t)).mp hvt
      rw [hu, hv] at hpos; rw [← hm] at hpos
      rcases fin3_mem_perm hij hik hjk m with rfl | rfl | rfl
      · have := hpos.2; rw [triBary_points] at this; simp [hij] at this
      · have := hpos.1; rw [triBary_points] at this; simp [hij.symm] at this
      · have := hpos.1; rw [triBary_points] at this; simp [hik.symm] at this
    by_cases heqt : t = t'
    · exact not_v_of_t (heqt ▸ hvt')
    · obtain ⟨m', hm'⟩ := (SimplexSpline.mem_triVertexSet_iff_exists (F t')).mp hvt'
      have hinter : Δ.edgeSplit s(u, v) ∈ (F t).closedSimplex ∩ (F t').closedSimplex :=
        ⟨(SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet (F t) hte).2.2.2
          (openSegment_subset_segment ℝ u v hsplit), hm' ▸ (F t').point_mem_closedSimplex m'⟩
      rcases Δ.conformal t t' heqt with hemp | ⟨w, hw1, -, hw⟩ | ⟨a, b, hab1, hab2, hab⟩
      · rw [hemp] at hinter; exact hinter
      · exact not_v_of_t ((Set.mem_singleton_iff.mp (hw ▸ hinter)) ▸ hw1)
      · obtain ⟨ia, ja, ka, _, hiaka, hjaka, ha, hb⟩ := exists_perm_of_mem_triEdgeSet (F t') hab2
        have hka0 : triBary (F t') (Δ.edgeSplit s(u, v)) ka = 0 := by
          refine triBary_segment_eq_zero (F t') ?_ ?_ (hab ▸ hinter)
          · rw [← ha, triBary_points]; simp [hiaka]
          · rw [← hb, triBary_points]; simp [hjaka]
        rw [← hm', triBary_points] at hka0
        have hm'ne : m' ≠ ka := fun h ↦ by simp [h] at hka0
        have hm'ab : m' = ia ∨ m' = ja := by
          revert hm'ne hiaka hjaka; fin_cases ia <;> fin_cases ja <;> fin_cases ka <;>
            fin_cases m' <;> simp_all
        apply not_v_of_t; rw [← hm']
        rcases hm'ab with rfl | rfl
        · exact ha ▸ (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet (F t) hab1).1
        · exact hb ▸ (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet (F t) hab1).2.1

/-- The map `Δ.edgeSplit` is injective on `SimplexSpline.triEdges F`. -/
theorem edgeSplit_injOn_triEdges : Set.InjOn Δ.edgeSplit (SimplexSpline.triEdges F) := by
  intro e₁ he₁ e₂ he₂ heq
  obtain ⟨t₁, ht₁⟩ := (SimplexSpline.mem_triEdges_iff F).mp he₁
  obtain ⟨t₂, ht₂⟩ := (SimplexSpline.mem_triEdges_iff F).mp he₂
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      have hs₁ := Δ.edgeSplit_mem_openSegment he₁
      have hs₂ := Δ.edgeSplit_mem_openSegment he₂
      by_cases heqt : t₁ = t₂
      · subst heqt; exact eq_triEdgeSet_of_openSegment_mem_segment (F t₁) ht₁ ht₂ hs₁
          (openSegment_subset_segment ℝ u₂ v₂ (heq ▸ hs₂))
      · have hinter : Δ.edgeSplit s(u₁, v₁) ∈ (F t₁).closedSimplex ∩ (F t₂).closedSimplex :=
          ⟨(SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet (F t₁) ht₁).2.2.2
            (openSegment_subset_segment ℝ _ _ hs₁),
            heq ▸ (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet (F t₂) ht₂).2.2.2
              (openSegment_subset_segment ℝ _ _ hs₂)⟩
        rcases Δ.conformal t₁ t₂ heqt with hemp | ⟨w, hw1, -, hw⟩ | ⟨a, b, hab1, hab2, hab⟩
        · rw [hemp] at hinter; exact hinter.elim
        · exact absurd ((Set.mem_singleton_iff.mp (hw ▸ hinter)) ▸
            (SimplexSpline.mem_triVertices_iff F).mpr ⟨t₁, hw1⟩)
            (Δ.edgeSplit_notMem_triVertices he₁)
        · exact (eq_triEdgeSet_of_openSegment_mem_segment (F t₁) ht₁ hab1 hs₁ (hab ▸ hinter)).trans
            (eq_triEdgeSet_of_openSegment_mem_segment (F t₂) ht₂ hab2 hs₂
              (heq ▸ hab ▸ hinter)).symm

/-- Distinct triangles have distinct split points. -/
theorem triSplit_ne_of_ne {t₁ t₂ : ι} (hne : t₁ ≠ t₂) : Δ.triSplit t₁ ≠ Δ.triSplit t₂ :=
  fun heq ↦ Set.disjoint_left.mp (SimplexSpline.openSimplex_disjoint_of_ne Δ.conformal hne)
    (Δ.triSplit_mem_openSimplex t₁) (heq ▸ Δ.triSplit_mem_openSimplex t₂)

/-- Every triangle split point is distinct from every edge split point. -/
theorem triSplit_ne_edgeSplit {t : ι} {e : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (he : e ∈ SimplexSpline.triEdges F) : Δ.triSplit t ≠ Δ.edgeSplit e := by
  obtain ⟨t', ht'⟩ := (SimplexSpline.mem_triEdges_iff F).mp he
  induction e using Sym2.ind with
  | _ u v =>
    have hseg := (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet (F t') ht').2.2.2
      (openSegment_subset_segment ℝ u v (Δ.edgeSplit_mem_openSegment he))
    by_cases heqt : t = t'
    · subst heqt; exact fun heq ↦ Set.disjoint_left.mp
        (SimplexSpline.disjoint_openSimplex_segment_of_mem_triEdgeSet (F t) ht')
        (Δ.triSplit_mem_openSimplex t)
        (heq ▸ openSegment_subset_segment ℝ u v (Δ.edgeSplit_mem_openSegment he))
    · exact fun heq ↦ Set.disjoint_left.mp
        (openSimplex_disjoint_closedSimplex_of_ne Δ.conformal heqt)
        (Δ.triSplit_mem_openSimplex t) (heq ▸ hseg)

/-- Every vertex of `F` is distinct from every triangle split point. -/
theorem vertex_ne_triSplit {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ SimplexSpline.triVertices F)
    (t : ι) : v ≠ Δ.triSplit t := by
  obtain ⟨t', ht'⟩ := (SimplexSpline.mem_triVertices_iff F).mp hv
  obtain ⟨i', hi'⟩ := (SimplexSpline.mem_triVertexSet_iff_exists (F t')).mp ht'
  by_cases heqt : t' = t
  · subst heqt; exact fun heq ↦ SimplexSpline.point_notMem_openSimplex (F t') i'
      (hi'.trans heq ▸ Δ.triSplit_mem_openSimplex t')
  · exact fun heq ↦ Set.disjoint_left.mp
      (openSimplex_disjoint_closedSimplex_of_ne Δ.conformal (Ne.symm heqt))
      (Δ.triSplit_mem_openSimplex t) (heq ▸ hi' ▸ (F t').point_mem_closedSimplex i')

private lemma openSegment_ratio_symm {a b m : EuclideanSpace ℝ (Fin 2)} (hne : a ≠ b) :
    inner ℝ (m - b) (a - b) / ‖a - b‖ ^ 2 = 1 - inner ℝ (m - a) (b - a) / ‖b - a‖ ^ 2 := by
  have hnorm0 : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hnorm_eq : ‖a - b‖ ^ 2 = ‖b - a‖ ^ 2 := norm_sub_rev a b ▸ rfl
  have hsub : m - b = (m - a) - (b - a) := by abel
  have hdir : a - b = -(b - a) := by abel
  rw [hnorm_eq, hsub, hdir, inner_sub_left, inner_neg_right, inner_neg_right,
    real_inner_self_eq_norm_sq]
  field_simp [hnorm0]; ring

private lemma openSegment_ratio_spec {a b m : EuclideanSpace ℝ (Fin 2)} (hne : a ≠ b)
    (hm : m ∈ openSegment ℝ a b) :
    let r := inner ℝ (m - a) (b - a) / ‖b - a‖ ^ 2
    0 < r ∧ r < 1 ∧ m = (1 - r) • a + r • b := by
  have hnorm : ‖b - a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm))
  rw [openSegment_eq_image] at hm; obtain ⟨θ, ⟨h0, h1⟩, hθ⟩ := hm
  have hdiff : m - a = θ • (b - a) := by rw [← hθ]; module
  have hr : inner ℝ (m - a) (b - a) / ‖b - a‖ ^ 2 = θ := by
    rw [hdiff, real_inner_smul_left, real_inner_self_eq_norm_sq, mul_div_cancel_right₀ _ hnorm]
  exact ⟨hr ▸ h0, hr ▸ h1, hr ▸ hθ.symm⟩

/-- Canonical edge-split ratio $\lambda_{i,j} \in (0, 1)$ along edge `s(vi, vj)`. -/
noncomputable def edgeSplitRatio (vi vj : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  inner ℝ (Δ.edgeSplit s(vi, vj) - vi) (vj - vi) / ‖vj - vi‖ ^ 2

/-- Definitional unfolding of `edgeSplitRatio`. -/
theorem edgeSplitRatio_def (vi vj : EuclideanSpace ℝ (Fin 2)) :
    Δ.edgeSplitRatio vi vj = inner ℝ (Δ.edgeSplit s(vi, vj) - vi) (vj - vi) / ‖vj - vi‖ ^ 2 := rfl

/-- Symmetry of `edgeSplitRatio`: for `vi ≠ vj`,
`Δ.edgeSplitRatio vj vi = 1 - Δ.edgeSplitRatio vi vj`. -/
theorem edgeSplitRatio_symm {vi vj : EuclideanSpace ℝ (Fin 2)} (hne : vi ≠ vj) :
    Δ.edgeSplitRatio vj vi = 1 - Δ.edgeSplitRatio vi vj := by
  simpa [edgeSplitRatio_def, Sym2.eq_swap] using openSegment_ratio_symm hne

private lemma edgeSplitRatio_spec {vi vj : EuclideanSpace ℝ (Fin 2)}
    (h : s(vi, vj) ∈ SimplexSpline.triEdges F) :
    0 < Δ.edgeSplitRatio vi vj ∧ Δ.edgeSplitRatio vi vj < 1 ∧
      Δ.edgeSplit s(vi, vj) = (1 - Δ.edgeSplitRatio vi vj) • vi + Δ.edgeSplitRatio vi vj • vj := by
  obtain ⟨t, ht⟩ := (SimplexSpline.mem_triEdges_iff F).mp h
  exact openSegment_ratio_spec
    (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet (F t) ht).2.2.1
    (Δ.edgeSplit_mem_openSegment h)

/-- For any edge `s(vi, vj) ∈ triEdges F`, `0 < Δ.edgeSplitRatio vi vj`. -/
theorem edgeSplitRatio_pos {vi vj : EuclideanSpace ℝ (Fin 2)}
    (h : s(vi, vj) ∈ SimplexSpline.triEdges F) : 0 < Δ.edgeSplitRatio vi vj :=
  (edgeSplitRatio_spec Δ h).1

/-- For any edge `s(vi, vj) ∈ triEdges F`, `Δ.edgeSplitRatio vi vj < 1`. -/
theorem edgeSplitRatio_lt_one {vi vj : EuclideanSpace ℝ (Fin 2)}
    (h : s(vi, vj) ∈ SimplexSpline.triEdges F) : Δ.edgeSplitRatio vi vj < 1 :=
  (edgeSplitRatio_spec Δ h).2.1

/-- Affine-combination identity for `edgeSplit s(vi, vj)` in terms of `edgeSplitRatio`. -/
theorem edgeSplit_eq_smul_add_smul {vi vj : EuclideanSpace ℝ (Fin 2)}
    (h : s(vi, vj) ∈ SimplexSpline.triEdges F) :
    Δ.edgeSplit s(vi, vj) = (1 - Δ.edgeSplitRatio vi vj) • vi + Δ.edgeSplitRatio vi vj • vj :=
  (edgeSplitRatio_spec Δ h).2.2

/-- Canonical convex weight $\mu \in (0, 1)$ placing `Δ.edgeSplit e` on
`[triSplit t, triSplit t']`. -/
noncomputable def triSplitEdgeRatio (t t' : ι) (e : Sym2 (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  inner ℝ (Δ.edgeSplit e - Δ.triSplit t) (Δ.triSplit t' - Δ.triSplit t) /
    ‖Δ.triSplit t' - Δ.triSplit t‖ ^ 2

/-- Definitional unfolding of `triSplitEdgeRatio`. -/
theorem triSplitEdgeRatio_def (t t' : ι) (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    Δ.triSplitEdgeRatio t t' e =
      inner ℝ (Δ.edgeSplit e - Δ.triSplit t) (Δ.triSplit t' - Δ.triSplit t) /
        ‖Δ.triSplit t' - Δ.triSplit t‖ ^ 2 := rfl

/-- Symmetry of `triSplitEdgeRatio`:
`Δ.triSplitEdgeRatio t' t e = 1 - Δ.triSplitEdgeRatio t t' e`. -/
theorem triSplitEdgeRatio_symm {t t' : ι} (hne : t ≠ t')
    (e : Sym2 (EuclideanSpace ℝ (Fin 2))) :
    Δ.triSplitEdgeRatio t' t e = 1 - Δ.triSplitEdgeRatio t t' e :=
  openSegment_ratio_symm (Δ.triSplit_ne_of_ne hne)

private lemma triSplitEdgeRatio_spec {t t' : ι} (hne : t ≠ t')
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (ht : e ∈ SimplexSpline.triEdgeSet (F t)) (ht' : e ∈ SimplexSpline.triEdgeSet (F t')) :
    0 < Δ.triSplitEdgeRatio t t' e ∧ Δ.triSplitEdgeRatio t t' e < 1 ∧
      Δ.edgeSplit e =
        (1 - Δ.triSplitEdgeRatio t t' e) • Δ.triSplit t +
          Δ.triSplitEdgeRatio t t' e • Δ.triSplit t' :=
  openSegment_ratio_spec (Δ.triSplit_ne_of_ne hne)
    (Δ.edgeSplit_mem_openSegment_triSplit hne ht ht')

/-- Positivity of `triSplitEdgeRatio t t' e` for distinct triangles sharing `e`. -/
theorem triSplitEdgeRatio_pos {t t' : ι} (hne : t ≠ t') {e : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (ht : e ∈ SimplexSpline.triEdgeSet (F t)) (ht' : e ∈ SimplexSpline.triEdgeSet (F t')) :
    0 < Δ.triSplitEdgeRatio t t' e := (triSplitEdgeRatio_spec Δ hne ht ht').1

/-- Upper bound `triSplitEdgeRatio t t' e < 1` for distinct triangles sharing `e`. -/
theorem triSplitEdgeRatio_lt_one {t t' : ι} (hne : t ≠ t')
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (ht : e ∈ SimplexSpline.triEdgeSet (F t)) (ht' : e ∈ SimplexSpline.triEdgeSet (F t')) :
    Δ.triSplitEdgeRatio t t' e < 1 := (triSplitEdgeRatio_spec Δ hne ht ht').2.1

/-- Affine-combination identity for `edgeSplit e` in terms of `triSplit t` and `triSplit t'`. -/
theorem edgeSplit_eq_triSplit_smul_add_smul {t t' : ι} (hne : t ≠ t')
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (ht : e ∈ SimplexSpline.triEdgeSet (F t)) (ht' : e ∈ SimplexSpline.triEdgeSet (F t')) :
    Δ.edgeSplit e =
      (1 - Δ.triSplitEdgeRatio t t' e) • Δ.triSplit t +
        Δ.triSplitEdgeRatio t t' e • Δ.triSplit t' :=
  (triSplitEdgeRatio_spec Δ hne ht ht').2.2

/-- Barycentric coordinates of `Δ.triSplit t` in macro-triangle `F t`. -/
noncomputable def triSplitBary (t : ι) : Fin 3 → ℝ := triBary (F t) (Δ.triSplit t)

/-- Definitional unfolding of `triSplitBary`. -/
theorem triSplitBary_def (t : ι) : Δ.triSplitBary t = triBary (F t) (Δ.triSplit t) := rfl

/-- All three barycentric coordinates of `Δ.triSplit t` in `F t` are strictly positive. -/
theorem triSplitBary_pos (t : ι) (m : Fin 3) : 0 < Δ.triSplitBary t m :=
  (mem_openSimplex_iff_triBary (F t)).mp (Δ.triSplit_mem_openSimplex t) m

/-- The barycentric coordinates `Δ.triSplitBary t` sum to `1`. -/
@[simp, grind =]
theorem sum_triSplitBary (t : ι) : ∑ m : Fin 3, Δ.triSplitBary t m = 1 := sum_triBary (F t) _

/-- `Δ.triSplit t` equals the `triSplitBary`-weighted combination of the vertices of `F t`. -/
@[simp]
theorem sum_triSplitBary_smul (t : ι) :
    ∑ m : Fin 3, Δ.triSplitBary t m • (F t).points m = Δ.triSplit t := sum_triBary_smul (F t) _

/-- Affine independence of `[v_i, v_{ij}, v_{ijk}]` for any edge `s(vi, vj)` of `F t`. -/
theorem affineIndependent_vertex_edgeSplit_triSplit (t : ι)
    {vi vj : EuclideanSpace ℝ (Fin 2)} (h : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t)) :
    AffineIndependent ℝ ![vi, Δ.edgeSplit s(vi, vj), Δ.triSplit t] := by
  obtain ⟨i, j, k, hij, hik, hjk, hi, hj⟩ := exists_perm_of_mem_triEdgeSet (F t) h
  have hmem : s(vi, vj) ∈ SimplexSpline.triEdges F := (SimplexSpline.mem_triEdges_iff F).mpr ⟨t, h⟩
  have hne := (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet (F t) h).2.2.1
  have hlam := Δ.edgeSplitRatio_pos hmem
  have hdiff : Δ.edgeSplit s(vi, vj) - vi = Δ.edgeSplitRatio vi vj • (vj - vi) := by
    rw [Δ.edgeSplit_eq_smul_add_smul hmem]; module
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  intro c hc idx
  have hc' : c ⟨1, by decide⟩ • (Δ.edgeSplit s(vi, vj) - vi) +
      c ⟨2, by decide⟩ • (Δ.triSplit t - vi) = 0 := by
    have huniv : (Finset.univ : Finset {m : Fin 3 // m ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by
      ext ⟨m, hm⟩; fin_cases m; exacts [absurd rfl hm, by simp, by simp]
    change ∑ m ∈ (Finset.univ : Finset {m : Fin 3 // m ≠ 0}),
      c m • (![vi, Δ.edgeSplit s(vi, vj), Δ.triSplit t] m -ᵥ
        ![vi, Δ.edgeSplit s(vi, vj), Δ.triSplit t] 0) = 0 at hc
    rw [huniv, Finset.sum_pair (by decide)] at hc; simpa [vsub_eq_sub] using hc
  have hk_val : (triBaryMap (F t) k).linear (Δ.edgeSplit s(vi, vj) - vi) = 0 := by
    rw [hdiff, map_smul, ← vsub_eq_sub, AffineMap.linear_apply_vsub, triBaryMap_apply,
      triBaryMap_apply, ← hi, ← hj, triBary_points, triBary_points]; simp [hik, hjk]
  have hk_c : (triBaryMap (F t) k).linear (Δ.triSplit t - vi) = Δ.triSplitBary t k := by
    rw [← vsub_eq_sub, AffineMap.linear_apply_vsub, triBaryMap_apply, triBaryMap_apply,
      ← triSplitBary_def, ← hi, triBary_points]; simp [hik]
  have hlin0 := congrArg (triBaryMap (F t) k).linear hc'
  rw [map_add, map_smul, map_smul, hk_val, hk_c, map_zero, smul_zero, zero_add,
    smul_eq_mul] at hlin0
  have hc2 : c ⟨2, by decide⟩ = 0 :=
    (mul_eq_zero.mp hlin0).resolve_right (Δ.triSplitBary_pos t k).ne'
  rw [hc2, zero_smul, add_zero, hdiff, smul_smul] at hc'
  have hc1 : c ⟨1, by decide⟩ = 0 :=
    (mul_eq_zero.mp ((smul_eq_zero.mp hc').resolve_right (sub_ne_zero.mpr hne.symm))).resolve_right
      hlam.ne'
  rcases idx with ⟨m, hm⟩; fin_cases m; exacts [(hm rfl).elim, hc1, hc2]

/-- The 6 subtriangles $\Delta_{\mathrm{PS}}$ indexed by `ι × SubTriIdx`, with vertices
`![(F t).points p.1.1, Δ.edgeSplit s((F t).points p.1.1, (F t).points p.1.2), Δ.triSplit t]`. -/
noncomputable def psTriangle :
    ι × SubTriIdx → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  fun ⟨t, p⟩ ↦
    ⟨![(F t).points p.1.1, Δ.edgeSplit s((F t).points p.1.1, (F t).points p.1.2), Δ.triSplit t],
      Δ.affineIndependent_vertex_edgeSplit_triSplit t
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p.2)⟩

/-- Definitional unfolding of `psTriangle`. -/
theorem psTriangle_def (t : ι) (p : SubTriIdx) :
    Δ.psTriangle (t, p) =
      ⟨![(F t).points p.1.1, Δ.edgeSplit s((F t).points p.1.1, (F t).points p.1.2), Δ.triSplit t],
        Δ.affineIndependent_vertex_edgeSplit_triSplit t
          (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p.2)⟩ := rfl

/-- The vertices of `Δ.psTriangle (t, p)`. -/
@[simp, grind =]
theorem psTriangle_points (t : ι) (p : SubTriIdx) :
    (Δ.psTriangle (t, p)).points =
      ![(F t).points p.1.1, Δ.edgeSplit s((F t).points p.1.1, (F t).points p.1.2),
        Δ.triSplit t] := rfl

/-- Coordinate-free constructor for a Powell--Sabin subtriangle $[v_i, v_{ij}, v_{ijk}]$. -/
noncomputable def subTriangle (t : ι) (vi vj : EuclideanSpace ℝ (Fin 2))
    (h : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t)) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![vi, Δ.edgeSplit s(vi, vj), Δ.triSplit t],
    Δ.affineIndependent_vertex_edgeSplit_triSplit t h⟩

/-- Definitional unfolding of `subTriangle`. -/
theorem subTriangle_def (t : ι) (vi vj : EuclideanSpace ℝ (Fin 2))
    (h : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t)) :
    Δ.subTriangle t vi vj h =
      ⟨![vi, Δ.edgeSplit s(vi, vj), Δ.triSplit t],
        Δ.affineIndependent_vertex_edgeSplit_triSplit t h⟩ := rfl

/-- The vertices of `Δ.subTriangle t vi vj h`. -/
@[simp, grind =]
theorem subTriangle_points (t : ι) (vi vj : EuclideanSpace ℝ (Fin 2))
    (h : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t)) :
    (Δ.subTriangle t vi vj h).points = ![vi, Δ.edgeSplit s(vi, vj), Δ.triSplit t] := rfl

omit [Fintype ι] in
/-- Given `s(vi, vj) ∈ triEdgeSet (F t)`, there is a unique `p : SubTriIdx` with
`(F t).points p.1.1 = vi` and `(F t).points p.1.2 = vj`. -/
theorem existsUnique_subTriIdx_eq (t : ι) {vi vj : EuclideanSpace ℝ (Fin 2)}
    (h : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t)) :
    ∃! p : SubTriIdx, (F t).points p.1.1 = vi ∧ (F t).points p.1.2 = vj := by
  obtain ⟨i, j, _, hij, _, _, hi, hj⟩ := exists_perm_of_mem_triEdgeSet (F t) h
  refine ⟨⟨(i, j), hij⟩, ⟨hi, hj⟩, fun p ⟨hp1, hp2⟩ ↦ ?_⟩
  ext1
  exact Prod.ext ((F t).independent.injective (hp1.trans hi.symm))
    ((F t).independent.injective (hp2.trans hj.symm))

/-- Identification of `Δ.subTriangle t vi vj h` with `Δ.psTriangle (t, p)`. -/
theorem subTriangle_eq_psTriangle (t : ι) {vi vj : EuclideanSpace ℝ (Fin 2)}
    (h : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t)) {p : SubTriIdx}
    (hp1 : (F t).points p.1.1 = vi) (hp2 : (F t).points p.1.2 = vj) :
    Δ.subTriangle t vi vj h = Δ.psTriangle (t, p) := by
  ext m
  fin_cases m <;> simp [hp1, hp2]

/-- Every subtriangle `Δ.psTriangle (t, p)` lies inside `(F t).closedSimplex`. -/
theorem psTriangle_closedSimplex_subset (t : ι) (p : SubTriIdx) :
    (Δ.psTriangle (t, p)).closedSimplex ⊆ (F t).closedSimplex := by
  rw [(Δ.psTriangle (t, p)).closedSimplex_def]
  refine convexHull_min ?_ (F t).convex_closedSimplex
  rintro x ⟨m, rfl⟩
  fin_cases m
  · exact (F t).point_mem_closedSimplex p.1.1
  · exact (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet (F t)
      (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p.2)).2.2.2
      (openSegment_subset_segment ℝ _ _ (Δ.edgeSplit_mem_openSegment_of_triEdgeSet
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p.2)))
  · exact (F t).openSimplex_subset_closedSimplex (Δ.triSplit_mem_openSimplex t)

/-- `subTriangle` version of `psTriangle_closedSimplex_subset`. -/
theorem subTriangle_closedSimplex_subset (t : ι) {vi vj : EuclideanSpace ℝ (Fin 2)}
    (h : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t)) :
    (Δ.subTriangle t vi vj h).closedSimplex ⊆ (F t).closedSimplex := by
  obtain ⟨p, ⟨hp1, hp2⟩, _⟩ := existsUnique_subTriIdx_eq t h
  rw [Δ.subTriangle_eq_psTriangle t h hp1 hp2]
  exact Δ.psTriangle_closedSimplex_subset t p

private lemma triBary_psTriangle_formula (t : ι) (p : SubTriIdx)
    (x : EuclideanSpace ℝ (Fin 2)) :
    let i := p.1.1; let j := p.1.2; let k := otherIdx p
    let b := triBary (F t) x; let γ := Δ.triSplitBary t
    let r : Fin 3 → ℝ := fun m ↦ b m / γ m
    let lam := Δ.edgeSplitRatio ((F t).points i) ((F t).points j)
    let α₂ := r k; let α₁ := γ j * (r j - r k) / lam
    let α₀ := (γ i * (r i - r k) * lam - γ j * (r j - r k) * (1 - lam)) / lam
    triBary (Δ.psTriangle (t, p)) x = ![α₀, α₁, α₂] := by
  dsimp only
  set i := p.1.1; set j := p.1.2; set k := otherIdx p
  set b := triBary (F t) x; set γ := Δ.triSplitBary t
  set r : Fin 3 → ℝ := fun m ↦ b m / γ m
  set lam := Δ.edgeSplitRatio ((F t).points i) ((F t).points j)
  set α₂ := r k; set α₁ := γ j * (r j - r k) / lam
  set α₀ := (γ i * (r i - r k) * lam - γ j * (r j - r k) * (1 - lam)) / lam
  have hij : i ≠ j := p.2; have hik : i ≠ k := (otherIdx_ne_fst p).symm
  have hjk : j ≠ k := (otherIdx_ne_snd p).symm
  have he : s((F t).points i, (F t).points j) ∈ SimplexSpline.triEdges F :=
    (SimplexSpline.mem_triEdges_iff F).mpr ⟨t, SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p.2⟩
  have hlam0 : lam ≠ 0 := (Δ.edgeSplitRatio_pos he).ne'
  have hr_i : r i * γ i = b i := div_mul_cancel₀ _ (Δ.triSplitBary_pos t i).ne'
  have hr_j : r j * γ j = b j := div_mul_cancel₀ _ (Δ.triSplitBary_pos t j).ne'
  have hr_k : r k * γ k = b k := div_mul_cancel₀ _ (Δ.triSplitBary_pos t k).ne'
  have hγsum : γ i + γ j + γ k = 1 := by
    rw [← sum_fin3_perm γ hij hik hjk]; exact Δ.sum_triSplitBary t
  have hbsum : b i + b j + b k = 1 := by
    rw [← sum_fin3_perm b hij hik hjk]; exact sum_triBary (F t) x
  have hsum : ∑ m : Fin 3, ![α₀, α₁, α₂] m = 1 := by
    rw [Fin.sum_univ_three]; change α₀ + α₁ + α₂ = 1; apply mul_right_cancel₀ hlam0
    calc (α₀ + α₁ + α₂) * lam = α₀ * lam + α₁ * lam + α₂ * lam := by ring
      _ = (γ i * (r i - r k) * lam - γ j * (r j - r k) * (1 - lam)) +
            γ j * (r j - r k) + r k * lam := by
          dsimp [α₀, α₁, α₂]; rw [div_mul_cancel₀ _ hlam0, div_mul_cancel₀ _ hlam0]
      _ = (r i * γ i + r j * γ j + r k * (1 - γ i - γ j)) * lam := by ring
      _ = (b i + b j + b k) * lam := by
          rw [show 1 - γ i - γ j = γ k by linarith, hr_i, hr_j, hr_k]
      _ = 1 * lam := by rw [hbsum]
  have hpt : ∑ m : Fin 3, ![α₀, α₁, α₂] m • (Δ.psTriangle (t, p)).points m = x := by
    rw [Fin.sum_univ_three]
    change α₀ • (F t).points i + α₁ • Δ.edgeSplit s((F t).points i, (F t).points j) +
      α₂ • Δ.triSplit t = x
    have hsplit_c : Δ.triSplit t =
        γ i • (F t).points i + γ j • (F t).points j + γ k • (F t).points k := by
      rw [← sum_fin3_perm (fun m ↦ γ m • (F t).points m) hij hik hjk]
      exact (Δ.sum_triSplitBary_smul t).symm
    have hsplit_x : x = b i • (F t).points i + b j • (F t).points j + b k • (F t).points k := by
      rw [← sum_fin3_perm (fun m ↦ b m • (F t).points m) hij hik hjk]
      exact (sum_triBary_smul (F t) x).symm
    rw [Δ.edgeSplit_eq_smul_add_smul he, hsplit_c, hsplit_x]
    have c1 : α₀ + α₁ * (1 - lam) + α₂ * γ i = b i := by
      apply mul_right_cancel₀ hlam0
      calc (α₀ + α₁ * (1 - lam) + α₂ * γ i) * lam
        _ = α₀ * lam + α₁ * lam * (1 - lam) + α₂ * γ i * lam := by ring
        _ = (γ i * (r i - r k) * lam - γ j * (r j - r k) * (1 - lam)) +
              γ j * (r j - r k) * (1 - lam) + r k * γ i * lam := by
            dsimp [α₀, α₁, α₂]; rw [div_mul_cancel₀ _ hlam0, div_mul_cancel₀ _ hlam0]
        _ = (r i * γ i) * lam := by ring
        _ = b i * lam := by rw [hr_i]
    have c2 : α₁ * lam + α₂ * γ j = b j := by
      calc α₁ * lam + α₂ * γ j
        _ = γ j * (r j - r k) + r k * γ j := by
            dsimp [α₁, α₂]; rw [div_mul_cancel₀ _ hlam0]
        _ = r j * γ j := by ring
        _ = b j := hr_j
    rw [← c1, ← c2, ← hr_k]; module
  exact hpt ▸ triBary_sum_smul (Δ.psTriangle (t, p)) hsum

private lemma mem_psTriangle_closedSimplex_iff (t : ι) (p : SubTriIdx)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (F t).closedSimplex) :
    x ∈ (Δ.psTriangle (t, p)).closedSimplex ↔
      let i := p.1.1; let j := p.1.2; let k := otherIdx p
      let r : Fin 3 → ℝ := fun m ↦ triBary (F t) x m / Δ.triSplitBary t m
      r k ≤ r j ∧
        Δ.triSplitBary t j * (r j - r k) *
          (1 - Δ.edgeSplitRatio ((F t).points i) ((F t).points j)) ≤
          Δ.triSplitBary t i * (r i - r k) *
            Δ.edgeSplitRatio ((F t).points i) ((F t).points j) := by
  dsimp only
  set i := p.1.1; set j := p.1.2; set k := otherIdx p
  set r : Fin 3 → ℝ := fun m ↦ triBary (F t) x m / Δ.triSplitBary t m
  have hlam : 0 < Δ.edgeSplitRatio ((F t).points i) ((F t).points j) := Δ.edgeSplitRatio_pos
    ((SimplexSpline.mem_triEdges_iff F).mpr ⟨t, SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p.2⟩)
  have h2 : 0 ≤ r k :=
    div_nonneg ((mem_closedSimplex_iff_triBary (F t)).mp hx k) (Δ.triSplitBary_pos t k).le
  rw [mem_closedSimplex_iff_triBary, triBary_psTriangle_formula Δ t p x]
  refine ⟨fun h ↦ ?_, fun ⟨hrjk, hbal⟩ m ↦ ?_⟩
  · have h1 : 0 ≤ Δ.triSplitBary t j * (r j - r k) /
        Δ.edgeSplitRatio ((F t).points i) ((F t).points j) := h 1
    have h0 : 0 ≤ (Δ.triSplitBary t i * (r i - r k) *
          Δ.edgeSplitRatio ((F t).points i) ((F t).points j) -
        Δ.triSplitBary t j * (r j - r k) *
          (1 - Δ.edgeSplitRatio ((F t).points i) ((F t).points j))) /
        Δ.edgeSplitRatio ((F t).points i) ((F t).points j) := h 0
    rw [le_div_iff₀ hlam, zero_mul] at h1 h0
    have hrjk : 0 ≤ r j - r k := nonneg_of_mul_nonneg_right h1 (Δ.triSplitBary_pos t j)
    exact ⟨by linarith, by linarith⟩
  · fin_cases m
    · exact div_nonneg (sub_nonneg.mpr hbal) hlam.le
    · exact div_nonneg (mul_nonneg (Δ.triSplitBary_pos t j).le (sub_nonneg.mpr hrjk)) hlam.le
    · exact h2

/-- Local covering: the 6 subtriangles `Δ.psTriangle (t, p)` cover `(F t).closedSimplex`. -/
theorem iUnion_psTriangle_closedSimplex (t : ι) :
    (⋃ p : SubTriIdx, (Δ.psTriangle (t, p)).closedSimplex) = (F t).closedSimplex := by
  refine Subset.antisymm (Set.iUnion_subset fun p ↦ Δ.psTriangle_closedSimplex_subset t p)
    fun x hx ↦ ?_
  let r : Fin 3 → ℝ := fun m ↦ triBary (F t) x m / Δ.triSplitBary t m
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  have hk' : ∀ m : Fin 3, r k ≤ r m := fun m ↦ hk m (Finset.mem_univ m)
  let i : Fin 3 := k + 1; let j : Fin 3 := k + 2
  have hne : i ≠ j := by fin_cases k <;> decide
  have hik : i ≠ k := by fin_cases k <;> decide
  have hjk : j ≠ k := by fin_cases k <;> decide
  have hsym := Δ.edgeSplitRatio_symm ((F t).independent.injective.ne hne)
  set A := Δ.triSplitBary t i * (r i - r k) * Δ.edgeSplitRatio ((F t).points i) ((F t).points j)
  set B := Δ.triSplitBary t j * (r j - r k) *
    (1 - Δ.edgeSplitRatio ((F t).points i) ((F t).points j))
  rcases le_total B A with hBA | hAB
  · let p : SubTriIdx := ⟨(i, j), hne⟩
    refine Set.mem_iUnion.mpr ⟨p, ?_⟩
    rw [mem_psTriangle_closedSimplex_iff Δ t p hx, (otherIdx_eq_iff p).mpr ⟨hik.symm, hjk.symm⟩]
    exact ⟨hk' j, hBA⟩
  · let p : SubTriIdx := ⟨(j, i), hne.symm⟩
    refine Set.mem_iUnion.mpr ⟨p, ?_⟩
    rw [mem_psTriangle_closedSimplex_iff Δ t p hx, (otherIdx_eq_iff p).mpr ⟨hjk.symm, hik.symm⟩]
    dsimp only [p]; rw [hsym, show 1 - (1 - Δ.edgeSplitRatio ((F t).points i) ((F t).points j)) =
      Δ.edgeSplitRatio ((F t).points i) ((F t).points j) by ring]
    exact ⟨hk' i, hAB⟩

/-- Local conformality: `fun p : SubTriIdx ↦ Δ.psTriangle (t, p)` is a conformal triangulation. -/
theorem isConformalTriangulation_psTriangle_local (t : ι) :
    SimplexSpline.IsConformalTriangulation (fun p : SubTriIdx ↦ Δ.psTriangle (t, p)) := by
  intro p₁ p₂ hne
  by_cases hswap : p₂.1.1 = p₁.1.2 ∧ p₂.1.2 = p₁.1.1
  · right; right
    let m := Δ.edgeSplit s((F t).points p₁.1.1, (F t).points p₁.1.2); let c := Δ.triSplit t
    have hm1 : s(m, c) ∈ SimplexSpline.triEdgeSet (Δ.psTriangle (t, p₁)) := by
      rw [SimplexSpline.mem_triEdgeSet_iff]; right; left; rfl
    have hm2 : s(m, c) ∈ SimplexSpline.triEdgeSet (Δ.psTriangle (t, p₂)) := by
      rw [SimplexSpline.mem_triEdgeSet_iff]; right; left
      simp [psTriangle_points, hswap.1, hswap.2, Sym2.eq_swap, m, c]
    refine ⟨m, c, hm1, hm2, Subset.antisymm (fun x ⟨hx1, hx2⟩ ↦ ?_)
      (Set.subset_inter (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet _ hm1).2.2.2
        (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet _ hm2).2.2.2)⟩
    have hxT := Δ.psTriangle_closedSimplex_subset t p₁ hx1
    have h1 := (mem_psTriangle_closedSimplex_iff Δ t p₁ hxT).mp hx1
    have h2 := (mem_psTriangle_closedSimplex_iff Δ t p₂ hxT).mp hx2
    have hother : otherIdx p₂ = otherIdx p₁ := by
      have hp2 : p₂ = ⟨(p₁.1.2, p₁.1.1), p₁.2.symm⟩ := by ext1; exact Prod.ext hswap.1 hswap.2
      rw [hp2, otherIdx_swap]
    have hbal : Δ.triSplitBary t p₁.1.2 * (triBary (F t) x p₁.1.2 / Δ.triSplitBary t p₁.1.2 -
          triBary (F t) x (otherIdx p₁) / Δ.triSplitBary t (otherIdx p₁)) *
          (1 - Δ.edgeSplitRatio ((F t).points p₁.1.1) ((F t).points p₁.1.2)) =
        Δ.triSplitBary t p₁.1.1 * (triBary (F t) x p₁.1.1 / Δ.triSplitBary t p₁.1.1 -
          triBary (F t) x (otherIdx p₁) / Δ.triSplitBary t (otherIdx p₁)) *
          Δ.edgeSplitRatio ((F t).points p₁.1.1) ((F t).points p₁.1.2) := by
      have h2' := h2.2
      rw [hother, hswap.1, hswap.2, Δ.edgeSplitRatio_symm ((F t).independent.injective.ne p₁.2),
        show 1 - (1 - Δ.edgeSplitRatio ((F t).points p₁.1.1) ((F t).points p₁.1.2)) =
          Δ.edgeSplitRatio ((F t).points p₁.1.1) ((F t).points p₁.1.2) by ring] at h2'
      exact le_antisymm h1.2 h2'
    have ha0 : triBary (Δ.psTriangle (t, p₁)) x 0 = 0 := by
      rw [triBary_psTriangle_formula Δ t p₁ x]; simp [hbal]
    have hx1' := (mem_closedSimplex_iff_triBary (Δ.psTriangle (t, p₁))).mp hx1
    have hsum1 := sum_triBary (Δ.psTriangle (t, p₁)) x
    have hsm1 := sum_triBary_smul (Δ.psTriangle (t, p₁)) x
    rw [Fin.sum_univ_three, ha0, zero_add] at hsum1
    rw [Fin.sum_univ_three, ha0, zero_smul, zero_add] at hsm1
    exact ⟨_, _, hx1' 1, hx1' 2, hsum1, hsm1⟩
  · by_cases hsame : p₂.1.1 = p₁.1.1
    · right; right
      let v := (F t).points p₁.1.1; let c := Δ.triSplit t
      have hv1 : s(v, c) ∈ SimplexSpline.triEdgeSet (Δ.psTriangle (t, p₁)) := by
        rw [SimplexSpline.mem_triEdgeSet_iff]; right; right; simp [Sym2.eq_swap, v, c]
      have hv2 : s(v, c) ∈ SimplexSpline.triEdgeSet (Δ.psTriangle (t, p₂)) := by
        rw [SimplexSpline.mem_triEdgeSet_iff]; right; right
        simp [psTriangle_points, hsame, Sym2.eq_swap, v, c]
      refine ⟨v, c, hv1, hv2, Subset.antisymm (fun x ⟨hx1, hx2⟩ ↦ ?_)
        (Set.subset_inter (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet _ hv1).2.2.2
          (SimplexSpline.segment_subset_closedSimplex_of_mem_triEdgeSet _ hv2).2.2.2)⟩
      have hxT := Δ.psTriangle_closedSimplex_subset t p₁ hx1
      have h1 := (mem_psTriangle_closedSimplex_iff Δ t p₁ hxT).mp hx1
      have h2 := (mem_psTriangle_closedSimplex_iff Δ t p₂ hxT).mp hx2
      have h2ne : p₂.1.2 ≠ p₁.1.2 := fun h ↦ hne (Subtype.ext (Prod.ext hsame.symm h.symm))
      have ho1 := ((otherIdx_eq_iff p₁).mpr ⟨hsame ▸ p₂.2.symm, h2ne⟩).symm
      have ho2 := ((otherIdx_eq_iff p₂).mpr ⟨hsame.symm ▸ p₁.2.symm, h2ne.symm⟩).symm
      have h2_1 : triBary (F t) x (otherIdx p₂) / Δ.triSplitBary t (otherIdx p₂) ≤
          triBary (F t) x p₂.1.2 / Δ.triSplitBary t p₂.1.2 := h2.1
      have h1_1 : triBary (F t) x (otherIdx p₁) / Δ.triSplitBary t (otherIdx p₁) ≤
          triBary (F t) x p₁.1.2 / Δ.triSplitBary t p₁.1.2 := h1.1
      have hreq : triBary (F t) x p₁.1.2 / Δ.triSplitBary t p₁.1.2 =
          triBary (F t) x (otherIdx p₁) / Δ.triSplitBary t (otherIdx p₁) :=
        le_antisymm (by rw [← ho1]; rwa [← ho2] at h2_1) h1_1
      have ha1 : triBary (Δ.psTriangle (t, p₁)) x 1 = 0 := by
        rw [triBary_psTriangle_formula Δ t p₁ x]; simp [hreq]
      have hx1' := (mem_closedSimplex_iff_triBary (Δ.psTriangle (t, p₁))).mp hx1
      have hsum1 := sum_triBary (Δ.psTriangle (t, p₁)) x
      have hsm1 := sum_triBary_smul (Δ.psTriangle (t, p₁)) x
      rw [Fin.sum_univ_three, ha1, add_zero] at hsum1
      rw [Fin.sum_univ_three, ha1, zero_smul, add_zero] at hsm1
      exact ⟨_, _, hx1' 0, hx1' 2, hsum1, hsm1⟩
    · right; left
      let c := Δ.triSplit t
      refine ⟨c, SimplexSpline.point_mem_triVertexSet _ 2,
        SimplexSpline.point_mem_triVertexSet _ 2, Subset.antisymm (fun x ⟨hx1, hx2⟩ ↦ ?_)
          (Set.singleton_subset_iff.mpr ⟨(Δ.psTriangle (t, p₁)).point_mem_closedSimplex 2,
            (Δ.psTriangle (t, p₂)).point_mem_closedSimplex 2⟩)⟩
      have hxT := Δ.psTriangle_closedSimplex_subset t p₁ hx1
      have h1 := (mem_psTriangle_closedSimplex_iff Δ t p₁ hxT).mp hx1
      have h2 := (mem_psTriangle_closedSimplex_iff Δ t p₂ hxT).mp hx2
      let r : Fin 3 → ℝ := fun m ↦ triBary (F t) x m / Δ.triSplitBary t m
      have hr_le : ∀ {p : SubTriIdx}, x ∈ (Δ.psTriangle (t, p)).closedSimplex →
          r (otherIdx p) ≤ r p.1.1 := fun {p} hxp ↦ by
        have hp := (mem_psTriangle_closedSimplex_iff Δ t p hxT).mp hxp
        have he : s((F t).points p.1.1, (F t).points p.1.2) ∈ SimplexSpline.triEdges F :=
          (SimplexSpline.mem_triEdges_iff F).mpr
            ⟨t, SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p.2⟩
        have hnonneg := mul_nonneg (mul_nonneg (Δ.triSplitBary_pos t p.1.2).le
          (sub_nonneg.mpr hp.1)) (sub_nonneg.mpr (Δ.edgeSplitRatio_lt_one he).le)
        have hmul := nonneg_of_mul_nonneg_left (hnonneg.trans hp.2) (Δ.edgeSplitRatio_pos he)
        linarith [nonneg_of_mul_nonneg_right hmul (Δ.triSplitBary_pos t p.1.1)]
      have force_c : ∀ {p : SubTriIdx}, x ∈ (Δ.psTriangle (t, p)).closedSimplex →
          r (otherIdx p) = r p.1.1 → x = c := fun {p} hxp heq ↦ by
        have hpos1 : 0 < 1 - Δ.edgeSplitRatio ((F t).points p.1.1) ((F t).points p.1.2) :=
          sub_pos.mpr (Δ.edgeSplitRatio_lt_one ((SimplexSpline.mem_triEdges_iff F).mpr
            ⟨t, SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p.2⟩))
        have hxp' := (mem_psTriangle_closedSimplex_iff Δ t p hxT).mp hxp; dsimp only at hxp'
        have hnonneg := mul_nonneg (mul_nonneg (Δ.triSplitBary_pos t p.1.2).le
          (sub_nonneg.mpr hxp'.1)) hpos1.le
        have h0 : Δ.triSplitBary t p.1.2 * (r p.1.2 - r (otherIdx p)) *
            (1 - Δ.edgeSplitRatio ((F t).points p.1.1) ((F t).points p.1.2)) = 0 := by
          have := hxp'.2
          change _ ≤ Δ.triSplitBary t p.1.1 * (r p.1.1 - r (otherIdx p)) *
            Δ.edgeSplitRatio ((F t).points p.1.1) ((F t).points p.1.2) at this
          rw [heq, sub_self, mul_zero, zero_mul] at this; exact le_antisymm this hnonneg
        have hr2 : r p.1.2 - r (otherIdx p) = 0 := (mul_eq_zero.mp
          ((mul_eq_zero.mp h0).resolve_right hpos1.ne')).resolve_left
            (Δ.triSplitBary_pos t p.1.2).ne'
        have ha0 : triBary (Δ.psTriangle (t, p)) x 0 = 0 := by
          rw [triBary_psTriangle_formula Δ t p x]; simp [r, heq, sub_eq_zero.mp hr2]
        have ha1 : triBary (Δ.psTriangle (t, p)) x 1 = 0 := by
          rw [triBary_psTriangle_formula Δ t p x]; simp [r, hr2]
        have hsum := sum_triBary (Δ.psTriangle (t, p)) x
        have hsm := sum_triBary_smul (Δ.psTriangle (t, p)) x
        rw [Fin.sum_univ_three, ha0, ha1, zero_add, zero_add] at hsum
        rw [Fin.sum_univ_three, ha0, ha1, zero_smul, zero_smul, zero_add, zero_add, hsum,
          one_smul] at hsm
        exact hsm.symm
      rcases p₁ with ⟨⟨i₁, j₁⟩, hij₁⟩; rcases p₂ with ⟨⟨i₂, j₂⟩, hij₂⟩; dsimp only at hsame hswap
      have aux : ∀ a b c d : Fin 3, a ≠ b → c ≠ d → c ≠ a → ¬(c = b ∧ d = a) →
          b = d ∨ (a = d ∧ b = -(c + d)) ∨ (c = b ∧ d = -(a + b)) := fun a b c d ↦ by
        fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide
      have hcases := aux i₁ j₁ i₂ j₂ hij₁ hij₂ hsame hswap
      rcases hcases with rfl | ⟨hi12, hj1⟩ | ⟨hi21, hj2⟩
      · have ho1 : otherIdx ⟨(i₁, j₁), hij₁⟩ = i₂ := (otherIdx_eq_iff _).mpr ⟨hsame, hij₂⟩
        have ho2 : otherIdx ⟨(i₂, j₁), hij₂⟩ = i₁ := (otherIdx_eq_iff _).mpr ⟨Ne.symm hsame, hij₁⟩
        exact force_c hx1 (by rw [ho1]; exact le_antisymm (ho1 ▸ hr_le hx1) (ho2 ▸ hr_le hx2))
      · have hj1' : j₁ = otherIdx ⟨(i₂, j₂), hij₂⟩ := hj1
        have ho1 : otherIdx ⟨(i₁, j₁), hij₁⟩ = i₂ := (otherIdx_eq_iff _).mpr
          ⟨hsame, hj1'.symm ▸ (otherIdx_ne_fst ⟨(i₂, j₂), hij₂⟩).symm⟩
        exact force_c hx2 (le_antisymm (hr_le hx2) (by
          have h1' : r (otherIdx ⟨(i₁, j₁), hij₁⟩) ≤ r j₁ := h1.1
          rw [ho1, hj1'] at h1'; exact h1'))
      · have hj2' : j₂ = otherIdx ⟨(i₁, j₁), hij₁⟩ := hj2
        have ho2 : otherIdx ⟨(i₂, j₂), hij₂⟩ = i₁ := (otherIdx_eq_iff _).mpr
          ⟨Ne.symm hsame, hj2'.symm ▸ (otherIdx_ne_fst ⟨(i₁, j₁), hij₁⟩).symm⟩
        exact force_c hx1 (le_antisymm (hr_le hx1) (by
          have h2' : r (otherIdx ⟨(i₂, j₂), hij₂⟩) ≤ r j₂ := h2.1
          rw [ho2, hj2'] at h2'; exact h2'))

private lemma mem_triEdges_psTriangle_subset_segment_iff (t : ι) {u v : EuclideanSpace ℝ (Fin 2)}
    (huv : s(u, v) ∈ SimplexSpline.triEdgeSet (F t)) {a b : EuclideanSpace ℝ (Fin 2)}
    (hseg : segment ℝ a b ⊆ segment ℝ u v) :
    s(a, b) ∈ SimplexSpline.triEdges (fun p : SubTriIdx ↦ Δ.psTriangle (t, p)) ↔
      s(a, b) = s(u, Δ.edgeSplit s(u, v)) ∨ s(a, b) = s(v, Δ.edgeSplit s(u, v)) := by
  constructor
  · intro he
    obtain ⟨p, hp⟩ := (SimplexSpline.mem_triEdges_iff _).mp he
    have ha_seg : a ∈ segment ℝ u v := hseg (left_mem_segment ℝ a b)
    have hb_seg : b ∈ segment ℝ u v := hseg (right_mem_segment ℝ a b)
    have hc_not : Δ.triSplit t ∉ segment ℝ u v := fun hc ↦ Set.disjoint_left.mp
      (SimplexSpline.disjoint_openSimplex_segment_of_mem_triEdgeSet (F t) huv)
      (Δ.triSplit_mem_openSimplex t) hc
    rw [SimplexSpline.mem_triEdgeSet_iff] at hp
    rcases hp with h0 | h1 | h2
    · let vi := (F t).points p.1.1; let vj := (F t).points p.1.2
      have hm_seg : Δ.edgeSplit s(vi, vj) ∈ segment ℝ u v := by
        rcases (Sym2.eq_iff.mp h0) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hb_seg, ha_seg]
      have hedge_eq := eq_triEdgeSet_of_openSegment_mem_segment (F t)
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p.2) huv
        (Δ.edgeSplit_mem_openSegment_of_triEdgeSet
          (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p.2)) hm_seg
      rcases (Sym2.eq_iff.mp hedge_eq) with ⟨hvi, hvj⟩ | ⟨hvi, hvj⟩
      · left; simpa [vi, vj, hvi, hvj] using h0
      · right; simpa [vi, vj, hvi, hvj, Sym2.eq_swap] using h0
    · exfalso; apply hc_not; simp only [psTriangle_points, Matrix.cons_val_two, Sym2.eq_iff] at h1
      rcases h1 with ⟨_, rfl⟩ | ⟨rfl, _⟩; exacts [hb_seg, ha_seg]
    · exfalso; apply hc_not; simp only [psTriangle_points, Matrix.cons_val_two, Sym2.eq_iff] at h2
      rcases h2 with ⟨rfl, _⟩ | ⟨_, rfl⟩; exacts [ha_seg, hb_seg]
  · rintro (heq | heq)
    · obtain ⟨p, ⟨hp1, hp2⟩, _⟩ := existsUnique_subTriIdx_eq t huv
      refine (SimplexSpline.mem_triEdges_iff _).mpr ⟨p, ?_⟩
      rw [SimplexSpline.mem_triEdgeSet_iff]; left; simpa [psTriangle_points, hp1, hp2] using heq
    · obtain ⟨p, ⟨hp1, hp2⟩, _⟩ :=
        existsUnique_subTriIdx_eq t (Sym2.eq_swap (a := u) (b := v) ▸ huv)
      refine (SimplexSpline.mem_triEdges_iff _).mpr ⟨p, ?_⟩
      rw [SimplexSpline.mem_triEdgeSet_iff]; left
      simpa [psTriangle_points, hp1, hp2, Sym2.eq_swap] using heq

/-- Global conformality: the Powell--Sabin 6-split `Δ.psTriangle` is a conformal triangulation. -/
theorem isConformalTriangulation_psTriangle :
    SimplexSpline.IsConformalTriangulation Δ.psTriangle := by
  refine SimplexSpline.refine_isConformalTriangulation Δ.conformal
    (fun t ↦ Δ.isConformalTriangulation_psTriangle_local t)
    (fun t p ↦ Δ.psTriangle_closedSimplex_subset t p) fun t₁ t₂ _ u v h₁ h₂ a b hseg ↦ ?_
  rw [mem_triEdges_psTriangle_subset_segment_iff Δ t₁ h₁ hseg,
    mem_triEdges_psTriangle_subset_segment_iff Δ t₂ h₂ hseg]

/-- Domain preservation: the Powell--Sabin refinement covers the exact same domain as `F`. -/
theorem triDomain_psTriangle : SimplexSpline.triDomain Δ.psTriangle = SimplexSpline.triDomain F :=
  SimplexSpline.triDomain_refine fun t ↦ Δ.iUnion_psTriangle_closedSimplex t

/-- Subtriangle intersection across `[v_{ij}, v_{ijk}]`. -/
theorem subTriangle_closedSimplex_inter_swap (t : ι) {vi vj : EuclideanSpace ℝ (Fin 2)}
    (h : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t))
    (h' : s(vj, vi) ∈ SimplexSpline.triEdgeSet (F t)) :
    (Δ.subTriangle t vi vj h).closedSimplex ∩ (Δ.subTriangle t vj vi h').closedSimplex =
      segment ℝ (Δ.edgeSplit s(vi, vj)) (Δ.triSplit t) := by
  obtain ⟨p, ⟨hp1, hp2⟩, _⟩ := existsUnique_subTriIdx_eq t h
  let p' : SubTriIdx := ⟨(p.1.2, p.1.1), p.2.symm⟩
  rw [Δ.subTriangle_eq_psTriangle t h hp1 hp2, Δ.subTriangle_eq_psTriangle t h' (p := p') hp2 hp1]
  refine closedSimplex_inter_eq_segment_of_mem_triEdgeSet
    (Δ.isConformalTriangulation_psTriangle_local t)
    (fun heq ↦ p.2 (congrArg (fun q : SubTriIdx ↦ q.1.1) heq)) ?_ ?_
  · rw [SimplexSpline.mem_triEdgeSet_iff]; right; left; simp [hp1, hp2]
  · rw [SimplexSpline.mem_triEdgeSet_iff]; right; left; simp [p', hp1, hp2, Sym2.eq_swap]

/-- Subtriangle intersection across `[v_i, v_{ijk}]`. -/
theorem subTriangle_closedSimplex_inter_adjacent (t : ι) {vi vj vk : EuclideanSpace ℝ (Fin 2)}
    (hV : SimplexSpline.triVertexSet (F t) = {vi, vj, vk})
    (hij : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t))
    (hik : s(vi, vk) ∈ SimplexSpline.triEdgeSet (F t)) :
    (Δ.subTriangle t vi vj hij).closedSimplex ∩ (Δ.subTriangle t vi vk hik).closedSimplex =
      segment ℝ vi (Δ.triSplit t) := by
  obtain ⟨i, j, k, hne1, hne2, hne3, hi, hj, hk⟩ := exists_perm_of_triVertexSet_eq (F t) hV
  let p₁ : SubTriIdx := ⟨(i, j), hne1⟩; let p₂ : SubTriIdx := ⟨(i, k), hne2⟩
  rw [Δ.subTriangle_eq_psTriangle t hij (p := p₁) hi hj,
    Δ.subTriangle_eq_psTriangle t hik (p := p₂) hi hk]
  refine closedSimplex_inter_eq_segment_of_mem_triEdgeSet
    (Δ.isConformalTriangulation_psTriangle_local t)
    (fun heq ↦ hne3 (congrArg (fun q : SubTriIdx ↦ q.1.2) heq)) ?_ ?_
  · rw [SimplexSpline.mem_triEdgeSet_iff]; right; right; simp [p₁, hi, Sym2.eq_swap]
  · rw [SimplexSpline.mem_triEdgeSet_iff]; right; right; simp [p₂, hi, Sym2.eq_swap]

/-- Subtriangle intersection across macro-edge `[v_i, v_j]` between distinct triangles `t ≠ t'`. -/
theorem subTriangle_closedSimplex_inter_other {t t' : ι} (hne : t ≠ t')
    {vi vj : EuclideanSpace ℝ (Fin 2)}
    (h : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t))
    (h' : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t')) :
    (Δ.subTriangle t vi vj h).closedSimplex ∩ (Δ.subTriangle t' vi vj h').closedSimplex =
      segment ℝ vi (Δ.edgeSplit s(vi, vj)) := by
  obtain ⟨p, ⟨hp1, hp2⟩, _⟩ := existsUnique_subTriIdx_eq t h
  obtain ⟨p', ⟨hp1', hp2'⟩, _⟩ := existsUnique_subTriIdx_eq t' h'
  rw [Δ.subTriangle_eq_psTriangle t h hp1 hp2, Δ.subTriangle_eq_psTriangle t' h' hp1' hp2']
  refine closedSimplex_inter_eq_segment_of_mem_triEdgeSet
    Δ.isConformalTriangulation_psTriangle (fun h0 ↦ hne (congrArg Prod.fst h0)) ?_ ?_
  · rw [SimplexSpline.mem_triEdgeSet_iff]; left; simp [hp1, hp2]
  · rw [SimplexSpline.mem_triEdgeSet_iff]; left; simp [hp1', hp2']

/-- Non-collinearity of `[v_i, v_{ij}, v_{ijk}]`: `v_i ∉ line[ℝ, v_{ij}, v_{ijk}]`. -/
theorem vertex_notMem_affineSpan_edgeSplit_triSplit (t : ι)
    {vi vj : EuclideanSpace ℝ (Fin 2)} (h : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t)) :
    vi ∉ affineSpan ℝ ({Δ.edgeSplit s(vi, vj), Δ.triSplit t} :
      Set (EuclideanSpace ℝ (Fin 2))) := by
  have h0 := (Δ.subTriangle t vi vj h).independent.notMem_affineSpan_sdiff (0 : Fin 3) Set.univ
  have hset : (Δ.subTriangle t vi vj h).points '' (Set.univ \ {(0 : Fin 3)} : Set (Fin 3)) =
      ({Δ.edgeSplit s(vi, vj), Δ.triSplit t} : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext z; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
      true_and, Set.mem_insert_iff, subTriangle_points]
    exact ⟨fun ⟨m, hm, hzm⟩ ↦ by fin_cases m <;> simp_all,
      by rintro (rfl | rfl); exacts [⟨1, by decide, rfl⟩, ⟨2, by decide, rfl⟩]⟩
  exact hset ▸ h0

/-- Non-collinearity of `[v_j, v_{ij}, v_{ijk}]`: `v_j ∉ line[ℝ, v_{ij}, v_{ijk}]`. -/
theorem snd_vertex_notMem_affineSpan_edgeSplit_triSplit (t : ι)
    {vi vj : EuclideanSpace ℝ (Fin 2)} (h : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t)) :
    vj ∉ affineSpan ℝ ({Δ.edgeSplit s(vi, vj), Δ.triSplit t} :
      Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [Sym2.eq_swap]; exact Δ.vertex_notMem_affineSpan_edgeSplit_triSplit t (Sym2.eq_swap ▸ h)

/-- Non-collinearity across interior ray `[v_i, v_{ijk}]`: `vj ∉ line[ℝ, vi, v_{ijk}]`. -/
theorem other_vertex_notMem_affineSpan_vertex_triSplit (t : ι)
    {vi vj vk : EuclideanSpace ℝ (Fin 2)}
    (hV : SimplexSpline.triVertexSet (F t) = {vi, vj, vk}) :
    vj ∉ affineSpan ℝ ({vi, Δ.triSplit t} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hm
  obtain ⟨i, j, k, hij, hik, hjk, hi, hj, _⟩ := exists_perm_of_triVertexSet_eq (F t) hV
  let ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
    { toFun := fun x ↦ Δ.triSplitBary t k * triBary (F t) x j -
        Δ.triSplitBary t j * triBary (F t) x k
      linear := Δ.triSplitBary t k • (triBaryMap (F t) j).linear -
        Δ.triSplitBary t j • (triBaryMap (F t) k).linear
      map_vadd' := fun x v ↦ by
        have hjv := (triBaryMap (F t) j).map_vadd x v
        have hkv := (triBaryMap (F t) k).map_vadd x v
        simp only [triBaryMap_apply, vadd_eq_add] at hjv hkv
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, vadd_eq_add, hjv, hkv]
        ring }
  have hvi : ℓ vi = 0 := by
    change Δ.triSplitBary t k * triBary (F t) vi j - Δ.triSplitBary t j * triBary (F t) vi k = 0
    rw [← hi, triBary_points, triBary_points]; simp [hij, hik]
  have htri : ℓ (Δ.triSplit t) = 0 := by
    change Δ.triSplitBary t k * triBary (F t) (Δ.triSplit t) j -
      Δ.triSplitBary t j * triBary (F t) (Δ.triSplit t) k = 0
    dsimp [triSplitBary_def]; ring
  have hpre : affineSpan ℝ ({vi, Δ.triSplit t} : Set (EuclideanSpace ℝ (Fin 2))) ≤
      (AffineSubspace.mk' (0 : ℝ) ⊥).comap ℓ := by
    rw [affineSpan_le]; rintro y (rfl | rfl) <;>
      simpa [SetLike.mem_coe, AffineSubspace.mem_comap] using by first | exact hvi | exact htri
  have h0 : ℓ vj = 0 := by simpa [AffineSubspace.mem_comap] using hpre hm
  dsimp [ℓ] at h0
  rw [← hj, triBary_points, triBary_points] at h0
  simp only [↓reduceIte, hjk, mul_one, mul_zero, sub_zero] at h0
  exact (Δ.triSplitBary_pos t k).ne' h0


end RefinementAPI

end PowellSabinRefinement

end Papers.arxiv_2411_05170
