module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evie Nielen, Oliver Tse, Karen Veroy,
   "Polytope Division Method: A Scalable Sampling Method for Problems with High-dimensional
   Parameters", arXiv:2410.17938, https://arxiv.org/abs/2410.17938. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.FacetLinking
public import PaperLib.Analysis.PolyhedralBanach.Hyperrectangle

import PaperLib.Geometry.Convex.Polytope.SimplexCriteria
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Boundary Polytopes, Iterated-Subfacet Facet Decompositions, and Facet-Linking Closure

This module formalizes the geometric theory of $P$-boundary polytopes ($\mathbb{B}_P$), supporting
inner-product face characterizations, facet decompositions for simplices, pyramids, $P$-boundary
polytopes, and Euclidean hyperrectangles, linear $2d$ facet-count bounds, and facet-linking closure
into simplices and $P$-boundary polytopes.

## Main declarations

- **Inner-product faces, vertices, and simplices**:
  `Convex.isFace_iff_exists_inner_eq_and_le`, `Convex.isFace_iff_convex_and_exists_inner_eq_and_le`,
  `Convex.IsPolytope.affineDim_add_one_le_ncard_extremePoints`,
  `Convex.IsPolytope.exists_finset_card_ge_finrank_add_one`,
  `Convex.IsPolytope.{isKFace_zero_iff,isSimplex_iff_ncard_extremePoints_eq_finrank_add_one}`.
- **$P$-boundary polytopes ($\mathbb{B}_P$) and codimension-$d$ simplex boundary case**:
  `Convex.subset_of_mem_iteratedSubfacets`, `Convex.IsBoundaryPolytope`,
  `Convex.isBoundaryPolytope_{def,iff}`, `Convex.boundaryPolytopes`, `Convex.boundaryPolytopes_def`,
  `Convex.mem_boundaryPolytopes_iff`,
  `Convex.IsBoundaryPolytope.{isPolytope,nonempty,affineDim_eq,two_le_finrank,nonempty_interior}`,
  `Convex.IsBoundaryPolytope.subset`, `Convex.isBoundaryPolytope_of_finrank_le_one`,
  `Convex.boundaryPolytopes_eq_empty_of_finrank_le_one`,
  `Convex.isSimplex_of_mem_iteratedSubfacets_finrank`.
- **Simplex, pyramid, $P$-boundary polytope, and hyperrectangle facet formulas**:
  `Convex.facets_euclideanSimplex`, `Convex.facets_convexHull_affineIndependent_euclidean`,
  `Convex.IsSimplex.{facets_eq_sdiff_singleton,ncard_facets_euclidean}`,
  `Convex.facets_conv_point_facet_of_two_le`, `Convex.facets_conv_point_facet_of_finrank_eq_one`,
  `Convex.counterexample_facets_conv_point_facet_dim_one`,
  `Convex.exists_counterexample_facets_conv_point_facet_dim_one`,
  `Convex.facets_boundaryPolytope`, `Convex.IsBoundaryPolytope.exists_facets_eq_and_ncard_le`,
  `Convex.facets_euclideanBox_eq`, `Convex.ncard_facets_euclideanBox`,
  `Convex.ncard_facets_of_mem_iteratedSubfacets_euclideanBox`,
  `Convex.ncard_facets_le_of_mem_boundaryPolytopes_euclideanBox`,
  `Convex.ncard_facets_le_two_mul_of_isSimplex_or_mem_boundaryPolytopes`.
- **Facet-linking closure and dimension dichotomy ($d \le 2$ vs $d \ge 3$)**:
  `Convex.facetLinking_subset_boundaryPolytopes`,
  `Convex.isSimplex_of_mem_facetLinking_of_finrank_{eq_one,eq_two,le_two}`,
  `Convex.isSimplex_of_mem_facetLinking_euclideanBox_{fin_two,of_le_two}`,
  `Convex.ncard_extremePoints_of_mem_{facets,facetLinking}_euclideanBox`,
  `Convex.isBoundaryPolytope_and_not_isSimplex_of_mem_facetLinking_{euclideanBox,fin_three}`,
  `Convex.not_isBoundaryPolytope_euclideanBox_self`,
  `Convex.exists_isBoundaryPolytope_and_not_isBoundaryPolytope_fin_three`,
  `Convex.IsBoundaryPolytope.isSimplex_or_isBoundaryPolytope_of_mem_facetLinking`,
  `Convex.IsBoundaryPolytope.isSimplex_or_isBoundaryPolytope_of_mem_facetLinking_barycenter`,
  `Convex.isSimplex_or_isBoundaryPolytope_of_mem_facetLinking`,
  `Convex.isSimplex_or_isBoundaryPolytope_of_mem_facetLinking_vertexBarycenter`.

## Source correspondence

Read against `PolytopeDivisionMethod.tex` and
`Proofs.tex`:

- `PolytopeDivisionMethod.tex` (`\label{def: polytope}` and surrounding Section 3 definitions):
  `Convex.isFace_iff_exists_inner_eq_and_le`, `Convex.isFace_iff_convex_and_exists_inner_eq_and_le`,
  `Convex.IsPolytope.exists_finset_card_ge_finrank_add_one`, `Convex.IsPolytope.isKFace_zero_iff`,
  `Convex.IsPolytope.isSimplex_iff_ncard_extremePoints_eq_finrank_add_one`,
  `Convex.IsBoundaryPolytope`, `Convex.boundaryPolytopes`,
  `Convex.isSimplex_of_mem_iteratedSubfacets_finrank`.
- `PolytopeDivisionMethod.tex` (`\label{issue: shapes}`,
  `\label{thm: main theorem polytope division}` cell-step ingredients):
  `Convex.facetLinking_subset_boundaryPolytopes`,
  `Convex.isSimplex_of_mem_facetLinking_euclideanBox_fin_two`,
  `Convex.isBoundaryPolytope_and_not_isSimplex_of_mem_facetLinking_fin_three`,
  `Convex.IsBoundaryPolytope.isSimplex_or_isBoundaryPolytope_of_mem_facetLinking`.
- `PolytopeDivisionMethod.tex`:
  `Convex.facets_euclideanSimplex`, `Convex.facets_convexHull_affineIndependent_euclidean`,
  `Convex.IsSimplex.facets_eq_sdiff_singleton`, `Convex.IsSimplex.ncard_facets_euclidean`.
- `PolytopeDivisionMethod.tex`:
  `Convex.facets_boundaryPolytope`, `Convex.IsBoundaryPolytope.exists_facets_eq_and_ncard_le`.
- `PolytopeDivisionMethod.tex` (`\label{lemma: facets hyperrectangle}` and linear $2d$ corollary):
  `Convex.facets_euclideanBox_eq`, `Convex.ncard_facets_euclideanBox`,
  `Convex.ncard_facets_of_mem_iteratedSubfacets_euclideanBox`,
  `Convex.ncard_facets_le_of_mem_boundaryPolytopes_euclideanBox`,
  `Convex.ncard_facets_le_two_mul_of_isSimplex_or_mem_boundaryPolytopes`.
- `Proofs.tex`:
  `Convex.facets_conv_point_facet_of_two_le`, `Convex.facets_conv_point_facet_of_finrank_eq_one`,
  `Convex.counterexample_facets_conv_point_facet_dim_one`,
  `Convex.exists_counterexample_facets_conv_point_facet_dim_one`.

## Formalization Notes

- **`Proofs.tex` (`\label{lemma: conv_x_F1 facets}`, $d = 1$ boundary omission)**:
  The statement claims for an unrestricted dimension $d$ that if $P \subset \mathbb{R}^d$ is a
  polytope, $F \in \partial P$ is a facet of $P$, and $x \in \mathrm{int}(P)$, then
  $\tau \coloneq \mathrm{conv}(\{x\} \cup F)$ satisfies
  $\partial \tau = \{F\} \cup \{\mathrm{conv}(\{x\} \cup G) : G \in \partial F\}$.
  At $d = 1$, taking $P = [0, 1] \subset \mathbb{R}^1$, $F = \{0\} \in \partial P$, and
  $x = 1/2 \in \mathrm{int}(P)$, the segment $\tau = [0, 1/2]$ has two $0$-dimensional facets
  $\partial \tau = \{\{0\}, \{1/2\}\} = \{F, \{x\}\}$, whereas $\partial F = \emptyset$ makes the
  stated right-hand side equal to $\{F\}$ of cardinality $1$ (the proof assumes $G \in \partial F$
  is $(d - 2)$-dimensional). Formalized via the compiling counterexample
  `Convex.exists_counterexample_facets_conv_point_facet_dim_one`, the sharp repaired theorem
  `Convex.facets_conv_point_facet_of_two_le` ($d \ge 2$), and the exact $d = 1$ companion
  `Convex.facets_conv_point_facet_of_finrank_eq_one`.
-/

@[expose] public section

open Set Filter Topology

namespace Convex
open _root_.PaperLib.Convex
export _root_.PaperLib.Convex (IsSimplex)

/-! ### 1. Supporting-hyperplane faces, vertices, and simplices -/

section InnerProductFaces
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Supporting-hyperplane characterization of faces in a finite-dimensional real inner product
space**: a subset `F` is an exposed face of `P` if and only if there exist a normal vector `c : E`
and threshold `c₀ : ℝ` such that `F = P ∩ {x : E | inner ℝ c x = c₀}` and `inner ℝ c x ≤ c₀` for
every `x ∈ P`. -/
theorem isFace_iff_exists_inner_eq_and_le {P F : Set E} :
    IsFace P F ↔
      ∃ (c : E) (c₀ : ℝ), F = P ∩ {x : E | inner ℝ c x = c₀} ∧ ∀ x ∈ P, inner ℝ c x ≤ c₀ := by
  rw [isFace_iff]
  constructor
  · intro hF
    rcases F.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · refine ⟨0, 1, ?_, fun _ _ ↦ by simp⟩
      ext x; simp
    · obtain ⟨l, hFl⟩ := hF ⟨x₀, hx₀⟩
      let c : E := (InnerProductSpace.toDual ℝ E).symm l
      have hc_apply (y : E) : inner ℝ c y = l y := InnerProductSpace.toDual_symm_apply.trans rfl
      have hx₀_mem : x₀ ∈ P ∧ ∀ y ∈ P, l y ≤ l x₀ := by rwa [hFl] at hx₀
      refine ⟨c, l x₀, ?_, fun y hy ↦ by rw [hc_apply]; exact hx₀_mem.2 y hy⟩
      rw [hFl]; ext x; simp only [mem_inter_iff, mem_ofPred_eq, hc_apply]
      exact ⟨fun ⟨hxP, hmax⟩ ↦ ⟨hxP, le_antisymm (hx₀_mem.2 x hxP) (hmax x₀ hx₀_mem.1)⟩,
        fun ⟨hxP, heq⟩ ↦ ⟨hxP, fun y hyP ↦ heq ▸ hx₀_mem.2 y hyP⟩⟩
  · rintro ⟨c, c₀, rfl, hle⟩ ⟨x₀, hx₀P, hx₀eq⟩
    refine ⟨InnerProductSpace.toDual ℝ E c, ?_⟩
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, InnerProductSpace.toDual_apply_apply]
    exact ⟨fun ⟨hxP, hxeq⟩ ↦ ⟨hxP, fun y hyP ↦ hxeq.symm ▸ hle y hyP⟩,
      fun ⟨hxP, hmax⟩ ↦ ⟨hxP, le_antisymm (hle x hxP) (hx₀eq ▸ hmax x₀ hx₀P)⟩⟩

/-- For a convex set `P` in a finite-dimensional real inner product space, `F` is a face of `P` if
and only if `F` is convex and cut out from `P` by a supporting hyperplane `inner ℝ c x = c₀` with
`inner ℝ c x ≤ c₀` on `P`. -/
theorem isFace_iff_convex_and_exists_inner_eq_and_le {P F : Set E} (hP : Convex ℝ P) :
    IsFace P F ↔ Convex ℝ F ∧
      ∃ (c : E) (c₀ : ℝ), F = P ∩ {x : E | inner ℝ c x = c₀} ∧ ∀ x ∈ P, inner ℝ c x ≤ c₀ :=
  ⟨fun hF ↦ ⟨hF.convex hP, isFace_iff_exists_inner_eq_and_le.mp hF⟩,
   fun ⟨_, hex⟩ ↦ isFace_iff_exists_inner_eq_and_le.mpr hex⟩

end InnerProductFaces

section PolytopeVerticesAndSimplices
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma affineDim_eq_finrank_of_nonempty_interior {S : Set E} (hS : (interior S).Nonempty) :
    affineDim S = Module.finrank ℝ E := by
  rw [affineDim_def, ← direction_affineSpan,
    eq_top_iff.mpr ((isOpen_interior.affineSpan_eq_top hS).symm.le.trans
      (affineSpan_mono ℝ interior_subset)), AffineSubspace.direction_top, finrank_top]

private lemma vectorSpan_extremePoints_eq {P : Set E} (hP : IsPolytope P) :
    vectorSpan ℝ (P.extremePoints ℝ) = vectorSpan ℝ P := by
  nth_rw 2 [hP.convexHull_extremePoints]
  rw [← direction_affineSpan, ← direction_affineSpan, affineSpan_convexHull]

/-- Every nonempty convex polytope `P` has at least `affineDim P + 1` extreme points. -/
theorem IsPolytope.affineDim_add_one_le_ncard_extremePoints {P : Set E} (hP : IsPolytope P)
    (hPne : P.Nonempty) : affineDim P + 1 ≤ (P.extremePoints ℝ).ncard := by
  classical
  have hfin := hP.extremePoints_finite
  have hne : (P.extremePoints ℝ).Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    exact hPne.ne_empty (by rw [hP.convexHull_extremePoints, h, convexHull_empty])
  have hfin_ne : hfin.toFinset.Nonempty := by rwa [← Finset.coe_nonempty, hfin.coe_toFinset]
  have hle := finrank_vectorSpan_image_finset_le ℝ (id : E → E) hfin.toFinset
    (Nat.sub_add_cancel hfin_ne.card_pos).symm
  rw [Finset.coe_image, Set.image_id, hfin.coe_toFinset, vectorSpan_extremePoints_eq hP,
    ← affineDim_def] at hle
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact Nat.le_of_pred_lt (Nat.lt_of_le_of_lt hle (Nat.pred_lt hfin_ne.card_pos.ne'))

/-- Every nonempty full-dimensional convex polytope `P` (`affineDim P = Module.finrank ℝ E`) is the
convex hull of a finite set `S` of cardinality at least `Module.finrank ℝ E + 1` (specifically its
extreme-point finset). -/
theorem IsPolytope.exists_finset_card_ge_finrank_add_one {P : Set E} (hP : IsPolytope P)
    (hPne : P.Nonempty) (hdim : affineDim P = Module.finrank ℝ E) :
    ∃ S : Finset E, Module.finrank ℝ E + 1 ≤ S.card ∧ P = convexHull ℝ (S : Set E) := by
  classical
  let S : Finset E := hP.extremePoints_finite.toFinset
  have hcard : Module.finrank ℝ E + 1 ≤ S.card := by
    rw [← Set.ncard_eq_toFinset_card _ hP.extremePoints_finite, ← hdim]
    exact hP.affineDim_add_one_le_ncard_extremePoints hPne
  exact ⟨S, hcard, by rw [hP.extremePoints_finite.coe_toFinset, ← hP.convexHull_extremePoints]⟩

variable [FiniteDimensional ℝ E]

private lemma nonempty_interior_iff_nonempty_and_affineDim_eq {S : Set E} (hS : Convex ℝ S) :
    (interior S).Nonempty ↔ S.Nonempty ∧ affineDim S = Module.finrank ℝ E := by
  refine ⟨fun hint ↦ ⟨hint.mono interior_subset, affineDim_eq_finrank_of_nonempty_interior hint⟩,
    fun ⟨⟨x₀, hx₀⟩, hdim⟩ ↦ ?_⟩
  rw [hS.interior_nonempty_iff_affineSpan_eq_top]
  have hdir : (affineSpan ℝ S).direction = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rwa [direction_affineSpan, ← affineDim_def])
  exact AffineSubspace.ext_of_direction_eq (by rw [hdir, AffineSubspace.direction_top])
    ⟨x₀, subset_affineSpan ℝ S hx₀, AffineSubspace.mem_top ℝ E x₀⟩

/-- **Vertex characterization of `0`-faces**: for a convex polytope `P` in a finite-dimensional real
normed space, `F` is a `0`-face of `P` if and only if `F = {v}` for some extreme point `v` of `P`.
-/
theorem IsPolytope.isKFace_zero_iff {P F : Set E} (hP : IsPolytope P) :
    IsKFace P 0 F ↔ ∃ v ∈ P.extremePoints ℝ, F = {v} := by
  rw [isKFace_iff]
  constructor
  · rintro ⟨hFace, ⟨v, hv⟩, hdim⟩
    have hsub := affineDim_eq_zero_iff_subsingleton.mp hdim
    have hFeq : F = {v} := Subset.antisymm
      (fun y hy ↦ mem_singleton_iff.mpr (hsub hy hv)) (singleton_subset_iff.mpr hv)
    exact ⟨v, exposedPoints_subset_extremePoints
      (mem_exposedPoints_iff_exposed_singleton.mpr (hFeq ▸ isFace_iff.mp hFace)), hFeq⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨(hP.isFace_iff_isExtreme (convex_singleton v)).mpr (isExtreme_singleton.mpr hv),
      singleton_nonempty v, affineDim_singleton v⟩

/-- **Full-dimensional vertex-count characterization of simplices**: for a nonempty convex polytope
`P` with `affineDim P = Module.finrank ℝ E`, `P` is a simplex if and only if `P` has exactly
`Module.finrank ℝ E + 1` extreme points. -/
theorem IsPolytope.isSimplex_iff_ncard_extremePoints_eq_finrank_add_one {P : Set E}
    (hP : IsPolytope P) (hPne : P.Nonempty) (hdim : affineDim P = Module.finrank ℝ E) :
    IsSimplex P ↔ (P.extremePoints ℝ).ncard = Module.finrank ℝ E + 1 := by
  have hPint : (interior P).Nonempty :=
    (nonempty_interior_iff_nonempty_and_affineDim_eq hP.convex).mpr ⟨hPne, hdim⟩
  rw [isSimplex_iff_ncard_extremePoints hP hPint, ← affineDim_def, hdim]

end PolytopeVerticesAndSimplices

/-! ### 2. $P$-boundary polytopes ($\mathbb{B}_P$) and the $n = d$ simplex case -/

section BoundaryPolytopeBasic
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Every `k`-th iterated subfacet `F ∈ iteratedSubfacets k P` is contained in `P`. -/
theorem subset_of_mem_iteratedSubfacets {P F : Set E} {k : ℕ}
    (hF : F ∈ iteratedSubfacets k P) : F ⊆ P := by
  induction k generalizing F with
  | zero => rw [mem_iteratedSubfacets_zero_iff.mp hF]
  | succ m ih =>
    obtain ⟨G, hG, hGF⟩ := mem_iteratedSubfacets_succ_iff.mp hF
    exact (isFacet_iff.mp hGF).1.subset.trans (ih hG)

/-- A **$P$-boundary polytope** (`τ ∈ 𝔹_P`): a nonempty full-dimensional convex polytope
`τ = convexHull ℝ (Set.range x ∪ F)` generated by `1 ≤ n ≤ Module.finrank ℝ E - 1` points
`x : Fin n → E` in `P` together with an `n`-th iterated subfacet `F ∈ iteratedSubfacets n P`. -/
def IsBoundaryPolytope (P τ : Set E) : Prop :=
  IsPolytope τ ∧ τ.Nonempty ∧ affineDim τ = Module.finrank ℝ E ∧
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ Module.finrank ℝ E - 1 ∧
      ∃ (x : Fin n → E) (F : Set E),
        Set.range x ⊆ P ∧ F ∈ iteratedSubfacets n P ∧
          τ = convexHull ℝ (Set.range x ∪ F)

theorem isBoundaryPolytope_def (P τ : Set E) :
    IsBoundaryPolytope P τ =
      (IsPolytope τ ∧ τ.Nonempty ∧ affineDim τ = Module.finrank ℝ E ∧
        ∃ n : ℕ, 1 ≤ n ∧ n ≤ Module.finrank ℝ E - 1 ∧
          ∃ (x : Fin n → E) (F : Set E),
            Set.range x ⊆ P ∧ F ∈ iteratedSubfacets n P ∧
              τ = convexHull ℝ (Set.range x ∪ F)) := rfl
@[simp, grind =] theorem isBoundaryPolytope_iff {P τ : Set E} :
    IsBoundaryPolytope P τ ↔
      IsPolytope τ ∧ τ.Nonempty ∧ affineDim τ = Module.finrank ℝ E ∧
        ∃ n : ℕ, 1 ≤ n ∧ n ≤ Module.finrank ℝ E - 1 ∧
          ∃ (x : Fin n → E) (F : Set E),
            Set.range x ⊆ P ∧ F ∈ iteratedSubfacets n P ∧
              τ = convexHull ℝ (Set.range x ∪ F) := Iff.rfl

/-- The family `𝔹_P` of all $P$-boundary polytopes `{τ | IsBoundaryPolytope P τ}`. -/
def boundaryPolytopes (P : Set E) : Set (Set E) := {τ | IsBoundaryPolytope P τ}
theorem boundaryPolytopes_def (P : Set E) :
    boundaryPolytopes P = {τ | IsBoundaryPolytope P τ} := rfl
@[simp, grind =] theorem mem_boundaryPolytopes_iff {P τ : Set E} :
    τ ∈ boundaryPolytopes P ↔ IsBoundaryPolytope P τ := Iff.rfl
/-- Every $P$-boundary polytope is a convex polytope. -/
theorem IsBoundaryPolytope.isPolytope {P τ : Set E} (hτ : IsBoundaryPolytope P τ) :
    IsPolytope τ := hτ.1
/-- Every $P$-boundary polytope is nonempty. -/
theorem IsBoundaryPolytope.nonempty {P τ : Set E} (hτ : IsBoundaryPolytope P τ) :
    τ.Nonempty := hτ.2.1
/-- Every $P$-boundary polytope has full affine dimension `Module.finrank ℝ E`. -/
theorem IsBoundaryPolytope.affineDim_eq {P τ : Set E} (hτ : IsBoundaryPolytope P τ) :
    affineDim τ = Module.finrank ℝ E := hτ.2.2.1
/-- Existence of a $P$-boundary polytope forces `2 ≤ Module.finrank ℝ E`. -/
theorem IsBoundaryPolytope.two_le_finrank {P τ : Set E} (hτ : IsBoundaryPolytope P τ) :
    2 ≤ Module.finrank ℝ E := by
  obtain ⟨_, _, _, n, hn1, hnd, _⟩ := isBoundaryPolytope_iff.mp hτ; omega
/-- When `P` is convex, every $P$-boundary polytope `τ` satisfies `τ ⊆ P`. -/
theorem IsBoundaryPolytope.subset {P τ : Set E} (hτ : IsBoundaryPolytope P τ) (hP : Convex ℝ P) :
    τ ⊆ P := by
  obtain ⟨_, _, _, n, _, _, x, F, hxP, hF, rfl⟩ := isBoundaryPolytope_iff.mp hτ
  exact convexHull_min (union_subset hxP (subset_of_mem_iteratedSubfacets hF)) hP

/-- When `Module.finrank ℝ E ≤ 1`, no subset `τ` is a $P$-boundary polytope because the index range
`1 ≤ n ≤ Module.finrank ℝ E - 1` is empty. -/
theorem isBoundaryPolytope_of_finrank_le_one {P τ : Set E} (h : Module.finrank ℝ E ≤ 1) :
    ¬ IsBoundaryPolytope P τ := fun hτ ↦ by have h2 := hτ.two_le_finrank; omega
/-- When `Module.finrank ℝ E ≤ 1`, the family `boundaryPolytopes P` is empty. -/
@[simp] theorem boundaryPolytopes_eq_empty_of_finrank_le_one (P : Set E)
    (h : Module.finrank ℝ E ≤ 1) : boundaryPolytopes P = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ hτ ↦
    isBoundaryPolytope_of_finrank_le_one h (mem_boundaryPolytopes_iff.mp hτ)
end BoundaryPolytopeBasic

section BoundaryPolytopeNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma affineDim_convexHull_eq (S : Set E) : affineDim (convexHull ℝ S) = affineDim S := by
  rw [affineDim_def, affineDim_def, ← direction_affineSpan, affineSpan_convexHull,
    direction_affineSpan]

variable [FiniteDimensional ℝ E]

/-- Every $P$-boundary polytope in a finite-dimensional real normed space has nonempty interior. -/
theorem IsBoundaryPolytope.nonempty_interior {P τ : Set E} (hτ : IsBoundaryPolytope P τ) :
    (interior τ).Nonempty :=
  (nonempty_interior_iff_nonempty_and_affineDim_eq hτ.isPolytope.convex).mpr
    ⟨hτ.nonempty, hτ.affineDim_eq⟩

/-- **Codimension-`d` boundary-hull simplex theorem**: if `1 ≤ Module.finrank ℝ E`, `P` is a convex
polytope of full affine dimension `Module.finrank ℝ E`,
`F ∈ iteratedSubfacets (Module.finrank ℝ E) P`, `x : Fin (Module.finrank ℝ E) → E`, and
`τ = convexHull ℝ (Set.range x ∪ F)` has full affine dimension `Module.finrank ℝ E`, then `τ` is a
simplex (`IsSimplex τ`). -/
theorem isSimplex_of_mem_iteratedSubfacets_finrank {P F τ : Set E}
    (hd : 1 ≤ Module.finrank ℝ E) (hP : IsPolytope P) (hPdim : affineDim P = Module.finrank ℝ E)
    (hF : F ∈ iteratedSubfacets (Module.finrank ℝ E) P) (x : Fin (Module.finrank ℝ E) → E)
    (hτ : τ = convexHull ℝ (Set.range x ∪ F)) (hτ_dim : affineDim τ = Module.finrank ℝ E) :
    IsSimplex τ := by
  have hPne : P.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, affineDim_empty] at hPdim; omega
  have hF0 : IsKFace P 0 F := by
    have hk := (hP.mem_iteratedSubfacets_iff_isKFace hPne (by omega)).mp hF
    rwa [hPdim, Nat.sub_self] at hk
  obtain ⟨v, -, rfl⟩ := hP.isKFace_zero_iff.mp hF0
  let pts : Fin (Module.finrank ℝ E + 1) → E := Fin.cons v x
  have hrange : Set.range pts = Set.range x ∪ {v} := by
    rw [Fin.range_cons, Set.union_singleton]
  have hind : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ pts (Fintype.card_fin _),
      ← affineDim_def, ← affineDim_convexHull_eq, hrange, ← hτ, hτ_dim]
  exact isSimplex_iff_of_finiteDimensional.mpr
    ⟨⟨pts, hind⟩, by rw [Affine.Simplex.closedSimplex_def, hrange, ← hτ]⟩

end BoundaryPolytopeNormed

/-! ### 3. Facets of simplices, pyramids, $P$-boundary polytopes, and hyperrectangles -/

section SimplexFacetsEuclidean

/-- **Facets of an indexed Euclidean `d`-simplex** (`1 ≤ d`): the facets of `s.closedSimplex` in
`EuclideanSpace ℝ (Fin d)` are the `d + 1` convex hulls omitting one vertex `s.points j`. -/
theorem facets_euclideanSimplex {d : ℕ} (hd : 1 ≤ d)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    facets s.closedSimplex =
      Set.range fun j : Fin (d + 1) ↦ convexHull ℝ (Set.range s.points \ {s.points j}) :=
  facets_closedSimplex hd s

/-- **Facets of an affinely independent vertex hull in `EuclideanSpace ℝ (Fin d)`** (`1 ≤ d`): for
`v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)` affinely independent, `convexHull ℝ (Set.range v)` is a
simplex whose facets are `convexHull ℝ (Set.range v \ {v j})` (`j : Fin (d + 1)`). -/
theorem facets_convexHull_affineIndependent_euclidean {d : ℕ} (hd : 1 ≤ d)
    {v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hv : AffineIndependent ℝ v) :
    IsSimplex (convexHull ℝ (Set.range v)) ∧
      facets (convexHull ℝ (Set.range v)) =
        Set.range fun j : Fin (d + 1) ↦ convexHull ℝ (Set.range v \ {v j}) := by
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d := ⟨v, hv⟩
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) + 1 = d + 1 :=
    congrArg (· + 1) finrank_euclideanSpace_fin
  have hsimp : IsSimplex (convexHull ℝ (Set.range v)) := by
    refine isSimplex_iff_of_finiteDimensional.mpr
      ⟨⟨v ∘ Fin.cast hrank, hv.comp_embedding (finCongr hrank).toEmbedding⟩, ?_⟩
    rw [Affine.Simplex.closedSimplex_def]
    congr 1; ext x; simp only [mem_range, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.cast hrank.symm i, by simpa using hi⟩,
      fun ⟨j, hj⟩ ↦ ⟨Fin.cast hrank j, hj⟩⟩
  exact ⟨hsimp, by simpa [Affine.Simplex.closedSimplex_def, s] using facets_euclideanSimplex hd s⟩

/-- **Vertex-set facet formula for a Euclidean `d`-simplex** (`1 ≤ d`): for `IsSimplex σ` in
`EuclideanSpace ℝ (Fin d)`, the facets of `σ` are the convex hulls
`convexHull ℝ (σ.extremePoints ℝ \ {v})` for `v ∈ σ.extremePoints ℝ`. -/
theorem IsSimplex.facets_eq_sdiff_singleton {d : ℕ} (hd : 1 ≤ d)
    {σ : Set (EuclideanSpace ℝ (Fin d))} (hσ : IsSimplex σ) :
    facets σ = (fun v ↦ convexHull ℝ (σ.extremePoints ℝ \ {v})) '' σ.extremePoints ℝ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact IsSimplex.facets_eq hσ

/-- Every simplex `σ` in `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) has exactly `d + 1` facets. -/
theorem IsSimplex.ncard_facets_euclidean {d : ℕ} (hd : 1 ≤ d)
    {σ : Set (EuclideanSpace ℝ (Fin d))} (hσ : IsSimplex σ) :
    (facets σ).ncard = d + 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [IsSimplex.ncard_facets hσ, finrank_euclideanSpace_fin]

end SimplexFacetsEuclidean

section PyramidFacetErratumAndRepair
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Sharp repaired interior-point pyramid facet formula (`2 ≤ Module.finrank ℝ E`)**: for a
convex polytope `P`, a facet `F ∈ facets P`, and an interior point `x ∈ interior P`, the facets of
`convexHull ℝ (insert x F)` are `F` together with `convexHull ℝ (insert x G)` for `G ∈ facets F`.
-/
theorem facets_conv_point_facet_of_two_le {P F : Set E} (hd : 2 ≤ Module.finrank ℝ E)
    (hP : IsPolytope P) (hF : F ∈ facets P) {x : E} (hx : x ∈ interior P) :
    facets (convexHull ℝ (insert x F)) =
      insert F ((fun G ↦ convexHull ℝ (insert x G)) '' facets F) := by
  simpa only [pyramid_def] using
    (facets_pyramid_of_isFacet_of_mem_interior hd hP (mem_facets_iff.mp hF) hx).2.2.2

/-- **Exact `1`-dimensional companion for `facets (convexHull ℝ (insert x F))`**: when
`Module.finrank ℝ E = 1`, `F ∈ facets P`, and `x ∈ interior P`, `F` is a singleton vertex distinct
from `x`, `facets F = ∅`, and `facets (convexHull ℝ (insert x F)) = {F, {x}}`. -/
theorem facets_conv_point_facet_of_finrank_eq_one {P F : Set E} (hd : Module.finrank ℝ E = 1)
    (hF : F ∈ facets P) {x : E} (hx : x ∈ interior P) :
    facets (convexHull ℝ (insert x F)) = {F, {x}} ∧ facets F = ∅ ∧ F ≠ {x} := by
  have hF' : IsFacet P F := mem_facets_iff.mp hF
  have hdimP : affineDim P = 1 :=
    (affineDim_eq_finrank_of_nonempty_interior ⟨x, hx⟩).trans hd
  obtain ⟨_, ⟨v, hv⟩, _, hFdim⟩ := isFacet_iff.mp hF'
  have hF0 : affineDim F = 0 := by omega
  have hsub := affineDim_eq_zero_iff_subsingleton.mp hF0
  have hFeq : F = {v} := Subset.antisymm
    (fun y hy ↦ mem_singleton_iff.mpr (hsub hy hv)) (singleton_subset_iff.mpr hv)
  have hxv : x ≠ v := fun h ↦
    hF'.notMem_affineSpan_of_mem_interior hx (h ▸ hFeq ▸ subset_affineSpan ℝ _ (mem_singleton v))
  rw [hFeq, ← pyramid_def]
  exact ⟨facets_pyramid_singleton hxv, facets_singleton v,
    fun heq ↦ hxv (singleton_eq_singleton_iff.mp heq).symm⟩

/-- **Explicit `1`-dimensional counterexample to the unrestricted interior-point pyramid facet
formula**: on `EuclideanSpace ℝ (Fin 1)` with `P = [0, 1]`, `F = {0}`, and `x = 1 / 2`,
`IsPolytope P`, `F ∈ facets P`, and `x ∈ interior P` all hold, yet
`facets (convexHull ℝ (insert x F)) = {F, {x}}` has cardinality `2` while
`insert F ((fun G ↦ convexHull ℝ (insert x G)) '' facets F) = {F}` has cardinality `1`. -/
theorem counterexample_facets_conv_point_facet_dim_one :
    let P : Set (EuclideanSpace ℝ (Fin 1)) := euclideanBox (fun _ ↦ 0) (fun _ ↦ 1)
    let F : Set (EuclideanSpace ℝ (Fin 1)) := euclideanBoxLowerSlice (fun _ ↦ 0) (fun _ ↦ 1) 0
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
    IsPolytope P ∧ F ∈ facets P ∧ x ∈ interior P ∧
      facets (convexHull ℝ (insert x F)) = {F, {x}} ∧
      (facets (convexHull ℝ (insert x F))).ncard = 2 ∧
      facets F = ∅ ∧
      insert F ((fun G ↦ convexHull ℝ (insert x G)) '' facets F) = {F} ∧
      facets (convexHull ℝ (insert x F)) ≠
        insert F ((fun G ↦ convexHull ℝ (insert x G)) '' facets F) := by
  intro P F x
  have hl : ∀ i : Fin 1, (fun _ : Fin 1 ↦ (0 : ℝ)) i < (fun _ : Fin 1 ↦ (1 : ℝ)) i :=
    fun _ ↦ zero_lt_one
  have hP : IsPolytope P := isPolytope_euclideanBox _ _
  have hF : F ∈ facets P :=
    mem_facets_iff.mpr ((isFacet_euclideanBox_iff hl).mpr ⟨0, Or.inl rfl⟩)
  have hx : x ∈ interior P := by
    rw [interior_euclideanBox]
    intro _; simp [x]; norm_num
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
  obtain ⟨hfac, hF_empty, hF_ne⟩ := facets_conv_point_facet_of_finrank_eq_one hd hF hx
  have hrhs : insert F ((fun G ↦ convexHull ℝ (insert x G)) '' facets F) = {F} := by
    rw [hF_empty, Set.image_empty, insert_empty_eq]
  have hncard : (facets (convexHull ℝ (insert x F))).ncard = 2 := by
    rw [hfac, Set.ncard_pair hF_ne]
  refine ⟨hP, hF, hx, hfac, hncard, hF_empty, hrhs, fun heq ↦ ?_⟩
  have hc := congrArg Set.ncard heq
  rw [hncard, hrhs, Set.ncard_singleton] at hc
  omega

/-- Existential packaging of the `1`-dimensional counterexample refuting the unrestricted
interior-point pyramid facet formula at `d = 1`. -/
theorem exists_counterexample_facets_conv_point_facet_dim_one :
    ∃ (P F : Set (EuclideanSpace ℝ (Fin 1))) (x : EuclideanSpace ℝ (Fin 1)),
      IsPolytope P ∧ F ∈ facets P ∧ x ∈ interior P ∧
        facets (convexHull ℝ (insert x F)) = {F, {x}} ∧
        (facets (convexHull ℝ (insert x F))).ncard = 2 ∧
        facets F = ∅ ∧
        insert F ((fun G ↦ convexHull ℝ (insert x G)) '' facets F) = {F} ∧
        facets (convexHull ℝ (insert x F)) ≠
          insert F ((fun G ↦ convexHull ℝ (insert x G)) '' facets F) :=
  ⟨_, _, _, counterexample_facets_conv_point_facet_dim_one⟩

end PyramidFacetErratumAndRepair

section BoundaryPolytopeFacets
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Facet decomposition and facet-count bound for $P$-boundary polytopes**: for any nonempty
full-dimensional convex polytope `P`, integer `n` with `1 ≤ n ≤ Module.finrank ℝ E - 1`, subfacet
`F ∈ iteratedSubfacets n P`, and family `x : Fin n → E` such that
`τ = convexHull ℝ (Set.range x ∪ F)` has full affine dimension `Module.finrank ℝ E`, `x` is
injective, the facets of `τ` are the `n` hulls omitting one `x i` together with the hulls over
`G ∈ facets F`, and `(facets τ).ncard ≤ n + (facets F).ncard`. -/
theorem facets_boundaryPolytope {P F : Set E} {n : ℕ}
    (hP : IsPolytope P) (hPdim : P.Nonempty ∧ affineDim P = Module.finrank ℝ E)
    (hn1 : 1 ≤ n) (hnd : n ≤ Module.finrank ℝ E - 1) (hF : F ∈ iteratedSubfacets n P)
    {x : Fin n → E} (hτ_dim : affineDim (convexHull ℝ (Set.range x ∪ F)) = Module.finrank ℝ E) :
    Function.Injective x ∧
      facets (convexHull ℝ (Set.range x ∪ F)) =
        (Set.range fun i : Fin n ↦ convexHull ℝ ((Set.range x \ {x i}) ∪ F)) ∪
          ((fun G ↦ convexHull ℝ (Set.range x ∪ G)) '' facets F) ∧
      (facets (convexHull ℝ (Set.range x ∪ F))).ncard ≤ n + (facets F).ncard := by
  have hk : IsKFace P (Module.finrank ℝ E - n) F := by
    have h := (hP.mem_iteratedSubfacets_iff_isKFace hPdim.1 (by omega)).mp hF
    rwa [hPdim.2] at h
  obtain ⟨hPF, hFne, hFdim⟩ := isKFace_iff.mp hk
  have hF_poly : IsPolytope F := hP.of_isFace hPF
  have hdimF_pos : 1 ≤ affineDim F := by omega
  have hdim_add : affineDim (convexHull ℝ (Set.range x ∪ F)) = affineDim F + n := by omega
  exact ⟨(injective_and_notMem_affineSpan_of_affineDim_eq hFne hdim_add).1,
    facets_convexHull_range_union_of_affineDim_eq hF_poly hFne hdimF_pos hdim_add,
    ncard_facets_convexHull_range_union_le hF_poly hFne hdimF_pos hdim_add⟩

/-- Unpacked facet representation for any `τ` satisfying `IsBoundaryPolytope P τ` over a convex
polytope `P` with nonempty interior. -/
theorem IsBoundaryPolytope.exists_facets_eq_and_ncard_le {P τ : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty) (hτ : IsBoundaryPolytope P τ) :
    ∃ (n : ℕ) (x : Fin n → E) (F : Set E),
      1 ≤ n ∧ n ≤ Module.finrank ℝ E - 1 ∧ Function.Injective x ∧
        Set.range x ⊆ P ∧ F ∈ iteratedSubfacets n P ∧
        τ = convexHull ℝ (Set.range x ∪ F) ∧
        facets τ =
          (Set.range fun i : Fin n ↦ convexHull ℝ ((Set.range x \ {x i}) ∪ F)) ∪
            ((fun G ↦ convexHull ℝ (Set.range x ∪ G)) '' facets F) ∧
        (facets τ).ncard ≤ n + (facets F).ncard := by
  obtain ⟨_, _, hτ_dim, n, hn1, hnd, x, F, hxP, hF, rfl⟩ := isBoundaryPolytope_iff.mp hτ
  have hPdim : P.Nonempty ∧ affineDim P = Module.finrank ℝ E :=
    (nonempty_interior_iff_nonempty_and_affineDim_eq hP.convex).mp hPint
  obtain ⟨hinj, hfac, hcard⟩ := facets_boundaryPolytope hP hPdim hn1 hnd hF hτ_dim
  exact ⟨n, x, F, hn1, hnd, hinj, hxP, hF, rfl, hfac, hcard⟩

end BoundaryPolytopeFacets

section HyperrectangleFacetsAndCounts
/-- **Facets of a nondegenerate Euclidean hyperrectangle**: for `l u : Fin d → ℝ` with
`∀ i, l i < u i`, `facets (euclideanBox l u)` is the union of all lower and upper coordinate slices.
-/
theorem facets_euclideanBox_eq {d : ℕ} {l u : Fin d → ℝ} (hl : ∀ i : Fin d, l i < u i) :
    facets (euclideanBox l u) =
      ⋃ i : Fin d, {euclideanBoxLowerSlice l u i, euclideanBoxUpperSlice l u i} := by
  rw [facets_def, setOf_isFacet_euclideanBox hl]
/-- Every nondegenerate `d`-dimensional Euclidean hyperrectangle (`∀ i : Fin d, l i < u i`) has
exactly `2 * d` facets. -/
theorem ncard_facets_euclideanBox {d : ℕ} {l u : Fin d → ℝ} (hl : ∀ i : Fin d, l i < u i) :
    (facets (euclideanBox l u)).ncard = 2 * d := by
  rw [facets_def, ncard_isFacet_euclideanBox hl, Fintype.card_fin]
/-- **Iterated-subfacet facet count on a Euclidean hyperrectangle**: for `n ≤ d` and any
`F ∈ iteratedSubfacets n (euclideanBox l u)` (`∀ i : Fin d, l i < u i`),
`(facets F).ncard = 2 * (d - n)`. -/
theorem ncard_facets_of_mem_iteratedSubfacets_euclideanBox {d n : ℕ} {l u : Fin d → ℝ}
    (hl : ∀ i : Fin d, l i < u i) (hn : n ≤ d)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : F ∈ iteratedSubfacets n (euclideanBox l u)) :
    (facets F).ncard = 2 * (d - n) := by
  have hP : IsPolytope (euclideanBox l u) := isPolytope_euclideanBox l u
  have hPne : (euclideanBox l u).Nonempty := nonempty_euclideanBox_iff.mpr fun i ↦ (hl i).le
  have hPdim : affineDim (euclideanBox l u) = Fintype.card (Fin d) :=
    (affineDim_euclideanBox_eq_card_iff_of_le fun i ↦ (hl i).le).mpr hl
  have hn_card : n ≤ Fintype.card (Fin d) := by simpa using hn
  have hk : IsKFace (euclideanBox l u) (Fintype.card (Fin d) - n) F := by
    have h := (hP.mem_iteratedSubfacets_iff_isKFace hPne (hPdim ▸ hn_card)).mp hF
    rwa [hPdim] at h
  rw [facets_def, ncard_isFacet_of_isKFace_euclideanBox hl hn_card hk, Fintype.card_fin]
/-- **Linear `2 * d` facet bound for hyperrectangle boundary polytopes**: for `l u : Fin d → ℝ`
with `∀ i : Fin d, l i < u i`, every `τ ∈ boundaryPolytopes (euclideanBox l u)` has at most `2 * d`
facets. -/
theorem ncard_facets_le_of_mem_boundaryPolytopes_euclideanBox {d : ℕ} {l u : Fin d → ℝ}
    (hl : ∀ i : Fin d, l i < u i) {τ : Set (EuclideanSpace ℝ (Fin d))}
    (hτ : τ ∈ boundaryPolytopes (euclideanBox l u)) :
    (facets τ).ncard ≤ 2 * d := by
  obtain ⟨n, _, F, hn1, hnd, _, _, hF, _, _, hcard⟩ :=
    (mem_boundaryPolytopes_iff.mp hτ).exists_facets_eq_and_ncard_le (isPolytope_euclideanBox l u)
      (nonempty_interior_euclideanBox_iff.mpr hl)
  rw [finrank_euclideanSpace_fin] at hnd
  rw [ncard_facets_of_mem_iteratedSubfacets_euclideanBox hl (by omega) hF] at hcard
  omega
/-- Every simplex or `(euclideanBox l u)`-boundary polytope in `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`,
`∀ i, l i < u i`) has at most `2 * d` facets. -/
theorem ncard_facets_le_two_mul_of_isSimplex_or_mem_boundaryPolytopes {d : ℕ} (hd : 1 ≤ d)
    {l u : Fin d → ℝ} (hl : ∀ i : Fin d, l i < u i) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsSimplex D ∨ D ∈ boundaryPolytopes (euclideanBox l u)) :
    (facets D).ncard ≤ 2 * d := by
  rcases hD with hsimp | hbpoly
  · have h := IsSimplex.ncard_facets_euclidean hd hsimp; omega
  · exact ncard_facets_le_of_mem_boundaryPolytopes_euclideanBox hl hbpoly
end HyperrectangleFacetsAndCounts

/-! ### 4. Facet-linking closure theorems and dimension dichotomy ($d \le 2$ vs $d \ge 3$) -/

section FacetLinkingClosureGeneral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma pyramid_convexHull_eq (A : Set E) (q : E) :
    pyramid (convexHull ℝ A) q = convexHull ℝ (insert q A) := by
  rw [pyramid_def]
  exact Subset.antisymm
    (convexHull_min (insert_subset (subset_convexHull ℝ _ (mem_insert q A))
      (convexHull_mono (subset_insert q A))) (convex_convexHull ℝ _))
    (convexHull_mono (insert_subset_insert (subset_convexHull ℝ A)))
variable [FiniteDimensional ℝ E]

/-- **Initial facet-linking closure (`2 ≤ Module.finrank ℝ E`)**: for a convex polytope `P` and an
interior point `p ∈ interior P` in dimension `≥ 2`, every cell of `facetLinking p P` is a
$P$-boundary polytope. -/
theorem facetLinking_subset_boundaryPolytopes {P : Set E} (hd : 2 ≤ Module.finrank ℝ E)
    (hP : IsPolytope P) {p : E} (hp : p ∈ interior P) :
    facetLinking p P ⊆ boundaryPolytopes P := by
  intro D hD
  obtain ⟨F, hF, rfl⟩ := mem_facetLinking_iff.mp hD
  have hF' : IsFacet P F := mem_facets_iff.mp hF
  rw [mem_boundaryPolytopes_iff, isBoundaryPolytope_iff]
  refine ⟨isPolytope_pyramid (hP.of_isFace (isFacet_iff.mp hF').1) p, ⟨p, apex_mem_pyramid F p⟩,
    hF'.affineDim_pyramid_of_mem_interior hp, 1, le_rfl, by omega, fun _ ↦ p, F, ?_, ?_, ?_⟩
  · rw [Set.range_const, singleton_subset_iff]; exact interior_subset hp
  · rwa [iteratedSubfacets_one]
  · rw [Set.range_const, Set.singleton_union, ← pyramid_def]

/-- **Initial facet-linking into simplices (`Module.finrank ℝ E = 1`)**: when
`Module.finrank ℝ E = 1`, for any convex polytope `P` and `p ∈ interior P`, every cell
`D ∈ facetLinking p P` is a `1`-simplex. -/
theorem isSimplex_of_mem_facetLinking_of_finrank_eq_one {P D : Set E} (hd : Module.finrank ℝ E = 1)
    (hP : IsPolytope P) {p : E} (hp : p ∈ interior P) (hD : D ∈ facetLinking p P) :
    IsSimplex D := by
  obtain ⟨F, hF, rfl⟩ := mem_facetLinking_iff.mp hD
  have hF' : IsFacet P F := mem_facets_iff.mp hF
  have hPdim : affineDim P = Module.finrank ℝ E := affineDim_eq_finrank_of_nonempty_interior ⟨p, hp⟩
  have hF_iter : F ∈ iteratedSubfacets (Module.finrank ℝ E) P := by
    rwa [hd, iteratedSubfacets_one]
  let x : Fin (Module.finrank ℝ E) → E := fun _ ↦ p
  have : Nonempty (Fin (Module.finrank ℝ E)) := ⟨⟨0, by omega⟩⟩
  have hpyr : pyramid F p = convexHull ℝ (Set.range x ∪ F) := by
    rw [Set.range_const, Set.singleton_union, pyramid_def]
  exact isSimplex_of_mem_iteratedSubfacets_finrank (by omega) hP hPdim hF_iter x hpyr
    (hF'.affineDim_pyramid_of_mem_interior hp)

private lemma eq_or_eq_of_mem_extremePoints_affineDim_le_one {S : Set E} (hdim : affineDim S ≤ 1)
    {v₁ v₂ w : E} (hv₁ : v₁ ∈ S.extremePoints ℝ) (hv₂ : v₂ ∈ S.extremePoints ℝ)
    (hw : w ∈ S.extremePoints ℝ) (h12 : v₁ ≠ v₂) : w = v₁ ∨ w = v₂ := by
  by_contra hne; push Not at hne
  rw [affineDim_def] at hdim
  have hsub1 : v₂ - v₁ ∈ vectorSpan ℝ S := vsub_mem_vectorSpan ℝ hv₂.1 hv₁.1
  have hne1 : v₂ - v₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  have hspan : Submodule.span ℝ {v₂ - v₁} = vectorSpan ℝ S :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (singleton_subset_iff.mpr hsub1))
      (by
        have hpos : 0 < Module.finrank ℝ (vectorSpan ℝ S) :=
          Module.finrank_pos_iff.mpr ⟨⟨⟨v₂ - v₁, hsub1⟩, 0, Subtype.coe_ne_coe.mp hne1⟩⟩
        rw [finrank_span_singleton hne1]; omega)
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ vsub_mem_vectorSpan ℝ hw.1 hv₁.1)
  have hw_eq : w = v₁ + t • (v₂ - v₁) := eq_add_of_sub_eq' ht.symm
  have ht0 : t ≠ 0 := fun h0 ↦ hne.1 (by rw [hw_eq, h0, zero_smul, add_zero])
  have ht1 : t ≠ 1 := fun h1 ↦ hne.2 (by rw [hw_eq, h1, one_smul, add_sub_cancel])
  rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
  · have h1mt : 0 < 1 - t := by linarith
    refine hne.1 (hv₁.2 hw.1 hv₂.1 ⟨(1 - t)⁻¹, (-t) * (1 - t)⁻¹, inv_pos.mpr h1mt,
      mul_pos (neg_pos.mpr ht_neg) (inv_pos.mpr h1mt), by field_simp; ring, ?_⟩)
    rw [hw_eq]
    have hc1 : (1 - t)⁻¹ * (1 - t) = 1 := inv_mul_cancel₀ h1mt.ne'
    have hc2 : (1 - t)⁻¹ * t + (-t) * (1 - t)⁻¹ = 0 := by ring
    calc (1 - t)⁻¹ • (v₁ + t • (v₂ - v₁)) + ((-t) * (1 - t)⁻¹) • v₂
        = ((1 - t)⁻¹ * (1 - t)) • v₁ + ((1 - t)⁻¹ * t + (-t) * (1 - t)⁻¹) • v₂ := by module
      _ = v₁ := by rw [hc1, hc2]; simp
  · rcases lt_or_gt_of_ne ht1 with ht_lt1 | ht_gt1
    · exact hne.1 (hw.2 hv₁.1 hv₂.1
        ⟨1 - t, t, sub_pos.mpr ht_lt1, ht_pos, sub_add_cancel 1 t, by rw [hw_eq]; module⟩).symm
    · refine h12 (hv₂.2 hv₁.1 hw.1 ⟨1 - t⁻¹, t⁻¹, sub_pos.mpr (inv_lt_one_of_one_lt₀ ht_gt1),
        inv_pos.mpr ht_pos, sub_add_cancel 1 t⁻¹, ?_⟩)
      rw [hw_eq, smul_add, smul_smul, smul_sub, inv_mul_cancel₀ ht_pos.ne']; module

private lemma ncard_extremePoints_eq_two_of_affineDim_eq_one {F : Set E} (hF : IsPolytope F)
    (hFne : F.Nonempty) (hdim : affineDim F = 1) : (F.extremePoints ℝ).ncard = 2 := by
  classical
  refine le_antisymm ?_ (by have := hF.affineDim_add_one_le_ncard_extremePoints hFne; omega)
  by_contra hgt; push Not at hgt; have hfin := hF.extremePoints_finite
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq
    (show 3 ≤ hfin.toFinset.card by rwa [Set.ncard_eq_toFinset_card _ hfin] at hgt)
  obtain ⟨v₁, v₂, v₃, h12, h13, h23, hs_eq⟩ := Finset.card_eq_three.mp hs_card
  have hmem {x : E} (hx : x ∈ ({v₁, v₂, v₃} : Finset E)) : x ∈ F.extremePoints ℝ :=
    hfin.mem_toFinset.mp (hs_sub (hs_eq ▸ hx))
  exact (eq_or_eq_of_mem_extremePoints_affineDim_le_one hdim.le (hmem (by simp)) (hmem (by simp))
    (hmem (by simp)) h12).elim (fun h ↦ h13 h.symm) (fun h ↦ h23 h.symm)

private lemma ncard_extremePoints_pyramid {Q : Set E} (hQ : IsPolytope Q) (hQne : Q.Nonempty)
    {o : E} (ho : o ∉ affineSpan ℝ Q) :
    ((pyramid Q o).extremePoints ℝ).ncard = (Q.extremePoints ℝ).ncard + 1 := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    ← faceCount_zero_eq_card_extremePoints (isPolytope_pyramid hQ o),
    ← faceCount_zero_eq_card_extremePoints hQ]
  exact faceCount_pyramid_zero hQ hQne ho

/-- **Initial facet-linking into simplices (`Module.finrank ℝ E = 2`)**: in any `2`-dimensional real
normed space, for every convex polytope `P` and `p ∈ interior P`, every cell `D ∈ facetLinking p P`
is a `2`-simplex (triangle). -/
theorem isSimplex_of_mem_facetLinking_of_finrank_eq_two {P D : Set E} (hd : Module.finrank ℝ E = 2)
    (hP : IsPolytope P) {p : E} (hp : p ∈ interior P) (hD : D ∈ facetLinking p P) :
    IsSimplex D := by
  obtain ⟨F, hF, rfl⟩ := mem_facetLinking_iff.mp hD
  have hF' : IsFacet P F := mem_facets_iff.mp hF
  have hPdim : affineDim P = 2 := (affineDim_eq_finrank_of_nonempty_interior ⟨p, hp⟩).trans hd
  obtain ⟨hPF, hFne, _, hFdim⟩ := isFacet_iff.mp hF'
  have hF_poly : IsPolytope F := hP.of_isFace hPF
  have hF_dim1 : affineDim F = 1 := by omega
  have hD_poly : IsPolytope (pyramid F p) := isPolytope_pyramid hF_poly p
  have hD_dim : affineDim (pyramid F p) = Module.finrank ℝ E :=
    hF'.affineDim_pyramid_of_mem_interior hp
  rw [hD_poly.isSimplex_iff_ncard_extremePoints_eq_finrank_add_one ⟨p, apex_mem_pyramid F p⟩ hD_dim,
    ncard_extremePoints_pyramid hF_poly hFne (hF'.notMem_affineSpan_of_mem_interior hp),
    ncard_extremePoints_eq_two_of_affineDim_eq_one hF_poly hFne hF_dim1, hd]

/-- In dimension `1 ≤ Module.finrank ℝ E ≤ 2`, facet-linking any convex polytope `P` from an
interior point `p ∈ interior P` produces exclusively simplices. -/
theorem isSimplex_of_mem_facetLinking_of_finrank_le_two {P D : Set E}
    (hd1 : 1 ≤ Module.finrank ℝ E) (hd2 : Module.finrank ℝ E ≤ 2) (hP : IsPolytope P)
    {p : E} (hp : p ∈ interior P) (hD : D ∈ facetLinking p P) : IsSimplex D := by
  have hor : Module.finrank ℝ E = 1 ∨ Module.finrank ℝ E = 2 := by omega
  exact hor.elim (fun h1 ↦ isSimplex_of_mem_facetLinking_of_finrank_eq_one h1 hP hp hD)
    fun h2 ↦ isSimplex_of_mem_facetLinking_of_finrank_eq_two h2 hP hp hD

/-- **Refinement step of a $P$-boundary polytope**: for a convex polytope `P` with nonempty
interior, any $P$-boundary polytope `τ` (`IsBoundaryPolytope P τ`), and any `q ∈ interior τ`, every
cell `D ∈ facetLinking q τ` is either a simplex or a $P$-boundary polytope. -/
theorem IsBoundaryPolytope.isSimplex_or_isBoundaryPolytope_of_mem_facetLinking {P τ D : Set E}
    (hτ : IsBoundaryPolytope P τ) (hP : IsPolytope P) (hPint : (interior P).Nonempty)
    {q : E} (hq : q ∈ interior τ) (hD : D ∈ facetLinking q τ) :
    IsSimplex D ∨ IsBoundaryPolytope P D := by
  classical
  have hPdim : P.Nonempty ∧ affineDim P = Module.finrank ℝ E :=
    (nonempty_interior_iff_nonempty_and_affineDim_eq hP.convex).mp hPint
  have hqP : q ∈ P := hτ.subset hP.convex (interior_subset hq)
  obtain ⟨n, x, F, hn1, hnd, hinj, hxP, hF, hτ_eq, hfac, -⟩ :=
    hτ.exists_facets_eq_and_ncard_le hP hPint
  obtain ⟨H, hH_mem, rfl⟩ := mem_facetLinking_iff.mp hD
  have hH_fac : IsFacet τ H := mem_facets_iff.mp hH_mem
  have hD_poly : IsPolytope (pyramid H q) :=
    isPolytope_pyramid (hτ.isPolytope.of_isFace (isFacet_iff.mp hH_fac).1) q
  have hD_ne : (pyramid H q).Nonempty := ⟨q, apex_mem_pyramid H q⟩
  have hD_dim : affineDim (pyramid H q) = Module.finrank ℝ E :=
    hH_fac.affineDim_pyramid_of_mem_interior hq
  rw [hfac] at hH_mem
  rcases hH_mem with ⟨i, rfl⟩ | ⟨G, hG_mem, rfl⟩
  · right
    let x' : Fin n → E := Function.update x i q
    have hrange_x' : Set.range x' = insert q (Set.range x \ {x i}) := by
      ext z; simp only [mem_range, mem_insert_iff, Set.mem_sdiff, mem_singleton_iff, x']
      refine ⟨?_, ?_⟩
      · rintro ⟨k, rfl⟩
        by_cases hki : k = i
        · subst hki; left; simp
        · right; rw [Function.update_of_ne hki]
          exact ⟨⟨k, rfl⟩, fun h ↦ hki (hinj h)⟩
      · rintro (rfl | ⟨⟨k, rfl⟩, hne⟩)
        · exact ⟨i, by simp⟩
        · have hki : k ≠ i := fun h ↦ hne (congrArg x h)
          exact ⟨k, Function.update_of_ne hki q x⟩
    have hx'P : Set.range x' ⊆ P := by
      rw [hrange_x']; exact insert_subset hqP (Set.sdiff_subset.trans hxP)
    refine isBoundaryPolytope_iff.mpr ⟨hD_poly, hD_ne, hD_dim, n, hn1, hnd, x', F, hx'P, hF, ?_⟩
    rw [pyramid_convexHull_eq, hrange_x', insert_union]
  · let x'' : Fin (n + 1) → E := Fin.cons q x
    have hrange_x'' : Set.range x'' = insert q (Set.range x) := Fin.range_cons q x
    have hx''P : Set.range x'' ⊆ P := by rw [hrange_x'']; exact insert_subset hqP hxP
    have hG_iter : G ∈ iteratedSubfacets (n + 1) P :=
      mem_iteratedSubfacets_succ_iff.mpr ⟨F, hF, mem_facets_iff.mp hG_mem⟩
    have hD_eq : pyramid (convexHull ℝ (Set.range x ∪ G)) q = convexHull ℝ (Set.range x'' ∪ G) := by
      rw [pyramid_convexHull_eq, hrange_x'', insert_union]
    have hd2 : 2 ≤ Module.finrank ℝ E := hτ.two_le_finrank
    by_cases hlt : n + 1 ≤ Module.finrank ℝ E - 1
    · right
      exact isBoundaryPolytope_iff.mpr
        ⟨hD_poly, hD_ne, hD_dim, n + 1, by omega, hlt, x'', G, hx''P, hG_iter, hD_eq⟩
    · left
      have hcast : Module.finrank ℝ E = n + 1 := by omega
      let x₃ : Fin (Module.finrank ℝ E) → E := x'' ∘ Fin.cast hcast
      have hrange_x₃ : Set.range x₃ = Set.range x'' := by
        ext z; simp only [mem_range, Function.comp_apply, x₃]
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨Fin.cast hcast j, hj⟩,
          fun ⟨k, hk⟩ ↦ ⟨Fin.cast hcast.symm k, by simpa using hk⟩⟩
      exact isSimplex_of_mem_iteratedSubfacets_finrank (by omega) hP hPdim.2
        (hcast ▸ hG_iter) x₃ (by rw [hrange_x₃, hD_eq]) hD_dim

/-- Refining a $P$-boundary polytope `τ` at its canonical `vertexBarycenter τ` yields exclusively
simplices and $P$-boundary polytopes. -/
theorem IsBoundaryPolytope.isSimplex_or_isBoundaryPolytope_of_mem_facetLinking_barycenter
    {P τ D : Set E} (hτ : IsBoundaryPolytope P τ) (hP : IsPolytope P)
    (hPint : (interior P).Nonempty) (hD : D ∈ facetLinking (vertexBarycenter τ) τ) :
    IsSimplex D ∨ IsBoundaryPolytope P D :=
  hτ.isSimplex_or_isBoundaryPolytope_of_mem_facetLinking hP hPint
    (hτ.isPolytope.vertexBarycenter_mem_interior hτ.nonempty_interior) hD

/-- **Unified facet-linking closure**: for a convex polytope `P` with nonempty interior, if `C` is
either a simplex or a $P$-boundary polytope and `q ∈ interior C`, then every `D ∈ facetLinking q C`
is again either a simplex or a $P$-boundary polytope. -/
theorem isSimplex_or_isBoundaryPolytope_of_mem_facetLinking {P C D : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty) (hC : IsSimplex C ∨ IsBoundaryPolytope P C)
    {q : E} (hq : q ∈ interior C) (hD : D ∈ facetLinking q C) :
    IsSimplex D ∨ IsBoundaryPolytope P D :=
  hC.elim (fun hσ ↦ Or.inl (IsSimplex.isSimplex_of_mem_facetLinking hσ hq hD))
    fun hτ ↦ hτ.isSimplex_or_isBoundaryPolytope_of_mem_facetLinking hP hPint hq hD

/-- **Unified barycentric facet-linking closure**: for a convex polytope `P` with nonempty interior,
if `C` is either a simplex or a $P$-boundary polytope, then every
`D ∈ facetLinking (vertexBarycenter C) C` is again either a simplex or a $P$-boundary polytope. -/
theorem isSimplex_or_isBoundaryPolytope_of_mem_facetLinking_vertexBarycenter {P C D : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty) (hC : IsSimplex C ∨ IsBoundaryPolytope P C)
    (hD : D ∈ facetLinking (vertexBarycenter C) C) :
    IsSimplex D ∨ IsBoundaryPolytope P D :=
  hC.elim
    (fun hσ ↦ Or.inl (IsSimplex.isSimplex_of_mem_facetLinking hσ
      ((IsSimplex.isSimplicialPolytope hσ).isPolytope.vertexBarycenter_mem_interior
        hσ.nonempty_interior) hD))
    fun hτ ↦ hτ.isSimplex_or_isBoundaryPolytope_of_mem_facetLinking_barycenter hP hPint hD

end FacetLinkingClosureGeneral

section HyperrectangleShapes

/-- On `EuclideanSpace ℝ (Fin 2)`, facet-linking a hyperrectangle `euclideanBox l u` from any
interior point `p ∈ interior (euclideanBox l u)` yields exclusively `2`-simplices (triangles). -/
theorem isSimplex_of_mem_facetLinking_euclideanBox_fin_two {l u : Fin 2 → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ interior (euclideanBox l u))
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : D ∈ facetLinking p (euclideanBox l u)) :
    IsSimplex D :=
  isSimplex_of_mem_facetLinking_of_finrank_eq_two (by simp) (isPolytope_euclideanBox l u) hp hD

/-- For `1 ≤ d ≤ 2`, facet-linking a hyperrectangle `euclideanBox l u` in
`EuclideanSpace ℝ (Fin d)` from any `p ∈ interior (euclideanBox l u)` yields exclusively simplices.
-/
theorem isSimplex_of_mem_facetLinking_euclideanBox_of_le_two {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    {l u : Fin d → ℝ} {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior (euclideanBox l u))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : D ∈ facetLinking p (euclideanBox l u)) :
    IsSimplex D :=
  isSimplex_of_mem_facetLinking_of_finrank_le_two (by simpa using hd1) (by simpa using hd2)
    (isPolytope_euclideanBox l u) hp hD

private lemma ncard_extremePoints_coordSlice {d : ℕ} {l u : Fin d → ℝ}
    (hl : ∀ k : Fin d, l k < u k) {F : Set (EuclideanSpace ℝ (Fin d))}
    (hFace : IsFace (euclideanBox l u) F) (i : Fin d) {c : ℝ} (hc : c = l i ∨ c = u i)
    (hF_mem : ∀ x, x ∈ F ↔ x ∈ euclideanBox l u ∧ x.ofLp i = c) :
    (F.extremePoints ℝ).ncard = 2 ^ (d - 1) := by
  classical
  have hl_le : ∀ k : Fin d, l k ≤ u k := fun k ↦ (hl k).le
  let g : ({j : Fin d // j ≠ i} → Bool) → EuclideanSpace ℝ (Fin d) :=
    fun b ↦ WithLp.toLp 2 fun k ↦ if hk : k = i then c else if b ⟨k, hk⟩ then u k else l k
  have hrange : Set.range g = F.extremePoints ℝ := by
    rw [hFace.extremePoints_eq, extremePoints_euclideanBox hl_le]
    ext x
    simp only [mem_range, mem_inter_iff, mem_ofPred_eq, hF_mem, mem_euclideanBox_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨b, rfl⟩
      refine ⟨fun k ↦ ?_, ⟨fun k ↦ ?_, by simp [g]⟩⟩
      · dsimp [g]; split_ifs with hk hbk
        · exact hk ▸ hc
        · exact Or.inr rfl
        · exact Or.inl rfl
      · dsimp [g]; split_ifs with hk hbk
        · subst hk; rcases hc with rfl | rfl
          · exact ⟨le_rfl, hl_le k⟩
          · exact ⟨hl_le k, le_rfl⟩
        · exact ⟨hl_le k, le_rfl⟩
        · exact ⟨le_rfl, hl_le k⟩
    · rintro ⟨hex, -, hxi⟩
      refine ⟨fun j ↦ decide (x.ofLp j.1 = u j.1), ?_⟩
      ext k; dsimp [g]; split_ifs with hk hdec
      · exact hk ▸ hxi.symm
      · exact (of_decide_eq_true hdec).symm
      · rcases hex k with hlk | huk
        · exact hlk.symm
        · exact False.elim (hdec (decide_eq_true huk))
  have hinj : Function.Injective g := by
    intro b₁ b₂ heq
    ext ⟨k, hk⟩
    have hk_eq : (g b₁).ofLp k = (g b₂).ofLp k := congrFun (congrArg WithLp.ofLp heq) k
    simp only [g, hk, ↓reduceDIte] at hk_eq
    cases hb₁ : b₁ ⟨k, hk⟩ <;> cases hb₂ : b₂ ⟨k, hk⟩
    · rfl
    · simp only [hb₁, hb₂] at hk_eq; exact False.elim ((hl k).ne hk_eq)
    · simp only [hb₁, hb₂] at hk_eq; exact False.elim ((hl k).ne hk_eq.symm)
    · rfl
  have hcard_sub : Fintype.card {j : Fin d // j ≠ i} = d - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]; simp
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool, hcard_sub]

/-- Every facet `F ∈ facets (euclideanBox l u)` of a nondegenerate `d`-dimensional Euclidean
hyperrectangle (`∀ k : Fin d, l k < u k`) has `2 ^ (d - 1)` extreme points. -/
theorem ncard_extremePoints_of_mem_facets_euclideanBox {d : ℕ} {l u : Fin d → ℝ}
    (hl : ∀ k : Fin d, l k < u k) {F : Set (EuclideanSpace ℝ (Fin d))}
    (hF : F ∈ facets (euclideanBox l u)) :
    (F.extremePoints ℝ).ncard = 2 ^ (d - 1) := by
  have hFace : IsFace (euclideanBox l u) F := (isFacet_iff.mp (mem_facets_iff.mp hF)).1
  obtain ⟨i, rfl | rfl⟩ := (isFacet_euclideanBox_iff hl).mp (mem_facets_iff.mp hF)
  · exact ncard_extremePoints_coordSlice hl hFace i (Or.inl rfl)
      (fun _ ↦ mem_euclideanBoxLowerSlice_iff)
  · exact ncard_extremePoints_coordSlice hl hFace i (Or.inr rfl)
      (fun _ ↦ mem_euclideanBoxUpperSlice_iff)

/-- Every pyramid `D ∈ facetLinking p (euclideanBox l u)` over a facet of a nondegenerate
`d`-dimensional Euclidean hyperrectangle (`p ∈ interior (euclideanBox l u)`) has `2 ^ (d - 1) + 1`
extreme points. -/
theorem ncard_extremePoints_of_mem_facetLinking_euclideanBox {d : ℕ} {l u : Fin d → ℝ}
    (hl : ∀ k : Fin d, l k < u k) {p : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ interior (euclideanBox l u)) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : D ∈ facetLinking p (euclideanBox l u)) :
    (D.extremePoints ℝ).ncard = 2 ^ (d - 1) + 1 := by
  obtain ⟨F, hF, rfl⟩ := mem_facetLinking_iff.mp hD
  have hF' : IsFacet (euclideanBox l u) F := mem_facets_iff.mp hF
  rw [ncard_extremePoints_pyramid ((isPolytope_euclideanBox l u).of_isFace (isFacet_iff.mp hF').1)
    (isFacet_iff.mp hF').2.1 (hF'.notMem_affineSpan_of_mem_interior hp),
    ncard_extremePoints_of_mem_facets_euclideanBox hl hF]

private lemma lt_two_pow_pred_of_three_le {d : ℕ} (hd : 3 ≤ d) : d < 2 ^ (d - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 3 := ⟨d - 3, by omega⟩
  induction m with
  | zero => norm_num
  | succ k ih =>
    have ih' : k + 3 < 2 ^ (k + 2) := ih (by omega)
    change k + 4 < 2 ^ (k + 3)
    rw [Nat.pow_succ]
    omega

/-- **High-dimensional non-simplex pyramid theorem (`3 ≤ d`)**: for `3 ≤ d`,
`∀ i : Fin d, l i < u i`, and `p ∈ interior (euclideanBox l u)`, every cell
`D ∈ facetLinking p (euclideanBox l u)` is a `(euclideanBox l u)`-boundary polytope with
`2 ^ (d - 1) + 1 > d + 1` vertices and hence is **not** a simplex. -/
theorem isBoundaryPolytope_and_not_isSimplex_of_mem_facetLinking_euclideanBox {d : ℕ} (hd : 3 ≤ d)
    {l u : Fin d → ℝ} (hl : ∀ i : Fin d, l i < u i) {p : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ interior (euclideanBox l u)) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : D ∈ facetLinking p (euclideanBox l u)) :
    IsBoundaryPolytope (euclideanBox l u) D ∧ ¬ IsSimplex D := by
  have hb : IsBoundaryPolytope (euclideanBox l u) D := mem_boundaryPolytopes_iff.mp <|
    facetLinking_subset_boundaryPolytopes (by rw [finrank_euclideanSpace_fin]; omega)
      (isPolytope_euclideanBox l u) hp hD
  refine ⟨hb, fun hsimp ↦ ?_⟩
  have hcard1 := (hb.isPolytope.isSimplex_iff_ncard_extremePoints_eq_finrank_add_one
    hb.nonempty hb.affineDim_eq).mp hsimp
  rw [finrank_euclideanSpace_fin,
    ncard_extremePoints_of_mem_facetLinking_euclideanBox hl hp hD] at hcard1
  have hlt := lt_two_pow_pred_of_three_le hd
  omega

/-- **`3`-dimensional square-pyramid division theorem**: on `EuclideanSpace ℝ (Fin 3)`, for
`∀ i : Fin 3, l i < u i` and `p ∈ interior (euclideanBox l u)`, `facetLinking p (euclideanBox l u)`
consists of `6` square pyramids, each of which has `5` extreme points, satisfies
`IsBoundaryPolytope (euclideanBox l u) D`, and satisfies `¬ IsSimplex D`. -/
theorem isBoundaryPolytope_and_not_isSimplex_of_mem_facetLinking_fin_three {l u : Fin 3 → ℝ}
    (hl : ∀ i : Fin 3, l i < u i) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ interior (euclideanBox l u)) :
    (facetLinking p (euclideanBox l u)).ncard = 6 ∧
      ∀ D ∈ facetLinking p (euclideanBox l u),
        (D.extremePoints ℝ).ncard = 5 ∧
          IsBoundaryPolytope (euclideanBox l u) D ∧ ¬ IsSimplex D := by
  refine ⟨by rw [(isPolytope_euclideanBox l u).ncard_facetLinking_eq hp,
    ncard_facets_euclideanBox hl], fun D hD ↦ ⟨?_,
      isBoundaryPolytope_and_not_isSimplex_of_mem_facetLinking_euclideanBox le_rfl hl hp hD⟩⟩
  simpa using ncard_extremePoints_of_mem_facetLinking_euclideanBox hl hp hD

/-- No nondegenerate hyperrectangle `euclideanBox l u` (`∀ i : Fin d, l i < u i`) is a
`(euclideanBox l u)`-boundary polytope of itself, since every boundary polytope of
`euclideanBox l u` has at most `2 * d - 1` facets while `euclideanBox l u` has `2 * d` facets. -/
theorem not_isBoundaryPolytope_euclideanBox_self {d : ℕ} {l u : Fin d → ℝ}
    (hl : ∀ i : Fin d, l i < u i) :
    ¬ IsBoundaryPolytope (euclideanBox l u) (euclideanBox l u) := fun hPP ↦ by
  obtain ⟨n, _, F, hn1, hnd, _, _, hF, _, _, hcard⟩ :=
    hPP.exists_facets_eq_and_ncard_le (isPolytope_euclideanBox l u)
      (nonempty_interior_euclideanBox_iff.mpr hl)
  rw [finrank_euclideanSpace_fin] at hnd
  rw [ncard_facets_euclideanBox hl,
    ncard_facets_of_mem_iteratedSubfacets_euclideanBox hl (by omega) hF] at hcard
  omega

/-- Non-vacuity and non-tautology witness on `EuclideanSpace ℝ (Fin 3)` for `IsBoundaryPolytope`:
for `P = [0, 1]³`, there exists a full-dimensional polytope `D ⊆ P` satisfying
`IsBoundaryPolytope P D` and `¬ IsSimplex D` (a `5`-vertex square pyramid), while `P` itself is a
full-dimensional polytope satisfying `¬ IsBoundaryPolytope P P`. -/
theorem exists_isBoundaryPolytope_and_not_isBoundaryPolytope_fin_three :
    let P : Set (EuclideanSpace ℝ (Fin 3)) := euclideanBox 0 1
    (∃ D : Set (EuclideanSpace ℝ (Fin 3)), D ⊆ P ∧ IsBoundaryPolytope P D ∧ ¬ IsSimplex D) ∧
      (IsPolytope P ∧ (interior P).Nonempty ∧ ¬ IsBoundaryPolytope P P) := by
  intro P
  have hl : ∀ i : Fin 3, (0 : Fin 3 → ℝ) i < (1 : Fin 3 → ℝ) i := fun _ ↦ zero_lt_one
  let p₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun _ : Fin 3 ↦ (1 / 2 : ℝ)
  have hp : p₀ ∈ interior (euclideanBox 0 1) := by
    rw [interior_euclideanBox]; intro _; simp [p₀]; norm_num
  let D₀ : Set (EuclideanSpace ℝ (Fin 3)) := pyramid (euclideanBoxLowerSlice 0 1 0) p₀
  have hD₀ : D₀ ∈ facetLinking p₀ (euclideanBox 0 1) := mem_facetLinking_iff.mpr
    ⟨euclideanBoxLowerSlice 0 1 0,
      mem_facets_iff.mpr ((isFacet_euclideanBox_iff hl).mpr ⟨0, Or.inl rfl⟩), rfl⟩
  have hD₀_props := (isBoundaryPolytope_and_not_isSimplex_of_mem_facetLinking_fin_three hl hp).2
    D₀ hD₀
  exact ⟨⟨D₀, hD₀_props.2.1.subset (isPolytope_euclideanBox 0 1).convex, hD₀_props.2⟩,
    isPolytope_euclideanBox 0 1, ⟨p₀, hp⟩, not_isBoundaryPolytope_euclideanBox_self hl⟩

end HyperrectangleShapes

end Convex
