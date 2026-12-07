module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "An $O(N)$ Algorithm for
   Solving the Smallest Enclosing Sphere Problem in the Presence of Degeneracies",
   arXiv:2412.10120 (v1), https://arxiv.org/abs/2412.10120v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import Papers.arxiv_2412_10120.Defs

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.Independent
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Equivalence of Smallest Enclosing Spheres, Extreme-Point Inclusion, and Degeneracy Avoidance

This module formalizes the core convex-geometric equivalence, projection inclusion, and
lower-dimensional support theorems for Netzer Moriya's Smallest Enclosing Sphere (SES) framework
in $\mathbb{R}^3$, together with explicit counterexamples to several informal claims in the
compiled source, under standard Lean axioms:

1. **Equivalence of the SES for $P$ and $P_{ch}$**: restricting $P$ to its points on the
   topological frontier of $\mathrm{conv}(P)$ (`ses_step1_boundary_eq`) or removing any non-extreme
   point (`ses_sdiff_non_extreme`) preserves the unique SES center and radius; the SES of
   $P_{ch}$ encapsulates all of $P$ (`ses_step2_encapsulates`) and is its unique minimal enclosing
   sphere (`ses_step3_unique_minimal`, `ses_eq_ses_convexHullVertices`,
   `isSmallestEnclosingSphere_iff_convexHullVertices`).
2. **Inclusion $P_s \subseteq P_{ch}$, fiber preimages, and interior exclusion**: lexicographic
   maximization along any orthonormal frame triple selects a convex hull vertex
   (`lexMaxPoint_mem_convexHullVertices`), so every per-plane extreme set and the full projected
   subset $P_s$ lie inside $P_{ch}$ (`planeExtremePoints_subset_convexHullVertices`,
   `projectedSubset_subset_convexHullVertices`). Every 2D extreme point of a plane projection
   admits at least one vertex preimage in $P_{ch}$
   (`exists_vertex_preimage_of_mem_extremePoints_planeProj`), and every preimage in $P$ is a vertex
   when the projection is injective on $P$ (`forall_preimage_mem_convexHullVertices_of_injOn`).
   Raw coordinate extrema never lie in the interior of $\mathrm{conv}(P)$
   (`not_mem_interior_of_isPlaneCoordExtreme`, `mem_frontier_of_isPlaneCoordExtreme`).
3. **Degeneracy avoidance and lower-dimensional support reductions**: interior and non-extreme
   points are excluded from $P_s$ (`not_mem_projectedSubset_of_not_mem_convexHullVertices`,
   `not_mem_projectedSubset_of_mem_interior`), the SES center lies in the affine span of $P$
   (`sesCenter_mem_convexHullSet`, `sesCenter_mem_affineSpan`), and the SES is determined by a
   support subset $T \subseteq P_{ch}$ of at most $\mathrm{finrank}(\mathrm{vectorSpan}(P)) + 1$
   equidistant vertices containing the center in its convex hull
   (`exists_support_vertices_card_le_finrank_succ`), yielding at most $4$ vertices in $\mathbb{R}^3$
   (`exists_four_support_vertices_ses`), at most $3$ vertices in the coplanar case
   (`coplanar_exists_three_support_vertices_ses`), and at most $2$ vertices with midpoint center
   and half-diameter radius in the collinear case (`collinear_exists_two_support_vertices_ses`,
   `collinear_ses_eq_midpoint`).
4. **Compiled-source discrepancy counterexamples**: the five-point full-dimensional configuration
   `errataWitnessSet` with edge midpoint `errataMidpoint` demonstrates that a point of $P$ can
   simultaneously lie on the topological frontier of $\mathrm{conv}(P)$, maximize a raw coordinate
   functional, and project onto a 2D extreme point of $\mathrm{conv}(\pi(P))$ without belonging to
   $P_{ch}$.

## Main declarations

- `ses_step1_boundary_eq`, `ses_sdiff_non_extreme`, `ses_step2_encapsulates`,
  `ses_step3_unique_minimal`, `ses_eq_ses_convexHullVertices`,
  `isSmallestEnclosingSphere_iff_convexHullVertices`
- `lexMaxPoint_mem_convexHullVertices`, `planeExtremePoints_subset_convexHullVertices`,
  `projectedSubset_subset_convexHullVertices`,
  `exists_vertex_preimage_of_mem_extremePoints_planeProj`,
  `forall_preimage_mem_convexHullVertices_of_injOn`,
  `not_mem_interior_of_isPlaneCoordExtreme`, `mem_frontier_of_isPlaneCoordExtreme`
- `not_mem_projectedSubset_of_not_mem_convexHullVertices`,
  `not_mem_projectedSubset_of_mem_interior`,
  `sesCenter_mem_convexHullSet`, `sesCenter_mem_affineSpan`,
  `exists_support_vertices_card_le_finrank_succ`, `exists_four_support_vertices_ses`,
  `coplanar_exists_three_support_vertices_ses`, `collinear_exists_two_support_vertices_ses`,
  `collinear_ses_eq_midpoint`
- `errataMidpoint`, `errataMidpoint_def`, `errataWitnessSet`, `mem_errataWitnessSet`,
  `errataWitnessSet_nonempty`, `errataWitnessSet_interior_nonempty`,
  `errataMidpoint_mem_frontier`, `errataMidpoint_not_mem_convexHullVertices`,
  `errataMidpoint_maximizes_e1`, `errataMidpoint_proj_mem_extremePoints_xz`

## Source correspondence

Read against `main.tex` (`arXiv:2412.10120v1`):

- Section 2 (`\subsection{Degenerate Configurations and Challenges}`,
  `\subsubsection{1. Lower-Dimensional Handling}`):
  `coplanar_exists_three_support_vertices_ses`, `collinear_exists_two_support_vertices_ses`,
  `collinear_ses_eq_midpoint`.
- Section 4 (`\subsection{Theorem}`, `\subsection{Proof}`, Steps 1–3):
  `ses_step1_boundary_eq`, `ses_sdiff_non_extreme`, `ses_step2_encapsulates`,
  `ses_step3_unique_minimal`, `ses_eq_ses_convexHullVertices`,
  `isSmallestEnclosingSphere_iff_convexHullVertices`.
- Section 4 (`\subsection{Proof of $P_s \subseteq P_{ch}$}`):
  `lexMaxPoint_mem_convexHullVertices`, `planeExtremePoints_subset_convexHullVertices`,
  `projectedSubset_subset_convexHullVertices`,
  `exists_vertex_preimage_of_mem_extremePoints_planeProj`,
  `forall_preimage_mem_convexHullVertices_of_injOn`.
- Section 5 (`\section{Degeneracy Avoidance in the Reduced Problem Using $P_{ch}$}`):
  `sesCenter_mem_convexHullSet`, `sesCenter_mem_affineSpan`,
  `exists_support_vertices_card_le_finrank_succ`, `exists_four_support_vertices_ses`.
- Section 6.1 (`\paragraph{Analysis of Internal Points}`, Lemma 6):
  `not_mem_interior_of_isPlaneCoordExtreme`, `mem_frontier_of_isPlaneCoordExtreme`,
  `not_mem_projectedSubset_of_not_mem_convexHullVertices`,
  `not_mem_projectedSubset_of_mem_interior`.

## Formalization Notes

1. Section 3 (Definition 2) and Section 5 (`\subsection{Convex Hull Simplification}`) identify
   $P_{ch}$ with $\{p \in P \mid p \text{ lies on the boundary of } \mathrm{conv}(P)\}$: refuted
   on a full-dimensional 3D set by `errataWitnessSet_interior_nonempty`,
   `errataMidpoint_mem_frontier`, and `errataMidpoint_not_mem_convexHullVertices`.
2. Section 4 (`\subsection{Proof of $P_s \subseteq P_{ch}$}`, Step 2) and Section 6.1
   (`\subsubsection{Projections and Extreme Points}`) state that any point $p \in P$ projecting
   to an extreme point of $\mathrm{conv}(\pi_k(P))$, or maximizing a planar coordinate, lies in
   $P_{ch}$: refuted without fiber injectivity or lexicographic tie-breaking by
   `errataMidpoint_maximizes_e1`, `errataMidpoint_proj_mem_extremePoints_xz`, and
   `errataMidpoint_not_mem_convexHullVertices` (repaired by
   `exists_vertex_preimage_of_mem_extremePoints_planeProj`,
   `forall_preimage_mem_convexHullVertices_of_injOn`, and
   `projectedSubset_subset_convexHullVertices`).
-/

public section

open Set
open scoped Topology

namespace Papers.arxiv_2412_10120

/-! ### 1. Equivalence of the SES for $P$ and Its Convex Hull Vertices $P_{ch}$ -/

private lemma ses_eq_of_convexHullVertices_subset
    {P Q : Finset (EuclideanSpace ℝ (Fin 3))} (hP : P.Nonempty)
    (hsub₁ : convexHullVertices P ⊆ Q) (hsub₂ : Q ⊆ P) :
    ∃ hQ : Q.Nonempty,
      sesCenter Q hQ = sesCenter P hP ∧ sesRadius Q hQ = sesRadius P hP := by
  have hQ : Q.Nonempty := (convexHullVertices_nonempty hP).mono hsub₁
  have hconv_eq : convexHull ℝ (Q : Set (EuclideanSpace ℝ (Fin 3))) =
      convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 3))) := by
    refine Subset.antisymm (convexHull_mono (Finset.coe_subset.mpr hsub₂)) ?_
    calc
      convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 3)))
        = convexHullSet P := (convexHullSet_def P).symm
      _ = convexHull ℝ (convexHullVertices P : Set (EuclideanSpace ℝ (Fin 3))) :=
          (convexHull_convexHullVertices P).symm
      _ ⊆ convexHull ℝ (Q : Set (EuclideanSpace ℝ (Fin 3))) :=
          convexHull_mono (Finset.coe_subset.mpr hsub₁)
  let c := sesCenter P hP
  let r := sesRadius P hP
  have hsesP := isSmallestEnclosingSphere_sesCenter_sesRadius P hP
  rw [isSmallestEnclosingSphere_iff_isCircumcenter hP P.finite_toSet.isBounded] at hsesP
  obtain ⟨hcP, hrP⟩ := hsesP
  have hc_conv : Metric.IsCircumcenter (convexHull ℝ (Q : Set (EuclideanSpace ℝ (Fin 3)))) c := by
    rw [hconv_eq]
    exact (Metric.isCircumcenter_convexHull_iff P.finite_toSet.isBounded).mpr hcP
  have hcQ : Metric.IsCircumcenter (Q : Set (EuclideanSpace ℝ (Fin 3))) c :=
    (Metric.isCircumcenter_convexHull_iff Q.finite_toSet.isBounded).mp hc_conv
  have hrQ : r = Metric.circumradius (Q : Set (EuclideanSpace ℝ (Fin 3))) c := by
    calc
      r = Metric.circumradius (P : Set (EuclideanSpace ℝ (Fin 3))) c := hrP
      _ = Metric.circumradius (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 3)))) c :=
          (Metric.circumradius_convexHull P.finite_toSet.isBounded c).symm
      _ = Metric.circumradius (convexHull ℝ (Q : Set (EuclideanSpace ℝ (Fin 3)))) c := by
          rw [hconv_eq]
      _ = Metric.circumradius (Q : Set (EuclideanSpace ℝ (Fin 3))) c :=
          Metric.circumradius_convexHull Q.finite_toSet.isBounded c
  have hsesQ : IsSmallestEnclosingSphere (Q : Set (EuclideanSpace ℝ (Fin 3))) c r :=
    (isSmallestEnclosingSphere_iff_isCircumcenter hQ Q.finite_toSet.isBounded c r).mpr ⟨hcQ, hrQ⟩
  obtain ⟨hc_eq, hr_eq⟩ := eq_sesCenter_and_sesRadius_of_isSmallestEnclosingSphere hQ hsesQ
  exact ⟨hQ, hc_eq.symm, hr_eq.symm⟩

/-- Restricting `P` to its points lying on the topological frontier of `convexHullSet P` leaves
the Smallest Enclosing Sphere center and radius unchanged. -/
theorem ses_step1_boundary_eq (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty) :
    let P_bnd := @Finset.filter _ (· ∈ frontier (convexHullSet P)) (Classical.decPred _) P
    ∃ hP_bnd : P_bnd.Nonempty,
      sesCenter P hP = sesCenter P_bnd hP_bnd ∧ sesRadius P hP = sesRadius P_bnd hP_bnd := by
  classical
  intro P_bnd
  have hsub₁ : convexHullVertices P ⊆ P_bnd := by
    intro v hv
    exact Finset.mem_filter.mpr
      ⟨convexHullVertices_subset P hv, convexHullVertices_subset_frontier P hv⟩
  have hsub₂ : P_bnd ⊆ P := Finset.filter_subset _ P
  obtain ⟨hP_bnd, hc, hr⟩ := ses_eq_of_convexHullVertices_subset hP hsub₁ hsub₂
  exact ⟨hP_bnd, hc.symm, hr.symm⟩

/-- Removing any point `x ∉ convexHullVertices P` from `P` leaves a nonempty subset with the
exact same Smallest Enclosing Sphere center and radius. -/
theorem ses_sdiff_non_extreme (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ convexHullVertices P) :
    let P' := P.erase x
    ∃ hP' : P'.Nonempty,
      sesCenter P' hP' = sesCenter P hP ∧ sesRadius P' hP' = sesRadius P hP := by
  intro P'
  have hsub₁ : convexHullVertices P ⊆ P' := by
    intro v hv
    refine Finset.mem_erase.mpr ⟨?_, convexHullVertices_subset P hv⟩
    rintro rfl
    exact hx hv
  have hsub₂ : P' ⊆ P := Finset.erase_subset x P
  exact ses_eq_of_convexHullVertices_subset hP hsub₁ hsub₂

/-- The Smallest Enclosing Sphere of `convexHullVertices P` encapsulates every point of `P`. -/
theorem ses_step2_encapsulates (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty) :
    (P : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      Metric.closedBall (sesCenter (convexHullVertices P) (convexHullVertices_nonempty hP))
        (sesRadius (convexHullVertices P) (convexHullVertices_nonempty hP)) := by
  let hch := convexHullVertices_nonempty hP
  let c := sesCenter (convexHullVertices P) hch
  let r := sesRadius (convexHullVertices P) hch
  have hses := isSmallestEnclosingSphere_sesCenter_sesRadius (convexHullVertices P) hch
  rw [isSmallestEnclosingSphere_def] at hses
  obtain ⟨_, hdist, _⟩ := hses
  have hsub_ch : (convexHullVertices P : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      Metric.closedBall c r := by
    intro v hv
    exact Metric.mem_closedBall.mpr (hdist v hv)
  have hconv : convexHull ℝ (convexHullVertices P : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      Metric.closedBall c r :=
    convexHull_min hsub_ch (convex_closedBall c r)
  rw [convexHull_convexHullVertices P, convexHullSet_def] at hconv
  exact (subset_convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 3)))).trans hconv

/-- The Smallest Enclosing Sphere of `convexHullVertices P` is a Smallest Enclosing Sphere for the
full point set `P`. -/
theorem ses_step3_unique_minimal (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty) :
    IsSmallestEnclosingSphere (P : Set (EuclideanSpace ℝ (Fin 3)))
      (sesCenter (convexHullVertices P) (convexHullVertices_nonempty hP))
      (sesRadius (convexHullVertices P) (convexHullVertices_nonempty hP)) := by
  let hch := convexHullVertices_nonempty hP
  have hses := isSmallestEnclosingSphere_sesCenter_sesRadius (convexHullVertices P) hch
  rw [isSmallestEnclosingSphere_def] at hses
  obtain ⟨hr_nonneg, _, hmin⟩ := hses
  rw [isSmallestEnclosingSphere_def]
  refine ⟨hr_nonneg, fun x hx ↦ ?_, fun c' r' hr' hdist' ↦ ?_⟩
  · exact Metric.mem_closedBall.mp (ses_step2_encapsulates P hP hx)
  · exact hmin c' r' hr' fun v hv ↦ hdist' v (convexHullVertices_subset P hv)

/-- The canonical SES center and radius of `P` coincide with those of `convexHullVertices P`. -/
theorem ses_eq_ses_convexHullVertices (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty) :
    sesCenter P hP = sesCenter (convexHullVertices P) (convexHullVertices_nonempty hP) ∧
    sesRadius P hP = sesRadius (convexHullVertices P) (convexHullVertices_nonempty hP) := by
  obtain ⟨hc, hr⟩ :=
    eq_sesCenter_and_sesRadius_of_isSmallestEnclosingSphere hP (ses_step3_unique_minimal P hP)
  exact ⟨hc.symm, hr.symm⟩

/-- A closed ball `Metric.closedBall c r` is a Smallest Enclosing Sphere of `P` if and only if it
is a Smallest Enclosing Sphere of `convexHullVertices P`. -/
theorem isSmallestEnclosingSphere_iff_convexHullVertices
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    IsSmallestEnclosingSphere (P : Set (EuclideanSpace ℝ (Fin 3))) c r ↔
      IsSmallestEnclosingSphere (convexHullVertices P : Set (EuclideanSpace ℝ (Fin 3))) c r := by
  have henclose (c' : EuclideanSpace ℝ (Fin 3)) (r' : ℝ) (hr' : 0 ≤ r') :
      (∀ x ∈ (P : Set (EuclideanSpace ℝ (Fin 3))), dist x c' ≤ r') ↔
        ∀ x ∈ (convexHullVertices P : Set (EuclideanSpace ℝ (Fin 3))), dist x c' ≤ r' := by
    refine ⟨fun h x hx ↦ h x (convexHullVertices_subset P hx), fun h x hx ↦ ?_⟩
    have hsub : (convexHullVertices P : Set (EuclideanSpace ℝ (Fin 3))) ⊆
        Metric.closedBall c' r' := fun v hv ↦ Metric.mem_closedBall.mpr (h v hv)
    have hconv : convexHull ℝ (convexHullVertices P : Set (EuclideanSpace ℝ (Fin 3))) ⊆
        Metric.closedBall c' r' := convexHull_min hsub (convex_closedBall c' r')
    rw [convexHull_convexHullVertices P, convexHullSet_def] at hconv
    exact Metric.mem_closedBall.mp (hconv (subset_convexHull ℝ _ hx))
  simp only [isSmallestEnclosingSphere_def]
  constructor
  · rintro ⟨hr, hdist, hmin⟩
    exact ⟨hr, (henclose c r hr).mp hdist,
      fun c' r' hr' h' ↦ hmin c' r' hr' ((henclose c' r' hr').mpr h')⟩
  · rintro ⟨hr, hdist, hmin⟩
    exact ⟨hr, (henclose c r hr).mpr hdist,
      fun c' r' hr' h' ↦ hmin c' r' hr' ((henclose c' r' hr').mp h')⟩

/-! ### 2. Inclusion $P_s \subseteq P_{ch}$, Fiber Preimages, and Interior Exclusion -/

private lemma inner_le_of_mem_convexHullSet
    {P : Finset (EuclideanSpace ℝ (Fin 3))} {w x : EuclideanSpace ℝ (Fin 3)}
    (hmax : ∀ q ∈ P, inner ℝ q w ≤ inner ℝ x w)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ convexHullSet P) :
    inner ℝ y w ≤ inner ℝ x w := by
  obtain ⟨c, hc_nonneg, hc_sum, hc_eq⟩ := (mem_convexHullSet_iff_exists_sum P y).mp hy
  rw [← hc_eq, sum_inner]
  calc
    ∑ q ∈ P, inner ℝ (c q • q) w
      = ∑ q ∈ P, c q * inner ℝ q w := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [real_inner_smul_left]
    _ ≤ ∑ q ∈ P, c q * inner ℝ x w := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          exact mul_le_mul_of_nonneg_left (hmax q hq) (hc_nonneg q hq)
    _ = (∑ q ∈ P, c q) * inner ℝ x w := (Finset.sum_mul P c _).symm
    _ = inner ℝ x w := by rw [hc_sum, one_mul]

private lemma eq_of_combo_le
    {a b u v x : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hu : u ≤ x) (hv : v ≤ x) (hcomb : a * u + b * v = x) :
    u = x ∧ v = x := by
  have h1 : a * (x - u) + b * (x - v) = 0 := by
    calc
      a * (x - u) + b * (x - v)
        = (a + b) * x - (a * u + b * v) := by ring
      _ = 0 := by rw [hab, one_mul, hcomb, sub_self]
  have ha0 : 0 ≤ a * (x - u) := mul_nonneg ha.le (sub_nonneg.mpr hu)
  have hb0 : 0 ≤ b * (x - v) := mul_nonneg hb.le (sub_nonneg.mpr hv)
  have hau : a * (x - u) = 0 := by linarith
  have hbv : b * (x - v) = 0 := by linarith
  have hxu : x - u = 0 := (mul_eq_zero.mp hau).resolve_left ha.ne'
  have hxv : x - v = 0 := (mul_eq_zero.mp hbv).resolve_left hb.ne'
  exact ⟨by linarith, by linarith⟩

private lemma inner_le_of_eq_on_support
    {P : Finset (EuclideanSpace ℝ (Fin 3))} {u₁ u₂ x y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ convexHullSet P)
    (h1_le : ∀ q ∈ P, inner ℝ q u₁ ≤ inner ℝ x u₁)
    (h1_eq : inner ℝ y u₁ = inner ℝ x u₁)
    (h2_le : ∀ q ∈ P, inner ℝ q u₁ = inner ℝ x u₁ → inner ℝ q u₂ ≤ inner ℝ x u₂) :
    inner ℝ y u₂ ≤ inner ℝ x u₂ := by
  obtain ⟨c, hc_nonneg, hc_sum, hc_eq⟩ := (mem_convexHullSet_iff_exists_sum P y).mp hy
  have hsum1 : ∑ q ∈ P, c q * (inner ℝ x u₁ - inner ℝ q u₁) = 0 := by
    calc
      ∑ q ∈ P, c q * (inner ℝ x u₁ - inner ℝ q u₁)
        = (∑ q ∈ P, c q) * inner ℝ x u₁ - ∑ q ∈ P, inner ℝ (c q • q) u₁ := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, real_inner_smul_left]
      _ = inner ℝ x u₁ - inner ℝ y u₁ := by
            rw [hc_sum, one_mul, ← sum_inner, hc_eq]
      _ = 0 := by rw [h1_eq, sub_self]
  have hsupp : ∀ q ∈ P, c q ≠ 0 → inner ℝ q u₁ = inner ℝ x u₁ := by
    intro q hq hcq
    have hterm : c q * (inner ℝ x u₁ - inner ℝ q u₁) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r hr ↦
        mul_nonneg (hc_nonneg r hr) (sub_nonneg.mpr (h1_le r hr))).mp hsum1 q hq
    have hdiff := (mul_eq_zero.mp hterm).resolve_left hcq
    linarith
  rw [← hc_eq, sum_inner]
  calc
    ∑ q ∈ P, inner ℝ (c q • q) u₂
      = ∑ q ∈ P, c q * inner ℝ q u₂ := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [real_inner_smul_left]
    _ ≤ ∑ q ∈ P, c q * inner ℝ x u₂ := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          by_cases hcq : c q = 0
          · simp [hcq]
          · exact mul_le_mul_of_nonneg_left (h2_le q hq (hsupp q hq hcq)) (hc_nonneg q hq)
    _ = (∑ q ∈ P, c q) * inner ℝ x u₂ := (Finset.sum_mul P c _).symm
    _ = inner ℝ x u₂ := by rw [hc_sum, one_mul]

private lemma inner_le_third_of_eq_on_support
    {P : Finset (EuclideanSpace ℝ (Fin 3))} {u₁ u₂ u₃ x y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ convexHullSet P)
    (h1_le : ∀ q ∈ P, inner ℝ q u₁ ≤ inner ℝ x u₁)
    (h1_eq : inner ℝ y u₁ = inner ℝ x u₁)
    (h2_le : ∀ q ∈ P, inner ℝ q u₁ = inner ℝ x u₁ → inner ℝ q u₂ ≤ inner ℝ x u₂)
    (h2_eq : inner ℝ y u₂ = inner ℝ x u₂)
    (h3_le : ∀ q ∈ P, inner ℝ q u₁ = inner ℝ x u₁ → inner ℝ q u₂ = inner ℝ x u₂ →
      inner ℝ q u₃ ≤ inner ℝ x u₃) :
    inner ℝ y u₃ ≤ inner ℝ x u₃ := by
  obtain ⟨c, hc_nonneg, hc_sum, hc_eq⟩ := (mem_convexHullSet_iff_exists_sum P y).mp hy
  have hsum1 : ∑ q ∈ P, c q * (inner ℝ x u₁ - inner ℝ q u₁) = 0 := by
    calc
      ∑ q ∈ P, c q * (inner ℝ x u₁ - inner ℝ q u₁)
        = (∑ q ∈ P, c q) * inner ℝ x u₁ - ∑ q ∈ P, inner ℝ (c q • q) u₁ := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, real_inner_smul_left]
      _ = inner ℝ x u₁ - inner ℝ y u₁ := by
            rw [hc_sum, one_mul, ← sum_inner, hc_eq]
      _ = 0 := by rw [h1_eq, sub_self]
  have hsupp1 : ∀ q ∈ P, c q ≠ 0 → inner ℝ q u₁ = inner ℝ x u₁ := by
    intro q hq hcq
    have hterm : c q * (inner ℝ x u₁ - inner ℝ q u₁) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r hr ↦
        mul_nonneg (hc_nonneg r hr) (sub_nonneg.mpr (h1_le r hr))).mp hsum1 q hq
    have hdiff := (mul_eq_zero.mp hterm).resolve_left hcq
    linarith
  have hsum2 : ∑ q ∈ P, c q * (inner ℝ x u₂ - inner ℝ q u₂) = 0 := by
    calc
      ∑ q ∈ P, c q * (inner ℝ x u₂ - inner ℝ q u₂)
        = (∑ q ∈ P, c q) * inner ℝ x u₂ - ∑ q ∈ P, inner ℝ (c q • q) u₂ := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, real_inner_smul_left]
      _ = inner ℝ x u₂ - inner ℝ y u₂ := by
            rw [hc_sum, one_mul, ← sum_inner, hc_eq]
      _ = 0 := by rw [h2_eq, sub_self]
  have hsupp2 : ∀ q ∈ P, c q ≠ 0 → inner ℝ q u₂ = inner ℝ x u₂ := by
    intro q hq hcq
    have hterm : c q * (inner ℝ x u₂ - inner ℝ q u₂) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r hr ↦ by
        by_cases hcr : c r = 0
        · simp [hcr]
        · exact mul_nonneg (hc_nonneg r hr)
            (sub_nonneg.mpr (h2_le r hr (hsupp1 r hr hcr)))).mp hsum2 q hq
    have hdiff := (mul_eq_zero.mp hterm).resolve_left hcq
    linarith
  rw [← hc_eq, sum_inner]
  calc
    ∑ q ∈ P, inner ℝ (c q • q) u₃
      = ∑ q ∈ P, c q * inner ℝ q u₃ := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [real_inner_smul_left]
    _ ≤ ∑ q ∈ P, c q * inner ℝ x u₃ := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          by_cases hcq : c q = 0
          · simp [hcq]
          · exact mul_le_mul_of_nonneg_left
              (h3_le q hq (hsupp1 q hq hcq) (hsupp2 q hq hcq)) (hc_nonneg q hq)
    _ = (∑ q ∈ P, c q) * inner ℝ x u₃ := (Finset.sum_mul P c _).symm
    _ = inner ℝ x u₃ := by rw [hc_sum, one_mul]

/-- For any orthonormal triple `(u, v, n)` in `EuclideanSpace ℝ (Fin 3)`, the lexicographic
maximizer `lexMaxPoint P hP (frameLexKey u v n)` belongs to `convexHullVertices P`. -/
theorem lexMaxPoint_mem_convexHullVertices
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    (u v n : EuclideanSpace ℝ (Fin 3))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hn : ‖n‖ = 1)
    (huv : inner ℝ u v = 0) (hun : inner ℝ u n = 0) (hvn : inner ℝ v n = 0) :
    lexMaxPoint P hP (frameLexKey u v n) ∈ convexHullVertices P := by
  let f : PlaneFrame := ⟨u, v, n, hu, hv, hn, huv, hun, hvn⟩
  let x := lexMaxPoint P hP (frameLexKey u v n)
  rw [mem_convexHullVertices_iff]
  refine ⟨lexMaxPoint_mem P hP _, ?_⟩
  rw [mem_extremePoints_iff_left]
  have hx_hull : x ∈ convexHullSet P :=
    (convexHullSet_def P).symm ▸ subset_convexHull ℝ _ (lexMaxPoint_mem P hP _)
  refine ⟨hx_hull, ?_⟩
  rintro y hy z hz ⟨a, b, ha, hb, hab, hcomb⟩
  have hlex : ∀ q ∈ P, frameLexKey u v n q ≤ frameLexKey u v n x :=
    fun q hq ↦ lexMaxPoint_le P hP (frameLexKey u v n) hq
  have hu_le : ∀ q ∈ P, inner ℝ q u ≤ inner ℝ x u := fun q hq ↦ by
    simpa only [ofLex_frameLexKey_fst] using Prod.Lex.monotone_fst _ _ (hlex q hq)
  have hu_comb : a * inner ℝ y u + b * inner ℝ z u = inner ℝ x u := by
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, hcomb]
  obtain ⟨hyu, hzu⟩ := eq_of_combo_le ha hb hab
    (inner_le_of_mem_convexHullSet hu_le hy)
    (inner_le_of_mem_convexHullSet hu_le hz) hu_comb
  have hv_le : ∀ q ∈ P, inner ℝ q u = inner ℝ x u → inner ℝ q v ≤ inner ℝ x v := by
    intro q hq hqu
    have hq_lex := hlex q hq
    rw [frameLexKey_def, frameLexKey_def, Prod.Lex.le_iff] at hq_lex
    rcases hq_lex with hlt | ⟨_, h23⟩
    · exact absurd hqu (ne_of_lt hlt)
    · exact Prod.Lex.monotone_fst _ _ h23
  have hv_comb : a * inner ℝ y v + b * inner ℝ z v = inner ℝ x v := by
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, hcomb]
  obtain ⟨hyv, hzv⟩ := eq_of_combo_le ha hb hab
    (inner_le_of_eq_on_support hy hu_le hyu hv_le)
    (inner_le_of_eq_on_support hz hu_le hzu hv_le) hv_comb
  have hn_le : ∀ q ∈ P, inner ℝ q u = inner ℝ x u → inner ℝ q v = inner ℝ x v →
      inner ℝ q n ≤ inner ℝ x n := by
    intro q hq hqu hqv
    have hq_lex := hlex q hq
    rw [frameLexKey_def, frameLexKey_def, Prod.Lex.le_iff] at hq_lex
    rcases hq_lex with hlt | ⟨_, h23⟩
    · exact absurd hqu (ne_of_lt hlt)
    · rw [Prod.Lex.le_iff] at h23
      rcases h23 with hlt | ⟨_, h3⟩
      · exact absurd hqv (ne_of_lt hlt)
      · exact h3
  have hn_comb : a * inner ℝ y n + b * inner ℝ z n = inner ℝ x n := by
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, hcomb]
  obtain ⟨hyn, _⟩ := eq_of_combo_le ha hb hab
    (inner_le_third_of_eq_on_support hy hu_le hyu hv_le hyv hn_le)
    (inner_le_third_of_eq_on_support hz hu_le hzu hv_le hzv hn_le) hn_comb
  exact f.coord_injective hyu hyv hyn

/-- Every extreme point selected for a single plane frame `f` is a vertex of `convexHullSet P`. -/
theorem planeExtremePoints_subset_convexHullVertices
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty) (f : PlaneFrame) :
    planeExtremePoints P hP f ⊆ convexHullVertices P := by
  intro p hp
  rw [mem_planeExtremePoints] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact lexMaxPoint_mem_convexHullVertices P hP f.u f.v f.n
      f.norm_u f.norm_v f.norm_n f.inner_uv f.inner_un f.inner_vn
  · exact lexMaxPoint_mem_convexHullVertices P hP (-f.u) (-f.v) (-f.n)
      (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)
  · exact lexMaxPoint_mem_convexHullVertices P hP f.v f.u f.n
      f.norm_v f.norm_u f.norm_n f.inner_vu f.inner_vn f.inner_un
  · exact lexMaxPoint_mem_convexHullVertices P hP (-f.v) (-f.u) (-f.n)
      (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)

/-- The union $P_s$ of extreme points selected across any family of $K$ plane frames is a subset
of the convex hull vertex set $P_{ch}$. -/
theorem projectedSubset_subset_convexHullVertices
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    (K : ℕ) (F : Fin K → PlaneFrame) :
    projectedSubset P hP K F ⊆ convexHullVertices P := by
  intro p hp
  rw [mem_projectedSubset] at hp
  obtain ⟨k, hk⟩ := hp
  exact planeExtremePoints_subset_convexHullVertices P hP (F k) hk

/-- Every extreme point `y` of the convex hull of the projected point cloud `planeProj f '' P`
has at least one preimage `p ∈ convexHullVertices P` in the 3D vertex set $P_{ch}$. -/
theorem exists_vertex_preimage_of_mem_extremePoints_planeProj
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (f : PlaneFrame)
    {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈
      (convexHull ℝ (planeProj f '' (P : Set (EuclideanSpace ℝ (Fin 3))))).extremePoints ℝ) :
    ∃ p ∈ convexHullVertices P, planeProj f p = y := by
  have hconv : convexHull ℝ (planeProj f '' (P : Set (EuclideanSpace ℝ (Fin 3)))) =
      convexHull ℝ (planeProj f '' (convexHullVertices P : Set (EuclideanSpace ℝ (Fin 3)))) := by
    rw [← image_convexHull_planeProj f, ← convexHullSet_def,
      ← convexHull_convexHullVertices P, image_convexHull_planeProj f]
  rw [hconv] at hy
  obtain ⟨p, hp, hpy⟩ := extremePoints_convexHull_subset hy
  exact ⟨p, Finset.mem_coe.mp hp, hpy⟩

/-- If `planeProj f` is injective on `P`, then every point `p ∈ P` projecting to an extreme
point of `convexHull ℝ (planeProj f '' P)` belongs to `convexHullVertices P`. -/
theorem forall_preimage_mem_convexHullVertices_of_injOn
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (f : PlaneFrame)
    (hinj : Set.InjOn (planeProj f) (P : Set (EuclideanSpace ℝ (Fin 3))))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ P)
    (hproj : planeProj f p ∈
      (convexHull ℝ (planeProj f '' (P : Set (EuclideanSpace ℝ (Fin 3))))).extremePoints ℝ) :
    p ∈ convexHullVertices P := by
  obtain ⟨q, hq, hqp⟩ := exists_vertex_preimage_of_mem_extremePoints_planeProj P f hproj
  have heq : q = p := hinj (Finset.mem_coe.mpr (convexHullVertices_subset P hq))
    (Finset.mem_coe.mpr hp) hqp
  rwa [← heq]

private lemma not_mem_interior_of_inner_le
    {P : Finset (EuclideanSpace ℝ (Fin 3))} {w p : EuclideanSpace ℝ (Fin 3)}
    (hw : ‖w‖ = 1) (hmax : ∀ q ∈ P, inner ℝ q w ≤ inner ℝ p w) :
    p ∉ interior (convexHullSet P) := by
  intro hp_int
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp_int)
  let p' := p + (ε / 2) • w
  have hp'_ball : p' ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, dist_eq_norm, show p' - p = (ε / 2) • w by simp [p'],
      norm_smul, Real.norm_of_nonneg (by positivity), hw, mul_one]
    linarith
  have hp'_le : inner ℝ p' w ≤ inner ℝ p w :=
    inner_le_of_mem_convexHullSet hmax (hball hp'_ball)
  have hp'_gt : inner ℝ p w < inner ℝ p' w := by
    have hw_inner : inner ℝ w w = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
    calc
      inner ℝ p w < inner ℝ p w + ε / 2 := by linarith
      _ = inner ℝ p w + (ε / 2) * inner ℝ w w := by rw [hw_inner, mul_one]
      _ = inner ℝ p' w := by simp [p', inner_add_left, real_inner_smul_left]
  linarith

/-- No raw planar coordinate extremum `IsPlaneCoordExtreme P f p` can lie in the topological
interior of `convexHullSet P`. -/
theorem not_mem_interior_of_isPlaneCoordExtreme
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (f : PlaneFrame)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : IsPlaneCoordExtreme P f p) :
    p ∉ interior (convexHullSet P) := by
  rw [isPlaneCoordExtreme_def] at hp
  rcases hp with ⟨_, h | h | h | h⟩
  · exact not_mem_interior_of_inner_le f.norm_u h
  · refine not_mem_interior_of_inner_le (w := -f.u) (by simp) fun q hq ↦ ?_
    simpa [inner_neg_right] using h q hq
  · exact not_mem_interior_of_inner_le f.norm_v h
  · refine not_mem_interior_of_inner_le (w := -f.v) (by simp) fun q hq ↦ ?_
    simpa [inner_neg_right] using h q hq

/-- Every raw planar coordinate extremum `IsPlaneCoordExtreme P f p` lies on the topological
frontier of `convexHullSet P`. -/
theorem mem_frontier_of_isPlaneCoordExtreme
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (f : PlaneFrame)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : IsPlaneCoordExtreme P f p) :
    p ∈ frontier (convexHullSet P) := by
  have hpP : p ∈ P := (isPlaneCoordExtreme_def P f p).mp hp |>.1
  have hp_hull : p ∈ convexHullSet P := (convexHullSet_def P).symm ▸ subset_convexHull ℝ _ hpP
  exact ⟨subset_closure hp_hull, not_mem_interior_of_isPlaneCoordExtreme P f hp⟩

/-! ### 3. Degeneracy Avoidance and Lower-Dimensional Support Reductions -/

/-- Any point `p ∉ convexHullVertices P` is excluded from the projected subset
`projectedSubset`. -/
theorem not_mem_projectedSubset_of_not_mem_convexHullVertices
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    (K : ℕ) (F : Fin K → PlaneFrame)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ convexHullVertices P) :
    p ∉ projectedSubset P hP K F :=
  fun hp_sub ↦ hp (projectedSubset_subset_convexHullVertices P hP K F hp_sub)

/-- Any point lying strictly in the interior of `convexHullSet P` is excluded from the projected
subset `projectedSubset`. -/
theorem not_mem_projectedSubset_of_mem_interior
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    (K : ℕ) (F : Fin K → PlaneFrame)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ interior (convexHullSet P)) :
    p ∉ projectedSubset P hP K F := by
  refine not_mem_projectedSubset_of_not_mem_convexHullVertices P hP K F fun hp_ch ↦ ?_
  exact (convexHullVertices_subset_frontier P hp_ch).2 hp

/-- The unique SES center of a nonempty finite set `P` lies in `convexHullSet P`. -/
theorem sesCenter_mem_convexHullSet (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty) :
    sesCenter P hP ∈ convexHullSet P := by
  have hses := isSmallestEnclosingSphere_sesCenter_sesRadius P hP
  rw [isSmallestEnclosingSphere_iff_isCircumcenter hP P.finite_toSet.isBounded] at hses
  have hceq : sesCenter P hP = Metric.circumcenter hP P.finite_toSet.isBounded :=
    Metric.eq_circumcenter_of_isCircumcenter hP P.finite_toSet.isBounded hses.1
  have hcl : sesCenter P hP ∈ closure (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 3)))) := by
    rw [hceq]
    exact Metric.circumcenter_mem_closure_convexHull hP P.finite_toSet.isBounded
  have hcomp : IsCompact (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 3)))) :=
    P.finite_toSet.isCompact.convexHull
  rwa [hcomp.isClosed.closure_eq, ← convexHullSet_def] at hcl

/-- The unique SES center of a nonempty finite set `P` lies in the affine span of `P`. -/
theorem sesCenter_mem_affineSpan (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty) :
    sesCenter P hP ∈ affineSpan ℝ (P : Set (EuclideanSpace ℝ (Fin 3))) :=
  convexHull_subset_affineSpan (P : Set (EuclideanSpace ℝ (Fin 3)))
    ((convexHullSet_def P) ▸ sesCenter_mem_convexHullSet P hP)

/-- Every nonempty finite set `P` in `EuclideanSpace ℝ (Fin 3)` admits a nonempty support subset
`T ⊆ convexHullVertices P` of size at most `Module.finrank ℝ (vectorSpan ℝ (P : Set _)) + 1`
such that every point of `T` lies on the SES boundary, `sesCenter P hP ∈ convexHullSet T`, and
`T` has the exact same SES center and radius as `P`. -/
theorem exists_support_vertices_card_le_finrank_succ
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty) :
    ∃ (T : Finset (EuclideanSpace ℝ (Fin 3))) (hT : T.Nonempty),
      T ⊆ convexHullVertices P ∧
      T.card ≤ Module.finrank ℝ (vectorSpan ℝ (P : Set (EuclideanSpace ℝ (Fin 3)))) + 1 ∧
      (∀ t ∈ T, dist (sesCenter P hP) t = sesRadius P hP) ∧
      sesCenter P hP ∈ convexHullSet T ∧
      sesCenter T hT = sesCenter P hP ∧
      sesRadius T hT = sesRadius P hP := by
  classical
  let P_ch := convexHullVertices P
  have hP_ch : P_ch.Nonempty := convexHullVertices_nonempty hP
  obtain ⟨hc_eq_ch, hr_eq_ch⟩ := ses_eq_ses_convexHullVertices P hP
  let c := sesCenter P hP
  let R := sesRadius P hP
  have hses_ch := isSmallestEnclosingSphere_sesCenter_sesRadius P_ch hP_ch
  rw [← hc_eq_ch, ← hr_eq_ch,
    isSmallestEnclosingSphere_iff_isCircumcenter hP_ch P_ch.finite_toSet.isBounded] at hses_ch
  obtain ⟨hc_circ, hr_rad⟩ := hses_ch
  let S := Metric.circumcenterContactSet (P_ch : Set (EuclideanSpace ℝ (Fin 3))) c
  have hc_mem_conv : c ∈ convexHull ℝ S :=
    (Metric.isCircumcenter_iff_mem_convexHull_circumcenterContactSet
      hP_ch P_ch.finite_toSet.isCompact).mp hc_circ
  obtain ⟨ι, hι, z, w, hzS, haff, hw_pos, hw_sum, hsum_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hc_mem_conv
  have hι_ne : Nonempty ι := by
    by_contra! h_emp
    simp at hw_sum
  let T : Finset (EuclideanSpace ℝ (Fin 3)) := Finset.univ.image z
  have hT : T.Nonempty := by
    obtain ⟨i₀⟩ := hι_ne
    exact ⟨z i₀, Finset.mem_image_of_mem z (Finset.mem_univ i₀)⟩
  have hT_sub : T ⊆ convexHullVertices P := by
    intro t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_coe.mp (hzS (mem_range_self i)).1
  have hT_card :
      T.card ≤ Module.finrank ℝ (vectorSpan ℝ (P : Set (EuclideanSpace ℝ (Fin 3)))) + 1 := by
    have h1 : T.card ≤ Fintype.card ι := Finset.card_image_le.trans (by simp)
    have h2 : Fintype.card ι ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range z)) + 1 :=
      haff.card_le_finrank_succ
    have hrange_sub : Set.range z ⊆ (P : Set (EuclideanSpace ℝ (Fin 3))) := by
      rintro _ ⟨i, rfl⟩
      exact Finset.mem_coe.mpr (convexHullVertices_subset P (hT_sub (Finset.mem_image_of_mem z
        (Finset.mem_univ i))))
    have h3 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤
        Module.finrank ℝ (vectorSpan ℝ (P : Set (EuclideanSpace ℝ (Fin 3)))) :=
      Submodule.finrank_mono (vectorSpan_mono ℝ hrange_sub)
    omega
  have hT_dist : ∀ t ∈ T, dist c t = R := by
    intro t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht
    exact (hzS (mem_range_self i)).2.trans hr_rad.symm
  have hc_mem_T : c ∈ convexHullSet T := by
    rw [convexHullSet_def, ← hsum_eq]
    have hcm : Finset.univ.centerMass w z = ∑ i : ι, w i • z i :=
      Finset.centerMass_eq_of_sum_1 _ _ hw_sum
    rw [← hcm]
    exact Finset.centerMass_mem_convexHull Finset.univ (fun i _ ↦ (hw_pos i).le)
      (by rw [hw_sum]; exact zero_lt_one)
      (fun i _ ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem z (Finset.mem_univ i)))
  have hrad_T : Metric.circumradius (T : Set (EuclideanSpace ℝ (Fin 3))) c = R := by
    refine le_antisymm ?_ ?_
    · exact Metric.circumradius_le hT fun t ht ↦ (hT_dist t ht).le
    · obtain ⟨t₀, ht₀⟩ := hT
      calc
        R = dist c t₀ := (hT_dist t₀ ht₀).symm
        _ ≤ Metric.circumradius (T : Set (EuclideanSpace ℝ (Fin 3))) c :=
            Metric.dist_le_circumradius T.finite_toSet.isBounded ht₀ c
  have hT_sub_contact : (T : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      Metric.circumcenterContactSet (T : Set (EuclideanSpace ℝ (Fin 3))) c := by
    intro t ht
    exact ⟨ht, (hT_dist t (Finset.mem_coe.mp ht)).trans hrad_T.symm⟩
  have hc_mem_contact_T :
      c ∈ convexHull ℝ (Metric.circumcenterContactSet (T : Set (EuclideanSpace ℝ (Fin 3))) c) :=
    convexHull_mono hT_sub_contact ((convexHullSet_def T) ▸ hc_mem_T)
  have hc_eq_circ_T : c = Metric.circumcenter hT T.finite_toSet.isBounded :=
    (Metric.eq_circumcenter_iff_mem_convexHull_circumcenterContactSet
      hT T.finite_toSet.isCompact).mpr hc_mem_contact_T
  have hc_circ_T : Metric.IsCircumcenter (T : Set (EuclideanSpace ℝ (Fin 3))) c := by
    rw [hc_eq_circ_T]
    exact Metric.isCircumcenter_circumcenter hT T.finite_toSet.isBounded
  have hsesT : IsSmallestEnclosingSphere (T : Set (EuclideanSpace ℝ (Fin 3))) c R :=
    (isSmallestEnclosingSphere_iff_isCircumcenter hT T.finite_toSet.isBounded c R).mpr
      ⟨hc_circ_T, hrad_T.symm⟩
  obtain ⟨hcT, hrT⟩ := eq_sesCenter_and_sesRadius_of_isSmallestEnclosingSphere hT hsesT
  exact ⟨T, hT, hT_sub, hT_card, hT_dist, hc_mem_T, hcT.symm, hrT.symm⟩

/-- In `EuclideanSpace ℝ (Fin 3)`, the Smallest Enclosing Sphere of any nonempty finite set `P`
is determined by at most `4` boundary vertices in `convexHullVertices P`. -/
theorem exists_four_support_vertices_ses
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty) :
    ∃ (T : Finset (EuclideanSpace ℝ (Fin 3))) (hT : T.Nonempty),
      T ⊆ convexHullVertices P ∧
      T.card ≤ 4 ∧
      (∀ t ∈ T, dist (sesCenter P hP) t = sesRadius P hP) ∧
      sesCenter P hP ∈ convexHullSet T ∧
      sesCenter T hT = sesCenter P hP ∧
      sesRadius T hT = sesRadius P hP := by
  obtain ⟨T, hT, hsub, hcard, hdist, hmem, hc, hr⟩ :=
    exists_support_vertices_card_le_finrank_succ P hP
  have hdim : Module.finrank ℝ (vectorSpan ℝ (P : Set (EuclideanSpace ℝ (Fin 3)))) ≤ 3 := by
    simpa [finrank_euclideanSpace_fin] using
      Submodule.finrank_le (vectorSpan ℝ (P : Set (EuclideanSpace ℝ (Fin 3))))
  exact ⟨T, hT, hsub, hcard.trans (by omega), hdist, hmem, hc, hr⟩

/-- When `P` is coplanar (`Module.finrank ℝ (vectorSpan ℝ (P : Set _)) ≤ 2`), its Smallest
Enclosing Sphere is determined by at most `3` vertices in `convexHullVertices P`. -/
theorem coplanar_exists_three_support_vertices_ses
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    (hcoplanar : Module.finrank ℝ (vectorSpan ℝ (P : Set (EuclideanSpace ℝ (Fin 3)))) ≤ 2) :
    ∃ (T : Finset (EuclideanSpace ℝ (Fin 3))) (hT : T.Nonempty),
      T ⊆ convexHullVertices P ∧
      T.card ≤ 3 ∧
      (∀ t ∈ T, dist (sesCenter P hP) t = sesRadius P hP) ∧
      sesCenter P hP ∈ convexHullSet T ∧
      sesCenter T hT = sesCenter P hP ∧
      sesRadius T hT = sesRadius P hP := by
  obtain ⟨T, hT, hsub, hcard, hdist, hmem, hc, hr⟩ :=
    exists_support_vertices_card_le_finrank_succ P hP
  exact ⟨T, hT, hsub, hcard.trans (by omega), hdist, hmem, hc, hr⟩

/-- When `P` is collinear (`Module.finrank ℝ (vectorSpan ℝ (P : Set _)) ≤ 1`), its Smallest
Enclosing Sphere is determined by at most `2` vertices in `convexHullVertices P`. -/
theorem collinear_exists_two_support_vertices_ses
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    (hcollinear : Module.finrank ℝ (vectorSpan ℝ (P : Set (EuclideanSpace ℝ (Fin 3)))) ≤ 1) :
    ∃ (T : Finset (EuclideanSpace ℝ (Fin 3))) (hT : T.Nonempty),
      T ⊆ convexHullVertices P ∧
      T.card ≤ 2 ∧
      (∀ t ∈ T, dist (sesCenter P hP) t = sesRadius P hP) ∧
      sesCenter P hP ∈ convexHullSet T ∧
      sesCenter T hT = sesCenter P hP ∧
      sesRadius T hT = sesRadius P hP := by
  obtain ⟨T, hT, hsub, hcard, hdist, hmem, hc, hr⟩ :=
    exists_support_vertices_card_le_finrank_succ P hP
  exact ⟨T, hT, hsub, hcard.trans (by omega), hdist, hmem, hc, hr⟩

/-- When `P` is collinear (`Module.finrank ℝ (vectorSpan ℝ (P : Set _)) ≤ 1`), its Smallest
Enclosing Sphere center is the midpoint of two vertices `a, b ∈ convexHullVertices P` and its
radius is `dist a b / 2`. -/
theorem collinear_ses_eq_midpoint
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    (hcollinear : Module.finrank ℝ (vectorSpan ℝ (P : Set (EuclideanSpace ℝ (Fin 3)))) ≤ 1) :
    ∃ a ∈ convexHullVertices P, ∃ b ∈ convexHullVertices P,
      sesCenter P hP = midpoint ℝ a b ∧ sesRadius P hP = dist a b / 2 := by
  obtain ⟨T, hT, hsub, hcard, hdist, hmem, _, _⟩ :=
    collinear_exists_two_support_vertices_ses P hP hcollinear
  have h1 : 1 ≤ T.card := Finset.one_le_card.mpr hT
  have hcases : T.card = 1 ∨ T.card = 2 := by omega
  rcases hcases with hcard1 | hcard2
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard1
    have ha_ch : a ∈ convexHullVertices P := hsub (Finset.mem_singleton_self a)
    have hc_eq : sesCenter P hP = a := by
      have hmem' : sesCenter P hP ∈ convexHull ℝ ({a} : Set (EuclideanSpace ℝ (Fin 3))) := by
        simpa [convexHullSet_def] using hmem
      rwa [convexHull_singleton, Set.mem_singleton_iff] at hmem'
    have hr_eq : sesRadius P hP = 0 := by
      rw [← hdist a (Finset.mem_singleton_self a), hc_eq, dist_self]
    refine ⟨a, ha_ch, a, ha_ch, ?_, ?_⟩
    · rw [hc_eq, midpoint_self]
    · rw [hr_eq, dist_self, zero_div]
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard2
    have ha_T : a ∈ ({a, b} : Finset (EuclideanSpace ℝ (Fin 3))) := by simp
    have hb_T : b ∈ ({a, b} : Finset (EuclideanSpace ℝ (Fin 3))) := by simp
    have ha_ch : a ∈ convexHullVertices P := hsub ha_T
    have hb_ch : b ∈ convexHullVertices P := hsub hb_T
    obtain ⟨w, hw_nonneg, hw_sum, hw_eq⟩ := (mem_convexHullSet_iff_exists_sum {a, b} _).mp hmem
    rw [Finset.sum_pair hab] at hw_sum hw_eq
    have hwa_nonneg : 0 ≤ w a := hw_nonneg a ha_T
    have hwb_nonneg : 0 ≤ w b := hw_nonneg b hb_T
    have hca_vec : sesCenter P hP - a = w b • (b - a) := by
      calc
        sesCenter P hP - a
          = (w a • a + w b • b) - (w a + w b) • a := by rw [hw_eq, hw_sum, one_smul]
        _ = w b • (b - a) := by rw [add_smul, smul_sub]; abel
    have hcb_vec : sesCenter P hP - b = w a • (a - b) := by
      calc
        sesCenter P hP - b
          = (w a • a + w b • b) - (w a + w b) • b := by rw [hw_eq, hw_sum, one_smul]
        _ = w a • (a - b) := by rw [add_smul, smul_sub]; abel
    have hda : sesRadius P hP = w b * dist a b := by
      rw [← hdist a ha_T, dist_eq_norm, hca_vec, norm_smul, Real.norm_of_nonneg hwb_nonneg,
        dist_eq_norm, norm_sub_rev]
    have hdb : sesRadius P hP = w a * dist a b := by
      rw [← hdist b hb_T, dist_eq_norm, hcb_vec, norm_smul, Real.norm_of_nonneg hwa_nonneg,
        dist_eq_norm]
    have hd_ne : dist a b ≠ 0 := dist_ne_zero.mpr hab
    have hw_eq_ab : w a = w b := mul_right_cancel₀ hd_ne (hdb.symm.trans hda)
    have hwa : w a = 1 / 2 := by linarith
    have hwb : w b = 1 / 2 := by linarith
    refine ⟨a, ha_ch, b, hb_ch, ?_, ?_⟩
    · rw [← hw_eq, hwa, hwb, midpoint_eq_smul_add, invOf_eq_inv, one_div, smul_add]
    · rw [hda, hwb]
      ring

/-! ### 4. Compiled-Source Discrepancy Counterexamples -/

/-- The edge midpoint `(1, 0, 0)` of the segment between `(1, 1, 0)` and `(1, -1, 0)` in
`errataWitnessSet`. -/
noncomputable def errataMidpoint : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 0, 0]

/-- Definitional unfolding of `errataMidpoint`. -/
theorem errataMidpoint_def :
    errataMidpoint = (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3)) := by
  rfl

/-- Coordinate evaluation of `errataMidpoint`. -/
@[simp]
theorem errataMidpoint_apply (i : Fin 3) : errataMidpoint i = ![1, 0, 0] i := by
  rfl

/-- Five-point full-dimensional configuration in `EuclideanSpace ℝ (Fin 3)` consisting of the
non-degenerate tetrahedron `{(0, 0, 0), (0, 0, 1), (1, 1, 0), (1, -1, 0)}` together with the edge
midpoint `errataMidpoint = (1, 0, 0)`. -/
noncomputable def errataWitnessSet : Finset (EuclideanSpace ℝ (Fin 3)) := by
  classical
  exact {
    WithLp.toLp 2 ![0, 0, 0],
    WithLp.toLp 2 ![0, 0, 1],
    WithLp.toLp 2 ![1, 1, 0],
    WithLp.toLp 2 ![1, -1, 0],
    errataMidpoint
  }

/-- Membership characterization for `errataWitnessSet`. -/
@[simp]
theorem mem_errataWitnessSet (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ errataWitnessSet ↔
      p = WithLp.toLp 2 ![0, 0, 0] ∨
      p = WithLp.toLp 2 ![0, 0, 1] ∨
      p = WithLp.toLp 2 ![1, 1, 0] ∨
      p = WithLp.toLp 2 ![1, -1, 0] ∨
      p = errataMidpoint := by
  classical
  unfold errataWitnessSet
  simp only [Finset.mem_insert, Finset.mem_singleton]

/-- `errataWitnessSet` is nonempty. -/
theorem errataWitnessSet_nonempty : errataWitnessSet.Nonempty := by
  refine ⟨errataMidpoint, ?_⟩
  simp

/-- The convex hull of `errataWitnessSet` has nonempty topological interior in `ℝ³` (i.e. it is
a non-degenerate 3-dimensional polytope). -/
theorem errataWitnessSet_interior_nonempty :
    (interior (convexHullSet errataWitnessSet)).Nonempty := by
  let p₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 0]
  let p₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  let p₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
  let p₃ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -1, 0]
  let U : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x | 0 < x 2 ∧ 0 < x 0 + x 1 ∧ 0 < x 0 - x 1 ∧ x 0 + x 2 < 1}
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 3)).continuous
  have hc2 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous
  have hU_open : IsOpen U := by
    have hU_eq : U =
        {x | 0 < x 2} ∩ ({x | 0 < x 0 + x 1} ∩ ({x | 0 < x 0 - x 1} ∩ {x | x 0 + x 2 < 1})) := by
      ext x; simp [U]
    rw [hU_eq]
    exact (isOpen_lt continuous_const hc2).inter
      ((isOpen_lt continuous_const (hc0.add hc1)).inter
        ((isOpen_lt continuous_const (hc0.sub hc1)).inter
          (isOpen_lt (hc0.add hc2) continuous_const)))
  have hU_sub : U ⊆ convexHullSet errataWitnessSet := by
    intro x ⟨hx2, hx01, hx01', hx02⟩
    let pts : Fin 4 → EuclideanSpace ℝ (Fin 3) := ![p₀, p₁, p₂, p₃]
    let wts : Fin 4 → ℝ := ![1 - x 0 - x 2, x 2, (x 0 + x 1) / 2, (x 0 - x 1) / 2]
    have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ wts i := by
      intro i _
      fin_cases i <;> dsimp [wts] <;> linarith
    have hw_sum : ∑ i : Fin 4, wts i = 1 := by
      rw [Fin.sum_univ_four]
      dsimp [wts]
      ring
    have hpts_mem : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
        pts i ∈ (errataWitnessSet : Set (EuclideanSpace ℝ (Fin 3))) := by
      intro i _
      fin_cases i <;> simp [pts, p₀, p₁, p₂, p₃]
    have hcm : Finset.univ.centerMass wts pts = x := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
      ext i
      fin_cases i <;>
        simp [Fin.sum_univ_four, wts, pts, p₀, p₁, p₂, p₃] <;>
        ring
    rw [convexHullSet_def, ← hcm]
    exact Finset.centerMass_mem_convexHull Finset.univ hw_nn
      (by rw [hw_sum]; exact zero_lt_one) hpts_mem
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, 0, 1 / 4]
  have hx₀U : x₀ ∈ U := by
    dsimp [U, x₀]
    norm_num
  exact ⟨x₀, interior_maximal hU_sub hU_open hx₀U⟩

private lemma inner_xyFrame_u (q : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ q xyFrame.u = q 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [xyFrame_u_apply]

/-- `errataMidpoint` maximizes the `xyFrame.u` coordinate over all points of `errataWitnessSet`. -/
theorem errataMidpoint_maximizes_e1 :
    ∀ q ∈ errataWitnessSet, inner ℝ q xyFrame.u ≤ inner ℝ errataMidpoint xyFrame.u := by
  intro q hq
  rw [inner_xyFrame_u, inner_xyFrame_u]
  simp only [errataMidpoint_apply, Matrix.cons_val_zero]
  rw [mem_errataWitnessSet] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- `errataMidpoint` lies on the topological frontier of `convexHullSet errataWitnessSet`. -/
theorem errataMidpoint_mem_frontier :
    errataMidpoint ∈ frontier (convexHullSet errataWitnessSet) := by
  refine mem_frontier_of_isPlaneCoordExtreme errataWitnessSet xyFrame ?_
  rw [isPlaneCoordExtreme_def]
  exact ⟨by simp, Or.inl errataMidpoint_maximizes_e1⟩

/-- `errataMidpoint` is NOT an extreme vertex in `convexHullVertices errataWitnessSet`, since it
is the strict midpoint of `(1, 1, 0)` and `(1, -1, 0)`. -/
theorem errataMidpoint_not_mem_convexHullVertices :
    errataMidpoint ∉ convexHullVertices errataWitnessSet := by
  intro hmem
  rw [mem_convexHullVertices_iff, mem_extremePoints_iff_left] at hmem
  let p₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
  let p₃ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -1, 0]
  have hp₂_mem : p₂ ∈ errataWitnessSet := by
    rw [mem_errataWitnessSet]
    exact Or.inr (Or.inr (Or.inl rfl))
  have hp₃_mem : p₃ ∈ errataWitnessSet := by
    rw [mem_errataWitnessSet]
    exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hp₂ : p₂ ∈ convexHullSet errataWitnessSet :=
    (convexHullSet_def errataWitnessSet).symm ▸ subset_convexHull ℝ _ hp₂_mem
  have hp₃ : p₃ ∈ convexHullSet errataWitnessSet :=
    (convexHullSet_def errataWitnessSet).symm ▸ subset_convexHull ℝ _ hp₃_mem
  have hmid : (1 / 2 : ℝ) • p₂ + (1 / 2 : ℝ) • p₃ = errataMidpoint := by
    ext i
    fin_cases i <;> simp [p₂, p₃, errataMidpoint]; norm_num
  have heq : p₂ = errataMidpoint :=
    hmem.2.2 p₂ hp₂ p₃ hp₃ ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hmid⟩
  have h1 := congrFun (congrArg WithLp.ofLp heq) 1
  simp [errataMidpoint, p₂] at h1

private lemma inner_xzFrame_u (q : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ q xzFrame.u = q 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [xzFrame_u_apply]

private lemma inner_xzFrame_v (q : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ q xzFrame.v = q 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [xzFrame_v_apply]

/-- The 2D `xz`-plane projection `planeProj xzFrame errataMidpoint = (1, 0)` is an extreme point
of `convexHull ℝ (planeProj xzFrame '' errataWitnessSet)`, even though `errataMidpoint` is not in
`convexHullVertices errataWitnessSet`. -/
theorem errataMidpoint_proj_mem_extremePoints_xz :
    planeProj xzFrame errataMidpoint ∈
      (convexHull ℝ
        (planeProj xzFrame '' (errataWitnessSet : Set (EuclideanSpace ℝ (Fin 3))))).extremePoints
        ℝ := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    planeProj xzFrame '' (errataWitnessSet : Set (EuclideanSpace ℝ (Fin 3)))
  let y₀ : EuclideanSpace ℝ (Fin 2) := planeProj xzFrame errataMidpoint
  have hy₀_0 : y₀ 0 = 1 := by
    simp [y₀, planeProj_zero_coord, inner_xzFrame_u, errataMidpoint]
  have hy₀_1 : y₀ 1 = 0 := by
    simp [y₀, planeProj_one_coord, inner_xzFrame_v, errataMidpoint]
  have hS_bounds : ∀ z ∈ S, z 0 ≤ 1 ∧ 0 ≤ z 1 ∧ z 0 + z 1 ≤ 1 := by
    rintro z ⟨q, hq, rfl⟩
    have hq' : q ∈ errataWitnessSet := Finset.mem_coe.mp hq
    simp only [planeProj_zero_coord, planeProj_one_coord, inner_xzFrame_u, inner_xzFrame_v]
    rw [mem_errataWitnessSet] at hq'
    rcases hq' with rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨?_, ?_, ?_⟩ <;> norm_num
  have hconv_0 : ∀ z ∈ convexHull ℝ S, z 0 ≤ 1 := by
    have hconv_set : Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | z 0 ≤ 1} :=
      (convex_Iic (1 : ℝ)).linear_preimage (EuclideanSpace.proj (0 : Fin 2)).toLinearMap
    exact convexHull_min (fun z hz ↦ (hS_bounds z hz).1) hconv_set
  have hconv_1 : ∀ z ∈ convexHull ℝ S, 0 ≤ z 1 := by
    have hconv_set : Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 1} :=
      (convex_Ici (0 : ℝ)).linear_preimage (EuclideanSpace.proj (1 : Fin 2)).toLinearMap
    exact convexHull_min (fun z hz ↦ (hS_bounds z hz).2.1) hconv_set
  have hconv_sum : ∀ z ∈ convexHull ℝ S, z 0 + z 1 ≤ 1 := by
    have hconv_set : Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | z 0 + z 1 ≤ 1} :=
      (convex_Iic (1 : ℝ)).linear_preimage
        ((EuclideanSpace.proj (0 : Fin 2)).toLinearMap +
          (EuclideanSpace.proj (1 : Fin 2)).toLinearMap)
    exact convexHull_min (fun z hz ↦ (hS_bounds z hz).2.2) hconv_set
  rw [mem_extremePoints_iff_left]
  refine ⟨subset_convexHull ℝ S ⟨errataMidpoint, by simp, rfl⟩, ?_⟩
  rintro z₁ hz₁ z₂ hz₂ ⟨a, b, ha, hb, hab, hcomb⟩
  have h0_comb : a * z₁ 0 + b * z₂ 0 = 1 := by
    have h := congrFun (congrArg WithLp.ofLp hcomb) 0
    change a * z₁ 0 + b * z₂ 0 = y₀ 0 at h
    linarith
  obtain ⟨hz₁_0, _⟩ := eq_of_combo_le ha hb hab (hconv_0 z₁ hz₁) (hconv_0 z₂ hz₂) h0_comb
  have hz₁_1 : z₁ 1 = 0 := by
    have hle := hconv_sum z₁ hz₁
    have hge := hconv_1 z₁ hz₁
    linarith
  ext i
  fin_cases i
  · exact hz₁_0.trans hy₀_0.symm
  · exact hz₁_1.trans hy₀_1.symm

end Papers.arxiv_2412_10120
