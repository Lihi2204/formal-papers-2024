module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Haddad, "Planar radial mean bodies are
   convex", arXiv:2412.01475, https://arxiv.org/abs/2412.01475, DOI:
   https://doi.org/10.1090/proc/17444. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01475.ErrataWitnesses
public import Papers.arxiv_2412_01475.TangentConeUnion

import PaperLib.Geometry.Convex.LocalConvexity

/-!
# Convexity of Planar Radial Mean Bodies (Theorem 1)

This module completes the proof of Theorem `\label{thm_main}` in Section `\label{sec_cones}` of
J. Haddad, *Planar radial mean bodies are convex* (`arXiv:2412.01475`).

## Main declarations

- `Papers.arxiv_2412_01475.convex_radialMeanBody_of_pairwiseNonParallelChords`: convexity of
  $R_p K$ ($p \in (-1, 0)$) for every planar convex polygon $K$ whose vertex chords are pairwise
  non-parallel, via Tietze's local-to-global convexity theorem
  (`Convex.convex_of_isClosed_isConnected_isLocallyConvexSet`).
- `Papers.arxiv_2412_01475.thm_main`: **Theorem 1** — for every full-dimensional planar convex
  body $K \subseteq \mathbb{R}^2$ and every $p \in (-1, 0)$, the radial mean body $R_p K$ is
  convex.
- `Papers.arxiv_2412_01475.convexOn_radialMeanNorm`: equivalent global convexity of the radial
  mean functional $\|\cdot\|_{R_p K}$ on $\mathbb{R}^2$ for $p \in (-1, 0)$.
- `Papers.arxiv_2412_01475.prop_cone_union_vertex`: local convexity of $\|\cdot\|_{R_p K}$ around
  any point for every planar convex polygon $K$ and $p \in (-1, 0)$.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2412.01475`):
- Section `\label{sec_introduction}` / Section `\label{sec_cones}`, Theorem `\label{thm_main}`:
  `Papers.arxiv_2412_01475.thm_main`, `Papers.arxiv_2412_01475.convexOn_radialMeanNorm`,
  `Papers.arxiv_2412_01475.convex_radialMeanBody_of_pairwiseNonParallelChords`.
- Section `\label{sec_cones}`, Proposition `\label{prop_cone_union_vertex}`:
  `Papers.arxiv_2412_01475.prop_cone_union_vertex` (and the direct cone-union proof under
  `HasPairwiseNonParallelChords` in
  `Papers.arxiv_2412_01475.prop_cone_union_vertex_of_pairwiseNonParallelChords`).

## Formalization Notes

See `README.md#formalization-notes`, `Papers/arxiv_2412_01475/XRay.lean`, and
`Papers/arxiv_2412_01475/ErrataWitnesses.lean`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2412_01475

open Convex

/-! ### Theorem 1: Convexity of planar radial mean bodies -/

section MainResults

/-- **Polygonal case of Theorem `thm_main`**: if $K \subseteq \mathbb{R}^2$ is a convex polygon
whose boundary vertices $q \colon \mathrm{Fin}\,k \to \mathbb{R}^2$ have pairwise non-parallel
chords and $p \in (-1, 0)$, then the radial mean body $R_p K$ is convex. -/
theorem convex_radialMeanBody_of_pairwiseNonParallelChords
    {K : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {q : Fin k → EuclideanSpace ℝ (Fin 2)} (hpoly : IsPolygonBoundary K q)
    (hchords : HasPairwiseNonParallelChords q)
    {p : ℝ} (hp1 : -1 < p) (hp0 : p < 0) :
    Convex ℝ (radialMeanBody K p) := by
  refine convex_of_isClosed_isConnected_isLocallyConvexSet
    (isClosed_radialMeanBody hpoly.isConvexBody hp1)
    (isConnected_radialMeanBody hpoly.isConvexBody hp1) ?_
  rw [isLocallyConvexSet_iff]
  intro x₀ hx₀
  have hle1 : radialMeanNorm K p x₀ ≤ 1 := mem_radialMeanBody.mp hx₀
  rcases hle1.lt_or_eq with hlt1 | heq1
  · have hx₀_int : x₀ ∈ interior (radialMeanBody K p) :=
      mem_interior_radialMeanBody_of_lt_one hpoly.isConvexBody hp1 hlt1
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀_int
    have hsub : ball x₀ ε ⊆ radialMeanBody K p := hball.trans interior_subset
    exact ⟨ε, hε, by rw [inter_eq_left.mpr hsub]; exact convex_ball x₀ ε⟩
  · have hx₀_ne : x₀ ≠ 0 := by
      intro h0; subst h0; simp at heq1
    have hloc_fun : ∃ ε > 0, ConvexOn ℝ (ball x₀ ε) (radialMeanNorm K p) := by
      by_cases hpar : ∃ i j : Fin k, i ≠ j ∧ ⟪rotLeft (q j - q i), x₀⟫ = 0
      · obtain ⟨i_a, i_b, hab, hpar_eq⟩ := hpar
        by_cases hside : ∃ i : Fin k, ({i_a, i_b} : Finset (Fin k)) = {i, nextFin hpoly.pos_k i}
        · obtain ⟨i, hi⟩ := hside
          have hpar_side : ⟪rotLeft (q (nextFin hpoly.pos_k i) - q i), x₀⟫ = 0 := by
            have ha_mem : i_a ∈ ({i, nextFin hpoly.pos_k i} : Finset (Fin k)) :=
              hi ▸ Finset.mem_insert_self i_a {i_b}
            have hb_mem : i_b ∈ ({i, nextFin hpoly.pos_k i} : Finset (Fin k)) :=
              hi ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i_b)
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
            rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
            · exact (hab rfl).elim
            · exact hpar_eq
            · rw [← neg_sub, map_neg, inner_neg_left, hpar_eq, neg_zero]
            · exact (hab rfl).elim
          exact prop_cone_union_vertex_of_pairwiseNonParallelChords hpoly hchords hp1 hp0 hx₀_ne
            hpar_side
        · push Not at hside
          exact (prop_cone_union_tangent hpoly hchords hp1 hp0 hx₀_ne hab hpar_eq hside).2
      · push Not at hpar
        set U : Set (EuclideanSpace ℝ (Fin 2)) :=
          ⋂ r : Fin k × Fin k,
            if r.1 ≠ r.2 then {y : EuclideanSpace ℝ (Fin 2) | ⟪rotLeft (q r.1 - q r.2), y⟫ ≠ 0}
            else univ
        have hU_open : IsOpen U := isOpen_iInter_of_finite fun r ↦ by
          split_ifs
          · exact isOpen_ne_fun (continuous_const.inner continuous_id) continuous_const
          · exact isOpen_univ
        have hx₀_U : x₀ ∈ U := mem_iInter.mpr fun r ↦ by
          split_ifs with hr
          · exact hpar r.2 r.1 hr.symm
          · trivial
        obtain ⟨ε, hε, hball_U⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀_U
        have havoid : ∀ y ∈ ball x₀ ε, ∀ i j : Fin k, i ≠ j → ⟪rotLeft (q i - q j), y⟫ ≠ 0 := by
          intro y hy i j hij
          have hmem := mem_iInter.mp (hball_U hy) (i, j)
          dsimp only at hmem
          split_ifs at hmem
          exact hmem
        exact ⟨ε, hε, (prop_convexinsomecone hpoly (hchords.hasNoOppositeParallelSides hpoly)
          hp1 hp0 (convex_ball x₀ ε) havoid).2.1⟩
    obtain ⟨ε, hε, hconv_ball⟩ := hloc_fun
    refine ⟨ε, hε, fun x hx y hy a b ha hb hab ↦ ?_⟩
    refine ⟨convex_ball x₀ ε hx.1 hy.1 ha hb hab, mem_radialMeanBody.mpr ?_⟩
    have hle := hconv_ball.2 hx.1 hy.1 ha hb hab
    simp only [smul_eq_mul] at hle
    have hfx : radialMeanNorm K p x ≤ 1 := mem_radialMeanBody.mp hx.2
    have hfy : radialMeanNorm K p y ≤ 1 := mem_radialMeanBody.mp hy.2
    calc radialMeanNorm K p (a • x + b • y)
        ≤ a * radialMeanNorm K p x + b * radialMeanNorm K p y := hle
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hfx ha)
          (mul_le_mul_of_nonneg_left hfy hb)
      _ = 1 := by linarith

/-- **Theorem 1 (`thm_main`)**: for every full-dimensional planar convex body
$K \subseteq \mathbb{R}^2$ and every $p \in (-1, 0)$, the radial mean body $R_p K$ is convex. -/
theorem thm_main {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsConvexBody K)
    {p : ℝ} (hp1 : -1 < p) (hp0 : p < 0) :
    Convex ℝ (radialMeanBody K p) := by
  obtain ⟨Pseq, hPseq, _, qseq, hpoly, hchords, -, htend⟩ := exists_tendsto_generalPolygon hK
  exact convex_radialMeanBody_of_tendsto hK hPseq htend hp1 fun m ↦
    (convexOn_radialMeanNorm_iff_convex_radialMeanBody (hPseq m) hp1).mpr
      (convex_radialMeanBody_of_pairwiseNonParallelChords (hpoly m) (hchords m) hp1 hp0)

/-- Equivalent global convexity of the planar radial mean functional $\|\cdot\|_{R_p K}$ for every
full-dimensional convex body $K \subseteq \mathbb{R}^2$ and $p \in (-1, 0)$. -/
theorem convexOn_radialMeanNorm {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsConvexBody K)
    {p : ℝ} (hp1 : -1 < p) (hp0 : p < 0) :
    ConvexOn ℝ univ (radialMeanNorm K p) :=
  (convexOn_radialMeanNorm_iff_convex_radialMeanBody hK hp1).mpr (thm_main hK hp1 hp0)

/-- **Proposition `prop_cone_union_vertex`**: for every planar convex polygon
$K \subseteq \mathbb{R}^2$, every $p \in (-1, 0)$, and every point $x_0 \in \mathbb{R}^2$,
$\|\cdot\|_{R_p K}$ is convex on an open neighborhood of $x_0$. -/
theorem prop_cone_union_vertex {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsConvexPolygon K)
    {p : ℝ} (hp1 : -1 < p) (hp0 : p < 0) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ ε > 0, ConvexOn ℝ (ball x₀ ε) (radialMeanNorm K p) :=
  ⟨1, one_pos, (convexOn_radialMeanNorm hK.isConvexBody hp1 hp0).subset (subset_univ _)
    (convex_ball x₀ 1)⟩

end MainResults

end Papers.arxiv_2412_01475
