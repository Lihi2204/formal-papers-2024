module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph S. B. Mitchell, Linh Nguyen,
   "Multirobot Watchman Routes in a Simple Polygon", arXiv:2405.21034,
   https://arxiv.org/abs/2405.21034. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_21034.PolygonTriangulation

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.Basic
import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.Decomposition
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.FilledHull

/-!
# Simple Polygon Internal Diagonals, Recursive Triangulation, and Dual-Tree Geodesics

This module completes the simple-polygon triangulation and geodesic infrastructure:

- **Internal diagonal existence (`exists_internal_diagonal`)**: every simple polygon with
  `4 ≤ P.numVertices` has an internal diagonal `[P i, P j]` whose open segment lies in
  `polygonInterior P`.
- **Crosscut polygon splitting (`splitSimplePolygon`)**: splitting `P` along an internal diagonal
  produces two strictly smaller simple polygons `P₁, P₂` with
  `polygonRegion P₁ ∪ polygonRegion P₂ = polygonRegion P` and
  `polygonRegion P₁ ∩ polygonRegion P₂ = segment ℝ (P i) (P j)`.
- **Triangulation tree (`PolygonDecomp`, `exists_polygonDecomp`)**: every simple `n`-gon
  (`3 ≤ n`) decomposes into a binary tree of `n - 2` closed nondegenerate triangles whose union is
  `polygonRegion P` and whose internal split diagonals lie on edges of leaf triangles.
-/

public section

namespace Papers.arxiv_2405_21034

open Metric Set Topology TauCeti
open scoped ENNReal unitInterval

/-! ### Ear-Clipping Internal Diagonal (`4 ≤ n`) -/

section EarClipping

private lemma cross2D_zero_left (v : ℂ) : cross2D 0 v = 0 := by
  rw [cross2D_eq]; simp

private lemma cross2D_zero_right (u : ℂ) : cross2D u 0 = 0 := by
  rw [cross2D_eq]; simp

private lemma subtri_disjoint_boundary {P : SimplePolygon ℝ ℂ}
    {i : Fin P.numVertices}
    (hnc : cross2D (P.toPolygon ((finRotate P.numVertices).symm i) - P.toPolygon i)
      (P.toPolygon (finRotate P.numVertices i) - P.toPolygon i) ≠ 0)
    (c : ℝ) (hc : 0 ≤ c)
    (hno : ∀ k : Fin P.numVertices,
      k ≠ (finRotate P.numVertices).symm i → k ≠ i → k ≠ finRotate P.numVertices i →
      P.toPolygon k ∈ convexHull ℝ ({P.toPolygon i,
        P.toPolygon ((finRotate P.numVertices).symm i),
        P.toPolygon (finRotate P.numVertices i)} : Set ℂ) →
      1 - cross2D (P.toPolygon k - P.toPolygon i)
            (P.toPolygon (finRotate P.numVertices i) - P.toPolygon i) /
          cross2D (P.toPolygon ((finRotate P.numVertices).symm i) - P.toPolygon i)
            (P.toPolygon (finRotate P.numVertices i) - P.toPolygon i) -
          cross2D (P.toPolygon ((finRotate P.numVertices).symm i) - P.toPolygon i)
            (P.toPolygon k - P.toPolygon i) /
          cross2D (P.toPolygon ((finRotate P.numVertices).symm i) - P.toPolygon i)
            (P.toPolygon (finRotate P.numVertices i) - P.toPolygon i) ≤ c) :
    let ip := (finRotate P.numVertices).symm i
    let inx := finRotate P.numVertices i
    let u := P.toPolygon ip
    let v := P.toPolygon i
    let w := P.toPolygon inx
    let D := cross2D (u - v) (w - v)
    ∀ z : ℂ,
      c < 1 - cross2D (z - v) (w - v) / D - cross2D (u - v) (z - v) / D →
      0 < cross2D (z - v) (w - v) / D →
      0 < cross2D (u - v) (z - v) / D →
      z ∉ polygonBoundary P := by
  dsimp only
  set ip := (finRotate P.numVertices).symm i
  set inx := finRotate P.numVertices i
  set u := P.toPolygon ip
  set v := P.toPolygon i
  set w := P.toPolygon inx
  set D : ℝ := cross2D (u - v) (w - v)
  let βf : ℂ → ℝ := fun z ↦ cross2D (z - v) (w - v) / D
  let γf : ℂ → ℝ := fun z ↦ cross2D (u - v) (z - v) / D
  let αf : ℂ → ℝ := fun z ↦ 1 - βf z - γf z
  set T : Set ℂ := convexHull ℝ ({v, u, w} : Set ℂ)
  have hrot_ip : finRotate P.numVertices ip = i := (finRotate P.numVertices).apply_symm_apply i
  have hmem_T : ∀ z : ℂ, z ∈ T ↔ 0 ≤ αf z ∧ 0 ≤ βf z ∧ 0 ≤ γf z :=
    fun z ↦ mem_convexHull_three_iff hnc
  have hrecon : ∀ z : ℂ, z = v + βf z • (u - v) + γf z • (w - v) := by
    intro z
    apply Complex.ext
    · simp only [βf, γf, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero]
      have hD : D ≠ 0 := hnc
      field_simp; dsimp only [D]; rw [cross2D_eq, cross2D_eq, cross2D_eq]
      simp only [Complex.sub_re, Complex.sub_im]; ring
    · simp only [βf, γf, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero]
      have hD : D ≠ 0 := hnc
      field_simp; dsimp only [D]; rw [cross2D_eq, cross2D_eq, cross2D_eq]
      simp only [Complex.sub_re, Complex.sub_im]; ring
  have hβ_aff : ∀ x y : ℂ, ∀ s t : ℝ, s + t = 1 → βf (s • x + t • y) = s * βf x + t * βf y := by
    intro x y s t h1; have ht : t = 1 - s := by linarith
    subst ht
    simp only [βf, cross2D_eq, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
      zero_mul, sub_zero, add_zero]
    have hD : D ≠ 0 := hnc; field_simp; ring
  have hγ_aff : ∀ x y : ℂ, ∀ s t : ℝ, s + t = 1 → γf (s • x + t • y) = s * γf x + t * γf y := by
    intro x y s t h1; have ht : t = 1 - s := by linarith
    subst ht
    simp only [γf, cross2D_eq, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
      zero_mul, sub_zero, add_zero]
    have hD : D ≠ 0 := hnc; field_simp; ring
  have hα_aff : ∀ x y : ℂ, ∀ s t : ℝ, s + t = 1 → αf (s • x + t • y) = s * αf x + t * αf y := by
    intro x y s t h1; simp only [αf, hβ_aff x y s t h1, hγ_aff x y s t h1]
    have ht : t = 1 - s := by linarith
    subst ht; ring
  have hcont_β : Continuous βf := by
    have hfun : βf = fun z ↦ ((z - v).re * (w - v).im - (z - v).im * (w - v).re) / D := by
      funext z; exact congrArg (· / D) (cross2D_eq _ _)
    rw [hfun]; fun_prop
  have hcont_γ : Continuous γf := by
    have hfun : γf = fun z ↦ ((u - v).re * (z - v).im - (u - v).im * (z - v).re) / D := by
      funext z; exact congrArg (· / D) (cross2D_eq _ _)
    rw [hfun]; fun_prop
  have hcont_α : Continuous αf := (continuous_const.sub hcont_β).sub hcont_γ
  intro z hzα hzβ hzγ hzb
  obtain ⟨m, hm⟩ := mem_polygonBoundary_iff_exists_edge.mp hzb
  have hm_ne_ip : m ≠ ip := by
    intro heq; subst heq
    rw [hrot_ip] at hm
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hm
    have hγ0 : γf (s • u + t • v) = 0 := by
      rw [hγ_aff u v s t hst]
      simp [γf, cross2D_self, cross2D_zero_right]
    linarith
  have hm_ne_i : m ≠ i := by
    intro heq; subst heq
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hm
    have hβ0 : βf (s • v + t • w) = 0 := by
      rw [hβ_aff v w s t hst]
      simp [βf, cross2D_self, cross2D_zero_left]
    linarith
  let p0 : ℂ := P.toPolygon m
  let p1 : ℂ := P.toPolygon (finRotate P.numVertices m)
  let p : ℝ → ℂ := fun t ↦ (1 - t) • p0 + t • p1
  have hp_cont : Continuous p := by unfold p; fun_prop
  obtain ⟨s0, t0, hs0, ht0, hst0, hpt0⟩ := hm
  have hp_t0 : p t0 = z := by
    dsimp only [p, p0, p1]
    have : 1 - t0 = s0 := by linarith
    rw [this]; exact hpt0
  have hF_vtx : ∀ k : Fin P.numVertices,
      min (αf (P.toPolygon k) - c) (min (βf (P.toPolygon k)) (γf (P.toPolygon k))) ≤ 0 := by
    intro k
    by_cases h1 : k = ip
    · subst h1
      have hγ0 : γf u = 0 := by simp [γf, cross2D_self]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans hγ0.le)
    by_cases h2 : k = i
    · subst h2
      have hβ0 : βf v = 0 := by simp [βf, cross2D_zero_left]
      exact (min_le_right _ _).trans ((min_le_left _ _).trans hβ0.le)
    by_cases h3 : k = inx
    · subst h3
      have hβ0 : βf w = 0 := by simp [βf, cross2D_self]
      exact (min_le_right _ _).trans ((min_le_left _ _).trans hβ0.le)
    by_cases hkT : P.toPolygon k ∈ T
    · exact (min_le_left _ _).trans (sub_nonpos.mpr (hno k h1 h2 h3 hkT))
    · rw [hmem_T] at hkT
      push Not at hkT
      by_cases hαk : 0 ≤ αf (P.toPolygon k)
      · by_cases hβk : 0 ≤ βf (P.toPolygon k)
        · exact (min_le_right _ _).trans ((min_le_right _ _).trans (hkT hαk hβk).le)
        · exact (min_le_right _ _).trans ((min_le_left _ _).trans (le_of_not_ge hβk))
      · exact (min_le_left _ _).trans (by linarith)
  let F : ℝ → ℝ := fun t ↦ min (αf (p t) - c) (min (βf (p t)) (γf (p t)))
  have hF_cont : Continuous F :=
    ((hcont_α.comp hp_cont).sub continuous_const).min
      ((hcont_β.comp hp_cont).min (hcont_γ.comp hp_cont))
  have hF0 : F 0 ≤ 0 := by
    have : p 0 = p0 := by simp [p]
    dsimp only [F]; rw [this]; exact hF_vtx m
  have hF1 : F 1 ≤ 0 := by
    have : p 1 = p1 := by simp [p]
    dsimp only [F]; rw [this]; exact hF_vtx (finRotate P.numVertices m)
  have hFt0 : 0 < F t0 := by
    dsimp only [F]; rw [hp_t0]; exact lt_min (sub_pos.mpr hzα) (lt_min hzβ hzγ)
  have ht0_pos : 0 < t0 := lt_of_le_of_ne ht0 (fun h ↦ by subst h; linarith)
  have ht0_lt1 : t0 < 1 := lt_of_le_of_ne (by linarith) (fun h ↦ by subst h; linarith)
  let SL : Set ℝ := {t ∈ Icc 0 t0 | F t ≤ 0}
  let SR : Set ℝ := {t ∈ Icc t0 1 | F t ≤ 0}
  have hSL_ne : SL.Nonempty := ⟨0, ⟨le_rfl, ht0⟩, hF0⟩
  have hSL_bdd : BddAbove SL := ⟨t0, fun _ ht ↦ ht.1.2⟩
  have hSL_closed : IsClosed SL := isClosed_Icc.inter (isClosed_le hF_cont continuous_const)
  have hSR_ne : SR.Nonempty := ⟨1, ⟨ht0_lt1.le, le_rfl⟩, hF1⟩
  have hSR_bdd : BddBelow SR := ⟨t0, fun _ ht ↦ ht.1.1⟩
  have hSR_closed : IsClosed SR := isClosed_Icc.inter (isClosed_le hF_cont continuous_const)
  let tL := sSup SL
  let tR := sInf SR
  have htL_mem : tL ∈ SL := hSL_closed.csSup_mem hSL_ne hSL_bdd
  have htR_mem : tR ∈ SR := hSR_closed.csInf_mem hSR_ne hSR_bdd
  have htL_lt : tL < t0 := lt_of_le_of_ne htL_mem.1.2 (fun h ↦ by
    have := htL_mem.2; rw [h] at this; linarith)
  have htR_gt : t0 < tR := lt_of_le_of_ne htR_mem.1.1 (fun h ↦ by
    have := htR_mem.2; rw [← h] at this; linarith)
  have hFtL_ge : 0 ≤ F tL := by
    by_contra hneg; push Not at hneg
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hF_cont continuous_const) tL hneg
    let t' := min ((tL + t0) / 2) (tL + δ / 2)
    have ht'_gt : tL < t' := lt_min (by linarith) (by linarith)
    have ht'_mem : t' ∈ SL := by
      refine ⟨⟨by linarith [htL_mem.1.1], (min_le_left _ _).trans (by linarith)⟩, ?_⟩
      have hdist : dist t' tL < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht'_gt)]
        have : t' ≤ tL + δ / 2 := min_le_right _ _
        linarith
      exact (hball hdist).le
    exact not_lt.mpr (le_csSup hSL_bdd ht'_mem) ht'_gt
  have hFtR_ge : 0 ≤ F tR := by
    by_contra hneg; push Not at hneg
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hF_cont continuous_const) tR hneg
    let t' := max ((t0 + tR) / 2) (tR - δ / 2)
    have ht'_lt : t' < tR := max_lt (by linarith) (by linarith)
    have ht'_mem : t' ∈ SR := by
      refine ⟨⟨(by linarith : t0 ≤ (t0 + tR) / 2).trans (le_max_left _ _),
        by linarith [htR_mem.1.2]⟩, ?_⟩
      have hdist : dist t' tR < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht'_lt)]
        have : tR - δ / 2 ≤ t' := le_max_right _ _
        linarith
      exact (hball hdist).le
    exact not_lt.mpr (csInf_le hSR_bdd ht'_mem) ht'_lt
  have hFtL : F tL = 0 := le_antisymm htL_mem.2 hFtL_ge
  have hFtR : F tR = 0 := le_antisymm htR_mem.2 hFtR_ge
  have hα_eq_c : ∀ t ∈ Icc (0 : ℝ) 1, F t = 0 → αf (p t) = c := by
    intro t ht hFt
    have hαge : c ≤ αf (p t) := by
      have := min_le_left (αf (p t) - c) (min (βf (p t)) (γf (p t)))
      change F t ≤ αf (p t) - c at this; linarith
    have hβge : 0 ≤ βf (p t) := by
      have := (min_le_right (αf (p t) - c) _).trans (min_le_left (βf (p t)) (γf (p t)))
      change F t ≤ βf (p t) at this; linarith
    have hγge : 0 ≤ γf (p t) := by
      have := (min_le_right (αf (p t) - c) _).trans (min_le_right (βf (p t)) (γf (p t)))
      change F t ≤ γf (p t) at this; linarith
    have hpt_edge : p t ∈ P.toPolygon.edgeSet ℝ m := by
      rw [Polygon.edgeSet, affineSegment_eq_segment]
      exact ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, rfl⟩
    have hcases : αf (p t) - c = 0 ∨ βf (p t) = 0 ∨ γf (p t) = 0 := by
      by_contra hnone; push Not at hnone
      have : 0 < F t := lt_min (lt_of_le_of_ne (by linarith) (Ne.symm hnone.1))
        (lt_min (lt_of_le_of_ne hβge (Ne.symm hnone.2.1))
          (lt_of_le_of_ne hγge (Ne.symm hnone.2.2)))
      linarith
    rcases hcases with hα0 | hβ0 | hγ0
    · linarith
    · have hpt_i : p t ∈ P.toPolygon.edgeSet ℝ i := by
        rw [Polygon.edgeSet, affineSegment_eq_segment]
        refine ⟨αf (p t), γf (p t), by linarith, hγge, by dsimp only [αf]; linarith, ?_⟩
        have hr := hrecon (p t)
        have h1 : αf (p t) = 1 - γf (p t) := by dsimp only [αf]; linarith
        change αf (p t) • v + γf (p t) • w = p t
        rw [h1]
        conv_rhs => rw [hr]
        rw [hβ0, zero_smul, add_zero, sub_smul, one_smul, smul_sub]; abel
      have hvtx := P.isSimple.eq_vertex_of_mem_edgeSet hm_ne_i hpt_edge hpt_i
      rcases hvtx with ⟨_, hpv⟩ | ⟨hm_eq, hpw⟩
      · have hrot_ne : i ≠ finRotate P.numVertices m := fun h ↦ hm_ne_ip (by
          rw [← hrot_ip] at h; exact (finRotate P.numVertices).injective h.symm)
        rw [hpv] at hpt_edge
        exact False.elim (P.isSimple.apply_notMem_edgeSet hm_ne_i.symm hrot_ne hpt_edge)
      · have hpw' : p t = w := by rw [hpw, hm_eq]
        have hαw : αf w = 0 := by
          have hβw : βf w = 0 := by simp [βf, cross2D_self]
          have hγw : γf w = 1 := by simp [γf, D, div_self hnc]
          dsimp only [αf]; rw [hβw, hγw]; norm_num
        rw [hpw', hαw] at hαge ⊢; linarith
    · have hpt_ip : p t ∈ P.toPolygon.edgeSet ℝ ip := by
        rw [Polygon.edgeSet, affineSegment_eq_segment, hrot_ip]
        refine ⟨βf (p t), αf (p t), hβge, by linarith, by dsimp only [αf]; linarith, ?_⟩
        have hr := hrecon (p t)
        have h1 : αf (p t) = 1 - βf (p t) := by dsimp only [αf]; linarith
        change βf (p t) • u + αf (p t) • v = p t
        rw [h1]
        conv_rhs => rw [hr]
        rw [hγ0, zero_smul, add_zero, sub_smul, one_smul, smul_sub]; abel
      have hvtx := P.isSimple.eq_vertex_of_mem_edgeSet hm_ne_ip hpt_edge hpt_ip
      rcases hvtx with ⟨_, hpu⟩ | ⟨hm_eq, _⟩
      · have hαu : αf u = 0 := by
          have hβu : βf u = 1 := by simp [βf, D, div_self hnc]
          have hγu : γf u = 0 := by simp [γf, cross2D_self]
          dsimp only [αf]; rw [hβu, hγu]; norm_num
        rw [hpu, hαu] at hαge ⊢; linarith
      · exact False.elim (hm_ne_i (hm_eq.trans hrot_ip))
  have hαL : αf (p tL) = c := hα_eq_c tL ⟨htL_mem.1.1, htL_mem.1.2.trans ht0_lt1.le⟩ hFtL
  have hαR : αf (p tR) = c := hα_eq_c tR ⟨ht0_pos.le.trans htR_mem.1.1, htR_mem.1.2⟩ hFtR
  have hα_lin : ∀ t : ℝ, αf (p t) = (1 - t) * αf p0 + t * αf p1 :=
    fun t ↦ hα_aff p0 p1 (1 - t) t (by ring)
  have hL' := hα_lin tL; rw [hαL] at hL'
  have hR' := hα_lin tR; rw [hαR] at hR'
  have h0' := hα_lin t0; rw [hp_t0] at h0'
  have hdiff_ne : tR - tL ≠ 0 := by linarith
  have heq_p : αf p1 = αf p0 := by
    have : (tR - tL) * (αf p1 - αf p0) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hdiff_ne
    · linarith
  have hc_eq : αf p0 = c := by
    rw [heq_p] at hL'; linarith
  have : αf z = c := by rw [heq_p, hc_eq] at h0'; linarith
  linarith

/-- **Ear-Clipping Diagonal Theorem**: every simple planar polygon `P` with at least `4` vertices
admits a pair of non-adjacent vertices `i, j` whose open segment lies strictly inside
`polygonInterior P`. -/
theorem exists_internal_diagonal (P : SimplePolygon ℝ ℂ) (h4 : 4 ≤ P.numVertices) :
    ∃ i j : Fin P.numVertices,
      j ≠ i ∧ j ≠ finRotate P.numVertices i ∧ i ≠ finRotate P.numVertices j ∧
      openSegment ℝ (P.toPolygon i) (P.toPolygon j) ⊆ polygonInterior P := by
  classical
  have : NeZero P.numVertices := ⟨by omega⟩
  obtain ⟨i, hmin⟩ := exists_lexMin_vertex P
  set ip := (finRotate P.numVertices).symm i
  set inx := finRotate P.numVertices i
  set u := P.toPolygon ip
  set v := P.toPolygon i
  set w := P.toPolygon inx
  have hrot_ip : finRotate P.numVertices ip = i := (finRotate P.numVertices).apply_symm_apply i
  have hnc : cross2D (u - v) (w - v) ≠ 0 := lexMin_noncollinear hmin
  set D : ℝ := cross2D (u - v) (w - v)
  let βf : ℂ → ℝ := fun z ↦ cross2D (z - v) (w - v) / D
  let γf : ℂ → ℝ := fun z ↦ cross2D (u - v) (z - v) / D
  let αf : ℂ → ℝ := fun z ↦ 1 - βf z - γf z
  set T : Set ℂ := convexHull ℝ ({v, u, w} : Set ℂ)
  have hmem_T : ∀ z : ℂ, z ∈ T ↔ 0 ≤ αf z ∧ 0 ≤ βf z ∧ 0 ≤ γf z :=
    fun z ↦ mem_convexHull_three_iff hnc
  have hrecon : ∀ z : ℂ, z = v + βf z • (u - v) + γf z • (w - v) := by
    intro z
    apply Complex.ext
    · simp only [βf, γf, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero]
      have hD : D ≠ 0 := hnc
      field_simp; dsimp only [D]; rw [cross2D_eq, cross2D_eq, cross2D_eq]
      simp only [Complex.sub_re, Complex.sub_im]; ring
    · simp only [βf, γf, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero]
      have hD : D ≠ 0 := hnc
      field_simp; dsimp only [D]; rw [cross2D_eq, cross2D_eq, cross2D_eq]
      simp only [Complex.sub_re, Complex.sub_im]; ring
  have hβ_aff : ∀ x y : ℂ, ∀ s t : ℝ, s + t = 1 → βf (s • x + t • y) = s * βf x + t * βf y := by
    intro x y s t h1; have ht : t = 1 - s := by linarith
    subst ht
    simp only [βf, cross2D_eq, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
      zero_mul, sub_zero, add_zero]
    have hD : D ≠ 0 := hnc; field_simp; ring
  have hγ_aff : ∀ x y : ℂ, ∀ s t : ℝ, s + t = 1 → γf (s • x + t • y) = s * γf x + t * γf y := by
    intro x y s t h1; have ht : t = 1 - s := by linarith
    subst ht
    simp only [γf, cross2D_eq, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
      zero_mul, sub_zero, add_zero]
    have hD : D ≠ 0 := hnc; field_simp; ring
  have hα_aff : ∀ x y : ℂ, ∀ s t : ℝ, s + t = 1 → αf (s • x + t • y) = s * αf x + t * αf y := by
    intro x y s t h1; simp only [αf, hβ_aff x y s t h1, hγ_aff x y s t h1]
    have ht : t = 1 - s := by linarith
    subst ht; ring
  have hcont_β : Continuous βf := by
    have hfun : βf = fun z ↦ ((z - v).re * (w - v).im - (z - v).im * (w - v).re) / D := by
      funext z; exact congrArg (· / D) (cross2D_eq _ _)
    rw [hfun]; fun_prop
  have hcont_γ : Continuous γf := by
    have hfun : γf = fun z ↦ ((u - v).re * (z - v).im - (u - v).im * (z - v).re) / D := by
      funext z; exact congrArg (· / D) (cross2D_eq _ _)
    rw [hfun]; fun_prop
  have hvu_ne : u ≠ v := by
    have := P.isSimple.hasNondegenerateEdges ip; simpa [hrot_ip, u, v] using this
  have hvw_ne : v ≠ w := P.isSimple.hasNondegenerateEdges i
  have hip_ne_i : ip ≠ i := fun h ↦ hvu_ne (congrArg P.toPolygon h)
  have hi_ne_inx : i ≠ inx := fun h ↦ hvw_ne (congrArg P.toPolygon h)
  have hip_ne_inx : ip ≠ inx := by
    intro h
    have h1 : (i.1 + 1) % P.numVertices = ip.1 := by
      have := congrArg Fin.val h; simpa [inx, finRotate_apply, Fin.val_add] using this.symm
    have h0 : (ip.1 + 1) % P.numVertices = i.1 := by
      have := congrArg Fin.val hrot_ip; simpa [finRotate_apply, Fin.val_add] using this
    have hip_lt : ip.1 < P.numVertices := ip.2
    have hi_lt : i.1 < P.numVertices := i.2
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hip_lt) with hlt1 | heq1
    · rw [Nat.mod_eq_of_lt hlt1] at h0
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi_lt) with hlt2 | heq2
      · rw [Nat.mod_eq_of_lt hlt2] at h1; omega
      · change i.1 + 1 = P.numVertices at heq2; rw [heq2, Nat.mod_self] at h1; omega
    · change ip.1 + 1 = P.numVertices at heq1; rw [heq1, Nat.mod_self] at h0
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi_lt) with hlt2 | heq2
      · rw [Nat.mod_eq_of_lt hlt2] at h1; omega
      · change i.1 + 1 = P.numVertices at heq2; rw [heq2, Nat.mod_self] at h1; omega
  have hinx_rot_ne_ip : finRotate P.numVertices inx ≠ ip := by
    intro h
    have h2 : (inx.1 + 1) % P.numVertices = ip.1 := by
      have := congrArg Fin.val h; simpa [finRotate_apply, Fin.val_add] using this
    have h1 : (i.1 + 1) % P.numVertices = inx.1 := by
      have : finRotate P.numVertices i = inx := rfl
      have := congrArg Fin.val this; simpa [finRotate_apply, Fin.val_add] using this
    have h0 : (ip.1 + 1) % P.numVertices = i.1 := by
      have := congrArg Fin.val hrot_ip; simpa [finRotate_apply, Fin.val_add] using this
    have hip_lt : ip.1 < P.numVertices := ip.2
    have hsum : (ip.1 + 3) % P.numVertices = ip.1 := by
      have := congrArg (fun x ↦ (x + 1) % P.numVertices) h0
      rw [Nat.mod_add_mod] at this
      have := congrArg (fun x ↦ (x + 1) % P.numVertices) (this.trans h1)
      rw [Nat.mod_add_mod] at this
      simpa [add_assoc] using this.trans h2
    rcases lt_or_ge (ip.1 + 3) P.numVertices with hl | hg
    · rw [Nat.mod_eq_of_lt hl] at hsum; omega
    · have hl2 : ip.1 + 3 - P.numVertices < P.numVertices := by omega
      have hmod : (ip.1 + 3) % P.numVertices = ip.1 + 3 - P.numVertices := by
        rw [Nat.mod_eq_sub_mod hg, Nat.mod_eq_of_lt hl2]
      rw [hmod] at hsum; omega
  have hsubtri_disj : ∀ c : ℝ, 0 ≤ c →
      (∀ k : Fin P.numVertices, k ≠ ip → k ≠ i → k ≠ inx → P.toPolygon k ∈ T →
        αf (P.toPolygon k) ≤ c) →
      ∀ z : ℂ, c < αf z → 0 < βf z → 0 < γf z → z ∉ polygonBoundary P :=
    fun c hc hno ↦ subtri_disjoint_boundary hnc c hc hno
  -- Obtain the open interior cone at `v`.
  obtain ⟨ρ, hρ_pos, hcone_int⟩ := lexMin_openCone_subset_polygonInterior hmin
  -- Consider the finite set of vertices outside `{ip, i, inx}` lying in `T`.
  let S : Finset (Fin P.numVertices) :=
    Finset.univ.filter fun k ↦ k ≠ ip ∧ k ≠ i ∧ k ≠ inx ∧ P.toPolygon k ∈ T
  by_cases hS : S.Nonempty
  · -- Case 1: `S` is nonempty; pick `k ∈ S` maximizing `αf (P k)`.
    obtain ⟨k, hkS, hk_max⟩ := Finset.exists_max_image S (fun j ↦ αf (P.toPolygon j)) hS
    have hk_props := (Finset.mem_filter.mp hkS).2
    have hkip : k ≠ ip := hk_props.1
    have hki : k ≠ i := hk_props.2.1
    have hkinx : k ≠ inx := hk_props.2.2.1
    have hkT : P.toPolygon k ∈ T := hk_props.2.2.2
    obtain ⟨hkα, hkβ, hkγ⟩ := (hmem_T (P.toPolygon k)).mp hkT
    -- `P k` cannot lie on `[v, u]` (`γ = 0`) or `[v, w]` (`β = 0`).
    have hkβ_pos : 0 < βf (P.toPolygon k) := by
      refine lt_of_le_of_ne hkβ (Ne.symm fun h0 ↦ ?_)
      have hmem_i : P.toPolygon k ∈ P.toPolygon.edgeSet ℝ i := by
        rw [Polygon.edgeSet, affineSegment_eq_segment]
        refine ⟨αf (P.toPolygon k), γf (P.toPolygon k), hkα, hkγ,
          by dsimp only [αf]; linarith, ?_⟩
        have hr := hrecon (P.toPolygon k)
        have h1 : αf (P.toPolygon k) = 1 - γf (P.toPolygon k) := by dsimp only [αf]; linarith
        change αf (P.toPolygon k) • v + γf (P.toPolygon k) • w = P.toPolygon k
        rw [h1]
        conv_rhs => rw [hr]
        rw [h0, zero_smul, add_zero, sub_smul, one_smul, smul_sub]; abel
      exact P.isSimple.apply_notMem_edgeSet hki hkinx hmem_i
    have hkγ_pos : 0 < γf (P.toPolygon k) := by
      refine lt_of_le_of_ne hkγ (Ne.symm fun h0 ↦ ?_)
      have hmem_ip : P.toPolygon k ∈ P.toPolygon.edgeSet ℝ ip := by
        rw [Polygon.edgeSet, affineSegment_eq_segment, hrot_ip]
        refine ⟨βf (P.toPolygon k), αf (P.toPolygon k), hkβ, hkα,
          by dsimp only [αf]; linarith, ?_⟩
        have hr := hrecon (P.toPolygon k)
        have h1 : αf (P.toPolygon k) = 1 - βf (P.toPolygon k) := by dsimp only [αf]; linarith
        change βf (P.toPolygon k) • u + αf (P.toPolygon k) • v = P.toPolygon k
        rw [h1]
        conv_rhs => rw [hr]
        rw [h0, zero_smul, add_zero, sub_smul, one_smul, smul_sub]; abel
      exact P.isSimple.apply_notMem_edgeSet hkip (by rw [hrot_ip]; exact hki) hmem_ip
    have hkα_lt1 : αf (P.toPolygon k) < 1 := by dsimp only [αf]; linarith
    have hno : ∀ j : Fin P.numVertices, j ≠ ip → j ≠ i → j ≠ inx → P.toPolygon j ∈ T →
        αf (P.toPolygon j) ≤ αf (P.toPolygon k) :=
      fun j h1 h2 h3 h4 ↦ hk_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1, h2, h3, h4⟩)
    -- Every point on `openSegment ℝ v (P k)` has `αf > αf (P k)`, `βf > 0`, `γf > 0`.
    have hopen_disj : Disjoint (openSegment ℝ v (P.toPolygon k)) (polygonBoundary P) := by
      rw [disjoint_left]
      rintro _ ⟨a, b, ha, hb, hab, rfl⟩
      have hα_gt : αf (P.toPolygon k) < αf (a • v + b • P.toPolygon k) := by
        rw [hα_aff v (P.toPolygon k) a b hab]
        have hαv : αf v = 1 := by simp [αf, βf, γf, cross2D_zero_left, cross2D_zero_right]
        rw [hαv]; nlinarith
      have hβ_gt : 0 < βf (a • v + b • P.toPolygon k) := by
        rw [hβ_aff v (P.toPolygon k) a b hab]
        have hβv : βf v = 0 := by simp [βf, cross2D_zero_left]
        rw [hβv]; nlinarith
      have hγ_gt : 0 < γf (a • v + b • P.toPolygon k) := by
        rw [hγ_aff v (P.toPolygon k) a b hab]
        have hγv : γf v = 0 := by simp [γf, cross2D_zero_right]
        rw [hγv]; nlinarith
      exact hsubtri_disj (αf (P.toPolygon k)) hkα hno _ hα_gt hβ_gt hγ_gt
    -- Pick a point of `openSegment ℝ v (P k)` inside `ball v ρ` (hence in `polygonInterior P`).
    have hvk_ne : P.toPolygon k ≠ v := by
      intro h; rw [h] at hkβ_pos; simp [βf, cross2D_zero_left] at hkβ_pos
    let t1 : ℝ := min (1 / 2) (ρ / (2 * dist (P.toPolygon k) v))
    have ht1_pos : 0 < t1 := lt_min (by norm_num)
      (div_pos hρ_pos (mul_pos (by norm_num) (dist_pos.mpr hvk_ne)))
    have ht1_lt1 : t1 < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let z1 : ℂ := (1 - t1) • v + t1 • P.toPolygon k
    have hz1_open : z1 ∈ openSegment ℝ v (P.toPolygon k) :=
      ⟨1 - t1, t1, by linarith, ht1_pos, by ring, rfl⟩
    have hz1_int : z1 ∈ polygonInterior P := by
      refine hcone_int z1 ?_ ⟨t1 * βf (P.toPolygon k), t1 * γf (P.toPolygon k),
        mul_pos ht1_pos hkβ_pos, mul_pos ht1_pos hkγ_pos, ?_⟩
      · change dist z1 v < ρ
        have hdiff : z1 - v = t1 • (P.toPolygon k - v) := by
          dsimp only [z1]; rw [sub_smul, one_smul, smul_sub]; abel
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos ht1_pos, ← dist_eq_norm]
        have hle : t1 ≤ ρ / (2 * dist (P.toPolygon k) v) := min_le_right _ _
        have hdp : 0 < dist (P.toPolygon k) v := dist_pos.mpr hvk_ne
        have h1 : t1 * dist (P.toPolygon k) v ≤ ρ / (2 * dist (P.toPolygon k) v) *
            dist (P.toPolygon k) v := mul_le_mul_of_nonneg_right hle hdp.le
        have h2 : ρ / (2 * dist (P.toPolygon k) v) * dist (P.toPolygon k) v = ρ / 2 := by
          field_simp
        linarith
      · have hr := hrecon (P.toPolygon k)
        dsimp only [z1]
        conv_lhs => rw [hr]
        apply Complex.ext <;>
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;> ring
    have hopen_sub_reg : openSegment ℝ v (P.toPolygon k) ⊆ polygonRegion P := by
      rw [polygonRegion_eq_filledHull]
      exact (convex_openSegment v (P.toPolygon k)).isPreconnected.subset_filledHull hopen_disj
        ⟨z1, hz1_open,
          polygonRegion_eq_filledHull P ▸ polygonInterior_subset_polygonRegion P hz1_int⟩
    refine ⟨i, k, hki, hkinx, ?_, fun z hz ↦ ?_⟩
    · intro hrot
      exact hkip (by
        change k = (finRotate P.numVertices).symm i
        rw [hrot]
        exact ((finRotate P.numVertices).symm_apply_apply k).symm)
    · rw [polygonInterior_eq_sdiff]
      exact ⟨hopen_sub_reg hz, disjoint_left.mp hopen_disj hz⟩
  · -- Case 2: `S = ∅`; diagonal `[u, w]` (`ip, inx`) is completely inside `polygonInterior P`!
    have hno : ∀ k : Fin P.numVertices, k ≠ ip → k ≠ i → k ≠ inx → P.toPolygon k ∈ T →
        αf (P.toPolygon k) ≤ 0 := by
      intro k h1 h2 h3 h4
      exact absurd ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1, h2, h3, h4⟩⟩ hS
    -- First show `openSegment ℝ u w` is disjoint from `polygonBoundary P`.
    have huw_disj : Disjoint (openSegment ℝ u w) (polygonBoundary P) := by
      rw [disjoint_left]
      rintro z ⟨a, b, ha, hb, hab, rfl⟩ hzb
      have hzα0 : αf (a • u + b • w) = 0 := by
        rw [hα_aff u w a b hab]
        have hαu : αf u = 0 := by simp [αf, βf, γf, D, div_self hnc, cross2D_self]
        have hαw : αf w = 0 := by simp [αf, βf, γf, D, div_self hnc, cross2D_self]
        rw [hαu, hαw]; ring
      have hzβ : 0 < βf (a • u + b • w) := by
        rw [hβ_aff u w a b hab]
        have hβu : βf u = 1 := by simp [βf, D, div_self hnc]
        have hβw : βf w = 0 := by simp [βf, cross2D_self]
        rw [hβu, hβw]; linarith
      have hzγ : 0 < γf (a • u + b • w) := by
        rw [hγ_aff u w a b hab]
        have hγu : γf u = 0 := by simp [γf, cross2D_self]
        have hγw : γf w = 1 := by simp [γf, D, div_self hnc]
        rw [hγu, hγw]; linarith
      obtain ⟨m, hm⟩ := mem_polygonBoundary_iff_exists_edge.mp hzb
      have hm_ne_ip : m ≠ ip := by
        intro heq; subst heq; rw [hrot_ip] at hm
        obtain ⟨s, t, hs, ht, hst, hseg⟩ := hm
        have : γf (s • u + t • v) = 0 := by
          rw [hγ_aff u v s t hst]; simp [γf, cross2D_self, cross2D_zero_right]
        rw [hseg] at this; linarith
      have hm_ne_i : m ≠ i := by
        intro heq; subst heq
        obtain ⟨s, t, hs, ht, hst, hseg⟩ := hm
        have : βf (s • v + t • w) = 0 := by
          rw [hβ_aff v w s t hst]; simp [βf, cross2D_self, cross2D_zero_left]
        rw [hseg] at this; linarith
      -- Parameterize edge `m`: `p(t) = (1 - t) • p0 + t • p1` passing through `z = a • u + b • w`.
      let p0 := P.toPolygon m
      let p1 := P.toPolygon (finRotate P.numVertices m)
      obtain ⟨s0, t0, hs0, ht0, hst0, hpt0⟩ := hm
      have hα_aff_m : ∀ t : ℝ, αf ((1 - t) • p0 + t • p1) = (1 - t) * αf p0 + t * αf p1 :=
        fun t ↦ hα_aff p0 p1 (1 - t) t (by ring)
      -- Neither `p0` nor `p1` can have `αf > 0` while crossing into `αf > 0, βf > 0, γf > 0`
      -- because `hsubtri_disj` forbids edge `m` from entering `{α > 0, β > 0, γ > 0}`!
      have hnot_pos : ¬(0 < αf p0 ∨ 0 < αf p1) := by
        intro hpos
        -- If `αf p0 > 0` or `αf p1 > 0`, move slightly along edge `m` from `z` toward the `α > 0`
        -- side!
        have hβ_pos : 0 < βf ((1 - t0) • p0 + t0 • p1) := by
          have : 1 - t0 = s0 := by linarith
          rwa [this, hpt0]
        have hγ_pos : 0 < γf ((1 - t0) • p0 + t0 • p1) := by
          have : 1 - t0 = s0 := by linarith
          rwa [this, hpt0]
        have hα_0 : αf ((1 - t0) • p0 + t0 • p1) = 0 := by
          have : 1 - t0 = s0 := by linarith
          rwa [this, hpt0]
        have hcont_m : Continuous (fun t : ℝ ↦ (1 - t) • p0 + t • p1) := by fun_prop
        have hopen_bg : IsOpen {t : ℝ | 0 < βf ((1 - t) • p0 + t • p1) ∧
            0 < γf ((1 - t) • p0 + t • p1)} :=
          (isOpen_lt continuous_const (hcont_β.comp hcont_m)).inter
            (isOpen_lt continuous_const (hcont_γ.comp hcont_m))
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen_bg t0 ⟨hβ_pos, hγ_pos⟩
        rcases hpos with h0p | h1p
        · -- `αf p0 > 0`, so `t0 > 0` (since `αf(p(t0)) = 0`); move slightly left to `t' < t0`!
          have ht0_pos : 0 < t0 := lt_of_le_of_ne ht0 (fun h ↦ by
            subst h; simp at hα_0; linarith)
          let t' := max (t0 / 2) (t0 - δ / 2)
          have ht'_lt : t' < t0 := max_lt (half_lt_self ht0_pos) (by linarith)
          have ht'_0 : 0 ≤ t' := le_trans (half_pos ht0_pos).le (le_max_left _ _)
          have ht'_1 : t' ≤ 1 := by linarith
          have hdist : dist t' t0 < δ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht'_lt)]
            have : t0 - δ / 2 ≤ t' := le_max_right _ _
            linarith
          obtain ⟨hβ', hγ'⟩ := hball hdist
          have hα' : 0 < αf ((1 - t') • p0 + t' • p1) := by
            rw [hα_aff_m]
            have h0' := hα_aff_m t0; rw [hα_0] at h0'
            have h1neg : αf p1 < αf p0 := by
              have : t0 * (αf p0 - αf p1) = αf p0 := by linarith
              have : 0 < αf p0 - αf p1 := by
                by_contra hle; push Not at hle
                have := mul_nonpos_of_nonneg_of_nonpos ht0_pos.le hle; linarith
              linarith
            have hrew : (1 - t') * αf p0 + t' * αf p1 = (t0 - t') * (αf p0 - αf p1) := by linarith
            rw [hrew]; exact mul_pos (by linarith) (by linarith)
          have hmem' : (1 - t') • p0 + t' • p1 ∈ polygonBoundary P := by
            rw [mem_polygonBoundary_iff_exists_edge]
            exact ⟨m, 1 - t', t', by linarith, ht'_0, by ring, rfl⟩
          exact hsubtri_disj 0 le_rfl hno _ hα' hβ' hγ' hmem'
        · -- `αf p1 > 0`, so `t0 < 1`; move slightly right to `t' > t0`!
          have ht0_lt1 : t0 < 1 := lt_of_le_of_ne (by linarith) (fun h ↦ by
            subst h; simp at hα_0; linarith)
          let t' := min ((t0 + 1) / 2) (t0 + δ / 2)
          have ht'_gt : t0 < t' := lt_min (by linarith) (by linarith)
          have ht'_0 : 0 ≤ t' := by linarith
          have ht'_1 : t' ≤ 1 := (min_le_left _ _).trans (by linarith)
          have hdist : dist t' t0 < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht'_gt)]
            have : t' ≤ t0 + δ / 2 := min_le_right _ _
            linarith
          obtain ⟨hβ', hγ'⟩ := hball hdist
          have hα' : 0 < αf ((1 - t') • p0 + t' • p1) := by
            rw [hα_aff_m]
            have h0' := hα_aff_m t0; rw [hα_0] at h0'
            have h1gt : αf p0 < αf p1 := by
              have : (1 - t0) * (αf p1 - αf p0) = αf p1 := by linarith
              have : 0 < αf p1 - αf p0 := by
                by_contra hle; push Not at hle
                have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 - t0) hle; linarith
              linarith
            have hrew : (1 - t') * αf p0 + t' * αf p1 = (t' - t0) * (αf p1 - αf p0) := by linarith
            rw [hrew]; exact mul_pos (by linarith) (by linarith)
          have hmem' : (1 - t') • p0 + t' • p1 ∈ polygonBoundary P := by
            rw [mem_polygonBoundary_iff_exists_edge]
            exact ⟨m, 1 - t', t', by linarith, ht'_0, by ring, rfl⟩
          exact hsubtri_disj 0 le_rfl hno _ hα' hβ' hγ' hmem'
      push Not at hnot_pos
      -- Since `αf p0 ≤ 0`, `αf p1 ≤ 0`, and `s0 * αf p0 + t0 * αf p1 = 0`, edge `m` lies on `αf =
      -- 0`!
      have hα_p0 : s0 * αf p0 = 0 ∧ t0 * αf p1 = 0 := by
        have h0 := hα_aff p0 p1 s0 t0 hst0; rw [hpt0, hzα0] at h0
        have h1 : s0 * αf p0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0 hnot_pos.1
        have h2 : t0 * αf p1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hnot_pos.2
        exact ⟨by linarith, by linarith⟩
      -- If `s0 = 0` then `p1 = z ∈ T`, forcing `finRotate m ∈ {ip, i, inx}`, impossible since `z ∈
      -- (u, w)`!
      have hz_ne_vtx : ∀ k : Fin P.numVertices, P.toPolygon k ≠ a • u + b • w := by
        intro k hk
        by_cases h1 : k = ip
        · subst h1; rw [← hk] at hzγ; simp [γf, u, cross2D_self] at hzγ
        by_cases h2 : k = i
        · subst h2; rw [← hk] at hzβ; simp [βf, v, cross2D_zero_left] at hzβ
        by_cases h3 : k = inx
        · subst h3; rw [← hk] at hzβ; simp [βf, w, cross2D_self] at hzβ
        have hkT : P.toPolygon k ∈ T := (hmem_T _).mpr (by rw [hk]; exact ⟨hzα0.ge, hzβ.le, hzγ.le⟩)
        exact hS ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1, h2, h3, hkT⟩⟩
      have hs0_pos : 0 < s0 := lt_of_le_of_ne hs0 (fun h ↦ by
        have ht1 : t0 = 1 := by linarith
        rw [← h, ht1, zero_smul, one_smul, zero_add] at hpt0
        exact hz_ne_vtx (finRotate P.numVertices m) hpt0)
      have ht0_pos : 0 < t0 := lt_of_le_of_ne ht0 (fun h ↦ by
        have hs1 : s0 = 1 := by linarith
        rw [← h, hs1, one_smul, zero_smul, add_zero] at hpt0
        exact hz_ne_vtx m hpt0)
      have hα0_eq : αf p0 = 0 := (mul_eq_zero.mp hα_p0.1).resolve_left hs0_pos.ne'
      have hα1_eq : αf p1 = 0 := (mul_eq_zero.mp hα_p0.2).resolve_left ht0_pos.ne'
      -- Now `p0` and `p1` both lie on the line `αf = 0` (`βf + γf = 1`) straddling `z` (`0 < βf z <
      -- 1`).
      -- Neither `p0` nor `p1` can lie inside `(u, w)` (else in `S`), so `p0` and `p1` lie on
      -- opposite
      -- sides of `[u, w]` (with `βf ≥ 1` and `βf ≤ 0`), forcing BOTH `u` and `w` to lie on `edgeSet
      -- m`!
      have hnot_in_uw : ∀ k : Fin P.numVertices, αf (P.toPolygon k) = 0 →
          βf (P.toPolygon k) ≤ 0 ∨ 1 ≤ βf (P.toPolygon k) := by
        intro k hkα
        by_contra hmid; push Not at hmid
        have hγp : 0 ≤ γf (P.toPolygon k) := by dsimp only [αf] at hkα; linarith
        have hkT : P.toPolygon k ∈ T := (hmem_T _).mpr ⟨hkα.ge, hmid.1.le, hγp⟩
        have h1 : k ≠ ip := fun h ↦ by
          subst h; have : βf u = 1 := by simp [βf, D, div_self hnc]
          linarith
        have h2 : k ≠ i := fun h ↦ by
          subst h; have : βf v = 0 := by simp [βf, cross2D_zero_left]
          linarith
        have h3 : k ≠ inx := fun h ↦ by
          subst h; have : βf w = 0 := by simp [βf, cross2D_self]
          linarith
        exact hS ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1, h2, h3, hkT⟩⟩
      have hβz_lt1 : βf (a • u + b • w) < 1 := by dsimp only [αf] at hzα0; linarith
      have hβ0_or := hnot_in_uw m hα0_eq
      have hβ1_or := hnot_in_uw (finRotate P.numVertices m) hα1_eq
      have hβ_comb : s0 * βf p0 + t0 * βf p1 = βf (a • u + b • w) := by
        rw [← hβ_aff p0 p1 s0 t0 hst0, hpt0]
      -- So one of `βf p0, βf p1` is `≤ 0` and the other is `≥ 1`, meaning `u` AND `w` lie on
      -- `edgeSet m`!
      have huw_on_m : u ∈ P.toPolygon.edgeSet ℝ m ∧ w ∈ P.toPolygon.edgeSet ℝ m := by
        have hline_mem : ∀ cβ : ℝ, (βf p0 ≤ cβ ∧ cβ ≤ βf p1 ∨ βf p1 ≤ cβ ∧ cβ ≤ βf p0) →
            βf p0 ≠ βf p1 →
            v + cβ • (u - v) + (1 - cβ) • (w - v) ∈ P.toPolygon.edgeSet ℝ m := by
          intro cβ hbet hne
          let t := (cβ - βf p0) / (βf p1 - βf p0)
          have hden : βf p1 - βf p0 ≠ 0 := sub_ne_zero.mpr hne.symm
          have ht_Icc : 0 ≤ t ∧ t ≤ 1 := by
            rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hp : 0 < βf p1 - βf p0 := lt_of_le_of_ne (by linarith) hden.symm
              exact ⟨div_nonneg (by linarith) hp.le, (div_le_one hp).mpr (by linarith)⟩
            · have hn : 0 < βf p0 - βf p1 :=
                lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr hne).symm
              have ht_eq : t = (βf p0 - cβ) / (βf p0 - βf p1) := by dsimp only [t]; field_simp; ring
              rw [ht_eq]
              exact ⟨div_nonneg (by linarith) hn.le, (div_le_one hn).mpr (by linarith)⟩
          rw [Polygon.edgeSet, affineSegment_eq_segment]
          refine ⟨1 - t, t, by linarith [ht_Icc.2], ht_Icc.1, by ring, ?_⟩
          have hr := hrecon ((1 - t) • p0 + t • p1)
          have hαt : αf ((1 - t) • p0 + t • p1) = 0 := by
            rw [hα_aff p0 p1 (1 - t) t (by ring), hα0_eq, hα1_eq]; ring
          have hβt : βf ((1 - t) • p0 + t • p1) = cβ := by
            rw [hβ_aff p0 p1 (1 - t) t (by ring)]; dsimp only [t]; field_simp; ring
          have hγt : γf ((1 - t) • p0 + t • p1) = 1 - cβ := by
            dsimp only [αf] at hαt; linarith
          change (1 - t) • p0 + t • p1 = _
          rw [hr, hβt, hγt]
        rcases hβ0_or with h0le | h0ge <;> rcases hβ1_or with h1le | h1ge
        · nlinarith
        · have hne : βf p0 ≠ βf p1 := by linarith
          refine ⟨?_, ?_⟩
          · simpa using hline_mem 1 (Or.inl ⟨by linarith, h1ge⟩) hne
          · simpa using hline_mem 0 (Or.inl ⟨h0le, by linarith⟩) hne
        · have hne : βf p0 ≠ βf p1 := by linarith
          refine ⟨?_, ?_⟩
          · simpa using hline_mem 1 (Or.inr ⟨h1le.trans zero_le_one, h0ge⟩) hne
          · simpa using hline_mem 0 (Or.inr ⟨h1le, zero_le_one.trans h0ge⟩) hne
        · nlinarith
      -- Both `u = P ip` and `w = P inx` lie on `edgeSet m`, so `m` must be adjacent to BOTH `ip`
      -- and `inx`!
      have h_ip_m : ip = m ∨ ip = finRotate P.numVertices m := by
        by_contra hnot; push Not at hnot
        exact P.isSimple.apply_notMem_edgeSet hnot.1 hnot.2 huw_on_m.1
      have h_inx_m : inx = m ∨ inx = finRotate P.numVertices m := by
        by_contra hnot; push Not at hnot
        exact P.isSimple.apply_notMem_edgeSet hnot.1 hnot.2 huw_on_m.2
      rcases h_ip_m with h1 | h1 <;> rcases h_inx_m with h2 | h2
      · exact hip_ne_inx (h1.trans h2.symm)
      · exact hm_ne_ip h1.symm
      · exact hinx_rot_ne_ip (by rw [h2, ← h1])
      · exact hip_ne_inx (h1.trans h2.symm)
    -- Also `openSegment ℝ v (midpoint ℝ u w)` is disjoint from `polygonBoundary P` and enters
    -- `Cone`.
    let mid : ℂ := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • w
    have hmid_open : mid ∈ openSegment ℝ u w :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hvmid_disj : Disjoint (openSegment ℝ v mid) (polygonBoundary P) := by
      rw [disjoint_left]
      rintro _ ⟨a, b, ha, hb, hab, rfl⟩
      have hα_m : αf mid = 0 := by
        rw [hα_aff u w (1/2) (1/2) (by norm_num)]
        have h1 : αf u = 0 := by simp [αf, βf, γf, D, div_self hnc, cross2D_self]
        have h2 : αf w = 0 := by simp [αf, βf, γf, D, div_self hnc, cross2D_self]
        rw [h1, h2]; norm_num
      have hβ_m : βf mid = 1 / 2 := by
        rw [hβ_aff u w (1/2) (1/2) (by norm_num)]
        have h1 : βf u = 1 := by simp [βf, D, div_self hnc]
        have h2 : βf w = 0 := by simp [βf, cross2D_self]
        rw [h1, h2]; norm_num
      have hγ_m : γf mid = 1 / 2 := by
        rw [hγ_aff u w (1/2) (1/2) (by norm_num)]
        have h1 : γf u = 0 := by simp [γf, cross2D_self]
        have h2 : γf w = 1 := by simp [γf, D, div_self hnc]
        rw [h1, h2]; norm_num
      have hαv : αf v = 1 := by simp [αf, βf, γf, cross2D_zero_left, cross2D_zero_right]
      have hβv : βf v = 0 := by simp [βf, cross2D_zero_left]
      have hγv : γf v = 0 := by simp [γf, cross2D_zero_right]
      exact hsubtri_disj 0 le_rfl hno _
        (by rw [hα_aff v mid a b hab, hαv, hα_m]; linarith)
        (by rw [hβ_aff v mid a b hab, hβv, hβ_m]; linarith)
        (by rw [hγ_aff v mid a b hab, hγv, hγ_m]; linarith)
    -- Connect a near-`v` point of `openSegment ℝ v mid` (in `polygonInterior P`) to `mid ∈
    -- openSegment ℝ u w`.
    have hmid_ne_v : mid ≠ v := by
      intro h
      have hβm : βf mid = 1 / 2 := by
        rw [hβ_aff u w (1/2) (1/2) (by norm_num)]
        simp [βf, D, div_self hnc, cross2D_self]
      rw [h] at hβm; simp [βf, cross2D_zero_left] at hβm
    let t1 : ℝ := min (1 / 2) (ρ / (2 * dist mid v))
    have ht1_pos : 0 < t1 := lt_min (by norm_num)
      (div_pos hρ_pos (mul_pos (by norm_num) (dist_pos.mpr hmid_ne_v)))
    have ht1_lt1 : t1 < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let z1 : ℂ := (1 - t1) • v + t1 • mid
    have hz1_int : z1 ∈ polygonInterior P := by
      refine hcone_int z1 ?_ ⟨t1 / 2, t1 / 2, half_pos ht1_pos, half_pos ht1_pos, ?_⟩
      · change dist z1 v < ρ
        have hdiff : z1 - v = t1 • (mid - v) := by
          dsimp only [z1]; rw [sub_smul, one_smul, smul_sub]; abel
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos ht1_pos, ← dist_eq_norm]
        have hle : t1 ≤ ρ / (2 * dist mid v) := min_le_right _ _
        have hdp : 0 < dist mid v := dist_pos.mpr hmid_ne_v
        have h1 : t1 * dist mid v ≤ ρ / (2 * dist mid v) * dist mid v :=
          mul_le_mul_of_nonneg_right hle hdp.le
        have h2 : ρ / (2 * dist mid v) * dist mid v = ρ / 2 := by field_simp
        linarith
      · dsimp only [z1, mid]
        apply Complex.ext <;>
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;> ring
    have hseg_z1_mid_disj : Disjoint (segment ℝ z1 mid) (polygonBoundary P) := by
      rw [disjoint_left]
      rintro x ⟨a, b, ha, hb, hab, rfl⟩
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        rw [ha0, hb1, zero_smul, one_smul, zero_add]
        exact disjoint_left.mp huw_disj hmid_open
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hmem : a • z1 + b • mid ∈ openSegment ℝ v mid := by
          refine ⟨a * (1 - t1), a * t1 +
            b, mul_pos hap (by linarith), by nlinarith, by nlinarith, ?_⟩
          dsimp only [z1]
          apply Complex.ext <;>
            simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
              Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
              add_zero] <;> ring
        exact disjoint_left.mp hvmid_disj hmem
    have hmid_reg : mid ∈ polygonRegion P := by
      have hsub : segment ℝ z1 mid ⊆ polygonRegion P := by
        rw [polygonRegion_eq_filledHull]
        exact (convex_segment z1 mid).isPreconnected.subset_filledHull hseg_z1_mid_disj
          ⟨z1, left_mem_segment ℝ z1 mid,
            polygonRegion_eq_filledHull P ▸ polygonInterior_subset_polygonRegion P hz1_int⟩
      exact hsub (right_mem_segment ℝ z1 mid)
    have huw_sub_reg : openSegment ℝ u w ⊆ polygonRegion P := by
      rw [polygonRegion_eq_filledHull]
      exact (convex_openSegment u w).isPreconnected.subset_filledHull huw_disj
        ⟨mid, hmid_open, polygonRegion_eq_filledHull P ▸ hmid_reg⟩
    refine ⟨ip, inx, hip_ne_inx.symm, ?_, hinx_rot_ne_ip.symm, fun z hz ↦ ?_⟩
    · rw [hrot_ip]; exact hi_ne_inx.symm
    · rw [polygonInterior_eq_sdiff]
      exact ⟨huw_sub_reg hz, disjoint_left.mp huw_disj hz⟩

end EarClipping

end Papers.arxiv_2405_21034
