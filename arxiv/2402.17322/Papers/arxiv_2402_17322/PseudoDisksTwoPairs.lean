module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy M. Chan, Qizheng He, Jie Xue,
   "Enclosing Points with Geometric Objects", arXiv:2402.17322,
   https://arxiv.org/abs/2402.17322. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17322.PseudoDisksGrid

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Triangle Winding and Extreme-Pair Total Order (`obs-twopairs`)

This module proves the triangle signed-winding characterization `polySignedWind_triangle`,
the quadrilateral no-opposite-signs lemma `quad_winding_no_opposite_signs`, and the extreme-pair
theorem `exists_min_max_edge` for similarly-sized fat pseudo-disks (`arXiv:2402.17322`,
`main.tex:494-525`).
-/

public section

namespace Papers.arxiv_2402_17322

open Complex Filter Metric Set Topology

/-! ### Triangle winding sign, quadrilateral difference, and `obs-twopairs` -/

section TriangleAndTwoPairs

private theorem signedRayCross_origin_of_det_pos {p q : ℂ} (hdet : 0 < det2 p q) :
    signedRayCross p q 0 = if p.im ≤ 0 ∧ 0 < q.im then 1 else 0 := by
  classical
  by_cases hup : p.im ≤ 0 ∧ 0 < q.im
  · have hpq : p.im < q.im := by linarith
    have hrc : Cslib.Polygonal.RayCrosses p q 0 := by
      refine ⟨by simp [min_eq_left hpq.le, hup.1], by simp [max_eq_right hpq.le, hup.2], ?_⟩
      simp only [Cslib.Polygonal.horizontalIntercept, Complex.zero_im, Complex.zero_re]
      have hden : 0 < q.im - p.im := by linarith
      have heq : p.re + -p.im / (q.im - p.im) * (q.re - p.re) =
          det2 p q / (q.im - p.im) := by
        simp only [det2_apply]; field_simp [hden.ne']; ring
      simp only [zero_sub]
      rw [heq]; exact div_pos hdet hden
    simp [hup, signedRayCross_of_rayCrosses_of_lt hrc hpq]
  · simp only [hup, ↓reduceIte]
    apply signedRayCross_of_not_rayCrosses
    intro hrc
    rcases hrc with ⟨hmin, hmax, hre⟩
    simp only [Complex.zero_im, Complex.zero_re,
      Cslib.Polygonal.horizontalIntercept] at hmin hmax hre
    rcases lt_trichotomy p.im q.im with hpq | hpq | hpq
    · rw [min_eq_left hpq.le] at hmin
      rw [max_eq_right hpq.le] at hmax
      exact hup ⟨hmin, hmax⟩
    · rw [min_eq_left hpq.le] at hmin
      rw [max_eq_right hpq.le] at hmax
      linarith
    · rw [min_eq_right hpq.le] at hmin
      rw [max_eq_left hpq.le] at hmax
      have hden : q.im - p.im < 0 := by linarith
      have heq : p.re + -p.im / (q.im - p.im) * (q.re - p.re) =
          det2 p q / (q.im - p.im) := by
        simp only [det2_apply]; field_simp [hden.ne]; ring
      simp only [zero_sub] at hre
      rw [heq] at hre
      have hneg : det2 p q / (q.im - p.im) < 0 := div_neg_of_pos_of_neg hdet hden
      linarith

private theorem signedRayCross_origin_of_det_neg {p q : ℂ} (hdet : det2 p q < 0) :
    signedRayCross p q 0 = if q.im ≤ 0 ∧ 0 < p.im then -1 else 0 := by
  have hdet' : 0 < det2 q p := by simp only [det2_apply] at hdet ⊢; linarith
  rw [signedRayCross_reverse q p 0, signedRayCross_origin_of_det_pos hdet']
  split_ifs <;> omega

/-- Exact winding number of a triangle `[a, b, c]` at any point `x ∉ polyTrace [a, b, c]`:
`0` outside `convexHull ℝ {a, b, c}`, and `sign(det2 (b - a) (c - a))` inside. -/
theorem polySignedWind_triangle (a b c x : ℂ) (hx : x ∉ polyTrace [a, b, c]) :
    polySignedWind [a, b, c] x =
      @ite _ (x ∈ convexHull ℝ ({a, b, c} : Set ℂ)) (Classical.propDecidable _)
        (@ite _ (0 < det2 (b - a) (c - a)) (Classical.propDecidable _) 1
          (@ite _ (det2 (b - a) (c - a) < 0) (Classical.propDecidable _) (-1) 0))
        0 := by
  classical
  by_cases hmem : x ∈ convexHull ℝ ({a, b, c} : Set ℂ)
  · simp only [hmem, ↓reduceIte]
    -- Represent `x` as a convex combination `s • a + t • b + u • c`.
    rw [convexHull_insert (show ({b, c} : Set ℂ).Nonempty from ⟨b, by simp⟩),
      convexHull_pair] at hmem
    obtain ⟨y, hy, w, hw, s, r, hs, hr, hsr, hxcomb⟩ := mem_convexJoin.mp hmem
    have hya : y = a := Set.mem_singleton_iff.mp hy
    rw [hya] at hxcomb
    obtain ⟨t', u', ht', hu', htu', rfl⟩ := hw
    set t : ℝ := r * t'
    set u : ℝ := r * u'
    have hsum : s + t + u = 1 := by simp only [t, u]; nlinarith
    have hx_eq : s • a + t • b + u • c = x := by
      simp only [t, u, ← hxcomb, smul_add, mul_smul]; abel
    have hs_pos : 0 < s := by
      by_contra hle
      have hs0 : s = 0 := by linarith
      apply hx
      rw [polyTrace_eq_biUnion_polyEdges]
      simp only [Set.mem_iUnion, exists_prop]
      refine ⟨(b, c), by simp [polyEdges_cons], ?_⟩
      have hr1 : r = 1 := by linarith
      have hxbc : t' • b + u' • c = x := by
        simpa [hs0, hr1, t, u] using hx_eq
      exact ⟨t', u', ht', hu', htu', hxbc⟩
    have ht_pos : 0 < t := by
      by_contra hle
      have ht0 : t = 0 := by have : 0 ≤ t := mul_nonneg hr ht'; linarith
      apply hx
      rw [polyTrace_eq_biUnion_polyEdges]
      simp only [Set.mem_iUnion, exists_prop]
      refine ⟨(c, a), by simp [polyEdges_cons], ?_⟩
      have hxca : u • c + s • a = x := by
        have := hx_eq; rw [ht0, zero_smul, add_zero, add_comm] at this; exact this
      exact ⟨u, s, mul_nonneg hr hu', hs, by linarith, hxca⟩
    have hu_pos : 0 < u := by
      by_contra hle
      have hu0 : u = 0 := by have : 0 ≤ u := mul_nonneg hr hu'; linarith
      apply hx
      rw [polyTrace_eq_biUnion_polyEdges]
      simp only [Set.mem_iUnion, exists_prop]
      refine ⟨(a, b), by simp [polyEdges_cons], ?_⟩
      have hxab : s • a + t • b = x := by
        have := hx_eq; rw [hu0, zero_smul, add_zero] at this; exact this
      exact ⟨s, t, hs, mul_nonneg hr ht', by linarith, hxab⟩
    set a' := a - x
    set b' := b - x
    set c' := c - x
    have hlin : s • a' + t • b' + u • c' = 0 := by
      simp only [a', b', c', smul_sub]
      have h1 : (s + t + u) • x = x := by rw [hsum, one_smul]
      rw [add_smul, add_smul] at h1
      linear_combination hx_eq - h1
    have hre0 : s * a'.re + t * b'.re + u * c'.re = 0 := by
      have := congrArg Complex.re hlin; simpa using this
    have him0 : s * a'.im + t * b'.im + u * c'.im = 0 := by
      have := congrArg Complex.im hlin; simpa using this
    set D := det2 (b - a) (c - a)
    have hD_eq : D = det2 a' b' + det2 b' c' + det2 c' a' := by
      simp only [D, det2_apply, a', b', c', Complex.sub_re, Complex.sub_im]; ring
    have hdet_ab : det2 a' b' = u * D := by
      rw [hD_eq]
      simp only [det2_apply]
      linear_combination -(a'.re * b'.im - a'.im * b'.re) * hsum -
        (a'.im - b'.im) * hre0 - (b'.re - a'.re) * him0
    have hdet_bc : det2 b' c' = s * D := by
      rw [hD_eq]
      simp only [det2_apply]
      linear_combination -(b'.re * c'.im - b'.im * c'.re) * hsum -
        (b'.im - c'.im) * hre0 - (c'.re - b'.re) * him0
    have hdet_ca : det2 c' a' = t * D := by
      rw [hD_eq]
      simp only [det2_apply]
      linear_combination -(c'.re * a'.im - c'.im * a'.re) * hsum -
        (c'.im - a'.im) * hre0 - (a'.re - c'.re) * him0
    have hwind_eq : polySignedWind [a, b, c] x =
        signedRayCross a' b' 0 + signedRayCross b' c' 0 + signedRayCross c' a' 0 := by
      rw [polySignedWind_eq_sum_map, polyEdges_cons]
      simp only [List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [signedRayCross_translate a b x, signedRayCross_translate b c x,
        signedRayCross_translate c a x]
      ring
    rw [hwind_eq]
    rcases lt_trichotomy (0 : ℝ) D with hDpos | hDzero | hDneg
    · simp only [hDpos, ↓reduceIte]
      rw [signedRayCross_origin_of_det_pos (by nlinarith only [hu_pos, hDpos, hdet_ab]),
        signedRayCross_origin_of_det_pos (by nlinarith only [hs_pos, hDpos, hdet_bc]),
        signedRayCross_origin_of_det_pos (by nlinarith only [ht_pos, hDpos, hdet_ca])]
      by_cases ha : a'.im ≤ 0 <;> by_cases hb : b'.im ≤ 0 <;> by_cases hc : c'.im ≤ 0
      · exfalso
        have ha0 : a'.im = 0 := by nlinarith only [hs_pos, ht_pos, hu_pos, ha, hb, hc, him0]
        have hb0 : b'.im = 0 := by nlinarith only [hs_pos, ht_pos, hu_pos, ha, hb, hc, him0]
        have : det2 a' b' = 0 := by simp [det2_apply, ha0, hb0]
        nlinarith only [hu_pos, hDpos, hdet_ab, this]
      · simp [ha, hb, hc, not_le.mp hc]
      · simp [ha, hb, hc, not_le.mp hb]
      · simp [ha, hb, hc, not_le.mp hb, not_le.mp hc]
      · simp [ha, hb, hc, not_le.mp ha]
      · simp [ha, hb, hc, not_le.mp ha, not_le.mp hc]
      · simp [ha, hb, hc, not_le.mp ha, not_le.mp hb]
      · exfalso; push Not at ha hb hc; nlinarith only [hs_pos, ht_pos, hu_pos, ha, hb, hc, him0]
    · exfalso
      -- `D = 0` means `a, b, c` are collinear; then `x` lies on one of the 3 boundary segments.
      have hab0 : det2 a' b' = 0 := by rw [hdet_ab, ← hDzero, mul_zero]
      have hbc0 : det2 b' c' = 0 := by rw [hdet_bc, ← hDzero, mul_zero]
      -- Since `a', b', c'` lie on a 1D line through `0`, `x ∈ segment a b ∪ segment b c ∪ segment c
      -- a`.
      have hne_a : a' ≠ 0 := fun h0 ↦ hx (by
        rw [polyTrace_eq_biUnion_polyEdges]
        exact Set.mem_iUnion₂.mpr ⟨(a, b), by simp [polyEdges_cons],
          by rw [show x = a from (sub_eq_zero.mp h0).symm]; exact left_mem_segment ℝ a b⟩)
      have hne_b : b' ≠ 0 := fun h0 ↦ hx (by
        rw [polyTrace_eq_biUnion_polyEdges]
        exact Set.mem_iUnion₂.mpr ⟨(b, c), by simp [polyEdges_cons],
          by rw [show x = b from (sub_eq_zero.mp h0).symm]; exact left_mem_segment ℝ b c⟩)
      have hne_c : c' ≠ 0 := fun h0 ↦ hx (by
        rw [polyTrace_eq_biUnion_polyEdges]
        exact Set.mem_iUnion₂.mpr ⟨(c, a), by simp [polyEdges_cons],
          by rw [show x = c from (sub_eq_zero.mp h0).symm]; exact left_mem_segment ℝ c a⟩)
      -- Express `b' = λ • a'` and `c' = μ • a'`.
      have hcol : ∀ w : ℂ, det2 a' w = 0 → ∃ k : ℝ, w = k • a' := by
        intro w hw
        have hnsq : 0 < a'.re ^ 2 + a'.im ^ 2 := by
          have : 0 < Complex.normSq a' := Complex.normSq_pos.mpr hne_a
          simpa [Complex.normSq_apply, sq] using this
        refine ⟨(a'.re * w.re + a'.im * w.im) / (a'.re ^ 2 + a'.im ^ 2), ?_⟩
        apply Complex.ext
        · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          simp only [det2_apply] at hw
          field_simp [hnsq.ne']; linear_combination -a'.im * hw
        · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero]
          simp only [det2_apply] at hw
          field_simp [hnsq.ne']; linear_combination a'.re * hw
      obtain ⟨kb, hkb⟩ := hcol b' hab0
      obtain ⟨kc, hkc⟩ := hcol c' (by
        have hca0 : det2 c' a' = 0 := by rw [hdet_ca, ← hDzero, mul_zero]
        simp only [det2_apply] at hca0 ⊢; linarith)
      have hsum_k : s + t * kb + u * kc = 0 := by
        have h1 : (s + t * kb + u * kc) • a' = 0 := by
          simp only [add_smul, mul_smul, ← hkb, ← hkc]; exact hlin
        exact (smul_eq_zero.mp h1).resolve_right hne_a
      -- At least one of `kb, kc` is `< 0`, giving `0 ∈ segment a' b'` or `0 ∈ segment a' c'`.
      have hneg_one : kb < 0 ∨ kc < 0 := by
        by_contra hge; push Not at hge; nlinarith
      rcases hneg_one with hkb_neg | hkc_neg
      · apply hx
        rw [polyTrace_eq_biUnion_polyEdges]
        refine Set.mem_iUnion₂.mpr ⟨(a, b), by simp [polyEdges_cons], ?_⟩
        refine ⟨(-kb) / (1 - kb), 1 / (1 - kb), div_nonneg (by linarith) (by linarith),
          div_nonneg zero_le_one (by linarith), ?_, ?_⟩
        · field_simp [show (1 : ℝ) - kb ≠ 0 by linarith]; ring
        have hsub : ((-kb) / (1 - kb)) • a' + (1 / (1 - kb)) • b' = 0 := by
          rw [hkb, smul_smul, ← add_smul]
          have : (-kb) / (1 - kb) + 1 / (1 - kb) * kb = 0 := by
            field_simp [show (1 : ℝ) - kb ≠ 0 by linarith]; ring
          rw [this, zero_smul]
        have h1 : ((-kb) / (1 - kb) + 1 / (1 - kb)) • x = x := by
          rw [show (-kb) / (1 - kb) + 1 / (1 - kb) = 1 by
            field_simp [show (1 : ℝ) - kb ≠ 0 by linarith]; ring, one_smul]
        simp only [a', b', smul_sub] at hsub
        rw [add_smul] at h1
        linear_combination hsub + h1
      · apply hx
        rw [polyTrace_eq_biUnion_polyEdges]
        refine Set.mem_iUnion₂.mpr ⟨(c, a), by simp [polyEdges_cons], ?_⟩
        refine ⟨1 / (1 - kc), (-kc) / (1 - kc), div_nonneg zero_le_one (by linarith),
          div_nonneg (by linarith) (by linarith), ?_, ?_⟩
        · field_simp [show (1 : ℝ) - kc ≠ 0 by linarith]; ring
        have hsub : (1 / (1 - kc)) • c' + ((-kc) / (1 - kc)) • a' = 0 := by
          rw [hkc, smul_smul, ← add_smul]
          have : 1 / (1 - kc) * kc + (-kc) / (1 - kc) = 0 := by
            field_simp [show (1 : ℝ) - kc ≠ 0 by linarith]; ring
          rw [this, zero_smul]
        have h1 : (1 / (1 - kc) + (-kc) / (1 - kc)) • x = x := by
          rw [show 1 / (1 - kc) + (-kc) / (1 - kc) = 1 by
            field_simp [show (1 : ℝ) - kc ≠ 0 by linarith]; ring, one_smul]
        simp only [a', c', smul_sub] at hsub
        rw [add_smul] at h1
        linear_combination hsub + h1
    · simp only [not_lt.mpr hDneg.le, hDneg, ↓reduceIte]
      rw [signedRayCross_origin_of_det_neg (by nlinarith only [hu_pos, hDneg, hdet_ab]),
        signedRayCross_origin_of_det_neg (by nlinarith only [hs_pos, hDneg, hdet_bc]),
        signedRayCross_origin_of_det_neg (by nlinarith only [ht_pos, hDneg, hdet_ca])]
      by_cases ha : a'.im ≤ 0 <;> by_cases hb : b'.im ≤ 0 <;> by_cases hc : c'.im ≤ 0
      · exfalso
        have ha0 : a'.im = 0 := by nlinarith only [hs_pos, ht_pos, hu_pos, ha, hb, hc, him0]
        have hb0 : b'.im = 0 := by nlinarith only [hs_pos, ht_pos, hu_pos, ha, hb, hc, him0]
        have : det2 a' b' = 0 := by simp [det2_apply, ha0, hb0]
        nlinarith only [hu_pos, hDneg, hdet_ab, this]
      · simp [ha, hb, hc, not_le.mp hc]
      · simp [ha, hb, hc, not_le.mp hb]
      · simp [ha, hb, hc, not_le.mp hb, not_le.mp hc]
      · simp [ha, hb, hc, not_le.mp ha]
      · simp [ha, hb, hc, not_le.mp ha, not_le.mp hc]
      · simp [ha, hb, hc, not_le.mp ha, not_le.mp hb]
      · exfalso; push Not at ha hb hc; nlinarith only [hs_pos, ht_pos, hu_pos, ha, hb, hc, him0]
  · simp only [hmem, ↓reduceIte]
    by_contra hne
    have hfh := mem_filledHull_of_polySignedWind_ne_zero [a, b, c] hne
    have hsub : polyTrace [a, b, c] ⊆ convexHull ℝ ({a, b, c} : Set ℂ) := by
      intro w hw
      rw [polyTrace_eq_biUnion_polyEdges] at hw
      obtain ⟨e, he, hwe⟩ := Set.mem_iUnion₂.mp hw
      have hconv := convex_convexHull ℝ ({a, b, c} : Set ℂ)
      have ha : a ∈ convexHull ℝ ({a, b, c} : Set ℂ) := subset_convexHull ℝ _ (by simp)
      have hb : b ∈ convexHull ℝ ({a, b, c} : Set ℂ) := subset_convexHull ℝ _ (by simp)
      have hc : c ∈ convexHull ℝ ({a, b, c} : Set ℂ) := subset_convexHull ℝ _ (by simp)
      simp only [polyEdges_cons, List.cons_append, List.nil_append, List.zip_cons_cons,
        List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact hconv.segment_subset ha hb hwe
      · exact hconv.segment_subset hb hc hwe
      · exact hconv.segment_subset hc ha hwe
    have hcomp : IsCompact (convexHull ℝ ({a, b, c} : Set ℂ)) := by
      have heq : convexHull ℝ ({a, b, c} : Set ℂ) =
          (fun p : ℝ × ℝ ↦ (1 - p.1) • a + p.1 • ((1 - p.2) • b + p.2 • c)) ''
            (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
        rw [convexHull_insert (show ({b, c} : Set ℂ).Nonempty from ⟨b, by simp⟩), convexHull_pair]
        ext z
        simp only [mem_convexJoin, Set.mem_singleton_iff, exists_eq_left, segment_eq_image,
          Set.mem_image, Set.mem_prod, Prod.exists]
        constructor
        · rintro ⟨w, ⟨t, ht, rfl⟩, s, hs, rfl⟩
          exact ⟨s, t, ⟨hs, ht⟩, rfl⟩
        · rintro ⟨s, t, ⟨hs, ht⟩, rfl⟩
          exact ⟨(1 - t) • b + t • c, ⟨t, ht, rfl⟩, s, hs, rfl⟩
      rw [heq]
      exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
    have hfh_sub : TauCeti.filledHull (polyTrace [a, b, c]) ⊆ convexHull ℝ ({a, b, c} : Set ℂ) := by
      have hne_tr : (polyTrace [a, b, c]).Nonempty := ⟨a, by
        rw [polyTrace_eq_biUnion_polyEdges]
        exact Set.mem_iUnion₂.mpr ⟨(a, b), by simp [polyEdges_cons], left_mem_segment ℝ a b⟩⟩
      exact (TauCeti.filledHull_subset_closedConvexHull hne_tr).trans
        (closedConvexHull_min hsub (convex_convexHull ℝ _) hcomp.isClosed)
    exact hmem (hfh_sub hfh)

/-- Winding number of a closed 4-gon `[z, o₁, z', o₂]` equals the difference of the two triangles
`[z, o₁, z']` and `[z, o₂, z']`. -/
theorem polySignedWind_quad_eq_sub (z z' o₁ o₂ x : ℂ) :
    polySignedWind [z, o₁, z', o₂] x =
      polySignedWind [z, o₁, z'] x - polySignedWind [z, o₂, z'] x := by
  rw [polySignedWind_eq_sum_map, polySignedWind_eq_sum_map, polySignedWind_eq_sum_map,
    polyEdges_cons, polyEdges_cons, polyEdges_cons]
  simp only [List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have h1 := signedRayCross_reverse o₂ z' x
  have h2 := signedRayCross_reverse z o₂ x
  omega

/-- Winding number of a closed 4-gon `[z, o₁, z', o₂]` also splits at any crossing point `v` into
`polySignedWind [z, v, o₂] x + polySignedWind [v, o₁, z'] x` when `v ∈ segment ℝ z o₁` and
`v ∈ segment ℝ z' o₂`. -/
theorem polySignedWind_quad_split_at_crossing {z z' o₁ o₂ v : ℂ}
    (hv1 : v ∈ openSegment ℝ z o₁) (hv2 : v ∈ openSegment ℝ z' o₂) (x : ℂ) :
    polySignedWind [z, o₁, z', o₂] x =
      polySignedWind [z, v, o₂] x + polySignedWind [v, o₁, z'] x := by
  have hsplit : ∀ {a b m : ℂ}, m ∈ openSegment ℝ a b →
      signedRayCross a m x + signedRayCross m b x = signedRayCross a b x := by
    intro a b m hm
    obtain ⟨r, s, hr, hs, hrs, hcomb⟩ := hm
    have hs_mem : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs, by linarith⟩
    have hlm : AffineMap.lineMap a b s = m := by
      rw [AffineMap.lineMap_apply_module', ← hcomb]
      have : r = 1 - s := by linarith
      rw [this, sub_smul, one_smul, smul_sub]; abel
    simpa [hlm] using signedRayCross_split a b x hs_mem
  have h1 := hsplit hv1
  have h2 := hsplit hv2
  rw [polySignedWind_eq_sum_map, polySignedWind_eq_sum_map, polySignedWind_eq_sum_map,
    polyEdges_cons, polyEdges_cons, polyEdges_cons]
  simp only [List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  omega

/-- **Core no-opposite-signs lemma (`obs-twopairs`, `main.tex:506-524`)**: for any two intersecting
obstacle pairs `(O₁, O'₁)` and `(O₂, O'₂)` from distinct cells `(□, □')` in a
`FatPseudoDiskFamily` avoiding `X`, the closed 4-gon `[z, o₁, z', o₂]` cannot have winding `+1` at
one point `x₁ ∈ X` and `-1` at another point `x₂ ∈ X`. -/
theorem quad_winding_no_opposite_signs {ι : Type*} {rMinus rPlus : ℝ} {𝒪 : Finset ι}
    {obj : ι → Set ℂ} (hfat : FatPseudoDiskFamily rMinus rPlus 𝒪 obj)
    {X : Finset ℂ} (havoid : ∀ i ∈ 𝒪, ∀ x ∈ X, x ∉ obj i)
    {z z' : ℂ} (hzz' : z ≠ z')
    {i₁ j₁ i₂ j₂ : ι} (hi₁ : i₁ ∈ 𝒪) (hj₁ : j₁ ∈ 𝒪) (hi₂ : i₂ ∈ 𝒪) (hj₂ : j₂ ∈ 𝒪)
    (hz1 : z ∈ interior (obj i₁)) (hz2 : z ∈ interior (obj i₂))
    (hz'1 : z' ∈ interior (obj j₁)) (hz'2 : z' ∈ interior (obj j₂))
    {o₁ o₂ : ℂ} (ho₁ : o₁ ∈ obj i₁ ∩ obj j₁) (ho₂ : o₂ ∈ obj i₂ ∩ obj j₂)
    {x₁ x₂ : ℂ} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X)
    (hw₁ : polySignedWind [z, o₁, z', o₂] x₁ = 1)
    (hw₂ : polySignedWind [z, o₁, z', o₂] x₂ = -1) : False := by
  have hseg_av : ∀ {k : ι}, k ∈ 𝒪 → ∀ {a b x : ℂ}, a ∈ obj k → b ∈ obj k → x ∈ X →
      x ∉ segment ℝ a b := by
    intro k hk a b x ha hb hx hxe
    exact havoid k hk x hx ((hfat.convex k hk).segment_subset ha hb hxe)
  have hx1_not_tr : x₁ ∉ polyTrace [z, o₁, z', o₂] := by
    intro hmem
    rw [polyTrace_eq_biUnion_polyEdges] at hmem
    obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.mp hmem
    simp only [polyEdges_cons, List.cons_append, List.nil_append, List.zip_cons_cons,
      List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact hseg_av hi₁ (interior_subset hz1) ho₁.1 hx₁ hxe
    · exact hseg_av hj₁ ho₁.2 (interior_subset hz'1) hx₁ hxe
    · exact hseg_av hj₂ (interior_subset hz'2) ho₂.2 hx₁ hxe
    · exact hseg_av hi₂ ho₂.1 (interior_subset hz2) hx₁ hxe
  have hx2_not_tr : x₂ ∉ polyTrace [z, o₁, z', o₂] := by
    intro hmem
    rw [polyTrace_eq_biUnion_polyEdges] at hmem
    obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.mp hmem
    simp only [polyEdges_cons, List.cons_append, List.nil_append, List.zip_cons_cons,
      List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact hseg_av hi₁ (interior_subset hz1) ho₁.1 hx₂ hxe
    · exact hseg_av hj₁ ho₁.2 (interior_subset hz'1) hx₂ hxe
    · exact hseg_av hj₂ (interior_subset hz'2) ho₂.2 hx₂ hxe
    · exact hseg_av hi₂ ho₂.1 (interior_subset hz2) hx₂ hxe
  -- Helper: a single triangle whose interior sign is fixed cannot take both `+1` and `-1`.
  have htri_no_both : ∀ a b c : ℂ, x₁ ∉ polyTrace [a, b, c] → x₂ ∉ polyTrace [a, b, c] →
      polySignedWind [a, b, c] x₁ = 1 → polySignedWind [a, b, c] x₂ = -1 → False := by
    intro a b c h1 h2 w1 w2
    rw [polySignedWind_triangle a b c x₁ h1] at w1
    rw [polySignedWind_triangle a b c x₂ h2] at w2
    split_ifs at w1 w2
    omega
  have htri_no_both_symm : ∀ a b c : ℂ, x₁ ∉ polyTrace [a, b, c] → x₂ ∉ polyTrace [a, b, c] →
      polySignedWind [a, b, c] x₁ = -1 → polySignedWind [a, b, c] x₂ = 1 → False := by
    intro a b c h1 h2 w1 w2
    rw [polySignedWind_triangle a b c x₁ h1] at w1
    rw [polySignedWind_triangle a b c x₂ h2] at w2
    split_ifs at w1 w2
    omega
  -- Helper for crossing of opposite segments `[z, o₁]` and `[z', o₂]`:
  have hcross_opp : ∀ {a b c d : ℂ} {ia jb : ι} (hia : ia ∈ 𝒪) (hjb : jb ∈ 𝒪)
      (ha : a ∈ interior (obj ia)) (hb : b ∈ obj ia)
      (hc : c ∈ interior (obj jb)) (hd : d ∈ obj jb)
      (v : ℂ), v ∈ openSegment ℝ a b → v ∈ openSegment ℝ c d →
      (∀ x ∈ X, x ∉ polyTrace [a, v, d] ∧ x ∉ polyTrace [v, b, c]) →
      (polySignedWind [a, v, d] x₁ + polySignedWind [v, b, c] x₁ = 1) →
      (polySignedWind [a, v, d] x₂ + polySignedWind [v, b, c] x₂ = -1) → False := by
    intro a b c d ia jb hia hjb ha hb hc hd v hv1 hv2 htr hw1' hw2'
    have hdet_eq : det2 (b - a) (d - c) = 0 ∨ det2 (b - a) (d - c) ≠ 0 := eq_or_ne _ _
    rcases hdet_eq with hcol | hnoncol
    · -- Collinear: both triangles are degenerate so winding is `0`.
      have h0_1 : det2 (v - a) (d - a) = 0 := by
        obtain ⟨r₁, s₁, hr₁, hs₁, hrs₁, hv_eq1⟩ := hv1
        obtain ⟨r₂, s₂, hr₂, hs₂, hrs₂, hv_eq2⟩ := hv2
        have hba : v - a = s₁ • (b - a) := by
          have hr1 : r₁ = 1 - s₁ := by linarith
          rw [← hv_eq1, hr1, sub_smul, one_smul, smul_sub]; abel
        have hdc : d - v = r₂ • (d - c) := by
          have hs2 : s₂ = 1 - r₂ := by linarith
          rw [← hv_eq2, hs2, sub_smul, one_smul, smul_sub]; abel
        have hda : d - a = s₁ • (b - a) + r₂ • (d - c) := by linear_combination hba + hdc
        rw [hba, hda]
        simp only [det2_apply, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        simp only [det2_apply] at hcol
        linear_combination s₁ * r₂ * hcol
      have h0_2 : det2 (b - v) (c - v) = 0 := by
        obtain ⟨r₁, s₁, hr₁, hs₁, hrs₁, hv_eq1⟩ := hv1
        obtain ⟨r₂, s₂, hr₂, hs₂, hrs₂, hv_eq2⟩ := hv2
        have hbv : b - v = r₁ • (b - a) := by
          have hs1 : s₁ = 1 - r₁ := by linarith
          rw [← hv_eq1, hs1, sub_smul, one_smul, smul_sub]; abel
        have hcv : c - v = (-s₂) • (d - c) := by
          have hr2 : r₂ = 1 - s₂ := by linarith
          rw [← hv_eq2, hr2, sub_smul, one_smul, neg_smul, smul_sub]; abel
        rw [hbv, hcv]
        simp only [det2_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        simp only [det2_apply] at hcol
        linear_combination -(r₁ * s₂) * hcol
      have w1a := polySignedWind_triangle a v d x₁ (htr x₁ hx₁).1
      have w1b := polySignedWind_triangle v b c x₁ (htr x₁ hx₁).2
      simp only [h0_1, h0_2, lt_irrefl, ↓reduceIte, ite_self] at w1a w1b
      omega
    · -- Non-collinear crossing at `v ∈ interior (obj ia) ∩ interior (obj jb)`.
      have hv_ia : v ∈ interior (obj ia) :=
        (hfat.convex ia hia).openSegment_interior_self_subset_interior ha hb hv1
      have hv_jb : v ∈ interior (obj jb) :=
        (hfat.convex jb hjb).openSegment_interior_self_subset_interior hc hd hv2
      -- One of `d ∈ obj ia`, `c ∈ obj ia`, `a ∈ obj jb`, `b ∈ obj jb` MUST hold!
      have hcover : d ∈ obj ia ∨ c ∈ obj ia ∨ a ∈ obj jb ∨ b ∈ obj jb := by
        by_contra hnone
        push Not at hnone
        rcases hnone with ⟨hd_ia, hc_ia, ha_jb, hb_jb⟩
        by_cases hij : ia = jb
        · subst hij; exact hd_ia hd
        · exact four_wedge_pseudoDisk_contradiction
            (hfat.convex ia hia) (hfat.isClosed ia hia) (hfat.isCompact hia).isBounded
            (hfat.convex jb hjb) (hfat.isClosed jb hjb) (hfat.isCompact hjb).isBounded
            (hfat.pseudoDisk ia hia jb hjb hij).1 (hfat.pseudoDisk ia hia jb hjb hij).2
            hv_ia hv_jb (interior_subset ha) hb (interior_subset hc) hd
            ha_jb hb_jb hc_ia hd_ia hv1 hv2 hnoncol
      -- Whichever holds makes one of the two triangles wholly contained in `obj ia` or `obj jb`,
      -- hence avoiding `X`, leaving only the OTHER triangle to carry both `+1` and `-1`!
      have htri_zero : ∀ {p₁ p₂ p₃ : ℂ} {k : ι}, k ∈ 𝒪 →
          p₁ ∈ obj k → p₂ ∈ obj k → p₃ ∈ obj k →
          ∀ x ∈ X, x ∉ polyTrace [p₁, p₂, p₃] → polySignedWind [p₁, p₂, p₃] x = 0 := by
        intro p₁ p₂ p₃ k hk h1 h2 h3 x hx hxtr
        rw [polySignedWind_triangle p₁ p₂ p₃ x hxtr]
        have hnot_ch : x ∉ convexHull ℝ ({p₁, p₂, p₃} : Set ℂ) := fun hch ↦ by
          have hsub : convexHull ℝ ({p₁, p₂, p₃} : Set ℂ) ⊆ obj k :=
            convexHull_min
              (by
                intro u hu
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
                rcases hu with rfl | rfl | rfl <;> assumption)
              (hfat.convex k hk)
          exact havoid k hk x hx (hsub hch)
        simp [hnot_ch]
      rcases hcover with hd_ia | hc_ia | ha_jb | hb_jb
      · have z1 := htri_zero hia (interior_subset ha)
          (interior_subset hv_ia) hd_ia x₁ hx₁ (htr x₁ hx₁).1
        have z2 := htri_zero hia (interior_subset ha)
          (interior_subset hv_ia) hd_ia x₂ hx₂ (htr x₂ hx₂).1
        exact htri_no_both v b c (htr x₁ hx₁).2 (htr x₂ hx₂).2 (by omega) (by omega)
      · have z1 := htri_zero hia (interior_subset hv_ia) hb hc_ia x₁ hx₁ (htr x₁ hx₁).2
        have z2 := htri_zero hia (interior_subset hv_ia) hb hc_ia x₂ hx₂ (htr x₂ hx₂).2
        exact htri_no_both a v d (htr x₁ hx₁).1 (htr x₂ hx₂).1 (by omega) (by omega)
      · have z1 := htri_zero hjb ha_jb (interior_subset hv_jb) hd x₁ hx₁ (htr x₁ hx₁).1
        have z2 := htri_zero hjb ha_jb (interior_subset hv_jb) hd x₂ hx₂ (htr x₂ hx₂).1
        exact htri_no_both v b c (htr x₁ hx₁).2 (htr x₂ hx₂).2 (by omega) (by omega)
      · have z1 := htri_zero hjb (interior_subset hv_jb) hb_jb (interior_subset hc)
          x₁ hx₁ (htr x₁ hx₁).2
        have z2 := htri_zero hjb (interior_subset hv_jb) hb_jb (interior_subset hc)
          x₂ hx₂ (htr x₂ hx₂).2
        exact htri_no_both a v d (htr x₁ hx₁).1 (htr x₂ hx₂).1 (by omega) (by omega)
  -- Check if `[z, o₁, z', o₂]` is a simple polygon!
  by_cases hsimp : IsSimplePoly [z, o₁, z', o₂]
  · -- Simple polygon: `polySignedWind` is constant on `filledHull \ polyTrace`!
    have hx1Ω : x₁ ∈ TauCeti.filledHull (polyTrace [z, o₁, z', o₂]) \ polyTrace [z, o₁, z', o₂] :=
      ⟨mem_filledHull_of_polySignedWind_ne_zero _ (by omega), hx1_not_tr⟩
    have hx2Ω : x₂ ∈ TauCeti.filledHull (polyTrace [z, o₁, z', o₂]) \ polyTrace [z, o₁, z', o₂] :=
      ⟨mem_filledHull_of_polySignedWind_ne_zero _ (by omega), hx2_not_tr⟩
    have heq := polySignedWind_eq_of_isSimple hsimp hx1Ω hx2Ω
    omega
  · -- Not simple: either a degenerate edge, consecutive reversal, or opposite-edge intersection!
    -- First handle degenerate edges (`z = o₁`, `o₁ = z'`, `z' = o₂`, `o₂ = z`).
    by_cases hzo1 : z = o₁
    · subst hzo1
      have hdrop : ∀ x, polySignedWind [z, z, z', o₂] x = polySignedWind [z, z', o₂] x := fun x ↦ by
        rw [polySignedWind_eq_sum_map, polySignedWind_eq_sum_map, polyEdges_cons, polyEdges_cons]
        simp [signedRayCross_self]
      have hsub : polyTrace [z, z', o₂] ⊆ polyTrace [z, z, z', o₂] := by
        intro w hw; rw [polyTrace_eq_biUnion_polyEdges] at hw ⊢
        obtain ⟨e, he, hwe⟩ := Set.mem_iUnion₂.mp hw
        exact Set.mem_iUnion₂.mpr ⟨e, by simp [polyEdges_cons] at he ⊢; tauto, hwe⟩
      exact htri_no_both z z' o₂ (fun h ↦ hx1_not_tr (hsub h)) (fun h ↦ hx2_not_tr (hsub h))
        (by rw [← hdrop]; exact hw₁) (by rw [← hdrop]; exact hw₂)
    by_cases ho1z' : o₁ = z'
    · subst ho1z'
      have hdrop : ∀ x, polySignedWind [z, o₁, o₁, o₂] x = polySignedWind [z, o₁, o₂] x :=
        fun x ↦ by
        rw [polySignedWind_eq_sum_map, polySignedWind_eq_sum_map, polyEdges_cons, polyEdges_cons]
        simp [signedRayCross_self]
      have hsub : polyTrace [z, o₁, o₂] ⊆ polyTrace [z, o₁, o₁, o₂] := by
        intro w hw; rw [polyTrace_eq_biUnion_polyEdges] at hw ⊢
        obtain ⟨e, he, hwe⟩ := Set.mem_iUnion₂.mp hw
        exact Set.mem_iUnion₂.mpr ⟨e, by simp [polyEdges_cons] at he ⊢; tauto, hwe⟩
      exact htri_no_both z o₁ o₂ (fun h ↦ hx1_not_tr (hsub h)) (fun h ↦ hx2_not_tr (hsub h))
        (by rw [← hdrop]; exact hw₁) (by rw [← hdrop]; exact hw₂)
    by_cases hz'o2 : z' = o₂
    · subst hz'o2
      have hdrop : ∀ x, polySignedWind [z, o₁, z', z'] x = polySignedWind [z, o₁, z'] x :=
        fun x ↦ by
        rw [polySignedWind_eq_sum_map, polySignedWind_eq_sum_map, polyEdges_cons, polyEdges_cons]
        simp [signedRayCross_self]
      have hsub : polyTrace [z, o₁, z'] ⊆ polyTrace [z, o₁, z', z'] := by
        intro w hw; rw [polyTrace_eq_biUnion_polyEdges] at hw ⊢
        obtain ⟨e, he, hwe⟩ := Set.mem_iUnion₂.mp hw
        exact Set.mem_iUnion₂.mpr ⟨e, by simp [polyEdges_cons] at he ⊢; tauto, hwe⟩
      exact htri_no_both z o₁ z' (fun h ↦ hx1_not_tr (hsub h)) (fun h ↦ hx2_not_tr (hsub h))
        (by rw [← hdrop]; exact hw₁) (by rw [← hdrop]; exact hw₂)
    by_cases ho2z : o₂ = z
    · subst ho2z
      have hdrop : ∀ x, polySignedWind [o₂, o₁, z', o₂] x = polySignedWind [o₂, o₁, z'] x :=
        fun x ↦ by
        rw [polySignedWind_eq_sum_map, polySignedWind_eq_sum_map, polyEdges_cons, polyEdges_cons]
        simp [signedRayCross_self]
      have hsub : polyTrace [o₂, o₁, z'] ⊆ polyTrace [o₂, o₁, z', o₂] := by
        intro w hw; rw [polyTrace_eq_biUnion_polyEdges] at hw ⊢
        obtain ⟨e, he, hwe⟩ := Set.mem_iUnion₂.mp hw
        exact Set.mem_iUnion₂.mpr ⟨e, by simp [polyEdges_cons] at he ⊢; tauto, hwe⟩
      exact htri_no_both o₂ o₁ z' (fun h ↦ hx1_not_tr (hsub h)) (fun h ↦ hx2_not_tr (hsub h))
        (by rw [← hdrop]; exact hw₁) (by rw [← hdrop]; exact hw₂)
    -- Next handle `o₁ = o₂` (degenerate 0-winding loop `[z, o₁, z', o₁]`).
    by_cases ho12 : o₁ = o₂
    · subst ho12
      rw [polySignedWind_quad_eq_sub, sub_self] at hw₁
      omega
    -- All 4 vertices `z, o₁, z', o₂` are pairwise distinct and all 4 edges are nondegenerate!
    have hnondeg : (polyOfList [z, o₁, z', o₂]).HasNondegenerateEdges := by
      intro i
      have hfin4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
      have hr0 : finRotate 4 0 = 1 := by decide
      have hr1 : finRotate 4 1 = 2 := by decide
      have hr2 : finRotate 4 2 = 3 := by decide
      have hr3 : finRotate 4 3 = 0 := by decide
      rw [polyOfList_apply, polyOfList_apply]
      change [z, o₁, z', o₂][i.1] ≠ [z, o₁, z', o₂][(finRotate 4 i).1]
      rcases hfin4 i with rfl | rfl | rfl | rfl
      · rw [hr0]; exact hzo1
      · rw [hr1]; exact ho1z'
      · rw [hr2]; exact hz'o2
      · rw [hr3]; exact ho2z
    -- Extract a bad edge intersection from `¬ IsSimplePoly`.
    have hbad : ∃ (a b : Fin 4) (v : ℂ), a ≠ b ∧
        v ∈ (polyOfList [z, o₁, z', o₂]).edgeSet ℝ a ∧
        v ∈ (polyOfList [z, o₁, z', o₂]).edgeSet ℝ b ∧
        ¬ ((b = finRotate 4 a ∧ v = polyOfList [z, o₁, z', o₂] b) ∨
           (a = finRotate 4 b ∧ v = polyOfList [z, o₁, z', o₂] a)) := by
      by_contra hall
      push Not at hall
      exact hsimp ((isSimplePoly_iff _).mpr ⟨by simp, hnondeg,
        fun a b v hne ha hb ↦ hall a b v hne ha hb⟩)
    obtain ⟨a, b, v, hab, hva, hvb, hnotc⟩ := hbad
    -- Helper: if two consecutive edges `p → q → r` intersect away from `q`, one collapses into the
    -- other so the 4-gon reduces to a single triangle!
    have hconsec_col : ∀ {p q r s : ℂ}, p ≠ q → q ≠ r →
        (∃ v, v ∈ segment ℝ p q ∧ v ∈ segment ℝ q r ∧ v ≠ q) →
        (∀ x, polySignedWind [z, o₁, z', o₂] x = polySignedWind [p, q, r, s] x) →
        polyTrace [p, q, r, s] = polyTrace [z, o₁, z', o₂] → False := by
      intro p q r s hpq hqr ⟨w, hwpq, hwqr, hwq⟩ hweq hteq
      have hcol : p ∈ segment ℝ q r ∨ r ∈ segment ℝ p q := by
        rw [segment_eq_image'] at hwpq hwqr
        obtain ⟨t₁, ht₁, h1⟩ := hwpq
        obtain ⟨t₂, ht₂, h2⟩ := hwqr
        have h1t1 : 0 < 1 - t₁ := by
          by_contra hle; have : t₁ = 1 := by linarith [ht₁.2]
          subst this; simp at h1; exact hwq h1.symm
        have ht2_pos : 0 < t₂ := by
          by_contra hle; have : t₂ = 0 := by linarith [ht₂.1]
          subst this; simp at h2; exact hwq h2.symm
        have hvec : (1 - t₁) • (p - q) = t₂ • (r - q) := by
          have ha : w - q = (1 - t₁) • (p - q) := by
            dsimp only at h1; rw [← h1, smul_sub, sub_smul, one_smul, smul_sub]; abel
          have hb : w - q = t₂ • (r - q) := by dsimp only at h2; rw [← h2]; abel
          exact ha.symm.trans hb
        rcases le_total (1 - t₁) t₂ with hle | hle
        · right; rw [segment_symm, segment_eq_image']
          refine ⟨(1 - t₁) / t₂, ⟨div_nonneg h1t1.le ht2_pos.le, (div_le_one ht2_pos).mpr hle⟩, ?_⟩
          have : ((1 - t₁) / t₂) • (p - q) = r - q := by
            rw [div_eq_inv_mul, mul_smul, hvec, inv_smul_smul₀ ht2_pos.ne']
          dsimp only; rw [this]; abel
        · left; rw [segment_eq_image']
          refine ⟨t₂ / (1 - t₁), ⟨div_nonneg ht2_pos.le h1t1.le, (div_le_one h1t1).mpr hle⟩, ?_⟩
          have : (t₂ / (1 - t₁)) • (r - q) = p - q := by
            rw [div_eq_inv_mul, mul_smul, ← hvec, inv_smul_smul₀ h1t1.ne']
          dsimp only; rw [this]; abel
      -- Dropping `q` yields the single triangle `[p, r, s]` with same winding and trace subset!
      have hpr_sub : segment ℝ p r ⊆ segment ℝ p q ∪ segment ℝ q r := by
        rcases hcol with hp | hr
        · exact ((convex_segment q r).segment_subset hp (right_mem_segment ℝ q r)).trans
            Set.subset_union_right
        · exact ((convex_segment p q).segment_subset (left_mem_segment ℝ p q) hr).trans
            Set.subset_union_left
      have hsub_tr : polyTrace [p, r, s] ⊆ polyTrace [p, q, r, s] := by
        intro u hu; rw [polyTrace_eq_biUnion_polyEdges] at hu ⊢
        obtain ⟨e, he, hue⟩ := Set.mem_iUnion₂.mp hu
        simp only [polyEdges_cons, List.cons_append, List.nil_append, List.zip_cons_cons,
          List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · rcases hpr_sub hue with h1 | h2
          · exact Set.mem_iUnion₂.mpr ⟨(p, q), by simp [polyEdges_cons], h1⟩
          · exact Set.mem_iUnion₂.mpr ⟨(q, r), by simp [polyEdges_cons], h2⟩
        · exact Set.mem_iUnion₂.mpr ⟨(r, s), by simp [polyEdges_cons], hue⟩
        · exact Set.mem_iUnion₂.mpr ⟨(s, p), by simp [polyEdges_cons], hue⟩
      have hsrc : ∀ x, signedRayCross p q x + signedRayCross q r x = signedRayCross p r x := by
        intro x
        by_cases hpr : p = r
        · subst hpr; rw [signedRayCross_reverse p q x, signedRayCross_self]; omega
        · rcases hcol with hp | hr
          · obtain ⟨t, ht, hlm⟩ : ∃ t ∈ Set.Ioo (0 : ℝ) 1, AffineMap.lineMap q r t = p := by
              rw [segment_eq_image] at hp; obtain ⟨t, ht, hteq⟩ := hp
              dsimp only at hteq
              refine ⟨t, ⟨lt_of_le_of_ne ht.1 (fun h0 ↦ hpq (by subst h0; simpa using hteq.symm)),
                lt_of_le_of_ne ht.2 (fun h1 ↦ hpr (by subst h1; simpa using hteq.symm))⟩, ?_⟩
              rw [AffineMap.lineMap_apply_module]; exact hteq
            have hsp := signedRayCross_split q r x ht
            rw [hlm, signedRayCross_reverse p q x] at hsp
            omega
          · obtain ⟨t, ht, hlm⟩ : ∃ t ∈ Set.Ioo (0 : ℝ) 1, AffineMap.lineMap p q t = r := by
              rw [segment_eq_image] at hr; obtain ⟨t, ht, hteq⟩ := hr
              dsimp only at hteq
              refine ⟨t, ⟨lt_of_le_of_ne ht.1 (fun h0 ↦ hpr (by subst h0; simpa using hteq)),
                lt_of_le_of_ne ht.2 (fun h1 ↦ hqr (by subst h1; simpa using hteq))⟩, ?_⟩
              rw [AffineMap.lineMap_apply_module]; exact hteq
            have hsp := signedRayCross_split p q x ht
            rw [hlm, signedRayCross_reverse q r x] at hsp
            omega
      have hw_drop : ∀ x, polySignedWind [p, q, r, s] x = polySignedWind [p, r, s] x := fun x ↦ by
        rw [polySignedWind_eq_sum_map, polySignedWind_eq_sum_map, polyEdges_cons, polyEdges_cons]
        simp only [List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have := hsrc x; omega
      exact htri_no_both p r s
        (fun h ↦ hx1_not_tr (hteq ▸ hsub_tr h))
        (fun h ↦ hx2_not_tr (hteq ▸ hsub_tr h))
        (by rw [← hw_drop, ← hweq]; exact hw₁)
        (by rw [← hw_drop, ← hweq]; exact hw₂)
    -- Helper: opposite edges `[z, o₁]` and `[z', o₂]` intersect at `v`.
    have hopp_02 : v ∈ segment ℝ z o₁ → v ∈ segment ℝ z' o₂ → False := by
      intro hv1 hv2
      by_cases hvz : v = z
      · rcases hvz with rfl
        have hz_j2 : v ∈ obj j₂ :=
          (hfat.convex j₂ hj₂).segment_subset (interior_subset hz'2) ho₂.2 hv2
        have htri_not : ∀ x ∈ X, x ∉ polyTrace [v, o₁, z'] ∧ x ∉ polyTrace [v, o₂, z'] := by
          intro x hx
          have hzz'_j2 : ∀ u ∈ segment ℝ v z', u ∈ obj j₂ := fun u hu ↦
            (hfat.convex j₂ hj₂).segment_subset hz_j2 (interior_subset hz'2) hu
          constructor <;> intro hm <;> rw [polyTrace_eq_biUnion_polyEdges] at hm <;>
            obtain ⟨e, he, hue⟩ := Set.mem_iUnion₂.mp hm <;>
            simp only [polyEdges_cons, List.cons_append, List.nil_append, List.zip_cons_cons,
              List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at he
          · rcases he with rfl | rfl | rfl
            · exact hseg_av hi₁ (interior_subset hz1) ho₁.1 hx hue
            · exact hseg_av hj₁ ho₁.2 (interior_subset hz'1) hx hue
            · exact havoid j₂ hj₂ x hx (hzz'_j2 x (by rwa [segment_symm] at hue))
          · rcases he with rfl | rfl | rfl
            · exact hseg_av hi₂ (interior_subset hz2) ho₂.1 hx hue
            · exact hseg_av hj₂ ho₂.2 (interior_subset hz'2) hx hue
            · exact havoid j₂ hj₂ x hx (hzz'_j2 x (by rwa [segment_symm] at hue))
        have hz_tri2 : ∀ x ∈ X, polySignedWind [v, o₂, z'] x = 0 := fun x hx ↦ by
          rw [polySignedWind_triangle v o₂ z' x (htri_not x hx).2]
          have hsub_j2 : convexHull ℝ ({v, o₂, z'} : Set ℂ) ⊆ obj j₂ := by
            refine convexHull_min ?_ (hfat.convex j₂ hj₂)
            intro u hu; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
            rcases hu with rfl | rfl | rfl
            · exact hz_j2
            · exact ho₂.2
            · exact interior_subset hz'2
          have hnot_ch : x ∉ convexHull ℝ ({v, o₂, z'} : Set ℂ) := fun hch ↦
            havoid j₂ hj₂ x hx (hsub_j2 hch)
          simp [hnot_ch]
        rw [polySignedWind_quad_eq_sub, hz_tri2 x₁ hx₁, sub_zero] at hw₁
        rw [polySignedWind_quad_eq_sub, hz_tri2 x₂ hx₂, sub_zero] at hw₂
        exact htri_no_both v o₁ z' (htri_not x₁ hx₁).1 (htri_not x₂ hx₂).1 hw₁ hw₂
      by_cases hvo1 : v = o₁
      · rw [hvo1] at hv2
        have ho1_j2 : o₁ ∈ obj j₂ :=
          (hfat.convex j₂ hj₂).segment_subset (interior_subset hz'2) ho₂.2 hv2
        -- Wait: `o₁ ∈ segment z' o₂`, so splitting `[z', o₂]` at `o₁` drops `[o₁, z', o₁]`!
        have htri_not : ∀ x ∈ X, x ∉ polyTrace [z, o₁, o₂] := fun x hx hm ↦ by
          rw [polyTrace_eq_biUnion_polyEdges] at hm
          obtain ⟨e, he, hue⟩ := Set.mem_iUnion₂.mp hm
          simp only [polyEdges_cons, List.cons_append, List.nil_append, List.zip_cons_cons,
            List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl
          · exact hseg_av hi₁ (interior_subset hz1) ho₁.1 hx hue
          · exact hseg_av hj₂ ho1_j2 ho₂.2 hx hue
          · exact hseg_av hi₂ ho₂.1 (interior_subset hz2) hx hue
        have hw_red : ∀ x, polySignedWind [z, o₁, z', o₂] x = polySignedWind [z, o₁, o₂] x := by
          intro x
          obtain ⟨t, ht, hlm⟩ : ∃ t ∈ Set.Ioo (0 : ℝ) 1, AffineMap.lineMap z' o₂ t = o₁ := by
            rw [segment_eq_image] at hv2; obtain ⟨t, ht, hteq⟩ := hv2; dsimp only at hteq
            refine ⟨t, ⟨lt_of_le_of_ne ht.1 (fun h0 ↦ ho1z' (by subst h0; simpa using hteq.symm)),
              lt_of_le_of_ne ht.2 (fun h1 ↦ ho12 (by subst h1; simpa using hteq.symm))⟩, ?_⟩
            rw [AffineMap.lineMap_apply_module]; exact hteq
          have hsp := signedRayCross_split z' o₂ x ht
          rw [hlm, signedRayCross_reverse o₁ z' x] at hsp
          rw [polySignedWind_eq_sum_map, polySignedWind_eq_sum_map, polyEdges_cons, polyEdges_cons]
          simp only [List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          omega
        exact htri_no_both z o₁ o₂ (htri_not x₁ hx₁) (htri_not x₂ hx₂)
          (by rw [← hw_red]; exact hw₁) (by rw [← hw_red]; exact hw₂)
      by_cases hvz' : v = z'
      · rw [hvz'] at hv1
        have hz'_i1 : z' ∈ obj i₁ :=
          (hfat.convex i₁ hi₁).segment_subset (interior_subset hz1) ho₁.1 hv1
        have htri_not : ∀ x ∈ X, x ∉ polyTrace [z, o₁, z'] ∧ x ∉ polyTrace [z, o₂, z'] := by
          intro x hx
          have hzz'_i1 : ∀ u ∈ segment ℝ z z', u ∈ obj i₁ := fun u hu ↦
            (hfat.convex i₁ hi₁).segment_subset (interior_subset hz1) hz'_i1 hu
          constructor <;> intro hm <;> rw [polyTrace_eq_biUnion_polyEdges] at hm <;>
            obtain ⟨e, he, hue⟩ := Set.mem_iUnion₂.mp hm <;>
            simp only [polyEdges_cons, List.cons_append, List.nil_append, List.zip_cons_cons,
              List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at he
          · rcases he with rfl | rfl | rfl
            · exact hseg_av hi₁ (interior_subset hz1) ho₁.1 hx hue
            · exact hseg_av hj₁ ho₁.2 (interior_subset hz'1) hx hue
            · exact havoid i₁ hi₁ x hx (hzz'_i1 x (by rwa [segment_symm] at hue))
          · rcases he with rfl | rfl | rfl
            · exact hseg_av hi₂ (interior_subset hz2) ho₂.1 hx hue
            · exact hseg_av hj₂ ho₂.2 (interior_subset hz'2) hx hue
            · exact havoid i₁ hi₁ x hx (hzz'_i1 x (by rwa [segment_symm] at hue))
        have hz_tri1 : ∀ x ∈ X, polySignedWind [z, o₁, z'] x = 0 := fun x hx ↦ by
          rw [polySignedWind_triangle z o₁ z' x (htri_not x hx).1]
          have hsub_i1 : convexHull ℝ ({z, o₁, z'} : Set ℂ) ⊆ obj i₁ := by
            refine convexHull_min ?_ (hfat.convex i₁ hi₁)
            intro u hu; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
            rcases hu with rfl | rfl | rfl
            · exact interior_subset hz1
            · exact ho₁.1
            · exact hz'_i1
          have hnot_ch : x ∉ convexHull ℝ ({z, o₁, z'} : Set ℂ) := fun hch ↦
            havoid i₁ hi₁ x hx (hsub_i1 hch)
          simp [hnot_ch]
        rw [polySignedWind_quad_eq_sub, hz_tri1 x₁ hx₁, zero_sub] at hw₁
        rw [polySignedWind_quad_eq_sub, hz_tri1 x₂ hx₂, zero_sub] at hw₂
        exact htri_no_both_symm z o₂ z' (htri_not x₁ hx₁).2 (htri_not x₂ hx₂).2 (by omega)
          (by omega)
      by_cases hvo2 : v = o₂
      · rw [hvo2] at hv1
        have ho2_i1 : o₂ ∈ obj i₁ :=
          (hfat.convex i₁ hi₁).segment_subset (interior_subset hz1) ho₁.1 hv1
        have htri_not : ∀ x ∈ X, x ∉ polyTrace [o₂, o₁, z'] := fun x hx hm ↦ by
          rw [polyTrace_eq_biUnion_polyEdges] at hm
          obtain ⟨e, he, hue⟩ := Set.mem_iUnion₂.mp hm
          simp only [polyEdges_cons, List.cons_append, List.nil_append, List.zip_cons_cons,
            List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl
          · exact hseg_av hi₁ ho2_i1 ho₁.1 hx hue
          · exact hseg_av hj₁ ho₁.2 (interior_subset hz'1) hx hue
          · exact hseg_av hj₂ (interior_subset hz'2) ho₂.2 hx hue
        have hw_red : ∀ x, polySignedWind [z, o₁, z', o₂] x = polySignedWind [o₂, o₁, z'] x := by
          intro x
          obtain ⟨t, ht, hlm⟩ : ∃ t ∈ Set.Ioo (0 : ℝ) 1, AffineMap.lineMap z o₁ t = o₂ := by
            rw [segment_eq_image] at hv1; obtain ⟨t, ht, hteq⟩ := hv1; dsimp only at hteq
            refine ⟨t, ⟨lt_of_le_of_ne ht.1 (fun h0 ↦ ho2z (by subst h0; simpa using hteq.symm)),
              lt_of_le_of_ne ht.2 (fun h1 ↦ ho12 (by subst h1; simpa using hteq))⟩, ?_⟩
            rw [AffineMap.lineMap_apply_module]; exact hteq
          have hsp := signedRayCross_split z o₁ x ht
          rw [hlm, signedRayCross_reverse o₂ z x] at hsp
          rw [polySignedWind_eq_sum_map, polySignedWind_eq_sum_map, polyEdges_cons, polyEdges_cons]
          simp only [List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          omega
        exact htri_no_both o₂ o₁ z' (htri_not x₁ hx₁) (htri_not x₂ hx₂)
          (by rw [← hw_red]; exact hw₁) (by rw [← hw_red]; exact hw₂)
      -- Genuine interior crossing `v ∈ openSegment z o₁ ∩ openSegment z' o₂`!
      have hv1_open : v ∈ openSegment ℝ z o₁ := by
        rw [segment_eq_image'] at hv1; obtain ⟨t, ht, hteq⟩ := hv1; dsimp only at hteq
        refine ⟨1 - t, t,
          sub_pos.mpr (lt_of_le_of_ne ht.2 (fun h1 ↦ hvo1 (by subst h1; simpa using hteq.symm))),
          lt_of_le_of_ne ht.1 (fun h0 ↦ hvz (by subst h0; simpa using hteq.symm)), by ring, ?_⟩
        rw [← hteq, sub_smul, one_smul, smul_sub]; abel
      have hv2_open : v ∈ openSegment ℝ z' o₂ := by
        rw [segment_eq_image'] at hv2; obtain ⟨t, ht, hteq⟩ := hv2; dsimp only at hteq
        refine ⟨1 - t, t,
          sub_pos.mpr (lt_of_le_of_ne ht.2 (fun h1 ↦ hvo2 (by subst h1; simpa using hteq.symm))),
          lt_of_le_of_ne ht.1 (fun h0 ↦ hvz' (by subst h0; simpa using hteq.symm)), by ring, ?_⟩
        rw [← hteq, sub_smul, one_smul, smul_sub]; abel
      have hsplit := polySignedWind_quad_split_at_crossing hv1_open hv2_open
      refine hcross_opp hi₁ hj₂ hz1 ho₁.1 hz'2 ho₂.2 v hv1_open hv2_open (fun x hx ↦ ?_)
        (by rw [← hsplit]; exact hw₁) (by rw [← hsplit]; exact hw₂)
      have hv_i1 : v ∈ obj i₁ := (hfat.convex i₁ hi₁).segment_subset (interior_subset hz1) ho₁.1 hv1
      have hv_j2 : v ∈ obj j₂ :=
        (hfat.convex j₂ hj₂).segment_subset (interior_subset hz'2) ho₂.2 hv2
      constructor <;> intro hm <;> rw [polyTrace_eq_biUnion_polyEdges] at hm <;>
        obtain ⟨e, he, hue⟩ := Set.mem_iUnion₂.mp hm <;>
        simp only [polyEdges_cons, List.cons_append, List.nil_append, List.zip_cons_cons,
          List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at he
      · rcases he with rfl | rfl | rfl
        · exact hseg_av hi₁ (interior_subset hz1) hv_i1 hx hue
        · exact hseg_av hj₂ hv_j2 ho₂.2 hx hue
        · exact hseg_av hi₂ ho₂.1 (interior_subset hz2) hx hue
      · rcases he with rfl | rfl | rfl
        · exact hseg_av hi₁ hv_i1 ho₁.1 hx hue
        · exact hseg_av hj₁ ho₁.2 (interior_subset hz'1) hx hue
        · exact hseg_av hj₂ (interior_subset hz'2) hv_j2 hx hue
    -- Symmetric helper for opposite edges `[o₁, z']` and `[o₂, z]`.
    have hopp_13 : v ∈ segment ℝ o₁ z' → v ∈ segment ℝ o₂ z → False := by
      intro hv1 hv2
      have hswap_wind : ∀ x, polySignedWind [z, o₂, z', o₁] x =
        -polySignedWind [z, o₁, z', o₂] x := by
        intro x; rw [polySignedWind_quad_eq_sub, polySignedWind_quad_eq_sub]; omega
      have hv1' : v ∈ segment ℝ z o₂ := by rwa [segment_symm]
      have hv2' : v ∈ segment ℝ z' o₁ := by rwa [segment_symm]
      by_cases hvz : v = z
      · rw [hvz] at hv2'
        have hz_j1 : z ∈ obj j₁ :=
          (hfat.convex j₁ hj₁).segment_subset (interior_subset hz'1) ho₁.2 hv2'
        have htri_not : ∀ x ∈ X, x ∉ polyTrace [z, o₂, z'] ∧ x ∉ polyTrace [z, o₁, z'] := by
          intro x hx
          have hzz'_j1 : ∀ u ∈ segment ℝ z z', u ∈ obj j₁ := fun u hu ↦
            (hfat.convex j₁ hj₁).segment_subset hz_j1 (interior_subset hz'1) hu
          constructor <;> intro hm <;> rw [polyTrace_eq_biUnion_polyEdges] at hm <;>
            obtain ⟨e, he, hue⟩ := Set.mem_iUnion₂.mp hm <;>
            simp only [polyEdges_cons, List.cons_append, List.nil_append, List.zip_cons_cons,
              List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at he
          · rcases he with rfl | rfl | rfl
            · exact hseg_av hi₂ (interior_subset hz2) ho₂.1 hx hue
            · exact hseg_av hj₂ ho₂.2 (interior_subset hz'2) hx hue
            · exact havoid j₁ hj₁ x hx (hzz'_j1 x (by rwa [segment_symm] at hue))
          · rcases he with rfl | rfl | rfl
            · exact hseg_av hi₁ (interior_subset hz1) ho₁.1 hx hue
            · exact hseg_av hj₁ ho₁.2 (interior_subset hz'1) hx hue
            · exact havoid j₁ hj₁ x hx (hzz'_j1 x (by rwa [segment_symm] at hue))
        have hz_tri1 : ∀ x ∈ X, polySignedWind [z, o₁, z'] x = 0 := fun x hx ↦ by
          rw [polySignedWind_triangle z o₁ z' x (htri_not x hx).2]
          have hsub_j1 : convexHull ℝ ({z, o₁, z'} : Set ℂ) ⊆ obj j₁ := by
            refine convexHull_min ?_ (hfat.convex j₁ hj₁)
            intro u hu; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
            rcases hu with rfl | rfl | rfl
            · exact hz_j1
            · exact ho₁.2
            · exact interior_subset hz'1
          have hnot_ch : x ∉ convexHull ℝ ({z, o₁, z'} : Set ℂ) := fun hch ↦
            havoid j₁ hj₁ x hx (hsub_j1 hch)
          simp [hnot_ch]
        rw [polySignedWind_quad_eq_sub, hz_tri1 x₁ hx₁, zero_sub] at hw₁
        rw [polySignedWind_quad_eq_sub, hz_tri1 x₂ hx₂, zero_sub] at hw₂
        exact htri_no_both_symm z o₂ z' (htri_not x₁ hx₁).1 (htri_not x₂ hx₂).1 (by omega)
          (by omega)
      by_cases hvo2 : v = o₂
      · rw [hvo2] at hv2'
        have ho2_j1 : o₂ ∈ obj j₁ :=
          (hfat.convex j₁ hj₁).segment_subset (interior_subset hz'1) ho₁.2 hv2'
        have htri_not : ∀ x ∈ X, x ∉ polyTrace [z, o₂, o₁] := fun x hx hm ↦ by
          rw [polyTrace_eq_biUnion_polyEdges] at hm
          obtain ⟨e, he, hue⟩ := Set.mem_iUnion₂.mp hm
          simp only [polyEdges_cons, List.cons_append, List.nil_append, List.zip_cons_cons,
            List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl
          · exact hseg_av hi₂ (interior_subset hz2) ho₂.1 hx hue
          · exact hseg_av hj₁ ho2_j1 ho₁.2 hx hue
          · exact hseg_av hi₁ ho₁.1 (interior_subset hz1) hx hue
        have hw_red : ∀ x, polySignedWind [z, o₂, z', o₁] x = polySignedWind [z, o₂, o₁] x := by
          intro x
          obtain ⟨t, ht, hlm⟩ : ∃ t ∈ Set.Ioo (0 : ℝ) 1, AffineMap.lineMap z' o₁ t = o₂ := by
            rw [segment_eq_image] at hv2'; obtain ⟨t, ht, hteq⟩ := hv2'; dsimp only at hteq
            refine ⟨t, ⟨lt_of_le_of_ne ht.1 (fun h0 ↦ hz'o2 (by subst h0; simpa using hteq)),
              lt_of_le_of_ne ht.2 (fun h1 ↦ ho12 (by subst h1; simpa using hteq))⟩, ?_⟩
            rw [AffineMap.lineMap_apply_module]; exact hteq
          have hsp := signedRayCross_split z' o₁ x ht
          rw [hlm, signedRayCross_reverse o₂ z' x] at hsp
          rw [polySignedWind_eq_sum_map, polySignedWind_eq_sum_map, polyEdges_cons, polyEdges_cons]
          simp only [List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          omega
        exact htri_no_both_symm z o₂ o₁ (htri_not x₁ hx₁) (htri_not x₂ hx₂)
          (by rw [← hw_red, hswap_wind]; omega) (by rw [← hw_red, hswap_wind]; omega)
      by_cases hvz' : v = z'
      · rw [hvz'] at hv1'
        have hz'_i2 : z' ∈ obj i₂ :=
          (hfat.convex i₂ hi₂).segment_subset (interior_subset hz2) ho₂.1 hv1'
        have htri_not : ∀ x ∈ X, x ∉ polyTrace [z, o₁, z'] ∧ x ∉ polyTrace [z, o₂, z'] := by
          intro x hx
          have hzz'_i2 : ∀ u ∈ segment ℝ z z', u ∈ obj i₂ := fun u hu ↦
            (hfat.convex i₂ hi₂).segment_subset (interior_subset hz2) hz'_i2 hu
          constructor <;> intro hm <;> rw [polyTrace_eq_biUnion_polyEdges] at hm <;>
            obtain ⟨e, he, hue⟩ := Set.mem_iUnion₂.mp hm <;>
            simp only [polyEdges_cons, List.cons_append, List.nil_append, List.zip_cons_cons,
              List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at he
          · rcases he with rfl | rfl | rfl
            · exact hseg_av hi₁ (interior_subset hz1) ho₁.1 hx hue
            · exact hseg_av hj₁ ho₁.2 (interior_subset hz'1) hx hue
            · exact havoid i₂ hi₂ x hx (hzz'_i2 x (by rwa [segment_symm] at hue))
          · rcases he with rfl | rfl | rfl
            · exact hseg_av hi₂ (interior_subset hz2) ho₂.1 hx hue
            · exact hseg_av hj₂ ho₂.2 (interior_subset hz'2) hx hue
            · exact havoid i₂ hi₂ x hx (hzz'_i2 x (by rwa [segment_symm] at hue))
        have hz_tri2 : ∀ x ∈ X, polySignedWind [z, o₂, z'] x = 0 := fun x hx ↦ by
          rw [polySignedWind_triangle z o₂ z' x (htri_not x hx).2]
          have hsub_i2 : convexHull ℝ ({z, o₂, z'} : Set ℂ) ⊆ obj i₂ := by
            refine convexHull_min ?_ (hfat.convex i₂ hi₂)
            intro u hu; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
            rcases hu with rfl | rfl | rfl
            · exact interior_subset hz2
            · exact ho₂.1
            · exact hz'_i2
          have hnot_ch : x ∉ convexHull ℝ ({z, o₂, z'} : Set ℂ) := fun hch ↦
            havoid i₂ hi₂ x hx (hsub_i2 hch)
          simp [hnot_ch]
        rw [polySignedWind_quad_eq_sub, hz_tri2 x₁ hx₁, sub_zero] at hw₁
        rw [polySignedWind_quad_eq_sub, hz_tri2 x₂ hx₂, sub_zero] at hw₂
        exact htri_no_both z o₁ z' (htri_not x₁ hx₁).1 (htri_not x₂ hx₂).1 hw₁ hw₂
      by_cases hvo1 : v = o₁
      · rw [hvo1] at hv1'
        have ho1_i2 : o₁ ∈ obj i₂ :=
          (hfat.convex i₂ hi₂).segment_subset (interior_subset hz2) ho₂.1 hv1'
        have htri_not : ∀ x ∈ X, x ∉ polyTrace [o₁, o₂, z'] := fun x hx hm ↦ by
          rw [polyTrace_eq_biUnion_polyEdges] at hm
          obtain ⟨e, he, hue⟩ := Set.mem_iUnion₂.mp hm
          simp only [polyEdges_cons, List.cons_append, List.nil_append, List.zip_cons_cons,
            List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl
          · exact hseg_av hi₂ ho1_i2 ho₂.1 hx hue
          · exact hseg_av hj₂ ho₂.2 (interior_subset hz'2) hx hue
          · exact hseg_av hj₁ (interior_subset hz'1) ho₁.2 hx hue
        have hw_red : ∀ x, polySignedWind [z, o₂, z', o₁] x = polySignedWind [o₁, o₂, z'] x := by
          intro x
          obtain ⟨t, ht, hlm⟩ : ∃ t ∈ Set.Ioo (0 : ℝ) 1, AffineMap.lineMap z o₂ t = o₁ := by
            rw [segment_eq_image] at hv1'; obtain ⟨t, ht, hteq⟩ := hv1'; dsimp only at hteq
            refine ⟨t, ⟨lt_of_le_of_ne ht.1 (fun h0 ↦ hzo1 (by subst h0; simpa using hteq)),
              lt_of_le_of_ne ht.2 (fun h1 ↦ ho12 (by subst h1; simpa using hteq.symm))⟩, ?_⟩
            rw [AffineMap.lineMap_apply_module]; exact hteq
          have hsp := signedRayCross_split z o₂ x ht
          rw [hlm, signedRayCross_reverse o₁ z x] at hsp
          rw [polySignedWind_eq_sum_map, polySignedWind_eq_sum_map, polyEdges_cons, polyEdges_cons]
          simp only [List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          omega
        exact htri_no_both_symm o₁ o₂ z' (htri_not x₁ hx₁) (htri_not x₂ hx₂)
          (by rw [← hw_red, hswap_wind]; omega) (by rw [← hw_red, hswap_wind]; omega)
      have hv1_open : v ∈ openSegment ℝ z o₂ := by
        rw [segment_eq_image'] at hv1'; obtain ⟨t, ht, hteq⟩ := hv1'; dsimp only at hteq
        refine ⟨1 - t, t,
          sub_pos.mpr (lt_of_le_of_ne ht.2 (fun h1 ↦ hvo2 (by subst h1; simpa using hteq.symm))),
          lt_of_le_of_ne ht.1 (fun h0 ↦ hvz (by subst h0; simpa using hteq.symm)), by ring, ?_⟩
        rw [← hteq, sub_smul, one_smul, smul_sub]; abel
      have hv2_open : v ∈ openSegment ℝ z' o₁ := by
        rw [segment_eq_image'] at hv2'; obtain ⟨t, ht, hteq⟩ := hv2'; dsimp only at hteq
        refine ⟨1 - t, t,
          sub_pos.mpr (lt_of_le_of_ne ht.2 (fun h1 ↦ hvo1 (by subst h1; simpa using hteq.symm))),
          lt_of_le_of_ne ht.1 (fun h0 ↦ hvz' (by subst h0; simpa using hteq.symm)), by ring, ?_⟩
        rw [← hteq, sub_smul, one_smul, smul_sub]; abel
      have hsplit := polySignedWind_quad_split_at_crossing hv1_open hv2_open
      -- Swap `x₁ ↔ x₂` via negation of `[z, o₂, z', o₁]`!
      have hne_swap : polySignedWind [z, o₂, z', o₁] x₂ = 1 ∧
          polySignedWind [z, o₂, z', o₁] x₁ = -1 := by
        rw [hswap_wind, hswap_wind]; omega
      have hv_i2 : v ∈ obj i₂ :=
        (hfat.convex i₂ hi₂).segment_subset (interior_subset hz2) ho₂.1 hv1'
      have hv_j1 : v ∈ obj j₁ :=
        (hfat.convex j₁ hj₁).segment_subset (interior_subset hz'1) ho₁.2 hv2'
      have htr2 : ∀ x ∈ X, x ∉ polyTrace [z, v, o₁] ∧ x ∉ polyTrace [v, o₂, z'] := by
        intro x hx
        constructor <;> intro hm <;> rw [polyTrace_eq_biUnion_polyEdges] at hm <;>
          obtain ⟨e, he, hue⟩ := Set.mem_iUnion₂.mp hm <;>
          simp only [polyEdges_cons, List.cons_append, List.nil_append, List.zip_cons_cons,
            List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at he
        · rcases he with rfl | rfl | rfl
          · exact hseg_av hi₂ (interior_subset hz2) hv_i2 hx hue
          · exact hseg_av hj₁ hv_j1 ho₁.2 hx hue
          · exact hseg_av hi₁ ho₁.1 (interior_subset hz1) hx hue
        · rcases he with rfl | rfl | rfl
          · exact hseg_av hi₂ hv_i2 ho₂.1 hx hue
          · exact hseg_av hj₂ ho₂.2 (interior_subset hz'2) hx hue
          · exact hseg_av hj₁ (interior_subset hz'1) hv_j1 hx hue
      have hne_split1 : polySignedWind [z, v, o₁] x₂ + polySignedWind [v, o₂, z'] x₂ = 1 := by
        rw [← hsplit]; exact hne_swap.1
      have hne_split2 : polySignedWind [z, v, o₁] x₁ + polySignedWind [v, o₂, z'] x₁ = -1 := by
        rw [← hsplit]; exact hne_swap.2
      -- Now run the same collinear / 4-wedge split on `(i₂, j₁)`!
      rcases eq_or_ne (det2 (o₂ - z) (o₁ - z')) 0 with hcol | hnoncol
      · have h0_1 : det2 (v - z) (o₁ - z) = 0 := by
          obtain ⟨r₁, s₁, hr₁, hs₁, hrs₁, hv_eq1⟩ := hv1_open
          obtain ⟨r₂, s₂, hr₂, hs₂, hrs₂, hv_eq2⟩ := hv2_open
          have hba : v - z = s₁ • (o₂ - z) := by
            have hr1 : r₁ = 1 - s₁ := by linarith
            rw [← hv_eq1, hr1, sub_smul, one_smul, smul_sub]; abel
          have hdc : o₁ - v = r₂ • (o₁ - z') := by
            have hs2 : s₂ = 1 - r₂ := by linarith
            rw [← hv_eq2, hs2, sub_smul, one_smul, smul_sub]; abel
          have hda : o₁ - z = s₁ • (o₂ - z) + r₂ • (o₁ - z') := by linear_combination hba + hdc
          rw [hba, hda]
          simp only [det2_apply, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
          simp only [det2_apply] at hcol
          linear_combination s₁ * r₂ * hcol
        have h0_2 : det2 (o₂ - v) (z' - v) = 0 := by
          obtain ⟨r₁, s₁, hr₁, hs₁, hrs₁, hv_eq1⟩ := hv1_open
          obtain ⟨r₂, s₂, hr₂, hs₂, hrs₂, hv_eq2⟩ := hv2_open
          have hbv : o₂ - v = r₁ • (o₂ - z) := by
            have hs1 : s₁ = 1 - r₁ := by linarith
            rw [← hv_eq1, hs1, sub_smul, one_smul, smul_sub]; abel
          have hcv : z' - v = (-s₂) • (o₁ - z') := by
            have hr2 : r₂ = 1 - s₂ := by linarith
            rw [← hv_eq2, hr2, sub_smul, one_smul, neg_smul, smul_sub]; abel
          rw [hbv, hcv]
          simp only [det2_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero]
          simp only [det2_apply] at hcol
          linear_combination -(r₁ * s₂) * hcol
        have w2a := polySignedWind_triangle z v o₁ x₂ (htr2 x₂ hx₂).1
        have w2b := polySignedWind_triangle v o₂ z' x₂ (htr2 x₂ hx₂).2
        simp only [h0_1, h0_2, lt_irrefl, ↓reduceIte, ite_self] at w2a w2b
        omega
      · have hv_i2_int : v ∈ interior (obj i₂) :=
          (hfat.convex i₂ hi₂).openSegment_interior_self_subset_interior hz2 ho₂.1 hv1_open
        have hv_j1_int : v ∈ interior (obj j₁) :=
          (hfat.convex j₁ hj₁).openSegment_interior_self_subset_interior hz'1 ho₁.2 hv2_open
        have hcover : o₁ ∈ obj i₂ ∨ z' ∈ obj i₂ ∨ z ∈ obj j₁ ∨ o₂ ∈ obj j₁ := by
          by_contra hnone; push Not at hnone
          rcases hnone with ⟨h1, h2, h3, h4⟩
          by_cases hij : i₂ = j₁
          · subst hij; exact h1 ho₁.2
          · exact four_wedge_pseudoDisk_contradiction
              (hfat.convex i₂ hi₂) (hfat.isClosed i₂ hi₂) (hfat.isCompact hi₂).isBounded
              (hfat.convex j₁ hj₁) (hfat.isClosed j₁ hj₁) (hfat.isCompact hj₁).isBounded
              (hfat.pseudoDisk i₂ hi₂ j₁ hj₁ hij).1 (hfat.pseudoDisk i₂ hi₂ j₁ hj₁ hij).2
              hv_i2_int hv_j1_int (interior_subset hz2) ho₂.1 (interior_subset hz'1) ho₁.2
              h3 h4 h2 h1 hv1_open hv2_open hnoncol
        have htri_zero : ∀ {p₁ p₂ p₃ : ℂ} {k : ι}, k ∈ 𝒪 →
            p₁ ∈ obj k → p₂ ∈ obj k → p₃ ∈ obj k →
            ∀ x ∈ X, x ∉ polyTrace [p₁, p₂, p₃] → polySignedWind [p₁, p₂, p₃] x = 0 := by
          intro p₁ p₂ p₃ k hk h1 h2 h3 x hx hxtr
          rw [polySignedWind_triangle p₁ p₂ p₃ x hxtr]
          have hsub_k : convexHull ℝ ({p₁, p₂, p₃} : Set ℂ) ⊆ obj k := by
            refine convexHull_min ?_ (hfat.convex k hk)
            intro u hu; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
            rcases hu with rfl | rfl | rfl <;> assumption
          have hnot_ch : x ∉ convexHull ℝ ({p₁, p₂, p₃} : Set ℂ) := fun hch ↦
            havoid k hk x hx (hsub_k hch)
          simp [hnot_ch]
        rcases hcover with h1 | h2 | h3 | h4
        · have z1 := htri_zero hi₂ (interior_subset hz2) hv_i2 h1 x₁ hx₁ (htr2 x₁ hx₁).1
          have z2 := htri_zero hi₂ (interior_subset hz2) hv_i2 h1 x₂ hx₂ (htr2 x₂ hx₂).1
          exact htri_no_both_symm v o₂ z' (htr2 x₁ hx₁).2 (htr2 x₂ hx₂).2 (by omega) (by omega)
        · have z1 := htri_zero hi₂ hv_i2 ho₂.1 h2 x₁ hx₁ (htr2 x₁ hx₁).2
          have z2 := htri_zero hi₂ hv_i2 ho₂.1 h2 x₂ hx₂ (htr2 x₂ hx₂).2
          exact htri_no_both_symm z v o₁ (htr2 x₁ hx₁).1 (htr2 x₂ hx₂).1 (by omega) (by omega)
        · have z1 := htri_zero hj₁ h3 hv_j1 ho₁.2 x₁ hx₁ (htr2 x₁ hx₁).1
          have z2 := htri_zero hj₁ h3 hv_j1 ho₁.2 x₂ hx₂ (htr2 x₂ hx₂).1
          exact htri_no_both_symm v o₂ z' (htr2 x₁ hx₁).2 (htr2 x₂ hx₂).2 (by omega) (by omega)
        · have z1 := htri_zero hj₁ hv_j1 h4 (interior_subset hz'1) x₁ hx₁ (htr2 x₁ hx₁).2
          have z2 := htri_zero hj₁ hv_j1 h4 (interior_subset hz'1) x₂ hx₂ (htr2 x₂ hx₂).2
          exact htri_no_both_symm z v o₁ (htr2 x₁ hx₁).1 (htr2 x₂ hx₂).1 (by omega) (by omega)
    -- Dispatch all pairs `(a, b) : Fin 4 × Fin 4` (`a ≠ b`).
    have hrot_tr : ∀ p q r s : ℂ,
        polyTrace [q, r, s, p] = polyTrace [p, q, r, s] ∧
        ∀ x, polySignedWind [q, r, s, p] x = polySignedWind [p, q, r, s] x := by
      intro p q r s
      refine ⟨?_, fun x ↦ ?_⟩
      · ext u; rw [polyTrace_eq_biUnion_polyEdges, polyTrace_eq_biUnion_polyEdges]
        simp only [polyEdges_cons, List.cons_append, List.nil_append, List.zip_cons_cons,
          List.zip_nil_right, Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false,
            exists_prop]
        constructor
        · rintro ⟨e, rfl | rfl | rfl | rfl, hu⟩
          · exact ⟨_, Or.inr (Or.inl rfl), hu⟩
          · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), hu⟩
          · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), hu⟩
          · exact ⟨_, Or.inl rfl, hu⟩
        · rintro ⟨e, rfl | rfl | rfl | rfl, hu⟩
          · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), hu⟩
          · exact ⟨_, Or.inl rfl, hu⟩
          · exact ⟨_, Or.inr (Or.inl rfl), hu⟩
          · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), hu⟩
      · rw [polySignedWind_eq_sum_map, polySignedWind_eq_sum_map, polyEdges_cons, polyEdges_cons]
        simp only [List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        omega
    rw [Polygon.edgeSet, affineSegment_eq_segment] at hva hvb
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hva hvb
    have hfin4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    have hr0 : finRotate 4 0 = 1 := by decide
    have hr1 : finRotate 4 1 = 2 := by decide
    have hr2 : finRotate 4 2 = 3 := by decide
    have hr3 : finRotate 4 3 = 0 := by decide
    have hv0 : (polyOfList [z, o₁, z', o₂]).vertices 0 = z := by rw [polyOfList_apply]; rfl
    have hv1 : (polyOfList [z, o₁, z', o₂]).vertices 1 = o₁ := by rw [polyOfList_apply]; rfl
    have hv2 : (polyOfList [z, o₁, z', o₂]).vertices 2 = z' := by rw [polyOfList_apply]; rfl
    have hv3 : (polyOfList [z, o₁, z', o₂]).vertices 3 = o₂ := by rw [polyOfList_apply]; rfl
    rcases hfin4 a with rfl | rfl | rfl | rfl <;> rcases hfin4 b with rfl | rfl | rfl | rfl
    · exact absurd rfl hab
    · simp only [hr0, hr1, hv0, hv1, hv2] at hva hvb hnotc
      exact hconsec_col hzo1 ho1z' ⟨v, hva, hvb, fun h ↦ hnotc (Or.inl ⟨trivial, h⟩)⟩
        (fun _ ↦ rfl) rfl
    · simp only [hr0, hr2, hv0, hv1, hv2, hv3] at hva hvb
      exact hopp_02 hva hvb
    · simp only [hr0, hr3, hv0, hv1, hv3] at hva hvb hnotc
      exact hconsec_col ho2z hzo1 ⟨v, hvb, hva, fun h ↦ hnotc (Or.inr ⟨trivial, h⟩)⟩
        (fun x ↦ (hrot_tr o₂ z o₁ z').2 x)
        ((hrot_tr o₂ z o₁ z').1.symm)
    · simp only [hr0, hr1, hv0, hv1, hv2] at hva hvb hnotc
      exact hconsec_col hzo1 ho1z' ⟨v, hvb, hva, fun h ↦ hnotc (Or.inr ⟨trivial, h⟩)⟩
        (fun _ ↦ rfl) rfl
    · exact absurd rfl hab
    · simp only [hr1, hr2, hv1, hv2, hv3] at hva hvb hnotc
      exact hconsec_col ho1z' hz'o2 ⟨v, hva, hvb, fun h ↦ hnotc (Or.inl ⟨trivial, h⟩)⟩
        (fun x ↦ ((hrot_tr z o₁ z' o₂).2 x).symm)
        ((hrot_tr z o₁ z' o₂).1)
    · simp only [hr1, hr3, hv0, hv1, hv2, hv3] at hva hvb
      exact hopp_13 hva hvb
    · simp only [hr0, hr2, hv0, hv1, hv2, hv3] at hva hvb
      exact hopp_02 hvb hva
    · simp only [hr1, hr2, hv1, hv2, hv3] at hva hvb hnotc
      exact hconsec_col ho1z' hz'o2 ⟨v, hvb, hva, fun h ↦ hnotc (Or.inr ⟨trivial, h⟩)⟩
        (fun x ↦ ((hrot_tr z o₁ z' o₂).2 x).symm)
        ((hrot_tr z o₁ z' o₂).1)
    · exact absurd rfl hab
    · simp only [hr2, hr3, hv0, hv2, hv3] at hva hvb hnotc
      exact hconsec_col hz'o2 ho2z ⟨v, hva, hvb, fun h ↦ hnotc (Or.inl ⟨trivial, h⟩)⟩
        (fun x ↦ ((hrot_tr z o₁ z' o₂).2 x).symm.trans ((hrot_tr o₁ z' o₂ z).2 x).symm)
        ((hrot_tr o₁ z' o₂ z).1.trans (hrot_tr z o₁ z' o₂).1)
    · simp only [hr0, hr3, hv0, hv1, hv3] at hva hvb hnotc
      exact hconsec_col ho2z hzo1 ⟨v, hva, hvb, fun h ↦ hnotc (Or.inl ⟨trivial, h⟩)⟩
        (fun x ↦ (hrot_tr o₂ z o₁ z').2 x)
        ((hrot_tr o₂ z o₁ z').1.symm)
    · simp only [hr1, hr3, hv0, hv1, hv2, hv3] at hva hvb
      exact hopp_13 hvb hva
    · simp only [hr2, hr3, hv0, hv2, hv3] at hva hvb hnotc
      exact hconsec_col hz'o2 ho2z ⟨v, hvb, hva, fun h ↦ hnotc (Or.inr ⟨trivial, h⟩)⟩
        (fun x ↦ ((hrot_tr z o₁ z' o₂).2 x).symm.trans ((hrot_tr o₁ z' o₂ z).2 x).symm)
        ((hrot_tr o₁ z' o₂ z).1.trans (hrot_tr z o₁ z' o₂).1)
    · exact absurd rfl hab

/-- **Extreme-pair theorem (`main.tex:496`)**: for any nonempty finite set `E` of intersecting
obstacle pairs between two distinct grid cells `(□, □')` (with chosen midpoints `o e ∈ obj e.1 ∩
obj e.2`), there exist two extreme pairs `eMin, eMax ∈ E` such that for every `e ∈ E` and every
`x ∈ X`, either `polySignedWind [z, o e, z', o eMin] x = 0` or
`polySignedWind [z, o e, z', o eMax] x = 0`. -/
theorem exists_min_max_edge {ι : Type*} {rMinus rPlus : ℝ} {𝒪 : Finset ι}
    {obj : ι → Set ℂ} (hfat : FatPseudoDiskFamily rMinus rPlus 𝒪 obj)
    {X : Finset ℂ} (havoid : ∀ i ∈ 𝒪, ∀ x ∈ X, x ∉ obj i)
    {z z' : ℂ} (hzz' : z ≠ z')
    {E : Finset (ι × ι)} (hE_ne : E.Nonempty)
    (hE_mem : ∀ e ∈ E, e.1 ∈ 𝒪 ∧ e.2 ∈ 𝒪)
    (hE_z : ∀ e ∈ E, z ∈ interior (obj e.1) ∧ z' ∈ interior (obj e.2))
    (mid : ι × ι → ℂ) (hmid : ∀ e ∈ E, mid e ∈ obj e.1 ∩ obj e.2) :
    ∃ eMin ∈ E, ∃ eMax ∈ E, ∀ e ∈ E, ∀ x ∈ X,
      polySignedWind [z, mid e, z', mid eMin] x = 0 ∨
      polySignedWind [z, mid e, z', mid eMax] x = 0 := by
  classical
  -- Perturb each `x ∈ X` slightly to the left of `z → z'` (off all finitely many segments `[z,
  -- z']`,
  -- `[z, mid e]`, `[mid e, z']`) so `polySignedWind [z, mid e, z'] (x + ε * nL)` is well-defined
  -- and its difference equals `polySignedWind [z, mid e, z', mid e'] x`.
  let nL : ℂ := Complex.I * (z' - z)
  have hnL : nL ≠ 0 := mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr hzz'.symm)
  -- For every `x ∈ X`, pick `x' = x + ε • nL` avoiding all traces `[z, mid e, z']` (`e ∈ E`) and
  -- strictly off the line `⃡zz'` (in fact `0 < det2 (z' - z) (x' - z)` when `0 ≤ det2 (z' - z) (x -
  -- z)`
  -- and `det2 (z' - z) (x' - z) < 0` when `det2 (z' - z) (x - z) < 0`).
  have hpert : ∀ x ∈ X, ∃ x' : ℂ,
      (∀ e ∈ E, x' ∉ polyTrace [z, mid e, z']) ∧
      (∀ e₁ ∈ E, ∀ e₂ ∈ E,
        polySignedWind [z, mid e₁, z', mid e₂] x' = polySignedWind [z, mid e₁, z', mid e₂] x) ∧
      ((0 ≤ det2 (z' - z) (x - z) → 0 < det2 (z' - z) (x' - z)) ∧
       (det2 (z' - z) (x - z) < 0 → det2 (z' - z) (x' - z) < 0)) := by
    intro x hx
    -- `polySignedWind [z, mid e₁, z', mid e₂]` is locally constant at `x` for all `e₁, e₂ ∈ E`.
    have hev_all : ∀ᶠ w in 𝓝 x, ∀ e₁ ∈ E, ∀ e₂ ∈ E,
        polySignedWind [z, mid e₁, z', mid e₂] w = polySignedWind [z, mid e₁, z', mid e₂] x := by
      refine (Filter.eventually_all_finset E).mpr fun e₁ he₁ ↦
        (Filter.eventually_all_finset E).mpr fun e₂ he₂ ↦ eventually_polySignedWind_eq _ ?_
      intro hm; rw [polyTrace_eq_biUnion_polyEdges] at hm
      obtain ⟨ed, hed, hxe⟩ := Set.mem_iUnion₂.mp hm
      simp only [polyEdges_cons, List.cons_append, List.nil_append, List.zip_cons_cons,
        List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hed
      rcases hed with rfl | rfl | rfl | rfl
      · exact havoid e₁.1 (hE_mem e₁ he₁).1 x hx
          ((hfat.convex e₁.1 (hE_mem e₁ he₁).1).segment_subset (interior_subset (hE_z e₁ he₁).1)
            (hmid e₁ he₁).1 hxe)
      · exact havoid e₁.2 (hE_mem e₁ he₁).2 x hx
          ((hfat.convex e₁.2 (hE_mem e₁ he₁).2).segment_subset (hmid e₁ he₁).2
            (interior_subset (hE_z e₁ he₁).2) hxe)
      · exact havoid e₂.2 (hE_mem e₂ he₂).2 x hx
          ((hfat.convex e₂.2 (hE_mem e₂ he₂).2).segment_subset (interior_subset (hE_z e₂ he₂).2)
            (hmid e₂ he₂).2 hxe)
      · exact havoid e₂.1 (hE_mem e₂ he₂).1 x hx
          ((hfat.convex e₂.1 (hE_mem e₂ he₂).1).segment_subset (hmid e₂ he₂).1
            (interior_subset (hE_z e₂ he₂).1) hxe)
    -- Also `x` avoids `segment z (mid e)` and `segment (mid e) z'` for all `e ∈ E` (compact!).
    have hev_seg : ∀ᶠ w in 𝓝 x, ∀ e ∈ E, w ∉ segment ℝ z (mid e) ∧ w ∉ segment ℝ (mid e) z' := by
      refine (Filter.eventually_all_finset E).mpr fun e he ↦ ?_
      have h1 : x ∉ segment ℝ z (mid e) := fun h ↦ havoid e.1 (hE_mem e he).1 x hx
        ((hfat.convex e.1 (hE_mem e he).1).segment_subset (interior_subset (hE_z e he).1)
          (hmid e he).1 h)
      have h2 : x ∉ segment ℝ (mid e) z' := fun h ↦ havoid e.2 (hE_mem e he).2 x hx
        ((hfat.convex e.2 (hE_mem e he).2).segment_subset (hmid e he).2
          (interior_subset (hE_z e he).2) h)
      have hcomp_seg : ∀ a b : ℂ, IsCompact (segment ℝ a b) := fun a b ↦ by
        rw [segment_eq_image']; exact isCompact_Icc.image (by fun_prop)
      exact Filter.inter_mem ((hcomp_seg z (mid e)).isClosed.isOpen_compl.mem_nhds h1)
        ((hcomp_seg (mid e) z').isClosed.isOpen_compl.mem_nhds h2)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hev_all.and hev_seg)
    have hdet_nL : 0 < det2 (z' - z) nL := by
      have : det2 (z' - z) nL = Complex.normSq (z' - z) := by
        simp only [det2_apply, nL, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.normSq_apply]; ring
      rw [this]; exact Complex.normSq_pos.mpr (sub_ne_zero.mpr hzz'.symm)
    -- Choose tiny `t > 0` so `x' = x + t • nL` stays in `ball x δ` and preserves strict sign of
    -- `det2`.
    set d₀ : ℝ := det2 (z' - z) (x - z)
    set t : ℝ := min (δ / (2 * ‖nL‖)) (if d₀ < 0 then (-d₀) / (2 * det2 (z' - z) nL) else 1)
    have ht_pos : 0 < t := by
      refine lt_min (by positivity) ?_
      split_ifs with hneg
      · exact div_pos (by linarith) (by positivity)
      · exact zero_lt_one
    set x' : ℂ := x + t • nL
    have hdist : dist x' x < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have h1 : t ≤ δ / (2 * ‖nL‖) := min_le_left _ _
      have h2 : t * ‖nL‖ ≤ δ / 2 := by
        calc t * ‖nL‖ ≤ (δ / (2 * ‖nL‖)) * ‖nL‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = δ / 2 := by field_simp [(norm_pos_iff.mpr hnL).ne']
      linarith
    have hdet_x' : det2 (z' - z) (x' - z) = d₀ + t * det2 (z' - z) nL := by
      simp only [d₀, x', det2_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero]
      ring
    have hdet_ne0 : det2 (z' - z) (x' - z) ≠ 0 := by
      rw [hdet_x']
      by_cases hneg : d₀ < 0
      · have h2 : t ≤ (-d₀) / (2 * det2 (z' - z) nL) := by
          have h : t ≤ if d₀ < 0 then (-d₀) / (2 * det2 (z' - z) nL) else 1 := min_le_right _ _
          simp only [hneg, ↓reduceIte] at h; exact h
        have h3 : t * det2 (z' - z) nL ≤ (-d₀) / 2 := by
          calc t * det2 (z' - z) nL
              ≤ ((-d₀) / (2 * det2 (z' - z) nL)) * det2 (z' - z) nL :=
                mul_le_mul_of_nonneg_right h2 hdet_nL.le
            _ = (-d₀) / 2 := by field_simp [hdet_nL.ne']
        linarith
      · push Not at hneg; nlinarith
    have hball_x' := hball hdist
    refine ⟨x', fun e he hm ↦ ?_, hball_x'.1, ?_, ?_⟩
    · rw [polyTrace_eq_biUnion_polyEdges] at hm
      obtain ⟨ed, hed, hx'e⟩ := Set.mem_iUnion₂.mp hm
      simp only [polyEdges_cons, List.cons_append, List.nil_append, List.zip_cons_cons,
        List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hed
      rcases hed with rfl | rfl | rfl
      · exact (hball_x'.2 e he).1 hx'e
      · exact (hball_x'.2 e he).2 hx'e
      · -- `x' ∈ segment z' z` contradicts `det2 (z' - z) (x' - z) ≠ 0`!
        rw [segment_symm, segment_eq_image'] at hx'e
        obtain ⟨s, _, hs⟩ := hx'e
        dsimp only at hs
        apply hdet_ne0
        have : x' - z = s • (z' - z) := by rw [← hs]; abel
        rw [this]
        simp only [det2_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        ring
    · intro hge; rw [hdet_x']; nlinarith
    · intro hneg
      rw [hdet_x']
      have h2 : t ≤ (-d₀) / (2 * det2 (z' - z) nL) := by
        have h : t ≤ if d₀ < 0 then (-d₀) / (2 * det2 (z' - z) nL) else 1 := min_le_right _ _
        simp only [hneg, ↓reduceIte] at h; exact h
      have h3 : t * det2 (z' - z) nL ≤ (-d₀) / 2 := by
        calc t * det2 (z' - z) nL
            ≤ ((-d₀) / (2 * det2 (z' - z) nL)) * det2 (z' - z) nL :=
              mul_le_mul_of_nonneg_right h2 hdet_nL.le
          _ = (-d₀) / 2 := by field_simp [hdet_nL.ne']
      linarith
  -- Choose `pert x` for every `x ∈ X` and define the binary left-set `L(e) ⊆ X`!
  choose pert hpert_tr hpert_w hpert_sign using hpert
  let bit : (ι × ι) → (x : ℂ) → (hx : x ∈ X) → ℤ := fun e x hx ↦
    (if 0 ≤ det2 (z' - z) (x - z) then 1 else 0) + polySignedWind [z, mid e, z'] (pert x hx)
  -- Show `bit e x hx ∈ {0, 1}`!
  have hbit_01 : ∀ e ∈ E, ∀ (x : ℂ) (hx : x ∈ X), bit e x hx = 0 ∨ bit e x hx = 1 := by
    intro e he x hx
    have htri := polySignedWind_triangle z (mid e) z' (pert x hx) (hpert_tr x hx e he)
    dsimp only [bit]
    rw [htri]
    by_cases hch : pert x hx ∈ convexHull ℝ ({z, mid e, z'} : Set ℂ)
    · -- Inside `△(z, mid e, z')`, `det2 (z' - z) (pert x hx - z)` has the SAME sign as
      -- `det2 (z' - z) (mid e - z) = -det2 (mid e - z) (z' - z)`!
      have hsign_same : ∀ D : ℝ, D = det2 (mid e - z) (z' - z) →
          (0 < det2 (z' - z) (pert x hx - z) → D < 0) ∧
          (det2 (z' - z) (pert x hx - z) < 0 → 0 < D) := by
        intro D hD
        rw [convexHull_insert (show ({mid e, z'} : Set ℂ).Nonempty from ⟨mid e, by simp⟩),
          convexHull_pair] at hch
        obtain ⟨y, hy, w, hw, s, r, hs, hr, hsr, hcomb⟩ := mem_convexJoin.mp hch
        have hyz : y = z := Set.mem_singleton_iff.mp hy
        rw [hyz] at hcomb
        obtain ⟨t', u', ht', hu', htu', rfl⟩ := hw
        have hrel : pert x hx - z = (r * t') • (mid e - z) + (r * u') • (z' - z) := by
          have h1 : (s + r * t' + r * u') • z = z := by
            rw [show s + r * t' + r * u' = 1 by nlinarith, one_smul]
          rw [← hcomb, smul_add, ← mul_smul, ← mul_smul]
          simp only [smul_sub]
          rw [add_smul, add_smul] at h1
          linear_combination h1
        have hdet_eq : det2 (z' - z) (pert x hx - z) = (r * t') * (-D) := by
          rw [hrel, hD]
          simp only [det2_apply, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
          ring
        have hrt_nn : 0 ≤ r * t' := mul_nonneg hr ht'
        constructor <;> intro h <;> nlinarith
      by_cases hge : 0 ≤ det2 (z' - z) (x - z)
      · have hpos := (hpert_sign x hx).1 hge
        have hDneg := (hsign_same _ rfl).1 hpos
        simp [hch, hge, not_lt.mpr hDneg.le, hDneg]
      · have hneg := (hpert_sign x hx).2 (lt_of_not_ge hge)
        have hDpos := (hsign_same _ rfl).2 hneg
        simp [hch, hge, hDpos]
    · by_cases hge : 0 ≤ det2 (z' - z) (x - z) <;> simp [hch, hge]
  -- Define `Lset e := X.attach.filter (fun x ↦ bit e x.1 x.2 = 1)` and show total order!
  let Lset : (ι × ι) → Finset {x // x ∈ X} := fun e ↦
    X.attach.filter fun x ↦ bit e x.1 x.2 = 1
  have htotal : ∀ e₁ ∈ E, ∀ e₂ ∈ E, Lset e₁ ⊆ Lset e₂ ∨ Lset e₂ ⊆ Lset e₁ := by
    intro e₁ he₁ e₂ he₂
    by_contra hnot
    push Not at hnot
    obtain ⟨h12, h21⟩ := hnot
    obtain ⟨⟨x₁, hx₁⟩, h1in, h1out⟩ := Finset.not_subset.mp h12
    obtain ⟨⟨x₂, hx₂⟩, h2in, h2out⟩ := Finset.not_subset.mp h21
    have hb11 : bit e₁ x₁ hx₁ = 1 := (Finset.mem_filter.mp h1in).2
    have hb21 : bit e₂ x₁ hx₁ = 0 := by
      have hne : bit e₂ x₁ hx₁ ≠ 1 :=
        fun h ↦ h1out (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩)
      exact (hbit_01 e₂ he₂ x₁ hx₁).resolve_right hne
    have hb22 : bit e₂ x₂ hx₂ = 1 := (Finset.mem_filter.mp h2in).2
    have hb12 : bit e₁ x₂ hx₂ = 0 := by
      have hne : bit e₁ x₂ hx₂ ≠ 1 :=
        fun h ↦ h2out (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩)
      exact (hbit_01 e₁ he₁ x₂ hx₂).resolve_right hne
    have hw1 : polySignedWind [z, mid e₁, z', mid e₂] x₁ = 1 := by
      rw [← hpert_w x₁ hx₁ e₁ he₁ e₂ he₂, polySignedWind_quad_eq_sub]
      dsimp only [bit] at hb11 hb21; omega
    have hw2 : polySignedWind [z, mid e₁, z', mid e₂] x₂ = -1 := by
      rw [← hpert_w x₂ hx₂ e₁ he₁ e₂ he₂, polySignedWind_quad_eq_sub]
      dsimp only [bit] at hb12 hb22; omega
    exact quad_winding_no_opposite_signs hfat havoid hzz'
      (hE_mem e₁ he₁).1 (hE_mem e₁ he₁).2 (hE_mem e₂ he₂).1 (hE_mem e₂ he₂).2
      (hE_z e₁ he₁).1 (hE_z e₂ he₂).1 (hE_z e₁ he₁).2 (hE_z e₂ he₂).2
      (hmid e₁ he₁) (hmid e₂ he₂) hx₁ hx₂ hw1 hw2
  -- In a total order on a nonempty finite set, pick `eMin` minimizing `(Lset e).card` and
  -- `eMax` maximizing `(Lset e).card`!
  obtain ⟨eMin, heMin, hmin_card⟩ := Finset.exists_min_image E (fun e ↦ (Lset e).card) hE_ne
  obtain ⟨eMax, heMax, hmax_card⟩ := Finset.exists_max_image E (fun e ↦ (Lset e).card) hE_ne
  refine ⟨eMin, heMin, eMax, heMax, fun e he x hx ↦ ?_⟩
  have hsub_min : Lset eMin ⊆ Lset e := by
    rcases htotal eMin heMin e he with h | h
    · exact h
    · exact (Finset.eq_of_subset_of_card_le h (hmin_card e he)).symm.subset
  have hsub_max : Lset e ⊆ Lset eMax := by
    rcases htotal e he eMax heMax with h | h
    · exact h
    · exact (Finset.eq_of_subset_of_card_le h (hmax_card e he)).symm.subset
  rcases hbit_01 e he x hx with hb0 | hb1
  · left
    have hb_min : bit eMin x hx = 0 := by
      by_contra hne
      have h1 : bit eMin x hx = 1 := (hbit_01 eMin heMin x hx).resolve_left hne
      have hm : (⟨x, hx⟩ : {y // y ∈ X}) ∈ Lset e :=
        hsub_min (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h1⟩)
      have h1e : bit e x hx = 1 := (Finset.mem_filter.mp hm).2
      omega
    rw [← hpert_w x hx e he eMin heMin, polySignedWind_quad_eq_sub]
    dsimp only [bit] at hb0 hb_min; omega
  · right
    have hb_max : bit eMax x hx = 1 := by
      have hm : (⟨x, hx⟩ : {y // y ∈ X}) ∈ Lset eMax :=
        hsub_max (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hb1⟩)
      exact (Finset.mem_filter.mp hm).2
    rw [← hpert_w x hx e he eMax heMax, polySignedWind_quad_eq_sub]
    dsimp only [bit] at hb1 hb_max; omega

end TriangleAndTwoPairs

end Papers.arxiv_2402_17322
