module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Joseph S. B.
   Mitchell, Saeed Odak, Valentin Polishchuk, Thomas Shermer, "Contiguous Boundary Guarding",
   arXiv:2412.15053, https://arxiv.org/abs/2412.15053. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15053.VisibilityPaths
public import TauCeti.Topology.JordanCurve.Basic

import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# Extreme-vertex corner inclusion for polygonal Jordan curves

Proves that at a strict lexicographic extreme vertex (after an arbitrary nonzero complex rotation)
of a polygonal Jordan curve `C`, the open interior corner of the incident triangle lies inside
`TauCeti.filledHull C`.

## Main results

* `Papers.arxiv_2412_15053.corner_subset_filledHull_of_lex_extreme`
* `Papers.arxiv_2412_15053.exists_rotated_lex_extreme_ne_pair`
* `Papers.arxiv_2412_15053.corner_subset_filledHull_of_rotated_lex_extreme`
* `Papers.arxiv_2412_15053.no_jordan_subpath_of_no_corner`
-/

public section

namespace Papers.arxiv_2412_15053

open Set Topology

/-- **Corner-interior lemma at an extreme vertex of a polygonal Jordan curve**:
if `C` is a Jordan curve, `w ∈ C`, `a, b ∈ C` with `orient a w b ≠ 0`, `C` agrees locally near `w`
with `segment ℝ a w ∪ segment ℝ w b`, and `w` is a strict lexicographic maximum or minimum of
`(z.re, z.im)` over `C`, then `interior (△ a w b)` near `w` lies inside `filledHull C`. -/
theorem corner_subset_filledHull_of_lex_extreme {C : Set ℂ} (hJ : TauCeti.IsJordanCurve C)
    {a w b : ℂ} (haC : a ∈ C) (hwC : w ∈ C) (hbC : b ∈ C) (hdet : orient a w b ≠ 0)
    (hlocal : ∃ r > 0, Metric.ball w r ∩ C = Metric.ball w r ∩ (segment ℝ a w ∪ segment ℝ w b))
    (hlex : (∀ z ∈ C, z ≠ w → z.re < w.re ∨ (z.re = w.re ∧ z.im < w.im)) ∨
      (∀ z ∈ C, z ≠ w → w.re < z.re ∨ (z.re = w.re ∧ w.im < z.im))) :
    ∃ ε > 0, Metric.ball w ε ∩ interior (convexHull ℝ ({a, w, b} : Set ℂ)) ⊆
      TauCeti.filledHull C := by
  suffices hmax : ∀ {C' : Set ℂ} (hJ' : TauCeti.IsJordanCurve C') {a' w' b' : ℂ},
      a' ∈ C' → w' ∈ C' → b' ∈ C' → orient a' w' b' ≠ 0 →
      (∃ r > 0, Metric.ball w' r ∩ C' = Metric.ball w' r ∩ (segment ℝ a' w' ∪ segment ℝ w' b')) →
      (∀ z ∈ C', z ≠ w' → z.re < w'.re ∨ (z.re = w'.re ∧ z.im < w'.im)) →
      ∃ ε > 0, Metric.ball w' ε ∩ interior (convexHull ℝ ({a', w', b'} : Set ℂ)) ⊆
        TauCeti.filledHull C' by
    rcases hlex with h1 | h2
    · exact hmax hJ haC hwC hbC hdet hlocal h1
    · let negHomeo : ℂ ≃ₜ ℂ := Homeomorph.neg ℂ
      have hJ' : TauCeti.IsJordanCurve (negHomeo '' C) := hJ.image_homeomorph negHomeo
      have hdet' : orient (-a) (-w) (-b) ≠ 0 := by
        have : orient (-a) (-w) (-b) = orient a w b := by
          simp only [orient_eq_cross, cross_eq_re_im]; simp only [Complex.neg_re, Complex.neg_im,
            Complex.sub_re,
            Complex.sub_im]; ring
        rwa [this]
      obtain ⟨r, hr, hloc⟩ := hlocal
      have hloc' : ∃ r > 0, Metric.ball (-w) r ∩ negHomeo '' C =
          Metric.ball (-w) r ∩ (segment ℝ (-a) (-w) ∪ segment ℝ (-w) (-b)) := by
        refine ⟨r, hr, ?_⟩
        ext z
        have hball_iff : z ∈ Metric.ball (-w) r ↔ -z ∈ Metric.ball w r := by
          rw [Metric.mem_ball, Metric.mem_ball, dist_eq_norm, dist_eq_norm,
            show z - -w = z + w by abel, show -z - w = -(z + w) by abel, norm_neg]
        have hC_iff : z ∈ negHomeo '' C ↔ -z ∈ C := by
          constructor
          · rintro ⟨x, hx, rfl⟩; simpa [negHomeo] using hx
          · intro h; exact ⟨-z, h, by simp [negHomeo]⟩
        have hseg_iff : ∀ u v : ℂ, z ∈ segment ℝ (-u) (-v) ↔ -z ∈ segment ℝ u v := by
          intro u v; constructor
          · rintro ⟨α, β, hα, hβ, hαβ, heq⟩
            exact ⟨α, β, hα, hβ, hαβ, by rw [← heq]; module⟩
          · rintro ⟨α, β, hα, hβ, hαβ, heq⟩
            refine ⟨α, β, hα, hβ, hαβ, ?_⟩
            have h1 := congrArg Neg.neg heq
            rw [neg_neg] at h1
            rw [← h1]; module
        have hpt := Set.ext_iff.mp hloc (-z)
        simp only [mem_inter_iff, mem_union] at hpt ⊢
        rw [hball_iff, hC_iff, hseg_iff a w, hseg_iff w b]
        exact hpt
      have hmax' : ∀ z ∈ negHomeo '' C, z ≠ -w →
          z.re < (-w).re ∨ (z.re = (-w).re ∧ z.im < (-w).im) := by
        rintro _ ⟨x, hxC, rfl⟩ hne
        have hxw : x ≠ w := fun h => hne (by simp [negHomeo, h])
        rcases h2 x hxC hxw with h | ⟨hre, him⟩
        · left; simpa [negHomeo] using h
        · right; exact ⟨by simpa [negHomeo] using hre, by simpa [negHomeo] using him⟩
      obtain ⟨ε, hε, hsub⟩ := hmax hJ' (mem_image_of_mem negHomeo haC)
        (mem_image_of_mem negHomeo hwC) (mem_image_of_mem negHomeo hbC) hdet' hloc' hmax'
      refine ⟨ε, hε, fun z hz => ?_⟩
      have hneg_tri : convexHull ℝ ({-a, -w, -b} : Set ℂ) =
          negHomeo '' convexHull ℝ ({a, w, b} : Set ℂ) := by
        have := (-LinearMap.id (R := ℝ) (M := ℂ)).image_convexHull ({a, w, b} : Set ℂ)
        simpa [negHomeo, image_insert_eq, image_singleton] using this.symm
      have hz_int : -z ∈ interior (convexHull ℝ ({-a, -w, -b} : Set ℂ)) := by
        rw [hneg_tri, ← negHomeo.image_interior]
        exact mem_image_of_mem negHomeo hz.2
      have hz_ball : -z ∈ Metric.ball (-w) ε := by
        rw [Metric.mem_ball, dist_eq_norm, show -z - -w = -(z - w) by abel, norm_neg]
        simpa [dist_eq_norm] using hz.1
      have hmem := hsub ⟨hz_ball, hz_int⟩
      by_contra hnot
      have hz_notC : z ∈ Cᶜ := fun h => hnot (TauCeti.subset_filledHull h)
      have hcc_eq : negHomeo '' connectedComponentIn Cᶜ z =
          connectedComponentIn (negHomeo '' C)ᶜ (-z) := by
        rw [← negHomeo.image_compl C]
        exact negHomeo.image_connectedComponentIn (s := Cᶜ) hz_notC
      have hbdd : Bornology.IsBounded (connectedComponentIn (negHomeo '' C)ᶜ (-z)) :=
        TauCeti.mem_filledHull_iff.mp hmem
      rw [← hcc_eq] at hbdd
      obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℂ)
      have hbdd' : Bornology.IsBounded (connectedComponentIn Cᶜ z) := by
        rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
        refine ⟨R, fun y hy => ?_⟩
        have := Metric.mem_closedBall.mp (hR (mem_image_of_mem negHomeo hy))
        simpa [negHomeo] using this
      exact hnot (TauCeti.mem_filledHull_iff.mpr hbdd')
  clear hJ haC hwC hbC hdet hlocal hlex a w b C
  intro C hJ a w b haC hwC hbC hdet hlocal hmax
  obtain ⟨r, hr, hloc⟩ := hlocal
  have hswap : ∀ {a' b' : ℂ}, a' ∈ C → b' ∈ C → 0 < orient a' w b' →
      Metric.ball w r ∩ C = Metric.ball w r ∩ (segment ℝ a' w ∪ segment ℝ w b') →
      ∃ ε > 0, Metric.ball w ε ∩ interior (convexHull ℝ ({a', w, b'} : Set ℂ)) ⊆
        TauCeti.filledHull C := by
    intro a' b' ha'C hb'C hdet_pos hloc'
    have hdet' : orient a' w b' ≠ 0 := hdet_pos.ne'
    have haw : a' ≠ w := fun h => hdet' (by rw [h]; simp only [orient_eq_cross]; simp)
    have hbw : b' ≠ w := fun h => hdet' (by rw [h]; simp only [orient_eq_cross]; simp)
    have ha'_re : a'.re ≤ w.re := by
      rcases hmax a' ha'C haw with h | ⟨hre, _⟩ <;> linarith
    have hb'_re : b'.re ≤ w.re := by
      rcases hmax b' hb'C hbw with h | ⟨hre, _⟩ <;> linarith
    have hna : 0 < ‖a' - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr haw)
    have hnb : 0 < ‖b' - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hbw)
    set ε := min r (min ‖a' - w‖ ‖b' - w‖)
    have hε : 0 < ε := lt_min hr (lt_min hna hnb)
    have hcont_mid : Continuous (fun z : ℂ => orient a' z b') := by
      simp only [orient_eq_cross, cross_eq_re_im]; fun_prop
    obtain ⟨δ, hδ, hδ_pos⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont_mid) w hdet_pos
    set ε₁ := min ε δ
    have hε₁ : 0 < ε₁ := lt_min hε hδ
    have hε₁_r : ε₁ ≤ r := le_trans (min_le_left _ _) (min_le_left _ _)
    have hε₁_a : ε₁ ≤ ‖a' - w‖ :=
      le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hε₁_b : ε₁ ≤ ‖b' - w‖ :=
      le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hloc₁ : Metric.ball w ε₁ ∩ C = Metric.ball w ε₁ ∩ (segment ℝ a' w ∪ segment ℝ w b') := by
      ext z; constructor
      · rintro ⟨hzb, hzC⟩
        have h := Set.ext_iff.mp hloc' z |>.mp ⟨Metric.ball_subset_ball hε₁_r hzb, hzC⟩
        exact ⟨hzb, h.2⟩
      · rintro ⟨hzb, hzs⟩
        have h := Set.ext_iff.mp hloc' z |>.mpr ⟨Metric.ball_subset_ball hε₁_r hzb, hzs⟩
        exact ⟨hzb, h.2⟩
    set S₁ := {z ∈ Metric.ball w ε₁ | 0 < orient a' w z ∧ 0 < orient w b' z}
    set U₁ := {z ∈ Metric.ball w ε₁ | orient a' w z < 0}
    set U₂ := {z ∈ Metric.ball w ε₁ | orient w b' z < 0}
    set S₂ := U₁ ∪ U₂
    have hS₁_eq : S₁ = Metric.ball w ε₁ ∩ interior (convexHull ℝ ({a', w, b'} : Set ℂ)) := by
      ext z
      simp only [S₁, mem_ofPred_eq, mem_inter_iff, mem_interior_convexHull_triple_iff hdet',
        div_pos_iff_of_pos_right hdet_pos]
      constructor
      · rintro ⟨hzb, h1, h2⟩
        have hmid : 0 < orient a' z b' :=
          hδ_pos (Metric.ball_subset_ball (min_le_right _ _) hzb)
        exact ⟨hzb, by rwa [orient_cyclic], hmid, h1⟩
      · rintro ⟨hzb, h1, _, h3⟩
        exact ⟨hzb, h3, by rwa [← orient_cyclic]⟩
    -- Helper: `U₁` and `U₂` are disjoint from `C` (via `hloc₁`).
    have hU₁_disj : Disjoint U₁ C := Set.disjoint_left.mpr fun z ⟨hzb, hneg⟩ hzC => by
      have hseg := (Set.ext_iff.mp hloc₁ z).mp ⟨hzb, hzC⟩ |>.2
      rcases hseg with ⟨α, β, hα, hβ, hαβ, rfl⟩ | ⟨α, β, hα, hβ, hαβ, rfl⟩
      · have : orient a' w (α • a' + β • w) = 0 := by
          simp only [orient_eq_cross, cross_eq_re_im]
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero]
          have hα1 : α = 1 - β := by linarith
          rw [hα1]; ring
        linarith
      · have : orient a' w (α • w + β • b') = β * orient a' w b' := by
          simp only [orient_eq_cross, cross_eq_re_im]
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero]
          have hα1 : α = 1 - β := by linarith
          rw [hα1]; ring
        nlinarith
    have hU₂_disj : Disjoint U₂ C := Set.disjoint_left.mpr fun z ⟨hzb, hneg⟩ hzC => by
      have hseg := (Set.ext_iff.mp hloc₁ z).mp ⟨hzb, hzC⟩ |>.2
      rcases hseg with ⟨α, β, hα, hβ, hαβ, rfl⟩ | ⟨α, β, hα, hβ, hαβ, rfl⟩
      · have : orient w b' (α • a' + β • w) = α * orient a' w b' := by
          simp only [orient_eq_cross, cross_eq_re_im]
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero]
          have hβ1 : β = 1 - α := by linarith
          rw [hβ1]; ring
        nlinarith
      · have : orient w b' (α • w + β • b') = 0 := by
          simp only [orient_eq_cross, cross_eq_re_im]
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero]
          have hα1 : α = 1 - β := by linarith
          rw [hα1]; ring
        linarith
    have hS₂_disj : Disjoint S₂ C := Set.disjoint_union_left.mpr ⟨hU₁_disj, hU₂_disj⟩
    have hS₁_disj : Disjoint S₁ C := Set.disjoint_left.mpr fun z ⟨hzb, h1, h2⟩ hzC => by
      have hseg := (Set.ext_iff.mp hloc₁ z).mp ⟨hzb, hzC⟩ |>.2
      rcases hseg with ⟨α, β, _, _, hαβ, rfl⟩ | ⟨α, β, _, _, hαβ, rfl⟩
      · have : orient a' w (α • a' + β • w) = 0 := by
          simp only [orient_eq_cross, cross_eq_re_im]
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero]
          have hα1 : α = 1 - β := by linarith
          rw [hα1]; ring
        linarith
      · have : orient w b' (α • w + β • b') = 0 := by
          simp only [orient_eq_cross, cross_eq_re_im]
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero]
          have hα1 : α = 1 - β := by linarith
          rw [hα1]; ring
        linarith
    -- Partition of `Metric.ball w ε₁ \ C` into `S₁ ∪ S₂`.
    have hcover_ball : Metric.ball w ε₁ \ C ⊆ S₁ ∪ S₂ := by
      intro z ⟨hzb, hznC⟩
      by_cases h1 : orient a' w z < 0
      · exact Or.inr (Or.inl ⟨hzb, h1⟩)
      by_cases h2 : orient w b' z < 0
      · exact Or.inr (Or.inr ⟨hzb, h2⟩)
      push Not at h1 h2
      by_cases h10 : orient a' w z = 0
      · exfalso; apply hznC
        refine ((Set.ext_iff.mp hloc₁ z).mpr ⟨hzb, Or.inl ?_⟩).2
        -- `z - w` is parallel to `a' - w` with nonnegative coefficient `< 1`.
        have hcol : cross (a' - w) (z - w) = 0 := by
          have : orient a' w z = -cross (a' - w) (z - w) := by
            simp only [orient_eq_cross, cross_eq_re_im]; simp only [Complex.sub_re,
              Complex.sub_im]; ring
          linarith
        have hpar : ∃ s : ℝ, z - w = s • (a' - w) := by
          simp only [cross_eq_re_im] at hcol
          by_cases hre : (a' - w).re ≠ 0
          · refine ⟨(z - w).re / (a' - w).re, Complex.ext ?_ ?_⟩
            · simp only [Complex.smul_re, smul_eq_mul]; exact (div_mul_cancel₀ _ hre).symm
            · simp only [Complex.smul_im, smul_eq_mul]; field_simp [hre]; linarith
          · push Not at hre
            have him : (a' - w).im ≠ 0 := fun h => sub_ne_zero.mpr haw (Complex.ext hre h)
            refine ⟨(z - w).im / (a' - w).im, Complex.ext ?_ ?_⟩
            · simp only [Complex.smul_re, smul_eq_mul, hre, mul_zero]
              rw [hre, zero_mul, zero_sub, neg_eq_zero] at hcol
              exact (mul_eq_zero.mp hcol).resolve_left him
            · simp only [Complex.smul_im, smul_eq_mul]; exact (div_mul_cancel₀ _ him).symm
        obtain ⟨s, hs⟩ := hpar
        have hs_nn : 0 ≤ s := by
          have hcalc : orient w b' z = s * orient a' w b' := by
            have : z = w + s • (a' - w) := by rw [← hs]; abel
            rw [this]; simp only [orient_eq_cross, cross_eq_re_im]
            simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
              Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
          rw [hcalc] at h2
          nlinarith
        have hs_le1 : s ≤ 1 := by
          have hdist : ‖z - w‖ < ε₁ := by simpa [dist_eq_norm] using hzb
          rw [hs, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs_nn] at hdist
          nlinarith
        refine ⟨s, 1 - s, hs_nn, by linarith, by ring, ?_⟩
        have : z = w + s • (a' - w) := by rw [← hs]; abel
        rw [this]; module
      · by_cases h20 : orient w b' z = 0
        · exfalso; apply hznC
          refine ((Set.ext_iff.mp hloc₁ z).mpr ⟨hzb, Or.inr ?_⟩).2
          have hcol : cross (b' - w) (z - w) = 0 := h20
          have hpar : ∃ s : ℝ, z - w = s • (b' - w) := by
            simp only [cross_eq_re_im] at hcol
            by_cases hre : (b' - w).re ≠ 0
            · refine ⟨(z - w).re / (b' - w).re, Complex.ext ?_ ?_⟩
              · simp only [Complex.smul_re, smul_eq_mul]; exact (div_mul_cancel₀ _ hre).symm
              · simp only [Complex.smul_im, smul_eq_mul]; field_simp [hre]; linarith
            · push Not at hre
              have him : (b' - w).im ≠ 0 := fun h => sub_ne_zero.mpr hbw (Complex.ext hre h)
              refine ⟨(z - w).im / (b' - w).im, Complex.ext ?_ ?_⟩
              · simp only [Complex.smul_re, smul_eq_mul, hre, mul_zero]
                rw [hre, zero_mul, zero_sub, neg_eq_zero] at hcol
                exact (mul_eq_zero.mp hcol).resolve_left him
              · simp only [Complex.smul_im, smul_eq_mul]; exact (div_mul_cancel₀ _ him).symm
          obtain ⟨s, hs⟩ := hpar
          have hs_nn : 0 ≤ s := by
            have hcalc : orient a' w z = s * orient a' w b' := by
              have : z = w + s • (b' - w) := by rw [← hs]; abel
              rw [this]; simp only [orient_eq_cross, cross_eq_re_im]
              simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
                Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
            rw [hcalc] at h1
            nlinarith
          have hs_le1 : s ≤ 1 := by
            have hdist : ‖z - w‖ < ε₁ := by simpa [dist_eq_norm] using hzb
            rw [hs, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs_nn] at hdist
            nlinarith
          refine ⟨1 - s, s, by linarith, hs_nn, by ring, ?_⟩
          have : z = w + s • (b' - w) := by rw [← hs]; abel
          rw [this]; module
        · exact Or.inl ⟨hzb, lt_of_le_of_ne h1 (Ne.symm h10), lt_of_le_of_ne h2 (Ne.symm h20)⟩
    -- Convexity (hence preconnectedness) of `S₁`, `U₁`, `U₂`, and overlap of `U₁` and `U₂`.
    have hconv_half : ∀ (p q : ℂ), Convex ℝ {z | orient p q z < 0} :=
      fun p q x hx y hy α β hα hβ hαβ => by
      simp only [mem_ofPred_eq] at hx hy ⊢
      have hlin : orient p q (α • x + β • y) = α * orient p q x + β * orient p q y := by
        simp only [orient_eq_cross, cross_eq_re_im]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        have hα1 : α = 1 - β := by linarith
        rw [hα1]; ring
      rw [hlin]
      rcases eq_or_lt_of_le hα with rfl | hαpos
      · have hβ1 : β = 1 := by linarith
        rw [hβ1]; linarith
      · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hαpos hx)
          (mul_nonpos_of_nonneg_of_nonpos hβ hy.le)
    have hU₁_conn : IsPreconnected U₁ := ((convex_ball w ε₁).inter (hconv_half a' w)).isPreconnected
    have hU₂_conn : IsPreconnected U₂ := ((convex_ball w ε₁).inter (hconv_half w b')).isPreconnected
    have hS₁_conn : IsPreconnected S₁ := by
      rw [hS₁_eq]
      exact ((convex_ball w ε₁).inter (convex_convexHull ℝ _).interior).isPreconnected
    have hU₁₂_ne : (U₁ ∩ U₂).Nonempty := by
      set dir : ℂ := -((1 / ‖a' - w‖) • (a' - w) + (1 / ‖b' - w‖) • (b' - w))
      have hdir_ne : dir ≠ 0 := by
        intro h0
        have hcross : cross (w - a') dir = 0 := by rw [h0, cross_zero_right]
        have hcalc : cross (w - a') dir = -(1 / ‖b' - w‖) * orient a' w b' := by
          dsimp only [dir]
          rw [cross_neg_right, cross_add_right, cross_smul_right, cross_smul_right]
          have h1 : cross (w - a') (a' - w) = 0 := by
            have : a' - w = -(w - a') := by abel
            rw [this, cross_neg_right, cross_self, neg_zero]
          have h2 : cross (w - a') (b' - w) = orient a' w b' := by
            simp only [orient_eq_cross, cross_eq_re_im]; simp only [Complex.sub_re,
              Complex.sub_im]; ring
          rw [h1, h2, mul_zero, zero_add, neg_mul]
        rw [hcalc] at hcross
        have : 0 < (1 / ‖b' - w‖) * orient a' w b' := mul_pos (one_div_pos.mpr hnb) hdet_pos
        linarith
      have hndir : 0 < ‖dir‖ := norm_pos_iff.mpr hdir_ne
      set q₀ : ℂ := w + (ε₁ / (2 * ‖dir‖)) • dir
      have hq₀_ball : q₀ ∈ Metric.ball w ε₁ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have : q₀ - w = (ε₁ / (2 * ‖dir‖)) • dir := by dsimp only [q₀]; abel
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hε₁ (mul_pos two_pos hndir))]
        have hmul : ε₁ / (2 * ‖dir‖) * ‖dir‖ = ε₁ / 2 := by field_simp [hndir.ne']
        linarith
      have hq₀_1 : orient a' w q₀ < 0 := by
        have hsub : q₀ - a' = (w - a') + (ε₁ / (2 * ‖dir‖)) • dir := by dsimp only [q₀]; abel
        simp only [orient_eq_cross]; rw [hsub, cross_add_right, cross_self, zero_add,
          cross_smul_right]
        have hcalc : cross (w - a') dir = -(1 / ‖b' - w‖) * orient a' w b' := by
          dsimp only [dir]
          rw [cross_neg_right, cross_add_right, cross_smul_right, cross_smul_right]
          have h1 : cross (w - a') (a' - w) = 0 := by
            have : a' - w = -(w - a') := by abel
            rw [this, cross_neg_right, cross_self, neg_zero]
          have h2 : cross (w - a') (b' - w) = orient a' w b' := by
            simp only [orient_eq_cross, cross_eq_re_im]; simp only [Complex.sub_re,
              Complex.sub_im]; ring
          rw [h1, h2, mul_zero, zero_add, neg_mul]
        rw [hcalc, neg_mul]
        exact mul_neg_of_pos_of_neg (div_pos hε₁ (mul_pos two_pos hndir))
          (neg_lt_zero.mpr (mul_pos (one_div_pos.mpr hnb) hdet_pos))
      have hq₀_2 : orient w b' q₀ < 0 := by
        have hsub : q₀ - w = (ε₁ / (2 * ‖dir‖)) • dir := by dsimp only [q₀]; abel
        simp only [orient_eq_cross]; rw [hsub, cross_smul_right]
        have hcalc : cross (b' - w) dir = -(1 / ‖a' - w‖) * orient a' w b' := by
          dsimp only [dir]
          rw [cross_neg_right, cross_add_right, cross_smul_right, cross_smul_right]
          have h1 : cross (b' - w) (b' - w) = 0 := cross_self _
          have h2 : cross (b' - w) (a' - w) = orient a' w b' := by
            simp only [orient_eq_cross, cross_eq_re_im]; simp only [Complex.sub_re,
              Complex.sub_im]; ring
          rw [h1, h2, mul_zero, add_zero, neg_mul]
        rw [hcalc, neg_mul]
        exact mul_neg_of_pos_of_neg (div_pos hε₁ (mul_pos two_pos hndir))
          (neg_lt_zero.mpr (mul_pos (one_div_pos.mpr hna) hdet_pos))
      exact ⟨q₀, ⟨hq₀_ball, hq₀_1⟩, ⟨hq₀_ball, hq₀_2⟩⟩
    have hS₂_conn : IsPreconnected S₂ := hU₁_conn.union' hU₁₂_ne hU₂_conn
    -- The open right halfplane `{z | w.re < z.re}` is unbounded, convex, and disjoint from `C`.
    have hright_compl : ∀ z : ℂ, w.re < z.re → z ∈ (TauCeti.filledHull C)ᶜ := by
      intro z hz
      have hH_disj : {q : ℂ | w.re < q.re} ⊆ Cᶜ := fun q hq hqC => by
        change w.re < q.re at hq
        have hne : q ≠ w := fun heq => by rw [heq] at hq; linarith
        rcases hmax q hqC hne with h | ⟨hre, _⟩ <;> linarith
      have hH_conn : IsPreconnected {q : ℂ | w.re < q.re} := by
        have : Convex ℝ {q : ℂ | w.re < q.re} := by
          intro x hx y hy α β hα hβ hαβ
          simp only [mem_ofPred_eq, Complex.add_re, Complex.smul_re, smul_eq_mul] at hx hy ⊢
          rcases eq_or_lt_of_le hα with rfl | hαp
          · have hb1 : β = 1 := by linarith
            rw [hb1]; linarith
          · have h1 : α * w.re < α * x.re := mul_lt_mul_of_pos_left hx hαp
            have h2 : β * w.re ≤ β * y.re := mul_le_mul_of_nonneg_left hy.le hβ
            have h3 : (α + β) * w.re = w.re := by rw [hαβ, one_mul]
            linarith
        exact this.isPreconnected
      have hcc := hH_conn.subset_connectedComponentIn hz hH_disj
      intro hzfh
      have hbdd := (TauCeti.mem_filledHull_iff.mp hzfh).subset hcc
      obtain ⟨M, hM⟩ := hbdd.subset_closedBall (0 : ℂ)
      set q : ℂ := ⟨max (w.re + 1) (M + 1), 0⟩
      have hqH : q ∈ {q : ℂ | w.re < q.re} := by simp [q, lt_max_iff]
      have hnorm := Metric.mem_closedBall.mp (hM hqH)
      rw [dist_zero_right] at hnorm
      have hre_le : q.re ≤ ‖q‖ := Complex.re_le_norm q
      have : M + 1 ≤ q.re := le_max_right _ _
      linarith
    -- `p₀ = w + (ε₁ / 2) • 1` lies in `S₂ ∩ (filledHull C)ᶜ`, so `S₂ ⊆ (filledHull C)ᶜ`.
    set p₀ : ℂ := w + (ε₁ / 2 : ℝ) • (1 : ℂ)
    have hp₀_ball : p₀ ∈ Metric.ball w ε₁ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : p₀ - w = (ε₁ / 2 : ℝ) • (1 : ℂ) := by dsimp only [p₀]; abel
      rw [this, norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    have hp₀_re : w.re < p₀.re := by
      dsimp only [p₀]; simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.one_re]
      linarith
    have hp₀_compl : p₀ ∈ (TauCeti.filledHull C)ᶜ := hright_compl p₀ hp₀_re
    have hp₀_notC : p₀ ∉ C := fun h => hp₀_compl (TauCeti.subset_filledHull h)
    have hp₀_notS₁ : p₀ ∉ S₁ := by
      rw [hS₁_eq]; intro ⟨_, hp₀_int⟩
      obtain ⟨lu, lw, lb, hlu, hlw, hlb, hsum, hcomb⟩ :=
        exists_barycentric_of_mem_convexHull_triple hdet' (interior_subset hp₀_int)
      have hre := congrArg Complex.re hcomb
      simp only [Complex.add_re, Complex.smul_re, smul_eq_mul] at hre
      have h1 : lu * a'.re ≤ lu * w.re := mul_le_mul_of_nonneg_left ha'_re hlu
      have h2 : lb * b'.re ≤ lb * w.re := mul_le_mul_of_nonneg_left hb'_re hlb
      have h3 : (lu + lw + lb) * w.re = w.re := by rw [hsum, one_mul]
      linarith [hp₀_re]
    have hp₀_S₂ : p₀ ∈ S₂ := (hcover_ball ⟨hp₀_ball, hp₀_notC⟩).resolve_left hp₀_notS₁
    have hS₂_compl : S₂ ⊆ (TauCeti.filledHull C)ᶜ := by
      intro z hz hzfh
      have hsub := hS₂_conn.subset_filledHull hS₂_disj ⟨z, hz, hzfh⟩
      exact hp₀_compl (hsub hp₀_S₂)
    -- Since `w ∈ C = frontier (filledHull C)`, `ball w ε₁` meets `interior (filledHull C) =
    -- filledHull C \ C`.
    have hw_fr : w ∈ frontier (TauCeti.filledHull C) := by rwa [hJ.frontier_filledHull]
    have hw_cl : w ∈ closure (TauCeti.filledHull C \ C) := by
      rw [hJ.closure_filledHull_sdiff]; exact TauCeti.subset_filledHull hwC
    obtain ⟨z₀, hz₀_in, hz₀_dist⟩ := Metric.mem_closure_iff.mp hw_cl ε₁ hε₁
    have hz₀_ball : z₀ ∈ Metric.ball w ε₁ := Metric.mem_ball.mpr (by rwa [dist_comm])
    have hz₀_S₁ : z₀ ∈ S₁ := by
      rcases hcover_ball ⟨hz₀_ball, hz₀_in.2⟩ with h | h
      · exact h
      · exact False.elim (hS₂_compl h hz₀_in.1)
    refine ⟨ε₁, hε₁, ?_⟩
    rw [← hS₁_eq]
    exact hS₁_conn.subset_filledHull hS₁_disj ⟨z₀, hz₀_S₁, hz₀_in.1⟩
  rcases lt_or_gt_of_ne hdet with hlt | hgt
  · have hpos : 0 < orient b w a := by
      have : orient b w a = -orient a w b := by
        simp only [orient_eq_cross, cross_eq_re_im]; simp only [Complex.sub_re,
          Complex.sub_im]; ring
      linarith
    have hloc' : Metric.ball w r ∩ C = Metric.ball w r ∩ (segment ℝ b w ∪ segment ℝ w a) := by
      rw [hloc, segment_symm ℝ b w, segment_symm ℝ w a, union_comm]
    obtain ⟨ε, hε, hsub⟩ := hswap hbC haC hpos hloc'
    have hset : ({b, w, a} : Set ℂ) = {a, w, b} := by ext z; simp [or_comm, or_left_comm]
    exact ⟨ε, hε, by rwa [hset] at hsub⟩
  · exact hswap haC hbC hgt hloc

/-- Any non-trivial closed Jordan curve `C` formed by a simple polygonal path `γ : Path x x`
whose breakpoints are a finite set `V` (with `γ 0 = x`) contains a breakpoint `v ∈ V \ {x}` that
is either a strict lexicographic max or min of `(z.re, z.im)` on `C` (after rotation by any
nonzero `ω : ℂ`!). -/
theorem exists_rotated_lex_extreme_ne_pair {C : Set ℂ} (hJ : TauCeti.IsJordanCurve C)
    {V : Finset ℂ} (hC_hull : C ⊆ convexHull ℝ (V : Set ℂ))
    {a b : ℂ} (hab : a ≠ b) :
    ∃ (ω : ℂ) (v : ℂ), ω ≠ 0 ∧ v ∈ V ∧ v ≠ a ∧ v ≠ b ∧
      ((∀ z ∈ C, z ≠ v → (ω * z).re < (ω * v).re ∨
          ((ω * z).re = (ω * v).re ∧ (ω * z).im < (ω * v).im)) ∨
       (∀ z ∈ C, z ≠ v → (ω * v).re < (ω * z).re ∨
          ((ω * v).re = (ω * z).re ∧ (ω * v).im < (ω * z).im))) := by
  -- Choose `ω = I * conj (b - a)` so `(ω * a).re = (ω * b).re`.
  set ω : ℂ := Complex.I * starRingEnd ℂ (b - a)
  have hω : ω ≠ 0 := mul_ne_zero Complex.I_ne_zero
    ((map_ne_zero (starRingEnd ℂ)).mpr (sub_ne_zero.mpr hab.symm))
  have hab_re : (ω * a).re = (ω * b).re := by
    have hdiff : ω * (b - a) = Complex.I * (Complex.normSq (b - a) : ℂ) := by
      dsimp only [ω]
      apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring
    have h0 : (ω * (b - a)).re = 0 := by rw [hdiff]; simp
    have h1 : ω * (b - a) = ω * b - ω * a := by ring
    rw [h1, Complex.sub_re] at h0; linarith
  have hVne : V.Nonempty := by
    obtain ⟨z, hz⟩ := hJ.nonempty
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.coe_empty, convexHull_empty] at hC_hull
    exact hC_hull hz
  -- Maximize and minimize `(ω * v).re` over `V` (breaking ties by `(ω * v).im`).
  obtain ⟨vMax, hvMax_V, hvMax⟩ := V.exists_max_image (fun v => (ω * v).re) hVne
  obtain ⟨vMin, hvMin_V, hvMin⟩ := V.exists_min_image (fun v => (ω * v).re) hVne
  -- Since `C` is a Jordan curve (`¬ C.Subsingleton` and `interior (filledHull C)` is nonempty),
  -- `C` cannot lie in the single vertical line `(ω * z).re = (ω * a).re`.
  have hnot_const_re : (ω * vMin).re < (ω * a).re ∨ (ω * a).re < (ω * vMax).re := by
    by_contra h
    push Not at h
    have hline : ∀ z ∈ C, (ω * z).re = (ω * a).re := by
      intro z hz
      have hz_hull := hC_hull hz
      have hle : ∀ u ∈ (V : Set ℂ), (ω * u).re ≤ (ω * a).re := fun u hu =>
        le_trans (hvMax u hu) h.2
      have hge : ∀ u ∈ (V : Set ℂ), (ω * a).re ≤ (ω * u).re := fun u hu =>
        le_trans h.1 (hvMin u hu)
      have hsub : convexHull ℝ (V : Set ℂ) ⊆ {u : ℂ | (ω * u).re = (ω * a).re} := by
        refine convexHull_min (fun u hu => le_antisymm (hle u hu) (hge u hu)) ?_
        intro x hx y hy α β _ _ hαβ
        simp only [mem_ofPred_eq] at hx hy ⊢
        have : ω * (α • x + β • y) = α • (ω * x) + β • (ω * y) := by
          simp only [Complex.real_smul]; ring
        rw [this, Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul,
          hx, hy]
        have hα1 : α = 1 - β := by linarith
        rw [hα1]; ring
      exact hsub hz_hull
    -- Any set contained in a straight line has empty filled hull interior, contradicting `hJ`.
    have hne_int : (TauCeti.filledHull C \ C).Nonempty := hJ.isConnected_filledHull_sdiff.nonempty
    obtain ⟨z₀, hz₀_fh, hz₀_notC⟩ := hne_int
    have hcompl_re : ∀ u : ℂ, (ω * u).re ≠ (ω * a).re → u ∉ TauCeti.filledHull C := by
      intro u hu hufh
      set sign : ℝ := if (ω * a).re < (ω * u).re then 1 else -1
      have hpos_u : 0 < sign * ((ω * u).re - (ω * a).re) := by
        dsimp only [sign]; split_ifs with hlt
        · linarith
        · have : (ω * u).re < (ω * a).re := lt_of_le_of_ne (not_lt.mp hlt) hu
          linarith
      let H := {q : ℂ | 0 < sign * ((ω * q).re - (ω * a).re)}
      have hH_disj : H ⊆ Cᶜ := fun q hq hqC => by
        change 0 < sign * ((ω * q).re - (ω * a).re) at hq
        rw [hline q hqC, sub_self, mul_zero] at hq; linarith
      have hH_conv : Convex ℝ H := by
        intro x hx y hy α β hα hβ hαβ
        simp only [H, mem_ofPred_eq] at hx hy ⊢
        have : ω * (α • x + β • y) = α • (ω * x) + β • (ω * y) := by
          simp only [Complex.real_smul]; ring
        rw [this, Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
        have hcalc : sign * (α * (ω * x).re + β * (ω * y).re - (ω * a).re) =
            α * (sign * ((ω * x).re - (ω * a).re)) + β * (sign * ((ω * y).re - (ω * a).re)) := by
          have hα1 : α = 1 - β := by linarith
          rw [hα1]; ring
        rw [hcalc]
        rcases eq_or_lt_of_le hα with rfl | hαp
        · have hβ1 : β = 1 := by linarith
          rw [hβ1]; linarith
        · exact add_pos_of_pos_of_nonneg (mul_pos hαp hx) (mul_nonneg hβ hy.le)
      have hbdd := (TauCeti.mem_filledHull_iff.mp hufh).subset
        (hH_conv.isPreconnected.subset_connectedComponentIn hpos_u hH_disj)
      obtain ⟨M, hM⟩ := hbdd.subset_closedBall u
      -- Move along direction `sign • ω⁻¹` to get arbitrarily far in `H`.
      set d : ℂ := sign • ω⁻¹
      have hd_ne : d ≠ 0 := by
        dsimp only [d, sign]; split_ifs <;> simp [hω]
      have hnd : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
      set t : ℝ := max 0 M / ‖d‖ + 1
      have htpos : 0 < t := by positivity
      have hqH : u + t • d ∈ H := by
        simp only [H, mem_ofPred_eq]
        have hmul : ω * (u + t • d) = ω * u + (t * sign : ℝ) • (1 : ℂ) := by
          dsimp only [d]; simp only [Complex.real_smul]
          push_cast; field_simp [hω]
        rw [hmul, Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.one_re]
        have hsq : sign * sign = 1 := by dsimp only [sign]; split_ifs <;> ring
        have : sign * ((ω * u).re + t * sign * 1 - (ω * a).re) =
            sign * ((ω * u).re - (ω * a).re) + t * (sign * sign) := by ring
        rw [this, hsq, mul_one]; linarith
      have hdist := Metric.mem_closedBall.mp (hM hqH)
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos htpos] at hdist
      have : t * ‖d‖ = max 0 M + ‖d‖ := by dsimp only [t]; field_simp [hnd.ne']
      linarith [le_max_right (0 : ℝ) M]
    have hz₀_line : (ω * z₀).re = (ω * a).re := by
      by_contra hne; exact hcompl_re z₀ hne hz₀_fh
    -- Since `filledHull C \ C` is open, `z₀` has an open ball in `filledHull C`, contradicting
    -- `hcompl_re`.
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hJ.isClosed.isOpen_filledHull_sdiff) z₀
      ⟨hz₀_fh, hz₀_notC⟩
    have hωinv : ω⁻¹ ≠ 0 := inv_ne_zero hω
    set z₁ := z₀ + (r / (2 * ‖ω⁻¹‖)) • ω⁻¹
    have hz₁_ball : z₁ ∈ Metric.ball z₀ r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : z₁ - z₀ = (r / (2 * ‖ω⁻¹‖)) • ω⁻¹ := by dsimp only [z₁]; abel
      have hnp : 0 < ‖ω⁻¹‖ := norm_pos_iff.mpr hωinv
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr (mul_pos two_pos hnp))]
      have hmul : r / (2 * ‖ω⁻¹‖) * ‖ω⁻¹‖ = r / 2 := by
        rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hnp.ne']
      linarith
    have hz₁_re : (ω * z₁).re ≠ (ω * a).re := by
      have hmul : ω * z₁ = ω * z₀ + (r / (2 * ‖ω⁻¹‖) : ℝ) • (1 : ℂ) := by
        dsimp only [z₁]; simp only [Complex.real_smul]; field_simp [hω]
      rw [hmul, Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.one_re, hz₀_line]
      have hpos : 0 < r / (2 * ‖ω⁻¹‖) := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hωinv))
      linarith
    exact hcompl_re z₁ hz₁_re (hball hz₁_ball).1
  rcases hnot_const_re with hmin_lt | hmax_gt
  · -- Pick `v` minimizing `(ω * v).im` among vertices achieving `(ω * v).re = (ω * vMin).re`.
    set F := V.filter fun v => (ω * v).re = (ω * vMin).re
    have hFne : F.Nonempty := ⟨vMin, Finset.mem_filter.mpr ⟨hvMin_V, rfl⟩⟩
    obtain ⟨v, hvF, hv_im_min⟩ := F.exists_min_image (fun u => (ω * u).im) hFne
    obtain ⟨hvV, hv_re⟩ := Finset.mem_filter.mp hvF
    have hva : v ≠ a := fun h => by rw [h] at hv_re; linarith
    have hvb : v ≠ b := fun h => by rw [h, ← hab_re] at hv_re; linarith
    refine ⟨ω, v, hω, hvV, hva, hvb, Or.inr fun z hzC hzv => ?_⟩
    have hz_hull := hC_hull hzC
    have hge_re : ∀ u ∈ (V : Set ℂ), (ω * v).re ≤ (ω * u).re := fun u hu => by
      rw [hv_re]; exact hvMin u hu
    have hz_re_ge : (ω * v).re ≤ (ω * z).re := by
      have hsub : convexHull ℝ (V : Set ℂ) ⊆ {u : ℂ | (ω * v).re ≤ (ω * u).re} := by
        refine convexHull_min hge_re ?_
        intro x hx y hy α β hα hβ hαβ
        simp only [mem_ofPred_eq] at hx hy ⊢
        have : ω * (α • x + β • y) = α • (ω * x) + β • (ω * y) := by
          simp only [Complex.real_smul]; ring
        rw [this, Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
        have h1 : α * (ω * v).re ≤ α * (ω * x).re := mul_le_mul_of_nonneg_left hx hα
        have h2 : β * (ω * v).re ≤ β * (ω * y).re := mul_le_mul_of_nonneg_left hy hβ
        have h3 : (α + β) * (ω * v).re = (ω * v).re := by rw [hαβ, one_mul]
        linarith
      exact hsub hz_hull
    rcases eq_or_lt_of_le hz_re_ge with heq | hlt
    · right
      refine ⟨heq, ?_⟩
      -- Since `z ∈ convexHull ℝ V` lies on the extreme face `(ω * ·).re = (ω * v).re`,
      -- `z ∈ convexHull ℝ F`, so `(ω * v).im ≤ (ω * z).im`; equality forces `ω * z = ω * v`!
      have hF_hull : ∀ u ∈ (V : Set ℂ), (ω * v).re < (ω * u).re ∨
          ((ω * u).re = (ω * v).re ∧ (ω * v).im ≤ (ω * u).im) := fun u hu => by
        rcases eq_or_lt_of_le (hge_re u hu) with h | h
        · right; exact ⟨h.symm, hv_im_min u (Finset.mem_filter.mpr ⟨hu, h.symm.trans hv_re⟩)⟩
        · left; exact h
      -- Wait: every `u ∈ V` satisfies `(ω * v).im ≤ (ω * u).im` OR `(ω * v).re < (ω * u).re`!
      -- Pick a huge `M > 0` so for all `u ∈ V`, `M * ((ω * u).re - (ω * v).re) + ((ω * u).im - (ω *
      -- v).im) ≥ 0`!
      have hexM : ∃ M : ℝ, 0 < M ∧ ∀ u ∈ V,
          0 ≤ M * ((ω * u).re - (ω * v).re) + ((ω * u).im - (ω * v).im) := by
        set G := V.filter fun u => (ω * v).re < (ω * u).re
        by_cases hG : G.Nonempty
        · obtain ⟨u₀, hu₀G, hu₀_max⟩ := G.exists_max_image
            (fun u => max 0 (((ω * v).im - (ω * u).im) / ((ω * u).re - (ω * v).re))) hG
          set M := max 1 (max 0 (((ω * v).im - (ω * u₀).im) / ((ω * u₀).re - (ω * v).re)) + 1)
          refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun u huV => ?_⟩
          rcases hF_hull u huV with hgt | ⟨hre', him'⟩
          · have huG : u ∈ G := Finset.mem_filter.mpr ⟨huV, hgt⟩
            have hle := hu₀_max u huG
            have hMge : ((ω * v).im - (ω * u).im) / ((ω * u).re - (ω * v).re) ≤ M :=
              le_trans (le_max_right 0 _) (le_trans hle (le_trans (by linarith) (le_max_right 1 _)))
            have hpos : 0 < (ω * u).re - (ω * v).re := sub_pos.mpr hgt
            have := (div_le_iff₀ hpos).mp hMge
            linarith
          · rw [hre', sub_self, mul_zero, zero_add]; linarith
        · refine ⟨1, zero_lt_one, fun u huV => ?_⟩
          rcases hF_hull u huV with hgt | ⟨hre', him'⟩
          · exact False.elim (hG ⟨u, Finset.mem_filter.mpr ⟨huV, hgt⟩⟩)
          · rw [hre', sub_self, mul_zero, zero_add]; linarith
      obtain ⟨M, _, hM⟩ := hexM
      have hz_ineq : 0 ≤ M * ((ω * z).re - (ω * v).re) + ((ω * z).im - (ω * v).im) := by
        have hsub : convexHull ℝ (V : Set ℂ) ⊆
            {u : ℂ | 0 ≤ M * ((ω * u).re - (ω * v).re) + ((ω * u).im - (ω * v).im)} := by
          refine convexHull_min (fun u hu => hM u hu) ?_
          intro x hx y hy α β hα hβ hαβ
          simp only [mem_ofPred_eq] at hx hy ⊢
          have : ω * (α • x + β • y) = α • (ω * x) + β • (ω * y) := by
            simp only [Complex.real_smul]; ring
          rw [this, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_re,
            Complex.smul_im, Complex.smul_im, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          have hcalc : M * (α * (ω * x).re + β * (ω * y).re - (ω * v).re) +
              (α * (ω * x).im + β * (ω * y).im - (ω * v).im) =
              α * (M * ((ω * x).re - (ω * v).re) + ((ω * x).im - (ω * v).im)) +
              β * (M * ((ω * y).re - (ω * v).re) + ((ω * y).im - (ω * v).im)) := by
            have hα1 : α = 1 - β := by linarith
            rw [hα1]; ring
          rw [hcalc]
          exact add_nonneg (mul_nonneg hα hx) (mul_nonneg hβ hy)
        exact hsub hz_hull
      rw [← heq, sub_self, mul_zero, zero_add] at hz_ineq
      refine lt_of_le_of_ne (by linarith) fun him_eq => hzv ?_
      have hmul_eq : ω * z = ω * v := Complex.ext heq.symm him_eq.symm
      exact mul_left_cancel₀ hω hmul_eq
    · exact Or.inl hlt
  · -- Symmetric: maximize `(ω * v).im` among vertices achieving `(ω * v).re = (ω * vMax).re`.
    set F := V.filter fun v => (ω * v).re = (ω * vMax).re
    have hFne : F.Nonempty := ⟨vMax, Finset.mem_filter.mpr ⟨hvMax_V, rfl⟩⟩
    obtain ⟨v, hvF, hv_im_max⟩ := F.exists_max_image (fun u => (ω * u).im) hFne
    obtain ⟨hvV, hv_re⟩ := Finset.mem_filter.mp hvF
    have hva : v ≠ a := fun h => by rw [h] at hv_re; linarith
    have hvb : v ≠ b := fun h => by rw [h, ← hab_re] at hv_re; linarith
    refine ⟨ω, v, hω, hvV, hva, hvb, Or.inl fun z hzC hzv => ?_⟩
    have hz_hull := hC_hull hzC
    have hle_re : ∀ u ∈ (V : Set ℂ), (ω * u).re ≤ (ω * v).re := fun u hu => by
      rw [hv_re]; exact hvMax u hu
    have hz_re_le : (ω * z).re ≤ (ω * v).re := by
      have hsub : convexHull ℝ (V : Set ℂ) ⊆ {u : ℂ | (ω * u).re ≤ (ω * v).re} := by
        refine convexHull_min hle_re ?_
        intro x hx y hy α β hα hβ hαβ
        simp only [mem_ofPred_eq] at hx hy ⊢
        have : ω * (α • x + β • y) = α • (ω * x) + β • (ω * y) := by
          simp only [Complex.real_smul]; ring
        rw [this, Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
        have h1 : α * (ω * x).re ≤ α * (ω * v).re := mul_le_mul_of_nonneg_left hx hα
        have h2 : β * (ω * y).re ≤ β * (ω * v).re := mul_le_mul_of_nonneg_left hy hβ
        have h3 : (α + β) * (ω * v).re = (ω * v).re := by rw [hαβ, one_mul]
        linarith
      exact hsub hz_hull
    rcases eq_or_lt_of_le hz_re_le with heq | hlt
    · right
      refine ⟨heq, ?_⟩
      have hF_hull : ∀ u ∈ (V : Set ℂ), (ω * u).re < (ω * v).re ∨
          ((ω * u).re = (ω * v).re ∧ (ω * u).im ≤ (ω * v).im) := fun u hu => by
        rcases eq_or_lt_of_le (hle_re u hu) with h | h
        · right; exact ⟨h, hv_im_max u (Finset.mem_filter.mpr ⟨hu, h.trans hv_re⟩)⟩
        · left; exact h
      have hexM : ∃ M : ℝ, 0 < M ∧ ∀ u ∈ V,
          0 ≤ M * ((ω * v).re - (ω * u).re) + ((ω * v).im - (ω * u).im) := by
        set G := V.filter fun u => (ω * u).re < (ω * v).re
        by_cases hG : G.Nonempty
        · obtain ⟨u₀, hu₀G, hu₀_max⟩ := G.exists_max_image
            (fun u => max 0 (((ω * u).im - (ω * v).im) / ((ω * v).re - (ω * u).re))) hG
          set M := max 1 (max 0 (((ω * u₀).im - (ω * v).im) / ((ω * v).re - (ω * u₀).re)) + 1)
          refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun u huV => ?_⟩
          rcases hF_hull u huV with hlt' | ⟨hre', him'⟩
          · have huG : u ∈ G := Finset.mem_filter.mpr ⟨huV, hlt'⟩
            have hle := hu₀_max u huG
            have hMge : ((ω * u).im - (ω * v).im) / ((ω * v).re - (ω * u).re) ≤ M :=
              le_trans (le_max_right 0 _) (le_trans hle (le_trans (by linarith) (le_max_right 1 _)))
            have hpos : 0 < (ω * v).re - (ω * u).re := sub_pos.mpr hlt'
            have := (div_le_iff₀ hpos).mp hMge
            linarith
          · rw [hre', sub_self, mul_zero, zero_add]; linarith
        · refine ⟨1, zero_lt_one, fun u huV => ?_⟩
          rcases hF_hull u huV with hlt' | ⟨hre', him'⟩
          · exact False.elim (hG ⟨u, Finset.mem_filter.mpr ⟨huV, hlt'⟩⟩)
          · rw [hre', sub_self, mul_zero, zero_add]; linarith
      obtain ⟨M, _, hM⟩ := hexM
      have hz_ineq : 0 ≤ M * ((ω * v).re - (ω * z).re) + ((ω * v).im - (ω * z).im) := by
        have hsub : convexHull ℝ (V : Set ℂ) ⊆
            {u : ℂ | 0 ≤ M * ((ω * v).re - (ω * u).re) + ((ω * v).im - (ω * u).im)} := by
          refine convexHull_min (fun u hu => hM u hu) ?_
          intro x hx y hy α β hα hβ hαβ
          simp only [mem_ofPred_eq] at hx hy ⊢
          have : ω * (α • x + β • y) = α • (ω * x) + β • (ω * y) := by
            simp only [Complex.real_smul]; ring
          rw [this, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_re,
            Complex.smul_im, Complex.smul_im, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          have hcalc : M * ((ω * v).re - (α * (ω * x).re + β * (ω * y).re)) +
              ((ω * v).im - (α * (ω * x).im + β * (ω * y).im)) =
              α * (M * ((ω * v).re - (ω * x).re) + ((ω * v).im - (ω * x).im)) +
              β * (M * ((ω * v).re - (ω * y).re) + ((ω * v).im - (ω * y).im)) := by
            have hα1 : α = 1 - β := by linarith
            rw [hα1]; ring
          rw [hcalc]
          exact add_nonneg (mul_nonneg hα hx) (mul_nonneg hβ hy)
        exact hsub hz_hull
      rw [heq, sub_self, mul_zero, zero_add] at hz_ineq
      refine lt_of_le_of_ne (by linarith) fun him_eq => hzv ?_
      have hmul_eq : ω * z = ω * v := Complex.ext heq him_eq
      exact mul_left_cancel₀ hω hmul_eq
    · exact Or.inl hlt

/-- Pullback of `corner_subset_filledHull_of_lex_extreme` through a nonzero complex multiplication
`z ↦ ω * z`. -/
theorem corner_subset_filledHull_of_rotated_lex_extreme {C : Set ℂ}
    (hJ : TauCeti.IsJordanCurve C) {ω a w b : ℂ} (hω : ω ≠ 0)
    (haC : a ∈ C) (hwC : w ∈ C) (hbC : b ∈ C) (hdet : orient a w b ≠ 0)
    (hlocal : ∃ r > 0, Metric.ball w r ∩ C = Metric.ball w r ∩ (segment ℝ a w ∪ segment ℝ w b))
    (hlex : (∀ z ∈ C, z ≠ w → (ω * z).re < (ω * w).re ∨
        ((ω * z).re = (ω * w).re ∧ (ω * z).im < (ω * w).im)) ∨
      (∀ z ∈ C, z ≠ w → (ω * w).re < (ω * z).re ∨
        ((ω * w).re = (ω * z).re ∧ (ω * w).im < (ω * z).im))) :
    ∃ ε > 0, Metric.ball w ε ∩ interior (convexHull ℝ ({a, w, b} : Set ℂ)) ⊆
      TauCeti.filledHull C := by
  let mulHomeo : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ ω hω
  have hJ' : TauCeti.IsJordanCurve (mulHomeo '' C) := hJ.image_homeomorph mulHomeo
  have hdet' : orient (ω * a) (ω * w) (ω * b) ≠ 0 := by
    have hcalc : orient (ω * a) (ω * w) (ω * b) = Complex.normSq ω * orient a w b := by
      simp only [orient_eq_cross, cross_eq_re_im]
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.normSq_apply]; ring
    rw [hcalc]
    exact mul_ne_zero (Complex.normSq_pos.mpr hω).ne' hdet
  obtain ⟨r, hr, hloc⟩ := hlocal
  have hωpos : 0 < ‖ω‖ := norm_pos_iff.mpr hω
  have hloc' : ∃ r' > 0, Metric.ball (ω * w) r' ∩ mulHomeo '' C =
      Metric.ball (ω * w) r' ∩ (segment ℝ (ω * a) (ω * w) ∪ segment ℝ (ω * w) (ω * b)) := by
    refine ⟨‖ω‖ * r, mul_pos hωpos hr, ?_⟩
    ext z
    set x := ω⁻¹ * z
    have hzx : z = ω * x := by dsimp only [x]; rw [← mul_assoc, mul_inv_cancel₀ hω, one_mul]
    have hball_iff : z ∈ Metric.ball (ω * w) (‖ω‖ * r) ↔ x ∈ Metric.ball w r := by
      rw [hzx, Metric.mem_ball, Metric.mem_ball, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul]
      exact mul_lt_mul_iff_right₀ hωpos
    have hC_iff : z ∈ mulHomeo '' C ↔ x ∈ C := by
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa [x, mulHomeo, hω] using hy
      · intro hx; exact ⟨x, hx, by simpa [mulHomeo] using hzx.symm⟩
    have hseg_iff : ∀ u v : ℂ, z ∈ segment ℝ (ω * u) (ω * v) ↔ x ∈ segment ℝ u v := fun u v => by
      constructor
      · rintro ⟨α, β, hα, hβ, hαβ, heq⟩
        refine ⟨α, β, hα, hβ, hαβ, mul_left_cancel₀ hω ?_⟩
        rw [← hzx, ← heq]; simp only [Complex.real_smul]; ring
      · rintro ⟨α, β, hα, hβ, hαβ, heq⟩
        refine ⟨α, β, hα, hβ, hαβ, ?_⟩
        rw [hzx, ← heq]; simp only [Complex.real_smul]; ring
    have hpt := Set.ext_iff.mp hloc x
    simp only [mem_inter_iff, mem_union] at hpt ⊢
    rw [hball_iff, hC_iff, hseg_iff a w, hseg_iff w b]
    exact hpt
  have hlex' : (∀ z ∈ mulHomeo '' C, z ≠ ω * w →
      z.re < (ω * w).re ∨ (z.re = (ω * w).re ∧ z.im < (ω * w).im)) ∨
      (∀ z ∈ mulHomeo '' C, z ≠ ω * w →
      (ω * w).re < z.re ∨ (z.re = (ω * w).re ∧ (ω * w).im < z.im)) := by
    rcases hlex with h1 | h2
    · left; rintro _ ⟨x, hxC, rfl⟩ hne
      exact h1 x hxC fun h => hne (by simp [mulHomeo, h])
    · right; rintro _ ⟨x, hxC, rfl⟩ hne
      rcases h2 x hxC fun h => hne (by simp [mulHomeo, h]) with hlt | ⟨hre, him⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨hre.symm, him⟩
  have ha'_mem : ω * a ∈ mulHomeo '' C := mem_image_of_mem mulHomeo haC
  have hw'_mem : ω * w ∈ mulHomeo '' C := mem_image_of_mem mulHomeo hwC
  have hb'_mem : ω * b ∈ mulHomeo '' C := mem_image_of_mem mulHomeo hbC
  obtain ⟨ε', hε', hsub⟩ := corner_subset_filledHull_of_lex_extreme hJ'
    ha'_mem hw'_mem hb'_mem hdet' hloc' hlex'
  refine ⟨ε' / ‖ω‖, div_pos hε' hωpos, fun z hz => ?_⟩
  have hmul_tri : convexHull ℝ ({ω * a, ω * w, ω * b} : Set ℂ) =
      mulHomeo '' convexHull ℝ ({a, w, b} : Set ℂ) := by
    let f : ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun u => ω * u
        map_add' := fun _ _ => mul_add _ _ _
        map_smul' := fun r u => by simp [Complex.real_smul]; ring }
    simpa [f, mulHomeo, image_insert_eq, image_singleton] using
      (f.image_convexHull ({a, w, b} : Set ℂ)).symm
  have hz_ball' : ω * z ∈ Metric.ball (ω * w) ε' := by
    rw [Metric.mem_ball, dist_eq_norm, ← mul_sub, norm_mul]
    have : ‖z - w‖ < ε' / ‖ω‖ := by simpa [dist_eq_norm] using hz.1
    exact (lt_div_iff₀' hωpos).mp this
  have hz_int' : ω * z ∈ interior (convexHull ℝ ({ω * a, ω * w, ω * b} : Set ℂ)) := by
    rw [hmul_tri, ← mulHomeo.image_interior]
    exact mem_image_of_mem mulHomeo hz.2
  have hmem := hsub ⟨hz_ball', hz_int'⟩
  by_contra hnot
  have hz_notC : z ∈ Cᶜ := fun h => hnot (TauCeti.subset_filledHull h)
  have hcc_eq : mulHomeo '' connectedComponentIn Cᶜ z =
      connectedComponentIn (mulHomeo '' C)ᶜ (ω * z) := by
    rw [← mulHomeo.image_compl C]
    exact mulHomeo.image_connectedComponentIn (s := Cᶜ) hz_notC
  have hbdd : Bornology.IsBounded (connectedComponentIn (mulHomeo '' C)ᶜ (ω * z)) :=
    TauCeti.mem_filledHull_iff.mp hmem
  rw [← hcc_eq] at hbdd
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℂ)
  have hbdd' : Bornology.IsBounded (connectedComponentIn Cᶜ z) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨R / ‖ω‖, fun y hy => ?_⟩
    have hnorm := Metric.mem_closedBall.mp (hR (mem_image_of_mem mulHomeo hy))
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [dist_zero_right] at hnorm
    change ‖ω * y‖ ≤ R at hnorm
    rw [norm_mul] at hnorm
    exact (le_div_iff₀' hωpos).mpr hnorm
  exact hnot (TauCeti.mem_filledHull_iff.mpr hbdd')

theorem polyChainMap_on_segment :
    ∀ (L : List ℂ) (hL_ge2 : 2 ≤ L.length) (j : ℕ) (hj : j < L.length - 1) (u : ℝ),
      u ∈ Icc ((j : ℝ) / ((L.length - 1 : ℕ) : ℝ))
        (((j + 1 : ℕ) : ℝ) / ((L.length - 1 : ℕ) : ℝ)) →
      polyChainMap L u =
        (1 - (u * ((L.length - 1 : ℕ) : ℝ) - (j : ℝ))) • L[j]'(by omega) +
        (u * ((L.length - 1 : ℕ) : ℝ) - (j : ℝ)) • L[j + 1]'(by omega)
  | [], hL_ge2, _, _, _, _ => by simp at hL_ge2
  | [_], hL_ge2, _, _, _, _ => by simp at hL_ge2
  | x :: y :: ys, _, j, hj, u, hu => by
    have h1 := polyChainMap_eval_segment (x := x) (y := y) (rest := ys) (j := j)
      (by simpa using hj) (by simpa using hu)
    have hg1 : (x :: y :: ys).getD j x = (x :: y :: ys)[j]'(by simp at hj ⊢; omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at hj ⊢; omega)]; rfl
    have hg2 : (x :: y :: ys).getD (j + 1) x = (x :: y :: ys)[j + 1]'(by simp at hj ⊢; omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at hj ⊢; omega)]; rfl
    rw [hg1, hg2] at h1
    simpa using h1

private theorem polyChainMap_at_node (L : List ℂ) (hL_ge2 : 2 ≤ L.length)
    (k : ℕ) (hk : k < L.length) :
    polyChainMap L ((k : ℝ) / ((L.length - 1 : ℕ) : ℝ)) = L[k]'hk := by
  set m : ℕ := L.length - 1
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by
    have : 1 ≤ m := by omega
    positivity
  by_cases hkl : k < m
  · rw [polyChainMap_on_segment L hL_ge2 k hkl ((k : ℝ) / (m : ℝ)) ⟨le_rfl,
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hm_rpos.le⟩,
      div_mul_cancel₀ _ hm_rpos.ne', sub_self, sub_zero, one_smul, zero_smul, add_zero]
  · have hkm : k = m := by omega
    have hdiv : ((k : ℝ) / (m : ℝ)) = 1 := by rw [hkm, div_self hm_rpos.ne']
    rw [hdiv]
    have hlast : L.getLast? = some (L[k]'hk) := by
      rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by omega)),
        Option.some.injEq, List.getLast_eq_getElem]
      congr 1; omega
    exact polyChainMap_one hlast

private theorem jordan_subpath_vertex_hull {L : List ℂ} (hL_ge2 : 2 ≤ L.length)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s < t)
    {C : Set ℂ}
    (hC_eq : C = polyChainMap L '' Icc s t ∨
      C = polyChainMap L '' Icc s t ∪ segment ℝ (polyChainMap L s) (polyChainMap L t)) :
    let m : ℕ := L.length - 1
    let interiorIdx : Finset (Fin L.length) :=
      Finset.univ.filter fun k => s < (k.val : ℝ) / (m : ℝ) ∧ (k.val : ℝ) / (m : ℝ) < t
    let V : Finset ℂ :=
      insert (polyChainMap L s) (insert (polyChainMap L t) (interiorIdx.image fun k => L[k.val]))
    (V : Set ℂ) ⊆ C ∧ C ⊆ convexHull ℝ (V : Set ℂ) := by
  intro m interiorIdx V
  have hm_pos : 1 ≤ m := by omega
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hγ_seg : ∀ (j : ℕ) (hj : j < m) (u : ℝ),
      u ∈ Icc ((j : ℝ) / (m : ℝ)) (((j + 1 : ℕ) : ℝ) / (m : ℝ)) →
      polyChainMap L u =
        (1 - (u * (m : ℝ) - (j : ℝ))) • L[j]'(by omega) +
        (u * (m : ℝ) - (j : ℝ)) • L[j + 1]'(by omega) :=
    fun j hj u hu => polyChainMap_on_segment L hL_ge2 j hj u hu
  have hγ_at_node : ∀ (k : ℕ) (hk : k < L.length),
      polyChainMap L ((k : ℝ) / (m : ℝ)) = L[k]'hk :=
    polyChainMap_at_node L hL_ge2
  refine ⟨?_, ?_⟩
  · intro x hx
    have hsub_img : polyChainMap L '' Icc s t ⊆ C := by
      rcases hC_eq with rfl | rfl
      · exact Subset.rfl
      · exact subset_union_left
    simp only [V, Finset.coe_insert, mem_insert_iff, Finset.coe_image, mem_image,
      Finset.mem_coe] at hx
    rcases hx with rfl | rfl | ⟨k, hk, rfl⟩
    · exact hsub_img ⟨s, ⟨le_rfl, hst.le⟩, rfl⟩
    · exact hsub_img ⟨t, ⟨hst.le, le_rfl⟩, rfl⟩
    · obtain ⟨hsk, hkt⟩ := (Finset.mem_filter.mp hk).2
      exact hsub_img ⟨(k.val : ℝ) / (m : ℝ), ⟨hsk.le, hkt.le⟩, hγ_at_node k.val k.isLt⟩
  · have hmemV_s : polyChainMap L s ∈ convexHull ℝ (V : Set ℂ) :=
      subset_convexHull ℝ _ (by simp [V])
    have hmemV_t : polyChainMap L t ∈ convexHull ℝ (V : Set ℂ) :=
      subset_convexHull ℝ _ (by simp [V])
    have himg_hull : polyChainMap L '' Icc s t ⊆ convexHull ℝ (V : Set ℂ) := by
      rintro _ ⟨u, hu, rfl⟩
      have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨le_trans hs.1 hu.1, le_trans hu.2 ht.2⟩
      set j := min ⌊u * (m : ℝ)⌋₊ (m - 1)
      have hjlt : j < m := by omega
      have hu_seg : u ∈ Icc ((j : ℝ) / (m : ℝ)) (((j + 1 : ℕ) : ℝ) / (m : ℝ)) := by
        by_cases hu1 : u = 1
        · subst hu1
          have hfl : ⌊(1 : ℝ) * (m : ℝ)⌋₊ = m := by rw [one_mul, Nat.floor_natCast]
          have hmin : j = m - 1 := by dsimp only [j]; rw [hfl]; omega
          rw [hmin]
          exact ⟨(div_le_one hm_rpos).mpr (by exact_mod_cast (show m - 1 ≤ m by omega)),
            by rw [show m - 1 + 1 = m by omega, div_self hm_rpos.ne']⟩
        · have hult : u < 1 := lt_of_le_of_ne hu01.2 hu1
          have hfl_lt : ⌊u * (m : ℝ)⌋₊ < m :=
            (Nat.floor_lt (mul_nonneg hu01.1 hm_rpos.le)).mpr (by nlinarith)
          have hmin : j = ⌊u * (m : ℝ)⌋₊ := by dsimp only [j]; omega
          rw [hmin]
          exact ⟨(div_le_iff₀ hm_rpos).mpr (Nat.floor_le (mul_nonneg hu01.1 hm_rpos.le)),
            (le_div_iff₀ hm_rpos).mpr (by push_cast; exact (Nat.lt_floor_add_one _).le)⟩
      set u₁ := max s ((j : ℝ) / (m : ℝ))
      set u₂ := min t (((j + 1 : ℕ) : ℝ) / (m : ℝ))
      have hu₁_le : u₁ ≤ u := max_le hu.1 hu_seg.1
      have hu_le_u₂ : u ≤ u₂ := le_min hu.2 hu_seg.2
      have hu₁_seg : u₁ ∈ Icc ((j : ℝ) / (m : ℝ)) (((j + 1 : ℕ) : ℝ) / (m : ℝ)) :=
        ⟨le_max_right _ _, le_trans hu₁_le hu_seg.2⟩
      have hu₂_seg : u₂ ∈ Icc ((j : ℝ) / (m : ℝ)) (((j + 1 : ℕ) : ℝ) / (m : ℝ)) :=
        ⟨le_trans hu_seg.1 hu_le_u₂, min_le_right _ _⟩
      have hmem_seg : polyChainMap L u ∈ segment ℝ (polyChainMap L u₁) (polyChainMap L u₂) := by
        rw [hγ_seg j hjlt u hu_seg, hγ_seg j hjlt u₁ hu₁_seg, hγ_seg j hjlt u₂ hu₂_seg]
        rcases eq_or_lt_of_le (le_trans hu₁_le hu_le_u₂) with heq | hlt12
        · have : u = u₁ := le_antisymm (heq ▸ hu_le_u₂) hu₁_le
          rw [this]; exact left_mem_segment ℝ _ _
        · have hne : u₂ - u₁ ≠ 0 := by linarith
          refine ⟨(u₂ - u) / (u₂ - u₁), (u - u₁) / (u₂ - u₁),
            div_nonneg (by linarith) (by linarith), div_nonneg (by linarith) (by linarith),
            by field_simp [hne]; ring, ?_⟩
          apply Complex.ext
          · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]; field_simp [hne]; ring
          · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]; field_simp [hne]; ring
      have hpt_V : ∀ k : ℕ, (hk : k < L.length) → s ≤ (k : ℝ) / (m : ℝ) →
          (k : ℝ) / (m : ℝ) ≤ t →
          polyChainMap L ((k : ℝ) / (m : ℝ)) ∈ convexHull ℝ (V : Set ℂ) := by
        intro k hk hsk hkt
        rcases eq_or_lt_of_le hsk with rfl | hsk'
        · exact hmemV_s
        rcases eq_or_lt_of_le hkt with rfl | hkt'
        · exact hmemV_t
        rw [hγ_at_node k hk]
        refine subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨k, hk⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsk', hkt'⟩, rfl⟩))))
      have hu₁_V' : polyChainMap L u₁ ∈ convexHull ℝ (V : Set ℂ) := by
        dsimp only [u₁]
        rcases le_total ((j : ℝ) / (m : ℝ)) s with h | h
        · rw [max_eq_left h]; exact hmemV_s
        · rw [max_eq_right h]; exact hpt_V j (by omega) h (le_trans hu_seg.1 hu.2)
      have hu₂_V' : polyChainMap L u₂ ∈ convexHull ℝ (V : Set ℂ) := by
        dsimp only [u₂]
        rcases le_total t (((j + 1 : ℕ) : ℝ) / (m : ℝ)) with h | h
        · rw [min_eq_left h]; exact hmemV_t
        · rw [min_eq_right h]; exact hpt_V (j + 1) (by omega) (le_trans hu.1 hu_seg.2) h
      exact (convex_convexHull ℝ _).segment_subset hu₁_V' hu₂_V' hmem_seg
    rcases hC_eq with rfl | rfl
    · exact himg_hull
    · exact union_subset himg_hull ((convex_convexHull ℝ _).segment_subset hmemV_s hmemV_t)

private theorem polyChainMap_image_Icc_around_node (L : List ℂ) (hL_ge2 : 2 ≤ L.length)
    (j : ℕ) (hj2 : j + 2 < L.length) {δ : ℝ} (hδpos : 0 < δ)
    (hδ1 : δ ≤ 1 / (2 * ((L.length - 1 : ℕ) : ℝ))) :
    let m : ℕ := L.length - 1
    let tk : ℝ := ((j + 1 : ℕ) : ℝ) / (m : ℝ)
    let a' : ℂ := (δ * (m : ℝ)) • L[j]'(by omega) + (1 - δ * (m : ℝ)) • L[j + 1]'(by omega)
    let b' : ℂ := (1 - δ * (m : ℝ)) • L[j + 1]'(by omega) + (δ * (m : ℝ)) • L[j + 2]'hj2
    polyChainMap L (tk - δ) = a' ∧ polyChainMap L (tk + δ) = b' ∧
      polyChainMap L '' Icc (tk - δ) (tk + δ) =
        segment ℝ a' (L[j + 1]'(by omega)) ∪ segment ℝ (L[j + 1]'(by omega)) b' := by
  intro m tk a' b'
  have hm_pos : 1 ≤ m := by omega
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hγ_seg : ∀ (i : ℕ) (hi : i < m) (u : ℝ),
      u ∈ Icc ((i : ℝ) / (m : ℝ)) (((i + 1 : ℕ) : ℝ) / (m : ℝ)) →
      polyChainMap L u =
        (1 - (u * (m : ℝ) - (i : ℝ))) • L[i]'(by omega) +
        (u * (m : ℝ) - (i : ℝ)) • L[i + 1]'(by omega) :=
    fun i hi u hu => polyChainMap_on_segment L hL_ge2 i hi u hu
  have hinv_lt : 1 / (2 * (m : ℝ)) < 1 / (m : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hm_rpos]; linarith
  have huL_ge : (j : ℝ) / (m : ℝ) < tk - δ := by
    dsimp only [tk]; rw [lt_sub_iff_add_lt, Nat.cast_add, Nat.cast_one, add_div]; linarith
  have huR_lt : tk + δ < ((j + 1 + 1 : ℕ) : ℝ) / (m : ℝ) := by
    have hstep : ((j + 1 + 1 : ℕ) : ℝ) / (m : ℝ) = tk + 1 / (m : ℝ) := by
      dsimp only [tk]; push_cast; ring
    linarith
  have ha'_eq : polyChainMap L (tk - δ) = a' := by
    rw [hγ_seg j (by omega) (tk - δ) ⟨huL_ge.le, by linarith⟩]
    have hcalc : (tk - δ) * (m : ℝ) - (j : ℝ) = 1 - δ * (m : ℝ) := by
      dsimp only [tk]; rw [sub_mul, div_mul_cancel₀ _ hm_rpos.ne']; push_cast; ring
    rw [hcalc]; dsimp only [a']; module
  have hb'_eq : polyChainMap L (tk + δ) = b' := by
    rw [hγ_seg (j + 1) (by omega) (tk + δ) ⟨by linarith, huR_lt.le⟩]
    have hcalc : (tk + δ) * (m : ℝ) - ((j + 1 : ℕ) : ℝ) = δ * (m : ℝ) := by
      dsimp only [tk]; rw [add_mul, div_mul_cancel₀ _ hm_rpos.ne']; ring
    rw [hcalc]
  refine ⟨ha'_eq, hb'_eq, ?_⟩
  ext z; constructor
  · rintro ⟨u, hu, rfl⟩
    rcases le_total u tk with hle | hge
    · left
      rw [hγ_seg j (by omega) u ⟨le_trans huL_ge.le hu.1, hle⟩]
      refine ⟨(tk - u) / δ, 1 - (tk - u) / δ, div_nonneg (by linarith) hδpos.le,
        by rw [sub_nonneg, div_le_one hδpos]; linarith [hu.1], by ring, ?_⟩
      have hne : δ ≠ 0 := hδpos.ne'
      have hcalc : u * (m : ℝ) - (j : ℝ) = 1 - (tk - u) * (m : ℝ) := by
        dsimp only [tk]; rw [sub_mul, div_mul_cancel₀ _ hm_rpos.ne']; push_cast; ring
      rw [hcalc]; dsimp only [a']
      apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]; field_simp [hne]; ring
      · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]; field_simp [hne]; ring
    · right
      rw [hγ_seg (j + 1) (by omega) u ⟨hge, le_trans hu.2 huR_lt.le⟩]
      refine ⟨1 - (u - tk) / δ, (u - tk) / δ,
        by rw [sub_nonneg, div_le_one hδpos]; linarith [hu.2],
        div_nonneg (by linarith) hδpos.le, by ring, ?_⟩
      have hne : δ ≠ 0 := hδpos.ne'
      have hcalc : u * (m : ℝ) - ((j + 1 : ℕ) : ℝ) = (u - tk) * (m : ℝ) := by
        dsimp only [tk]; rw [sub_mul, div_mul_cancel₀ _ hm_rpos.ne']
      rw [hcalc]; dsimp only [b']
      apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]; field_simp [hne]; ring
      · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]; field_simp [hne]; ring
  · rintro (⟨α, β, hα, hβ, hαβ, rfl⟩ | ⟨α, β, hα, hβ, hαβ, rfl⟩)
    · refine ⟨tk - α * δ, ⟨by nlinarith, by nlinarith⟩, ?_⟩
      rw [hγ_seg j (by omega) (tk - α * δ) ⟨by nlinarith [huL_ge], by nlinarith⟩]
      have hcalc : (tk - α * δ) * (m : ℝ) - (j : ℝ) = 1 - α * (δ * (m : ℝ)) := by
        dsimp only [tk]; rw [sub_mul, div_mul_cancel₀ _ hm_rpos.ne']; push_cast; ring
      rw [hcalc, show β = 1 - α by linarith]; dsimp only [a']; module
    · refine ⟨tk + β * δ, ⟨by nlinarith, by nlinarith⟩, ?_⟩
      rw [hγ_seg (j + 1) (by omega) (tk + β * δ) ⟨by nlinarith, by nlinarith [huR_lt]⟩]
      have hcalc : (tk + β * δ) * (m : ℝ) - ((j + 1 : ℕ) : ℝ) = β * (δ * (m : ℝ)) := by
        dsimp only [tk]; rw [add_mul, div_mul_cancel₀ _ hm_rpos.ne']; ring
      rw [hcalc, show α = 1 - β by linarith]; dsimp only [b']; module

private theorem corner_rescaled_subset {u w v : ℂ} {t : ℝ} (ht : 0 < t)
    (hdet : orient u w v ≠ 0) :
    let a' : ℂ := t • u + (1 - t) • w
    let b' : ℂ := (1 - t) • w + t • v
    orient a' w b' ≠ 0 ∧
      ∃ ε₂ > 0, ∀ z ∈ Metric.ball w ε₂ ∩ interior (convexHull ℝ ({u, w, v} : Set ℂ)),
        z ∈ interior (convexHull ℝ ({a', w, b'} : Set ℂ)) := by
  intro a' b'
  have hdet_a'b' : orient a' w b' = t ^ 2 * orient u w v := by
    dsimp only [a', b']; simp only [orient_eq_cross, cross_eq_re_im]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
  have hdet_ne : orient a' w b' ≠ 0 := by
    rw [hdet_a'b']; exact mul_ne_zero (pow_ne_zero 2 ht.ne') hdet
  refine ⟨hdet_ne, ?_⟩
  have hcont_f : Continuous (fun z : ℂ => orient a' z b' / orient a' w b') := by
    simp only [orient_eq_cross, cross_eq_re_im]; fun_prop
  obtain ⟨ε₂, hε₂, hε₂_pos⟩ := Metric.isOpen_iff.mp
    (isOpen_lt (continuous_const (y := (0 : ℝ))) hcont_f) w
    (show (0 : ℝ) < orient a' w b' / orient a' w b' by rw [div_self hdet_ne]; norm_num)
  refine ⟨ε₂, hε₂, fun z ⟨hzb, hz_int⟩ => ?_⟩
  obtain ⟨h1, _, h3⟩ := (mem_interior_convexHull_triple_iff hdet).mp hz_int
  rw [mem_interior_convexHull_triple_iff hdet_ne]
  have ho1 : orient z w b' = t * orient z w v := by
    dsimp only [b']; simp only [orient_eq_cross, cross_eq_re_im]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
  have ho3 : orient a' w z = t * orient u w z := by
    dsimp only [a']; simp only [orient_eq_cross, cross_eq_re_im]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
  refine ⟨?_, hε₂_pos hzb, ?_⟩
  · rw [ho1, hdet_a'b']
    have : t * orient z w v / (t ^ 2 * orient u w v) = (orient z w v / orient u w v) / t := by
      field_simp [ht.ne', hdet]
    rw [this]; exact div_pos h1 ht
  · rw [ho3, hdet_a'b']
    have : t * orient u w z / (t ^ 2 * orient u w v) = (orient u w z / orient u w v) / t := by
      field_simp [ht.ne', hdet]
    rw [this]; exact div_pos h3 ht

/-- **No Jordan subpath on a corner-free polygonal chain**: if a polygonal chain `L` has no
collinear consecutive triples and no open corner inside `polyRegion poly`, then no Jordan curve
`C` with `TauCeti.filledHull C ⊆ polyRegion poly` can be formed from `polyChainMap L '' Icc s t`
(either closed at `s, t` or closed by `segment ℝ (polyChainMap L s) (polyChainMap L t)`). -/
theorem no_jordan_subpath_of_no_corner {n : ℕ} {poly : Polygon ℂ n}
    {L : List ℂ} (hL_ge2 : 2 ≤ L.length)
    (hL_noncol : ∀ (j : ℕ) (hj : j + 2 < L.length),
      orient (L[j]'(by omega)) (L[j + 1]'(by omega)) (L[j + 2]'hj) ≠ 0)
    (hL_no_corner : ∀ (j : ℕ) (hj : j + 2 < L.length),
      ¬ ∃ ε > 0, Metric.ball (L[j + 1]'(by omega)) ε ∩
        interior (convexHull ℝ
          ({L[j]'(by omega), L[j + 1]'(by omega), L[j + 2]'hj} : Set ℂ)) ⊆
        polyRegion poly)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s < t)
    {C : Set ℂ} (hJ : TauCeti.IsJordanCurve C)
    (hC_filled : TauCeti.filledHull C ⊆ polyRegion poly)
    (hC_eq : C = polyChainMap L '' Icc s t ∨
      C = polyChainMap L '' Icc s t ∪ segment ℝ (polyChainMap L s) (polyChainMap L t))
    (hinj_st : InjOn (polyChainMap L) (Ico s t))
    (hdisj_seg : C = polyChainMap L '' Icc s t ∨
      polyChainMap L '' Ioo s t ∩ segment ℝ (polyChainMap L s) (polyChainMap L t) = ∅) :
    False := by
  set m : ℕ := L.length - 1
  have hm_pos : 1 ≤ m := by omega
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hγ_at_node : ∀ (k : ℕ) (hk : k < L.length),
      polyChainMap L ((k : ℝ) / (m : ℝ)) = L[k]'hk :=
    polyChainMap_at_node L hL_ge2
  let interiorIdx : Finset (Fin L.length) :=
    Finset.univ.filter fun k => s < (k.val : ℝ) / (m : ℝ) ∧ (k.val : ℝ) / (m : ℝ) < t
  let V : Finset ℂ :=
    insert (polyChainMap L s) (insert (polyChainMap L t) (interiorIdx.image fun k => L[k.val]))
  obtain ⟨_, hC_hull⟩ := jordan_subpath_vertex_hull hL_ge2 hs ht hst hC_eq
  -- Find a rotated lex-extreme vertex `v ∈ V \ {polyChainMap L s, polyChainMap L t}`.
  have hex_v : ∃ (ω : ℂ) (k : Fin L.length), ω ≠ 0 ∧
      s < (k.val : ℝ) / (m : ℝ) ∧ (k.val : ℝ) / (m : ℝ) < t ∧
      L[k.val] ≠ polyChainMap L s ∧ L[k.val] ≠ polyChainMap L t ∧
      ((∀ z ∈ C, z ≠ L[k.val] → (ω * z).re < (ω * L[k.val]).re ∨
          ((ω * z).re = (ω * L[k.val]).re ∧ (ω * z).im < (ω * L[k.val]).im)) ∨
       (∀ z ∈ C, z ≠ L[k.val] → (ω * L[k.val]).re < (ω * z).re ∨
          ((ω * L[k.val]).re = (ω * z).re ∧ (ω * L[k.val]).im < (ω * z).im))) := by
    by_cases heq_st : polyChainMap L s = polyChainMap L t
    · have hex_notV : ∃ b₀ : ℂ, polyChainMap L s ≠ b₀ ∧ b₀ ∉ V := by
        obtain ⟨R, hR⟩ := (V.finite_toSet.isBounded).subset_closedBall (0 : ℂ)
        set b₀ : ℂ := ⟨max (R + 1) (‖polyChainMap L s‖ + 1), 0⟩
        refine ⟨b₀, fun h => ?_, fun h => ?_⟩
        · have h1 : b₀.re ≤ ‖b₀‖ := Complex.re_le_norm b₀
          have h2 : ‖polyChainMap L s‖ + 1 ≤ b₀.re := le_max_right _ _
          have h3 : ‖b₀‖ = ‖polyChainMap L s‖ := congrArg norm h.symm
          linarith
        · have h1 := Metric.mem_closedBall.mp (hR h)
          rw [dist_zero_right] at h1
          have h2 : b₀.re ≤ ‖b₀‖ := Complex.re_le_norm b₀
          have h3 : R + 1 ≤ b₀.re := le_max_left _ _
          linarith
      obtain ⟨b₀, hne_b₀, _⟩ := hex_notV
      obtain ⟨ω, v, hω, hvV, hvs, _, hlex⟩ :=
        exists_rotated_lex_extreme_ne_pair hJ hC_hull hne_b₀
      have hv_img : v ∈ interiorIdx.image fun k => L[k.val] := by
        simp only [Finset.mem_insert] at hvV
        rcases hvV with rfl | rfl | h
        · exact absurd rfl hvs
        · exact absurd heq_st.symm hvs
        · exact h
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv_img
      obtain ⟨hsk, hkt⟩ := (Finset.mem_filter.mp hk).2
      exact ⟨ω, k, hω, hsk, hkt, hvs, by rwa [← heq_st], hlex⟩
    · obtain ⟨ω, v, hω, hvV, hvs, hvt, hlex⟩ :=
        exists_rotated_lex_extreme_ne_pair hJ hC_hull heq_st
      have hv_img : v ∈ interiorIdx.image fun k => L[k.val] := by
        simp only [Finset.mem_insert] at hvV
        rcases hvV with rfl | rfl | h
        · exact absurd rfl hvs
        · exact absurd rfl hvt
        · exact h
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv_img
      obtain ⟨hsk, hkt⟩ := (Finset.mem_filter.mp hk).2
      exact ⟨ω, k, hω, hsk, hkt, hvs, hvt, hlex⟩
  obtain ⟨ω, k, hω, hsk, hkt, _, hkt_ne, hlex⟩ := hex_v
  have hk_pos : 1 ≤ k.val := by
    by_contra h0; push Not at h0
    have : k.val = 0 := by omega
    rw [this, Nat.cast_zero, zero_div] at hsk; linarith [hs.1]
  have hk_lt_m : k.val < m := by
    by_contra hge; push Not at hge
    have : k.val = m := by omega
    rw [this, div_self hm_rpos.ne'] at hkt; linarith [ht.2]
  set j : ℕ := k.val - 1
  have hj2 : j + 2 < L.length := by omega
  have hj1 : j + 1 = k.val := by omega
  set tk : ℝ := ((j + 1 : ℕ) : ℝ) / (m : ℝ)
  have htk_eq : tk = (k.val : ℝ) / (m : ℝ) := by dsimp only [tk]; rw [hj1]
  have hγ_tk : polyChainMap L tk = L[j + 1]'(by omega) := hγ_at_node (j + 1) (by omega)
  set δ := min (min (tk - s) (t - tk)) (1 / (2 * (m : ℝ)))
  have hδpos : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (by positivity)
  have hδ1 : δ ≤ 1 / (2 * (m : ℝ)) := min_le_right _ _
  set uL : ℝ := tk - δ
  set uR : ℝ := tk + δ
  obtain ⟨ha'_eq, hb'_eq, hseg_uL_uR⟩ :=
    polyChainMap_image_Icc_around_node L hL_ge2 j hj2 hδpos hδ1
  set a' : ℂ := (δ * (m : ℝ)) • L[j]'(by omega) + (1 - δ * (m : ℝ)) • L[j + 1]'(by omega)
  set b' : ℂ := (1 - δ * (m : ℝ)) • L[j + 1]'(by omega) + (δ * (m : ℝ)) • L[j + 2]'hj2
  have hsub_C : polyChainMap L '' Icc s t ⊆ C := by
    rcases hC_eq with rfl | rfl <;> [exact Subset.rfl; exact subset_union_left]
  have huL_ge_s : s ≤ uL := by
    dsimp only [uL, δ]
    linarith [min_le_left (tk - s) (t - tk),
      min_le_left (min (tk - s) (t - tk)) (1 / (2 * (m : ℝ)))]
  have huR_le_t : uR ≤ t := by
    dsimp only [uR, δ]
    linarith [min_le_right (tk - s) (t - tk),
      min_le_left (min (tk - s) (t - tk)) (1 / (2 * (m : ℝ)))]
  have ha'_C : a' ∈ C := hsub_C ⟨uL, ⟨huL_ge_s, by linarith⟩, ha'_eq⟩
  have hb'_C : b' ∈ C := hsub_C ⟨uR, ⟨by linarith, huR_le_t⟩, hb'_eq⟩
  have hw_C : L[j + 1]'(by omega) ∈ C := hsub_C ⟨tk, ⟨by linarith, by linarith⟩, hγ_tk⟩
  let K_out : Set ℂ :=
    polyChainMap L '' Icc s uL ∪ polyChainMap L '' Icc uR t ∪
      (if C = polyChainMap L '' Icc s t then ∅
        else segment ℝ (polyChainMap L s) (polyChainMap L t))
  have hK_closed : IsClosed K_out := by
    refine ((isCompact_Icc.image (continuous_polyChainMap L)).isClosed.union
      (isCompact_Icc.image (continuous_polyChainMap L)).isClosed).union ?_
    split_ifs
    · exact isClosed_empty
    · rw [segment_eq_image]; exact (isCompact_Icc.image (by fun_prop)).isClosed
  have hw_not_K : L[j + 1]'(by omega) ∉ K_out := by
    intro hmem
    rcases hmem with (⟨u, hu, heq⟩ | ⟨u, hu, heq⟩) | hseg
    · have htk_lt : u < tk := by linarith [hu.2]
      have := hinj_st ⟨hu.1, by linarith⟩ ⟨by linarith, by linarith⟩ (heq.trans hγ_tk.symm)
      linarith
    · have htk_lt : tk < u := by linarith [hu.1]
      rcases eq_or_lt_of_le hu.2 with rfl | hut
      · exact hkt_ne (by simpa only [hj1] using heq.symm)
      · have := hinj_st ⟨by linarith, by linarith⟩ ⟨by linarith, hut⟩ (hγ_tk.trans heq.symm)
        linarith
    · split_ifs at hseg with hC1
      · exact hseg
      · rcases hdisj_seg with hC1' | hdisj
        · exact hC1 hC1'
        · have : L[j + 1]'(by omega) ∈ polyChainMap L '' Ioo s t ∩
              segment ℝ (polyChainMap L s) (polyChainMap L t) :=
            ⟨⟨tk, ⟨by linarith, by linarith⟩, hγ_tk⟩, hseg⟩
          rw [hdisj] at this; exact this
  obtain ⟨r₀, hr₀, hball_r₀⟩ := Metric.isOpen_iff.mp hK_closed.isOpen_compl _ hw_not_K
  have hloc_C : Metric.ball (L[j + 1]'(by omega)) r₀ ∩ C =
      Metric.ball (L[j + 1]'(by omega)) r₀ ∩
        (segment ℝ a' (L[j + 1]'(by omega)) ∪ segment ℝ (L[j + 1]'(by omega)) b') := by
    ext z; constructor
    · rintro ⟨hzb, hzC⟩
      refine ⟨hzb, ?_⟩
      rw [← hseg_uL_uR]
      have hznK : z ∉ K_out := hball_r₀ hzb
      by_cases hC1 : C = polyChainMap L '' Icc s t
      · rw [hC1] at hzC; obtain ⟨u, hu, rfl⟩ := hzC
        refine ⟨u, ⟨?_, ?_⟩, rfl⟩
        · by_contra hlt; exact hznK (Or.inl (Or.inl ⟨u, ⟨hu.1, le_of_not_ge hlt⟩, rfl⟩))
        · by_contra hgt; exact hznK (Or.inl (Or.inr ⟨u, ⟨le_of_not_ge hgt, hu.2⟩, rfl⟩))
      · have h2 := hC_eq.resolve_left hC1
        rw [h2] at hzC
        rcases hzC with ⟨u, hu, rfl⟩ | hseg
        · refine ⟨u, ⟨?_, ?_⟩, rfl⟩
          · by_contra hlt; exact hznK (Or.inl (Or.inl ⟨u, ⟨hu.1, le_of_not_ge hlt⟩, rfl⟩))
          · by_contra hgt; exact hznK (Or.inl (Or.inr ⟨u, ⟨le_of_not_ge hgt, hu.2⟩, rfl⟩))
        · exact absurd (Or.inr (by simp [hC1, hseg])) hznK
    · rintro ⟨hzb, hseg⟩
      rw [← hseg_uL_uR] at hseg
      obtain ⟨u, hu, rfl⟩ := hseg
      exact ⟨hzb, hsub_C ⟨u, ⟨le_trans huL_ge_s hu.1, le_trans hu.2 huR_le_t⟩, rfl⟩⟩
  obtain ⟨hdet_a'b'_ne, ε₂, hε₂, hrescale⟩ :=
    corner_rescaled_subset (mul_pos hδpos hm_rpos) (hL_noncol j hj2)
  have hlex_j :
      (∀ z ∈ C, z ≠ L[j + 1]'(by omega) →
          (ω * z).re < (ω * L[j + 1]'(by omega)).re ∨
          ((ω * z).re = (ω * L[j + 1]'(by omega)).re ∧
            (ω * z).im < (ω * L[j + 1]'(by omega)).im)) ∨
      (∀ z ∈ C, z ≠ L[j + 1]'(by omega) →
          (ω * L[j + 1]'(by omega)).re < (ω * z).re ∨
          ((ω * L[j + 1]'(by omega)).re = (ω * z).re ∧
            (ω * L[j + 1]'(by omega)).im < (ω * z).im)) := by
    simpa only [hj1] using hlex
  obtain ⟨ε, hε, hcorner_a'b'⟩ := corner_subset_filledHull_of_rotated_lex_extreme hJ hω
    ha'_C hw_C hb'_C hdet_a'b'_ne ⟨r₀, hr₀, hloc_C⟩ hlex_j
  refine hL_no_corner j hj2 ⟨min ε ε₂, lt_min hε hε₂, fun z hz => ?_⟩
  exact hC_filled (hcorner_a'b'
    ⟨Metric.ball_subset_ball (min_le_left _ _) hz.1,
      hrescale z ⟨Metric.ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩⟩)

end Papers.arxiv_2412_15053
