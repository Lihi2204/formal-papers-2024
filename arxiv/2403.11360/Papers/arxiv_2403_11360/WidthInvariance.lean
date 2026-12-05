/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ádám Sagmeister, "On the area of ordinary
   hyperbolic reduced polygons", arXiv:2403.11360 (v1), https://arxiv.org/abs/2403.11360v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11360.AreaMonotonicity
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Semicircle
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation

/-!
# Hyperbolic Width Invariance, Vertical Projections, and Perpendicular Semicircles

Helper infrastructure for proving minimal width and reducedness of hyperbolic polygons in
`MinimalWidth.lean` and `Theorem3_1Refutation.lean`:
1. `PSL(2, ℝ)`-invariance and boundary-orientation invariance of `lineDist`, `IsSupportingLine`,
   `widthAlong`, `minimalWidth`, `IsConvexBody`, and `IsReduced`.
2. Orthogonal projection `nearestVertical z` onto the vertical geodesic `geodesicLine 1` and its
   exact distance formula `cosh (dist z (nearestVertical z)) = √(1 + (z.re / z.im)^2)`.
3. Perpendicular geodesic semicircles `perpSemicircle c r` and their half-plane characterizations.
4. Basic supporting-line bounds for `widthAlong` and `minimalWidth` on `CompactConvexPolygon`.

## Main declarations

* `Papers.arxiv_2403_11360.widthAlong_smul`
* `Papers.arxiv_2403_11360.minimalWidth_smul`
* `Papers.arxiv_2403_11360.isReduced_smul_iff`
* `Papers.arxiv_2403_11360.nearestVertical`
* `Papers.arxiv_2403_11360.perpSemicircle`
* `Papers.arxiv_2403_11360.le_minimalWidth_of_forall`

## Source correspondence

* `main.tex` (v1), Section 2 (lines 134–137).

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti (pslS pslS_mul_self)
open TauCeti.UpperHalfPlane TauCeti.UpperHalfPlane.CompactConvexPolygon
open scoped MatrixGroups Real Pointwise

namespace Papers.arxiv_2403_11360

/-! ### `PSL(2, ℝ)`-Invariance of Hyperbolic Width and Reducedness -/

/-- Left-translation invariance of the infimal distance between two hyperbolic lines. -/
lemma lineDist_smul_left (h g₁ g₂ : PSL(2, ℝ)) :
    UpperHalfPlane.lineDist (h * g₁) (h * g₂) = UpperHalfPlane.lineDist g₁ g₂ := by
  simp only [UpperHalfPlane.lineDist_def]
  congr 1
  ext d
  constructor
  · rintro ⟨x, ⟨t₁, rfl⟩, y, ⟨t₂, rfl⟩, rfl⟩
    refine ⟨geodesicLine g₁ t₁, ⟨t₁, rfl⟩, geodesicLine g₂ t₂, ⟨t₂, rfl⟩, ?_⟩
    rw [← smul_geodesicLine, ← smul_geodesicLine, (isometry_smul ℍ h).dist_eq]
  · rintro ⟨x, ⟨t₁, rfl⟩, y, ⟨t₂, rfl⟩, rfl⟩
    refine ⟨geodesicLine (h * g₁) t₁, ⟨t₁, rfl⟩, geodesicLine (h * g₂) t₂, ⟨t₂, rfl⟩, ?_⟩
    rw [← smul_geodesicLine, ← smul_geodesicLine, (isometry_smul ℍ h).dist_eq]

/-- `PSL(2, ℝ)`-equivariance of supporting geodesic lines. -/
lemma isSupportingLine_smul_iff (h g : PSL(2, ℝ)) (K : Set ℍ) :
    UpperHalfPlane.IsSupportingLine (h * g) (h • K) ↔ UpperHalfPlane.IsSupportingLine g K := by
  refine ⟨fun hs ↦ ?_, fun hs ↦ hs.smul h⟩
  have hs' := hs.smul h⁻¹
  rwa [← mul_assoc, inv_mul_cancel, one_mul, inv_smul_smul] at hs'

/-- `PSL(2, ℝ)`-invariance of width along a geodesic line. -/
lemma widthAlong_smul (h g : PSL(2, ℝ)) (K : Set ℍ) :
    UpperHalfPlane.widthAlong (h • K) (h * g) = UpperHalfPlane.widthAlong K g := by
  simp only [UpperHalfPlane.widthAlong_def]
  congr 1
  ext d
  constructor
  · rintro ⟨g', hg', rfl⟩
    refine ⟨h⁻¹ * g', ?_, ?_⟩
    · rw [← isSupportingLine_smul_iff h (h⁻¹ * g') K, mul_inv_cancel_left]
      exact hg'
    · rw [← lineDist_smul_left h g (h⁻¹ * g'), mul_inv_cancel_left]
  · rintro ⟨g', hg', rfl⟩
    refine ⟨h * g', (isSupportingLine_smul_iff h g' K).2 hg', ?_⟩
    rw [lineDist_smul_left]

/-- `PSL(2, ℝ)`-invariance of minimal width. -/
lemma minimalWidth_smul (h : PSL(2, ℝ)) (K : Set ℍ) :
    UpperHalfPlane.minimalWidth (h • K) = UpperHalfPlane.minimalWidth K := by
  simp only [UpperHalfPlane.minimalWidth_def]
  congr 1
  ext d
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨h⁻¹ * g, ?_, ?_⟩
    · rw [← isSupportingLine_smul_iff h (h⁻¹ * g) K, mul_inv_cancel_left]
      exact hg
    · rw [← widthAlong_smul h (h⁻¹ * g) K, mul_inv_cancel_left]
  · rintro ⟨g, hg, rfl⟩
    refine ⟨h * g, (isSupportingLine_smul_iff h g K).2 hg, ?_⟩
    rw [widthAlong_smul]

/-- `PSL(2, ℝ)`-invariance of being a hyperbolic convex body. -/
lemma isConvexBody_smul_iff (h : PSL(2, ℝ)) (K : Set ℍ) :
    UpperHalfPlane.IsConvexBody (h • K) ↔ UpperHalfPlane.IsConvexBody K := by
  have heq : ∀ h' : PSL(2, ℝ), ∀ S : Set ℍ,
      UpperHalfPlane.IsConvexBody S → UpperHalfPlane.IsConvexBody (h' • S) := by
    intro h' S hS
    rw [UpperHalfPlane.isConvexBody_iff] at hS ⊢
    rcases hS with ⟨hc, hint, hconv⟩
    refine ⟨?_, ?_, ?_⟩
    · have hcont : Continuous (fun z : ℍ ↦ h' • z) := (isometry_smul ℍ h').continuous
      simpa [Set.image_smul] using hc.image hcont
    · obtain ⟨p, hp⟩ := hint
      have hcont : Continuous (fun z : ℍ ↦ h'⁻¹ • z) := (isometry_smul ℍ h'⁻¹).continuous
      have hsub : (fun z : ℍ ↦ h'⁻¹ • z) ⁻¹' interior S ⊆ interior (h' • S) := by
        refine interior_maximal ?_ ((isOpen_interior).preimage hcont)
        intro z hz
        rw [Set.mem_preimage] at hz
        exact ⟨h'⁻¹ • z, interior_subset hz, smul_inv_smul h' z⟩
      refine ⟨h' • p, hsub ?_⟩
      simpa [Set.mem_preimage, inv_smul_smul] using hp
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [← smul_geodesicSegment]
      exact Set.smul_set_mono (hconv x hx y hy)
  refine ⟨fun hK ↦ ?_, heq h K⟩
  simpa [inv_smul_smul] using heq h⁻¹ (h • K) hK

/-- `PSL(2, ℝ)`-invariance of hyperbolic reducedness. -/
lemma isReduced_smul_iff (h : PSL(2, ℝ)) (K : Set ℍ) :
    UpperHalfPlane.IsReduced (h • K) ↔ UpperHalfPlane.IsReduced K := by
  have heq : ∀ h' : PSL(2, ℝ), ∀ S : Set ℍ,
      UpperHalfPlane.IsReduced S → UpperHalfPlane.IsReduced (h' • S) := by
    intro h' S hS
    rw [UpperHalfPlane.isReduced_iff] at hS ⊢
    rcases hS with ⟨hS_body, hmin⟩
    refine ⟨(isConvexBody_smul_iff h' S).2 hS_body, fun K' hK' hss ↦ ?_⟩
    have hK'_inv : UpperHalfPlane.IsConvexBody (h'⁻¹ • K') :=
      (isConvexBody_smul_iff h'⁻¹ K').2 hK'
    have hss_inv : h'⁻¹ • K' ⊂ S := by
      rw [Set.ssubset_iff_subset_ne] at hss ⊢
      refine ⟨?_, fun heq' ↦ hss.2 ?_⟩
      · rintro _ ⟨y, hy, rfl⟩
        obtain ⟨s, hs, hsy⟩ := Set.mem_smul_set.1 (hss.1 hy)
        simpa [← hsy, inv_smul_smul] using hs
      · rw [← smul_inv_smul h' K', heq']
    have hlt := hmin (h'⁻¹ • K') hK'_inv hss_inv
    rw [← minimalWidth_smul h'⁻¹ K', ← minimalWidth_smul h'⁻¹ (h' • S), inv_smul_smul]
    exact hlt
  refine ⟨fun hK ↦ ?_, heq h K⟩
  simpa [inv_smul_smul] using heq h⁻¹ (h • K) hK

/-- Reversing orientation via `pslS` preserves supporting lines. -/
lemma isSupportingLine_mul_pslS {g : PSL(2, ℝ)} {K : Set ℍ} :
    UpperHalfPlane.IsSupportingLine (g * pslS) K ↔ UpperHalfPlane.IsSupportingLine g K := by
  have hswap : ∀ g' : PSL(2, ℝ),
      UpperHalfPlane.IsSupportingLine g' K → UpperHalfPlane.IsSupportingLine (g' * pslS) K := by
    intro g' hg'
    rw [UpperHalfPlane.isSupportingLine_iff] at hg' ⊢
    rcases hg' with ⟨hne, hside⟩
    refine ⟨?_, ?_⟩
    · rwa [range_geodesicLine_mul_pslS]
    · rw [leftHalfPlane_mul_pslS, rightHalfPlane_mul_pslS]
      exact hside.symm
  refine ⟨fun h ↦ ?_, hswap g⟩
  simpa [mul_assoc, pslS_mul_self] using hswap (g * pslS) h

/-- Reversing the first line's orientation preserves `lineDist`. -/
lemma lineDist_mul_pslS_left (g₁ g₂ : PSL(2, ℝ)) :
    UpperHalfPlane.lineDist (g₁ * pslS) g₂ = UpperHalfPlane.lineDist g₁ g₂ := by
  simp only [UpperHalfPlane.lineDist_def, range_geodesicLine_mul_pslS]

/-- Reversing the second line's orientation preserves `lineDist`. -/
lemma lineDist_mul_pslS_right (g₁ g₂ : PSL(2, ℝ)) :
    UpperHalfPlane.lineDist g₁ (g₂ * pslS) = UpperHalfPlane.lineDist g₁ g₂ := by
  simp only [UpperHalfPlane.lineDist_def, range_geodesicLine_mul_pslS]

/-- Translating along the first line via `dilation s` preserves `lineDist`. -/
lemma lineDist_mul_dilation_left (g₁ g₂ : PSL(2, ℝ)) (s : ℝ) :
    UpperHalfPlane.lineDist (g₁ * ↑(dilation s)) g₂ = UpperHalfPlane.lineDist g₁ g₂ := by
  simp only [UpperHalfPlane.lineDist_def, range_geodesicLine_mul_dilation]

/-- Translating along a geodesic via `dilation s` preserves `IsSupportingLine`. -/
lemma isSupportingLine_mul_dilation {g : PSL(2, ℝ)} {s : ℝ} {K : Set ℍ} :
    UpperHalfPlane.IsSupportingLine (g * ↑(dilation s)) K ↔
      UpperHalfPlane.IsSupportingLine g K := by
  simp only [UpperHalfPlane.isSupportingLine_iff, range_geodesicLine_mul_dilation,
    leftHalfPlane_mul_dilation, rightHalfPlane_mul_dilation]

/-- Reversing orientation via `pslS` preserves `widthAlong`. -/
lemma widthAlong_mul_pslS (g : PSL(2, ℝ)) (K : Set ℍ) :
    UpperHalfPlane.widthAlong K (g * pslS) = UpperHalfPlane.widthAlong K g := by
  simp only [UpperHalfPlane.widthAlong_def, lineDist_mul_pslS_left]

/-- Translating along a geodesic via `dilation s` preserves `widthAlong`. -/
lemma widthAlong_mul_dilation (g : PSL(2, ℝ)) (s : ℝ) (K : Set ℍ) :
    UpperHalfPlane.widthAlong K (g * ↑(dilation s)) = UpperHalfPlane.widthAlong K g := by
  simp only [UpperHalfPlane.widthAlong_def, lineDist_mul_dilation_left]

/-- Any pair of points on two geodesic lines upper-bounds `lineDist`. -/
lemma lineDist_le_dist_of_mem {g₁ g₂ : PSL(2, ℝ)} {x y : ℍ}
    (hx : x ∈ Set.range (geodesicLine g₁)) (hy : y ∈ Set.range (geodesicLine g₂)) :
    UpperHalfPlane.lineDist g₁ g₂ ≤ dist x y := by
  rw [UpperHalfPlane.lineDist_def]
  refine csInf_le ⟨0, ?_⟩ ⟨x, hx, y, hy, rfl⟩
  rintro d ⟨a, _, b, _, rfl⟩
  exact dist_nonneg

/-- Symmetry of `lineDist`. -/
lemma lineDist_comm (g₁ g₂ : PSL(2, ℝ)) :
    UpperHalfPlane.lineDist g₁ g₂ = UpperHalfPlane.lineDist g₂ g₁ := by
  simp only [UpperHalfPlane.lineDist_def]
  congr 1
  ext d
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨y, hy, x, hx, dist_comm _ _⟩
  · rintro ⟨y, hy, x, hx, rfl⟩
    exact ⟨x, hx, y, hy, dist_comm _ _⟩

/-! ### Distance to Vertical Geodesic and Hypercycle Semicircles -/

/-- Lower bound on distance from `z` to any point on the vertical geodesic `geodesicLine 1`. -/
lemma dist_vertical_geodesic_ge (z u : ℍ)
    (hu : u ∈ Set.range (geodesicLine (1 : PSL(2, ℝ)))) :
    Real.sqrt (1 + (z.re / z.im) ^ 2) ≤ Real.cosh (dist z u) := by
  rw [TauCeti.UpperHalfPlane.mem_range_geodesicLine_iff, inv_one, one_smul] at hu
  have hy' : 0 < u.im := u.im_pos
  have hy : 0 < z.im := z.im_pos
  have hcosh : Real.cosh (dist z u) = (z.re ^ 2 + z.im ^ 2 + u.im ^ 2) / (2 * z.im * u.im) := by
    rw [UpperHalfPlane.cosh_dist', hu, sub_zero]
  rw [hcosh]
  set r := Real.sqrt (z.re ^ 2 + z.im ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr_sq : r ^ 2 = z.re ^ 2 + z.im ^ 2 := Real.sq_sqrt (by positivity)
  have hLHS : Real.sqrt (1 + (z.re / z.im) ^ 2) = r / z.im := by
    rw [show 1 + (z.re / z.im) ^ 2 = (z.re ^ 2 + z.im ^ 2) / z.im ^ 2 by field_simp; ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq hy.le]
  rw [hLHS, div_le_div_iff₀ hy (by positivity)]
  nlinarith [sq_nonneg (u.im - r)]

/-- The closest point to `z : ℍ` on the vertical geodesic `geodesicLine (1 : PSL(2, ℝ))`. -/
def nearestVertical (z : ℍ) : ℍ :=
  geodesicLine (1 : PSL(2, ℝ)) (Real.log (Real.sqrt (z.re ^ 2 + z.im ^ 2)))

/-- Unfolded definition of `nearestVertical`. -/
theorem nearestVertical_def (z : ℍ) :
    nearestVertical z =
      geodesicLine (1 : PSL(2, ℝ)) (Real.log (Real.sqrt (z.re ^ 2 + z.im ^ 2))) := by
  rfl

/-- `nearestVertical z` lies on the vertical geodesic `geodesicLine 1`. -/
lemma nearestVertical_mem_range (z : ℍ) :
    nearestVertical z ∈ Set.range (geodesicLine (1 : PSL(2, ℝ))) :=
  ⟨_, rfl⟩

/-- Exact formula for `cosh (dist z (nearestVertical z))`. -/
lemma cosh_dist_nearestVertical (z : ℍ) :
    Real.cosh (dist z (nearestVertical z)) = Real.sqrt (1 + (z.re / z.im) ^ 2) := by
  set r := Real.sqrt (z.re ^ 2 + z.im ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr_sq : r ^ 2 = z.re ^ 2 + z.im ^ 2 := Real.sq_sqrt (by positivity)
  have hnv : (nearestVertical z).re = 0 ∧ (nearestVertical z).im = r := by
    refine ⟨?_, ?_⟩
    · rw [nearestVertical, geodesicLine_one_apply, UpperHalfPlane.mk_re]
    · rw [nearestVertical, geodesicLine_one_apply, UpperHalfPlane.mk_im, Real.exp_log hr_pos]
  rw [UpperHalfPlane.cosh_dist', hnv.1, hnv.2, sub_zero]
  have hy : 0 < z.im := z.im_pos
  have hLHS : (z.re ^ 2 + z.im ^ 2 + r ^ 2) / (2 * z.im * r) = r / z.im := by
    rw [← hr_sq]
    field_simp
    ring
  have hRHS : Real.sqrt (1 + (z.re / z.im) ^ 2) = r / z.im := by
    rw [show 1 + (z.re / z.im) ^ 2 = (z.re ^ 2 + z.im ^ 2) / z.im ^ 2 by field_simp; ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq hy.le]
  exact hLHS.trans hRHS.symm

/-- Continuity of `z ↦ dist z (nearestVertical z)` on `ℍ`. -/
lemma continuous_dist_nearestVertical :
    Continuous (fun z : ℍ ↦ dist z (nearestVertical z)) := by
  have hnv_cont : Continuous nearestVertical := by
    refine (isometry_geodesicLine 1).continuous.comp ?_
    refine Real.continuousOn_log.comp_continuous ?_ ?_
    · refine Real.continuous_sqrt.comp ?_
      exact (UpperHalfPlane.continuous_re.pow 2).add (UpperHalfPlane.continuous_im.pow 2)
    · intro z
      exact Set.mem_compl_singleton_iff.2 (Real.sqrt_pos.2 (by positivity)).ne'
  exact continuous_dist.comp (continuous_id.prodMk hnv_cont)

/-- For `z.re ≤ 0` and `0 ≤ w`, `dist z (nearestVertical z) ≤ w ↔ -z.re ≤ z.im * sinh w`. -/
lemma dist_nearestVertical_le_iff {z : ℍ} {w : ℝ} (hw : 0 ≤ w) (hz : z.re ≤ 0) :
    dist z (nearestVertical z) ≤ w ↔ -z.re ≤ z.im * Real.sinh w := by
  have hcosh_iff : dist z (nearestVertical z) ≤ w ↔
      Real.cosh (dist z (nearestVertical z)) ≤ Real.cosh w := by
    have h := Real.cosh_le_cosh (x := dist z (nearestVertical z)) (y := w)
    rw [abs_of_nonneg (dist_nonneg : 0 ≤ dist z (nearestVertical z)), abs_of_nonneg hw] at h
    exact h.symm
  rw [hcosh_iff, cosh_dist_nearestVertical]
  have hy : 0 < z.im := z.im_pos
  have hcosh_w : 0 < Real.cosh w := Real.cosh_pos w
  have hsinh_nn : 0 ≤ Real.sinh w := Real.sinh_nonneg_iff.2 hw
  have hsq : Real.sqrt (1 + (z.re / z.im) ^ 2) ≤ Real.cosh w ↔
      1 + (z.re / z.im) ^ 2 ≤ Real.cosh w ^ 2 := by
    constructor
    · intro h
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      rwa [Real.sq_sqrt (by positivity)] at h2
    · intro h
      exact (Real.sqrt_le_iff).2 ⟨hcosh_w.le, h⟩
  rw [hsq]
  have hid : Real.cosh w ^ 2 = 1 + Real.sinh w ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq w]
  rw [hid]
  have hsq2 : (z.re / z.im) ^ 2 ≤ Real.sinh w ^ 2 ↔ -z.re / z.im ≤ Real.sinh w := by
    have heq : (z.re / z.im) ^ 2 = (-z.re / z.im) ^ 2 := by ring
    rw [heq]
    have hnn : 0 ≤ -z.re / z.im := div_nonneg (neg_nonneg.2 hz) hy.le
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  rw [show (1 + (z.re / z.im) ^ 2 ≤ 1 + Real.sinh w ^ 2 ↔ (z.re / z.im) ^ 2 ≤ Real.sinh w ^ 2)
    by constructor <;> intro h <;> linarith, hsq2, div_le_iff₀ hy, mul_comm (Real.sinh w) z.im]

/-- For `z.re ≤ 0` and `0 ≤ w`, `w ≤ dist z (nearestVertical z) ↔ z.im * sinh w ≤ -z.re`. -/
lemma le_dist_nearestVertical_iff {z : ℍ} {w : ℝ} (hw : 0 ≤ w) (hz : z.re ≤ 0) :
    w ≤ dist z (nearestVertical z) ↔ z.im * Real.sinh w ≤ -z.re := by
  have hcosh_iff : w ≤ dist z (nearestVertical z) ↔
      Real.cosh w ≤ Real.cosh (dist z (nearestVertical z)) := by
    have h := Real.cosh_le_cosh (x := w) (y := dist z (nearestVertical z))
    rw [abs_of_nonneg (dist_nonneg : 0 ≤ dist z (nearestVertical z)), abs_of_nonneg hw] at h
    exact h.symm
  rw [hcosh_iff, cosh_dist_nearestVertical]
  have hy : 0 < z.im := z.im_pos
  have hcosh_w : 0 < Real.cosh w := Real.cosh_pos w
  have hsinh_nn : 0 ≤ Real.sinh w := Real.sinh_nonneg_iff.2 hw
  have hsq : Real.cosh w ≤ Real.sqrt (1 + (z.re / z.im) ^ 2) ↔
      Real.cosh w ^ 2 ≤ 1 + (z.re / z.im) ^ 2 := by
    constructor
    · intro h
      have h2 := pow_le_pow_left₀ hcosh_w.le h 2
      rwa [Real.sq_sqrt (by positivity)] at h2
    · intro h
      exact Real.le_sqrt_of_sq_le h
  rw [hsq, show Real.cosh w ^ 2 = 1 + Real.sinh w ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq w]]
  have hsq2 : Real.sinh w ^ 2 ≤ (z.re / z.im) ^ 2 ↔ Real.sinh w ≤ -z.re / z.im := by
    have heq : (z.re / z.im) ^ 2 = (-z.re / z.im) ^ 2 := by ring
    rw [heq]
    have hnn : 0 ≤ -z.re / z.im := div_nonneg (neg_nonneg.2 hz) hy.le
    constructor <;> intro h <;> nlinarith
  rw [show (1 + Real.sinh w ^ 2 ≤ 1 + (z.re / z.im) ^ 2 ↔ Real.sinh w ^ 2 ≤ (z.re / z.im) ^ 2)
    by constructor <;> intro h <;> linarith, hsq2, le_div_iff₀ hy, mul_comm (Real.sinh w) z.im]

/-- Cone bound from distance to `UpperHalfPlane.I`. -/
lemma neg_re_le_im_sinh_of_dist_I_le {z : ℍ} {w : ℝ} (hw : 0 ≤ w) (hz : z.re ≤ 0)
    (hdist : dist z UpperHalfPlane.I ≤ w) : -z.re ≤ z.im * Real.sinh w := by
  rw [← dist_nearestVertical_le_iff hw hz]
  have hle : Real.cosh (dist z (nearestVertical z)) ≤ Real.cosh (dist z UpperHalfPlane.I) := by
    rw [cosh_dist_nearestVertical]
    refine dist_vertical_geodesic_ge z UpperHalfPlane.I ⟨0, ?_⟩
    rw [geodesicLine_zero, one_smul]
  have h1 : dist z (nearestVertical z) ≤ dist z UpperHalfPlane.I := by
    have habs := Real.cosh_le_cosh.1 hle
    rwa [abs_of_nonneg (dist_nonneg : 0 ≤ dist z (nearestVertical z)),
      abs_of_nonneg (dist_nonneg : 0 ≤ dist z UpperHalfPlane.I)] at habs
  exact h1.trans hdist

/-- The geodesic semicircle centered at `-c` on `ℝ` with Euclidean radius `r`. -/
def perpSemicircle (c r : ℝ) : PSL(2, ℝ) :=
  upperRightHom (-c) * ↑(dilation (Real.log r)) * ↑(rotation (Real.pi / 4))

/-- Unfolded definition of `perpSemicircle`. -/
theorem perpSemicircle_def (c r : ℝ) :
    perpSemicircle c r =
      upperRightHom (-c) * ↑(dilation (Real.log r)) * ↑(rotation (Real.pi / 4)) := by
  rfl

/-- Inverse action formula for `perpSemicircle c r`. -/
lemma perpSemicircle_inv_smul_eq (c : ℝ) {r : ℝ} (hr : 0 < r) (z : ℍ) :
    ((perpSemicircle c r)⁻¹ • z : ℍ) =
      (↑(rotation (Real.pi / 4)) : PSL(2, ℝ))⁻¹ •
        UpperHalfPlane.mk ⟨(z.re + c) / r, z.im / r⟩ (div_pos z.im_pos hr) := by
  simp only [perpSemicircle, mul_inv_rev, mul_smul]
  congr 1
  have hdil_inv : (↑(dilation (Real.log r)) : PSL(2, ℝ))⁻¹ = ↑(dilation (-Real.log r)) := by
    rw [← QuotientGroup.mk_inv]
    congr 1
    exact inv_eq_of_mul_eq_one_right (by rw [← dilation_add, add_neg_cancel, dilation_zero])
  have htrans_inv : (upperRightHom (-c))⁻¹ = upperRightHom c := by
    refine inv_eq_of_mul_eq_one_right ?_
    refine eq_of_smul_eq_smul (α := ℍ) fun w ↦ ?_
    rw [mul_smul, upperRightHom_smul, upperRightHom_smul, neg_vadd_vadd, one_smul]
  rw [hdil_inv, htrans_inv, UpperHalfPlane.pslMk_smul]
  apply UpperHalfPlane.coe_injective
  rw [TauCeti.UpperHalfPlane.coe_dilation_smul, upperRightHom_smul, Real.exp_neg, Real.exp_log hr,
    UpperHalfPlane.coe_vadd]
  have hr0 : r ≠ 0 := hr.ne'
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re, UpperHalfPlane.coe_re]
    field_simp
    ring
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_add,
      Complex.add_im, UpperHalfPlane.coe_im]
    field_simp

/-- Membership in `rightHalfPlane (perpSemicircle c r)` equals the exterior of the disk
`(z.re + c)^2 + z.im^2 ≤ r^2`. -/
lemma mem_rightHalfPlane_perpSemicircle_iff (c : ℝ) {r : ℝ} (hr : 0 < r) (z : ℍ) :
    z ∈ rightHalfPlane (perpSemicircle c r) ↔ r ^ 2 < (z.re + c) ^ 2 + z.im ^ 2 := by
  rw [mem_rightHalfPlane_iff]
  set w : ℍ := UpperHalfPlane.mk ⟨(z.re + c) / r, z.im / r⟩ (div_pos z.im_pos hr)
  have hinv : ((perpSemicircle c r)⁻¹ • z : ℍ) =
      (↑(rotation (Real.pi / 4)) : PSL(2, ℝ))⁻¹ • w :=
    perpSemicircle_inv_smul_eq c hr z
  rw [hinv, ← mem_rightHalfPlane_iff, TauCeti.UpperHalfPlane.mem_rightHalfPlane_rotation_iff]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpi4_1 : Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) = 1 / 2 := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
    linear_combination (1 / 4 : ℝ) * hs2
  have hpi4_2 : Real.cos (Real.pi / 4) ^ 2 - Real.sin (Real.pi / 4) ^ 2 = 0 := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]; ring
  rw [hpi4_1, hpi4_2, zero_mul, add_zero]
  have hnsq : Complex.normSq (w : ℂ) = ((z.re + c) ^ 2 + z.im ^ 2) / r ^ 2 := by
    simp only [w, Complex.normSq_apply]
    field_simp
  rw [hnsq]
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  constructor
  · intro h
    have h1 : 1 < ((z.re + c) ^ 2 + z.im ^ 2) / r ^ 2 := by linarith
    exact (one_lt_div hr2).1 h1
  · intro h
    have h1 : 1 < ((z.re + c) ^ 2 + z.im ^ 2) / r ^ 2 := (one_lt_div hr2).2 h
    linarith

/-- Membership in `closure (rightHalfPlane (perpSemicircle c r))`. -/
lemma mem_closure_rightHalfPlane_perpSemicircle_iff (c : ℝ) {r : ℝ} (hr : 0 < r) (z : ℍ) :
    z ∈ closure (rightHalfPlane (perpSemicircle c r)) ↔
      r ^ 2 ≤ (z.re + c) ^ 2 + z.im ^ 2 := by
  rw [mem_closure_rightHalfPlane_iff]
  set w : ℍ := UpperHalfPlane.mk ⟨(z.re + c) / r, z.im / r⟩ (div_pos z.im_pos hr)
  have hinv : ((perpSemicircle c r)⁻¹ • z : ℍ) =
      (↑(rotation (Real.pi / 4)) : PSL(2, ℝ))⁻¹ • w :=
    perpSemicircle_inv_smul_eq c hr z
  rw [hinv, TauCeti.UpperHalfPlane.re_rotation_inv_smul]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpi4_1 : Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) = 1 / 2 := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
    linear_combination (1 / 4 : ℝ) * hs2
  have hpi4_2 : Real.cos (Real.pi / 4) ^ 2 - Real.sin (Real.pi / 4) ^ 2 = 0 := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]; ring
  rw [hpi4_1, hpi4_2, zero_mul, add_zero]
  have hden : 0 < Complex.normSq ((Real.sin (Real.pi / 4) : ℂ) * w + Real.cos (Real.pi / 4)) :=
    TauCeti.UpperHalfPlane.normSq_sin_mul_add_cos_pos (Real.pi / 4) w
  rw [le_div_iff₀ (by positivity), zero_mul]
  have hnsq : Complex.normSq (w : ℂ) = ((z.re + c) ^ 2 + z.im ^ 2) / r ^ 2 := by
    simp only [w, Complex.normSq_apply]
    field_simp
  rw [hnsq]
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  constructor
  · intro h
    have h1 : 1 ≤ ((z.re + c) ^ 2 + z.im ^ 2) / r ^ 2 := by linarith
    exact (one_le_div hr2).1 h1
  · intro h
    have h1 : 1 ≤ ((z.re + c) ^ 2 + z.im ^ 2) / r ^ 2 := (one_le_div hr2).2 h
    linarith

/-- Characterization of `Set.range (geodesicLine (perpSemicircle c r))`. -/
lemma mem_range_perpSemicircle_iff (c : ℝ) {r : ℝ} (hr : 0 < r) (z : ℍ) :
    z ∈ Set.range (geodesicLine (perpSemicircle c r)) ↔
      (z.re + c) ^ 2 + z.im ^ 2 = r ^ 2 := by
  have hmem : z ∈ Set.range (geodesicLine (perpSemicircle c r)) ↔
      z ∈ closure (rightHalfPlane (perpSemicircle c r)) ∧
        z ∉ rightHalfPlane (perpSemicircle c r) := by
    rw [closure_rightHalfPlane, Set.mem_union]
    have hdisj := disjoint_rightHalfPlane_range_geodesicLine (perpSemicircle c r)
    constructor
    · intro hz
      exact ⟨Or.inr hz, Set.disjoint_right.1 hdisj hz⟩
    · rintro ⟨hr' | hg, hnot⟩
      · exact absurd hr' hnot
      · exact hg
  rw [hmem, mem_closure_rightHalfPlane_perpSemicircle_iff c hr z,
    mem_rightHalfPlane_perpSemicircle_iff c hr z, not_lt, eq_comm]
  exact le_antisymm_iff.symm

/-- Membership in `closure (leftHalfPlane (perpSemicircle c r))`. -/
lemma mem_closure_leftHalfPlane_perpSemicircle_iff (c : ℝ) {r : ℝ} (hr : 0 < r) (z : ℍ) :
    z ∈ closure (leftHalfPlane (perpSemicircle c r)) ↔
      (z.re + c) ^ 2 + z.im ^ 2 ≤ r ^ 2 := by
  rw [mem_closure_leftHalfPlane_iff, show ((perpSemicircle c r)⁻¹ • z : ℍ).re ≤ 0 ↔
      ¬ 0 < ((perpSemicircle c r)⁻¹ • z : ℍ).re from not_lt.symm, ← mem_rightHalfPlane_iff,
    mem_rightHalfPlane_perpSemicircle_iff c hr z, not_lt]

/-- Any point inside the cone `-z.re ≤ z.im * sinh w` lies in the closed right half-plane of
every tangent `perpSemicircle`. -/
lemma mem_closure_rightHalfPlane_perpSemicircle_of_cone {z : ℍ} {w t : ℝ}
    (hw : 0 < w) (ht : 0 < t) (hz_re : z.re ≤ 0) (hz_cone : -z.re ≤ z.im * Real.sinh w) :
    z ∈ closure (rightHalfPlane (perpSemicircle (t * Real.cosh w / Real.sinh w)
      (t / Real.sinh w))) := by
  have hs_pos : 0 < Real.sinh w := Real.sinh_pos_iff.2 hw
  rw [mem_closure_rightHalfPlane_perpSemicircle_iff _ (div_pos ht hs_pos)]
  have hy_sq : z.re ^ 2 ≤ z.im ^ 2 * Real.sinh w ^ 2 := by nlinarith
  have hdiff : ((z.re + t * Real.cosh w / Real.sinh w) ^ 2 + z.im ^ 2 - (t / Real.sinh w) ^ 2) *
      Real.sinh w ^ 2 =
      (z.re * Real.cosh w + t * Real.sinh w) ^ 2 + (z.im ^ 2 * Real.sinh w ^ 2 - z.re ^ 2) := by
    have hs_ne : Real.sinh w ≠ 0 := hs_pos.ne'
    field_simp
    linear_combination (t ^ 2 - z.re ^ 2) * Real.cosh_sq_sub_sinh_sq w
  have hpos_prod : 0 ≤ ((z.re + t * Real.cosh w / Real.sinh w) ^ 2 + z.im ^ 2 -
      (t / Real.sinh w) ^ 2) * Real.sinh w ^ 2 := by
    rw [hdiff]
    nlinarith [sq_nonneg (z.re * Real.cosh w + t * Real.sinh w)]
  have hs2 : 0 < Real.sinh w ^ 2 := sq_pos_of_pos hs_pos
  linarith [nonneg_of_mul_nonneg_left hpos_prod hs2]

/-- Distance from the vertical geodesic `1` to any tangent `perpSemicircle` is at least `w`. -/
lemma lineDist_one_perpSemicircle_ge {w t : ℝ} (hw : 0 < w) (ht : 0 < t) :
    w ≤ UpperHalfPlane.lineDist 1 (perpSemicircle (t * Real.cosh w / Real.sinh w)
      (t / Real.sinh w)) := by
  have hs_pos : 0 < Real.sinh w := Real.sinh_pos_iff.2 hw
  set c := t * Real.cosh w / Real.sinh w
  set r := t / Real.sinh w
  have hr_pos : 0 < r := div_pos ht hs_pos
  rw [UpperHalfPlane.lineDist_def]
  refine le_csInf ?_ ?_
  · exact ⟨dist (geodesicLine 1 0) (geodesicLine (perpSemicircle c r) 0),
      ⟨geodesicLine 1 0, ⟨0, rfl⟩, geodesicLine (perpSemicircle c r) 0, ⟨0, rfl⟩, rfl⟩⟩
  · rintro d ⟨u, hu, z, hz, rfl⟩
    rw [mem_range_perpSemicircle_iff c hr_pos z] at hz
    have hge1 := dist_vertical_geodesic_ge z u hu
    rw [dist_comm] at hge1
    have hcosh_w : Real.cosh w ≤ Real.sqrt (1 + (z.re / z.im) ^ 2) := by
      have hid : Real.cosh w ^ 2 = 1 + Real.sinh w ^ 2 := by
        linarith [Real.cosh_sq_sub_sinh_sq w]
      have hcr : c ^ 2 - r ^ 2 = t ^ 2 := by
        dsimp only [c, r]
        have hs_ne : Real.sinh w ≠ 0 := hs_pos.ne'
        field_simp
        rw [hid]
        ring
      have hsq_id : r ^ 2 * (z.re ^ 2 + z.im ^ 2) - c ^ 2 * z.im ^ 2 =
          (c * z.re + t ^ 2) ^ 2 := by
        have hcirc : z.im ^ 2 = r ^ 2 - (z.re + c) ^ 2 := by linarith
        rw [hcirc, show t ^ 2 = c ^ 2 - r ^ 2 from hcr.symm]
        ring
      have hbound : c ^ 2 * z.im ^ 2 ≤ r ^ 2 * (z.re ^ 2 + z.im ^ 2) := by
        nlinarith [sq_nonneg (c * z.re + t ^ 2)]
      have hratio : Real.cosh w ^ 2 ≤ 1 + (z.re / z.im) ^ 2 := by
        have hy : 0 < z.im := z.im_pos
        have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr_pos
        have hcr_div : Real.cosh w = c / r := by
          dsimp only [c, r]
          have hs_ne : Real.sinh w ≠ 0 := hs_pos.ne'
          field_simp
        rw [hcr_div, div_pow, show 1 + (z.re / z.im) ^ 2 = (z.re ^ 2 + z.im ^ 2) / z.im ^ 2
          by field_simp; ring, div_le_div_iff₀ hr2 (sq_pos_of_pos hy),
          mul_comm (z.re ^ 2 + z.im ^ 2)]
        exact hbound
      exact Real.le_sqrt_of_sq_le hratio
    have hle_cosh : Real.cosh w ≤ Real.cosh (dist u z) := hcosh_w.trans hge1
    have habs := Real.cosh_le_cosh.1 hle_cosh
    rwa [abs_of_nonneg hw.le, abs_of_nonneg (dist_nonneg : 0 ≤ dist u z)] at habs

/-- A point `z` with `z.re ≤ 0` lying on the right side of every tangent `perpSemicircle` lies
in the cone `-z.re ≤ z.im * sinh w`. -/
lemma mem_cone_of_forall_perpSemicircle {z : ℍ} {w : ℝ} (hw : 0 < w) (hz : z.re ≤ 0)
    (hmem : ∀ t : ℝ, 0 < t → z ∈ closure (rightHalfPlane
      (perpSemicircle (t * Real.cosh w / Real.sinh w) (t / Real.sinh w)))) :
    -z.re ≤ z.im * Real.sinh w := by
  rcases eq_or_lt_of_le hz with hz0 | hzlt
  · rw [hz0, neg_zero]
    exact mul_nonneg z.im_pos.le (Real.sinh_nonneg_iff.2 hw.le)
  · have hs_pos : 0 < Real.sinh w := Real.sinh_pos_iff.2 hw
    have hc_pos : 0 < Real.cosh w := Real.cosh_pos w
    set t := -z.re * Real.cosh w / Real.sinh w
    have ht_pos : 0 < t := div_pos (mul_pos (neg_pos.2 hzlt) hc_pos) hs_pos
    have hcirc := (mem_closure_rightHalfPlane_perpSemicircle_iff _ (div_pos ht_pos hs_pos) z).1
      (hmem t ht_pos)
    have hsq_id : ((t / Real.sinh w) ^ 2 - (z.re + t * Real.cosh w / Real.sinh w) ^ 2) *
        Real.sinh w ^ 4 = z.re ^ 2 * Real.sinh w ^ 2 := by
      dsimp only [t]
      have hs_ne : Real.sinh w ≠ 0 := hs_pos.ne'
      have hid : Real.cosh w ^ 2 = 1 + Real.sinh w ^ 2 := by
        linarith [Real.cosh_sq_sub_sinh_sq w]
      field_simp
      rw [hid]
      ring
    have hs4 : 0 < Real.sinh w ^ 4 := pow_pos hs_pos 4
    have hsub : z.re ^ 2 / Real.sinh w ^ 2 ≤ z.im ^ 2 := by
      have h1 : (t / Real.sinh w) ^ 2 - (z.re + t * Real.cosh w / Real.sinh w) ^ 2 ≤ z.im ^ 2 := by
        linarith
      have h2 : (t / Real.sinh w) ^ 2 - (z.re + t * Real.cosh w / Real.sinh w) ^ 2 =
          z.re ^ 2 / Real.sinh w ^ 2 := by
        have hs4_ne : Real.sinh w ^ 4 ≠ 0 := hs4.ne'
        have hs2_ne : Real.sinh w ^ 2 ≠ 0 := (sq_pos_of_pos hs_pos).ne'
        calc (t / Real.sinh w) ^ 2 - (z.re + t * Real.cosh w / Real.sinh w) ^ 2
            = ((t / Real.sinh w) ^ 2 - (z.re + t * Real.cosh w / Real.sinh w) ^ 2) *
                Real.sinh w ^ 4 / Real.sinh w ^ 4 := by field_simp
          _ = z.re ^ 2 * Real.sinh w ^ 2 / Real.sinh w ^ 4 := by rw [hsq_id]
          _ = z.re ^ 2 / Real.sinh w ^ 2 := by field_simp
      linarith
    have hprod : z.re ^ 2 ≤ (z.im * Real.sinh w) ^ 2 := by
      have hs2 : 0 < Real.sinh w ^ 2 := sq_pos_of_pos hs_pos
      have h1 := (div_le_iff₀ hs2).1 hsub
      nlinarith
    have hrhs_nn : 0 ≤ z.im * Real.sinh w := mul_nonneg z.im_pos.le hs_pos.le
    nlinarith

/-! ### Supporting Lines and Width Bounds -/

/-- Every side line of a `CompactConvexPolygon` supports its carrier. -/
lemma side_isSupportingLine {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) (i : Fin n) :
    UpperHalfPlane.IsSupportingLine (geodesicBetween (P.vertex i) (P.vertex (i + 1)))
      P.carrier := by
  rw [UpperHalfPlane.isSupportingLine_iff]
  refine ⟨⟨P.vertex i, P.vertex_mem_carrier i, mem_range_geodesicLine_geodesicBetween_left _ _⟩,
    Or.inl ?_⟩
  exact P.carrier_subset_closure_leftHalfPlane (fun j ↦ P.vertex_mem_closure_leftHalfPlane i j)

/-- Distance between two supporting lines of a compact set `K` is bounded above by `diam K`. -/
lemma lineDist_le_diam_of_supporting {K : Set ℍ} (hK : IsCompact K) {g₁ g₂ : PSL(2, ℝ)}
    (h₁ : UpperHalfPlane.IsSupportingLine g₁ K) (h₂ : UpperHalfPlane.IsSupportingLine g₂ K) :
    UpperHalfPlane.lineDist g₁ g₂ ≤ Metric.diam K := by
  rw [UpperHalfPlane.isSupportingLine_iff] at h₁ h₂
  obtain ⟨x, hxK, hx_range⟩ := h₁.1
  obtain ⟨y, hyK, hy_range⟩ := h₂.1
  exact (lineDist_le_dist_of_mem hx_range hy_range).trans
    (Metric.dist_le_diam_of_mem hK.isBounded hxK hyK)

/-- Upper-boundedness of the supporting-line distance set defining `widthAlong K g`. -/
lemma widthAlong_bddAbove {K : Set ℍ} (hK : IsCompact K) (g : PSL(2, ℝ))
    (hg : UpperHalfPlane.IsSupportingLine g K) :
    BddAbove { d : ℝ | ∃ g' : PSL(2, ℝ),
      UpperHalfPlane.IsSupportingLine g' K ∧ d = UpperHalfPlane.lineDist g g' } := by
  refine ⟨Metric.diam K, ?_⟩
  rintro d ⟨g', hg', rfl⟩
  exact lineDist_le_diam_of_supporting hK hg hg'

/-- Nonnegativity of `widthAlong K g`. -/
lemma widthAlong_nonneg {K : Set ℍ} (g : PSL(2, ℝ)) :
    0 ≤ UpperHalfPlane.widthAlong K g := by
  rw [UpperHalfPlane.widthAlong_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨g', _, rfl⟩
  exact UpperHalfPlane.lineDist_nonneg g g'

/-- `minimalWidth K` is at most `widthAlong K g` for every supporting line `g` of `K`. -/
lemma minimalWidth_le_widthAlong {K : Set ℍ} (g : PSL(2, ℝ))
    (hg : UpperHalfPlane.IsSupportingLine g K) :
    UpperHalfPlane.minimalWidth K ≤ UpperHalfPlane.widthAlong K g := by
  rw [UpperHalfPlane.minimalWidth_def]
  refine csInf_le ⟨0, ?_⟩ ⟨g, hg, rfl⟩
  rintro _ ⟨g', _, rfl⟩
  exact widthAlong_nonneg g'

/-- Lower bound criterion for `minimalWidth P.carrier` via a lower bound on `widthAlong` along
every supporting line `g`. -/
lemma le_minimalWidth_of_forall {n : ℕ} [NeZero n] (P : CompactConvexPolygon n) {w : ℝ}
    (h : ∀ g : PSL(2, ℝ), UpperHalfPlane.IsSupportingLine g P.carrier →
      w ≤ UpperHalfPlane.widthAlong P.carrier g) :
    w ≤ UpperHalfPlane.minimalWidth P.carrier := by
  rw [UpperHalfPlane.minimalWidth_def]
  refine le_csInf ⟨UpperHalfPlane.widthAlong P.carrier
      (geodesicBetween (P.vertex 0) (P.vertex 1)),
    ⟨geodesicBetween (P.vertex 0) (P.vertex 1), by simpa using side_isSupportingLine P 0, rfl⟩⟩ ?_
  rintro _ ⟨g, hg, rfl⟩
  exact h g hg

end Papers.arxiv_2403_11360
