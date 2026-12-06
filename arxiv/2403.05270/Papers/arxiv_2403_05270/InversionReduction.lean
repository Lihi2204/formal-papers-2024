module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rom Pinchasi, "A Note on Lenses in
   Arrangements of Pairwise Intersecting Circles in the Plane", arXiv:2403.05270,
   https://arxiv.org/abs/2403.05270, DOI: https://doi.org/10.37236/12054. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05270.NestedReduction

import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# Generic Inversion Reduction and Coaxial-Pencil Collinearity

Formalizes the second without-loss-of-generality reduction in Section 1 of Rom Pinchasi,
*"A note on lenses in arrangements of pairwise intersecting circles in the plane"*
(`arXiv:2403.05270`, lines 238–255, Figure `\ref{fig:pencil}`):

Applying a unit circle inversion `EuclideanGeometry.inversion O 1` centered at a generic point `O`
outside all closed discs of `F` and avoiding finitely many lines through pairs of centers and
radical circles of non-collinear triples preserves `IsPairwiseIntersecting`, `NoNestedDiscs`,
`AreExternallyTouching`, `IsLensIn`, `lensCount`, and `circleGraph`, while ensuring that three
inverted centers are collinear only if the circles form a hyperbolic coaxial pencil through two
distinct common points—in which case no extreme pair can be adjacent in `circleGraph`. Hence any
vertex collinear with an edge of `circleGraph` lies strictly between its endpoints (`Sbtw`).

## Main declarations

* `Papers.arxiv_2403_05270.invertCircle`
* `Papers.arxiv_2403_05270.exists_inversion_collinear_sbtw`

## Source correspondence

* `lenses_int_circles.tex` (Section 1, lines 238–255,
  Figure `\ref{fig:pencil}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_05270

open EuclideanGeometry Set
open scoped EuclideanGeometry

/-- The image of a circle `C` under unit inversion centered at `O`. When `O ∉ closedBall C`,
this is a positive-radius circle whose closed disc and boundary are the exact images under
`EuclideanGeometry.inversion O 1` of the closed disc and boundary of `C`. -/
noncomputable def invertCircle (O : Plane) (C : Circle) : Circle where
  center := (1 / (dist C.center O ^ 2 - C.radius ^ 2)) • (C.center -ᵥ O) +ᵥ O
  radius := C.radius / (dist C.center O ^ 2 - C.radius ^ 2)

private lemma invertCircle_power_pos {O : Plane} {C : Circle}
    (hr : 0 ≤ C.radius) (hO : O ∉ Metric.closedBall C.center C.radius) :
    0 < dist C.center O ^ 2 - C.radius ^ 2 := by
  have hgt : C.radius < dist C.center O := by
    rw [Metric.mem_closedBall, dist_comm, not_le] at hO; exact hO
  nlinarith

/-- Fundamental metric identity for unit inversion `I = EuclideanGeometry.inversion O 1`. -/
private lemma norm_sub_invertCircle_sq {O : Plane} {C : Circle}
    (hr : 0 ≤ C.radius) (hO : O ∉ Metric.closedBall C.center C.radius) {x : Plane} (hxO : x ≠ O) :
    ‖EuclideanGeometry.inversion O 1 x -ᵥ (invertCircle O C).center‖ ^ 2 -
        (invertCircle O C).radius ^ 2 =
      (‖x -ᵥ C.center‖ ^ 2 - C.radius ^ 2) /
        (‖x -ᵥ O‖ ^ 2 * (dist C.center O ^ 2 - C.radius ^ 2)) := by
  set s : ℝ := dist C.center O ^ 2 - C.radius ^ 2
  have hs : 0 < s := invertCircle_power_pos hr hO
  have hs_ne : s ≠ 0 := ne_of_gt hs
  set u : Plane := x -ᵥ O
  set a : Plane := C.center -ᵥ O
  have hu_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hxO)
  have ha_sq : ‖a‖ ^ 2 = s + C.radius ^ 2 := by
    have ha' : ‖a‖ ^ 2 = dist C.center O ^ 2 := by
      rw [dist_eq_norm_vsub]
    dsimp [s]; rw [ha']; ring
  have hdiff : EuclideanGeometry.inversion O 1 x -ᵥ (invertCircle O C).center =
      (1 / ‖u‖ ^ 2) • u - (1 / s) • a := by
    simp only [EuclideanGeometry.inversion, invertCircle, one_div, inv_pow,
      dist_eq_norm_vsub, vadd_vsub_vadd_cancel_right, u, a, s]
  have hxu : x -ᵥ C.center = u - a := by simp only [u, a, vsub_sub_vsub_cancel_right]
  have hxu_sq : ‖u - a‖ ^ 2 = ‖u‖ ^ 2 - 2 * @inner ℝ Plane _ u a + ‖a‖ ^ 2 :=
    norm_sub_sq_real u a
  rw [hdiff, hxu, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  change (1 / ‖u‖ ^ 2) ^ 2 * ‖u‖ ^ 2 - 2 * ((1 / ‖u‖ ^ 2) * ((1 / s) * @inner ℝ Plane _ u a)) +
        (1 / s) ^ 2 * ‖a‖ ^ 2 - (C.radius / s) ^ 2 =
      (‖u - a‖ ^ 2 - C.radius ^ 2) / (‖u‖ ^ 2 * s)
  rw [ha_sq] at hxu_sq ⊢
  field_simp [hu_ne, hs_ne]
  rw [hxu_sq]; ring

private lemma inversion_mem_invertCircle_iff {O : Plane} {C : Circle}
    (hO : O ∉ Metric.closedBall C.center C.radius) (hr : 0 < C.radius)
    {x : Plane} (hxO : x ≠ O) :
    EuclideanGeometry.inversion O 1 x ∈ (invertCircle O C : Set Plane) ↔
      x ∈ (C : Set Plane) := by
  have hs : 0 < dist C.center O ^ 2 - C.radius ^ 2 := invertCircle_power_pos (le_of_lt hr) hO
  have hr' : 0 < (invertCircle O C).radius := div_pos hr hs
  have hu_pos : 0 < ‖x -ᵥ O‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (vsub_ne_zero.mpr hxO))
  have hid := norm_sub_invertCircle_sq (le_of_lt hr) hO hxO
  change dist (EuclideanGeometry.inversion O 1 x) (invertCircle O C).center =
      (invertCircle O C).radius ↔ dist x C.center = C.radius
  rw [dist_eq_norm_vsub, dist_eq_norm_vsub]
  constructor
  · intro h
    have h0 : ‖EuclideanGeometry.inversion O 1 x -ᵥ (invertCircle O C).center‖ ^ 2 -
        (invertCircle O C).radius ^ 2 = 0 := by rw [h, sub_self]
    rw [hid, div_eq_zero_iff] at h0
    have hnum : ‖x -ᵥ C.center‖ ^ 2 - C.radius ^ 2 = 0 :=
      h0.resolve_right (ne_of_gt (mul_pos hu_pos hs))
    nlinarith [norm_nonneg (x -ᵥ C.center)]
  · intro h
    have hnum : ‖x -ᵥ C.center‖ ^ 2 - C.radius ^ 2 = 0 := by rw [h, sub_self]
    rw [hnum, zero_div] at hid
    nlinarith [norm_nonneg (EuclideanGeometry.inversion O 1 x -ᵥ (invertCircle O C).center)]

private lemma inversion_mem_closedBall_invertCircle_iff {O : Plane} {C : Circle}
    (hO : O ∉ Metric.closedBall C.center C.radius) (hr : 0 < C.radius)
    {x : Plane} (hxO : x ≠ O) :
    EuclideanGeometry.inversion O 1 x ∈
        Metric.closedBall (invertCircle O C).center (invertCircle O C).radius ↔
      x ∈ Metric.closedBall C.center C.radius := by
  have hs : 0 < dist C.center O ^ 2 - C.radius ^ 2 := invertCircle_power_pos (le_of_lt hr) hO
  have hr' : 0 < (invertCircle O C).radius := div_pos hr hs
  have hu_pos : 0 < ‖x -ᵥ O‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (vsub_ne_zero.mpr hxO))
  have hid := norm_sub_invertCircle_sq (le_of_lt hr) hO hxO
  simp only [Metric.mem_closedBall, dist_eq_norm_vsub]
  constructor
  · intro h
    have hle : ‖EuclideanGeometry.inversion O 1 x -ᵥ (invertCircle O C).center‖ ^ 2 -
        (invertCircle O C).radius ^ 2 ≤ 0 := by
      nlinarith [norm_nonneg (EuclideanGeometry.inversion O 1 x -ᵥ (invertCircle O C).center)]
    rw [hid] at hle
    have hnum : ‖x -ᵥ C.center‖ ^ 2 - C.radius ^ 2 ≤ 0 := by
      by_contra! hpos
      exact absurd hle (not_le_of_gt (div_pos hpos (mul_pos hu_pos hs)))
    nlinarith [norm_nonneg (x -ᵥ C.center)]
  · intro h
    have hnum : ‖x -ᵥ C.center‖ ^ 2 - C.radius ^ 2 ≤ 0 := by
      nlinarith [norm_nonneg (x -ᵥ C.center)]
    have hle : ‖EuclideanGeometry.inversion O 1 x -ᵥ (invertCircle O C).center‖ ^ 2 -
        (invertCircle O C).radius ^ 2 ≤ 0 := by
      rw [hid]; exact div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt (mul_pos hu_pos hs))
    nlinarith [norm_nonneg (EuclideanGeometry.inversion O 1 x -ᵥ (invertCircle O C).center)]

private lemma exists_preimage_closedBall_invertCircle {O : Plane} {C : Circle}
    (hO : O ∉ Metric.closedBall C.center C.radius) (hr : 0 < C.radius)
    {y : Plane}
    (hy : y ∈ Metric.closedBall (invertCircle O C).center (invertCircle O C).radius) :
    ∃ x : Plane, x ≠ O ∧ EuclideanGeometry.inversion O 1 x = y ∧
      x ∈ Metric.closedBall C.center C.radius := by
  have hyO : y ≠ O := by
    intro hy_eq
    rw [hy_eq] at hy
    simp only [Metric.mem_closedBall] at hy
    set s : ℝ := dist C.center O ^ 2 - C.radius ^ 2
    have hs : 0 < s := invertCircle_power_pos (le_of_lt hr) hO
    have hgt : C.radius < dist C.center O := by
      rw [Metric.mem_closedBall, dist_comm, not_le] at hO; exact hO
    have hdistO : dist O (invertCircle O C).center = dist C.center O / s := by
      have hcen : (invertCircle O C).center -ᵥ O = (1 / s) • (C.center -ᵥ O) := by
        change ((1 / s) • (C.center -ᵥ O) +ᵥ O) -ᵥ O = _
        exact vadd_vsub _ _
      rw [dist_comm, dist_eq_norm_vsub, hcen, norm_smul,
        Real.norm_of_nonneg (one_div_nonneg.mpr (le_of_lt hs)),
        ← dist_eq_norm_vsub, one_div_mul_eq_div]
    have hr' : (invertCircle O C).radius = C.radius / s := rfl
    rw [hdistO, hr'] at hy
    have hdiv : C.radius / s < dist C.center O / s := div_lt_div_of_pos_right hgt hs
    linarith
  refine ⟨EuclideanGeometry.inversion O 1 y, ?_,
    EuclideanGeometry.inversion_inversion O one_ne_zero y, ?_⟩
  · intro h
    exact hyO ((EuclideanGeometry.inversion_eq_center one_ne_zero).mp h)
  · rw [← inversion_mem_closedBall_invertCircle_iff hO hr
      (fun h ↦ hyO ((EuclideanGeometry.inversion_eq_center one_ne_zero).mp h)),
      EuclideanGeometry.inversion_inversion O one_ne_zero y]
    exact hy

private lemma invertCircle_injOn {F : Finset Circle} {O : Plane}
    (hF : IsPairwiseIntersecting F)
    (hO : ∀ C ∈ F, O ∉ Metric.closedBall C.center C.radius) :
    Set.InjOn (invertCircle O) (F : Set Circle) := by
  obtain ⟨hFrad, hFinter⟩ := isPairwiseIntersecting_iff.mp hF
  intro C₁ h1 C₂ h2 heq
  obtain ⟨x, hx1, hx2⟩ := hFinter C₁ h1 C₂ h2
  have hxO : x ≠ O := by
    rintro rfl; exact hO C₁ h1 (Metric.sphere_subset_closedBall hx1)
  have hy1 : EuclideanGeometry.inversion O 1 x ∈ (invertCircle O C₁ : Set Plane) :=
    (inversion_mem_invertCircle_iff (hO C₁ h1) (hFrad C₁ h1) hxO).mpr hx1
  rw [heq] at hy1
  have hc_eq : C₁.center = C₂.center := by
    have hc' : (invertCircle O C₁).center = (invertCircle O C₂).center := congrArg Sphere.center heq
    have hr' : (invertCircle O C₁).radius = (invertCircle O C₂).radius := congrArg Sphere.radius heq
    dsimp [invertCircle] at hc' hr'
    have hs1 : 0 < dist C₁.center O ^ 2 - C₁.radius ^ 2 :=
      invertCircle_power_pos (le_of_lt (hFrad C₁ h1)) (hO C₁ h1)
    have hs2 : 0 < dist C₂.center O ^ 2 - C₂.radius ^ 2 :=
      invertCircle_power_pos (le_of_lt (hFrad C₂ h2)) (hO C₂ h2)
    set s₁ := dist C₁.center O ^ 2 - C₁.radius ^ 2
    set s₂ := dist C₂.center O ^ 2 - C₂.radius ^ 2
    have hvec : (1 / s₁) • (C₁.center -ᵥ O) = (1 / s₂) • (C₂.center -ᵥ O) := by
      change (1 / s₁) • (C₁.center -ᵥ O) +ᵥ O = (1 / s₂) • (C₂.center -ᵥ O) +ᵥ O at hc'
      rw [vadd_eq_add, vadd_eq_add] at hc'
      exact add_right_cancel hc'
    have hnorm := congrArg norm hvec
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (le_of_lt hs1)),
      Real.norm_of_nonneg (one_div_nonneg.mpr (le_of_lt hs2)), ← dist_eq_norm_vsub,
      ← dist_eq_norm_vsub] at hnorm
    have h1_eq : (dist C₁.center O ^ 2 - C₁.radius ^ 2) / s₁ ^ 2 =
        (dist C₂.center O ^ 2 - C₂.radius ^ 2) / s₂ ^ 2 := by
      have hn2 : (1 / s₁ * dist C₁.center O) ^ 2 = (1 / s₂ * dist C₂.center O) ^ 2 :=
        congrArg (· ^ 2) hnorm
      have hr2 : (C₁.radius / s₁) ^ 2 = (C₂.radius / s₂) ^ 2 := congrArg (· ^ 2) hr'
      calc (dist C₁.center O ^ 2 - C₁.radius ^ 2) / s₁ ^ 2
          = (1 / s₁ * dist C₁.center O) ^ 2 - (C₁.radius / s₁) ^ 2 := by
              have := ne_of_gt hs1; field_simp
        _ = (1 / s₂ * dist C₂.center O) ^ 2 - (C₂.radius / s₂) ^ 2 := by rw [hn2, hr2]
        _ = (dist C₂.center O ^ 2 - C₂.radius ^ 2) / s₂ ^ 2 := by
              have := ne_of_gt hs2; field_simp
    have hs_eq : s₁ = s₂ := by
      have : s₁ / s₁ ^ 2 = s₂ / s₂ ^ 2 := h1_eq
      rw [sq, div_mul_cancel_left₀ (ne_of_gt hs1), sq, div_mul_cancel_left₀ (ne_of_gt hs2)] at this
      exact inv_injective this
    rw [hs_eq] at hvec
    have hsub_eq : C₁.center -ᵥ O = C₂.center -ᵥ O :=
      smul_right_injective Plane (one_div_ne_zero (ne_of_gt hs2)) hvec
    calc C₁.center = (C₁.center -ᵥ O) +ᵥ O := (vsub_vadd _ _).symm
      _ = (C₂.center -ᵥ O) +ᵥ O := by rw [hsub_eq]
      _ = C₂.center := vsub_vadd _ _
  exact center_injective_of_isPairwiseIntersecting hF h1 h2 hc_eq

private lemma invertCircle_isPairwiseIntersecting [DecidableEq Circle]
    {F : Finset Circle} {O : Plane}
    (hF : IsPairwiseIntersecting F)
    (hO : ∀ C ∈ F, O ∉ Metric.closedBall C.center C.radius) :
    IsPairwiseIntersecting (F.image (invertCircle O)) := by
  obtain ⟨hFrad, hFinter⟩ := isPairwiseIntersecting_iff.mp hF
  refine isPairwiseIntersecting_iff.mpr ⟨?_, ?_⟩
  · intro C' hC'
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hC'
    exact div_pos (hFrad C hC) (invertCircle_power_pos (le_of_lt (hFrad C hC)) (hO C hC))
  · intro C₁' h1' C₂' h2'
    obtain ⟨C₁, h1, rfl⟩ := Finset.mem_image.mp h1'
    obtain ⟨C₂, h2, rfl⟩ := Finset.mem_image.mp h2'
    obtain ⟨x, hx1, hx2⟩ := hFinter C₁ h1 C₂ h2
    have hxO : x ≠ O := by
      rintro rfl; exact hO C₁ h1 (Metric.sphere_subset_closedBall hx1)
    exact ⟨EuclideanGeometry.inversion O 1 x,
      (inversion_mem_invertCircle_iff (hO C₁ h1) (hFrad C₁ h1) hxO).mpr hx1,
      (inversion_mem_invertCircle_iff (hO C₂ h2) (hFrad C₂ h2) hxO).mpr hx2⟩

private lemma invertCircle_noNestedDiscs [DecidableEq Circle]
    {F : Finset Circle} {O : Plane}
    (hF : IsPairwiseIntersecting F) (hnest : NoNestedDiscs F)
    (hO : ∀ C ∈ F, O ∉ Metric.closedBall C.center C.radius) :
    NoNestedDiscs (F.image (invertCircle O)) := by
  obtain ⟨hFrad, _⟩ := isPairwiseIntersecting_iff.mp hF
  rw [noNestedDiscs_iff]
  intro C₁' h1' C₂' h2' hne' hsub'
  obtain ⟨C₁, h1, rfl⟩ := Finset.mem_image.mp h1'
  obtain ⟨C₂, h2, rfl⟩ := Finset.mem_image.mp h2'
  have hne : C₁ ≠ C₂ := fun h ↦ hne' (congrArg _ h)
  apply noNestedDiscs_iff.mp hnest C₁ h1 C₂ h2 hne
  intro x hx2
  have hxO : x ≠ O := by rintro rfl; exact hO C₂ h2 hx2
  rw [← inversion_mem_closedBall_invertCircle_iff (hO C₁ h1) (hFrad C₁ h1) hxO]
  exact hsub' ((inversion_mem_closedBall_invertCircle_iff (hO C₂ h2) (hFrad C₂ h2) hxO).mpr hx2)

private lemma invertCircle_areExternallyTouching_iff
    {F : Finset Circle} {O : Plane}
    (hF : IsPairwiseIntersecting F) (hnest : NoNestedDiscs F)
    (hO : ∀ C ∈ F, O ∉ Metric.closedBall C.center C.radius)
    {C₁ C₂ : Circle} (h1 : C₁ ∈ F) (h2 : C₂ ∈ F) :
    AreExternallyTouching (invertCircle O C₁) (invertCircle O C₂) ↔
      AreExternallyTouching C₁ C₂ := by
  classical
  obtain ⟨hFrad, _⟩ := isPairwiseIntersecting_iff.mp hF
  have hpi' := invertCircle_isPairwiseIntersecting hF hO
  have hnest' := invertCircle_noNestedDiscs hF hnest hO
  have h1' : invertCircle O C₁ ∈ F.image (invertCircle O) := Finset.mem_image_of_mem _ h1
  have h2' : invertCircle O C₂ ∈ F.image (invertCircle O) := Finset.mem_image_of_mem _ h2
  have hinj := invertCircle_injOn hF hO
  constructor
  · intro hext'
    have hne' : invertCircle O C₁ ≠ invertCircle O C₂ := hext'.ne
    have hne : C₁ ≠ C₂ := fun h ↦ hne' (congrArg _ h)
    rcases hnest.externallyTouching_or_crossing hF h1 h2 hne with hext | hcross
    · exact hext
    · exfalso
      obtain ⟨x, hx1, hx2⟩ := hcross.ball_inter_nonempty
      have hx_cl1 : x ∈ Metric.closedBall C₁.center C₁.radius := Metric.ball_subset_closedBall hx1
      have hx_cl2 : x ∈ Metric.closedBall C₂.center C₂.radius := Metric.ball_subset_closedBall hx2
      have hxO : x ≠ O := by rintro rfl; exact hO C₁ h1 hx_cl1
      have hx1_not : x ∉ (C₁ : Set Plane) := by
        intro hmem; have := Metric.mem_sphere.mp hmem; have := Metric.mem_ball.mp hx1; linarith
      set y := EuclideanGeometry.inversion O 1 x
      have hy_cl1 : y ∈ Metric.closedBall (invertCircle O C₁).center (invertCircle O C₁).radius :=
        (inversion_mem_closedBall_invertCircle_iff (hO C₁ h1) (hFrad C₁ h1) hxO).mpr hx_cl1
      have hy_cl2 : y ∈ Metric.closedBall (invertCircle O C₂).center (invertCircle O C₂).radius :=
        (inversion_mem_closedBall_invertCircle_iff (hO C₂ h2) (hFrad C₂ h2) hxO).mpr hx_cl2
      have hy_eq : y = hext'.touchingPoint := by
        have hmem : y ∈ ({hext'.touchingPoint} : Set Plane) := by
          rw [← hext'.closedBall_inter_eq_singleton]; exact ⟨hy_cl1, hy_cl2⟩
        exact Set.mem_singleton_iff.mp hmem
      have hy_sph1 : y ∈ (invertCircle O C₁ : Set Plane) := by
        rw [hy_eq]; exact hext'.touchingPoint_mem_left
      exact hx1_not ((inversion_mem_invertCircle_iff (hO C₁ h1) (hFrad C₁ h1) hxO).mp hy_sph1)
  · intro hext
    have hne : C₁ ≠ C₂ := hext.ne
    have hne' : invertCircle O C₁ ≠ invertCircle O C₂ := fun h ↦ hne (hinj h1 h2 h)
    rcases hnest'.externallyTouching_or_crossing hpi' h1' h2' hne' with hext' | hcross'
    · exact hext'
    · exfalso
      obtain ⟨y, hy1, hy2⟩ := hcross'.ball_inter_nonempty
      obtain ⟨x, hxO, rfl, hx_cl1⟩ :=
        exists_preimage_closedBall_invertCircle (hO C₁ h1) (hFrad C₁ h1)
          (Metric.ball_subset_closedBall hy1)
      have hx_cl2 : x ∈ Metric.closedBall C₂.center C₂.radius :=
        (inversion_mem_closedBall_invertCircle_iff (hO C₂ h2) (hFrad C₂ h2) hxO).mp
          (Metric.ball_subset_closedBall hy2)
      have hx_eq : x = hext.touchingPoint := by
        have hmem : x ∈ ({hext.touchingPoint} : Set Plane) := by
          rw [← hext.closedBall_inter_eq_singleton]; exact ⟨hx_cl1, hx_cl2⟩
        exact Set.mem_singleton_iff.mp hmem
      have hx_sph1 : x ∈ (C₁ : Set Plane) := by
        rw [hx_eq]; exact hext.touchingPoint_mem_left
      have hy_sph1 : EuclideanGeometry.inversion O 1 x ∈ (invertCircle O C₁ : Set Plane) :=
        (inversion_mem_invertCircle_iff (hO C₁ h1) (hFrad C₁ h1) hxO).mpr hx_sph1
      have := Metric.mem_sphere.mp hy_sph1; have := Metric.mem_ball.mp hy1; linarith

private lemma invertCircle_isLensIn_iff [DecidableEq Circle]
    {F : Finset Circle} {O : Plane}
    (hF : IsPairwiseIntersecting F) (hnest : NoNestedDiscs F)
    (hO : ∀ C ∈ F, O ∉ Metric.closedBall C.center C.radius)
    {C₁ C₂ : Circle} (h1 : C₁ ∈ F) (h2 : C₂ ∈ F) :
    IsLensIn (F.image (invertCircle O)) (invertCircle O C₁) (invertCircle O C₂) ↔
      IsLensIn F C₁ C₂ := by
  obtain ⟨hFrad, _⟩ := isPairwiseIntersecting_iff.mp hF
  have hpi' := invertCircle_isPairwiseIntersecting hF hO
  have hnest' := invertCircle_noNestedDiscs hF hnest hO
  have h1' : invertCircle O C₁ ∈ F.image (invertCircle O) := Finset.mem_image_of_mem _ h1
  have h2' : invertCircle O C₂ ∈ F.image (invertCircle O) := Finset.mem_image_of_mem _ h2
  have hinj := invertCircle_injOn hF hO
  constructor
  · intro hlens'
    have hne' : invertCircle O C₁ ≠ invertCircle O C₂ := hlens'.ne
    have hne : C₁ ≠ C₂ := fun h ↦ hne' (congrArg _ h)
    have hcross : AreCrossingCircles C₁ C₂ :=
      (hnest.externallyTouching_or_crossing hF h1 h2 hne).resolve_left fun hext ↦ by
        have hc := (isLensIn_iff.mp hlens').2.2.1
        have he' := (invertCircle_areExternallyTouching_iff hF hnest hO h1 h2).mpr hext
        linarith [(areCrossingCircles_iff.mp hc).2.2.2, (areExternallyTouching_iff.mp he').2.2]
    obtain ⟨_, _, _, hlens'_avoid⟩ := isLensIn_iff.mp hlens'
    refine isLensIn_iff.mpr ⟨h1, h2, hcross, fun C₃ h3 hne31 hne32 x ⟨hx1, hx2⟩ hx3 ↦ ?_⟩
    have hxO : x ≠ O := by rintro rfl; exact hO C₁ h1 hx1
    have h3' : invertCircle O C₃ ∈ F.image (invertCircle O) := Finset.mem_image_of_mem _ h3
    have hne31' : invertCircle O C₃ ≠ invertCircle O C₁ := fun h ↦ hne31 (hinj h3 h1 h)
    have hne32' : invertCircle O C₃ ≠ invertCircle O C₂ := fun h ↦ hne32 (hinj h3 h2 h)
    have hy_mem := hlens'_avoid (invertCircle O C₃) h3' hne31' hne32'
      (EuclideanGeometry.inversion O 1 x)
      ⟨(inversion_mem_closedBall_invertCircle_iff (hO C₁ h1) (hFrad C₁ h1) hxO).mpr hx1,
       (inversion_mem_closedBall_invertCircle_iff (hO C₂ h2) (hFrad C₂ h2) hxO).mpr hx2⟩
      ((inversion_mem_invertCircle_iff (hO C₃ h3) (hFrad C₃ h3) hxO).mpr hx3)
    exact ⟨(inversion_mem_invertCircle_iff (hO C₁ h1) (hFrad C₁ h1) hxO).mp hy_mem.1,
      (inversion_mem_invertCircle_iff (hO C₂ h2) (hFrad C₂ h2) hxO).mp hy_mem.2⟩
  · intro hlens
    have hne : C₁ ≠ C₂ := hlens.ne
    have hne' : invertCircle O C₁ ≠ invertCircle O C₂ := fun h ↦ hne (hinj h1 h2 h)
    have hcross' : AreCrossingCircles (invertCircle O C₁) (invertCircle O C₂) :=
      (hnest'.externallyTouching_or_crossing hpi' h1' h2' hne').resolve_left fun hext' ↦ by
        have hc := (isLensIn_iff.mp hlens).2.2.1
        have he := (invertCircle_areExternallyTouching_iff hF hnest hO h1 h2).mp hext'
        linarith [(areCrossingCircles_iff.mp hc).2.2.2, (areExternallyTouching_iff.mp he).2.2]
    obtain ⟨_, _, _, hlens_avoid⟩ := isLensIn_iff.mp hlens
    refine isLensIn_iff.mpr ⟨h1', h2', hcross', fun C₃' h3' hne31' hne32' y ⟨hy1, hy2⟩ hy3 ↦ ?_⟩
    obtain ⟨C₃, h3, rfl⟩ := Finset.mem_image.mp h3'
    have hne31 : C₃ ≠ C₁ := fun h ↦ hne31' (congrArg _ h)
    have hne32 : C₃ ≠ C₂ := fun h ↦ hne32' (congrArg _ h)
    obtain ⟨x, hxO, rfl, hx1⟩ :=
      exists_preimage_closedBall_invertCircle (hO C₁ h1) (hFrad C₁ h1) hy1
    have hx2 : x ∈ Metric.closedBall C₂.center C₂.radius :=
      (inversion_mem_closedBall_invertCircle_iff (hO C₂ h2) (hFrad C₂ h2) hxO).mp hy2
    have hx3 : x ∈ (C₃ : Set Plane) :=
      (inversion_mem_invertCircle_iff (hO C₃ h3) (hFrad C₃ h3) hxO).mp hy3
    have hx_mem := hlens_avoid C₃ h3 hne31 hne32 x ⟨hx1, hx2⟩ hx3
    exact ⟨(inversion_mem_invertCircle_iff (hO C₁ h1) (hFrad C₁ h1) hxO).mpr hx_mem.1,
      (inversion_mem_invertCircle_iff (hO C₂ h2) (hFrad C₂ h2) hxO).mpr hx_mem.2⟩

private lemma invertCircle_lensCount_eq [DecidableEq Circle]
    {F : Finset Circle} {O : Plane}
    (hF : IsPairwiseIntersecting F) (hnest : NoNestedDiscs F)
    (hO : ∀ C ∈ F, O ∉ Metric.closedBall C.center C.radius) :
    lensCount (F.image (invertCircle O)) = lensCount F := by
  rw [lensCount_def, lensCount_def]
  let φ : Sym2 Circle → Sym2 Circle := Sym2.map (invertCircle O)
  have himg : (lensPairs F).image φ = lensPairs (F.image (invertCircle O)) := by
    ext e
    induction e using Sym2.ind with | _ C₁' C₂' =>
    simp only [Finset.mem_image, mem_lensPairs_iff]
    constructor
    · rintro ⟨e₀, he₀, heq⟩
      induction e₀ using Sym2.ind with | _ C₁ C₂ =>
      have hlens : IsLensIn F C₁ C₂ := (mem_lensPairs_iff).mp he₀
      obtain ⟨h1_mem, h2_mem, _⟩ := isLensIn_iff.mp hlens
      have hlens' := (invertCircle_isLensIn_iff hF hnest hO h1_mem h2_mem).mpr hlens
      change s(invertCircle O C₁, invertCircle O C₂) = s(C₁', C₂') at heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hlens'
      · exact hlens'.symm
    · intro hlens'
      obtain ⟨h1'_mem, h2'_mem, _⟩ := isLensIn_iff.mp hlens'
      obtain ⟨C₁, h1, hC₁⟩ := Finset.mem_image.mp h1'_mem
      obtain ⟨C₂, h2, hC₂⟩ := Finset.mem_image.mp h2'_mem
      subst hC₁; subst hC₂
      exact ⟨s(C₁, C₂), (mem_lensPairs_iff).mpr
        ((invertCircle_isLensIn_iff hF hnest hO h1 h2).mp hlens'), rfl⟩
  rw [← himg]
  refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq ↦ ?_
  induction e₁ using Sym2.ind with | _ A₁ B₁ =>
  induction e₂ using Sym2.ind with | _ A₂ B₂ =>
  have h1 := (mem_lensPairs_iff).mp he₁
  have h2 := (mem_lensPairs_iff).mp he₂
  obtain ⟨hA1, hB1, _⟩ := isLensIn_iff.mp h1
  obtain ⟨hA2, hB2, _⟩ := isLensIn_iff.mp h2
  have hinj := invertCircle_injOn hF hO
  change s(invertCircle O A₁, invertCircle O B₁) = s(invertCircle O A₂, invertCircle O B₂) at heq
  rcases Sym2.eq_iff.mp heq with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · rw [hinj hA1 hA2 hA, hinj hB1 hB2 hB]
  · rw [hinj hA1 hB2 hA, hinj hB1 hA2 hB, Sym2.eq_swap]

/-- Determinant helper in `EuclideanSpace ℝ (Fin 2)`. -/
private def det2 (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

private lemma collinear_iff_det2_eq_zero (a b p : Plane) :
    Collinear ℝ ({a, b, p} : Set Plane) ↔ det2 (b -ᵥ a) (p -ᵥ a) = 0 := by
  rw [collinear_iff_of_mem (mem_insert a _)]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨tb, htb⟩ := hv b (mem_insert_of_mem _ (mem_insert _ _))
    obtain ⟨tp, htp⟩ := hv p (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)))
    have hb : b -ᵥ a = tb • v := by rw [htb, vadd_vsub]
    have hp : p -ᵥ a = tp • v := by rw [htp, vadd_vsub]
    rw [hb, hp]
    simp only [det2, PiLp.smul_apply, smul_eq_mul]
    ring
  · intro hdet
    by_cases hab : b = a
    · refine ⟨p -ᵥ a, ?_⟩
      intro x hx
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · subst hab; exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    · refine ⟨b -ᵥ a, ?_⟩
      intro x hx
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with hx | hx | hx
      · rw [hx]; exact ⟨0, by simp⟩
      · rw [hx]; exact ⟨1, by simp⟩
      · rw [hx]
        set u := b -ᵥ a
        set w := p -ᵥ a
        have hu_ne : u ≠ 0 := vsub_ne_zero.mpr hab
        have hcoord : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
          by_contra h
          push Not at h
          apply hu_ne
          ext i; fin_cases i
          · exact h.1
          · exact h.2
        have hdet' : (b 0 - a 0) * (p 1 - a 1) = (b 1 - a 1) * (p 0 - a 0) := by
          dsimp [det2, u, w] at hdet
          change (b 0 - a 0) * (p 1 - a 1) - (b 1 - a 1) * (p 0 - a 0) = 0 at hdet
          linarith
        rcases hcoord with hu0 | hu1
        · have hu0' : b 0 - a 0 ≠ 0 := hu0
          refine ⟨(p 0 - a 0) / (b 0 - a 0), ?_⟩
          ext i
          simp only [u, vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply,
            PiLp.smul_apply, smul_eq_mul]
          fin_cases i
          · change p 0 = (p 0 - a 0) / (b 0 - a 0) * (b 0 - a 0) + a 0
            rw [div_mul_cancel₀ _ hu0']; ring
          · change p 1 = (p 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) + a 1
            field_simp [hu0']; linarith
        · have hu1' : b 1 - a 1 ≠ 0 := hu1
          refine ⟨(p 1 - a 1) / (b 1 - a 1), ?_⟩
          ext i
          simp only [u, vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply,
            PiLp.smul_apply, smul_eq_mul]
          fin_cases i
          · change p 0 = (p 1 - a 1) / (b 1 - a 1) * (b 0 - a 0) + a 0
            field_simp [hu1']; linarith
          · change p 1 = (p 1 - a 1) / (b 1 - a 1) * (b 1 - a 1) + a 1
            rw [div_mul_cancel₀ _ hu1']; ring

private lemma exists_sphere_mem_ball_of_ball_inter_nonempty {F : Finset Circle}
    (hF : IsPairwiseIntersecting F) (hnest : NoNestedDiscs F)
    {A B : Circle} (hA : A ∈ F) (hB : B ∈ F) (hAB : A ≠ B)
    (hball : (Metric.ball A.center A.radius ∩ Metric.ball B.center B.radius).Nonempty) :
    ∃ x ∈ (B : Set Plane), x ∈ Metric.ball A.center A.radius := by
  obtain ⟨hFrad, _⟩ := isPairwiseIntersecting_iff.mp hF
  obtain ⟨w_ab, hwA, hwB⟩ := hball
  have hrA : 0 < A.radius := hFrad A hA
  have hrB : 0 < B.radius := hFrad B hB
  have hz_out : ∃ z ∈ (A : Set Plane), z ∉ Metric.closedBall B.center B.radius := by
    by_cases hcc : B.center = A.center
    · refine ⟨!₂[A.radius, 0] +ᵥ A.center, ?_,
        fun hzB ↦ noNestedDiscs_iff.mp hnest B hB A hA hAB.symm fun q hq ↦ ?_⟩
      · change dist (!₂[A.radius, 0] +ᵥ A.center) A.center = A.radius
        rw [dist_vadd_left, PiLp.norm_eq_of_L2]
        simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        exact Real.sqrt_sq (le_of_lt hrA)
      · have hdz : dist (!₂[A.radius, 0] +ᵥ A.center) A.center = A.radius := by
          rw [dist_vadd_left, PiLp.norm_eq_of_L2]
          simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
          exact Real.sqrt_sq (le_of_lt hrA)
        rw [Metric.mem_closedBall] at hq hzB ⊢
        rw [hcc] at hzB ⊢
        linarith
    · set dBA := dist B.center A.center
      have hdBA : 0 < dBA := dist_pos.mpr hcc
      set z : Plane := (A.radius / dBA) • (A.center -ᵥ B.center) +ᵥ A.center
      have hzA : z ∈ (A : Set Plane) := by
        change dist z A.center = A.radius
        rw [dist_vadd_left, norm_smul,
          Real.norm_of_nonneg (div_nonneg (le_of_lt hrA) (le_of_lt hdBA)),
          ← dist_eq_norm_vsub, dist_comm, div_mul_cancel₀ _ (ne_of_gt hdBA)]
      refine ⟨z, hzA, fun hzB ↦ noNestedDiscs_iff.mp hnest B hB A hA hAB.symm fun q hq ↦ ?_⟩
      rw [Metric.mem_closedBall] at hq hzB ⊢
      have hv : z -ᵥ B.center = (1 + A.radius / dBA) • (A.center -ᵥ B.center) := by
        simp only [z, vadd_vsub_assoc, add_smul, one_smul, add_comm]
      have h1_nn : 0 ≤ 1 + A.radius / dBA := by
        have := div_nonneg (le_of_lt hrA) (le_of_lt hdBA); linarith
      rw [dist_eq_norm_vsub, hv, norm_smul, Real.norm_of_nonneg h1_nn,
        ← dist_eq_norm_vsub, dist_comm, add_mul, one_mul,
        div_mul_cancel₀ _ (ne_of_gt hdBA)] at hzB
      calc dist q B.center ≤ dist q A.center + dist A.center B.center := dist_triangle _ _ _
        _ ≤ A.radius + dBA := by rw [dist_comm A.center B.center]; linarith
        _ ≤ B.radius := by linarith
  obtain ⟨z, hzA, hz_notB⟩ := hz_out
  let g : ℝ → ℝ := fun s ↦ dist (AffineMap.lineMap w_ab z s) B.center - B.radius
  have hg0 : g 0 < 0 := by
    dsimp [g]; rw [AffineMap.lineMap_apply_zero]; exact sub_neg.mpr (Metric.mem_ball.mp hwB)
  have hg1 : 0 < g 1 := by
    dsimp [g]; rw [AffineMap.lineMap_apply_one]
    exact sub_pos.mpr (not_le.mp (by simpa [Metric.mem_closedBall] using hz_notB))
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc (zero_le_one (α := ℝ))
    (by dsimp [g]; fun_prop) ⟨le_of_lt hg0, le_of_lt hg1⟩
  have hs_pos : 0 < s := (eq_or_lt_of_le hs_mem.1).resolve_left (fun h ↦ by subst h; linarith)
  have hs_lt1 : s < 1 := (eq_or_lt_of_le hs_mem.2).resolve_left (fun h ↦ by subst h; linarith)
  set m := AffineMap.lineMap w_ab z s
  have hm_ballA : m ∈ Metric.ball A.center A.radius := by
    rw [Metric.mem_ball, dist_eq_norm_vsub] at hwA ⊢
    have hlm : m -ᵥ A.center = (1 - s) • (w_ab -ᵥ A.center) + s • (z -ᵥ A.center) := by
      simp only [m, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hlm]
    calc ‖(1 - s) • (w_ab -ᵥ A.center) + s • (z -ᵥ A.center)‖
        ≤ ‖(1 - s) • (w_ab -ᵥ A.center)‖ + ‖s • (z -ᵥ A.center)‖ := norm_add_le _ _
      _ = (1 - s) * ‖w_ab -ᵥ A.center‖ + s * ‖z -ᵥ A.center‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (le_of_lt hs_lt1)),
            Real.norm_of_nonneg (le_of_lt hs_pos)]
      _ < (1 - s) * A.radius + s * A.radius := by
          have hzn : ‖z -ᵥ A.center‖ = A.radius := by
            rw [← dist_eq_norm_vsub]; exact Metric.mem_sphere.mp hzA
          rw [hzn]; nlinarith [sub_pos.mpr hs_lt1]
      _ = A.radius := by ring
  exact ⟨m, by change dist m B.center = B.radius; dsimp [g] at hs_eq; linarith, hm_ballA⟩

private lemma sphere_mem_of_radical_lin_comb {C₁ C₂ C₃ : Circle} {t : ℝ} {p : Plane}
    (ha2 : C₂.center = (1 - t) • C₁.center + t • C₃.center)
    (hrad : (1 - t) * (‖C₁.center‖ ^ 2 - C₁.radius ^ 2) +
        t * (‖C₃.center‖ ^ 2 - C₃.radius ^ 2) = ‖C₂.center‖ ^ 2 - C₂.radius ^ 2) :
    ‖p -ᵥ C₂.center‖ ^ 2 - C₂.radius ^ 2 =
      (1 - t) * (‖p -ᵥ C₁.center‖ ^ 2 - C₁.radius ^ 2) +
        t * (‖p -ᵥ C₃.center‖ ^ 2 - C₃.radius ^ 2) := by
  have hnorm_id : ∀ c : Plane,
      ‖p -ᵥ c‖ ^ 2 = ‖p‖ ^ 2 - 2 * @inner ℝ Plane _ p c + ‖c‖ ^ 2 := by
    intro c; have hsub : p -ᵥ c = p - c := rfl; rw [hsub, norm_sub_sq_real]
  have hinner : @inner ℝ Plane _ p C₂.center =
      (1 - t) * @inner ℝ Plane _ p C₁.center + t * @inner ℝ Plane _ p C₃.center := by
    rw [ha2, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [hnorm_id C₂.center, hnorm_id C₁.center, hnorm_id C₃.center, hinner]
  linarith

private lemma not_abs_lt_crossing (s t nv : ℝ) (hnv : 0 ≤ nv)
    (h1 : abs (|s| * nv - |s - t| * nv) < |t| * nv)
    (h2 : |t| * nv < |s| * nv + |s - t| * nv) : False := by
  rcases le_total 0 s with hs0 | hs0 <;> rcases le_total 0 (s - t) with hst0 | hst0
  · have heq : abs (|s| - |s - t|) = |t| := by
      rw [abs_of_nonneg hs0, abs_of_nonneg hst0]; ring_nf
    rw [← sub_mul, abs_mul, abs_of_nonneg hnv, heq] at h1
    exact lt_irrefl _ h1
  · have heq : |t| = |s| + |s - t| := by
      rw [abs_of_nonneg hs0, abs_of_nonpos hst0, abs_of_nonneg (by linarith : 0 ≤ t)]; ring
    rw [← add_mul, ← heq] at h2
    exact lt_irrefl _ h2
  · have heq : |t| = |s| + |s - t| := by
      rw [abs_of_nonpos hs0, abs_of_nonneg hst0, abs_of_nonpos (by linarith : t ≤ 0)]; ring
    rw [← add_mul, ← heq] at h2
    exact lt_irrefl _ h2
  · have heq : abs (|s| - |s - t|) = |t| := by
      rw [abs_of_nonpos hs0, abs_of_nonpos hst0]
      have hneg : -s - -(s - t) = -t := by ring
      rw [hneg, abs_neg]
    rw [← sub_mul, abs_mul, abs_of_nonneg hnv, heq] at h1
    exact lt_irrefl _ h1

/-- If three pairwise intersecting circles `C₁, C₂, C₃` with no nested discs have collinear
centers `a₂ = (1 - t) • a₁ + t • a₃` and satisfy the coaxial radical-axis identity, then `C₁`
and `C₃` cannot touch externally. -/
private lemma coaxial_pencil_not_externallyTouching {F : Finset Circle}
    (hF : IsPairwiseIntersecting F) (hnest : NoNestedDiscs F)
    {C₁ C₂ C₃ : Circle} (h1 : C₁ ∈ F) (h2 : C₂ ∈ F) (h3 : C₃ ∈ F)
    (h12 : C₁ ≠ C₂) (h23 : C₂ ≠ C₃) (h13 : C₁ ≠ C₃)
    {t : ℝ} (ha2 : C₂.center -ᵥ C₁.center = t • (C₃.center -ᵥ C₁.center))
    (hrad : (1 - t) * (‖C₁.center‖ ^ 2 - C₁.radius ^ 2) +
        t * (‖C₃.center‖ ^ 2 - C₃.radius ^ 2) =
      ‖C₂.center‖ ^ 2 - C₂.radius ^ 2) :
    ¬ AreExternallyTouching C₁ C₃ := by
  intro hext13
  obtain ⟨hFrad, hFinter⟩ := isPairwiseIntersecting_iff.mp hF
  obtain ⟨p, hp1, hp3⟩ := hFinter C₁ h1 C₃ h3
  have hr₁ : 0 < C₁.radius := hFrad C₁ h1
  have hr₂ : 0 < C₂.radius := hFrad C₂ h2
  have hr₃ : 0 < C₃.radius := hFrad C₃ h3
  have hp1_sq : ‖p -ᵥ C₁.center‖ ^ 2 = C₁.radius ^ 2 := by
    rw [← dist_eq_norm_vsub]; exact congrArg (· ^ 2) (Metric.mem_sphere.mp hp1)
  have hp3_sq : ‖p -ᵥ C₃.center‖ ^ 2 = C₃.radius ^ 2 := by
    rw [← dist_eq_norm_vsub]; exact congrArg (· ^ 2) (Metric.mem_sphere.mp hp3)
  have ha2_vec : C₂.center = (1 - t) • C₁.center + t • C₃.center := by
    ext i
    have hi := congrArg (fun q : Plane ↦ q i) ha2
    simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at hi ⊢
    linarith
  have hp2_sq : ‖p -ᵥ C₂.center‖ ^ 2 = C₂.radius ^ 2 := by
    have hs := sphere_mem_of_radical_lin_comb ha2_vec hrad (p := p)
    rw [hp1_sq, hp3_sq, sub_self, mul_zero] at hs
    linarith
  have hp2 : p ∈ (C₂ : Set Plane) := by
    change dist p C₂.center = C₂.radius
    rw [dist_eq_norm_vsub]; nlinarith [norm_nonneg (p -ᵥ C₂.center)]
  have hsing : (C₁ : Set Plane) ∩ C₃ = {p} := by
    have hp_eq : p = hext13.touchingPoint := by
      rw [← Set.mem_singleton_iff, ← hext13.inter_eq_singleton]; exact ⟨hp1, hp3⟩
    rw [hp_eq]; exact hext13.inter_eq_singleton
  have ht12 : AreExternallyTouching C₁ C₂ ∨ AreInternallyTouching C₁ C₂ := by
    rcases trichotomy_of_inter_nonempty hr₁ hr₂ h12 ⟨p, hp1, hp2⟩ with h | h | hcross
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      obtain ⟨_, _, hlt_abs, hlt_sum⟩ := areCrossingCircles_iff.mp hcross
      set v := C₃.center -ᵥ C₁.center
      have hv_ne : v ≠ 0 := vsub_ne_zero.mpr fun hc ↦
        h13 (center_injective_of_isPairwiseIntersecting hF h1 h3 hc.symm)
      set u := p -ᵥ C₁.center
      set s := @inner ℝ Plane _ u v / ‖v‖ ^ 2
      set q := (2 • (s • v - u)) +ᵥ p
      have hq_vsub : q -ᵥ C₁.center = (2 * s) • v - u := by
        simp only [q, u, vadd_vsub_assoc]
        ext i
        simp only [vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hinner_uv : @inner ℝ Plane _ u v = s * ‖v‖ ^ 2 :=
        (div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne))).symm
      have hinner_vu : @inner ℝ Plane _ v u = s * ‖v‖ ^ 2 := by
        rw [real_inner_comm]; exact hinner_uv
      have hq1 : q ∈ (C₁ : Set Plane) := by
        change dist q C₁.center = C₁.radius
        rw [dist_eq_norm_vsub, hq_vsub]
        have hnsq : ‖(2 * s) • v - u‖ ^ 2 = C₁.radius ^ 2 := by
          rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow,
            sq_abs, hinner_vu, hp1_sq]
          ring
        nlinarith [norm_nonneg ((2 * s) • v - u)]
      have hq3 : q ∈ (C₃ : Set Plane) := by
        change dist q C₃.center = C₃.radius
        have hq3_vsub : q -ᵥ C₃.center = (2 * s - 1) • v - u := by
          have hsub : q -ᵥ C₃.center = (q -ᵥ C₁.center) - v := by
            simp only [v, vsub_sub_vsub_cancel_right]
          rw [hsub, hq_vsub, sub_smul, one_smul]; abel
        rw [dist_eq_norm_vsub, hq3_vsub]
        have hxv_sq : ‖u - v‖ ^ 2 = C₃.radius ^ 2 := by
          have hsub : u - v = p -ᵥ C₃.center := by simp only [u, v, vsub_sub_vsub_cancel_right]
          rw [hsub]; exact hp3_sq
        rw [norm_sub_sq_real, hinner_uv] at hxv_sq
        have hnsq : ‖(2 * s - 1) • v - u‖ ^ 2 = C₃.radius ^ 2 := by
          rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow,
            sq_abs, hinner_vu]
          linarith [hxv_sq, hp1_sq]
        nlinarith [norm_nonneg ((2 * s - 1) • v - u)]
      have hqp : q = p := Set.mem_singleton_iff.mp (hsing ▸ ⟨hq1, hq3⟩)
      have hsu : s • v = u := by
        have hz0 : (2 : ℝ) • (s • v - u) = 0 := by
          simpa [q, two_smul, vadd_eq_add] using hqp
        exact sub_eq_zero.mp ((smul_eq_zero.mp hz0).resolve_left (by norm_num))
      have hu2 : p -ᵥ C₂.center = (s - t) • v := by
        have hsub : p -ᵥ C₂.center = u - (C₂.center -ᵥ C₁.center) := by
          simp only [u, vsub_sub_vsub_cancel_right]
        rw [hsub, ha2, ← hsu, sub_smul]
      have hu_norm : C₁.radius = |s| * ‖v‖ := by
        have := congrArg norm hsu; rw [norm_smul, Real.norm_eq_abs] at this
        rw [this, ← dist_eq_norm_vsub]; exact (Metric.mem_sphere.mp hp1).symm
      have hu2_norm : C₂.radius = |s - t| * ‖v‖ := by
        have := congrArg norm hu2; rw [norm_smul, Real.norm_eq_abs] at this
        rw [← this, ← dist_eq_norm_vsub]; exact (Metric.mem_sphere.mp hp2).symm
      have hd12 : dist C₁.center C₂.center = |t| * ‖v‖ := by
        rw [dist_comm, dist_eq_norm_vsub, ha2, norm_smul, Real.norm_eq_abs]
      rw [hd12, hu_norm, hu2_norm] at hlt_sum hlt_abs
      exact not_abs_lt_crossing s t ‖v‖ (norm_nonneg v) hlt_abs hlt_sum
  have ht23 : AreExternallyTouching C₂ C₃ ∨ AreInternallyTouching C₂ C₃ := by
    rcases trichotomy_of_inter_nonempty hr₂ hr₃ h23 ⟨p, hp2, hp3⟩ with h | h | hcross
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      obtain ⟨_, _, hlt_abs, hlt_sum⟩ := areCrossingCircles_iff.mp hcross.symm
      set v := C₁.center -ᵥ C₃.center
      have hv_ne : v ≠ 0 := vsub_ne_zero.mpr fun hc ↦
        h13 (center_injective_of_isPairwiseIntersecting hF h1 h3 hc)
      set u := p -ᵥ C₃.center
      set s := @inner ℝ Plane _ u v / ‖v‖ ^ 2
      set q := (2 • (s • v - u)) +ᵥ p
      have hq_vsub : q -ᵥ C₃.center = (2 * s) • v - u := by
        simp only [q, u, vadd_vsub_assoc]
        ext i
        simp only [vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hinner_uv : @inner ℝ Plane _ u v = s * ‖v‖ ^ 2 :=
        (div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne))).symm
      have hinner_vu : @inner ℝ Plane _ v u = s * ‖v‖ ^ 2 := by
        rw [real_inner_comm]; exact hinner_uv
      have hq3 : q ∈ (C₃ : Set Plane) := by
        change dist q C₃.center = C₃.radius
        rw [dist_eq_norm_vsub, hq_vsub]
        have hnsq : ‖(2 * s) • v - u‖ ^ 2 = C₃.radius ^ 2 := by
          rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow,
            sq_abs, hinner_vu, hp3_sq]
          ring
        nlinarith [norm_nonneg ((2 * s) • v - u)]
      have hq1 : q ∈ (C₁ : Set Plane) := by
        change dist q C₁.center = C₁.radius
        have hq1_vsub : q -ᵥ C₁.center = (2 * s - 1) • v - u := by
          have hsub : q -ᵥ C₁.center = (q -ᵥ C₃.center) - v := by
            simp only [v, vsub_sub_vsub_cancel_right]
          rw [hsub, hq_vsub, sub_smul, one_smul]; abel
        rw [dist_eq_norm_vsub, hq1_vsub]
        have hxv_sq : ‖u - v‖ ^ 2 = C₁.radius ^ 2 := by
          have hsub : u - v = p -ᵥ C₁.center := by simp only [u, v, vsub_sub_vsub_cancel_right]
          rw [hsub]; exact hp1_sq
        rw [norm_sub_sq_real, hinner_uv] at hxv_sq
        have hnsq : ‖(2 * s - 1) • v - u‖ ^ 2 = C₁.radius ^ 2 := by
          rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow,
            sq_abs, hinner_vu]
          linarith [hxv_sq, hp3_sq]
        nlinarith [norm_nonneg ((2 * s - 1) • v - u)]
      have hqp : q = p := Set.mem_singleton_iff.mp (hsing ▸ ⟨hq1, hq3⟩)
      have hsu : s • v = u := by
        have hz0 : (2 : ℝ) • (s • v - u) = 0 := by
          simpa [q, two_smul, vadd_eq_add] using hqp
        exact sub_eq_zero.mp ((smul_eq_zero.mp hz0).resolve_left (by norm_num))
      have hc23 : C₂.center -ᵥ C₃.center = (1 - t) • v := by
        ext i
        have hi := congrArg (fun r : Plane ↦ r i) ha2
        simp only [v, vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
        linarith
      have hu2 : p -ᵥ C₂.center = (s - (1 - t)) • v := by
        have hsub : p -ᵥ C₂.center = u - (C₂.center -ᵥ C₃.center) := by
          simp only [u, vsub_sub_vsub_cancel_right]
        rw [hsub, hc23, ← hsu]
        ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hu_norm : C₃.radius = |s| * ‖v‖ := by
        have := congrArg norm hsu; rw [norm_smul, Real.norm_eq_abs] at this
        rw [this, ← dist_eq_norm_vsub]; exact (Metric.mem_sphere.mp hp3).symm
      have hu2_norm : C₂.radius = |s - (1 - t)| * ‖v‖ := by
        have := congrArg norm hu2; rw [norm_smul, Real.norm_eq_abs] at this
        rw [← this, ← dist_eq_norm_vsub]; exact (Metric.mem_sphere.mp hp2).symm
      have hd32 : dist C₃.center C₂.center = |1 - t| * ‖v‖ := by
        rw [dist_comm, dist_eq_norm_vsub, hc23, norm_smul, Real.norm_eq_abs]
      rw [hd32, hu_norm, hu2_norm] at hlt_sum hlt_abs
      exact not_abs_lt_crossing s (1 - t) ‖v‖ (norm_nonneg v) hlt_abs hlt_sum
  exact not_three_pairwise_touching hF hnest h1 h2 h3 h12 h23 h13 hp1 hp2 hp3 ht12 ht23

private noncomputable def parabolaPt (R t : ℝ) : Plane :=
  !₂[R + t, R + t ^ 2]

private lemma norm_parabolaPt_ge {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) :
    R + t ≤ ‖parabolaPt R t‖ := by
  have h0 : |R + t| ≤ ‖parabolaPt R t‖ := by
    simpa [parabolaPt] using (PiLp.norm_apply_le (parabolaPt R t) 0)
  rwa [abs_of_nonneg (by linarith)] at h0

private noncomputable def pairLinePoly (R : ℝ) (a b : Plane) : Polynomial ℝ :=
  Polynomial.C (b 0 - a 0) * Polynomial.X ^ 2 +
    Polynomial.C (a 1 - b 1) * Polynomial.X +
    Polynomial.C ((a 0 - R) * (b 1 - R) - (a 1 - R) * (b 0 - R))

private lemma eval_pairLinePoly (R t : ℝ) (a b : Plane) :
    (pairLinePoly R a b).eval t = det2 (a -ᵥ parabolaPt R t) (b -ᵥ parabolaPt R t) := by
  simp only [pairLinePoly, det2, parabolaPt, vsub_eq_sub, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

private lemma pairLinePoly_ne_zero {R : ℝ} {a b : Plane} (hab : a ≠ b) :
    pairLinePoly R a b ≠ 0 := by
  intro h0
  have hc2 : b 0 - a 0 = 0 := by
    have h := congrArg (fun p : Polynomial ℝ ↦ p.coeff 2) h0
    dsimp [pairLinePoly] at h
    rw [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h
    simpa using h
  have hc1 : a 1 - b 1 = 0 := by
    have h := congrArg (fun p : Polynomial ℝ ↦ p.coeff 1) h0
    dsimp [pairLinePoly] at h
    rw [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h
    simpa using h
  apply hab
  ext i; fin_cases i
  · change a 0 = b 0; linarith
  · change a 1 = b 1; linarith

private noncomputable def circlePowerPoly (R : ℝ) (C : Circle) : Polynomial ℝ :=
  Polynomial.X ^ 4 +
    Polynomial.C (2 * (R - C.center 1) + 1) * Polynomial.X ^ 2 +
    Polynomial.C (2 * (R - C.center 0)) * Polynomial.X +
    Polynomial.C ((C.center 0 - R) ^ 2 + (C.center 1 - R) ^ 2 - C.radius ^ 2)

private lemma eval_circlePowerPoly (R t : ℝ) (C : Circle) :
    (circlePowerPoly R C).eval t = dist C.center (parabolaPt R t) ^ 2 - C.radius ^ 2 := by
  have hd : dist C.center (parabolaPt R t) ^ 2 =
      (C.center 0 - (R + t)) ^ 2 + (C.center 1 - (R + t ^ 2)) ^ 2 := by
    rw [dist_eq_norm_vsub, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, parabolaPt, vsub_eq_sub, Real.norm_eq_abs, sq_abs]
  simp only [circlePowerPoly, hd, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  ring

private noncomputable def radicalTriplePoly (R : ℝ) (C₁ C₂ C₃ : Circle) : Polynomial ℝ :=
  circlePowerPoly R C₃ * pairLinePoly R C₁.center C₂.center -
    circlePowerPoly R C₂ * pairLinePoly R C₁.center C₃.center +
    circlePowerPoly R C₁ * pairLinePoly R C₂.center C₃.center

private lemma eval_radicalTriplePoly (R t : ℝ) (C₁ C₂ C₃ : Circle) :
    (radicalTriplePoly R C₁ C₂ C₃).eval t =
      (dist C₃.center (parabolaPt R t) ^ 2 - C₃.radius ^ 2) *
          det2 (C₁.center -ᵥ parabolaPt R t) (C₂.center -ᵥ parabolaPt R t) -
        (dist C₂.center (parabolaPt R t) ^ 2 - C₂.radius ^ 2) *
          det2 (C₁.center -ᵥ parabolaPt R t) (C₃.center -ᵥ parabolaPt R t) +
        (dist C₁.center (parabolaPt R t) ^ 2 - C₁.radius ^ 2) *
          det2 (C₂.center -ᵥ parabolaPt R t) (C₃.center -ᵥ parabolaPt R t) := by
  simp only [radicalTriplePoly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    eval_circlePowerPoly, eval_pairLinePoly]

private lemma radicalTriplePoly_ne_zero (R : ℝ) {C₁ C₂ C₃ : Circle}
    (hnoncol : det2 (C₁.center -ᵥ C₃.center) (C₂.center -ᵥ C₃.center) ≠ 0) :
    radicalTriplePoly R C₁ C₂ C₃ ≠ 0 := by
  intro h0
  have hc4 : (radicalTriplePoly R C₁ C₂ C₃).coeff 4 = 0 := by rw [h0]; simp
  simp only [radicalTriplePoly, circlePowerPoly, pairLinePoly, Polynomial.coeff_add,
    Polynomial.coeff_sub, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C] at hc4
  norm_num at hc4
  apply hnoncol
  simp only [det2, vsub_eq_sub, PiLp.sub_apply]
  linarith

private lemma radical_lin_comb_sbtw {F : Finset Circle}
    (hF : IsPairwiseIntersecting F) (hnest : NoNestedDiscs F)
    {C₁ C₂ C₃ : Circle} (h1 : C₁ ∈ F) (h2 : C₂ ∈ F) (h3 : C₃ ∈ F)
    (h12 : C₁ ≠ C₂) (h23 : C₂ ≠ C₃) (h13 : C₁ ≠ C₃)
    (hlens : IsLensIn F C₁ C₃) {τ : ℝ}
    (hτ_eq : C₂.center -ᵥ C₁.center = τ • (C₃.center -ᵥ C₁.center))
    (hrad : (1 - τ) * (‖C₁.center‖ ^ 2 - C₁.radius ^ 2) +
        τ * (‖C₃.center‖ ^ 2 - C₃.radius ^ 2) =
      ‖C₂.center‖ ^ 2 - C₂.radius ^ 2) :
    Sbtw ℝ C₁.center C₂.center C₃.center := by
  obtain ⟨hFrad, _⟩ := isPairwiseIntersecting_iff.mp hF
  have hr₂ : 0 < C₂.radius := hFrad C₂ h2
  have hτ_ne0 : τ ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hτ_eq
    have hceq : C₂.center = C₁.center := vsub_eq_zero_iff_eq.mp hτ_eq
    exact h12 (center_injective_of_isPairwiseIntersecting hF h1 h2 hceq.symm)
  have hτ_ne1 : τ ≠ 1 := by
    intro h1_eq; rw [h1_eq, one_smul] at hτ_eq
    exact h23 (center_injective_of_isPairwiseIntersecting hF h2 h3 (vsub_left_cancel hτ_eq))
  have hc2_vec : C₂.center = (1 - τ) • C₁.center + τ • C₃.center := by
    ext i
    have hi := congrArg (fun p : Plane ↦ p i) hτ_eq
    simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at hi ⊢
    linarith
  have h_quad_rel : ∀ q : Plane,
      ‖q -ᵥ C₂.center‖ ^ 2 - C₂.radius ^ 2 =
        (1 - τ) * (‖q -ᵥ C₁.center‖ ^ 2 - C₁.radius ^ 2) +
          τ * (‖q -ᵥ C₃.center‖ ^ 2 - C₃.radius ^ 2) :=
    fun q ↦ sphere_mem_of_radical_lin_comb hc2_vec hrad (p := q)
  obtain ⟨_, _, hcross, _⟩ := isLensIn_iff.mp hlens
  obtain ⟨w₀, hw₀_1, hw₀_3⟩ := hcross.ball_inter_nonempty
  obtain ⟨x₃, hx₃_3, hx₃_1⟩ :=
    exists_sphere_mem_ball_of_ball_inter_nonempty hF hnest h1 h3 h13 ⟨w₀, hw₀_1, hw₀_3⟩
  obtain ⟨x₁, hx₁_1, hx₁_3⟩ :=
    exists_sphere_mem_ball_of_ball_inter_nonempty hF hnest h3 h1 h13.symm ⟨w₀, hw₀_3, hw₀_1⟩
  have hx₁_1_eq : ‖x₁ -ᵥ C₁.center‖ ^ 2 - C₁.radius ^ 2 = 0 := by
    rw [← dist_eq_norm_vsub, Metric.mem_sphere.mp hx₁_1, sub_self]
  have hx₁_3_lt : ‖x₁ -ᵥ C₃.center‖ ^ 2 - C₃.radius ^ 2 < 0 := by
    rw [← dist_eq_norm_vsub]; have := Metric.mem_ball.mp hx₁_3
    nlinarith [dist_nonneg (x := x₁) (y := C₃.center)]
  have hx₃_3_eq : ‖x₃ -ᵥ C₃.center‖ ^ 2 - C₃.radius ^ 2 = 0 := by
    rw [← dist_eq_norm_vsub, Metric.mem_sphere.mp hx₃_3, sub_self]
  have hx₃_1_lt : ‖x₃ -ᵥ C₁.center‖ ^ 2 - C₁.radius ^ 2 < 0 := by
    rw [← dist_eq_norm_vsub]; have := Metric.mem_ball.mp hx₃_1
    nlinarith [dist_nonneg (x := x₃) (y := C₁.center)]
  have hseg_disj : ∀ {A B : Circle} {y₁ y₂ : Plane},
      IsLensIn F A B → C₂ ≠ A → C₂ ≠ B →
      y₁ ∈ (A : Set Plane) → y₁ ∈ Metric.ball B.center B.radius →
      y₂ ∈ (B : Set Plane) → y₂ ∈ Metric.ball A.center A.radius →
      dist y₁ C₂.center < C₂.radius → C₂.radius < dist y₂ C₂.center → False := by
    intro A B y₁ y₂ hlAB hCA hCB hy₁_A hy₁_B hy₂_B hy₂_A hy₁_in hy₂_out
    have hk_cont : Continuous
        (fun s : ℝ ↦ dist (AffineMap.lineMap y₁ y₂ s) C₂.center - C₂.radius) := by
      have hlm : Continuous (fun s : ℝ ↦ AffineMap.lineMap y₁ y₂ s) := by
        simp only [AffineMap.lineMap_apply]; fun_prop
      exact (hlm.dist continuous_const).sub continuous_const
    have hmem0 : (0 : ℝ) ∈ Set.Icc
        (dist (AffineMap.lineMap y₁ y₂ (0 : ℝ)) C₂.center - C₂.radius)
        (dist (AffineMap.lineMap y₁ y₂ (1 : ℝ)) C₂.center - C₂.radius) := by
      rw [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨s, hs_mem, hs_eq⟩ :=
      intermediate_value_Icc zero_le_one hk_cont.continuousOn hmem0
    have hs_pos : 0 < s := (eq_or_lt_of_le hs_mem.1).resolve_left fun h ↦ by
      subst h; dsimp only at hs_eq; rw [AffineMap.lineMap_apply_zero] at hs_eq; linarith
    have hs_lt1 : s < 1 := (eq_or_lt_of_le hs_mem.2).resolve_left fun h ↦ by
      subst h; dsimp only at hs_eq; rw [AffineMap.lineMap_apply_one] at hs_eq; linarith
    set z := AffineMap.lineMap y₁ y₂ s
    have hz_in_A : z ∈ Metric.ball A.center A.radius := by
      rw [Metric.mem_ball, dist_eq_norm_vsub] at hy₂_A ⊢
      have hlm : z -ᵥ A.center = (1 - s) • (y₁ -ᵥ A.center) + s • (y₂ -ᵥ A.center) := by
        simp only [z, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
        ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hlm]
      calc ‖(1 - s) • (y₁ -ᵥ A.center) + s • (y₂ -ᵥ A.center)‖
          ≤ ‖(1 - s) • (y₁ -ᵥ A.center)‖ + ‖s • (y₂ -ᵥ A.center)‖ := norm_add_le _ _
        _ = (1 - s) * ‖y₁ -ᵥ A.center‖ + s * ‖y₂ -ᵥ A.center‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (le_of_lt hs_lt1)),
              Real.norm_of_nonneg (le_of_lt hs_pos)]
        _ < (1 - s) * A.radius + s * A.radius := by
            have hyn : ‖y₁ -ᵥ A.center‖ = A.radius := by
              rw [← dist_eq_norm_vsub]; exact Metric.mem_sphere.mp hy₁_A
            rw [hyn]; nlinarith [hs_pos]
        _ = A.radius := by ring
    have hz_in_B : z ∈ Metric.ball B.center B.radius := by
      rw [Metric.mem_ball, dist_eq_norm_vsub] at hy₁_B ⊢
      have hlm : z -ᵥ B.center = (1 - s) • (y₁ -ᵥ B.center) + s • (y₂ -ᵥ B.center) := by
        simp only [z, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
        ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hlm]
      calc ‖(1 - s) • (y₁ -ᵥ B.center) + s • (y₂ -ᵥ B.center)‖
          ≤ ‖(1 - s) • (y₁ -ᵥ B.center)‖ + ‖s • (y₂ -ᵥ B.center)‖ := norm_add_le _ _
        _ = (1 - s) * ‖y₁ -ᵥ B.center‖ + s * ‖y₂ -ᵥ B.center‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (le_of_lt hs_lt1)),
              Real.norm_of_nonneg (le_of_lt hs_pos)]
        _ < (1 - s) * B.radius + s * B.radius := by
            have hyn : ‖y₂ -ᵥ B.center‖ = B.radius := by
              rw [← dist_eq_norm_vsub]; exact Metric.mem_sphere.mp hy₂_B
            rw [hyn]; nlinarith [sub_pos.mpr hs_lt1]
        _ = B.radius := by ring
    have hz_2 : z ∈ (C₂ : Set Plane) := by
      change dist z C₂.center = C₂.radius; dsimp only at hs_eq; linarith
    exact Set.disjoint_left.mp (hlAB.disjoint_openLens h2 hCA hCB) hz_2 ⟨hz_in_A, hz_in_B⟩
  have hτ_pos : 0 < τ := by
    by_contra hle
    have hτ_neg : τ < 0 := lt_of_le_of_ne (not_lt.mp hle) hτ_ne0
    have h1τ_pos : 0 < 1 - τ := by linarith
    have hx₁_out : C₂.radius < dist x₁ C₂.center := by
      have hq := h_quad_rel x₁; rw [hx₁_1_eq, mul_zero, zero_add] at hq
      have hpos : 0 < ‖x₁ -ᵥ C₂.center‖ ^ 2 - C₂.radius ^ 2 := by
        rw [hq]; exact mul_pos_of_neg_of_neg hτ_neg hx₁_3_lt
      rw [dist_eq_norm_vsub]; nlinarith [le_of_lt hr₂, norm_nonneg (x₁ -ᵥ C₂.center)]
    have hx₃_in : dist x₃ C₂.center < C₂.radius := by
      have hq := h_quad_rel x₃; rw [hx₃_3_eq, mul_zero, add_zero] at hq
      have hneg : ‖x₃ -ᵥ C₂.center‖ ^ 2 - C₂.radius ^ 2 < 0 := by
        rw [hq]; exact mul_neg_of_pos_of_neg h1τ_pos hx₃_1_lt
      rw [dist_eq_norm_vsub]; nlinarith [norm_nonneg (x₃ -ᵥ C₂.center)]
    exact hseg_disj hlens.symm h23 h12.symm hx₃_3 hx₃_1 hx₁_1 hx₁_3 hx₃_in hx₁_out
  have hτ_lt1 : τ < 1 := by
    by_contra hge
    have hτ_gt1 : 1 < τ := lt_of_le_of_ne (not_lt.mp hge) hτ_ne1.symm
    have h1τ_neg : 1 - τ < 0 := by linarith
    have hx₃_out : C₂.radius < dist x₃ C₂.center := by
      have hq := h_quad_rel x₃; rw [hx₃_3_eq, mul_zero, add_zero] at hq
      have hpos : 0 < ‖x₃ -ᵥ C₂.center‖ ^ 2 - C₂.radius ^ 2 := by
        rw [hq]; exact mul_pos_of_neg_of_neg h1τ_neg hx₃_1_lt
      rw [dist_eq_norm_vsub]; nlinarith [le_of_lt hr₂, norm_nonneg (x₃ -ᵥ C₂.center)]
    have hx₁_in : dist x₁ C₂.center < C₂.radius := by
      have hq := h_quad_rel x₁; rw [hx₁_1_eq, mul_zero, zero_add] at hq
      have hneg : ‖x₁ -ᵥ C₂.center‖ ^ 2 - C₂.radius ^ 2 < 0 := by
        rw [hq]; exact mul_neg_of_pos_of_neg hτ_pos hx₁_3_lt
      rw [dist_eq_norm_vsub]; nlinarith [norm_nonneg (x₁ -ᵥ C₂.center)]
    exact hseg_disj hlens h12.symm h23 hx₁_1 hx₁_3 hx₃_3 hx₃_1 hx₁_in hx₃_out
  refine ⟨⟨τ, ⟨le_of_lt hτ_pos, le_of_lt hτ_lt1⟩, ?_⟩,
    fun h ↦ h12 (center_injective_of_isPairwiseIntersecting hF h1 h2 h.symm),
    fun h ↦ h23 (center_injective_of_isPairwiseIntersecting hF h2 h3 h)⟩
  rw [AffineMap.lineMap_apply, ← hτ_eq, vsub_vadd]

/-- For any finite pairwise intersecting circle family `F` with `NoNestedDiscs F`, there exists a
circle family `F'` of the same cardinality with `IsPairwiseIntersecting F'`, `NoNestedDiscs F'`,
`lensCount F = lensCount F'`, and `Nonempty (circleGraph F ≃g circleGraph F')` such that for
every edge `Adj u v` in `circleGraph F'` and third vertex `w ≠ u, w ≠ v`, collinearity of the
centers of `u, v, w` implies
`Sbtw ℝ (centerPlacement F' u) (centerPlacement F' w) (centerPlacement F' v)`. -/
theorem exists_inversion_collinear_sbtw (F : Finset Circle)
    (hF : IsPairwiseIntersecting F) (hnest : NoNestedDiscs F) :
    ∃ F' : Finset Circle,
      F'.card = F.card ∧
      IsPairwiseIntersecting F' ∧
      NoNestedDiscs F' ∧
      lensCount F = lensCount F' ∧
      Nonempty (circleGraph F ≃g circleGraph F') ∧
      ∀ ⦃u v w : F'⦄, (circleGraph F').Adj u v → w ≠ u → w ≠ v →
        Collinear ℝ
            ({centerPlacement F' u, centerPlacement F' v, centerPlacement F' w} : Set Plane) →
          Sbtw ℝ (centerPlacement F' u) (centerPlacement F' w) (centerPlacement F' v) := by
  classical
  obtain ⟨hFrad, hFinter⟩ := isPairwiseIntersecting_iff.mp hF
  let R : ℝ := ∑ C ∈ F, (‖C.center‖ + C.radius + 2)
  have hR_nonneg : 0 ≤ R := Finset.sum_nonneg fun C hC ↦ by
    have := norm_nonneg C.center
    have := le_of_lt (hFrad C hC)
    linarith
  have hR_bound : ∀ C ∈ F, ‖C.center‖ + C.radius + 2 ≤ R := fun C hC ↦
    Finset.single_le_sum (f := fun D : Circle ↦ ‖D.center‖ + D.radius + 2)
      (fun D hD ↦ by have hpos := hFrad D hD; positivity) hC
  let pairPolys : Finset (Polynomial ℝ) :=
    (F.offDiag).image fun p ↦ pairLinePoly R p.1.center p.2.center
  let triplePolys : Finset (Polynomial ℝ) :=
    ((F ×ˢ (F ×ˢ F)).filter fun q ↦
      det2 (q.1.center -ᵥ q.2.2.center) (q.2.1.center -ᵥ q.2.2.center) ≠ 0).image
      fun q ↦ radicalTriplePoly R q.1 q.2.1 q.2.2
  let allPolys : Finset (Polynomial ℝ) := pairPolys ∪ triplePolys
  have hall_nz : ∀ p ∈ allPolys, p ≠ 0 := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨hq1, hq2, hne⟩ := Finset.mem_offDiag.mp hq
      exact pairLinePoly_ne_zero fun hc ↦
        hne (center_injective_of_isPairwiseIntersecting hF hq1 hq2 hc)
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp2
      exact radicalTriplePoly_ne_zero R (Finset.mem_filter.mp hq).2
  let badRoots : Finset ℝ := allPolys.biUnion fun p ↦ p.roots.toFinset
  let t₀ : ℝ := if h : badRoots.Nonempty then max 0 (badRoots.max' h + 1) else 0
  have ht₀_nonneg : 0 ≤ t₀ := by
    dsimp [t₀]; split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have ht₀_not_root : ∀ p ∈ allPolys, p.eval t₀ ≠ 0 := by
    intro p hp heval
    have hmem : t₀ ∈ badRoots := Finset.mem_biUnion.mpr
      ⟨p, hp, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hall_nz p hp)).mpr heval)⟩
    have hne : badRoots.Nonempty := ⟨t₀, hmem⟩
    have hle : t₀ ≤ badRoots.max' hne := Finset.le_max' badRoots t₀ hmem
    have ht₀_eq : t₀ = max 0 (badRoots.max' hne + 1) := by
      dsimp only [t₀]; exact dite_eq_left hne
    have hgt : badRoots.max' hne < t₀ := by
      rw [ht₀_eq]; linarith [le_max_right (0 : ℝ) (badRoots.max' hne + 1)]
    linarith
  let O : Plane := parabolaPt R t₀
  have hO_out : ∀ C ∈ F, O ∉ Metric.closedBall C.center C.radius := by
    intro C hC hmem
    rw [Metric.mem_closedBall] at hmem
    have h1 := norm_parabolaPt_ge hR_nonneg ht₀_nonneg
    have h2 := hR_bound C hC
    have h3 : ‖O‖ ≤ dist O C.center + ‖C.center‖ := by
      calc ‖O‖ = ‖(O - C.center) + C.center‖ := by abel_nf
        _ ≤ ‖O - C.center‖ + ‖C.center‖ := norm_add_le _ _
        _ = dist O C.center + ‖C.center‖ := by rw [dist_eq_norm_vsub]; rfl
    linarith
  let F' : Finset Circle := F.image (invertCircle O)
  have hinj : Set.InjOn (invertCircle O) (F : Set Circle) :=
    invertCircle_injOn hF hO_out
  let φ : F ≃ F' := Equiv.ofBijective
    (fun u ↦ ⟨invertCircle O u.1, Finset.mem_image_of_mem _ u.2⟩)
    ⟨fun u v h ↦ Subtype.ext (hinj u.2 v.2 (congrArg Subtype.val h)),
     fun v' ↦ let ⟨u, hu, heq⟩ := Finset.mem_image.mp v'.2; ⟨⟨u, hu⟩, Subtype.ext heq⟩⟩
  have hφ_val : ∀ u : F, (φ u).1 = invertCircle O u.1 := fun _ ↦ rfl
  have h_adj_iff : ∀ u v : F, (circleGraph F').Adj (φ u) (φ v) ↔ (circleGraph F).Adj u v := by
    intro u v
    rw [circleGraph_adj, circleGraph_adj, hφ_val u, hφ_val v]
    rw [invertCircle_isLensIn_iff hF hnest hO_out u.2 v.2,
      invertCircle_areExternallyTouching_iff hF hnest hO_out u.2 v.2]
  let e : circleGraph F ≃g circleGraph F' :=
    { toEquiv := φ
      map_rel_iff' := h_adj_iff _ _ }
  have hpi' := invertCircle_isPairwiseIntersecting hF hO_out
  have hnest' := invertCircle_noNestedDiscs hF hnest hO_out
  refine ⟨F', Finset.card_image_of_injOn hinj, hpi', hnest',
    (invertCircle_lensCount_eq hF hnest hO_out).symm, ⟨e⟩, ?_⟩
  intro u' v' w' hadj' hwu' hwv' hcol'
  obtain ⟨u, rfl⟩ := φ.surjective u'
  obtain ⟨v, rfl⟩ := φ.surjective v'
  obtain ⟨w, rfl⟩ := φ.surjective w'
  simp only [centerPlacement_apply] at hcol' ⊢
  have hwu : w ≠ u := fun h ↦ hwu' (congrArg φ h)
  have hwv : w ≠ v := fun h ↦ hwv' (congrArg φ h)
  have huv : u ≠ v := ((h_adj_iff u v).mp hadj').ne
  have h1 : u.1 ∈ F := u.2
  have h2 : w.1 ∈ F := w.2
  have h3 : v.1 ∈ F := v.2
  have h12 : u.1 ≠ w.1 := fun h ↦ hwu (Subtype.ext h.symm)
  have h23 : w.1 ≠ v.1 := fun h ↦ hwv (Subtype.ext h)
  have h13 : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
  set s₁ := dist u.1.center O ^ 2 - u.1.radius ^ 2
  set s₂ := dist w.1.center O ^ 2 - w.1.radius ^ 2
  set s₃ := dist v.1.center O ^ 2 - v.1.radius ^ 2
  have hs₁ : 0 < s₁ := invertCircle_power_pos (le_of_lt (hFrad u.1 h1)) (hO_out u.1 h1)
  have hs₂ : 0 < s₂ := invertCircle_power_pos (le_of_lt (hFrad w.1 h2)) (hO_out w.1 h2)
  have hs₃ : 0 < s₃ := invertCircle_power_pos (le_of_lt (hFrad v.1 h3)) (hO_out v.1 h3)
  set v₁ := u.1.center -ᵥ O
  set v₂ := w.1.center -ᵥ O
  set v₃ := v.1.center -ᵥ O
  have hdet' : det2 ((φ v).1.center -ᵥ (φ u).1.center) ((φ w).1.center -ᵥ (φ u).1.center) = 0 :=
    (collinear_iff_det2_eq_zero _ _ _).mp hcol'
  have hdet_poly : s₃ * det2 v₁ v₂ - s₂ * det2 v₁ v₃ + s₁ * det2 v₂ v₃ = 0 := by
    have hc1 : (φ u).1.center -ᵥ O = (1 / s₁) • v₁ := by
      rw [hφ_val]; simp [invertCircle, s₁, v₁]
    have hc2 : (φ w).1.center -ᵥ O = (1 / s₂) • v₂ := by
      rw [hφ_val]; simp [invertCircle, s₂, v₂]
    have hc3 : (φ v).1.center -ᵥ O = (1 / s₃) • v₃ := by
      rw [hφ_val]; simp [invertCircle, s₃, v₃]
    have hvu : (φ v).1.center -ᵥ (φ u).1.center = (1 / s₃) • v₃ - (1 / s₁) • v₁ :=
      (vsub_sub_vsub_cancel_right _ _ O).symm.trans (by rw [hc3, hc1])
    have hwu_v : (φ w).1.center -ᵥ (φ u).1.center = (1 / s₂) • v₂ - (1 / s₁) • v₁ :=
      (vsub_sub_vsub_cancel_right _ _ O).symm.trans (by rw [hc2, hc1])
    rw [hvu, hwu_v] at hdet'
    simp only [det2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hdet' ⊢
    have hs1_ne : s₁ ≠ 0 := ne_of_gt hs₁
    have hs2_ne : s₂ ≠ 0 := ne_of_gt hs₂
    have hs3_ne : s₃ ≠ 0 := ne_of_gt hs₃
    have hmul : s₁ * s₂ * s₃ *
        (((1 / s₃) * v₃ 0 - (1 / s₁) * v₁ 0) * ((1 / s₂) * v₂ 1 - (1 / s₁) * v₁ 1) -
         ((1 / s₃) * v₃ 1 - (1 / s₁) * v₁ 1) * ((1 / s₂) * v₂ 0 - (1 / s₁) * v₁ 0)) = 0 := by
      rw [hdet', mul_zero]
    field_simp [hs1_ne, hs2_ne, hs3_ne] at hmul
    have hfac : s₁ * (s₃ * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) -
        s₂ * (v₁ 0 * v₃ 1 - v₁ 1 * v₃ 0) + s₁ * (v₂ 0 * v₃ 1 - v₂ 1 * v₃ 0)) = 0 := by
      linear_combination -hmul
    exact (mul_eq_zero.mp hfac).resolve_left hs1_ne
  have horig_det : det2 (u.1.center -ᵥ v.1.center) (w.1.center -ᵥ v.1.center) = 0 := by
    by_contra hnz
    have hmem_triple : radicalTriplePoly R u.1 w.1 v.1 ∈ allPolys := by
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(u.1, (w.1, v.1)), ?_, rfl⟩)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨h1, Finset.mem_product.mpr ⟨h2, h3⟩⟩, hnz⟩
    have heval := ht₀_not_root _ hmem_triple
    rw [eval_radicalTriplePoly] at heval
    exact heval hdet_poly
  have horig_col : Collinear ℝ ({u.1.center, v.1.center, w.1.center} : Set Plane) := by
    have hcol_vwu : Collinear ℝ ({v.1.center, u.1.center, w.1.center} : Set Plane) :=
      (collinear_iff_det2_eq_zero _ _ _).mpr horig_det
    have hset : ({u.1.center, v.1.center, w.1.center} : Set Plane) =
        {v.1.center, u.1.center, w.1.center} := by
      ext x; simp [or_left_comm]
    rw [hset]; exact hcol_vwu
  have hdet_uwv : det2 (v.1.center -ᵥ u.1.center) (w.1.center -ᵥ u.1.center) = 0 :=
    (collinear_iff_det2_eq_zero _ _ _).mp horig_col
  obtain ⟨t, ht_eq⟩ : ∃ t : ℝ, w.1.center -ᵥ u.1.center = t • (v.1.center -ᵥ u.1.center) := by
    have hv_ne : v.1.center -ᵥ u.1.center ≠ 0 :=
      vsub_ne_zero.mpr fun hc ↦
        h13 (center_injective_of_isPairwiseIntersecting hF h3 h1 hc).symm
    set d := v.1.center -ᵥ u.1.center
    set e_w := w.1.center -ᵥ u.1.center
    have hc : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
      by_contra h; push Not at h; apply hv_ne; ext i; fin_cases i
      · exact h.1
      · exact h.2
    dsimp [det2] at hdet_uwv
    have hdet_eq : d 0 * e_w 1 = d 1 * e_w 0 := by linarith
    rcases hc with hd0 | hd1
    · refine ⟨e_w 0 / d 0, ?_⟩
      ext i; fin_cases i
      · change e_w 0 = (e_w 0 / d 0) * d 0; field_simp [hd0]
      · change e_w 1 = (e_w 0 / d 0) * d 1; field_simp [hd0]; linarith
    · refine ⟨e_w 1 / d 1, ?_⟩
      ext i; fin_cases i
      · change e_w 0 = (e_w 1 / d 1) * d 0; field_simp [hd1]; linarith
      · change e_w 1 = (e_w 1 / d 1) * d 1; field_simp [hd1]
  have hdet13_ne : det2 v₁ v₃ ≠ 0 := by
    have hmem_pair : pairLinePoly R u.1.center v.1.center ∈ allPolys :=
      Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(u.1, v.1), Finset.mem_offDiag.mpr ⟨h1, h3, h13⟩, rfl⟩)
    have heval := ht₀_not_root _ hmem_pair
    rw [eval_pairLinePoly] at heval
    exact heval
  have hv2_comb : v₂ = (1 - t) • v₁ + t • v₃ := by
    ext i
    have hi := congrArg (fun p : Plane ↦ p i) ht_eq
    simp only [v₁, v₂, v₃, vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul] at hi ⊢
    linarith
  have hdet12 : det2 v₁ v₂ = t * det2 v₁ v₃ := by
    rw [hv2_comb]; simp only [det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hdet23 : det2 v₂ v₃ = (1 - t) * det2 v₁ v₃ := by
    rw [hv2_comb]; simp only [det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hs_lin : (1 - t) * s₁ + t * s₃ = s₂ := by
    rw [hdet12, hdet23] at hdet_poly
    have hfac : det2 v₁ v₃ * ((1 - t) * s₁ + t * s₃ - s₂) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hdet13_ne)
  have hrad : (1 - t) * (‖u.1.center‖ ^ 2 - u.1.radius ^ 2) +
      t * (‖v.1.center‖ ^ 2 - v.1.radius ^ 2) =
    ‖w.1.center‖ ^ 2 - w.1.radius ^ 2 := by
    have hw_vec : w.1.center = (1 - t) • u.1.center + t • v.1.center := by
      ext i
      have hi := congrArg (fun p : Plane ↦ p i) ht_eq
      simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at hi ⊢
      linarith
    have hinner : @inner ℝ Plane _ w.1.center O =
        (1 - t) * @inner ℝ Plane _ u.1.center O + t * @inner ℝ Plane _ v.1.center O := by
      rw [hw_vec, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hs_exp : ∀ c : Plane, ∀ r : ℝ,
        dist c O ^ 2 - r ^ 2 = (‖c‖ ^ 2 - r ^ 2) - 2 * @inner ℝ Plane _ c O + ‖O‖ ^ 2 := by
      intro c r
      rw [dist_eq_norm_vsub]; have hsub : c -ᵥ O = c - O := rfl; rw [hsub, norm_sub_sq_real]; ring
    dsimp [s₁, s₂, s₃] at hs_lin
    rw [hs_exp u.1.center u.1.radius, hs_exp w.1.center w.1.radius,
      hs_exp v.1.center v.1.radius, hinner] at hs_lin
    linarith
  have hnot_ext :=
    coaxial_pencil_not_externallyTouching hF hnest h1 h2 h3 h12 h23 h13 ht_eq hrad
  have hadj : (circleGraph F).Adj u v := (h_adj_iff u v).mp hadj'
  rw [circleGraph_adj] at hadj
  have hlens : IsLensIn F u.1 v.1 := hadj.resolve_right hnot_ext
  have hlens' : IsLensIn F' (φ u).1 (φ v).1 := by
    rw [hφ_val, hφ_val]
    exact (invertCircle_isLensIn_iff hF hnest hO_out u.2 v.2).mpr hlens
  have hu'1 : (φ u).1 ∈ F' := (φ u).2
  have hw'2 : (φ w).1 ∈ F' := (φ w).2
  have hv'3 : (φ v).1 ∈ F' := (φ v).2
  have h12' : (φ u).1 ≠ (φ w).1 := fun h ↦ hwu' (Subtype.ext h.symm)
  have h23' : (φ w).1 ≠ (φ v).1 := fun h ↦ hwv' (Subtype.ext h)
  have h13' : (φ u).1 ≠ (φ v).1 := fun h ↦ by
    rw [hφ_val, hφ_val] at h; exact huv (Subtype.ext (hinj h1 h3 h))
  set τ : ℝ := t * s₃ / s₂
  have hτ_eq : (φ w).1.center -ᵥ (φ u).1.center = τ • ((φ v).1.center -ᵥ (φ u).1.center) := by
    have hc1 : (φ u).1.center -ᵥ O = (1 / s₁) • v₁ := by
      rw [hφ_val]; simp [invertCircle, s₁, v₁]
    have hc2 : (φ w).1.center -ᵥ O = (1 / s₂) • v₂ := by
      rw [hφ_val]; simp [invertCircle, s₂, v₂]
    have hc3 : (φ v).1.center -ᵥ O = (1 / s₃) • v₃ := by
      rw [hφ_val]; simp [invertCircle, s₃, v₃]
    have hwu_v : (φ w).1.center -ᵥ (φ u).1.center = (1 / s₂) • v₂ - (1 / s₁) • v₁ :=
      (vsub_sub_vsub_cancel_right _ _ O).symm.trans (by rw [hc2, hc1])
    have hvu_v : (φ v).1.center -ᵥ (φ u).1.center = (1 / s₃) • v₃ - (1 / s₁) • v₁ :=
      (vsub_sub_vsub_cancel_right _ _ O).symm.trans (by rw [hc3, hc1])
    rw [hwu_v, hvu_v, hv2_comb]
    ext i
    simp only [τ, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hs1_ne : s₁ ≠ 0 := ne_of_gt hs₁
    have hs2_ne : s₂ ≠ 0 := ne_of_gt hs₂
    have hs3_ne : s₃ ≠ 0 := ne_of_gt hs₃
    field_simp [hs1_ne, hs2_ne, hs3_ne]
    linear_combination (v₁ i) * hs_lin
  have hc2'_vec : (φ w).1.center = (1 - τ) • (φ u).1.center + τ • (φ v).1.center := by
    ext i
    have hi := congrArg (fun p : Plane ↦ p i) hτ_eq
    simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at hi ⊢
    linarith
  have hrad' : (1 - τ) * (‖(φ u).1.center‖ ^ 2 - (φ u).1.radius ^ 2) +
      τ * (‖(φ v).1.center‖ ^ 2 - (φ v).1.radius ^ 2) =
    ‖(φ w).1.center‖ ^ 2 - (φ w).1.radius ^ 2 := by
    obtain ⟨p, hp1, hp3⟩ := hFinter u.1 h1 v.1 h3
    have hp1_sq : ‖p -ᵥ u.1.center‖ ^ 2 = u.1.radius ^ 2 := by
      rw [← dist_eq_norm_vsub]; exact congrArg (· ^ 2) (Metric.mem_sphere.mp hp1)
    have hp3_sq : ‖p -ᵥ v.1.center‖ ^ 2 = v.1.radius ^ 2 := by
      rw [← dist_eq_norm_vsub]; exact congrArg (· ^ 2) (Metric.mem_sphere.mp hp3)
    have ha2_vec : w.1.center = (1 - t) • u.1.center + t • v.1.center := by
      ext i
      have hi := congrArg (fun p : Plane ↦ p i) ht_eq
      simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at hi ⊢
      linarith
    have hp2_sq : ‖p -ᵥ w.1.center‖ ^ 2 = w.1.radius ^ 2 := by
      have hs := sphere_mem_of_radical_lin_comb ha2_vec hrad (p := p)
      rw [hp1_sq, hp3_sq, sub_self, mul_zero] at hs
      linarith
    have hp2 : p ∈ (w.1 : Set Plane) := by
      change dist p w.1.center = w.1.radius
      rw [dist_eq_norm_vsub]
      nlinarith [norm_nonneg (p -ᵥ w.1.center), le_of_lt (hFrad w.1 h2)]
    have hpO : p ≠ O := by rintro rfl; exact hO_out u.1 h1 (Metric.sphere_subset_closedBall hp1)
    set p' := EuclideanGeometry.inversion O 1 p
    have hp'1 : p' ∈ ((φ u).1 : Set Plane) := by
      rw [hφ_val]
      exact (inversion_mem_invertCircle_iff (hO_out u.1 h1) (hFrad u.1 h1) hpO).mpr hp1
    have hp'2 : p' ∈ ((φ w).1 : Set Plane) := by
      rw [hφ_val]
      exact (inversion_mem_invertCircle_iff (hO_out w.1 h2) (hFrad w.1 h2) hpO).mpr hp2
    have hp'3 : p' ∈ ((φ v).1 : Set Plane) := by
      rw [hφ_val]
      exact (inversion_mem_invertCircle_iff (hO_out v.1 h3) (hFrad v.1 h3) hpO).mpr hp3
    have hp'1_sq : ‖p' -ᵥ (φ u).1.center‖ ^ 2 = (φ u).1.radius ^ 2 := by
      rw [← dist_eq_norm_vsub]; exact congrArg (· ^ 2) (Metric.mem_sphere.mp hp'1)
    have hp'2_sq : ‖p' -ᵥ (φ w).1.center‖ ^ 2 = (φ w).1.radius ^ 2 := by
      rw [← dist_eq_norm_vsub]; exact congrArg (· ^ 2) (Metric.mem_sphere.mp hp'2)
    have hp'3_sq : ‖p' -ᵥ (φ v).1.center‖ ^ 2 = (φ v).1.radius ^ 2 := by
      rw [← dist_eq_norm_vsub]; exact congrArg (· ^ 2) (Metric.mem_sphere.mp hp'3)
    have hnorm_id : ∀ q c : Plane, ‖q -ᵥ c‖ ^ 2 = ‖q‖ ^ 2 - 2 * @inner ℝ Plane _ q c + ‖c‖ ^ 2 := by
      intro q c; have hsub : q -ᵥ c = q - c := rfl; rw [hsub, norm_sub_sq_real]
    have hinner' : @inner ℝ Plane _ p' (φ w).1.center =
        (1 - τ) * @inner ℝ Plane _ p' (φ u).1.center +
          τ * @inner ℝ Plane _ p' (φ v).1.center := by
      rw [hc2'_vec, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [hnorm_id p' (φ u).1.center] at hp'1_sq
    rw [hnorm_id p' (φ w).1.center, hinner'] at hp'2_sq
    rw [hnorm_id p' (φ v).1.center] at hp'3_sq
    linear_combination (1 - τ) * hp'1_sq + τ * hp'3_sq - hp'2_sq
  exact radical_lin_comb_sbtw hpi' hnest' hu'1 hw'2 hv'3 h12' h23' h13' hlens' hτ_eq hrad'

end Papers.arxiv_2403_05270

end
