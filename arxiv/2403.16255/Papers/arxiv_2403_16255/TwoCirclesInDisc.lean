module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Chalendar, J. R. Partington, "Phase
   retrieval on circles and lines", arXiv:2403.16255, https://arxiv.org/abs/2403.16255, DOI:
   https://doi.org/10.4153/s0008439524000304. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2403_16255.CircleConfigurations
public import Papers.arxiv_2403_16255.DisjointCircles
public import Papers.arxiv_2403_16255.IntersectingCurves
public import Papers.arxiv_2403_16255.MobiusAutomorphisms
public import Papers.arxiv_2403_16255.TangentCircleBlaschke

import PaperLib.Analysis.Complex.DiskSpace.Basic
import PaperLib.Dynamics.Complex.BlaschkeProduct
import Mathlib.Analysis.Complex.Convex

/-!
# Phase Retrieval on Two Circles Contained in the Open Unit Disc

Main theorems of Subsection 2.4 (`phase_mar27.tex`, lines 589–677, and `5-conf.pdf`) of Isabelle
Chalendar and Jonathan R. Partington, *Phase retrieval on circles and lines* (`arXiv:2403.16255`,
`phase_mar27.tex`), proved under standard Lean axioms.

## Main declarations

- `eq_const_mul_of_isInternallyDisjoint`, `eq_const_mul_of_isExternallyDisjoint`,
  `eq_const_mul_of_isInternallyTangential`, `eq_const_mul_of_isExternallyTangential`,
  `eq_const_mul_of_areIntersectingAtAngle_irrational`, `exists_const_mul_of_fiveCases`:
  Theorem 2.16 (`\label{thm:fivecases}`), proving unimodular rigidity `f = c * g` on
  `Metric.ball (0 : ℂ) 1` in Cases (1)–(4) and in Case (5) when `θ / π` is irrational.
- `orthogonalCirclesCounterexample`, `rationalAngleCounterexample_twoCircles`: sharpness
  counterexamples for Theorem 2.16 Case (5) at `θ = π / 2` and for every rational angle
  `θ = (p / q) * π ∈ (0, π / 2]` (`0 < p`, `2 * p ≤ q`).
- `AreInversePoints`, `areInversePoints_def`, `areInversePoints_iff`,
  `nonConcentricInversePointsExample`: Example 2.17 (`phase_mar27.tex`, ll. 665–673), showing
  that `z_± = ± √8 / 5` are inverse points with respect to both `|z - 3/5| = 1/5` and
  `|z + 3/5| = 1/5`, while `(z - z_+) / (z - z_-)` takes distinct constant moduli `3 - √8` and
  `3 + √8` on the two circles.

## Source correspondence

- `phase_mar27.tex`, Subsection 2.4, Theorem 2.16
  (`\label{thm:fivecases}`, lines 609–663): `eq_const_mul_of_isInternallyDisjoint`,
  `eq_const_mul_of_isExternallyDisjoint`, `eq_const_mul_of_isInternallyTangential`,
  `eq_const_mul_of_isExternallyTangential`, `eq_const_mul_of_areIntersectingAtAngle_irrational`,
  `exists_const_mul_of_fiveCases`, `orthogonalCirclesCounterexample`, and
  `rationalAngleCounterexample_twoCircles`.
- `phase_mar27.tex`, Subsection 2.4, Example 2.17 (lines 665–673):
  `AreInversePoints` and `nonConcentricInversePointsExample`.

## Formalization notes

- None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real

namespace Papers.arxiv_2403_16255

section TheoremFiveCasesCasesOneToFour

/-- **Theorem 2.16 (`\label{thm:fivecases}`, Case 1 — internally disjoint circles)**: If `C₂` lies
strictly inside `C₁` inside `Metric.ball (0 : ℂ) 1`, and `f, g` are holomorphic on
`Metric.ball (0 : ℂ) 1` with `‖f z‖ = ‖g z‖` on `(C₁ : Set ℂ) ∪ (C₂ : Set ℂ)`, then `f = c * g`
on `Metric.ball (0 : ℂ) 1` for some `c : ℂ` with `‖c‖ = 1`. -/
theorem eq_const_mul_of_isInternallyDisjoint {C₁ C₂ : EuclideanGeometry.Sphere ℂ}
    (hC₁ : SphereContainedInUnitDisc C₁) (hC₂ : 0 < C₂.radius)
    (h12 : IsInternallyDisjoint C₁ C₂)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hnorm : ∀ z ∈ (C₁ : Set ℂ) ∪ (C₂ : Set ℂ), ‖f z‖ = ‖g z‖) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = c * g z := by
  let f₁ : ℂ → ℂ := fun w ↦ f (C₁.center + (C₁.radius : ℂ) * w)
  let g₁ : ℂ → ℂ := fun w ↦ g (C₁.center + (C₁.radius : ℂ) * w)
  have hf₁_an := analyticOnNhd_affine_closedBall hC₁ hf
  have hg₁_an := analyticOnNhd_affine_closedBall hC₁ hg
  obtain ⟨F₁, hF₁_ball, hF₁_bdry⟩ := exists_diskHardyOne_of_continuousOn_closedBall
    hf₁_an.continuousOn (hf₁_an.mono Metric.ball_subset_closedBall).differentiableOn
  obtain ⟨G₁, hG₁_ball, hG₁_bdry⟩ := exists_diskHardyOne_of_continuousOn_closedBall
    hg₁_an.continuousOn (hg₁_an.mono Metric.ball_subset_closedBall).differentiableOn
  have hbdry : ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ F₁ : AddCircle (1 : ℝ) → ℂ) θ‖ =
        ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ G₁ : AddCircle (1 : ℝ) → ℂ) θ‖ := by
    filter_upwards [hF₁_bdry, hG₁_bdry] with θ hFθ hGθ
    rw [hFθ, hGθ]; refine hnorm _ (Or.inl ?_)
    change C₁.center + (C₁.radius : ℂ) * PolydiscHardyCore.circleChar θ ∈
      Metric.sphere C₁.center C₁.radius
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul,
      Complex.norm_of_nonneg hC₁.1.le, PolydiscHardyCore.norm_circleChar, mul_one]
  let C₂' : EuclideanGeometry.Sphere ℂ :=
    ⟨(C₂.center - C₁.center) / (C₁.radius : ℂ), C₂.radius / C₁.radius⟩
  have hC₂' : SphereContainedInUnitDisc C₂' := by
    refine ⟨div_pos hC₂ hC₁.1, ?_⟩
    dsimp [C₂']
    rw [norm_div, Complex.norm_of_nonneg hC₁.1.le, ← add_div,
      div_lt_one hC₁.1, add_comm, norm_sub_rev]
    exact (isInternallyDisjoint_iff_dist_add_lt hC₂.le).mp h12
  obtain ⟨α, hα, r, hr, hnorm_im, _, _⟩ := exists_psiOmegaAlpha_normalize_sphere C₂' hC₂'
  have hX_sub : (C₂' : Set ℂ) ⊆ psiOmegaAlpha 1 α '' Metric.sphere (0 : ℂ) r := by
    intro w hw
    refine ⟨psiOmegaAlpha 1 α w, hnorm_im.subset (Set.mem_image_of_mem _ hw), ?_⟩
    exact psiOmegaAlpha_one_involutive hα
      (Metric.ball_subset_closedBall (sphere_subset_ball_zero_one hC₂' hw))
  have hX_norm : ∀ w ∈ (C₂' : Set ℂ), ‖F₁ w‖ = ‖G₁ w‖ := fun w hw ↦ by
    have hw_ball := sphere_subset_ball_zero_one hC₂' hw
    rw [hF₁_ball w hw_ball, hG₁_ball w hw_ball]
    refine hnorm _ (Or.inr ?_)
    change C₁.center + (C₁.radius : ℂ) * w ∈ Metric.sphere C₂.center C₂.radius
    rw [mem_sphere_iff_norm]
    have hw1 := mem_sphere_iff_norm.mp hw; dsimp [C₂'] at hw1
    have hw2 : ‖(w - (C₂.center - C₁.center) / (C₁.radius : ℂ)) * (C₁.radius : ℂ)‖ = C₂.radius := by
      rw [norm_mul, Complex.norm_of_nonneg hC₁.1.le, hw1,
        div_mul_cancel₀ C₂.radius hC₁.1.ne']
    convert hw2 using 2
    rw [sub_mul, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hC₁.1.ne')]; ring
  obtain ⟨c, hc⟩ := eq_circle_mul_of_eqOn_norm_infinite_subset_psiOmegaAlpha_sphere_diskHardyOne
    F₁ G₁ (by simp : (1 : ℂ) ∈ Metric.sphere 0 1) hα hr hX_sub (sphere_infinite C₂' hC₂'.1)
    hbdry hX_norm
  refine ⟨(c : ℂ), Circle.norm_coe c, eq_const_mul_of_affine_pullback
    (hf.analyticOnNhd isOpen_ball) (hg.analyticOnNhd isOpen_ball) hC₁ fun w hw ↦ ?_⟩
  have h1 := hc w hw; rwa [hF₁_ball w hw, hG₁_ball w hw] at h1

/-- **Theorem 2.16 (`\label{thm:fivecases}`, Case 2 — externally disjoint circles)**: If `C₁`
and `C₂` are disjoint inside `Metric.ball (0 : ℂ) 1` without nesting, and `f, g` are holomorphic on
`Metric.ball (0 : ℂ) 1` with `‖f z‖ = ‖g z‖` on `(C₁ : Set ℂ) ∪ (C₂ : Set ℂ)`, then `f = c * g`
on `Metric.ball (0 : ℂ) 1` for some `c : ℂ` with `‖c‖ = 1`. -/
theorem eq_const_mul_of_isExternallyDisjoint {C₁ C₂ : EuclideanGeometry.Sphere ℂ}
    (hC₁ : SphereContainedInUnitDisc C₁) (hC₂ : SphereContainedInUnitDisc C₂)
    (h12 : IsExternallyDisjoint C₁ C₂)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hnorm : ∀ z ∈ (C₁ : Set ℂ) ∪ (C₂ : Set ℂ), ‖f z‖ = ‖g z‖) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = c * g z := by
  classical
  rcases isExternallyDisjoint_cases hC₁.1.le hC₂.1.le h12 with h21 | _hout
  · exact eq_const_mul_of_isInternallyDisjoint hC₂ hC₁.1 h21 hf hg (by rwa [Set.union_comm])
  · have hf_an := hf.analyticOnNhd isOpen_ball; have hg_an := hg.analyticOnNhd isOpen_ball
    obtain ⟨α, hα, r₁, hr₁, hC₁_im, _, hC₁_cl_im⟩ := exists_psiOmegaAlpha_normalize_sphere C₁ hC₁
    let ψ := psiOmegaAlpha 1 α
    have hψ_an : AnalyticOnNhd ℂ ψ (Metric.ball (0 : ℂ) 1) :=
      (analyticOnNhd_psiOmegaAlpha_closedBall 1 hα).mono Metric.ball_subset_closedBall
    let f₁ : ℂ → ℂ := fun w ↦ f (ψ w); let g₁ : ℂ → ℂ := fun w ↦ g (ψ w)
    have hf₁_an : AnalyticOnNhd ℂ f₁ (Metric.ball (0 : ℂ) 1) := fun w hw ↦
      (hf_an _ (mapsTo_psiOmegaAlpha_ball (by simp) hα hw)).comp (hψ_an w hw)
    have hg₁_an : AnalyticOnNhd ℂ g₁ (Metric.ball (0 : ℂ) 1) := fun w hw ↦
      (hg_an _ (mapsTo_psiOmegaAlpha_ball (by simp) hα hw)).comp (hψ_an w hw)
    obtain ⟨u₁, u₂, A₁, A₂, hA₁, hA₂, _, hparam⟩ := exists_blaschkeProduct_param_on_closedBall
      hf₁_an hg₁_an hr₁ fun w hw ↦ by
      rcases hC₁_im.symm.subset hw with ⟨z, hz, rfl⟩
      refine hnorm _ (Or.inl ?_)
      change psiOmegaAlpha 1 α (psiOmegaAlpha 1 α z) ∈ (C₁ : Set ℂ)
      rwa [psiOmegaAlpha_one_involutive hα
        (Metric.ball_subset_closedBall (sphere_subset_ball_zero_one hC₁ hz))]
    obtain ⟨C₂', hC₂', hC₂_im, _, hC₂_cl_im⟩ := exists_sphere_image_psiOmegaAlpha_one C₂ hC₂ hα
    have hC₂'_im : ψ '' (C₂' : Set ℂ) = (C₂ : Set ℂ) := by
      ext z; simp only [Set.mem_image, ← hC₂_im, ψ]
      refine ⟨?_, fun hz ↦ ⟨psiOmegaAlpha 1 α z, ⟨z, hz, rfl⟩,
        psiOmegaAlpha_one_involutive hα
          (Metric.ball_subset_closedBall (sphere_subset_ball_zero_one hC₂ hz))⟩⟩
      rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rwa [psiOmegaAlpha_one_involutive hα
        (Metric.ball_subset_closedBall (sphere_subset_ball_zero_one hC₂ hw))]
    have hψ_cl : ∀ w ∈ Metric.closedBall (0 : ℂ) r₁,
        ψ w ∈ Metric.closedBall C₁.center C₁.radius := fun w hw ↦ by
      rcases hC₁_cl_im.symm.subset hw with ⟨z, hz, hzw⟩
      rw [← hzw]
      change psiOmegaAlpha 1 α (psiOmegaAlpha 1 α z) ∈ Metric.closedBall C₁.center C₁.radius
      rwa [psiOmegaAlpha_one_involutive hα
        (Metric.ball_subset_closedBall (closedBall_subset_ball_zero_one hC₁ hz))]
    have hC₂'_gt : ∀ w ∈ (C₂' : Set ℂ), r₁ < ‖w‖ := fun w hw ↦ by
      by_contra hle; push Not at hle
      exact (h12 (hC₂'_im.subset (Set.mem_image_of_mem _ hw))).2
        (hψ_cl w (mem_closedBall_zero_iff.mpr hle))
    have hC₂'_out : r₁ + C₂'.radius ≤ ‖C₂'.center‖ := by
      obtain ⟨z_near, hz_near, hdist_near⟩ :=
        (exists_boundary_points_along_ray C₂' hC₂'.1.le 0).2
      have hgt_near := (hC₂'_gt z_near hz_near).le
      rw [sub_zero, sub_zero] at hdist_near
      rcases le_or_gt ‖C₂'.center‖ C₂'.radius with hle | hgt
      · rw [hdist_near, abs_of_nonpos (sub_nonpos.mpr hle)] at hgt_near
        have hc₁_mem : C₁.center ∈ Metric.closedBall C₂.center C₂.radius := by
          have hc₁_im : ψ C₁.center ∈ Metric.closedBall (0 : ℂ) r₁ :=
            hC₁_cl_im.subset ⟨C₁.center, Metric.mem_closedBall_self hC₁.1.le, rfl⟩
          have hc₁_c2' : ψ C₁.center ∈ Metric.closedBall C₂'.center C₂'.radius := by
            rw [mem_closedBall_iff_norm]
            linarith [norm_sub_le (ψ C₁.center) C₂'.center, mem_closedBall_zero_iff.mp hc₁_im]
          rcases hC₂_cl_im.symm.subset hc₁_c2' with ⟨z, hz, hzw⟩
          have h1 := congrArg ψ hzw
          change psiOmegaAlpha 1 α (psiOmegaAlpha 1 α z) =
            psiOmegaAlpha 1 α (psiOmegaAlpha 1 α C₁.center) at h1
          rw [psiOmegaAlpha_one_involutive hα (Metric.ball_subset_closedBall
                (closedBall_subset_ball_zero_one hC₁ (Metric.mem_closedBall_self hC₁.1.le))),
              psiOmegaAlpha_one_involutive hα (Metric.ball_subset_closedBall
                (closedBall_subset_ball_zero_one hC₂ hz))] at h1
          exact h1 ▸ hz
        have hmem := mem_closedBall_iff_norm.mp hc₁_mem
        linarith [hC₁.1]
      · rw [hdist_near, abs_of_pos (sub_pos.mpr hgt)] at hgt_near; linarith
    obtain ⟨C₂''_raw, hC₂''_raw_pos, _, _, hC₂''_fwd, hC₂''_bwd⟩ :=
      exists_sphere_inv_conj C₂' hC₂'.1 hr₁.1 hC₂'_out
    let C₂'' : EuclideanGeometry.Sphere ℂ :=
      ⟨(r₁ : ℂ) * C₂''_raw.center, r₁ * C₂''_raw.radius⟩
    have hC₂''_pos : 0 < C₂''.radius := mul_pos hr₁.1 hC₂''_raw_pos
    have hC₂''_im : (C₂'' : Set ℂ) =
        (fun w : ℂ ↦ ((r₁ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ w)⁻¹) '' (C₂' : Set ℂ) := by
      ext ζ
      change ζ ∈ Metric.sphere C₂''.center C₂''.radius ↔ _
      simp only [Set.mem_image, mem_sphere_iff_norm]; constructor
      · intro hζ; dsimp [C₂''] at hζ
        have hr₁_ne' : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.1.ne'
        have hζ_raw : ζ / (r₁ : ℂ) ∈ (C₂''_raw : Set ℂ) := by
          change ζ / (r₁ : ℂ) ∈ Metric.sphere C₂''_raw.center C₂''_raw.radius
          rw [mem_sphere_iff_norm,
            show ζ / (r₁ : ℂ) - C₂''_raw.center = (ζ - (r₁ : ℂ) * C₂''_raw.center) / (r₁ : ℂ) by
              field_simp [hr₁_ne'],
            norm_div, Complex.norm_of_nonneg hr₁.1.le, div_eq_iff hr₁.1.ne', hζ]; ring
        obtain ⟨hraw_ne, hw_mem⟩ := hC₂''_bwd _ hζ_raw
        refine ⟨(r₁ : ℂ) / starRingEnd ℂ (ζ / (r₁ : ℂ)), mem_sphere_iff_norm.mp hw_mem, ?_⟩
        simp only [map_div₀, Complex.conj_ofReal, Complex.conj_conj]
        push_cast; field_simp [hr₁_ne', hraw_ne]
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨hw_ne, hmem⟩ := hC₂''_fwd w (mem_sphere_iff_norm.mpr hw)
        have h1 := mem_sphere_iff_norm.mp hmem
        have h2 : ‖((r₁ : ℂ) / starRingEnd ℂ w - C₂''_raw.center) * (r₁ : ℂ)‖ =
            r₁ * C₂''_raw.radius := by
          rw [norm_mul, Complex.norm_of_nonneg hr₁.1.le, h1, mul_comm]
        convert h2 using 2; dsimp [C₂'']; push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hr₁.1.ne', hw_ne]
    obtain ⟨c, hc⟩ := eq_const_mul_of_blaschke_param_on_reflected_circle hf₁_an hg₁_an hr₁ hC₂'
      hC₂''_pos (fun w hw ↦ (hC₂'_gt w hw).le) hC₂''_im
      (fun w hw ↦ hnorm _ (Or.inr (hC₂'_im.subset (Set.mem_image_of_mem _ hw))))
      u₁ u₂ hA₁ hA₂ hparam fun hB_c2'' ↦ by
        obtain ⟨F₁, hF₁_ball, hF₁_bdry⟩ := exists_diskHardyOne_of_continuousOn_closedBall
          (Complex.analyticOnNhd_blaschkeProduct_closedBall u₁ hA₁).continuousOn
          ((Complex.analyticOnNhd_blaschkeProduct_closedBall u₁ hA₁).mono
            Metric.ball_subset_closedBall).differentiableOn
        obtain ⟨G₁, hG₁_ball, hG₁_bdry⟩ := exists_diskHardyOne_of_continuousOn_closedBall
          (Complex.analyticOnNhd_blaschkeProduct_closedBall u₂ hA₂).continuousOn
          ((Complex.analyticOnNhd_blaschkeProduct_closedBall u₂ hA₂).mono
            Metric.ball_subset_closedBall).differentiableOn
        have hbdry : ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
            ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ F₁ : AddCircle (1 : ℝ) → ℂ) θ‖ =
              ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ G₁ : AddCircle (1 : ℝ) → ℂ) θ‖ := by
          filter_upwards [hF₁_bdry, hG₁_bdry] with θ hFθ hGθ
          have hch : PolydiscHardyCore.circleChar θ ∈ Metric.sphere (0 : ℂ) 1 :=
            mem_sphere_zero_iff_norm.mpr (PolydiscHardyCore.norm_circleChar θ)
          rw [hFθ, hGθ, Complex.norm_blaschkeProduct_eq_one u₁ hA₁ hch,
            Complex.norm_blaschkeProduct_eq_one u₂ hA₂ hch]
        let C₃ : EuclideanGeometry.Sphere ℂ :=
          ⟨C₂''.center / (r₁ : ℂ), C₂''.radius / r₁⟩
        have hC₃ : SphereContainedInUnitDisc C₃ := by
          refine ⟨div_pos hC₂''_pos hr₁.1, ?_⟩
          obtain ⟨z₀, hz₀, hdist₀⟩ := (exists_boundary_points_along_ray C₂'' hC₂''_pos.le 0).1
          have hz₀_lt : ‖z₀‖ < r₁ := by
            rcases hC₂''_im.subset hz₀ with ⟨w, hw, rfl⟩
            have hw_gt := hC₂'_gt w hw; have hw_pos : 0 < ‖w‖ := hr₁.1.trans hw_gt
            push_cast
            rw [norm_mul, Complex.norm_pow, Complex.norm_of_nonneg hr₁.1.le, norm_inv,
              Complex.norm_conj, sq, mul_assoc, mul_lt_iff_lt_one_right hr₁.1]
            exact (div_lt_one hw_pos).mpr hw_gt
          rw [sub_zero, sub_zero] at hdist₀
          dsimp [C₃]
          rw [norm_div, Complex.norm_of_nonneg hr₁.1.le, ← add_div, div_lt_one hr₁.1, add_comm]
          linarith
        obtain ⟨α₃, hα₃, r₃, hr₃, hC₃_im, _, _⟩ := exists_psiOmegaAlpha_normalize_sphere C₃ hC₃
        have hX₃_sub : (C₃ : Set ℂ) ⊆ psiOmegaAlpha 1 α₃ '' Metric.sphere (0 : ℂ) r₃ := by
          intro ξ hξ
          refine ⟨psiOmegaAlpha 1 α₃ ξ, hC₃_im.subset (Set.mem_image_of_mem _ hξ), ?_⟩
          exact psiOmegaAlpha_one_involutive hα₃
            (Metric.ball_subset_closedBall (sphere_subset_ball_zero_one hC₃ hξ))
        have hX_norm : ∀ ξ ∈ (C₃ : Set ℂ), ‖F₁ ξ‖ = ‖G₁ ξ‖ := fun ξ hξ ↦ by
          have hξ_ball := sphere_subset_ball_zero_one hC₃ hξ
          rw [hF₁_ball ξ hξ_ball, hG₁_ball ξ hξ_ball]
          have hζ_mem : (r₁ : ℂ) * ξ ∈ (C₂'' : Set ℂ) := by
            change (r₁ : ℂ) * ξ ∈ Metric.sphere C₂''.center C₂''.radius
            rw [mem_sphere_iff_norm]
            have h1 := mem_sphere_iff_norm.mp hξ; dsimp [C₃] at h1
            have h2 : ‖(ξ - C₂''.center / (r₁ : ℂ)) * (r₁ : ℂ)‖ = C₂''.radius := by
              rw [norm_mul, Complex.norm_of_nonneg hr₁.1.le, h1,
                div_mul_cancel₀ C₂''.radius hr₁.1.ne']
            convert h2 using 2
            rw [sub_mul, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr₁.1.ne')]; ring
          have h2 := hB_c2'' ((r₁ : ℂ) * ξ) hζ_mem
          rwa [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr₁.1.ne')] at h2
        obtain ⟨c, hc⟩ :=
          eq_circle_mul_of_eqOn_norm_infinite_subset_psiOmegaAlpha_sphere_diskHardyOne
          F₁ G₁ (by simp : (1 : ℂ) ∈ Metric.sphere 0 1) hα₃ hr₃ hX₃_sub (sphere_infinite C₃ hC₃.1)
          hbdry hX_norm
        refine ⟨c, fun w hw ↦ ?_⟩
        have hw_div : w / (r₁ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_div, Complex.norm_of_nonneg hr₁.1.le]
          exact (div_lt_one hr₁.1).mpr (mem_ball_zero_iff.mp hw)
        have h1 := hc (w / (r₁ : ℂ)) hw_div
        rwa [hF₁_ball _ hw_div, hG₁_ball _ hw_div] at h1
    exact ⟨(c : ℂ), Circle.norm_coe c, eq_const_mul_of_psiOmegaAlpha_one_pullback
      hf_an hg_an hα hr₁.1 fun w hw ↦ hc w (Metric.ball_subset_ball hr₁.2.le hw)⟩

/-- **Theorem 2.16 (`\label{thm:fivecases}`, Case 3 — internally tangential circles)**: If `C₁`
and `C₂` are internally tangent inside `Metric.ball (0 : ℂ) 1`, and `f, g` are holomorphic on
`Metric.ball (0 : ℂ) 1` with `‖f z‖ = ‖g z‖` on `(C₁ : Set ℂ) ∪ (C₂ : Set ℂ)`, then `f = c * g`
on `Metric.ball (0 : ℂ) 1` for some `c : ℂ` with `‖c‖ = 1`. -/
theorem eq_const_mul_of_isInternallyTangential {C₁ C₂ : EuclideanGeometry.Sphere ℂ}
    (hC₁ : SphereContainedInUnitDisc C₁) (hC₂ : 0 < C₂.radius)
    (h12 : IsInternallyTangential C₁ C₂)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hnorm : ∀ z ∈ (C₁ : Set ℂ) ∪ (C₂ : Set ℂ), ‖f z‖ = ‖g z‖) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = c * g z := by
  let f₁ : ℂ → ℂ := fun w ↦ f (C₁.center + (C₁.radius : ℂ) * w)
  let g₁ : ℂ → ℂ := fun w ↦ g (C₁.center + (C₁.radius : ℂ) * w)
  have hf₁_an := analyticOnNhd_affine_closedBall hC₁ hf
  have hg₁_an := analyticOnNhd_affine_closedBall hC₁ hg
  obtain ⟨hne12, hdist_eq⟩ := (isInternallyTangential_iff_dist_add_eq hC₂.le).mp h12
  let C₂' : EuclideanGeometry.Sphere ℂ :=
    ⟨(C₂.center - C₁.center) / (C₁.radius : ℂ), C₂.radius / C₁.radius⟩
  have hC₂'_pos : 0 < C₂'.radius := div_pos hC₂ hC₁.1
  have hnorm_sum : ‖C₂'.center‖ + C₂'.radius = 1 := by
    dsimp [C₂']
    rw [norm_div, Complex.norm_of_nonneg hC₁.1.le, ← add_div,
      div_eq_one_iff_eq hC₁.1.ne', norm_sub_rev, hdist_eq]
  have hc₂'_ne : C₂'.center ≠ 0 := by
    intro h0; dsimp [C₂'] at h0
    have hcen : C₂.center = C₁.center :=
      sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right
        (Complex.ofReal_ne_zero.mpr hC₁.1.ne'))
    have hrad : C₂.radius = C₁.radius := by
      rw [hcen, sub_self, norm_zero, zero_add] at hdist_eq; exact hdist_eq
    exact hne12 (EuclideanGeometry.Sphere.ext hcen.symm hrad.symm)
  have hρ : C₂'.radius ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hC₂'_pos, by linarith [norm_pos_iff.mpr hc₂'_ne]⟩
  let u : ℂ := C₂'.center / (‖C₂'.center‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hc₂'_ne)]
  have hu_mul : u * ((1 - C₂'.radius : ℝ) : ℂ) = C₂'.center := by
    have h1r : 1 - C₂'.radius = ‖C₂'.center‖ := by linarith
    rw [h1r]; dsimp [u]
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc₂'_ne))
  let f₂ : ℂ → ℂ := fun ζ ↦ f₁ (u * ζ); let g₂ : ℂ → ℂ := fun ζ ↦ g₁ (u * ζ)
  have hrot_maps : Set.MapsTo (fun ζ : ℂ ↦ u * ζ)
      (Metric.closedBall (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) := fun ζ hζ ↦ by
    rw [mem_closedBall_zero_iff, norm_mul, hu_norm, one_mul]; exact mem_closedBall_zero_iff.mp hζ
  have hf₂_an : AnalyticOnNhd ℂ f₂ (Metric.closedBall (0 : ℂ) 1) := fun ζ hζ ↦
    (hf₁_an _ (hrot_maps hζ)).comp (analyticAt_const.mul analyticAt_id)
  have hg₂_an : AnalyticOnNhd ℂ g₂ (Metric.closedBall (0 : ℂ) 1) := fun ζ hζ ↦
    (hg₁_an _ (hrot_maps hζ)).comp (analyticAt_const.mul analyticAt_id)
  have hsph₂ : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, ‖f₂ ζ‖ = ‖g₂ ζ‖ := fun ζ hζ ↦ by
    dsimp [f₂, g₂, f₁, g₁]; refine hnorm _ (Or.inl ?_)
    change C₁.center + (C₁.radius : ℂ) * (u * ζ) ∈ Metric.sphere C₁.center C₁.radius
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul, norm_mul,
      Complex.norm_of_nonneg hC₁.1.le, hu_norm, mem_sphere_zero_iff_norm.mp hζ,
      mul_one, mul_one]
  have htan₂ : ∀ ζ ∈ Metric.sphere ((1 - C₂'.radius : ℝ) : ℂ) C₂'.radius, ‖f₂ ζ‖ = ‖g₂ ζ‖ := by
    intro ζ hζ; dsimp [f₂, g₂, f₁, g₁]; refine hnorm _ (Or.inr ?_)
    change C₁.center + (C₁.radius : ℂ) * (u * ζ) ∈ Metric.sphere C₂.center C₂.radius
    rw [mem_sphere_iff_norm]
    have hζ1 : ‖u * ζ - C₂'.center‖ = C₂'.radius := by
      rw [← hu_mul, ← mul_sub, norm_mul, hu_norm, one_mul]; exact mem_sphere_iff_norm.mp hζ
    dsimp [C₂'] at hζ1
    have hζ2 : ‖(u * ζ - (C₂.center - C₁.center) / (C₁.radius : ℂ)) * (C₁.radius : ℂ)‖ =
        C₂.radius := by
      rw [norm_mul, Complex.norm_of_nonneg hC₁.1.le, hζ1, div_mul_cancel₀ C₂.radius hC₁.1.ne']
    convert hζ2 using 2
    rw [sub_mul, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hC₁.1.ne')]; ring
  obtain ⟨c, hc⟩ := eq_circle_mul_of_analyticOnNhd_closedBall_eqOn_norm_sphere_and_tangent
    hf₂_an hg₂_an hρ hsph₂ htan₂
  refine ⟨(c : ℂ), Circle.norm_coe c, eq_const_mul_of_affine_pullback
    (hf.analyticOnNhd isOpen_ball) (hg.analyticOnNhd isOpen_ball) hC₁ fun w hw ↦ ?_⟩
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
  have hw_ball : u⁻¹ * w ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, norm_inv, hu_norm, inv_one, one_mul]
    exact mem_ball_zero_iff.mp hw
  have h1 := hc (u⁻¹ * w) hw_ball
  dsimp [f₂, g₂] at h1
  rwa [← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul] at h1

/-- **Theorem 2.16 (`\label{thm:fivecases}`, Case 4 — externally tangential circles)**: If `C₁`
and `C₂` are externally tangent inside `Metric.ball (0 : ℂ) 1`, and `f, g` are holomorphic on
`Metric.ball (0 : ℂ) 1` with `‖f z‖ = ‖g z‖` on `(C₁ : Set ℂ) ∪ (C₂ : Set ℂ)`, then `f = c * g`
on `Metric.ball (0 : ℂ) 1` for some `c : ℂ` with `‖c‖ = 1`. -/
theorem eq_const_mul_of_isExternallyTangential {C₁ C₂ : EuclideanGeometry.Sphere ℂ}
    (hC₁ : SphereContainedInUnitDisc C₁) (hC₂ : SphereContainedInUnitDisc C₂)
    (h12 : IsExternallyTangential C₁ C₂)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hnorm : ∀ z ∈ (C₁ : Set ℂ) ∪ (C₂ : Set ℂ), ‖f z‖ = ‖g z‖) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = c * g z := by
  classical
  rcases isExternallyTangential_cases hC₂.1.le h12 with h21 | hout
  · exact eq_const_mul_of_isInternallyTangential hC₂ hC₁.1 h21 hf hg (by rwa [Set.union_comm])
  · have hf_an := hf.analyticOnNhd isOpen_ball; have hg_an := hg.analyticOnNhd isOpen_ball
    obtain ⟨α, hα, r₁, hr₁, hC₁_im, _, hC₁_cl_im⟩ := exists_psiOmegaAlpha_normalize_sphere C₁ hC₁
    let ψ := psiOmegaAlpha 1 α
    have hψ_an : AnalyticOnNhd ℂ ψ (Metric.ball (0 : ℂ) 1) :=
      (analyticOnNhd_psiOmegaAlpha_closedBall 1 hα).mono Metric.ball_subset_closedBall
    let f₁ : ℂ → ℂ := fun w ↦ f (ψ w); let g₁ : ℂ → ℂ := fun w ↦ g (ψ w)
    have hf₁_an : AnalyticOnNhd ℂ f₁ (Metric.ball (0 : ℂ) 1) := fun w hw ↦
      (hf_an _ (mapsTo_psiOmegaAlpha_ball (by simp) hα hw)).comp (hψ_an w hw)
    have hg₁_an : AnalyticOnNhd ℂ g₁ (Metric.ball (0 : ℂ) 1) := fun w hw ↦
      (hg_an _ (mapsTo_psiOmegaAlpha_ball (by simp) hα hw)).comp (hψ_an w hw)
    obtain ⟨u₁, u₂, A₁, A₂, hA₁, hA₂, _, hparam⟩ := exists_blaschkeProduct_param_on_closedBall
      hf₁_an hg₁_an hr₁ fun w hw ↦ by
        rcases hC₁_im.symm.subset hw with ⟨z, hz, rfl⟩
        refine hnorm _ (Or.inl ?_)
        change psiOmegaAlpha 1 α (psiOmegaAlpha 1 α z) ∈ (C₁ : Set ℂ)
        rwa [psiOmegaAlpha_one_involutive hα
          (Metric.ball_subset_closedBall (sphere_subset_ball_zero_one hC₁ hz))]
    obtain ⟨C₂', hC₂', hC₂_im, _, hC₂_cl_im⟩ := exists_sphere_image_psiOmegaAlpha_one C₂ hC₂ hα
    have hC₂'_im : ψ '' (C₂' : Set ℂ) = (C₂ : Set ℂ) := by
      ext z; simp only [Set.mem_image, ← hC₂_im, ψ]
      refine ⟨?_, fun hz ↦ ⟨psiOmegaAlpha 1 α z, ⟨z, hz, rfl⟩,
        psiOmegaAlpha_one_involutive hα
          (Metric.ball_subset_closedBall (sphere_subset_ball_zero_one hC₂ hz))⟩⟩
      rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rwa [psiOmegaAlpha_one_involutive hα
        (Metric.ball_subset_closedBall (sphere_subset_ball_zero_one hC₂ hw))]
    have hψ_cl : ∀ w ∈ Metric.closedBall (0 : ℂ) r₁,
        ψ w ∈ Metric.closedBall C₁.center C₁.radius := fun w hw ↦ by
      rcases hC₁_cl_im.symm.subset hw with ⟨z, hz, hzw⟩
      rw [← hzw]
      change psiOmegaAlpha 1 α (psiOmegaAlpha 1 α z) ∈ Metric.closedBall C₁.center C₁.radius
      rwa [psiOmegaAlpha_one_involutive hα
        (Metric.ball_subset_closedBall (closedBall_subset_ball_zero_one hC₁ hz))]
    obtain ⟨z_far, hz_far_c2, hz_far_dist⟩ :=
      (exists_boundary_points_along_ray C₂ hC₂.1.le C₁.center).1
    have hz_far_gt : C₁.radius < ‖z_far - C₁.center‖ := by
      have hr₂ := hC₂.1
      rw [hz_far_dist, norm_sub_rev C₂.center C₁.center, hout]
      linarith
    have huniq_inter : ∀ z₁ ∈ (C₁ : Set ℂ) ∩ (C₂ : Set ℂ), ∀ z₂ ∈ (C₁ : Set ℂ) ∩ (C₂ : Set ℂ),
        z₁ = z₂ := by
      have hform : ∀ z ∈ (C₁ : Set ℂ) ∩ (C₂ : Set ℂ),
          ((C₁.radius + C₂.radius : ℝ) : ℂ) * z =
            (C₂.radius : ℂ) * C₁.center + (C₁.radius : ℂ) * C₂.center := by
        rintro z ⟨hz1, hz2⟩
        have h1 := mem_sphere_iff_norm.mp hz1
        have h2 := mem_sphere_iff_norm.mp hz2
        have hns : Complex.normSq ((C₂.radius : ℂ) * (z - C₁.center) -
            (C₁.radius : ℂ) * (C₂.center - z)) = 0 := by
          have h1s : Complex.normSq (z - C₁.center) = C₁.radius ^ 2 := by
            rw [Complex.normSq_eq_norm_sq, h1]
          have h2s : Complex.normSq (C₂.center - z) = C₂.radius ^ 2 := by
            rw [Complex.normSq_eq_norm_sq, norm_sub_rev, h2]
          have h12s : Complex.normSq ((z - C₁.center) + (C₂.center - z)) =
              (C₁.radius + C₂.radius) ^ 2 := by
            rw [sub_add_sub_cancel', Complex.normSq_eq_norm_sq, norm_sub_rev, hout]
          set r₁' := C₁.radius; set r₂' := C₂.radius
          simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
            Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, add_zero] at h1s h2s h12s ⊢
          have hsq_re : 0 ≤ (r₂' * (z.re - C₁.center.re) - r₁' * (C₂.center.re - z.re)) ^ 2 :=
            sq_nonneg _
          have hsq_im : 0 ≤ (r₂' * (z.im - C₁.center.im) - r₁' * (C₂.center.im - z.im)) ^ 2 :=
            sq_nonneg _
          nlinarith
        have heq0 : (C₂.radius : ℂ) * (z - C₁.center) - (C₁.radius : ℂ) * (C₂.center - z) = 0 :=
          Complex.normSq_eq_zero.mp hns
        push_cast; linear_combination heq0
      intro z₁ hz₁ z₂ hz₂
      have hne_sum : ((C₁.radius + C₂.radius : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by linarith [hC₁.1, hC₂.1])
      exact mul_left_cancel₀ hne_sum ((hform z₁ hz₁).trans (hform z₂ hz₂).symm)
    have hC₂'_ge : ∀ w ∈ (C₂' : Set ℂ), r₁ ≤ ‖w‖ := by
      intro w₁ hw₁; by_contra hlt₁; push Not at hlt₁
      rcases hC₂'_im.symm.subset hz_far_c2 with ⟨w₂, hw₂, hψw₂⟩
      have hgt₂ : r₁ < ‖w₂‖ := by
        by_contra hle₂; push Not at hle₂
        have hmem := mem_closedBall_iff_norm.mp (hψ_cl w₂ (mem_closedBall_zero_iff.mpr hle₂))
        rw [hψw₂] at hmem; linarith
      let dir₁ : ℂ := (w₁ - C₂'.center) / (C₂'.radius : ℂ)
      let dir₂ : ℂ := (w₂ - C₂'.center) / (C₂'.radius : ℂ)
      have hdir₁_norm : ‖dir₁‖ = 1 := by
        dsimp [dir₁]; rw [norm_div, Complex.norm_of_nonneg hC₂'.1.le,
          mem_sphere_iff_norm.mp hw₁, div_self hC₂'.1.ne']
      have hdir₂_norm : ‖dir₂‖ = 1 := by
        dsimp [dir₂]; rw [norm_div, Complex.norm_of_nonneg hC₂'.1.le,
          mem_sphere_iff_norm.mp hw₂, div_self hC₂'.1.ne']
      let θ₁ : ℝ := Complex.arg dir₁
      have hθ₁ : Complex.exp ((θ₁ : ℂ) * Complex.I) = dir₁ := by
        simpa [θ₁, hdir₁_norm] using Complex.norm_mul_exp_arg_mul_I dir₁
      let θ₂_raw : ℝ := Complex.arg dir₂
      have hθ₂_raw : Complex.exp ((θ₂_raw : ℂ) * Complex.I) = dir₂ := by
        simpa [θ₂_raw, hdir₂_norm] using Complex.norm_mul_exp_arg_mul_I dir₂
      let k : ℤ := ⌊(θ₂_raw - θ₁) / (2 * Real.pi)⌋
      let θ₂ : ℝ := θ₂_raw - (k : ℝ) * (2 * Real.pi)
      have hθ₂ : Complex.exp ((θ₂ : ℂ) * Complex.I) = dir₂ := by
        dsimp [θ₂]; push_cast
        rw [sub_mul, Complex.exp_sub, hθ₂_raw,
          show ((k : ℂ) * (2 * ↑Real.pi)) * Complex.I =
            (k : ℂ) * (2 * ↑Real.pi * Complex.I) by ring,
          Complex.exp_int_mul_two_pi_mul_I, div_one]
      have hθ_ge : θ₁ ≤ θ₂ := by
        have hk := Int.floor_le ((θ₂_raw - θ₁) / (2 * Real.pi))
        rw [le_div_iff₀ (by positivity)] at hk; dsimp [θ₂]; linarith
      have hθ_lt : θ₂ < θ₁ + 2 * Real.pi := by
        have hk := Int.lt_floor_add_one ((θ₂_raw - θ₁) / (2 * Real.pi))
        rw [div_lt_iff₀ (by positivity)] at hk; dsimp [θ₂]; linarith
      let γ : ℝ → ℂ := fun t ↦ C₂'.center + (C₂'.radius : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
      have hγ_c2' : ∀ t : ℝ, γ t ∈ (C₂' : Set ℂ) := fun t ↦ by
        change γ t ∈ Metric.sphere C₂'.center C₂'.radius
        rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul,
          Complex.norm_of_nonneg hC₂'.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hγ₁ : γ θ₁ = w₁ := by
        dsimp [γ]; rw [hθ₁]; dsimp [dir₁]
        rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hC₂'.1.ne'), add_sub_cancel]
      have hγ₂ : γ θ₂ = w₂ := by
        dsimp [γ]; rw [hθ₂]; dsimp [dir₂]
        rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hC₂'.1.ne'), add_sub_cancel]
      have hθ_gt : θ₁ < θ₂ := lt_of_le_of_ne hθ_ge fun heq ↦ by
        have hw12 : w₁ = w₂ := by rw [← hγ₁, ← hγ₂, heq]
        rw [hw12] at hlt₁; linarith
      have hγ_cont : Continuous fun t : ℝ ↦ ‖γ t‖ :=
        (continuous_const.add (continuous_const.mul
          (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))).norm
      have hr₁_mem1 : r₁ ∈ Set.Icc ((fun t : ℝ ↦ ‖γ t‖) θ₁) ((fun t : ℝ ↦ ‖γ t‖) θ₂) := by
        dsimp only; rw [hγ₁, hγ₂]; exact ⟨hlt₁.le, hgt₂.le⟩
      obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := intermediate_value_Icc hθ_gt.le hγ_cont.continuousOn hr₁_mem1
      have hγ_per : γ (θ₁ + 2 * Real.pi) = w₁ := by
        dsimp [γ]; push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]; exact hγ₁
      have hr₁_mem2 :
          r₁ ∈ Set.Icc ((fun t : ℝ ↦ ‖γ t‖) (θ₁ + 2 * Real.pi)) ((fun t : ℝ ↦ ‖γ t‖) θ₂) := by
        dsimp only; rw [hγ_per, hγ₂]; exact ⟨hlt₁.le, hgt₂.le⟩
      obtain ⟨t₂, ht₂_mem, ht₂_eq⟩ := intermediate_value_Icc' hθ_lt.le hγ_cont.continuousOn hr₁_mem2
      dsimp only at ht₁_eq ht₂_eq
      have ht₁_lt_θ₂ : t₁ < θ₂ := lt_of_le_of_ne ht₁_mem.2 fun heq ↦ by
        rw [heq, hγ₂] at ht₁_eq; linarith
      have hθ₂_lt_t₂ : θ₂ < t₂ := lt_of_le_of_ne ht₂_mem.1 fun heq ↦ by
        rw [← heq, hγ₂] at ht₂_eq; linarith
      have hp_ne : γ t₁ ≠ γ t₂ := by
        intro heq
        rcases eq_or_lt_of_le ht₂_mem.2 with ht₂_end | ht₂_lt
        · have heq1 : γ t₁ = γ θ₁ := by rw [heq, ht₂_end, hγ_per, hγ₁]
          have hexp : Complex.exp ((t₁ : ℂ) * Complex.I) = Complex.exp ((θ₁ : ℂ) * Complex.I) :=
            mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hC₂'.1.ne') (add_left_cancel heq1)
          have h1 : Complex.exp (((t₁ - θ₁ : ℝ) : ℂ) * Complex.I) =
              Complex.exp (((0 : ℝ) : ℂ) * Complex.I) := by
            push_cast; rw [sub_mul, Complex.exp_sub, hexp, div_self (Complex.exp_ne_zero _)]; simp
          obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h1
          have him := congrArg Complex.im hn
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add,
            Complex.intCast_re, Complex.intCast_im] at him
          norm_num at him
          have hn0 : n = 0 := by
            have hdiff_nn : 0 ≤ t₁ - θ₁ := sub_nonneg.mpr ht₁_mem.1
            have hdiff_lt : t₁ - θ₁ < 2 * Real.pi := by linarith
            by_contra hne
            rcases lt_or_gt_of_ne hne with hneg | hpos
            · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
              nlinarith [Real.pi_pos]
            · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
              nlinarith [Real.pi_pos]
          subst hn0; simp at him
          have ht₁_eq_θ₁ : t₁ = θ₁ := by linarith
          rw [ht₁_eq_θ₁, hγ₁] at ht₁_eq; linarith
        · have hexp : Complex.exp ((t₁ : ℂ) * Complex.I) = Complex.exp ((t₂ : ℂ) * Complex.I) :=
            mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hC₂'.1.ne') (add_left_cancel heq)
          have hexp' : Complex.exp (((t₁ - θ₁ : ℝ) : ℂ) * Complex.I) =
              Complex.exp (((t₂ - θ₁ : ℝ) : ℂ) * Complex.I) := by
            push_cast; rw [sub_mul, sub_mul, Complex.exp_sub, Complex.exp_sub, hexp]
          obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp'
          have him := congrArg Complex.im hn
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add,
            Complex.intCast_re, Complex.intCast_im, Complex.mul_re] at him
          norm_num at him
          have hn0 : n = 0 := by
            have hdiff1 : 0 < t₂ - t₁ := by linarith
            have hdiff2 : t₂ - t₁ < 2 * Real.pi := by linarith [ht₁_mem.1, ht₂_mem.2]
            by_contra hne
            rcases lt_or_gt_of_ne hne with hneg | hpos
            · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
              nlinarith [Real.pi_pos]
            · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
              nlinarith [Real.pi_pos]
          subst hn0; simp at him; linarith
      have hψ_inter : ∀ t : ℝ, ‖γ t‖ = r₁ → ψ (γ t) ∈ (C₁ : Set ℂ) ∩ (C₂ : Set ℂ) := fun t ht ↦ by
        refine ⟨?_, hC₂'_im.subset (Set.mem_image_of_mem ψ (hγ_c2' t))⟩
        rcases hC₁_im.symm.subset (mem_sphere_zero_iff_norm.mpr ht) with ⟨z, hz, hzw⟩
        rw [← hzw]; change psiOmegaAlpha 1 α (psiOmegaAlpha 1 α z) ∈ (C₁ : Set ℂ)
        rwa [psiOmegaAlpha_one_involutive hα
          (Metric.ball_subset_closedBall (sphere_subset_ball_zero_one hC₁ hz))]
      have hψ_eq := huniq_inter _ (hψ_inter t₁ ht₁_eq) _ (hψ_inter t₂ ht₂_eq)
      have hp_eq : γ t₁ = γ t₂ := by
        have h1 := congrArg ψ hψ_eq
        change psiOmegaAlpha 1 α (psiOmegaAlpha 1 α (γ t₁)) =
          psiOmegaAlpha 1 α (psiOmegaAlpha 1 α (γ t₂)) at h1
        rwa [psiOmegaAlpha_one_involutive hα (Metric.ball_subset_closedBall
              (sphere_subset_ball_zero_one hC₂' (hγ_c2' t₁))),
            psiOmegaAlpha_one_involutive hα (Metric.ball_subset_closedBall
              (sphere_subset_ball_zero_one hC₂' (hγ_c2' t₂)))] at h1
      exact hp_ne hp_eq
    have hC₂'_out : r₁ + C₂'.radius ≤ ‖C₂'.center‖ := by
      obtain ⟨z_near, hz_near, hdist_near⟩ :=
        (exists_boundary_points_along_ray C₂' hC₂'.1.le 0).2
      have hgt_near := hC₂'_ge z_near hz_near
      simp only [sub_zero] at hdist_near; rw [hdist_near] at hgt_near
      rcases le_or_gt ‖C₂'.center‖ C₂'.radius with hle | hgt
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hgt_near
        have hc₁_mem : C₁.center ∈ Metric.closedBall C₂.center C₂.radius := by
          have hc₁_im : ψ C₁.center ∈ Metric.closedBall (0 : ℂ) r₁ :=
            hC₁_cl_im.subset ⟨C₁.center, Metric.mem_closedBall_self hC₁.1.le, rfl⟩
          have hc₁_c2' : ψ C₁.center ∈ Metric.closedBall C₂'.center C₂'.radius := by
            rw [mem_closedBall_iff_norm]
            linarith [norm_sub_le (ψ C₁.center) C₂'.center, mem_closedBall_zero_iff.mp hc₁_im]
          rcases hC₂_cl_im.symm.subset hc₁_c2' with ⟨z, hz, hzw⟩
          have h1 := congrArg ψ hzw
          change psiOmegaAlpha 1 α (psiOmegaAlpha 1 α z) =
            psiOmegaAlpha 1 α (psiOmegaAlpha 1 α C₁.center) at h1
          rw [psiOmegaAlpha_one_involutive hα (Metric.ball_subset_closedBall
                (closedBall_subset_ball_zero_one hC₁ (Metric.mem_closedBall_self hC₁.1.le))),
              psiOmegaAlpha_one_involutive hα (Metric.ball_subset_closedBall
                (closedBall_subset_ball_zero_one hC₂ hz))] at h1
          exact h1 ▸ hz
        have hmem := mem_closedBall_iff_norm.mp hc₁_mem
        linarith [hC₁.1]
      · rw [abs_of_pos (sub_pos.mpr hgt)] at hgt_near; linarith
    obtain ⟨C₂''_raw, hC₂''_raw_pos, _, _, hC₂''_fwd, hC₂''_bwd⟩ :=
      exists_sphere_inv_conj C₂' hC₂'.1 hr₁.1 hC₂'_out
    let C₂'' : EuclideanGeometry.Sphere ℂ :=
      ⟨(r₁ : ℂ) * C₂''_raw.center, r₁ * C₂''_raw.radius⟩
    have hC₂''_pos : 0 < C₂''.radius := mul_pos hr₁.1 hC₂''_raw_pos
    have hC₂''_im : (C₂'' : Set ℂ) =
        (fun w : ℂ ↦ ((r₁ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ w)⁻¹) '' (C₂' : Set ℂ) := by
      ext ζ
      change ζ ∈ Metric.sphere C₂''.center C₂''.radius ↔ _
      simp only [Set.mem_image, mem_sphere_iff_norm]; constructor
      · intro hζ; dsimp [C₂''] at hζ
        have hr₁_ne' : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.1.ne'
        have hζ_raw : ζ / (r₁ : ℂ) ∈ (C₂''_raw : Set ℂ) := by
          change ζ / (r₁ : ℂ) ∈ Metric.sphere C₂''_raw.center C₂''_raw.radius
          rw [mem_sphere_iff_norm,
            show ζ / (r₁ : ℂ) - C₂''_raw.center = (ζ - (r₁ : ℂ) * C₂''_raw.center) / (r₁ : ℂ) by
              field_simp [hr₁_ne'],
            norm_div, Complex.norm_of_nonneg hr₁.1.le, div_eq_iff hr₁.1.ne', hζ]; ring
        obtain ⟨hraw_ne, hw_mem⟩ := hC₂''_bwd _ hζ_raw
        refine ⟨(r₁ : ℂ) / starRingEnd ℂ (ζ / (r₁ : ℂ)), mem_sphere_iff_norm.mp hw_mem, ?_⟩
        simp only [map_div₀, Complex.conj_ofReal, Complex.conj_conj]
        push_cast; field_simp [hr₁_ne', hraw_ne]
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨hw_ne, hmem⟩ := hC₂''_fwd w (mem_sphere_iff_norm.mpr hw)
        have h1 := mem_sphere_iff_norm.mp hmem
        have h2 : ‖((r₁ : ℂ) / starRingEnd ℂ w - C₂''_raw.center) * (r₁ : ℂ)‖ =
            r₁ * C₂''_raw.radius := by
          rw [norm_mul, Complex.norm_of_nonneg hr₁.1.le, h1, mul_comm]
        convert h2 using 2; dsimp [C₂'']; push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hr₁.1.ne', hw_ne]
    obtain ⟨c, hc⟩ := eq_const_mul_of_blaschke_param_on_reflected_circle hf₁_an hg₁_an hr₁ hC₂'
      hC₂''_pos hC₂'_ge hC₂''_im
      (fun w hw ↦ hnorm _ (Or.inr (hC₂'_im.subset (Set.mem_image_of_mem _ hw))))
      u₁ u₂ hA₁ hA₂ hparam fun hB_c2'' ↦ by
        obtain ⟨z₀, hz₀₁, hz₀₂⟩ := h12.2.2
        rcases hC₂'_im.symm.subset hz₀₂ with ⟨w₀, hw₀_c2', hψw₀⟩
        have hw₀_norm : ‖w₀‖ = r₁ := by
          have hz₀₁_im : ψ z₀ ∈ Metric.sphere (0 : ℂ) r₁ :=
            hC₁_im.subset (Set.mem_image_of_mem _ hz₀₁)
          rw [← hψw₀] at hz₀₁_im
          change psiOmegaAlpha 1 α (psiOmegaAlpha 1 α w₀) ∈ Metric.sphere (0 : ℂ) r₁ at hz₀₁_im
          rw [psiOmegaAlpha_one_involutive hα (Metric.ball_subset_closedBall
            (sphere_subset_ball_zero_one hC₂' hw₀_c2'))] at hz₀₁_im
          exact mem_sphere_zero_iff_norm.mp hz₀₁_im
        let C₃ : EuclideanGeometry.Sphere ℂ :=
          ⟨C₂''.center / (r₁ : ℂ), C₂''.radius / r₁⟩
        have hC₃_pos : 0 < C₃.radius := div_pos hC₂''_pos hr₁.1
        have hC₃_le : ∀ ξ ∈ (C₃ : Set ℂ), ‖ξ‖ ≤ 1 := by
          intro ξ hξ
          have hζ_mem : (r₁ : ℂ) * ξ ∈ (C₂'' : Set ℂ) := by
            change (r₁ : ℂ) * ξ ∈ Metric.sphere C₂''.center C₂''.radius
            rw [mem_sphere_iff_norm]
            have h1 := mem_sphere_iff_norm.mp hξ; dsimp [C₃] at h1
            have h2 : ‖(ξ - C₂''.center / (r₁ : ℂ)) * (r₁ : ℂ)‖ = C₂''.radius := by
              rw [norm_mul, Complex.norm_of_nonneg hr₁.1.le, h1,
                div_mul_cancel₀ C₂''.radius hr₁.1.ne']
            convert h2 using 2
            rw [sub_mul, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr₁.1.ne')]; ring
          rcases hC₂''_im.subset hζ_mem with ⟨w, hw, heq⟩
          have hw_ge := hC₂'_ge w hw; have hw_pos : 0 < ‖w‖ := hr₁.1.trans_le hw_ge
          have hζ_le : ‖(r₁ : ℂ) * ξ‖ ≤ r₁ := by
            rw [← heq]; push_cast
            rw [norm_mul, Complex.norm_pow, Complex.norm_of_nonneg hr₁.1.le, norm_inv,
              Complex.norm_conj, sq, mul_assoc]
            exact mul_le_of_le_one_right hr₁.1.le ((div_le_one hw_pos).mpr hw_ge)
          rw [norm_mul, Complex.norm_of_nonneg hr₁.1.le] at hζ_le
          exact (mul_le_iff_le_one_right hr₁.1).mp hζ_le
        let ξ₀ : ℂ := (((r₁ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ w₀)⁻¹) / (r₁ : ℂ)
        have hξ₀_mem : ξ₀ ∈ (C₃ : Set ℂ) ∩ Metric.sphere (0 : ℂ) 1 := by
          have hw₀_nz : w₀ ≠ 0 := norm_ne_zero_iff.mp (by linarith [hr₁.1, hw₀_norm])
          refine ⟨?_, ?_⟩
          · change ξ₀ ∈ Metric.sphere C₃.center C₃.radius
            rw [mem_sphere_iff_norm]; dsimp [ξ₀, C₃]
            rw [← sub_div, norm_div, Complex.norm_of_nonneg hr₁.1.le,
              div_eq_div_iff hr₁.1.ne' hr₁.1.ne']
            have h1 := mem_sphere_iff_norm.mp (hC₂''_im.ge (Set.mem_image_of_mem _ hw₀_c2'))
            rw [h1]
          · rw [mem_sphere_zero_iff_norm]; dsimp [ξ₀]; push_cast
            rw [norm_div, norm_mul, Complex.norm_pow,
              Complex.norm_of_nonneg hr₁.1.le, norm_inv, Complex.norm_conj, hw₀_norm]
            field_simp [hr₁.1.ne']
        have hC₃_sum : ‖C₃.center‖ + C₃.radius = 1 := by
          obtain ⟨ξ_far, hξ_far, hdist_far⟩ :=
            (exists_boundary_points_along_ray C₃ hC₃_pos.le 0).1
          have hle1 := hC₃_le ξ_far hξ_far
          simp only [sub_zero] at hdist_far
          have hge1 : 1 ≤ ‖C₃.center‖ + C₃.radius := by
            have h1 := mem_sphere_iff_norm.mp hξ₀_mem.1
            have h2 := mem_sphere_zero_iff_norm.mp hξ₀_mem.2
            have htri := norm_add_le (ξ₀ - C₃.center) C₃.center
            rw [sub_add_cancel] at htri; linarith
          linarith
        have hC₃_ne0 : C₃.center ≠ 0 := by
          intro h0
          have hr₃_one : C₃.radius = 1 := by rw [h0, norm_zero, zero_add] at hC₃_sum; exact hC₃_sum
          rcases hC₂'_im.symm.subset hz_far_c2 with ⟨w₂, hw₂, hψw₂⟩
          have hw₂_ge := hC₂'_ge w₂ hw₂; have hw₂_pos : 0 < ‖w₂‖ := hr₁.1.trans_le hw₂_ge
          have hζ₂_mem : ((r₁ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ w₂)⁻¹ ∈ (C₂'' : Set ℂ) :=
            hC₂''_im.ge (Set.mem_image_of_mem _ hw₂)
          have hξ₂_mem :
              (((r₁ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ w₂)⁻¹) / (r₁ : ℂ) ∈ (C₃ : Set ℂ) := by
            change (((r₁ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ w₂)⁻¹) / (r₁ : ℂ) ∈
              Metric.sphere C₃.center C₃.radius
            rw [mem_sphere_iff_norm, h0, sub_zero, hr₃_one, norm_div,
              Complex.norm_of_nonneg hr₁.1.le, div_eq_one_iff_eq hr₁.1.ne']
            have hC₂''0 : C₂''.center = 0 := by
              dsimp [C₃] at h0; exact (div_eq_zero_iff.mp h0).resolve_right
                (Complex.ofReal_ne_zero.mpr hr₁.1.ne')
            have hC₂''r : C₂''.radius = r₁ := by
              dsimp [C₃] at hr₃_one; exact (div_eq_one_iff_eq hr₁.1.ne').mp hr₃_one
            have h1 := mem_sphere_iff_norm.mp hζ₂_mem
            rwa [hC₂''0, sub_zero, hC₂''r] at h1
          have hξ₂_norm := mem_sphere_iff_norm.mp hξ₂_mem
          rw [h0, sub_zero, hr₃_one] at hξ₂_norm; push_cast at hξ₂_norm
          rw [norm_div, norm_mul, Complex.norm_pow,
            Complex.norm_of_nonneg hr₁.1.le, norm_inv, Complex.norm_conj] at hξ₂_norm
          have hw₂_eq_r₁ : ‖w₂‖ = r₁ := by
            field_simp [hr₁.1.ne', hw₂_pos.ne'] at hξ₂_norm; nlinarith [hr₁.1]
          have hmem := mem_closedBall_iff_norm.mp
            (hψ_cl w₂ (mem_closedBall_zero_iff.mpr hw₂_eq_r₁.le))
          rw [hψw₂] at hmem; linarith
        have hρ₃ : C₃.radius ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨hC₃_pos, by linarith [norm_pos_iff.mpr hC₃_ne0]⟩
        let u : ℂ := C₃.center / (‖C₃.center‖ : ℂ)
        have hu_norm : ‖u‖ = 1 := by
          dsimp [u]; rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _),
            div_self (norm_ne_zero_iff.mpr hC₃_ne0)]
        have hu_mul : u * ((1 - C₃.radius : ℝ) : ℂ) = C₃.center := by
          have h1r : 1 - C₃.radius = ‖C₃.center‖ := by linarith
          rw [h1r]; dsimp [u]
          exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hC₃_ne0))
        let v : Circle := ⟨u, mem_sphere_zero_iff_norm.mpr hu_norm⟩
        have hA₁_rot : Complex.IsUnitDiscBlaschkeZeros (A₁.map fun a ↦ (v⁻¹ : ℂ) * a) := by
          intro b hb; rcases Multiset.mem_map.mp hb with ⟨a, ha, rfl⟩
          rw [norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul]; exact hA₁ a ha
        have hA₂_rot : Complex.IsUnitDiscBlaschkeZeros (A₂.map fun a ↦ (v⁻¹ : ℂ) * a) := by
          intro b hb; rcases Multiset.mem_map.mp hb with ⟨a, ha, rfl⟩
          rw [norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul]; exact hA₂ a ha
        obtain ⟨c, hc⟩ := eq_circle_mul_blaschkeProduct_of_eqOn_norm_tangent_sphere
          (u₁ * v ^ A₁.card) (u₂ * v ^ A₂.card) hA₁_rot hA₂_rot hρ₃ fun η hη ↦ by
            rw [← blaschkeProduct_circle_mul, ← blaschkeProduct_circle_mul]
            have hζ_mem : (r₁ : ℂ) * ((v : ℂ) * η) ∈ (C₂'' : Set ℂ) := by
              change (r₁ : ℂ) * ((v : ℂ) * η) ∈ Metric.sphere C₂''.center C₂''.radius
              rw [mem_sphere_iff_norm]
              have h1 : ‖(v : ℂ) * η - C₃.center‖ = C₃.radius := by
                change ‖u * η - C₃.center‖ = C₃.radius
                rw [← hu_mul, ← mul_sub, norm_mul, hu_norm, one_mul]
                exact mem_sphere_iff_norm.mp hη
              dsimp [C₃] at h1
              have h2 : ‖((v : ℂ) * η - C₂''.center / (r₁ : ℂ)) * (r₁ : ℂ)‖ = C₂''.radius := by
                rw [norm_mul, Complex.norm_of_nonneg hr₁.1.le, h1,
                  div_mul_cancel₀ C₂''.radius hr₁.1.ne']
              convert h2 using 2
              rw [sub_mul, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr₁.1.ne')]; ring
            have h2 := hB_c2'' ((r₁ : ℂ) * ((v : ℂ) * η)) hζ_mem
            rwa [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr₁.1.ne')] at h2
        refine ⟨c, fun w hw ↦ ?_⟩
        have hw_div : (v⁻¹ : ℂ) * (w / (r₁ : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul, norm_div,
            Complex.norm_of_nonneg hr₁.1.le]
          exact (div_lt_one hr₁.1).mpr (mem_ball_zero_iff.mp hw)
        have h1 := hc ((v⁻¹ : ℂ) * (w / (r₁ : ℂ))) hw_div
        rw [← blaschkeProduct_circle_mul, ← blaschkeProduct_circle_mul, ← mul_assoc,
          mul_inv_cancel₀ (Circle.coe_ne_zero v), one_mul] at h1
        exact h1
    exact ⟨(c : ℂ), Circle.norm_coe c, eq_const_mul_of_psiOmegaAlpha_one_pullback
      hf_an hg_an hα hr₁.1 fun w hw ↦ hc w (Metric.ball_subset_ball hr₁.2.le hw)⟩

end TheoremFiveCasesCasesOneToFour

section TheoremFiveCasesCaseFive

/-- **Theorem 2.16 (`\label{thm:fivecases}`), Case (5) (irrational angle)**: If `C₁, C₂` are
positive-radius Euclidean circles contained in `Metric.ball (0 : ℂ) 1` and intersect at two points
at an angle `θ ∈ (0, π / 2]` with `Irrational (θ / Real.pi)`, and `f, g` are analytic on
`Metric.ball (0 : ℂ) 1` with `‖f z‖ = ‖g z‖` for all `z ∈ (C₁ : Set ℂ) ∪ (C₂ : Set ℂ)`, then
`f = c * g` on `Metric.ball (0 : ℂ) 1` for some unimodular constant `c` (`‖c‖ = 1`). -/
theorem eq_const_mul_of_areIntersectingAtAngle_irrational (f g : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1)) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    (C₁ C₂ : EuclideanGeometry.Sphere ℂ) (hC₁ : SphereContainedInUnitDisc C₁)
    (hC₂ : 0 < C₂.radius)
    (θ : ℝ) (hinter : AreIntersectingAtAngle C₁ C₂ θ) (hirr : Irrational (θ / Real.pi))
    (hnorm : ∀ z ∈ (C₁ : Set ℂ) ∪ (C₂ : Set ℂ), ‖f z‖ = ‖g z‖) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = c * g z := by
  obtain ⟨hθ_ioc, a, b, hab_ne, ha_mem, hb_mem, L₁, L₂, hL₁_sub, hL₂_sub, hseg⟩ :=
    (areIntersectingAtAngle_iff_inversion_lines hC₁.1 hC₂ θ).mp hinter
  have hθ_irrat : ∀ q : ℚ, θ ≠ (q : ℝ) * Real.pi := fun q hq ↦
    hirr ⟨q, by rw [hq, mul_div_cancel_right₀ _ Real.pi_ne_zero]⟩
  have hθ_ioo : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) :=
    ⟨hθ_ioc.1, lt_of_le_of_ne hθ_ioc.2 fun heq ↦ hθ_irrat (1 / 2 : ℚ) (by push_cast; linarith)⟩
  let p : ℂ := (b - a)⁻¹; have hp_ne : p ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hab_ne.symm)
  have hb_ball : b ∈ Metric.ball (0 : ℂ) 1 := sphere_subset_ball_zero_one hC₁ hb_mem.1
  let invMap : ℂ → ℂ := fun w ↦ a + w⁻¹
  have hinv_p : invMap p = b := by dsimp [invMap, p]; rw [inv_inv, add_sub_cancel]
  have hopen_good : IsOpen {w : ℂ | w ≠ 0 ∧ invMap w ∈ Metric.ball (0 : ℂ) 1} :=
    (continuousOn_const.add (continuousOn_inv₀.mono fun _ h ↦ h)).isOpen_inter_preimage
      isOpen_ne Metric.isOpen_ball
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen_good p ⟨hp_ne, hinv_p ▸ hb_ball⟩
  have hδ_ne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ_pos.ne'
  let φ : ℂ → ℂ := fun η ↦ invMap (p + (δ : ℂ) * η)
  have hφ_maps : ∀ η ∈ Metric.ball (0 : ℂ) 1,
      p + (δ : ℂ) * η ≠ 0 ∧ φ η ∈ Metric.ball (0 : ℂ) 1 := fun η hη ↦ hδ_sub (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hδ_pos.le]
    nlinarith [mem_ball_zero_iff.mp hη])
  have hφ_an : AnalyticOnNhd ℂ φ (Metric.ball (0 : ℂ) 1) := fun η hη ↦
    analyticAt_const.add ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).inv
      (hφ_maps η hη).1)
  let f₁ : ℂ → ℂ := f ∘ φ; let g₁ : ℂ → ℂ := g ∘ φ
  have hf₁_an : AnalyticOnNhd ℂ f₁ (Metric.ball (0 : ℂ) 1) := fun η hη ↦
    (hf _ (hφ_maps η hη).2).comp (hφ_an η hη)
  have hg₁_an : AnalyticOnNhd ℂ g₁ (Metric.ball (0 : ℂ) 1) := fun η hη ↦
    (hg _ (hφ_maps η hη).2).comp (hφ_an η hη)
  have hrescaled_seg : ∀ (M₁ M₂ : Set ℂ) (D₁ D₂ : EuclideanGeometry.Sphere ℂ),
      (D₁ : Set ℂ) ⊆ (C₁ : Set ℂ) ∪ (C₂ : Set ℂ) →
      (D₂ : Set ℂ) ⊆ (C₁ : Set ℂ) ∪ (C₂ : Set ℂ) →
      M₁ ⊆ (fun z : ℂ ↦ (z - a)⁻¹) '' ((D₁ : Set ℂ) \ {a}) →
      M₂ ⊆ (fun z : ℂ ↦ (z - a)⁻¹) '' ((D₂ : Set ℂ) \ {a}) →
      AreLineSegmentsIntersectingAtAngle M₁ M₂ p θ →
      ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = c * g z := by
    intro M₁ M₂ D₁ D₂ hD₁ hD₂ hM₁ hM₂ hM_ang
    rw [areLineSegmentsIntersectingAtAngle_iff] at hM_ang
    obtain ⟨x₁, y₁, x₂, y₂, hxy₁, hxy₂, rfl, rfl, ⟨hp₁, hp₂⟩, hcos_m⟩ := hM_ang
    let R : ℝ := max (max ‖x₁ - p‖ ‖y₁ - p‖) (max ‖x₂ - p‖ ‖y₂ - p‖) + 1
    have hR_pos : 0 < R := by
      have h0 : 0 ≤ max (max ‖x₁ - p‖ ‖y₁ - p‖) (max ‖x₂ - p‖ ‖y₂ - p‖) :=
        le_max_of_le_left (le_max_of_le_left (norm_nonneg _))
      dsimp [R]; linarith
    let τ : ℝ := min 1 ((δ / 2) / R)
    have hτ_pos : 0 < τ := lt_min zero_lt_one (div_pos (half_pos hδ_pos) hR_pos)
    have hτ_le1 : τ ≤ 1 := min_le_left _ _; have hτ_leR : τ ≤ (δ / 2) / R := min_le_right _ _
    let sc : ℂ → ℂ := fun w ↦ (w - p) / (δ : ℂ)
    let scShrink : ℂ → ℂ := fun w ↦ ((τ / δ : ℝ) : ℂ) * (w - p)
    have hseg_ball : ∀ {x y : ℂ}, ‖x - p‖ ≤ R → ‖y - p‖ ≤ R →
        segment ℝ (scShrink x) (scShrink y) ⊆ Metric.ball (0 : ℂ) 1 := by
      have hsc_ball : ∀ w : ℂ, ‖w - p‖ ≤ R → scShrink w ∈ Metric.ball (0 : ℂ) 1 := fun w hw ↦ by
        rw [mem_ball_zero_iff]; dsimp [scShrink]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos hτ_pos hδ_pos).le,
          div_mul_eq_mul_div, div_lt_one hδ_pos]
        have hmul := mul_le_mul hτ_leR hw (norm_nonneg _) (div_pos (half_pos hδ_pos) hR_pos).le
        rw [div_mul_cancel₀ _ hR_pos.ne'] at hmul; linarith
      intro _ _ hx hy; exact (convex_ball (0 : ℂ) 1).segment_subset (hsc_ball _ hx) (hsc_ball _ hy)
    have hR_bds : ‖x₁ - p‖ ≤ R ∧ ‖y₁ - p‖ ≤ R ∧ ‖x₂ - p‖ ≤ R ∧ ‖y₂ - p‖ ≤ R := by
      dsimp [R]
      have h1 := le_max_left (max ‖x₁ - p‖ ‖y₁ - p‖) (max ‖x₂ - p‖ ‖y₂ - p‖)
      have h2 := le_max_right (max ‖x₁ - p‖ ‖y₁ - p‖) (max ‖x₂ - p‖ ‖y₂ - p‖)
      exact ⟨by linarith [le_max_left ‖x₁ - p‖ ‖y₁ - p‖],
        by linarith [le_max_right ‖x₁ - p‖ ‖y₁ - p‖],
        by linarith [le_max_left ‖x₂ - p‖ ‖y₂ - p‖],
        by linarith [le_max_right ‖x₂ - p‖ ‖y₂ - p‖]⟩
    have hseg_prop : ∀ {x y : ℂ}, x ≠ y → p ∈ segment ℝ x y →
        scShrink x ≠ scShrink y ∧ 0 ∈ segment ℝ (scShrink x) (scShrink y) ∧
        (scShrink y - scShrink x) / (‖scShrink y - scShrink x‖ : ℂ) = (y - x) / (‖y - x‖ : ℂ) := by
      rintro x y hxy ⟨s, t, hs, ht, hst, hpt⟩
      have hpt' : (s : ℂ) * x + (t : ℂ) * y = p := by simpa [Complex.real_smul] using hpt
      have hsub : scShrink y - scShrink x = ((τ / δ : ℝ) : ℂ) * (y - x) := by dsimp [scShrink]; ring
      have hpos : 0 < τ / δ := div_pos hτ_pos hδ_pos
      refine ⟨fun heq ↦ hxy (sub_eq_zero.mp ((mul_eq_zero.mp
        (by rw [← hsub, heq, sub_self])).resolve_left
        (Complex.ofReal_ne_zero.mpr hpos.ne'))).symm, ⟨s, t, hs, ht, hst, ?_⟩, ?_⟩
      · simp only [scShrink, Complex.real_smul]
        have hnum : (s : ℂ) * (((τ / δ : ℝ) : ℂ) * (x - p)) +
            (t : ℂ) * (((τ / δ : ℝ) : ℂ) * (y - p)) =
            ((τ / δ : ℝ) : ℂ) * ((s : ℂ) * x + (t : ℂ) * y - ((s + t : ℝ) : ℂ) * p) := by
          push_cast; ring
        rw [hnum, hpt', hst, Complex.ofReal_one, one_mul, sub_self, mul_zero]
      · rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le,
          Complex.ofReal_mul, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]
    obtain ⟨hne1, hp1', hd1'⟩ := hseg_prop hxy₁ hp₁
    obtain ⟨hne2, hp2', hd2'⟩ := hseg_prop hxy₂ hp₂
    have hnorm_seg : ∀ {x y : ℂ} {D : EuclideanGeometry.Sphere ℂ},
        (D : Set ℂ) ⊆ (C₁ : Set ℂ) ∪ (C₂ : Set ℂ) →
        segment ℝ x y ⊆ (fun z : ℂ ↦ (z - a)⁻¹) '' ((D : Set ℂ) \ {a}) →
        p ∈ segment ℝ x y →
        ∀ η ∈ segment ℝ (scShrink x) (scShrink y), ‖f₁ η‖ = ‖g₁ η‖ := by
      intro x y D hD_sub hM hp_o η ⟨u, v, _, hv0, huv, hη_eq⟩
      let w : ℂ := ((1 - τ) • p + τ • ((1 - v) • x + v • y))
      have hw_seg : w ∈ segment ℝ x y := (convex_segment x y)
        hp_o
        ((convex_segment x y) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
          (sub_nonneg.mpr (by linarith)) hv0 (sub_add_cancel 1 v))
        (sub_nonneg.mpr hτ_le1) hτ_pos.le (sub_add_cancel 1 τ)
      have hφ_eq : φ η = a + w⁻¹ := by
        rw [← hη_eq]; simp only [φ, invMap, scShrink, w, Complex.real_smul]; push_cast
        rw [show u = 1 - v by linarith]; push_cast; field_simp [hδ_ne]; ring
      obtain ⟨z, ⟨hzD, _⟩, hzw⟩ := hM hw_seg; change (z - a)⁻¹ = w at hzw
      dsimp [f₁, g₁, Function.comp_apply]; rw [hφ_eq, ← hzw, inv_inv, add_sub_cancel]
      exact hnorm z (hD_sub hzD)
    have hM_shrink : AreLineSegmentsIntersectingAtAngle
        (segment ℝ (scShrink x₁) (scShrink y₁))
        (segment ℝ (scShrink x₂) (scShrink y₂)) 0 θ := by
      rw [areLineSegmentsIntersectingAtAngle_iff]
      refine ⟨_, _, _, _, hne1, hne2, rfl, rfl, ⟨hp1', hp2'⟩, ?_⟩
      rw [hd1', hd2']; exact hcos_m
    obtain ⟨β, hβ⟩ := eq_const_mul_of_eqOn_norm_lineSegments f₁ g₁ hf₁_an hg₁_an _ _ 0 θ
      (hseg_ball hR_bds.1 hR_bds.2.1) (hseg_ball hR_bds.2.2.1 hR_bds.2.2.2) hθ_ioo hθ_irrat
      hM_shrink
      (by rintro η (hη₁ | hη₂)
          · exact hnorm_seg hD₁ hM₁ hp₁ η hη₁
          · exact hnorm_seg hD₂ hM₂ hp₂ η hη₂)
    refine ⟨(β : ℂ), Circle.norm_coe β, ?_⟩
    have hev_b : (fun z ↦ f z - (β : ℂ) * g z) =ᶠ[𝓝 b] 0 := by
      have hopen_b : IsOpen {z : ℂ | z ≠ a ∧ sc ((z - a)⁻¹) ∈ Metric.ball (0 : ℂ) 1} :=
        (((continuousOn_id.sub continuousOn_const).inv₀
          fun _ hz ↦ sub_ne_zero.mpr hz).sub continuousOn_const).div_const _
          |>.isOpen_inter_preimage isOpen_ne Metric.isOpen_ball
      have hb_in : b ∈ {z : ℂ | z ≠ a ∧ sc ((z - a)⁻¹) ∈ Metric.ball (0 : ℂ) 1} :=
        ⟨hab_ne.symm, by
          dsimp [sc, p]; rw [sub_self, zero_div]; exact Metric.mem_ball_self zero_lt_one⟩
      filter_upwards [hopen_b.mem_nhds hb_in] with z ⟨_, hsc_z⟩
      have hrel := hβ (sc ((z - a)⁻¹)) hsc_z
      have hφ_z : φ (sc ((z - a)⁻¹)) = z := by
        dsimp [φ, sc, invMap]; rw [mul_div_cancel₀ _ hδ_ne, add_sub_cancel, inv_inv, add_sub_cancel]
      dsimp [f₁, g₁, Function.comp_apply] at hrel; rw [hφ_z] at hrel; exact sub_eq_zero.mpr hrel
    have hdiff_an : AnalyticOnNhd ℂ (fun z ↦ f z - (β : ℂ) * g z) (Metric.ball 0 1) :=
      fun w hw ↦ (hf w hw).sub (analyticAt_const.mul (hg w hw))
    exact fun z hz ↦ sub_eq_zero.mp (hdiff_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected hb_ball hev_b hz)
  rcases hseg with h12 | h21
  · exact hrescaled_seg L₁ L₂ C₁ C₂ Set.subset_union_left Set.subset_union_right hL₁_sub hL₂_sub h12
  · exact hrescaled_seg L₂ L₁ C₂ C₁ Set.subset_union_right Set.subset_union_left hL₂_sub hL₁_sub h21

/-- **Theorem 2.16 (`\label{thm:fivecases}` — Chalendar & Partington)**: Let `C₁, C₂` be two
positive-radius Euclidean circles contained in `Metric.ball (0 : ℂ) 1` in any of the five
non-rational-angle configurations (internally disjoint, externally disjoint, internally tangential,
externally tangential, or intersecting at two points at an angle `θ ∈ (0, π/2]` with `θ / π`
irrational). If `f, g` are holomorphic on `Metric.ball (0 : ℂ) 1` and `‖f z‖ = ‖g z‖` on
`(C₁ : Set ℂ) ∪ (C₂ : Set ℂ)`, then there exists `c : ℂ` with `‖c‖ = 1` such that `f z = c * g z`
for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem exists_const_mul_of_fiveCases {C₁ C₂ : EuclideanGeometry.Sphere ℂ}
    (hC₁ : SphereContainedInUnitDisc C₁) (hC₂ : SphereContainedInUnitDisc C₂)
    (hconf : IsInternallyDisjoint C₁ C₂ ∨ IsExternallyDisjoint C₁ C₂ ∨
      IsInternallyTangential C₁ C₂ ∨ IsExternallyTangential C₁ C₂ ∨
      ∃ θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2),
        Irrational (θ / Real.pi) ∧ AreIntersectingAtAngle C₁ C₂ θ)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hnorm : ∀ z ∈ (C₁ : Set ℂ) ∪ (C₂ : Set ℂ), ‖f z‖ = ‖g z‖) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = c * g z := by
  rcases hconf with h1 | h2 | h3 | h4 | ⟨θ, _, hirr, h5⟩
  · exact eq_const_mul_of_isInternallyDisjoint hC₁ hC₂.1 h1 hf hg hnorm
  · exact eq_const_mul_of_isExternallyDisjoint hC₁ hC₂ h2 hf hg hnorm
  · exact eq_const_mul_of_isInternallyTangential hC₁ hC₂.1 h3 hf hg hnorm
  · exact eq_const_mul_of_isExternallyTangential hC₁ hC₂ h4 hf hg hnorm
  · exact eq_const_mul_of_areIntersectingAtAngle_irrational f g
      (hf.analyticOnNhd isOpen_ball) (hg.analyticOnNhd isOpen_ball) C₁ C₂ hC₁ hC₂.1 θ h5 hirr
      hnorm

/-- **Theorem 2.16 (`\label{thm:fivecases}`), Case (5) (sharpness counterexample for rational
angles, `phase_mar27.tex` ll. 656–663)**: The two circles `C₁, C₂` of radius `1 / 3` centered at
`± 1 / (3 * √2)` lie in `Metric.ball (0 : ℂ) 1` and intersect orthogonally (`θ = π / 2`) at
`± a` where `a = i / (3 * √2)`. The polynomials `f(z) = (z + a)^4 + i (z - a)^4` and
`g(z) = (z + a)^4 - i (z - a)^4` satisfy `‖f z‖ = ‖g z‖` on `(C₁ : Set ℂ) ∪ (C₂ : Set ℂ)`, yet
`f` is not a constant scalar multiple of `g` on `Metric.ball (0 : ℂ) 1`. -/
theorem orthogonalCirclesCounterexample :
    let s : ℝ := 1 / (3 * Real.sqrt 2)
    let C₁ : EuclideanGeometry.Sphere ℂ := ⟨(s : ℂ), 1 / 3⟩
    let C₂ : EuclideanGeometry.Sphere ℂ := ⟨-(s : ℂ), 1 / 3⟩
    let a : ℂ := (s : ℂ) * Complex.I
    let f : ℂ → ℂ := fun z ↦ (z + a) ^ 4 + Complex.I * (z - a) ^ 4
    let g : ℂ → ℂ := fun z ↦ (z + a) ^ 4 - Complex.I * (z - a) ^ 4
    SphereContainedInUnitDisc C₁ ∧ SphereContainedInUnitDisc C₂ ∧
    (C₁ : Set ℂ) ∩ (C₂ : Set ℂ) = {a, -a} ∧ AreIntersectingAtAngle C₁ C₂ (Real.pi / 2) ∧
    AnalyticOnNhd ℂ f (Metric.ball 0 1) ∧ AnalyticOnNhd ℂ g (Metric.ball 0 1) ∧
    (∀ z ∈ (C₁ : Set ℂ) ∪ (C₂ : Set ℂ), ‖f z‖ = ‖g z‖) ∧
    ¬ ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = c * g z := by
  dsimp only; set s : ℝ := 1 / (3 * Real.sqrt 2)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hs_pos : 0 < s := by positivity
  have hs_sq : s ^ 2 = 1 / 18 := by dsimp [s]; rw [div_pow, one_pow, mul_pow, hsqrt2_sq]; norm_num
  have hs_lt : s < 1 / 3 := by
    have hgt1 : 1 < Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_two
    dsimp [s]; exact div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith)
  let C₁ : EuclideanGeometry.Sphere ℂ := ⟨(s : ℂ), 1 / 3⟩
  let C₂ : EuclideanGeometry.Sphere ℂ := ⟨-(s : ℂ), 1 / 3⟩
  let a : ℂ := (s : ℂ) * Complex.I
  let f : ℂ → ℂ := fun z ↦ (z + a) ^ 4 + Complex.I * (z - a) ^ 4
  let g : ℂ → ℂ := fun z ↦ (z + a) ^ 4 - Complex.I * (z - a) ^ 4
  have hC₁_in : SphereContainedInUnitDisc C₁ := by
    refine ⟨by norm_num, ?_⟩
    dsimp [C₁]; rw [Complex.norm_of_nonneg hs_pos.le]; linarith
  have hC₂_in : SphereContainedInUnitDisc C₂ := by
    refine ⟨by norm_num, ?_⟩
    dsimp [C₂]; rw [norm_neg, Complex.norm_of_nonneg hs_pos.le]; linarith
  have hdist_c : ‖C₁.center - C₂.center‖ = 2 * s := by
    dsimp [C₁, C₂]; rw [show (s : ℂ) - -(s : ℂ) = ((2 * s : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg (by positivity)]
  refine ⟨hC₁_in, hC₂_in, ?_, ?_, by fun_prop, by fun_prop, ?_, ?_⟩
  · ext z
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hz₁, hz₂⟩
      have h1 : Complex.normSq (z - (s : ℂ)) = 1 / 9 := by
        rw [Complex.normSq_eq_norm_sq, mem_sphere_iff_norm.mp hz₁]; norm_num
      have h2 : Complex.normSq (z + (s : ℂ)) = 1 / 9 := by
        rw [Complex.normSq_eq_norm_sq, ← sub_neg_eq_add z _, mem_sphere_iff_norm.mp hz₂]; norm_num
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
        Complex.ofReal_im, sub_zero, Complex.add_re, Complex.add_im, add_zero] at h1 h2
      have hz_re : z.re = 0 :=
        mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hs_pos.ne') (by linarith)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by nlinarith : z.im ^ 2 = s ^ 2) with hpos | hneg
      · left; apply Complex.ext <;> simp [hz_re, hpos]
      · right; apply Complex.ext <;> simp [hz_re, hneg]
    · have hpm : ∀ ε : ℝ, ε ^ 2 = 1 → ‖((ε * s : ℝ) : ℂ) * Complex.I - (s : ℂ)‖ = 1 / 3 ∧
          ‖((ε * s : ℝ) : ℂ) * Complex.I - -(s : ℂ)‖ = 1 / 3 := fun ε hε ↦ by
        constructor <;> (rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply]; simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re,
          Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]; nlinarith)
      rintro (rfl | rfl)
      · simpa [a] using hpm 1 (one_pow 2)
      · simpa [a, show ((-1 * s : ℝ) : ℂ) * Complex.I = -((s : ℂ) * Complex.I) by push_cast; ring]
          using hpm (-1) neg_one_sq
  · rw [areIntersectingAtAngle_iff]; dsimp [C₁, C₂]; rw [sub_self, abs_zero]
    refine ⟨by rw [hdist_c]; positivity, by rw [hdist_c]; linarith, ⟨by positivity, le_rfl⟩, ?_⟩
    rw [Real.cos_pi_div_two, hdist_c,
      show (1 / 3 : ℝ) ^ 2 + (1 / 3 : ℝ) ^ 2 - (2 * s) ^ 2 = 0 by linarith, abs_zero, zero_div]
  · intro z hz
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    have hpoly : Complex.normSq (f z) - Complex.normSq (g z) =
        32 * s * z.re * (z.re ^ 2 + z.im ^ 2 - s ^ 2) *
          (((z.re - s) ^ 2 + z.im ^ 2 - 2 * s ^ 2) * ((z.re + s) ^ 2 + z.im ^ 2 - 2 * s ^ 2)) := by
      simp only [f, g, a, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, pow_succ, pow_zero]; ring
    have hfac0 : ((z.re - s) ^ 2 + z.im ^ 2 - 2 * s ^ 2) *
        ((z.re + s) ^ 2 + z.im ^ 2 - 2 * s ^ 2) = 0 := by
      rcases hz with hz₁ | hz₂
      · have h1 : Complex.normSq (z - (s : ℂ)) = 1 / 9 := by
          rw [Complex.normSq_eq_norm_sq, mem_sphere_iff_norm.mp hz₁]; norm_num
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
          Complex.ofReal_im, sub_zero] at h1
        rw [show (z.re - s) ^ 2 + z.im ^ 2 - 2 * s ^ 2 = 0 by linarith, zero_mul]
      · have h2 : Complex.normSq (z + (s : ℂ)) = 1 / 9 := by
          rw [Complex.normSq_eq_norm_sq, ← sub_neg_eq_add z _, mem_sphere_iff_norm.mp hz₂]
          norm_num
        simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.add_im,
          Complex.ofReal_im, add_zero] at h2
        rw [show (z.re + s) ^ 2 + z.im ^ 2 - 2 * s ^ 2 = 0 by linarith, mul_zero]
    linarith [show Complex.normSq (f z) - Complex.normSq (g z) = 0 by rw [hpoly, hfac0, mul_zero]]
  · rintro ⟨c, hc⟩
    have ha_ball : a ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; dsimp [a]
      rw [norm_mul, Complex.norm_of_nonneg hs_pos.le, Complex.norm_I, mul_one]; linarith
    have ha_eq := hc a ha_ball; have h0_eq := hc 0 (Metric.mem_ball_self zero_lt_one)
    have ha_ne : a ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hs_pos.ne') Complex.I_ne_zero
    have hc1 : c = 1 := by
      change (a + a) ^ 4 + Complex.I * (a - a) ^ 4 =
        c * ((a + a) ^ 4 - Complex.I * (a - a) ^ 4) at ha_eq
      rw [sub_self, zero_pow (by norm_num : 4 ≠ 0), mul_zero, add_zero, sub_zero] at ha_eq
      have ha2_ne : (a + a) ^ 4 ≠ 0 := by
        rw [show a + a = 2 * a by ring]; exact pow_ne_zero 4 (mul_ne_zero two_ne_zero ha_ne)
      exact mul_right_cancel₀ ha2_ne (ha_eq.symm.trans (one_mul _).symm)
    rw [hc1, one_mul] at h0_eq
    change (0 + a) ^ 4 + Complex.I * (0 - a) ^ 4 = (0 + a) ^ 4 - Complex.I * (0 - a) ^ 4 at h0_eq
    rw [zero_add, zero_sub, (by decide : Even 4).neg_pow] at h0_eq
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (pow_ne_zero 4 ha_ne)
      (by linear_combination h0_eq)

/-- **Theorem 2.16 (`\label{thm:fivecases}`), Case (5) (general rational-angle sharpness,
`phase_mar27.tex` ll. 612–614, 656–662)**: For any `p q : ℕ` with `0 < p` and `2 * p ≤ q`, setting
`θ = (p / q) * π ∈ (0, π / 2]` and `φ = θ / 2`, the circles `C₁, C₂` of radius `1 / 3` centered at
`± (1 / 3) * cos φ` lie strictly inside `Metric.ball (0 : ℂ) 1` and intersect at `± a`
(`a = ((1 / 3) * sin φ) * i`) at angle `θ`. The polynomials
`f(z) = (exp(-i * φ) * (z + a))^(2 * q) + i * (z - a)^(2 * q)` and
`g(z) = (exp(-i * φ) * (z + a))^(2 * q) - i * (z - a)^(2 * q)` are entire (hence analytic on
`Metric.ball (0 : ℂ) 1`) and satisfy `‖f z‖ = ‖g z‖` everywhere on `(C₁ : Set ℂ) ∪ (C₂ : Set ℂ)`,
yet `f` is not a constant scalar multiple of `g` on `Metric.ball (0 : ℂ) 1`. -/
theorem rationalAngleCounterexample_twoCircles (p q : ℕ) (hp : 0 < p) (hpq : 2 * p ≤ q) :
    let θ : ℝ := (p : ℝ) / (q : ℝ) * Real.pi
    let φ : ℝ := θ / 2
    let c : ℝ := (1 / 3 : ℝ) * Real.cos φ
    let s : ℝ := (1 / 3 : ℝ) * Real.sin φ
    let C₁ : EuclideanGeometry.Sphere ℂ := ⟨(c : ℂ), 1 / 3⟩
    let C₂ : EuclideanGeometry.Sphere ℂ := ⟨-(c : ℂ), 1 / 3⟩
    let a : ℂ := (s : ℂ) * Complex.I
    let u : ℂ := Complex.exp (-((φ : ℂ) * Complex.I))
    let f : ℂ → ℂ := fun z ↦ (u * (z + a)) ^ (2 * q) + Complex.I * (z - a) ^ (2 * q)
    let g : ℂ → ℂ := fun z ↦ (u * (z + a)) ^ (2 * q) - Complex.I * (z - a) ^ (2 * q)
    SphereContainedInUnitDisc C₁ ∧ SphereContainedInUnitDisc C₂ ∧
    (C₁ : Set ℂ) ∩ (C₂ : Set ℂ) = {a, -a} ∧
    θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) ∧ AreIntersectingAtAngle C₁ C₂ θ ∧
    AnalyticOnNhd ℂ f (Metric.ball 0 1) ∧ AnalyticOnNhd ℂ g (Metric.ball 0 1) ∧
    (∀ z ∈ (C₁ : Set ℂ) ∪ (C₂ : Set ℂ), ‖f z‖ = ‖g z‖) ∧
    ¬ ∃ β : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = β * g z := by
  dsimp only
  set θ : ℝ := (p : ℝ) / (q : ℝ) * Real.pi
  set φ : ℝ := θ / 2
  set c : ℝ := (1 / 3 : ℝ) * Real.cos φ
  set s : ℝ := (1 / 3 : ℝ) * Real.sin φ
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hθ_pos : 0 < θ := mul_pos (div_pos (Nat.cast_pos.mpr hp) hq_pos) Real.pi_pos
  have hθ_le : θ ≤ Real.pi / 2 := by
    dsimp [θ]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hq_pos zero_lt_two]
    have hpq_r : (2 : ℝ) * (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
    nlinarith [Real.pi_pos]
  have hφ_pos : 0 < φ := half_pos hθ_pos
  have hφ_le : φ ≤ Real.pi / 4 := by dsimp [φ]; linarith
  have hφ_lt_pi : φ < Real.pi := by linarith [Real.pi_pos]
  have hφ_lt_half : φ < Real.pi / 2 := by linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt_pi
  have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ_lt_half⟩
  have hsc_sq : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hcos_lt : Real.cos φ < 1 := by nlinarith [sq_pos_of_pos hsin_pos]
  have hc_pos : 0 < c := mul_pos (by norm_num) hcos_pos
  have hc_lt : c < 1 / 3 := by dsimp [c]; nlinarith
  have hs_pos : 0 < s := mul_pos (by norm_num) hsin_pos
  have hs_lt : s < 1 / 3 := by
    have hsin_le : Real.sin φ ≤ 1 := Real.sin_le_one φ
    have hsin_lt : Real.sin φ < 1 := by nlinarith [sq_pos_of_pos hcos_pos]
    dsimp [s]; nlinarith
  have hcs_sq : c ^ 2 + s ^ 2 = 1 / 9 := by
    dsimp [c, s]; linear_combination (1 / 9 : ℝ) * hsc_sq
  let C₁ : EuclideanGeometry.Sphere ℂ := ⟨(c : ℂ), 1 / 3⟩
  let C₂ : EuclideanGeometry.Sphere ℂ := ⟨-(c : ℂ), 1 / 3⟩
  let a : ℂ := (s : ℂ) * Complex.I
  let u : ℂ := Complex.exp (-((φ : ℂ) * Complex.I))
  let f : ℂ → ℂ := fun z ↦ (u * (z + a)) ^ (2 * q) + Complex.I * (z - a) ^ (2 * q)
  let g : ℂ → ℂ := fun z ↦ (u * (z + a)) ^ (2 * q) - Complex.I * (z - a) ^ (2 * q)
  have hC₁_in : SphereContainedInUnitDisc C₁ := by
    refine ⟨by norm_num, ?_⟩
    dsimp [C₁]; rw [Complex.norm_of_nonneg hc_pos.le]; linarith
  have hC₂_in : SphereContainedInUnitDisc C₂ := by
    refine ⟨by norm_num, ?_⟩
    dsimp [C₂]; rw [norm_neg, Complex.norm_of_nonneg hc_pos.le]; linarith
  have hdist_c : ‖C₁.center - C₂.center‖ = 2 * c := by
    dsimp [C₁, C₂]; rw [show (c : ℂ) - -(c : ℂ) = ((2 * c : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg (by positivity)]
  refine ⟨hC₁_in, hC₂_in, ?_, ⟨hθ_pos, hθ_le⟩, ?_, by fun_prop, by fun_prop, ?_, ?_⟩
  · ext z
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hz₁, hz₂⟩
      have h1 : Complex.normSq (z - (c : ℂ)) = 1 / 9 := by
        rw [Complex.normSq_eq_norm_sq, mem_sphere_iff_norm.mp hz₁]; norm_num
      have h2 : Complex.normSq (z + (c : ℂ)) = 1 / 9 := by
        rw [Complex.normSq_eq_norm_sq, ← sub_neg_eq_add z _, mem_sphere_iff_norm.mp hz₂]; norm_num
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
        Complex.ofReal_im, sub_zero, Complex.add_re, Complex.add_im, add_zero] at h1 h2
      have hz_re : z.re = 0 :=
        mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hc_pos.ne') (by linarith)
      have hz_im_sq : z.im ^ 2 = s ^ 2 := by rw [hz_re] at h1; nlinarith [h1, hcs_sq]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz_im_sq with hpos | hneg
      · left; apply Complex.ext <;> simp [hz_re, hpos]
      · right; apply Complex.ext <;> simp [hz_re, hneg]
    · have hpm : ∀ ε : ℝ, ε ^ 2 = 1 →
          ‖((ε * s : ℝ) : ℂ) * Complex.I - (c : ℂ)‖ = 1 / 3 ∧
            ‖((ε * s : ℝ) : ℂ) * Complex.I - -(c : ℂ)‖ = 1 / 3 := fun ε hε ↦ by
        constructor <;> (rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply]; simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re,
          Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]; nlinarith)
      rintro (rfl | rfl)
      · simpa [a] using hpm 1 (one_pow 2)
      · simpa [a, show ((-1 * s : ℝ) : ℂ) * Complex.I = -((s : ℂ) * Complex.I) by push_cast; ring]
          using hpm (-1) neg_one_sq
  · rw [areIntersectingAtAngle_iff]; dsimp [C₁, C₂]; rw [sub_self, abs_zero]
    refine ⟨by rw [hdist_c]; positivity, by rw [hdist_c]; linarith, ⟨hθ_pos, hθ_le⟩, ?_⟩
    have hcos_2φ : Real.cos θ = 2 * Real.cos φ ^ 2 - 1 := by
      rw [show θ = 2 * φ by dsimp [φ]; ring, Real.cos_two_mul]
    have hcos_nn : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ_le⟩
    rw [hdist_c]
    have hnum : (1 / 3 : ℝ) ^ 2 + (1 / 3 : ℝ) ^ 2 - (2 * c) ^ 2 = -((2 / 9 : ℝ) * Real.cos θ) := by
      dsimp [c]; linear_combination (2 / 9 : ℝ) * hcos_2φ
    rw [hnum, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 9),
      abs_of_nonneg hcos_nn]
    ring
  · intro z hz
    change ‖f z‖ = ‖g z‖
    by_cases hza : z = a
    · subst hza
      have h2q : 2 * q ≠ 0 := by omega
      dsimp only [f, g]
      rw [sub_self, zero_pow h2q, mul_zero, add_zero, sub_zero]
    · have hza_ne : z - a ≠ 0 := sub_ne_zero.mpr hza
      set w : ℂ := u * ((z + a) / (z - a))
      have hw_mul : u * (z + a) = w * (z - a) := by
        dsimp [w]; field_simp [hza_ne]
      have hf_eq : f z = (w ^ (2 * q) + Complex.I) * (z - a) ^ (2 * q) := by
        dsimp [f]; rw [hw_mul, mul_pow]; ring
      have hg_eq : g z = (w ^ (2 * q) - Complex.I) * (z - a) ^ (2 * q) := by
        dsimp [g]; rw [hw_mul, mul_pow]; ring
      have hprod_re : ∀ ε : ℝ, ε ^ 2 = 1 →
          ‖z - ((ε * c : ℝ) : ℂ)‖ = 1 / 3 →
          (z + a) * starRingEnd ℂ (z - a) =
            ((2 * z.re / 3 : ℝ) : ℂ) *
              (((ε * Real.cos φ : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ) * Complex.I) := by
        intro ε hε hzn
        have hns : Complex.normSq (z - ((ε * c : ℝ) : ℂ)) = 1 / 9 := by
          rw [Complex.normSq_eq_norm_sq, hzn]; norm_num
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
          Complex.ofReal_im, sub_zero] at hns
        have hzz : z.re ^ 2 + z.im ^ 2 - s ^ 2 = 2 * ε * c * z.re := by
          linear_combination hns - hcs_sq - c ^ 2 * hε
        have hconj_za : starRingEnd ℂ (z - a) = starRingEnd ℂ z + a := by
          rw [map_sub]; dsimp [a]; rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
        have heq_id : (z + a) * starRingEnd ℂ (z - a) =
            (((z.re ^ 2 + z.im ^ 2 - s ^ 2 : ℝ) : ℂ) +
              ((2 * s * z.re : ℝ) : ℂ) * Complex.I) := by
          rw [hconj_za]
          have hnorm_z : z * starRingEnd ℂ z = ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_apply]; push_cast; ring
          have ha_sq : a ^ 2 = -((s ^ 2 : ℝ) : ℂ) := by
            dsimp [a]; rw [mul_pow, Complex.I_sq]; push_cast; ring
          have hadd_z : z + starRingEnd ℂ z = ((2 * z.re : ℝ) : ℂ) := by
            rw [Complex.add_conj]
          calc (z + a) * (starRingEnd ℂ z + a)
              = z * starRingEnd ℂ z + a ^ 2 + a * (z + starRingEnd ℂ z) := by ring
            _ = ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) + -((s ^ 2 : ℝ) : ℂ) +
                  ((s : ℂ) * Complex.I) * ((2 * z.re : ℝ) : ℂ) := by
                rw [hnorm_z, ha_sq, hadd_z]
            _ = (((z.re ^ 2 + z.im ^ 2 - s ^ 2 : ℝ) : ℂ) +
                  ((2 * s * z.re : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        rw [heq_id, hzz]; dsimp [c, s]; push_cast; ring
      have hw_pow_im : (w ^ (2 * q)).im = 0 := by
        have hdiv_conj : (z + a) / (z - a) =
            ((z + a) * starRingEnd ℂ (z - a)) / ((Complex.normSq (z - a) : ℝ) : ℂ) := by
          have hns_pos : (Complex.normSq (z - a) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hza_ne).ne'
          rw [div_eq_div_iff hza_ne hns_pos]
          calc (z + a) * ((Complex.normSq (z - a) : ℝ) : ℂ)
              = (z + a) * ((z - a) * starRingEnd ℂ (z - a)) := by rw [Complex.mul_conj]
            _ = (z + a) * starRingEnd ℂ (z - a) * (z - a) := by ring
        rcases hz with hz₁ | hz₂
        · have hzn : ‖z - ((1 * c : ℝ) : ℂ)‖ = 1 / 3 := by
            simpa using mem_sphere_iff_norm.mp hz₁
          have hp := hprod_re 1 (one_pow 2) hzn
          have hexp : (((1 * Real.cos φ : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ) * Complex.I) =
              Complex.exp ((φ : ℂ) * Complex.I) := by
            rw [one_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          have hw_real : w = (((2 * z.re / (3 * Complex.normSq (z - a)) : ℝ) : ℂ)) := by
            dsimp [w, u]; rw [hdiv_conj, hp, hexp]
            have hcancel : Complex.exp (-((φ : ℂ) * Complex.I)) *
                (((2 * z.re / 3 : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) /
                  ((Complex.normSq (z - a) : ℝ) : ℂ)) =
                ((2 * z.re / 3 : ℝ) : ℂ) / ((Complex.normSq (z - a) : ℝ) : ℂ) *
                  (Complex.exp (-((φ : ℂ) * Complex.I)) * Complex.exp ((φ : ℂ) * Complex.I)) := by
              ring
            rw [hcancel, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
            push_cast; ring
          rw [hw_real, ← Complex.ofReal_pow, Complex.ofReal_im]
        · have hzn : ‖z - ((-1 * c : ℝ) : ℂ)‖ = 1 / 3 := by
            have hmem := mem_sphere_iff_norm.mp hz₂
            simpa [C₂, show ((-1 * c : ℝ) : ℂ) = -(c : ℂ) by push_cast; ring] using hmem
          have hp := hprod_re (-1) neg_one_sq hzn
          have hexp : ((((-1) * Real.cos φ : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ) * Complex.I) =
              -Complex.exp (-((φ : ℂ) * Complex.I)) := by
            rw [show -((φ : ℂ) * Complex.I) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
              Real.cos_neg, Real.sin_neg]
            push_cast; ring
          have hw_rot : w = (((-(2 * z.re / (3 * Complex.normSq (z - a))) : ℝ) : ℂ)) *
              Complex.exp (-((θ : ℂ) * Complex.I)) := by
            dsimp [w, u]; rw [hdiv_conj, hp, hexp]
            have hprod_exp :
                Complex.exp (-((φ : ℂ) * Complex.I)) * (-Complex.exp (-((φ : ℂ) * Complex.I))) =
                  -Complex.exp (-((θ : ℂ) * Complex.I)) := by
              rw [mul_neg, ← Complex.exp_add]
              congr 2; dsimp [φ]; push_cast; ring
            calc Complex.exp (-((φ : ℂ) * Complex.I)) *
                  (((2 * z.re / 3 : ℝ) : ℂ) * (-Complex.exp (-((φ : ℂ) * Complex.I))) /
                    ((Complex.normSq (z - a) : ℝ) : ℂ))
                = (((2 * z.re / 3 : ℝ) : ℂ) / ((Complex.normSq (z - a) : ℝ) : ℂ)) *
                    (Complex.exp (-((φ : ℂ) * Complex.I)) *
                      (-Complex.exp (-((φ : ℂ) * Complex.I)))) := by ring
              _ = (((-(2 * z.re / (3 * Complex.normSq (z - a))) : ℝ) : ℂ)) *
                    Complex.exp (-((θ : ℂ) * Complex.I)) := by
                  rw [hprod_exp]; push_cast; ring
          rw [hw_rot, mul_pow, ← Complex.exp_nat_mul]
          have h2qθ : ((2 * q : ℕ) : ℂ) * -((θ : ℂ) * Complex.I) =
              ((-p : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
            dsimp [θ]; push_cast
            have hq_c : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hq_c]
          rw [h2qθ, Complex.exp_int_mul_two_pi_mul_I, mul_one, ← Complex.ofReal_pow,
            Complex.ofReal_im]
      have hconj : starRingEnd ℂ (w ^ (2 * q) - Complex.I) = w ^ (2 * q) + Complex.I := by
        rw [map_sub, Complex.conj_I, sub_neg_eq_add]
        congr 1; apply Complex.ext
        · rw [Complex.conj_re]
        · rw [Complex.conj_im, hw_pow_im, neg_zero]
      rw [hf_eq, hg_eq, norm_mul, norm_mul, ← hconj, Complex.norm_conj]
  · rintro ⟨β, hβ⟩
    have ha_ball : a ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; dsimp [a]
      rw [norm_mul, Complex.norm_of_nonneg hs_pos.le, Complex.norm_I, mul_one]; linarith
    have hna_ball : -a ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [mem_ball_zero_iff, norm_neg] using ha_ball
    have ha_ne : a ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hs_pos.ne') Complex.I_ne_zero
    have h2q_ne : 2 * q ≠ 0 := by omega
    have ha_eq : f a = β * g a := hβ a ha_ball
    have hna_eq : f (-a) = β * g (-a) := hβ (-a) hna_ball
    have hβ1 : β = 1 := by
      have hfa : f a = (u * (2 * a)) ^ (2 * q) := by
        dsimp [f]; rw [sub_self, zero_pow h2q_ne, mul_zero, add_zero, show a + a = 2 * a by ring]
      have hga : g a = (u * (2 * a)) ^ (2 * q) := by
        dsimp [g]; rw [sub_self, zero_pow h2q_ne, mul_zero, sub_zero, show a + a = 2 * a by ring]
      have hpa_ne : (u * (2 * a)) ^ (2 * q) ≠ 0 :=
        pow_ne_zero _ (mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero two_ne_zero ha_ne))
      rw [hfa, hga] at ha_eq
      exact mul_right_cancel₀ hpa_ne (ha_eq.symm.trans (one_mul _).symm)
    rw [hβ1, one_mul] at hna_eq
    have hfna : f (-a) = Complex.I * (-2 * a) ^ (2 * q) := by
      dsimp [f]; rw [neg_add_cancel, mul_zero, zero_pow h2q_ne, zero_add,
        show -a - a = -2 * a by ring]
    have hgna : g (-a) = -Complex.I * (-2 * a) ^ (2 * q) := by
      dsimp [g]; rw [neg_add_cancel, mul_zero, zero_pow h2q_ne, zero_sub]; ring
    rw [hfna, hgna] at hna_eq
    have hqna_ne : (-2 * a) ^ (2 * q) ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (by norm_num) ha_ne)
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hqna_ne
      (by linear_combination hna_eq)

end TheoremFiveCasesCaseFive

section ExampleInversePoints

/-- Two points `z₁, z₂ : ℂ` are *inverse points* with respect to a circle `C` if
`(z₁ - C.center) * starRingEnd ℂ (z₂ - C.center) = (C.radius : ℂ) ^ 2`. -/
def AreInversePoints (C : EuclideanGeometry.Sphere ℂ) (z₁ z₂ : ℂ) : Prop :=
  (z₁ - C.center) * starRingEnd ℂ (z₂ - C.center) = (C.radius : ℂ) ^ 2

/-- Definitional characterization of `AreInversePoints`. -/
theorem areInversePoints_def (C : EuclideanGeometry.Sphere ℂ) (z₁ z₂ : ℂ) :
    AreInversePoints C z₁ z₂ ↔
      (z₁ - C.center) * starRingEnd ℂ (z₂ - C.center) = (C.radius : ℂ) ^ 2 := Iff.rfl

@[simp, grind =]
theorem areInversePoints_iff (C : EuclideanGeometry.Sphere ℂ) (z₁ z₂ : ℂ) :
    AreInversePoints C z₁ z₂ ↔
      (z₁ - C.center) * starRingEnd ℂ (z₂ - C.center) = (C.radius : ℂ) ^ 2 := Iff.rfl

/-- **Example 2.17 (`phase_mar27.tex`, ll. 665–673)**: For the externally disjoint circles
`C₁ = {z : ‖z - 3/5‖ = 1/5}` and `C₂ = {z : ‖z + 3/5‖ = 1/5}` inside `Metric.ball (0 : ℂ) 1`,
the points `z_± := ± √8 / 5` are inverse with respect to both `C₁` and `C₂`. The rational
function `R(z) = (z - z_+) / (z - z_-)` takes constant modulus `3 - √8` on `C₁` and distinct
constant modulus `3 + √8` on `C₂`, so no scalar multiple `c * R` has modulus `1` on both circles
(and `z_- ∈ Metric.ball (0 : ℂ) 1`, so `R` is not holomorphic on `Metric.ball (0 : ℂ) 1`). -/
theorem nonConcentricInversePointsExample :
    let C₁ : EuclideanGeometry.Sphere ℂ := ⟨((3 / 5 : ℝ) : ℂ), 1 / 5⟩
    let C₂ : EuclideanGeometry.Sphere ℂ := ⟨-((3 / 5 : ℝ) : ℂ), 1 / 5⟩
    let zPlus : ℂ := ((Real.sqrt 8 / 5 : ℝ) : ℂ)
    let zMinus : ℂ := -((Real.sqrt 8 / 5 : ℝ) : ℂ)
    let R : ℂ → ℂ := fun z ↦ (z - zPlus) / (z - zMinus)
    SphereContainedInUnitDisc C₁ ∧ SphereContainedInUnitDisc C₂ ∧ IsExternallyDisjoint C₁ C₂ ∧
    AreInversePoints C₁ zPlus zMinus ∧ AreInversePoints C₂ zPlus zMinus ∧
    (∀ z ∈ (C₁ : Set ℂ), ‖R z‖ = 3 - Real.sqrt 8) ∧
    (∀ z ∈ (C₂ : Set ℂ), ‖R z‖ = 3 + Real.sqrt 8) ∧
    zMinus ∈ Metric.ball (0 : ℂ) 1 ∧
    ¬ ∃ c : ℂ, (∀ z ∈ (C₁ : Set ℂ), ‖c * R z‖ = 1) ∧ (∀ z ∈ (C₂ : Set ℂ), ‖c * R z‖ = 1) := by
  dsimp only
  let C₁ : EuclideanGeometry.Sphere ℂ := ⟨((3 / 5 : ℝ) : ℂ), 1 / 5⟩
  let C₂ : EuclideanGeometry.Sphere ℂ := ⟨-((3 / 5 : ℝ) : ℂ), 1 / 5⟩
  let zPlus : ℂ := ((Real.sqrt 8 / 5 : ℝ) : ℂ); let zMinus : ℂ := -((Real.sqrt 8 / 5 : ℝ) : ℂ)
  let R : ℂ → ℂ := fun z ↦ (z - zPlus) / (z - zMinus)
  have hsq8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hsq8_3 : Real.sqrt 8 ^ 3 = 8 * Real.sqrt 8 := by linear_combination Real.sqrt 8 * hsq8
  have hsq8_4 : Real.sqrt 8 ^ 4 = 64 := by linear_combination (Real.sqrt 8 ^ 2 + 8) * hsq8
  have hsqrt8_pos : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt8_gt2 : 2 < Real.sqrt 8 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt8_lt3 : Real.sqrt 8 < 3 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hC₁_in : SphereContainedInUnitDisc C₁ := by
    refine ⟨by norm_num, ?_⟩
    dsimp [C₁]; rw [Complex.norm_of_nonneg (by norm_num)]; norm_num
  have hC₂_in : SphereContainedInUnitDisc C₂ := by
    refine ⟨by norm_num, ?_⟩
    dsimp [C₂]; rw [norm_neg, Complex.norm_of_nonneg (by norm_num)]; norm_num
  have hinv_sign : ∀ ε : ℝ, ε ^ 2 = 1 →
      AreInversePoints ⟨((ε * (3 / 5) : ℝ) : ℂ), 1 / 5⟩ zPlus zMinus := fun ε hε ↦ by
    rw [areInversePoints_iff]; simp only [zPlus, zMinus, map_sub, map_neg, Complex.conj_ofReal]
    rw [show (((Real.sqrt 8 / 5 : ℝ) : ℂ) - ((ε * (3 / 5) : ℝ) : ℂ)) *
        (-((Real.sqrt 8 / 5 : ℝ) : ℂ) - ((ε * (3 / 5) : ℝ) : ℂ)) =
        (((9 * ε ^ 2 - Real.sqrt 8 ^ 2) / 25 : ℝ) : ℂ) by push_cast; ring, hε, hsq8]
    push_cast; norm_num
  have hR_sign : ∀ ε : ℝ, ε ^ 2 = 1 →
      ∀ z ∈ ((⟨((ε * (3 / 5) : ℝ) : ℂ), 1 / 5⟩ : EuclideanGeometry.Sphere ℂ) : Set ℂ),
        ‖R z‖ = 3 - ε * Real.sqrt 8 := by
    intro ε hε z hz; have hε_cases : ε = 1 ∨ ε = -1 := sq_eq_one_iff.mp hε
    have hrad_nn : 0 ≤ 3 - ε * Real.sqrt 8 := by rcases hε_cases with rfl | rfl <;> linarith
    have hz_eq : ‖z - ((ε * (3 / 5) : ℝ) : ℂ)‖ = 1 / 5 := mem_sphere_iff_norm.mp hz
    have hden_ne : z - zMinus ≠ 0 := fun h0 ↦ by
      rw [sub_eq_zero.mp h0] at hz_eq; dsimp [zMinus] at hz_eq
      rcases hε_cases with rfl | rfl
      · rw [show -((Real.sqrt 8 / 5 : ℝ) : ℂ) - ((1 * (3 / 5) : ℝ) : ℂ) =
          -(((3 + Real.sqrt 8) / 5 : ℝ) : ℂ) by push_cast; ring, norm_neg,
          Complex.norm_of_nonneg (by positivity)] at hz_eq; linarith
      · rw [show -((Real.sqrt 8 / 5 : ℝ) : ℂ) - ((-1 * (3 / 5) : ℝ) : ℂ) =
          (((3 - Real.sqrt 8) / 5 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_of_nonneg (by linarith)] at hz_eq; linarith
    have hrel : Complex.normSq (z - zPlus) -
        (3 - ε * Real.sqrt 8) ^ 2 * Complex.normSq (z - zMinus) =
        (1 - (3 - ε * Real.sqrt 8) ^ 2) *
          (Complex.normSq (z - ((ε * (3 / 5) : ℝ) : ℂ)) - (1 / 5) ^ 2) := by
      simp only [zPlus, zMinus, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
      ring_nf; rw [hsq8_4, hsq8_3, hsq8, show ε ^ 4 = 1 by linear_combination (ε ^ 2 + 1) * hε,
        show ε ^ 3 = ε by linear_combination ε * hε, hε]; ring
    have hns : Complex.normSq (z - ((ε * (3 / 5) : ℝ) : ℂ)) - (1 / 5) ^ 2 = 0 := by
      rw [Complex.normSq_eq_norm_sq, hz_eq]; norm_num
    rw [hns, mul_zero] at hrel; dsimp [R]
    rw [norm_div, div_eq_iff (norm_ne_zero_iff.mpr hden_ne),
      ← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hrad_nn (norm_nonneg _)), mul_pow,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]; linarith
  have hR_C₁ : ∀ z ∈ (C₁ : Set ℂ), ‖R z‖ = 3 - Real.sqrt 8 := by
    simpa [C₁] using hR_sign 1 (one_pow 2)
  have hR_C₂ : ∀ z ∈ (C₂ : Set ℂ), ‖R z‖ = 3 + Real.sqrt 8 := by
    simpa [C₂, show ((-1 * (3 / 5) : ℝ) : ℂ) = -((3 / 5 : ℝ) : ℂ) by push_cast; ring] using
      hR_sign (-1) neg_one_sq
  refine ⟨hC₁_in, hC₂_in, fun z hz ↦ ?_,
    by simpa only [C₁, one_mul] using hinv_sign 1 (one_pow 2),
    by convert hinv_sign (-1) neg_one_sq using 2; push_cast; ring, hR_C₁, hR_C₂, ?_, ?_⟩
  · have hz2 := mem_sphere_iff_norm.mp hz; dsimp [C₂] at hz2
    refine ⟨sphere_subset_ball_zero_one hC₂_in hz, ?_⟩
    rw [mem_closedBall_iff_norm, not_le]; dsimp [C₁]
    have htri : ‖((3 / 5 : ℝ) : ℂ) - (-((3 / 5 : ℝ) : ℂ))‖ ≤
        ‖((3 / 5 : ℝ) : ℂ) - z‖ + ‖z - (-((3 / 5 : ℝ) : ℂ))‖ := by
      have h := norm_add_le (((3 / 5 : ℝ) : ℂ) - z) (z - (-((3 / 5 : ℝ) : ℂ)))
      rwa [sub_add_sub_cancel] at h
    rw [norm_sub_rev ((3 / 5 : ℝ) : ℂ) z] at htri
    rw [show ((3 / 5 : ℝ) : ℂ) - (-((3 / 5 : ℝ) : ℂ)) = ((6 / 5 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg (by norm_num)] at htri; linarith
  · rw [mem_ball_zero_iff, norm_neg, Complex.norm_of_nonneg (by positivity),
      div_lt_one (by norm_num)]; linarith
  · rintro ⟨c, hc₁, hc₂⟩
    have hz₁_mem : ((4 / 5 : ℝ) : ℂ) ∈ (C₁ : Set ℂ) := by
      change ((4 / 5 : ℝ) : ℂ) ∈ Metric.sphere C₁.center C₁.radius
      rw [mem_sphere_iff_norm]; dsimp [C₁]
      rw [show ((4 / 5 : ℝ) : ℂ) - ((3 / 5 : ℝ) : ℂ) = ((1 / 5 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_of_nonneg (by norm_num)]
    have hz₂_mem : (-((4 / 5 : ℝ) : ℂ)) ∈ (C₂ : Set ℂ) := by
      change (-((4 / 5 : ℝ) : ℂ)) ∈ Metric.sphere C₂.center C₂.radius
      rw [mem_sphere_iff_norm]; dsimp [C₂]
      rw [show -((4 / 5 : ℝ) : ℂ) - (-((3 / 5 : ℝ) : ℂ)) = -((1 / 5 : ℝ) : ℂ) by push_cast; ring,
        norm_neg, Complex.norm_of_nonneg (by norm_num)]
    have h1 := hc₁ _ hz₁_mem; have h2 := hc₂ _ hz₂_mem
    rw [norm_mul, hR_C₁ _ hz₁_mem] at h1; rw [norm_mul, hR_C₂ _ hz₂_mem] at h2
    nlinarith [norm_nonneg c]

end ExampleInversePoints

end Papers.arxiv_2403_16255
