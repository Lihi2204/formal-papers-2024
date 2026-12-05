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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2403_16255.CircleConfigurations
public import Papers.arxiv_2403_16255.TwoCirclesInDisc

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Sequences
import Papers.arxiv_2403_16255.DisjointCircles
import Papers.arxiv_2403_16255.TangentCircleBlaschke

/-!
# Sequential and Infinite-Subset Counterparts of Theorem 2.16

Formalizes the concluding sequential remark of Subsection 2.4 (`phase_mar27.tex`, lines 675–676)
of Isabelle Chalendar and Jonathan R. Partington, *Phase retrieval on circles and lines*
(`arXiv:2403.16255`, `phase_mar27.tex`), proved under standard Lean
axioms.

## Main declarations

- `eqOn_norm_sphere_of_infinite_subset`: if `f, g` are holomorphic on `Metric.ball (0 : ℂ) 1` and
  `‖f z‖ = ‖g z‖` on an infinite subset `X ⊆ (C : Set ℂ)` of a circle
  `SphereContainedInUnitDisc C`, then `‖f z‖ = ‖g z‖` everywhere on `(C : Set ℂ)`.
- `exists_const_mul_of_fiveCases_infinite_subset`: five-case phase retrieval for `f, g`
  holomorphic on `Metric.ball (0 : ℂ) 1` when `‖f z‖ = ‖g z‖` on infinite subsets `X₁ ⊆ C₁` and
  `X₂ ⊆ C₂`.
- `exists_const_mul_of_fiveCases_injective_seq`: five-case phase retrieval for injective sequences
  on `C₁` and `C₂`.
- `exists_const_mul_of_fiveCases_seq`: five-case phase retrieval for sequences `(u n) ⊂ C₁ \ {p₁}`
  converging to `p₁` and `(v n) ⊂ C₂ \ {p₂}` converging to `p₂`.
- `eq_const_mul_of_areIntersectingAtAngle_irrational_seq`: Case (5) sequential form for sequences
  `(u n) ⊂ C₁ \ {p}` and `(v n) ⊂ C₂ \ {p}` converging to an intersection point `p ∈ C₁ ∩ C₂` at
  an irrational angle multiple of `π`.

## Source correspondence

- `phase_mar27.tex`, Subsection 2.4, lines 675–676 (and Theorem
  2.16, `\label{thm:fivecases}`, lines 609–663): `eqOn_norm_sphere_of_infinite_subset`,
  `exists_const_mul_of_fiveCases_infinite_subset`,
  `exists_const_mul_of_fiveCases_injective_seq`, `exists_const_mul_of_fiveCases_seq`, and
  `eq_const_mul_of_areIntersectingAtAngle_irrational_seq`.

## Formalization notes

- None.
-/

public section

noncomputable section

open Filter Metric Set Topology

namespace Papers.arxiv_2403_16255

section InfiniteSubsetPropagation

private lemma infinite_range_of_tendsto_ne {a : ℕ → ℂ} {p : ℂ}
    (hne : ∀ n, a n ≠ p) (hlim : Tendsto a atTop (𝓝 p)) :
    (Set.range a).Infinite := by
  intro hfin
  have hclosed : IsClosed (Set.range a) := hfin.isClosed
  have hp_not : p ∉ Set.range a := by
    rintro ⟨n, rfl⟩
    exact hne n rfl
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (hclosed.compl_mem_nhds hp_not))
  exact hN N le_rfl (Set.mem_range_self N)

/-- If a positive-radius Euclidean circle `C` lies strictly inside `Metric.ball (0 : ℂ) 1`,
`f, g : ℂ → ℂ` are holomorphic on `Metric.ball (0 : ℂ) 1`, and `‖f z‖ = ‖g z‖` holds on an
infinite subset `X ⊆ (C : Set ℂ)`, then `‖f z‖ = ‖g z‖` holds everywhere on `(C : Set ℂ)`. -/
theorem eqOn_norm_sphere_of_infinite_subset {C : EuclideanGeometry.Sphere ℂ}
    (hC : SphereContainedInUnitDisc C) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    {X : Set ℂ} (hX_sub : X ⊆ (C : Set ℂ)) (hX_inf : X.Infinite)
    (hX_norm : ∀ z ∈ X, ‖f z‖ = ‖g z‖) :
    ∀ z ∈ (C : Set ℂ), ‖f z‖ = ‖g z‖ := by
  classical
  have hC_ne : (C.radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC.1.ne'
  by_cases hg_zero : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z = 0
  · have hf_X : ∀ z ∈ X, f z = 0 := fun z hz ↦
      norm_eq_zero.mp (by
        rw [hX_norm z hz, hg_zero z (sphere_subset_ball_zero_one hC (hX_sub hz)), norm_zero])
    obtain ⟨z₀, hz₀_cl, hz₀_acc⟩ := hX_inf.exists_accPt_of_subset_isCompact
      (isCompact_closedBall C.center C.radius) (hX_sub.trans Metric.sphere_subset_closedBall)
    have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 := closedBall_subset_ball_zero_one hC hz₀_cl
    have hf_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = 0 :=
      (hf.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
        (convex_ball (0 : ℂ) 1).isPreconnected hz₀_ball
        ((accPt_iff_frequently_nhdsNE.mp hz₀_acc).mono fun z hz ↦ hf_X z hz)
    intro z hz
    rw [hf_ball z (sphere_subset_ball_zero_one hC hz),
      hg_zero z (sphere_subset_ball_zero_one hC hz)]
  · push Not at hg_zero
    obtain ⟨z₀, hz₀_ball, hz₀_ne⟩ := hg_zero
    let T : ℂ → ℂ := fun w ↦ C.center + (C.radius : ℂ) * w
    let f₁ : ℂ → ℂ := fun w ↦ f (T w)
    let g₁ : ℂ → ℂ := fun w ↦ g (T w)
    let U : Set ℂ := T ⁻¹' Metric.ball (0 : ℂ) 1
    have hU_conv : Convex ℝ U := by
      intro w₁ hw₁ w₂ hw₂ a b ha hb hab
      change T (a • w₁ + b • w₂) ∈ Metric.ball (0 : ℂ) 1
      have hT_smul : T (a • w₁ + b • w₂) = a • T w₁ + b • T w₂ := by
        simp only [T, Complex.real_smul]
        have hab_c : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
        calc C.center + (C.radius : ℂ) * ((a : ℂ) * w₁ + (b : ℂ) * w₂)
            = ((a : ℂ) + (b : ℂ)) * C.center +
                (C.radius : ℂ) * ((a : ℂ) * w₁ + (b : ℂ) * w₂) := by rw [hab_c, one_mul]
          _ = (a : ℂ) * (C.center + (C.radius : ℂ) * w₁) +
                (b : ℂ) * (C.center + (C.radius : ℂ) * w₂) := by ring
      rw [hT_smul]
      exact (convex_ball (0 : ℂ) 1) hw₁ hw₂ ha hb hab
    have hg₁_U : AnalyticOnNhd ℂ g₁ U := fun w hw ↦
      (hg.analyticOnNhd isOpen_ball (T w) hw).comp
        (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
    let w₀ : ℂ := (z₀ - C.center) / (C.radius : ℂ)
    have hw₀_T : T w₀ = z₀ := by
      dsimp [T, w₀]
      rw [mul_div_cancel₀ _ hC_ne, add_sub_cancel]
    have hw₀_U : w₀ ∈ U := by
      change T w₀ ∈ Metric.ball (0 : ℂ) 1
      rwa [hw₀_T]
    have hg₁_w₀ : g₁ w₀ ≠ 0 := by
      dsimp [g₁]
      rwa [hw₀_T]
    have hcl_sub_U : Metric.closedBall (0 : ℂ) 1 ⊆ U := fun w hw ↦ by
      change T w ∈ Metric.ball (0 : ℂ) 1
      rw [mem_ball_zero_iff]
      have htri : ‖T w‖ ≤ ‖C.center‖ + C.radius * ‖w‖ := by
        dsimp [T]
        calc ‖C.center + (C.radius : ℂ) * w‖ ≤ ‖C.center‖ + ‖(C.radius : ℂ) * w‖ :=
              norm_add_le _ _
          _ = ‖C.center‖ + C.radius * ‖w‖ := by
              rw [norm_mul, Complex.norm_of_nonneg hC.1.le]
      have hmul : C.radius * ‖w‖ ≤ C.radius :=
        mul_le_of_le_one_right hC.1.le (mem_closedBall_zero_iff.mp hw)
      linarith [hC.2]
    let Z : Set ℂ := {w ∈ Metric.sphere (0 : ℂ) 1 | g₁ w = 0}
    have hZ_fin : Z.Finite := by
      by_contra hnot_fin
      have hZ_inf : Z.Infinite := Set.not_finite.mp hnot_fin
      have hZ_sub : Z ⊆ Metric.sphere (0 : ℂ) 1 := fun _ h ↦ h.1
      obtain ⟨w, _, hw_acc⟩ := hZ_inf.exists_accPt_of_subset_isCompact
        (isCompact_sphere (0 : ℂ) 1) hZ_sub
      have hw_sph : w ∈ Metric.sphere (0 : ℂ) 1 :=
        (isClosed_sphere (x := (0 : ℂ)) (ε := 1)).closure_subset_iff.mpr hZ_sub
          (mem_closure_iff_clusterPt.mpr (accPt_iff_clusterPt.mp hw_acc).of_inf_right)
      have hw_U : w ∈ U := hcl_sub_U (Metric.sphere_subset_closedBall hw_sph)
      have hg₁_zero := hg₁_U.eqOn_zero_of_preconnected_of_frequently_eq_zero
        hU_conv.isPreconnected hw_U
        ((accPt_iff_frequently_nhdsNE.mp hw_acc).mono fun ζ hζ ↦ hζ.2) hw₀_U
      exact hg₁_w₀ hg₁_zero
    let invT : ℂ → ℂ := fun z ↦ (z - C.center) / (C.radius : ℂ)
    have hinvT_inj : Set.InjOn invT X := fun z₁ _ z₂ _ heq ↦ by
      dsimp [invT] at heq
      have hsub := mul_right_cancel₀ (inv_ne_zero hC_ne)
        (by simpa only [div_eq_mul_inv] using heq)
      exact sub_left_injective hsub
    let Y : Set ℂ := invT '' X
    have hY_inf : Y.Infinite := hX_inf.image hinvT_inj
    have hY_sub : Y ⊆ Metric.sphere (0 : ℂ) 1 := by
      rintro w ⟨z, hzX, rfl⟩
      rw [mem_sphere_zero_iff_norm]
      dsimp [invT]
      rw [norm_div, Complex.norm_of_nonneg hC.1.le, mem_sphere_iff_norm.mp (hX_sub hzX),
        div_self hC.1.ne']
    have hT_invT : ∀ z, T (invT z) = z := fun z ↦ by
      dsimp [T, invT]
      rw [mul_div_cancel₀ _ hC_ne, add_sub_cancel]
    have hinf_quot : {w ∈ Metric.sphere (0 : ℂ) 1 | g₁ w ≠ 0 ∧ ‖f₁ w / g₁ w‖ = 1}.Infinite := by
      refine (hY_inf.sdiff hZ_fin).mono ?_
      rintro w ⟨hwY, hwZ⟩
      obtain ⟨z, hzX, rfl⟩ := hwY
      have hw_sph : invT z ∈ Metric.sphere (0 : ℂ) 1 := hY_sub ⟨z, hzX, rfl⟩
      have hgw : g₁ (invT z) ≠ 0 := fun hg0 ↦ hwZ ⟨hw_sph, hg0⟩
      refine ⟨hw_sph, hgw, ?_⟩
      dsimp [f₁, g₁]
      rw [hT_invT z, norm_div, hX_norm z hzX, div_self (norm_ne_zero_iff.mpr (by
        dsimp [g₁] at hgw; rwa [hT_invT z] at hgw))]
    have hf₁_sph : AnalyticOnNhd ℂ f₁ (Metric.sphere (0 : ℂ) 1) :=
      (analyticOnNhd_affine_closedBall hC hf).mono Metric.sphere_subset_closedBall
    have hg₁_sph : AnalyticOnNhd ℂ g₁ (Metric.sphere (0 : ℂ) 1) :=
      (analyticOnNhd_affine_closedBall hC hg).mono Metric.sphere_subset_closedBall
    have hdiv_norm := (norm_div_eq_one_on_sphere_of_analyticOnNhd hf₁_sph hg₁_sph hinf_quot).2
    have hnorm_offZ : ∀ w ∈ Metric.sphere (0 : ℂ) 1 \ Z, ‖f₁ w‖ = ‖g₁ w‖ := by
      rintro w ⟨hw_sph, hwZ⟩
      have hgw : g₁ w ≠ 0 := fun hg0 ↦ hwZ ⟨hw_sph, hg0⟩
      have h1 := hdiv_norm w hw_sph hgw
      rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hgw)] at h1
      exact h1
    have hnorm_sph : ∀ w ∈ Metric.sphere (0 : ℂ) 1, ‖f₁ w‖ = ‖g₁ w‖ := by
      intro w hw_sph
      have hne_nhds : (𝓝[Metric.sphere (0 : ℂ) 1 \ {w}] w).NeBot :=
        circle_nhdsWithin_diff_singleton_neBot zero_lt_one hw_sph
      have hclosed : IsClosed (Z \ {w}) := (hZ_fin.subset Set.sdiff_subset).isClosed
      have hmem_nhds : (Z \ {w})ᶜ ∈ 𝓝 w := hclosed.compl_mem_nhds (fun h ↦ h.2 rfl)
      have hmono : 𝓝[Metric.sphere (0 : ℂ) 1 \ {w}] w ≤ 𝓝[Metric.sphere (0 : ℂ) 1 \ Z] w := by
        rw [nhdsWithin_le_iff, mem_nhdsWithin_iff_eventually]
        filter_upwards [hmem_nhds] with x hx hx_mem
        exact ⟨hx_mem.1, fun hxZ ↦ hx ⟨hxZ, hx_mem.2⟩⟩
      have hacc : (𝓝[Metric.sphere (0 : ℂ) 1 \ Z] w).NeBot := hne_nhds.mono hmono
      have hf_cont : ContinuousAt (fun ζ ↦ ‖f₁ ζ‖) w := (hf₁_sph w hw_sph).continuousAt.norm
      have hg_cont : ContinuousAt (fun ζ ↦ ‖g₁ ζ‖) w := (hg₁_sph w hw_sph).continuousAt.norm
      exact tendsto_nhds_unique (hf_cont.tendsto.mono_left nhdsWithin_le_nhds)
        ((hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' (by
          filter_upwards [self_mem_nhdsWithin] with ζ hζ; exact (hnorm_offZ ζ hζ).symm))
    intro z hz
    have hw_sph : invT z ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      dsimp [invT]
      rw [norm_div, Complex.norm_of_nonneg hC.1.le, mem_sphere_iff_norm.mp hz, div_self hC.1.ne']
    have h1 := hnorm_sph (invT z) hw_sph
    dsimp [f₁, g₁] at h1
    rwa [hT_invT z] at h1

end InfiniteSubsetPropagation

section SequentialFiveCases

/-- **Theorem 2.16 (`\label{thm:fivecases}`), infinite-subset counterpart**: Let `C₁, C₂` be two
positive-radius Euclidean circles contained in `Metric.ball (0 : ℂ) 1` in any of the five
non-rational-angle configurations, and let `X₁ ⊆ (C₁ : Set ℂ)` and `X₂ ⊆ (C₂ : Set ℂ)` be infinite
subsets. If `f, g` are holomorphic on `Metric.ball (0 : ℂ) 1` and `‖f z‖ = ‖g z‖` for all
`z ∈ X₁ ∪ X₂`, then `f = c * g` on `Metric.ball (0 : ℂ) 1` for some `c : ℂ` with `‖c‖ = 1`. -/
theorem exists_const_mul_of_fiveCases_infinite_subset {C₁ C₂ : EuclideanGeometry.Sphere ℂ}
    (hC₁ : SphereContainedInUnitDisc C₁) (hC₂ : SphereContainedInUnitDisc C₂)
    (hconf : IsInternallyDisjoint C₁ C₂ ∨ IsExternallyDisjoint C₁ C₂ ∨
      IsInternallyTangential C₁ C₂ ∨ IsExternallyTangential C₁ C₂ ∨
      ∃ θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2),
        Irrational (θ / Real.pi) ∧ AreIntersectingAtAngle C₁ C₂ θ)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    {X₁ X₂ : Set ℂ} (hX₁_sub : X₁ ⊆ (C₁ : Set ℂ)) (hX₂_sub : X₂ ⊆ (C₂ : Set ℂ))
    (hX₁_inf : X₁.Infinite) (hX₂_inf : X₂.Infinite)
    (hnorm : ∀ z ∈ X₁ ∪ X₂, ‖f z‖ = ‖g z‖) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = c * g z := by
  have hnorm₁ : ∀ z ∈ (C₁ : Set ℂ), ‖f z‖ = ‖g z‖ :=
    eqOn_norm_sphere_of_infinite_subset hC₁ hf hg hX₁_sub hX₁_inf
      fun z hz ↦ hnorm z (Or.inl hz)
  have hnorm₂ : ∀ z ∈ (C₂ : Set ℂ), ‖f z‖ = ‖g z‖ :=
    eqOn_norm_sphere_of_infinite_subset hC₂ hf hg hX₂_sub hX₂_inf
      fun z hz ↦ hnorm z (Or.inr hz)
  exact exists_const_mul_of_fiveCases hC₁ hC₂ hconf hf hg
    (fun z hz ↦ hz.elim (hnorm₁ z) (hnorm₂ z))

/-- **Theorem 2.16 (`\label{thm:fivecases}`), injective-sequence counterpart**: Let `C₁, C₂` be two
positive-radius Euclidean circles contained in `Metric.ball (0 : ℂ) 1` in any of the five
non-rational-angle configurations. If `u, v : ℕ → ℂ` are injective sequences with `u n ∈ C₁`,
`v n ∈ C₂`, and `f, g` are holomorphic on `Metric.ball (0 : ℂ) 1` with `‖f (u n)‖ = ‖g (u n)‖`
and `‖f (v n)‖ = ‖g (v n)‖` for all `n`, then `f = c * g` on `Metric.ball (0 : ℂ) 1` for some
`c : ℂ` with `‖c‖ = 1`. -/
theorem exists_const_mul_of_fiveCases_injective_seq {C₁ C₂ : EuclideanGeometry.Sphere ℂ}
    (hC₁ : SphereContainedInUnitDisc C₁) (hC₂ : SphereContainedInUnitDisc C₂)
    (hconf : IsInternallyDisjoint C₁ C₂ ∨ IsExternallyDisjoint C₁ C₂ ∨
      IsInternallyTangential C₁ C₂ ∨ IsExternallyTangential C₁ C₂ ∨
      ∃ θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2),
        Irrational (θ / Real.pi) ∧ AreIntersectingAtAngle C₁ C₂ θ)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (u v : ℕ → ℂ) (hu_inj : Function.Injective u) (hv_inj : Function.Injective v)
    (hu_mem : ∀ n, u n ∈ (C₁ : Set ℂ)) (hv_mem : ∀ n, v n ∈ (C₂ : Set ℂ))
    (hnorm : ∀ n, ‖f (u n)‖ = ‖g (u n)‖ ∧ ‖f (v n)‖ = ‖g (v n)‖) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = c * g z := by
  refine exists_const_mul_of_fiveCases_infinite_subset hC₁ hC₂ hconf hf hg
    (Set.range_subset_iff.mpr hu_mem) (Set.range_subset_iff.mpr hv_mem)
    (Set.infinite_range_of_injective hu_inj) (Set.infinite_range_of_injective hv_inj) ?_
  rintro z (⟨n, rfl⟩ | ⟨n, rfl⟩)
  · exact (hnorm n).1
  · exact (hnorm n).2

/-- **Theorem 2.16 (`\label{thm:fivecases}`), convergent-sequence counterpart**: Let `C₁, C₂` be two
positive-radius Euclidean circles contained in `Metric.ball (0 : ℂ) 1` in any of the five
non-rational-angle configurations, with sequences `(u n) ⊂ C₁ \ {p₁}` converging to `p₁` and
`(v n) ⊂ C₂ \ {p₂}` converging to `p₂`. If `f, g` are holomorphic on `Metric.ball (0 : ℂ) 1` with
`‖f (u n)‖ = ‖g (u n)‖` and `‖f (v n)‖ = ‖g (v n)‖` for all `n`, then `f = c * g` on
`Metric.ball (0 : ℂ) 1` for some `c : ℂ` with `‖c‖ = 1`. -/
theorem exists_const_mul_of_fiveCases_seq {C₁ C₂ : EuclideanGeometry.Sphere ℂ}
    (hC₁ : SphereContainedInUnitDisc C₁) (hC₂ : SphereContainedInUnitDisc C₂)
    (hconf : IsInternallyDisjoint C₁ C₂ ∨ IsExternallyDisjoint C₁ C₂ ∨
      IsInternallyTangential C₁ C₂ ∨ IsExternallyTangential C₁ C₂ ∨
      ∃ θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2),
        Irrational (θ / Real.pi) ∧ AreIntersectingAtAngle C₁ C₂ θ)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (p₁ p₂ : ℂ) (u v : ℕ → ℂ)
    (hu_mem : ∀ n, u n ∈ (C₁ : Set ℂ) ∧ u n ≠ p₁)
    (hv_mem : ∀ n, v n ∈ (C₂ : Set ℂ) ∧ v n ≠ p₂)
    (hu_lim : Tendsto u atTop (𝓝 p₁)) (hv_lim : Tendsto v atTop (𝓝 p₂))
    (hnorm : ∀ n, ‖f (u n)‖ = ‖g (u n)‖ ∧ ‖f (v n)‖ = ‖g (v n)‖) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = c * g z := by
  refine exists_const_mul_of_fiveCases_infinite_subset hC₁ hC₂ hconf hf hg
    (Set.range_subset_iff.mpr fun n ↦ (hu_mem n).1)
    (Set.range_subset_iff.mpr fun n ↦ (hv_mem n).1)
    (infinite_range_of_tendsto_ne (fun n ↦ (hu_mem n).2) hu_lim)
    (infinite_range_of_tendsto_ne (fun n ↦ (hv_mem n).2) hv_lim) ?_
  rintro z (⟨n, rfl⟩ | ⟨n, rfl⟩)
  · exact (hnorm n).1
  · exact (hnorm n).2

/-- **Theorem 2.16 (`\label{thm:fivecases}`), Case (5) intersection-point sequential counterpart**:
If two circles `C₁, C₂` inside `Metric.ball (0 : ℂ) 1` intersect at angle `θ ∈ (0, π / 2]` with
`Irrational (θ / Real.pi)`, and `(u n) ⊂ C₁ \ {p}` and `(v n) ⊂ C₂ \ {p}` converge to a common
point `p` (which automatically lies in `C₁ ∩ C₂`), then any `f, g` analytic on
`Metric.ball (0 : ℂ) 1` with `‖f (u n)‖ = ‖g (u n)‖` and `‖f (v n)‖ = ‖g (v n)‖` for all `n`
satisfy `f = c * g` on `Metric.ball (0 : ℂ) 1` for some `c : ℂ` with `‖c‖ = 1`. -/
theorem eq_const_mul_of_areIntersectingAtAngle_irrational_seq (f g : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1)) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    (C₁ C₂ : EuclideanGeometry.Sphere ℂ)
    (hC₁ : SphereContainedInUnitDisc C₁) (hC₂ : SphereContainedInUnitDisc C₂)
    (θ : ℝ) (hinter : AreIntersectingAtAngle C₁ C₂ θ) (hirr : Irrational (θ / Real.pi))
    (p : ℂ) (u v : ℕ → ℂ)
    (hu_mem : ∀ n, u n ∈ (C₁ : Set ℂ) ∧ u n ≠ p)
    (hv_mem : ∀ n, v n ∈ (C₂ : Set ℂ) ∧ v n ≠ p)
    (hu_lim : Tendsto u atTop (𝓝 p)) (hv_lim : Tendsto v atTop (𝓝 p))
    (hnorm : ∀ n, ‖f (u n)‖ = ‖g (u n)‖ ∧ ‖f (v n)‖ = ‖g (v n)‖) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = c * g z :=
  exists_const_mul_of_fiveCases_seq hC₁ hC₂
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨θ, hinter.2.2.1, hirr, hinter⟩))))
    hf.differentiableOn hg.differentiableOn p p u v hu_mem hv_mem hu_lim hv_lim hnorm

end SequentialFiveCases

end Papers.arxiv_2403_16255
