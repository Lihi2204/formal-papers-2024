module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail G. Katz, "Mutually unbiased bases
   via complex projective trigonometry", arXiv:2405.20873, https://arxiv.org/abs/2405.20873,
   DOI: https://doi.org/10.1515/math-2024-0019. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Complex.CutLocusHolonomy
public import PaperLib.Geometry.Sphere.Triangle
public import Papers.arxiv_2405_20873.CutLocusAndRealPlanes

import TauCeti.Geometry.Manifold.Riemannian.Isometry.AlongCurve

/-!
# Complex Projective Trigonometry, Cut-Locus Transport, and the Right-Triangle Identity

Formalization of Section 2 of Mikhail G. Katz, *"Mutually unbiased bases via complex projective
trigonometry"* (`arXiv:2405.20873`, `2024-05-31`):

1. Vector and tangent Hermitian angles `α`, `θ`, `ψ` (`\eqref{e21b}`) and the cosine factorization
   `\cos α = \cos θ \cos ψ` (`\eqref{e21}`).
2. Curvature pinching `1 / 4 ≤ K ≤ 1` (`K = 1` on `ℂℙ¹`, `K = 1 / 4` on `ℝℙ²`) and Shirokov's
   complex projective law of cosines (`\eqref{e22}`).
3. Cut-locus geodesic triangle `A E X` properties: parallel transport angle at `E` equals `ψ`
   (item 1) and cut-locus distance `d(E, X) = 2 θ` (item 2), plus holonomy `-1` along `S¹ ⊆ ℝℙ²`.
4. The right-triangle spherical law of cosines in `ℝℙ²` (`A' E B`) and the unbiased distance
   characterization `\cos(d / 2) = \cos((\pi - d) / 2) \cos(\pi / 4)` (`\eqref{e23}`).

## Source correspondence

From `main.tex` (Section 2, lines 196–276):
* Equations `\eqref{e21b}`–`\eqref{e21}` (lines 199–222): `hermitian_vector_angles_cos_eq`,
  `geodesic_tangent_angles_cos_eq`.
* Equation `\eqref{e22}` (lines 223–238): `unitCP_curvature_pinching`, `shirokov_cosine_law`.
* Cut-locus triangle items (1)–(2) (lines 239–261): `cutLocus_triangle_transport_and_dist`,
  `equator_holonomy_neg_in_rp2`.
* Right-triangle identity `\eqref{e23}` (lines 265–276): `equatorPole_phaseRotation_eq`,
  `rightTriangle_polePlus_in_rp2`, `cos_half_eq_cos_pi_sub_half_mul_cos_pi_div_four_iff`,
  `dist_poles_mubGeodesicPoint`.
-/

public section

namespace Papers.arxiv_2405_20873

noncomputable section

open Bundle ComplexProjective ContinuousLinearMap CovariantDerivative InnerProductGeometry
open Manifold Metric Module Projectivization Set TauCeti TauCeti.Manifold
open scoped ContDiff ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization
open scoped Manifold Matrix MatrixGroups Real RealInnerProductSpace TauCeti.ComplexManifold

private abbrev instFinDimRealFinComplexTrig (d : ℕ) : FiniteDimensional ℝ (Fin d → ℂ) :=
  FiniteDimensional.trans ℝ ℂ (Fin d → ℂ)

attribute [local instance] instFinDimRealFinComplexTrig

/-! ### 2.1 Vector and Geodesic Angles `α, θ, ψ` and Equation `\eqref{e21}` -/

/-- **Equations `(2.1)`–`(2.2)` (vector form)**: for unit vectors `v, w` in `ℂ^{d+1}`, the real
angle `α = hermitianRealAngle v w`, complex-line angle `θ = hermitianAngle v w`, and phase angle
`ψ = hermitianPhaseAngle v w` between `v` and the orthogonal projection `P_v w = ⟪v, w⟫ • v`
satisfy `\cos α = (\text{Re} ⟪v, w⟫)`, `\cos θ = ‖⟪v, w⟫‖`, and `\cos α = \cos θ \cos ψ`. -/
theorem hermitian_vector_angles_cos_eq {d : ℕ}
    {v w : EuclideanSpace ℂ (Fin (d + 1))} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    Real.cos (hermitianRealAngle v w) = (⟪v, w⟫_ℂ).re ∧
      Real.cos (hermitianAngle v w) = ‖⟪v, w⟫_ℂ‖ ∧
      Real.cos (hermitianRealAngle v w) =
        Real.cos (hermitianAngle v w) * Real.cos (hermitianPhaseAngle v w) :=
  ⟨cos_hermitianRealAngle hv hw, cos_hermitianAngle hv hw,
    cos_hermitianRealAngle_eq_cos_mul_cos hv hw⟩

/-- **Equations `(2.1)`–`(2.2)` (geodesic tangent form)**: for unit-speed geodesics `γ₁, γ₂`
issuing from `A = [u₀] ∈ UnitCurvatureCP d` in unit directions `v₁, v₂ ∈ u₀ᗮ`, the intrinsic
tangent angles `α = unitCPAngleAlpha`, `θ = unitCPAngleTheta`, and `ψ = unitCPAnglePsi` match the
ambient Hermitian angles of `v₁, v₂` and satisfy `\cos α = \cos θ \cos ψ`. -/
theorem geodesic_tangent_angles_cos_eq {d : ℕ}
    {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h₁ : ⟪u₀, v₁⟫_ℂ = 0) (h₂ : ⟪u₀, v₂⟫_ℂ = 0) :
    let A := unitCPMk u₀ (ne_zero_of_norm_one hu₀)
    let γ₁ := unitCPGeodesic hu₀ hv₁ h₁
    let γ₂ := unitCPGeodesic hu₀ hv₂ h₂
    let u₁ : TangentSpace 𝓘(ℝ, Fin d → ℂ) A :=
      tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γ₁ 0) A (curveVelocity 𝓘(ℝ, Fin d → ℂ) γ₁ 0)
    let u₂ : TangentSpace 𝓘(ℝ, Fin d → ℂ) A :=
      tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γ₂ 0) A (curveVelocity 𝓘(ℝ, Fin d → ℂ) γ₂ 0)
    unitCPAngleAlpha A u₁ u₂ = hermitianRealAngle v₁ v₂ ∧
      unitCPAngleTheta A u₁ u₂ = hermitianAngle v₁ v₂ ∧
      unitCPAnglePsi A u₁ u₂ = hermitianPhaseAngle v₁ v₂ ∧
      Real.cos (unitCPAngleAlpha A u₁ u₂) =
        Real.cos (unitCPAngleTheta A u₁ u₂) * Real.cos (unitCPAnglePsi A u₁ u₂) := by
  intro A γ₁ γ₂ u₁ u₂
  have hherm : unitCPHerm A u₁ u₂ = ⟪v₁, v₂⟫_ℂ :=
    unitCPHerm_curveVelocity_unitCPGeodesic_zero hu₀ hv₁ hv₂ h₁ h₂
  have hu₁ : ‖u₁‖ = 1 := by
    have hh1 := unitCPHerm_curveVelocity_unitCPGeodesic_zero hu₀ hv₁ hv₁ h₁ h₁
    have hre1 : inner ℝ u₁ u₁ = 1 := by
      change (unitCPHerm A u₁ u₁).re = 1
      rw [hh1, inner_self_eq_norm_sq_to_K, hv₁, RCLike.ofReal_one, one_pow, Complex.one_re]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (by rw [← real_inner_self_eq_norm_sq, hre1, one_pow])
  have hu₂ : ‖u₂‖ = 1 := by
    have hh2 := unitCPHerm_curveVelocity_unitCPGeodesic_zero hu₀ hv₂ hv₂ h₂ h₂
    have hre2 : inner ℝ u₂ u₂ = 1 := by
      change (unitCPHerm A u₂ u₂).re = 1
      rw [hh2, inner_self_eq_norm_sq_to_K, hv₂, RCLike.ofReal_one, one_pow, Complex.one_re]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (by rw [← real_inner_self_eq_norm_sq, hre2, one_pow])
  have hα : unitCPAngleAlpha A u₁ u₂ = hermitianRealAngle v₁ v₂ := by
    rw [unitCPAngleAlpha_def, hermitianRealAngle_eq_arccos, hv₁, hv₂, mul_one, div_one,
      ← unitCPHerm_re, hherm]
  have hθ : unitCPAngleTheta A u₁ u₂ = hermitianAngle v₁ v₂ := by
    rw [unitCPAngleTheta_def, hherm, hermitianAngle_of_norm_eq_one hv₁ hv₂]
  have hψ : unitCPAnglePsi A u₁ u₂ = hermitianPhaseAngle v₁ v₂ := by
    rw [unitCPAnglePsi_def, hherm, hermitianPhaseAngle_eq_arccos (ne_zero_of_norm_one hv₁) v₂]
    split_ifs with h12
    · rw [h12, Complex.zero_re, norm_zero, zero_div, Real.arccos_zero]
    · rfl
  exact ⟨hα, hθ, hψ, cos_unitCPAngleAlpha_eq_cos_mul_cos hu₁ hu₂⟩

/-! ### 2.2 Curvature Normalization and Shirokov's Law of Cosines `\eqref{e22}` -/

/-- Sectional curvature pinching `1 / 4 ≤ K ≤ 1` on `UnitCurvatureCP d` (`d ≥ 1`), with `K = 1` on
holomorphic planes (`ℂℙ¹`) and `K = 1 / 4` on totally real planes (`ℝℙ²`). -/
theorem unitCP_curvature_pinching {d : ℕ} (p : UnitCurvatureCP d)
    {u v : TangentSpace 𝓘(ℝ, Fin d → ℂ) p} (hlin : LinearIndependent ℝ ![u, v]) :
    1 / 4 ≤
        (leviCivitaConnection 𝓘(ℝ, Fin d → ℂ) (UnitCurvatureCP d)).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, Fin d → ℂ)) p u v ∧
      (leviCivitaConnection 𝓘(ℝ, Fin d → ℂ) (UnitCurvatureCP d)).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, Fin d → ℂ)) p u v ≤ 1 :=
  unitCP_sectionalCurvature_bounds p hlin

/-- **Equation `(2.3)` (`\eqref{e22}`, Shirokov's complex projective law of cosines)**: for a
geodesic triangle in `UnitCurvatureCP d` with side lengths `a, b` issuing from `A = [u₀]` along
unit directions `v₁, v₂ ∈ u₀ᗮ` and opposite side `c = dist (γ₁ a) (γ₂ b)`,
`\cos c = \cos a \cos b + \sin a \sin b \cos α - 2 \sin²(a/2) \sin²(b/2) \sin² θ`. -/
theorem shirokov_cosine_law {d : ℕ}
    {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h₁ : ⟪u₀, v₁⟫_ℂ = 0) (h₂ : ⟪u₀, v₂⟫_ℂ = 0) (a b : ℝ) :
    let A := unitCPMk u₀ (ne_zero_of_norm_one hu₀)
    let γ₁ := unitCPGeodesic hu₀ hv₁ h₁
    let γ₂ := unitCPGeodesic hu₀ hv₂ h₂
    let u₁ : TangentSpace 𝓘(ℝ, Fin d → ℂ) A :=
      tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γ₁ 0) A (curveVelocity 𝓘(ℝ, Fin d → ℂ) γ₁ 0)
    let u₂ : TangentSpace 𝓘(ℝ, Fin d → ℂ) A :=
      tangentSpaceCast 𝓘(ℝ, Fin d → ℂ) (γ₂ 0) A (curveVelocity 𝓘(ℝ, Fin d → ℂ) γ₂ 0)
    Real.cos (dist (γ₁ a) (γ₂ b)) =
      Real.cos a * Real.cos b +
        Real.sin a * Real.sin b * Real.cos (unitCPAngleAlpha A u₁ u₂) -
        2 * Real.sin (a / 2) ^ 2 * Real.sin (b / 2) ^ 2 *
          Real.sin (unitCPAngleTheta A u₁ u₂) ^ 2 :=
  cos_dist_unitCPGeodesic_shirokov hu₀ hv₁ hv₂ h₁ h₂ a b

/-! ### 2.3 Cut-Locus Geodesic Triangle `A E X` Parallel Transport and Holonomy -/

/-- **Section 2 items `(1)` and `(2)`**: for `A = [u₀] ∈ UnitCurvatureCP 2` and cut-locus points
`E = [v₁], X = [v₂] ∈ cutLocus A` (`0 < ‖⟪v₁, v₂⟫_ℂ‖ < 1`),
(1) parallel transport of `γ_{AX}'(π)` along the minimizing cut-locus geodesic `γ_{XE}` to `E`
makes angle `ψ = unitCPAnglePsi A (γ_{AE}'(0)) (γ_{AX}'(0))` with `γ_{AE}'(π)`, and
(2) `dist E X = 2 * θ` where `θ = unitCPAngleTheta A (γ_{AE}'(0)) (γ_{AX}'(0))`. -/
theorem cutLocus_triangle_transport_and_dist
    {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin 3)}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h₁ : ⟪u₀, v₁⟫_ℂ = 0) (h₂ : ⟪u₀, v₂⟫_ℂ = 0)
    (h₁₂ : ⟪v₁, v₂⟫_ℂ ≠ 0) (h₁₂_lt : ‖⟪v₁, v₂⟫_ℂ‖ < 1) :
    let A := unitCPMk u₀ (ne_zero_of_norm_one hu₀)
    let E := unitCPMk v₁ (ne_zero_of_norm_one hv₁)
    let X := unitCPMk v₂ (ne_zero_of_norm_one hv₂)
    let γ_AE := unitCPGeodesic hu₀ hv₁ h₁
    let γ_AX := unitCPGeodesic hu₀ hv₂ h₂
    let u₁ : TangentSpace 𝓘(ℝ, Fin 2 → ℂ) A :=
      tangentSpaceCast 𝓘(ℝ, Fin 2 → ℂ) (γ_AE 0) A (curveVelocity 𝓘(ℝ, Fin 2 → ℂ) γ_AE 0)
    let u₂ : TangentSpace 𝓘(ℝ, Fin 2 → ℂ) A :=
      tangentSpaceCast 𝓘(ℝ, Fin 2 → ℂ) (γ_AX 0) A (curveVelocity 𝓘(ℝ, Fin 2 → ℂ) γ_AX 0)
    let θ := unitCPAngleTheta A u₁ u₂
    let ψ := unitCPAnglePsi A u₁ u₂
    dist E X = 2 * θ ∧
      ∃ (β : ℝ → UnitCurvatureCP 2) (hβ : IsGeodesicCurveOn 𝓘(ℝ, Fin 2 → ℂ) β (Icc 0 (2 * θ)))
        (_ : β 0 = γ_AE Real.pi) (_ : β (2 * θ) = γ_AX Real.pi),
        (∀ s ∈ Icc 0 (2 * θ), ‖curveVelocity 𝓘(ℝ, Fin 2 → ℂ) β s‖ = 1) ∧
        (∀ s ∈ Icc 0 (2 * θ), β s ∈ cutLocus A) ∧
        InnerProductGeometry.angle
          ((geodesicParallelTransport hβ (by
            have hθ0 : 0 ≤ θ := by
              dsimp only [θ]; rw [unitCPAngleTheta_def]; exact Real.arccos_nonneg _
            linarith)).symm
            (tangentSpaceCast 𝓘(ℝ, Fin 2 → ℂ) (γ_AX Real.pi) (β (2 * θ))
              (curveVelocity 𝓘(ℝ, Fin 2 → ℂ) γ_AX Real.pi)))
          (tangentSpaceCast 𝓘(ℝ, Fin 2 → ℂ) (γ_AE Real.pi) (β 0)
            (curveVelocity 𝓘(ℝ, Fin 2 → ℂ) γ_AE Real.pi)) = ψ := by
  intro A E X γ_AE γ_AX u₁ u₂ θ ψ
  refine ⟨cutLocus_dist_eq_two_theta hu₀ hv₁ hv₂ h₁ h₂, ?_⟩
  obtain ⟨β, hβ, hβ0, hβend, hspeed, hcut, hinner⟩ :=
    cutLocus_parallelTransport_inner_eq_cos_psi (d := 2) (by decide) hu₀ hv₁ hv₂ h₁ h₂ h₁₂ h₁₂_lt
  refine ⟨β, hβ, hβ0, hβend, hspeed, fun s hs ↦ mem_cutLocus_iff.mpr (hcut s hs), ?_⟩
  set w_trans := (geodesicParallelTransport hβ (by
      have hθ0 : 0 ≤ θ := by
        dsimp only [θ]; rw [unitCPAngleTheta_def]; exact Real.arccos_nonneg _
      linarith)).symm
    (tangentSpaceCast 𝓘(ℝ, Fin 2 → ℂ) (γ_AX Real.pi) (β (2 * θ))
      (curveVelocity 𝓘(ℝ, Fin 2 → ℂ) γ_AX Real.pi))
  set w_AE := tangentSpaceCast 𝓘(ℝ, Fin 2 → ℂ) (γ_AE Real.pi) (β 0)
    (curveVelocity 𝓘(ℝ, Fin 2 → ℂ) γ_AE Real.pi)
  have hcast_norm : ∀ {p q : UnitCurvatureCP 2} (hpq : p = q)
      (v : TangentSpace 𝓘(ℝ, Fin 2 → ℂ) p),
      ‖tangentSpaceCast 𝓘(ℝ, Fin 2 → ℂ) p q v‖ = ‖v‖ := by
    intro p q hpq v; subst hpq; rfl
  have hw_AE : ‖w_AE‖ = 1 := by
    dsimp only [w_AE]
    rw [hcast_norm hβ0.symm, norm_curveVelocity_unitCPGeodesic hu₀ hv₁ h₁ Real.pi]
  have hw_AX : ‖tangentSpaceCast 𝓘(ℝ, Fin 2 → ℂ) (γ_AX Real.pi) (β (2 * θ))
      (curveVelocity 𝓘(ℝ, Fin 2 → ℂ) γ_AX Real.pi)‖ = 1 := by
    rw [hcast_norm hβend.symm, norm_curveVelocity_unitCPGeodesic hu₀ hv₂ h₂ Real.pi]
  have hw_trans : ‖w_trans‖ = 1 := by
    dsimp only [w_trans]
    rw [LinearIsometryEquiv.norm_map, hw_AX]
  have hpsi_Icc : ψ ∈ Icc 0 Real.pi := by
    dsimp only [ψ]; rw [unitCPAnglePsi_def]
    split_ifs
    · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
    · exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  apply Real.injOn_cos
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ hpsi_Icc
  rw [InnerProductGeometry.cos_angle, hw_trans, hw_AE, one_mul, div_one]
  exact hinner

private theorem mfderiv_geodesicParallelSection_unitCP {d : ℕ}
    (Φ : RiemannianIsometry 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (UnitCurvatureCP d) (UnitCurvatureCP d))
    {γ : ℝ → UnitCurvatureCP d} {a b : ℝ}
    (hγ : IsGeodesicCurveOn 𝓘(ℝ, Fin d → ℂ) γ (Icc a b)) (hab : a ≤ b)
    (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) (γ a)) {t : ℝ} (ht : t ∈ Icc a b) :
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ (γ t) (geodesicParallelSection hγ hab v t) =
      geodesicParallelSection (Φ.isGeodesicCurveOn_comp_iff.mpr hγ) hab
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ (γ a) v) t := by
  have hV_coord (s : ℝ) (hs : s ∈ Icc a b) :=
    differentiableWithinAt_sectionCoord γ (geodesicParallelSection hγ hab v)
      ((contMDiffOn_geodesicParallelSection hγ hab v s hs).mdifferentiableWithinAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) _)
  have hΦ := Φ.isLocalRiemannianIsometry.contMDiff
  refine eq_geodesicParallelSection_of_alongCurveWithin_eq_zero
    (Φ.isGeodesicCurveOn_comp_iff.mpr hγ) hab
    (fun s hs ↦ hΦ.contMDiffAt.differentiableWithinAt_sectionCoord_mfderiv
      (by simp) (hγ.mdifferentiableOn s hs) (hV_coord s hs))
    (fun s hs ↦ by
      rw [← Φ.isLocalRiemannianIsometry.mfderiv_alongCurveWithin (hγ.mdifferentiableOn s hs)
        (hV_coord s hs), alongCurveWithin_geodesicParallelSection hγ hab v hs, map_zero])
    (by rw [geodesicParallelSection_apply_left]) ht

/-- **Holonomy `-1` around the equator `S¹` inside `ℝℙ² ⊆ UnitCurvatureCP 2`** (used in Section 3,
lines 305–308): for any orthonormal triple `(u₀, v₁, v₂)` in `ℂ³`, parallel transport along the
closed equator `equatorCircle hv₁ hv₂ h12` from `0` to `2 π` negates the normal arrival velocity
`γ_{AE}'(π)`. -/
theorem equator_holonomy_neg_in_rp2 {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin 3)}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h01 : ⟪u₀, v₁⟫_ℂ = 0) (h02 : ⟪u₀, v₂⟫_ℂ = 0) (h12 : ⟪v₁, v₂⟫_ℂ = 0) :
    let σ := equatorCircle hv₁ hv₂ h12
    have hσ : IsGeodesicCurveOn 𝓘(ℝ, Fin 2 → ℂ) σ (Icc 0 (2 * Real.pi)) := by
      rw [show σ = unitCPGeodesic hv₁ hv₂ h12 from equatorCircle_def hv₁ hv₂ h12]
      exact (isGeodesicCurveOn_univ.mpr (isGeodesicCurve_unitCPGeodesic hv₁ hv₂ h12)).mono
        (uniqueDiffOn_Icc (by positivity)) (subset_univ _)
    let w : TangentSpace 𝓘(ℝ, Fin 2 → ℂ) (σ 0) :=
      tangentSpaceCast 𝓘(ℝ, Fin 2 → ℂ) (unitCPGeodesic hu₀ hv₁ h01 Real.pi) (σ 0)
        (curveVelocity 𝓘(ℝ, Fin 2 → ℂ) (unitCPGeodesic hu₀ hv₁ h01) Real.pi)
    geodesicParallelTransport hσ (by positivity) w =
      tangentSpaceCast 𝓘(ℝ, Fin 2 → ℂ) (σ 0) (σ (2 * Real.pi)) (-w) := by
  intro σ hσ w
  let U := unitaryOfOrthonormalTriple hu₀ hv₁ hv₂ h01 h02 h12
  let e₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 1
  let e₂ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have he₂ : ‖e₂‖ = 1 := by simp [e₂]
  have he₀₁ : ⟪e₀, e₁⟫_ℂ = 0 := by rw [EuclideanSpace.inner_single_left]; simp [e₁]
  have he₁₂ : ⟪e₁, e₂⟫_ℂ = 0 := by rw [EuclideanSpace.inner_single_left]; simp [e₂]
  have hU0 : WithLp.toLp 2 ((U : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ WithLp.ofLp e₀) = u₀ := by
    have hr : e₀ = realVecInComplex (EuclideanSpace.single 0 1) := by
      ext j; fin_cases j <;> simp [e₀]
    rw [hr, unitaryOfOrthonormalTriple_mulVec]; simp
  have hU1 : WithLp.toLp 2 ((U : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ WithLp.ofLp e₁) = v₁ := by
    have hr : e₁ = realVecInComplex (EuclideanSpace.single 1 1) := by
      ext j; fin_cases j <;> simp [e₁]
    rw [hr, unitaryOfOrthonormalTriple_mulVec]; simp
  have hU2 : WithLp.toLp 2 ((U : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ WithLp.ofLp e₂) = v₂ := by
    have hr : e₂ = realVecInComplex (EuclideanSpace.single 2 1) := by
      ext j; fin_cases j <;> simp [e₂]
    rw [hr, unitaryOfOrthonormalTriple_mulVec]; simp
  let σ₀ := unitCPGeodesic he₁ he₂ he₁₂
  have hσ₀ : IsGeodesicCurveOn 𝓘(ℝ, Fin 2 → ℂ) σ₀ (Icc 0 (2 * Real.pi)) :=
    (isGeodesicCurveOn_univ.mpr (isGeodesicCurve_unitCPGeodesic he₁ he₂ he₁₂)).mono
      (uniqueDiffOn_Icc (by positivity)) (subset_univ _)
  let w₀ : TangentSpace 𝓘(ℝ, Fin 2 → ℂ) (σ₀ 0) :=
    tangentSpaceCast 𝓘(ℝ, Fin 2 → ℂ) (unitCPGeodesic he₀ he₁ he₀₁ Real.pi) (σ₀ 0)
      (curveVelocity 𝓘(ℝ, Fin 2 → ℂ) (unitCPGeodesic he₀ he₁ he₀₁) Real.pi)
  have hstd := realProjective_closedGeodesic_holonomy_neg (d := 2) (by decide)
  dsimp only at hstd
  have hσ_eq : σ = unitaryUnitCP 2 U ∘ σ₀ := by
    funext s
    dsimp only [σ, σ₀]
    rw [equatorCircle_apply, Function.comp_apply, unitaryUnitCP_comp_unitCPGeodesic,
      unitCPGeodesic_def, unitCPGeodesic_def]
    congr 1; simp only [unitCPGeodesicVec_def, hU1, hU2]
  have hγ_eq : unitCPGeodesic hu₀ hv₁ h01 = unitaryUnitCP 2 U ∘ unitCPGeodesic he₀ he₁ he₀₁ := by
    funext t
    rw [Function.comp_apply, unitaryUnitCP_comp_unitCPGeodesic, unitCPGeodesic_def,
      unitCPGeodesic_def]
    congr 1; simp only [unitCPGeodesicVec_def, hU0, hU1]
  have hw_heq : HEq w
      (mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) (unitaryUnitCP 2 U) (σ₀ 0) w₀) := by
    have hmap : curveVelocity 𝓘(ℝ, Fin 2 → ℂ) (unitCPGeodesic hu₀ hv₁ h01) Real.pi =
        tangentSpaceCast 𝓘(ℝ, Fin 2 → ℂ)
          (unitaryUnitCP 2 U (unitCPGeodesic he₀ he₁ he₀₁ Real.pi))
          (unitCPGeodesic hu₀ hv₁ h01 Real.pi)
          (mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) (unitaryUnitCP 2 U)
            (unitCPGeodesic he₀ he₁ he₀₁ Real.pi)
            (curveVelocity 𝓘(ℝ, Fin 2 → ℂ) (unitCPGeodesic he₀ he₁ he₀₁) Real.pi)) := by
      have hc := curveVelocityWithin_map
        ((unitaryUnitCP 2 U).mdifferentiableAt _) uniqueDiffWithinAt_univ
        (((isGeodesicCurve_iff.mp (isGeodesicCurve_unitCPGeodesic he₀ he₁ he₀₁)).1.mdifferentiable
          (by norm_num) Real.pi)).mdifferentiableWithinAt
      rw [curveVelocityWithin_univ, curveVelocityWithin_univ] at hc
      dsimp only [Function.comp_def] at hc
      generalize hγ : (fun x ↦ unitaryUnitCP 2 U (unitCPGeodesic he₀ he₁ he₀₁ x)) = γ' at hc
      have hγ' : unitCPGeodesic hu₀ hv₁ h01 = γ' := hγ_eq.trans hγ
      subst hγ'; exact hc
    have hpt1 : unitCPGeodesic he₀ he₁ he₀₁ Real.pi = σ₀ 0 := by
      dsimp only [σ₀]; rw [unitCPGeodesic_pi, unitCPGeodesic_zero]
    have hpt2 : unitCPGeodesic hu₀ hv₁ h01 Real.pi = σ 0 := by
      rw [hγ_eq, hσ_eq, Function.comp_apply, Function.comp_apply, hpt1]
    have hpt3 : σ 0 = unitaryUnitCP 2 U (σ₀ 0) := congrFun hσ_eq 0
    dsimp only [w, w₀]
    rw [hmap]
    generalize hv0 : curveVelocity 𝓘(ℝ, Fin 2 → ℂ) (unitCPGeodesic he₀ he₁ he₀₁) Real.pi = v_arr
    generalize hp1 : unitCPGeodesic he₀ he₁ he₀₁ Real.pi = p₁ at hpt1 hv0
    subst hpt1
    generalize hp2 : unitCPGeodesic hu₀ hv₁ h01 Real.pi = p₂ at hpt2
    subst hpt2
    generalize hp3 : σ 0 = p₃ at hpt3
    subst hpt3
    rfl
  have hnat := mfderiv_geodesicParallelSection_unitCP (unitaryUnitCP 2 U) hσ₀
    (show (0 : ℝ) ≤ 2 * Real.pi by positivity) w₀ ⟨by positivity, le_rfl⟩
  rw [← geodesicParallelTransport_apply, ← geodesicParallelTransport_apply] at hnat
  rw [hstd] at hnat
  have hcast_mf : ∀ {p q : UnitCurvatureCP 2} (hpq : p = q)
      (v : TangentSpace 𝓘(ℝ, Fin 2 → ℂ) p),
      mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) (unitaryUnitCP 2 U) q
        (tangentSpaceCast 𝓘(ℝ, Fin 2 → ℂ) p q v) =
      tangentSpaceCast 𝓘(ℝ, Fin 2 → ℂ) (unitaryUnitCP 2 U p) (unitaryUnitCP 2 U q)
        (mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) (unitaryUnitCP 2 U) p v) := by
    intro p q hpq v; subst hpq; rfl
  rw [hcast_mf (by dsimp only [σ₀]; simpa using (unitCPGeodesic_add_two_pi he₁ he₂ he₁₂ 0).symm)
    (-w₀), ContinuousLinearMap.map_neg] at hnat
  have htr_congr : ∀ {γ₁ γ₂ : ℝ → UnitCurvatureCP 2} (hγ : γ₁ = γ₂)
      (h₁ : IsGeodesicCurveOn 𝓘(ℝ, Fin 2 → ℂ) γ₁ (Icc 0 (2 * Real.pi)))
      (h₂ : IsGeodesicCurveOn 𝓘(ℝ, Fin 2 → ℂ) γ₂ (Icc 0 (2 * Real.pi)))
      (v₁ : TangentSpace 𝓘(ℝ, Fin 2 → ℂ) (γ₁ 0))
      (v₂ : TangentSpace 𝓘(ℝ, Fin 2 → ℂ) (γ₂ 0)),
      HEq v₁ v₂ →
      HEq (geodesicParallelTransport h₁ (by positivity) v₁)
        (geodesicParallelTransport h₂ (by positivity) v₂) := by
    intro γ₁ γ₂ hγ h₁ h₂ v₁ v₂ hv
    subst hγ; cases eq_of_heq hv; rfl
  have htr_heq := htr_congr hσ_eq hσ ((unitaryUnitCP 2 U).isGeodesicCurveOn_comp_iff.mpr hσ₀)
    w (mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) (unitaryUnitCP 2 U) (σ₀ 0) w₀) hw_heq
  refine eq_of_heq (htr_heq.trans ?_)
  rw [← hnat]
  have hcast_heq : ∀ {p₁ q₁ p₂ q₂ : UnitCurvatureCP 2} (hp : p₁ = p₂) (hq : q₁ = q₂)
      (v₁ : TangentSpace 𝓘(ℝ, Fin 2 → ℂ) p₁) (v₂ : TangentSpace 𝓘(ℝ, Fin 2 → ℂ) p₂),
      HEq v₁ v₂ →
      HEq (tangentSpaceCast 𝓘(ℝ, Fin 2 → ℂ) p₁ q₁ (-v₁))
        (tangentSpaceCast 𝓘(ℝ, Fin 2 → ℂ) p₂ q₂ (-v₂)) := by
    intro p₁ q₁ p₂ q₂ hp hq v₁ v₂ hv
    subst hp; subst hq; cases eq_of_heq hv; rfl
  exact hcast_heq (congrFun hσ_eq 0).symm (congrFun hσ_eq (2 * Real.pi)).symm _ _ hw_heq.symm

/-! ### 2.4 Right-Triangle Identity `\eqref{e23}` and Pole-to-Geodesic Distance -/

/-- Phase-rotation invariance of the antipodal poles `A', A''`: rotating `(v₁, v₂)` along the
equator by angle `α` and multiplying by any unit phase `ζ` preserves the projective points
`[equatorPolePlus v₁ v₂]` and `[equatorPoleMinus v₁ v₂]`. -/
theorem equatorPole_phaseRotation_eq {d : ℕ} {v₁ v₂ : EuclideanSpace ℂ (Fin (d + 1))}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (h12 : ⟪v₁, v₂⟫_ℂ = 0)
    (α : ℝ) (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    let w₁ := (Real.cos α : ℂ) • v₁ + (Real.sin α : ℂ) • v₂
    let w₂ := (-Real.sin α : ℂ) • v₁ + (Real.cos α : ℂ) • v₂
    have hw₁ : ‖ζ • w₁‖ = 1 := by
      have hw : w₁ = unitCPGeodesicVec v₁ v₂ (2 * α) := by
        rw [unitCPGeodesicVec_def, mul_div_cancel_left₀ _ two_ne_zero]
      rw [norm_smul, hζ, one_mul, hw]; exact norm_unitCPGeodesicVec hv₁ hv₂ h12 (2 * α)
    have hw₂ : ‖ζ • w₂‖ = 1 := by
      have hw : w₂ = unitCPGeodesicVec v₁ v₂ (2 * α + Real.pi) := by
        rw [unitCPGeodesicVec_def, show (2 * α + Real.pi) / 2 = α + Real.pi / 2 by ring,
          Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Complex.ofReal_neg]
      rw [norm_smul, hζ, one_mul, hw]; exact norm_unitCPGeodesicVec hv₁ hv₂ h12 (2 * α + Real.pi)
    have hw12 : ⟪ζ • w₁, ζ • w₂⟫_ℂ = 0 := by
      have h21 : ⟪v₂, v₁⟫_ℂ = 0 := by rw [← inner_conj_symm, h12, map_zero]
      rw [inner_smul_left, inner_smul_right]; dsimp only [w₁, w₂]
      rw [inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        h12, h21, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hv₁, hv₂,
        Complex.conj_ofReal, Complex.conj_ofReal, RCLike.ofReal_one, one_pow]
      simp only [mul_one, mul_zero, add_zero, zero_add]; ring
    unitCPMk (equatorPolePlus (ζ • w₁) (ζ • w₂))
        (ne_zero_of_norm_one (norm_equatorPolePlus hw₁ hw₂ hw12)) =
      unitCPMk (equatorPolePlus v₁ v₂)
        (ne_zero_of_norm_one (norm_equatorPolePlus hv₁ hv₂ h12)) ∧
    unitCPMk (equatorPoleMinus (ζ • w₁) (ζ • w₂))
        (ne_zero_of_norm_one (norm_equatorPoleMinus hw₁ hw₂ hw12)) =
      unitCPMk (equatorPoleMinus v₁ v₂)
        (ne_zero_of_norm_one (norm_equatorPoleMinus hv₁ hv₂ h12)) := by
  intro w₁ w₂ hw₁ hw₂ hw12
  have hζ0 : ζ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hζ; norm_num at hζ
  let e_m : ℂ := Complex.exp (-(α : ℂ) * Complex.I)
  let e_p : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  have hem_cos : (Real.cos α : ℂ) - Complex.I * (Real.sin α : ℂ) = e_m := by
    apply Complex.ext <;> simp [e_m, Complex.exp_mul_I]
  have hep_cos : (Real.cos α : ℂ) + Complex.I * (Real.sin α : ℂ) = e_p := by
    apply Complex.ext <;> simp [e_p, Complex.exp_mul_I]
  refine ⟨?_, ?_⟩
  · rw [unitCPMk_eq_iff]
    refine ⟨(ζ * e_m)⁻¹, inv_ne_zero (mul_ne_zero hζ0 (Complex.exp_ne_zero _)), ?_⟩
    have hvec : equatorPolePlus (ζ • w₁) (ζ • w₂) = (ζ * e_m) • equatorPolePlus v₁ v₂ := by
      dsimp only [w₁, w₂]
      rw [equatorPolePlus_def, equatorPolePlus_def, ← hem_cos]
      ext j; simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      ring_nf; simp only [Complex.I_sq]; ring
    rw [hvec, inv_smul_smul₀ (mul_ne_zero hζ0 (Complex.exp_ne_zero _))]
  · rw [unitCPMk_eq_iff]
    refine ⟨(ζ * e_p)⁻¹, inv_ne_zero (mul_ne_zero hζ0 (Complex.exp_ne_zero _)), ?_⟩
    have hvec : equatorPoleMinus (ζ • w₁) (ζ • w₂) = (ζ * e_p) • equatorPoleMinus v₁ v₂ := by
      dsimp only [w₁, w₂]
      rw [equatorPoleMinus_def, equatorPoleMinus_def, ← hep_cos]
      ext j; simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
      ring_nf; simp only [Complex.I_sq]; ring
    rw [hvec, inv_smul_smul₀ (mul_ne_zero hζ0 (Complex.exp_ne_zero _))]

/-- **Right spherical triangle `A' E B` in `ℝℙ²(u₀, v₁, i v₂)` (Section 2, lines 265–276 and
Section 3, lines 310–321)**: for any `t ∈ (0, π)`, the points `A' = [equatorPolePlus v₁ v₂]`,
`E = [v₁]`, and `B(t) = [cos(t/2) u₀ + sin(t/2) v₁]` lie in `rp2Subspace U'` for
`U' = unitaryOfOrthonormalTriple u₀ v₁ (i • v₂)`, their lifts on `S²(1)` form a nondegenerate
spherical right triangle at `E` (`sphericalAngle pA' pE pB = π / 2`) with legs `π / 4` and
`(π - t) / 2`, and `spherical_law_of_cosines` gives
`\cos(dist A' (B t) / 2) = \cos(\pi / 4) \cos((\pi - t) / 2) = (1 / \sqrt{2}) \sin(t / 2)`. -/
theorem rightTriangle_polePlus_in_rp2 {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin 3)}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h01 : ⟪u₀, v₁⟫_ℂ = 0) (h02 : ⟪u₀, v₂⟫_ℂ = 0) (h12 : ⟪v₁, v₂⟫_ℂ = 0)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 Real.pi) :
    have hiv₂ : ‖Complex.I • v₂‖ = 1 := by rw [norm_smul, Complex.norm_I, one_mul, hv₂]
    have h02i : ⟪u₀, Complex.I • v₂⟫_ℂ = 0 := by rw [inner_smul_right, h02, mul_zero]
    have h12i : ⟪v₁, Complex.I • v₂⟫_ℂ = 0 := by rw [inner_smul_right, h12, mul_zero]
    let U' := unitaryOfOrthonormalTriple hu₀ hv₁ hiv₂ h01 h02i h12i
    let A' := unitCPMk (equatorPolePlus v₁ v₂)
      (ne_zero_of_norm_one (norm_equatorPolePlus hv₁ hv₂ h12))
    let E := unitCPMk v₁ (ne_zero_of_norm_one hv₁)
    let B := unitCPGeodesic hu₀ hv₁ h01 t
    ∃ pE pA' pB : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      rp2Embedding U' (TauCeti.RealProjectiveSpace.mk 2 pE) = E ∧
      rp2Embedding U' (TauCeti.RealProjectiveSpace.mk 2 pA') = A' ∧
      rp2Embedding U' (TauCeti.RealProjectiveSpace.mk 2 pB) = B ∧
      LinearIndependent ℝ ![pE.1, pA'.1, pB.1] ∧
      sphericalAngle pB pE pA' = Real.pi / 2 ∧
      InnerProductGeometry.angle pE.1 pA'.1 = Real.pi / 4 ∧
      InnerProductGeometry.angle pE.1 pB.1 = (Real.pi - t) / 2 ∧
      Real.cos (dist A' B / 2) = Real.cos ((Real.pi - t) / 2) * Real.cos (Real.pi / 4) := by
  intro hiv₂ h02i h12i U' A' E B
  have ht2_pos : 0 < t / 2 := by linarith [ht.1]
  have ht2_lt : t / 2 < Real.pi / 2 := by linarith [ht.2]
  have hcos_pos : 0 < Real.cos (t / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht2_lt⟩
  have hsin_pos : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi ht2_pos (by linarith [ht2_lt])
  let vE : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  let vA' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1 / Real.sqrt 2, 1 / Real.sqrt 2]
  let vB : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![Real.cos (t / 2), Real.sin (t / 2), 0]
  have hvE_n : ‖vE‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [vE]
  have hvA'_n : ‖vA'‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [vA', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hvB_n : ‖vB‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [vB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs]
    nlinarith [Real.cos_sq_add_sin_sq (t / 2)]
  let pE : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨vE, mem_sphere_zero_iff_norm.mpr hvE_n⟩
  let pA' : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨vA', mem_sphere_zero_iff_norm.mpr hvA'_n⟩
  let pB : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨vB, mem_sphere_zero_iff_norm.mpr hvB_n⟩
  have hli : LinearIndependent ℝ ![pE.1, pA'.1, pB.1] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hg
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) hg
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) hg
    simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
      pE, pA', pB, vE, vA', vB, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_zero, zero_add, add_zero,
      mul_one] at h0 h1 h2
    have hr2 : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    have hg2 : g 2 = 0 := (mul_eq_zero.mp h0).resolve_right hcos_pos.ne'
    have hg1 : g 1 = 0 := (mul_eq_zero.mp h2).resolve_right hr2
    have hg0 : g 0 = 0 := by rw [hg1, hg2] at h1; linarith
    intro i; fin_cases i <;> assumption
  have hright : sphericalAngle pB pE pA' = Real.pi / 2 := by
    rw [sphericalAngle_def, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    have hi1 : ⟪pE.1, pB.1⟫_ℝ = Real.sin (t / 2) := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [pE, pB, vE, vB]
    have hi2 : ⟪pE.1, pA'.1⟫_ℝ = 1 / Real.sqrt 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [pE, pA', vE, vA']
    rw [hi1, hi2, PiLp.inner_apply, Fin.sum_univ_three]
    simp [pE, pA', pB, vE, vA', vB]
  have hang_EA' : InnerProductGeometry.angle pE.1 pA'.1 = Real.pi / 4 := by
    apply Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _,
      InnerProductGeometry.angle_le_pi _ _⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
    rw [InnerProductGeometry.cos_angle, hvE_n, hvA'_n, one_mul, div_one, Real.cos_pi_div_four,
      PiLp.inner_apply, Fin.sum_univ_three]
    simp only [pE, pA', vE, vA', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, RCLike.inner_apply, conj_trivial]
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [h2]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hang_EB : InnerProductGeometry.angle pE.1 pB.1 = (Real.pi - t) / 2 := by
    apply Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _,
      InnerProductGeometry.angle_le_pi _ _⟩ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [InnerProductGeometry.cos_angle, hvE_n, hvB_n, one_mul, div_one,
      show (Real.pi - t) / 2 = Real.pi / 2 - t / 2 by ring, Real.cos_pi_div_two_sub,
      PiLp.inner_apply, Fin.sum_univ_three]
    simp [pE, pB, vE, vB]
  have hrpE : rp2Embedding U' (TauCeti.RealProjectiveSpace.mk 2 pE) = E := by
    rw [rp2Embedding_mk, unitCPMk_eq_iff]
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul, unitaryOfOrthonormalTriple_mulVec]; simp [pE, vE]
  have hrpA' : rp2Embedding U' (TauCeti.RealProjectiveSpace.mk 2 pA') = A' := by
    dsimp only [A']
    rw [rp2Embedding_mk, unitCPMk_eq_iff]
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul, unitaryOfOrthonormalTriple_mulVec, equatorPolePlus_def, smul_add, smul_smul]
    simp [pA', vA', smul_smul, mul_comm _ Complex.I]
  have hrpB : rp2Embedding U' (TauCeti.RealProjectiveSpace.mk 2 pB) = B := by
    dsimp only [B]
    rw [rp2Embedding_mk, unitCPGeodesic_def, unitCPMk_eq_iff]
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul, unitaryOfOrthonormalTriple_mulVec]; simp [pB, vB, unitCPGeodesicVec_def]
  have hlaws := spherical_law_of_cosines pE.1 pA'.1 pB.1 hvE_n hvA'_n hvB_n hli
    (InnerProductGeometry.angle pA'.1 pB.1)
    (InnerProductGeometry.angle pE.1 pB.1)
    (InnerProductGeometry.angle pE.1 pA'.1)
    (sphericalAngle pA' pE pB) (sphericalAngle pB pA' pE) (sphericalAngle pE pB pA')
    rfl rfl rfl (sphericalAngle_def pA' pE pB)
    (by rw [sphericalAngle_comm, sphericalAngle_def]) (sphericalAngle_def pE pB pA')
  have hcos_hyp : Real.cos (InnerProductGeometry.angle pA'.1 pB.1) =
      Real.cos ((Real.pi - t) / 2) * Real.cos (Real.pi / 4) := by
    have h1 := hlaws.1
    rw [sphericalAngle_comm pA' pE pB, hright, Real.cos_pi_div_two, mul_zero, add_zero,
      hang_EA', hang_EB] at h1
    exact h1
  have hdot_nn : 0 ≤ ⟪pA'.1, pB.1⟫_ℝ := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [pA', pB, vA', vB, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, RCLike.inner_apply, conj_trivial]
    positivity
  have hdist_A'B : dist A' B / 2 = InnerProductGeometry.angle pA'.1 pB.1 := by
    rw [← hrpA', ← hrpB, dist_rp2Embedding, mul_div_cancel_left₀ _ two_ne_zero,
      abs_of_nonneg hdot_nn, InnerProductGeometry.angle, hvA'_n, hvB_n, one_mul, div_one]
  exact ⟨pE, pA', pB, hrpE, hrpA', hrpB, hli, hright, hang_EA', hang_EB,
    by rw [hdist_A'B, hcos_hyp]⟩

/-- **Equation `(2.4)` (`\eqref{e23}`) characterization of `mubDist`**: for `d ∈ (0, π)`,
`\cos(d / 2) = \cos((\pi - d) / 2) \cos(\pi / 4)` holds if and only if `d = mubDist`. -/
theorem cos_half_eq_cos_pi_sub_half_mul_cos_pi_div_four_iff {d : ℝ}
    (hd : d ∈ Set.Ioo 0 Real.pi) :
    Real.cos (d / 2) = Real.cos ((Real.pi - d) / 2) * Real.cos (Real.pi / 4) ↔ d = mubDist := by
  have hd2_pos : 0 < d / 2 := by linarith [hd.1]
  have hd2_lt : d / 2 < Real.pi / 2 := by linarith [hd.2]
  have hcos_pos : 0 < Real.cos (d / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hd2_lt⟩
  have hsub : Real.cos ((Real.pi - d) / 2) = Real.sin (d / 2) := by
    rw [show (Real.pi - d) / 2 = Real.pi / 2 - d / 2 by ring, Real.cos_pi_div_two_sub]
  constructor
  · intro heq
    rw [hsub, Real.cos_pi_div_four] at heq
    have hsq : Real.cos (d / 2) ^ 2 = (1 / 2) * Real.sin (d / 2) ^ 2 := by
      have h2 : Real.cos (d / 2) ^ 2 = (Real.sin (d / 2) * (Real.sqrt 2 / 2)) ^ 2 :=
        congrArg (· ^ 2) heq
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)] at h2
      linarith
    have hcs := Real.cos_sq_add_sin_sq (d / 2)
    have hc2 : Real.cos (d / 2) ^ 2 = (1 / Real.sqrt 3) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; linarith
    have hc : Real.cos (d / 2) = 1 / Real.sqrt 3 :=
      (sq_eq_sq₀ hcos_pos.le (by positivity)).mp hc2
    have h2 : d / 2 = Real.arccos (1 / Real.sqrt 3) := by
      rw [← hc, Real.arccos_cos hd2_pos.le (by linarith [hd2_lt])]
    rw [mubDist_def]; linarith
  · rintro rfl
    rw [hsub, cos_mubDist_div_two, sin_mubDist_div_two, Real.cos_pi_div_four,
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [h2, h3]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- Unified pole-to-geodesic distance theorem (combining `\eqref{e23}` and
`equatorPole_phaseRotation_eq`): for any orthonormal triple `(u₀, v₁, v₂)` in `ℂ³`, any equator
direction `w = cos α • v₁ + sin α • v₂`, and any unit phase `ζ`, the point at distance `mubDist`
from `A = [u₀]` along `γ_{A, [ζ • w]}` lies at exact geodesic distance `mubDist` from both poles
`A' = [equatorPolePlus v₁ v₂]` and `A'' = [equatorPoleMinus v₁ v₂]`. -/
theorem dist_poles_mubGeodesicPoint {u₀ v₁ v₂ : EuclideanSpace ℂ (Fin 3)}
    (hu₀ : ‖u₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h01 : ⟪u₀, v₁⟫_ℂ = 0) (h02 : ⟪u₀, v₂⟫_ℂ = 0) (h12 : ⟪v₁, v₂⟫_ℂ = 0)
    (α : ℝ) (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    let w := (Real.cos α : ℂ) • v₁ + (Real.sin α : ℂ) • v₂
    have hw : ‖ζ • w‖ = 1 := by
      have hw0 : w = unitCPGeodesicVec v₁ v₂ (2 * α) := by
        rw [unitCPGeodesicVec_def, mul_div_cancel_left₀ _ two_ne_zero]
      rw [norm_smul, hζ, one_mul, hw0]; exact norm_unitCPGeodesicVec hv₁ hv₂ h12 (2 * α)
    have h0w : ⟪u₀, ζ • w⟫_ℂ = 0 := by
      dsimp only [w]; simp [inner_smul_right, inner_add_right, h01, h02]
    let A' := unitCPMk (equatorPolePlus v₁ v₂)
      (ne_zero_of_norm_one (norm_equatorPolePlus hv₁ hv₂ h12))
    let A'' := unitCPMk (equatorPoleMinus v₁ v₂)
      (ne_zero_of_norm_one (norm_equatorPoleMinus hv₁ hv₂ h12))
    let X := unitCPGeodesic hu₀ hw h0w mubDist
    dist A' X = mubDist ∧ dist A'' X = mubDist := by
  intro w hw h0w A' A'' X
  let w₂ := (-Real.sin α : ℂ) • v₁ + (Real.cos α : ℂ) • v₂
  have hw₂ : ‖ζ • w₂‖ = 1 := by
    have hw0 : w₂ = unitCPGeodesicVec v₁ v₂ (2 * α + Real.pi) := by
      rw [unitCPGeodesicVec_def, show (2 * α + Real.pi) / 2 = α + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Complex.ofReal_neg]
    rw [norm_smul, hζ, one_mul, hw0]; exact norm_unitCPGeodesicVec hv₁ hv₂ h12 (2 * α + Real.pi)
  have h0w₂ : ⟪u₀, ζ • w₂⟫_ℂ = 0 := by
    dsimp only [w₂]; simp [inner_smul_right, inner_add_right, h01, h02]
  have hw12 : ⟪ζ • w, ζ • w₂⟫_ℂ = 0 := by
    have h21 : ⟪v₂, v₁⟫_ℂ = 0 := by rw [← inner_conj_symm, h12, map_zero]
    rw [inner_smul_left, inner_smul_right]; dsimp only [w, w₂]
    rw [inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      h12, h21, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hv₁, hv₂,
      Complex.conj_ofReal, Complex.conj_ofReal, RCLike.ofReal_one, one_pow]
    simp only [mul_one, mul_zero, add_zero, zero_add]; ring
  have ⟨hp_eq, hm_eq⟩ := equatorPole_phaseRotation_eq hv₁ hv₂ h12 α ζ hζ
  have hm := mubDist_mem_Ioo
  have h23 := (cos_half_eq_cos_pi_sub_half_mul_cos_pi_div_four_iff hm).mpr rfl
  refine ⟨?_, ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, hcos1⟩ :=
      rightTriangle_polePlus_in_rp2 hu₀ hw hw₂ h0w h0w₂ hw12 hm
    rw [hp_eq] at hcos1
    have hd_eq : dist A' X / 2 = mubDist / 2 := by
      apply Real.injOn_cos ⟨by positivity, by linarith [dist_unitCP_le_pi A' X, Real.pi_pos]⟩
        ⟨by linarith [hm.1], by linarith [hm.2, Real.pi_pos]⟩
      rw [hcos1, ← h23]
    linarith
  · have hneg_w₂ : ‖-(ζ • w₂)‖ = 1 := by rw [norm_neg, hw₂]
    have h0_neg : ⟪u₀, -(ζ • w₂)⟫_ℂ = 0 := by rw [inner_neg_right, h0w₂, neg_zero]
    have hw12_neg : ⟪ζ • w, -(ζ • w₂)⟫_ℂ = 0 := by rw [inner_neg_right, hw12, neg_zero]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hcos2⟩ :=
      rightTriangle_polePlus_in_rp2 hu₀ hw hneg_w₂ h0w h0_neg hw12_neg hm
    have hp_neg : equatorPolePlus (ζ • w) (-(ζ • w₂)) = equatorPoleMinus (ζ • w) (ζ • w₂) := by
      rw [equatorPolePlus_def, equatorPoleMinus_def, smul_neg, sub_eq_add_neg]
    have hmk_neg : unitCPMk (equatorPolePlus (ζ • w) (-(ζ • w₂)))
        (ne_zero_of_norm_one (norm_equatorPolePlus hw hneg_w₂ hw12_neg)) = A'' := by
      dsimp only [A'']
      rw [← hm_eq]; congr 1
    rw [hmk_neg] at hcos2
    have hd_eq : dist A'' X / 2 = mubDist / 2 := by
      apply Real.injOn_cos ⟨by positivity, by linarith [dist_unitCP_le_pi A'' X, Real.pi_pos]⟩
        ⟨by linarith [hm.1], by linarith [hm.2, Real.pi_pos]⟩
      rw [hcos2, ← h23]
    linarith

end

end Papers.arxiv_2405_20873
