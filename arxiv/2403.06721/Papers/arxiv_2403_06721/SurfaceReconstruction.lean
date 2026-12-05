module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victoria Bencheva, Velichka Milousheva,
   "Fundamental Theorems for Timelike Surfaces in the Minkowski 4-Space", arXiv:2403.06721,
   https://arxiv.org/abs/2403.06721, DOI: https://doi.org/10.7546/CRABS.2024.02.01. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06721.SurfaceGeometry

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Dimension.Finrank


/-!
# Parallel Mean Curvature, First Normal Space, and Fundamental Surface Reconstruction

Section 2 and Section 3 infrastructure for timelike surfaces in Minkowski 4-space
$\mathbb{R}^4_1$:

1. Parallel mean curvature vector field (`HasParallelMeanCurvVec`, characterized by
   $\beta_1 = \beta_2 = 0$ and $\nu = \mathrm{const}$) and parallel normalized mean curvature
   vector field (`HasParallelNormalizedMeanCurvVec`, characterized by $\beta_1 = \beta_2 = 0$ and
   $\nu \neq \mathrm{const}$).
2. First normal space `firstNormalSpace`, inflection points ($\mu_1 = \mu_2 = 0$, where
   $\dim \mathrm{Im}\,\sigma_p \le 1$), and non-inflection points
   ($\dim \mathrm{Im}\,\sigma_p = 2$).
3. Smooth logarithmic and second-derivative calculus helpers for $f, \nu, \lambda_i, \mu_i$.
4. General local reconstruction `exists_timelikeSurface_of_integrabilityConds6`, uniqueness
   `timelikeSurface_unique_on_ball`, and Lorentz motion rigidity
   `timelikeSurface_lorentz_rigid_on_ball` from any `C^\infty` solution of `IntegrabilityConds6`.

## Main declarations

- `Papers.arxiv_2403_06721.IsTimelikeSurface.isRegularSurfaceImmersion`,
  `Papers.arxiv_2403_06721.IsGeomFrame`,
  `Papers.arxiv_2403_06721.isGeomFrame_def`,
  `Papers.arxiv_2403_06721.invNu_eq_minkowskiNorm_meanCurvVec`,
  `Papers.arxiv_2403_06721.isGeomFrame_iff_meanCurvVec`,
  `Papers.arxiv_2403_06721.HasParallelMeanCurvVec`,
  `Papers.arxiv_2403_06721.HasParallelNormalizedMeanCurvVec`,
  `Papers.arxiv_2403_06721.hasParallelMeanCurvVec_iff`,
  `Papers.arxiv_2403_06721.hasParallelNormalizedMeanCurvVec_iff`.
- `Papers.arxiv_2403_06721.firstNormalSpace`,
  `Papers.arxiv_2403_06721.firstNormalSpace_eq_span_n1_of_mu_eq_zero`,
  `Papers.arxiv_2403_06721.finrank_firstNormalSpace_le_one_of_mu_eq_zero`,
  `Papers.arxiv_2403_06721.firstNormalSpace_eq_span_n1_n2`.
- `Papers.arxiv_2403_06721.invGamma_second_deriv_eq`,
  `Papers.arxiv_2403_06721.invGamma_second_deriv_eq_log_sq`.
- `Papers.arxiv_2403_06721.exists_timelikeSurface_of_integrabilityConds6`,
  `Papers.arxiv_2403_06721.timelikeSurface_unique_on_ball`,
  `Papers.arxiv_2403_06721.timelikeSurface_lorentz_rigid_on_ball`.

## Source correspondence

- `main.tex` (`arXiv:2403.06721`): Section 2 (parallel mean
  curvature and parallel normalized mean curvature characterizations) and Section 3 (Remark 3.1 on
  the first normal space and inflection points, and local integration of the moving-frame and
  surface PDE systems).

## Formalization Notes

None in this module.
-/

@[expose] public section

open scoped BigOperators Topology
open Filter Metric Set

namespace Papers.arxiv_2403_06721

/-! ### 1. Parallel Mean Curvature and Parallel Normalized Mean Curvature -/

section ParallelMeanCurvature

/-- Every timelike surface is automatically a regular surface immersion: `E G - F² < 0` forces
`z_u(p)` and `z_v(p)` to be linearly independent at every `p ∈ D`. -/
theorem IsTimelikeSurface.isRegularSurfaceImmersion {D : Set (ℝ × ℝ)} {z : ℝ × ℝ → R41}
    (htl : IsTimelikeSurface D z) : IsRegularSurfaceImmersion D z := by
  rw [isTimelikeSurface_iff_det_neg] at htl
  rw [isRegularSurfaceImmersion_iff]
  intro p hp a b hab
  have h1 : minkowskiInner (a • du z p + b • dv z p) (du z p) = 0 := by
    rw [hab, minkowskiInner_zero_left]
  have h2 : minkowskiInner (a • du z p + b • dv z p) (dv z p) = 0 := by
    rw [hab, minkowskiInner_zero_left]
  simp only [minkowskiInner_add_left, minkowskiInner_smul_left,
    minkowskiInner_comm (dv z p) (du z p)] at h1 h2
  have hdet : firstFundFormE z p * firstFundFormG z p - firstFundFormF z p ^ 2 ≠ 0 :=
    ne_of_lt (htl p hp)
  have ha : a * (firstFundFormE z p * firstFundFormG z p - firstFundFormF z p ^ 2) = 0 := by
    change a * firstFundFormE z p + b * firstFundFormF z p = 0 at h1
    change a * firstFundFormF z p + b * firstFundFormG z p = 0 at h2
    linear_combination firstFundFormG z p * h1 - firstFundFormF z p * h2
  have hb : b * (firstFundFormE z p * firstFundFormG z p - firstFundFormF z p ^ 2) = 0 := by
    change a * firstFundFormE z p + b * firstFundFormF z p = 0 at h1
    change a * firstFundFormF z p + b * firstFundFormG z p = 0 at h2
    linear_combination firstFundFormE z p * h2 - firstFundFormF z p * h1
  exact ⟨(mul_eq_zero.mp ha).resolve_right hdet, (mul_eq_zero.mp hb).resolve_right hdet⟩

/-- Smooth normal vector fields `(n₁, n₂)` form the geometric frame field of a non-minimal
isotropic timelike surface `(D, z, f)` if `(x, y, n₁, n₂)` is an adapted pseudo-orthonormal frame
and `ν = -f⁻² ⟨z_uv, n₁⟩ > 0` everywhere on `D`, so `H ≠ 0` and `H = ‖H‖ • n₁`. -/
def IsGeomFrame (D : Set (ℝ × ℝ)) (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ)
    (n₁ n₂ : ℝ × ℝ → R41) : Prop :=
  IsAdaptedGeomFrame D z f n₁ n₂ ∧ ∀ p ∈ D, 0 < invNu z f n₁ p

/-- Definitional unfolding of `IsGeomFrame`. -/
theorem isGeomFrame_def (D : Set (ℝ × ℝ)) (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ)
    (n₁ n₂ : ℝ × ℝ → R41) :
    IsGeomFrame D z f n₁ n₂ =
      (IsAdaptedGeomFrame D z f n₁ n₂ ∧ ∀ p ∈ D, 0 < invNu z f n₁ p) :=
  rfl

/-- Along a geometric frame of an isotropic timelike surface on an open domain `D`, the mean
curvature vector is nonvanishing and satisfies `ν = ‖H‖ > 0` and `H = ‖H‖ • n₁` at every point. -/
theorem invNu_eq_minkowskiNorm_meanCurvVec {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {n₁ n₂ : ℝ × ℝ → R41}
    (hiso : IsIsotropicTimelikeParam D z f) (hfr : IsGeomFrame D z f n₁ n₂)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    meanCurvVec z f p ≠ 0 ∧
    invNu z f n₁ p = minkowskiNorm (meanCurvVec z f p) ∧
    meanCurvVec z f p = minkowskiNorm (meanCurvVec z f p) • n₁ p := by
  have hH : meanCurvVec z f p = invNu z f n₁ p • n₁ p := meanCurvVec_eq hD hiso hfr.1 hp
  have hνpos : 0 < invNu z f n₁ p := hfr.2 p hp
  have hn11 : minkowskiInner (n₁ p) (n₁ p) = 1 :=
    (isMinkowskiGeomFrame_iff.mp (hfr.1.2.2.1 p hp)).2.2.2.1
  have hn1_ne : n₁ p ≠ 0 := fun h0 ↦ by
    rw [h0, minkowskiInner_zero_left] at hn11; norm_num at hn11
  have hHne : meanCurvVec z f p ≠ 0 := by
    rw [hH]; exact smul_ne_zero (ne_of_gt hνpos) hn1_ne
  have hnorm : minkowskiNorm (meanCurvVec z f p) = invNu z f n₁ p := by
    rw [minkowskiNorm_def, hH, minkowskiQuad_smul, ← minkowskiInner_self, hn11, mul_one,
      Real.sqrt_sq (le_of_lt hνpos)]
  exact ⟨hHne, hnorm.symm, by rw [hnorm, hH]⟩

/-- Characterization of `IsGeomFrame`: an adapted frame `(n₁, n₂)` is a geometric frame iff the
surface is free of minimal points (`H ≠ 0`) and `H = ‖H‖ • n₁` at every point of `D`. -/
theorem isGeomFrame_iff_meanCurvVec {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {n₁ n₂ : ℝ × ℝ → R41}
    (hiso : IsIsotropicTimelikeParam D z f) :
    IsGeomFrame D z f n₁ n₂ ↔
      IsAdaptedGeomFrame D z f n₁ n₂ ∧
      ∀ p ∈ D, meanCurvVec z f p ≠ 0 ∧
        meanCurvVec z f p = minkowskiNorm (meanCurvVec z f p) • n₁ p := by
  refine ⟨fun hfr ↦ ⟨hfr.1, fun p hp ↦ ?_⟩, fun ⟨hfr, hH⟩ ↦ ⟨hfr, fun p hp ↦ ?_⟩⟩
  · obtain ⟨hHne, _, hHeq⟩ := invNu_eq_minkowskiNorm_meanCurvVec hD hiso hfr hp
    exact ⟨hHne, hHeq⟩
  · obtain ⟨hHne, hHeq⟩ := hH p hp
    have h1 : invNu z f n₁ p • n₁ p = minkowskiNorm (meanCurvVec z f p) • n₁ p :=
      (meanCurvVec_eq hD hiso hfr hp).symm.trans hHeq
    have hn11 : minkowskiInner (n₁ p) (n₁ p) = 1 :=
      (isMinkowskiGeomFrame_iff.mp (hfr.2.2.1 p hp)).2.2.2.1
    have hνeq : invNu z f n₁ p = minkowskiNorm (meanCurvVec z f p) := by
      have hin := congrArg (fun w ↦ minkowskiInner w (n₁ p)) h1
      simpa only [minkowskiInner_smul_left, hn11, mul_one] using hin
    have hνne : invNu z f n₁ p ≠ 0 := fun h0 ↦ by
      have hH0 := meanCurvVec_eq hD hiso hfr hp; rw [h0, zero_smul] at hH0; exact hHne hH0
    exact lt_of_le_of_ne (by rw [hνeq, minkowskiNorm_def]; exact Real.sqrt_nonneg _) (Ne.symm hνne)

/-- A normal vector field `ξ` along `(D, z, f)` is parallel in the normal connection if
`D^⊥_u ξ = 0` for every tangent vector `u ∈ tangentPlane z p` at every `p ∈ D`. -/
def HasParallelMeanCurvVec (D : Set (ℝ × ℝ)) (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ)
    (H : ℝ × ℝ → R41) : Prop :=
  ∀ p ∈ D, ∀ u ∈ tangentPlane z p, normalConn z f p u H = 0

theorem hasParallelMeanCurvVec_def (D : Set (ℝ × ℝ)) (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ)
    (H : ℝ × ℝ → R41) :
    HasParallelMeanCurvVec D z f H =
      (∀ p ∈ D, ∀ u ∈ tangentPlane z p, normalConn z f p u H = 0) := rfl

/-- A non-minimal timelike surface has parallel normalized mean curvature vector field `n₁` (and
non-parallel mean curvature vector field) when `D^⊥_u n₁ = 0` for all tangent `u` while
`H` is not parallel in the normal connection. -/
def HasParallelNormalizedMeanCurvVec (D : Set (ℝ × ℝ)) (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ)
    (n₁ : ℝ × ℝ → R41) : Prop :=
  (∀ p ∈ D, ∀ u ∈ tangentPlane z p, normalConn z f p u n₁ = 0) ∧
    ¬ HasParallelMeanCurvVec D z f (meanCurvVec z f)

theorem hasParallelNormalizedMeanCurvVec_def (D : Set (ℝ × ℝ)) (z : ℝ × ℝ → R41)
    (f : ℝ × ℝ → ℝ) (n₁ : ℝ × ℝ → R41) :
    HasParallelNormalizedMeanCurvVec D z f n₁ =
      ((∀ p ∈ D, ∀ u ∈ tangentPlane z p, normalConn z f p u n₁ = 0) ∧
        ¬ HasParallelMeanCurvVec D z f (meanCurvVec z f)) := rfl

/-- On an open connected (`IsPreconnected`) set `D`, a differentiable map with vanishing
coordinate partial derivatives `du g = 0` and `dv g = 0` is constant on `D`. -/
theorem eq_const_of_isPreconnected_of_du_dv_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {D : Set (ℝ × ℝ)} (hD : IsOpen D) (hconn : IsPreconnected D)
    {g : ℝ × ℝ → F} (hg : DifferentiableOn ℝ g D)
    (hdu : ∀ p ∈ D, du g p = 0) (hdv : ∀ p ∈ D, dv g p = 0) :
    ∀ p ∈ D, ∀ q ∈ D, g p = g q := by
  intro p hp
  let U₁ : Set (ℝ × ℝ) := {q ∈ D | g q = g p}
  let U₂ : Set (ℝ × ℝ) := {q ∈ D | g q ≠ g p}
  have hU₁ : IsOpen U₁ := by
    rw [Metric.isOpen_iff]
    intro q ⟨hqD, hqp⟩
    obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.mp hD q hqD
    refine ⟨r, hr, fun y hy ↦ ⟨hrD hy, ?_⟩⟩
    have hconst := eq_const_on_ball_of_du_dv_eq_zero (hg.mono hrD)
      (fun w hw ↦ hdu w (hrD hw)) (fun w hw ↦ hdv w (hrD hw)) y hy
    exact hconst.trans hqp
  have hU₂ : IsOpen U₂ :=
    hg.continuousOn.isOpen_inter_preimage hD isOpen_compl_singleton
  have hdisj : Disjoint U₁ U₂ := by
    rw [Set.disjoint_left]
    intro q ⟨_, h1⟩ ⟨_, h2⟩
    exact h2 h1
  have hsub : D ⊆ U₁ ∪ U₂ := fun q hq ↦ by
    by_cases heq : g q = g p
    · exact Or.inl ⟨hq, heq⟩
    · exact Or.inr ⟨hq, heq⟩
  rcases hconn.subset_or_subset hU₁ hU₂ hdisj hsub with h1 | h2
  · intro q hq
    exact (h1 hq).2.symm
  · exact absurd rfl (h2 hp).2

private lemma normalConn_span_eq_zero_iff {D : Set (ℝ × ℝ)} {z : ℝ × ℝ → R41}
    {f : ℝ × ℝ → ℝ} (hiso : IsIsotropicTimelikeParam D z f) {p : ℝ × ℝ} (hp : p ∈ D)
    (ξ : ℝ × ℝ → R41) :
    (∀ u ∈ tangentPlane z p, normalConn z f p u ξ = 0) ↔
      normalConn z f p (isotropicUnitX z f p) ξ = 0 ∧
      normalConn z f p (isotropicUnitY z f p) ξ = 0 := by
  have hfpos : 0 < f p := hiso.2.2.1 p hp
  have hfne : f p ≠ 0 := ne_of_gt hfpos
  have hx_mem : isotropicUnitX z f p ∈ tangentPlane z p := by
    rw [mem_tangentPlane_iff]
    exact ⟨(f p)⁻¹, 0, by rw [isotropicUnitX_def, zero_smul, add_zero]⟩
  have hy_mem : isotropicUnitY z f p ∈ tangentPlane z p := by
    rw [mem_tangentPlane_iff]
    exact ⟨0, (f p)⁻¹, by rw [isotropicUnitY_def, zero_smul, zero_add]⟩
  constructor
  · intro h
    exact ⟨h _ hx_mem, h _ hy_mem⟩
  · rintro ⟨hx0, hy0⟩ u hu
    rw [mem_tangentPlane_iff] at hu
    rcases hu with ⟨a, b, rfl⟩
    have hxx := hiso.2.2.2.1 p hp
    have hxy := hiso.2.2.2.2.1 p hp
    have hyy := hiso.2.2.2.2.2 p hp
    have hsplit : normalConn z f p (a • du z p + b • dv z p) ξ =
        (a * f p) • normalConn z f p (isotropicUnitX z f p) ξ +
        (b * f p) • normalConn z f p (isotropicUnitY z f p) ξ := by
      simp only [normalConn_def, isotropicUnitX_def, isotropicUnitY_def,
        minkowskiInner_add_left, minkowskiInner_smul_left, minkowskiInner_smul_right,
        hxx, hxy, hyy]
      ext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hfne]
      ring
    rw [hsplit, hx0, hy0, smul_zero, smul_zero, add_zero]

private lemma normalConn_smul_normal1 {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {n₁ n₂ : ℝ × ℝ → R41}
    (hiso : IsIsotropicTimelikeParam D z f) (hfr : IsAdaptedGeomFrame D z f n₁ n₂)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ D) {p : ℝ × ℝ} (hp : p ∈ D) :
    normalConn z f p (isotropicUnitX z f p) (fun q ↦ φ q • n₁ q) =
      ((f p)⁻¹ * du φ p) • n₁ p + (φ p * invBeta1 f n₁ n₂ p) • n₂ p ∧
    normalConn z f p (isotropicUnitY z f p) (fun q ↦ φ q • n₁ q) =
      ((f p)⁻¹ * dv φ p) • n₁ p + (φ p * invBeta2 f n₁ n₂ p) • n₂ p := by
  have hfne : f p ≠ 0 := ne_of_gt (hiso.2.2.1 p hp)
  have hfrp := hfr.2.2.1 p hp
  obtain ⟨hxx, hxy, hyy, hn11, hn22, hn12, hxn1, hxn2, hyn1, hyn2⟩ := hfrp
  have hyx : minkowskiInner (isotropicUnitY z f p) (isotropicUnitX z f p) = -1 :=
    (minkowskiInner_comm _ _).trans hxy
  have hn1x : minkowskiInner (n₁ p) (isotropicUnitX z f p) = 0 :=
    (minkowskiInner_comm _ _).trans hxn1
  have hn1y : minkowskiInner (n₁ p) (isotropicUnitY z f p) = 0 :=
    (minkowskiInner_comm _ _).trans hyn1
  have hn2x : minkowskiInner (n₂ p) (isotropicUnitX z f p) = 0 :=
    (minkowskiInner_comm _ _).trans hxn2
  have hn2y : minkowskiInner (n₂ p) (isotropicUnitY z f p) = 0 :=
    (minkowskiInner_comm _ _).trans hyn2
  have hφp : DifferentiableAt ℝ φ p :=
    (hφ.differentiableOn one_ne_zero p hp).differentiableAt (hD.mem_nhds hp)
  have hn1p : DifferentiableAt ℝ n₁ p :=
    (hfr.1.differentiableOn (by simp) p hp).differentiableAt (hD.mem_nhds hp)
  have hdu_eq : du (fun q ↦ φ q • n₁ q) p = du φ p • n₁ p + φ p • du n₁ p :=
    du_smul hφp hn1p
  have hdv_eq : dv (fun q ↦ φ q • n₁ q) p = dv φ p • n₁ p + φ p • dv n₁ p :=
    dv_smul hφp hn1p
  have hnp_add : ∀ a b, normalProj z f p (a + b) = normalProj z f p a + normalProj z f p b := by
    intro a b
    simp only [normalProj_def, tangentProj_def, minkowskiInner_add_left]
    module
  have hnp_smul : ∀ (c : ℝ) a, normalProj z f p (c • a) = c • normalProj z f p a := by
    intro c a
    simp only [normalProj_def, tangentProj_def, minkowskiInner_smul_left]
    module
  have hnp_n1 : normalProj z f p (n₁ p) = n₁ p := by
    rw [normalProj_def, tangentProj_def, hn1y, hn1x]
    simp
  have hdu_n1 := du_normal1 hD hiso hfr hp
  have hdv_n1 := dv_normal1 hD hiso hfr hp
  have hnp_dun1 : normalProj z f p (du n₁ p) = (f p * invBeta1 f n₁ n₂ p) • n₂ p := by
    rw [hdu_n1, hnp_smul, normalProj_def, tangentProj_def]
    simp only [minkowskiInner_add_left, minkowskiInner_smul_left,
      hxy, hyy, hn2y, hxx, hyx, hn2x]
    module
  have hnp_dvn1 : normalProj z f p (dv n₁ p) = (f p * invBeta2 f n₁ n₂ p) • n₂ p := by
    rw [hdv_n1, hnp_smul, normalProj_def, tangentProj_def]
    simp only [minkowskiInner_add_left, minkowskiInner_sub_left, minkowskiInner_smul_left,
      hxy, hyy, hn2y, hxx, hyx, hn2x]
    module
  constructor
  · rw [normalConn_def, hxx, hxy, hdu_eq, hnp_add, hnp_smul, hnp_smul, hnp_n1, hnp_dun1]
    simp only [neg_neg, neg_zero, zero_smul, add_zero, smul_add, smul_smul, one_mul]
    have hc : (f p)⁻¹ * (φ p * (f p * invBeta1 f n₁ n₂ p)) = φ p * invBeta1 f n₁ n₂ p := by
      field_simp [hfne]
    rw [hc]
  · rw [normalConn_def, hyx, hyy, hdv_eq, hnp_add, hnp_smul, hnp_smul, hnp_n1, hnp_dvn1]
    simp only [neg_neg, neg_zero, zero_smul, zero_add, smul_add, smul_smul, one_mul]
    have hc : (f p)⁻¹ * (φ p * (f p * invBeta2 f n₁ n₂ p)) = φ p * invBeta2 f n₁ n₂ p := by
      field_simp [hfne]
    rw [hc]

/-- Parallelism of the normalized mean curvature vector field `n₁` (`D^⊥ n₁ = 0`) is equivalent
to `β₁ = β₂ = 0`. -/
theorem normalConn_normal1_eq_zero_iff {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {n₁ n₂ : ℝ × ℝ → R41}
    (hiso : IsIsotropicTimelikeParam D z f) (hfr : IsAdaptedGeomFrame D z f n₁ n₂) :
    (∀ p ∈ D, ∀ u ∈ tangentPlane z p, normalConn z f p u n₁ = 0) ↔
      ∀ p ∈ D, invBeta1 f n₁ n₂ p = 0 ∧ invBeta2 f n₁ n₂ p = 0 := by
  refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · obtain ⟨hx0, hy0⟩ := (normalConn_span_eq_zero_iff hiso hp n₁).mp (h p hp)
    obtain ⟨hcx, hcy, _⟩ := normalConn_and_shapeOperator_formulas hD hiso hfr hp
    rw [hcx] at hx0
    rw [hcy] at hy0
    have hn2_ne : n₂ p ≠ 0 := fun h0 ↦ by
      have h22 := (isMinkowskiGeomFrame_iff.mp (hfr.2.2.1 p hp)).2.2.2.2.1
      rw [h0, minkowskiInner_zero_left] at h22
      norm_num at h22
    exact ⟨(smul_eq_zero.mp hx0).resolve_right hn2_ne,
      (smul_eq_zero.mp hy0).resolve_right hn2_ne⟩
  · rw [normalConn_span_eq_zero_iff hiso hp n₁]
    obtain ⟨hcx, hcy, _⟩ := normalConn_and_shapeOperator_formulas hD hiso hfr hp
    simp [hcx, hcy, h p hp]

/-- On a connected open non-minimal timelike surface `(D, z, f)`, the mean curvature vector
field `H = ν n₁` is parallel in the normal connection if and only if `β₁ = β₂ = 0` and `ν` is
constant. -/
theorem hasParallelMeanCurvVec_iff {D : Set (ℝ × ℝ)} (hD : IsOpen D) (hconn : IsPreconnected D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {n₁ n₂ : ℝ × ℝ → R41}
    (hiso : IsIsotropicTimelikeParam D z f) (hfr : IsAdaptedGeomFrame D z f n₁ n₂)
    (hnonmin : ∀ p ∈ D, meanCurvVec z f p ≠ 0) :
    HasParallelMeanCurvVec D z f (meanCurvVec z f) ↔
      (∀ p ∈ D, invBeta1 f n₁ n₂ p = 0 ∧ invBeta2 f n₁ n₂ p = 0) ∧
      ∃ c : ℝ, ∀ p ∈ D, invNu z f n₁ p = c := by
  have hν_sm := (contDiffOn_invariants hD hiso hfr).1
  have hν_ne : ∀ p ∈ D, invNu z f n₁ p ≠ 0 := fun p hp h0 ↦ by
    have hH := meanCurvVec_eq hD hiso hfr hp
    rw [h0, zero_smul] at hH
    exact hnonmin p hp hH
  have hconn_eq : ∀ p ∈ D,
      normalConn z f p (isotropicUnitX z f p) (meanCurvVec z f) =
        ((f p)⁻¹ * du (invNu z f n₁) p) • n₁ p +
        (invNu z f n₁ p * invBeta1 f n₁ n₂ p) • n₂ p ∧
      normalConn z f p (isotropicUnitY z f p) (meanCurvVec z f) =
        ((f p)⁻¹ * dv (invNu z f n₁) p) • n₁ p +
        (invNu z f n₁ p * invBeta2 f n₁ n₂ p) • n₂ p := fun p hp ↦ by
    have hev : meanCurvVec z f =ᶠ[𝓝 p] fun q ↦ invNu z f n₁ q • n₁ q :=
      Filter.eventuallyEq_of_mem (hD.mem_nhds hp)
        fun q hq ↦ meanCurvVec_eq hD hiso hfr hq
    have hdu : du (meanCurvVec z f) p = du (fun q ↦ invNu z f n₁ q • n₁ q) p :=
      du_congr_of_eventuallyEq hev
    have hdv : dv (meanCurvVec z f) p = dv (fun q ↦ invNu z f n₁ q • n₁ q) p :=
      dv_congr_of_eventuallyEq hev
    obtain ⟨hx_smul, hy_smul⟩ := normalConn_smul_normal1 hD hiso hfr
      (hν_sm.of_le (by simp)) hp
    have hnc : ∀ u, normalConn z f p u (meanCurvVec z f) =
        normalConn z f p u (fun q ↦ invNu z f n₁ q • n₁ q) := fun u ↦ by
      simp only [normalConn_def, hdu, hdv]
    exact ⟨(hnc _).trans hx_smul, (hnc _).trans hy_smul⟩
  constructor
  · intro hpar
    have hcoeff : ∀ p ∈ D, du (invNu z f n₁) p = 0 ∧ dv (invNu z f n₁) p = 0 ∧
        invBeta1 f n₁ n₂ p = 0 ∧ invBeta2 f n₁ n₂ p = 0 := fun p hp ↦ by
      have hfne : f p ≠ 0 := ne_of_gt (hiso.2.2.1 p hp)
      obtain ⟨hx0, hy0⟩ := (normalConn_span_eq_zero_iff hiso hp (meanCurvVec z f)).mp (hpar p hp)
      obtain ⟨hx_eq, hy_eq⟩ := hconn_eq p hp
      rw [hx_eq] at hx0
      rw [hy_eq] at hy0
      have hfrp := hfr.2.2.1 p hp
      have h11 := (isMinkowskiGeomFrame_iff.mp hfrp).2.2.2.1
      have h12 := (isMinkowskiGeomFrame_iff.mp hfrp).2.2.2.2.2.1
      have h22 := (isMinkowskiGeomFrame_iff.mp hfrp).2.2.2.2.1
      have h21 : minkowskiInner (n₂ p) (n₁ p) = 0 := (minkowskiInner_comm _ _).trans h12
      have hx1 : (f p)⁻¹ * du (invNu z f n₁) p = 0 := by
        have h := congrArg (fun w ↦ minkowskiInner w (n₁ p)) hx0
        simp only [minkowskiInner_add_left, minkowskiInner_smul_left, minkowskiInner_zero_left,
          h11, h21, mul_zero, add_zero, mul_one] at h
        exact h
      have hx2 : invNu z f n₁ p * invBeta1 f n₁ n₂ p = 0 := by
        have h := congrArg (fun w ↦ minkowskiInner w (n₂ p)) hx0
        simp only [minkowskiInner_add_left, minkowskiInner_smul_left, minkowskiInner_zero_left,
          h12, h22, mul_zero, zero_add, mul_one] at h
        exact h
      have hy1 : (f p)⁻¹ * dv (invNu z f n₁) p = 0 := by
        have h := congrArg (fun w ↦ minkowskiInner w (n₁ p)) hy0
        simp only [minkowskiInner_add_left, minkowskiInner_smul_left, minkowskiInner_zero_left,
          h11, h21, mul_zero, add_zero, mul_one] at h
        exact h
      have hy2 : invNu z f n₁ p * invBeta2 f n₁ n₂ p = 0 := by
        have h := congrArg (fun w ↦ minkowskiInner w (n₂ p)) hy0
        simp only [minkowskiInner_add_left, minkowskiInner_smul_left, minkowskiInner_zero_left,
          h12, h22, mul_zero, zero_add, mul_one] at h
        exact h
      refine ⟨(mul_eq_zero.mp hx1).resolve_left (inv_ne_zero hfne),
        (mul_eq_zero.mp hy1).resolve_left (inv_ne_zero hfne),
        (mul_eq_zero.mp hx2).resolve_left (hν_ne p hp),
        (mul_eq_zero.mp hy2).resolve_left (hν_ne p hp)⟩
    refine ⟨fun p hp ↦ ⟨(hcoeff p hp).2.2.1, (hcoeff p hp).2.2.2⟩, ?_⟩
    by_cases hne : D.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      refine ⟨invNu z f n₁ p₀, fun p hp ↦ ?_⟩
      exact eq_const_of_isPreconnected_of_du_dv_eq_zero hD hconn
        (hν_sm.differentiableOn (by simp))
        (fun q hq ↦ (hcoeff q hq).1) (fun q hq ↦ (hcoeff q hq).2.1) p hp p₀ hp₀
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨0, fun _ hp ↦ False.elim hp⟩
  · rintro ⟨hβ, c, hconst⟩ p hp
    rw [normalConn_span_eq_zero_iff hiso hp (meanCurvVec z f)]
    obtain ⟨hx_eq, hy_eq⟩ := hconn_eq p hp
    have hev : invNu z f n₁ =ᶠ[𝓝 p] fun _ ↦ c :=
      Filter.eventuallyEq_of_mem (hD.mem_nhds hp) hconst
    have hdu0 : du (invNu z f n₁) p = 0 :=
      (du_congr_of_eventuallyEq hev).trans (du_const c p)
    have hdv0 : dv (invNu z f n₁) p = 0 :=
      (dv_congr_of_eventuallyEq hev).trans (dv_const c p)
    simp [hx_eq, hy_eq, hdu0, hdv0, hβ p hp]

/-- On a connected open non-minimal timelike surface `(D, z, f)`, the surface has parallel
normalized mean curvature vector field (`D^⊥ n₁ = 0` and `D^⊥ H ≠ 0`) if and only if
`β₁ = β₂ = 0` and `ν` is not constant. -/
theorem hasParallelNormalizedMeanCurvVec_iff {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hconn : IsPreconnected D) {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {n₁ n₂ : ℝ × ℝ → R41}
    (hiso : IsIsotropicTimelikeParam D z f) (hfr : IsAdaptedGeomFrame D z f n₁ n₂)
    (hnonmin : ∀ p ∈ D, meanCurvVec z f p ≠ 0) :
    HasParallelNormalizedMeanCurvVec D z f n₁ ↔
      (∀ p ∈ D, invBeta1 f n₁ n₂ p = 0 ∧ invBeta2 f n₁ n₂ p = 0) ∧
      ¬ ∃ c : ℝ, ∀ p ∈ D, invNu z f n₁ p = c := by
  rw [hasParallelNormalizedMeanCurvVec_def, normalConn_normal1_eq_zero_iff hD hiso hfr,
    hasParallelMeanCurvVec_iff hD hconn hiso hfr hnonmin]
  tauto

end ParallelMeanCurvature

/-! ### 2. First Normal Space and Inflection Points -/

section FirstNormalSpace

/-- The first normal space `Im σ_p = span {σ(u, v) | u, v ∈ T_p M²}` at point `p`. -/
noncomputable def firstNormalSpace (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    Submodule ℝ R41 :=
  Submodule.span ℝ {w : R41 | ∃ u ∈ tangentPlane z p, ∃ v ∈ tangentPlane z p,
    w = secondFundForm z f p u v}

theorem firstNormalSpace_def (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    firstNormalSpace z f p = Submodule.span ℝ {w : R41 | ∃ u ∈ tangentPlane z p,
      ∃ v ∈ tangentPlane z p, w = secondFundForm z f p u v} := rfl

lemma secondFundForm_add_left (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (u₁ u₂ v : R41) :
    secondFundForm z f p (u₁ + u₂) v =
      secondFundForm z f p u₁ v + secondFundForm z f p u₂ v := by
  simp only [secondFundForm_def, minkowskiInner_add_left]
  module

lemma secondFundForm_smul_left (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (c : ℝ) (u v : R41) :
    secondFundForm z f p (c • u) v = c • secondFundForm z f p u v := by
  simp only [secondFundForm_def, minkowskiInner_smul_left]
  module

lemma secondFundForm_add_right (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (u v₁ v₂ : R41) :
    secondFundForm z f p u (v₁ + v₂) =
      secondFundForm z f p u v₁ + secondFundForm z f p u v₂ := by
  simp only [secondFundForm_def, minkowskiInner_add_left]
  module

lemma secondFundForm_smul_right (z : ℝ × ℝ → R41) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (c : ℝ) (u v : R41) :
    secondFundForm z f p u (c • v) = c • secondFundForm z f p u v := by
  simp only [secondFundForm_def, minkowskiInner_smul_left]
  module

/-- Symmetry of the second fundamental tensor `σ(u, v) = σ(v, u)` along an adapted geometric
frame. -/
theorem secondFundForm_symm {D : Set (ℝ × ℝ)} (hD : IsOpen D) {z : ℝ × ℝ → R41}
    {f : ℝ × ℝ → ℝ} {n₁ n₂ : ℝ × ℝ → R41} (hiso : IsIsotropicTimelikeParam D z f)
    (hfr : IsAdaptedGeomFrame D z f n₁ n₂) {p : ℝ × ℝ} (hp : p ∈ D) (u v : R41) :
    secondFundForm z f p u v = secondFundForm z f p v u := by
  have hfrp := hfr.2.2.1 p hp
  have hduy := du_isotropicUnitY hD hiso hfr hp
  have hdvx := dv_isotropicUnitX hD hiso hfr hp
  have hn1p : normalProj z f p (du (isotropicUnitY z f) p) =
      normalProj z f p (dv (isotropicUnitX z f) p) := by
    have hexp : ∀ w, normalProj z f p w =
        (minkowskiInner w (n₁ p)) • n₁ p + (minkowskiInner w (n₂ p)) • n₂ p := fun w ↦ by
      have h := eq_geomFrame_expansion hfrp w
      rw [normalProj_def, tangentProj_def]
      conv_lhs => arg 1; rw [h]
      module
    rw [hexp, hexp, hduy, hdvx]
    simp only [minkowskiInner_smul_left, minkowskiInner_sub_left,
      hfrp.2.2.2.2.2.2.2.2.1, hfrp.2.2.2.2.2.2.1, hfrp.2.2.2.1, hfrp.2.2.2.2.2.1,
      hfrp.2.2.2.2.2.2.2.2.2, hfrp.2.2.2.2.2.2.2.1]
    module
  simp only [secondFundForm_def, hn1p]
  module

/-- The first normal space `Im σ_p` is spanned by `{σ(x, x), σ(x, y), σ(y, y)}` along the
null frame `{x, y}`. -/
theorem firstNormalSpace_eq_span_basis {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {n₁ n₂ : ℝ × ℝ → R41}
    (hiso : IsIsotropicTimelikeParam D z f) (hfr : IsAdaptedGeomFrame D z f n₁ n₂)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    let x := isotropicUnitX z f p
    let y := isotropicUnitY z f p
    firstNormalSpace z f p = Submodule.span ℝ
      {secondFundForm z f p x x, secondFundForm z f p x y, secondFundForm z f p y y} := by
  intro x y
  have hfpos : 0 < f p := hiso.2.2.1 p hp
  have hx_mem : x ∈ tangentPlane z p := by
    rw [mem_tangentPlane_iff]
    exact ⟨(f p)⁻¹, 0, by simp [x, isotropicUnitX_def]⟩
  have hy_mem : y ∈ tangentPlane z p := by
    rw [mem_tangentPlane_iff]
    exact ⟨0, (f p)⁻¹, by simp [y, isotropicUnitY_def]⟩
  apply le_antisymm
  · rw [firstNormalSpace_def, Submodule.span_le]
    rintro w ⟨u, hu, v, hv, rfl⟩
    rw [mem_tangentPlane_iff] at hu hv
    rcases hu with ⟨a₁, b₁, rfl⟩
    rcases hv with ⟨a₂, b₂, rfl⟩
    have hdu_eq : du z p = f p • x := du_eq_smul_isotropicUnitX (ne_of_gt hfpos)
    have hdv_eq : dv z p = f p • y := dv_eq_smul_isotropicUnitY (ne_of_gt hfpos)
    have hsymm : secondFundForm z f p y x = secondFundForm z f p x y :=
      secondFundForm_symm hD hiso hfr hp y x
    have hexp : secondFundForm z f p (a₁ • du z p + b₁ • dv z p) (a₂ • du z p + b₂ • dv z p) =
        ((a₁ * f p) * (a₂ * f p)) • secondFundForm z f p x x +
        ((a₁ * f p) * (b₂ * f p) + (b₁ * f p) * (a₂ * f p)) • secondFundForm z f p x y +
        ((b₁ * f p) * (b₂ * f p)) • secondFundForm z f p y y := by
      rw [hdu_eq, hdv_eq]
      simp only [secondFundForm_add_left, secondFundForm_add_right,
        secondFundForm_smul_left, secondFundForm_smul_right, hsymm]
      module
    rw [hexp]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rw [Submodule.span_le]
    intro w hw
    rcases hw with rfl | rfl | rfl
    · exact Submodule.subset_span ⟨x, hx_mem, x, hx_mem, rfl⟩
    · exact Submodule.subset_span ⟨x, hx_mem, y, hy_mem, rfl⟩
    · exact Submodule.subset_span ⟨y, hy_mem, y, hy_mem, rfl⟩

/-- At an inflection point (`μ₁(p) = μ₂(p) = 0`) with nonzero second fundamental tensor, the
first normal space is spanned by `n₁(p)` and is one-dimensional. -/
theorem firstNormalSpace_eq_span_n1_of_mu_eq_zero {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {n₁ n₂ : ℝ × ℝ → R41}
    (hiso : IsIsotropicTimelikeParam D z f) (hfr : IsAdaptedGeomFrame D z f n₁ n₂)
    {p : ℝ × ℝ} (hp : p ∈ D) (hμ₁ : invMu1 z f n₂ p = 0) (hμ₂ : invMu2 z f n₂ p = 0)
    (hnonflat : invNu z f n₁ p ≠ 0 ∨ invLambda1 z f n₁ p ≠ 0 ∨ invLambda2 z f n₁ p ≠ 0) :
    firstNormalSpace z f p = Submodule.span ℝ {n₁ p} ∧
      Module.finrank ℝ (firstNormalSpace z f p) = 1 := by
  have hfpos : 0 < f p := hiso.2.2.1 p hp
  have hx_mem : isotropicUnitX z f p ∈ tangentPlane z p := by
    rw [mem_tangentPlane_iff]
    exact ⟨(f p)⁻¹, 0, by rw [isotropicUnitX_def, zero_smul, add_zero]⟩
  have hy_mem : isotropicUnitY z f p ∈ tangentPlane z p := by
    rw [mem_tangentPlane_iff]
    exact ⟨0, (f p)⁻¹, by rw [isotropicUnitY_def, zero_smul, zero_add]⟩
  obtain ⟨hsxx, hsxy, hsyy, _⟩ := secondFundForm_formulas hD hiso hfr hp
  rw [hμ₁, zero_smul, add_zero] at hsxx
  rw [hμ₂, zero_smul, add_zero] at hsyy
  have hspan : firstNormalSpace z f p = Submodule.span ℝ {n₁ p} := by
    rw [firstNormalSpace_eq_span_basis hD hiso hfr hp, hsxx, hsxy, hsyy]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro w (rfl | rfl | rfl) <;>
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem]
      rcases hnonflat with hν | hlam₁ | hlam₂
      · have h1 : (-invNu z f n₁ p)⁻¹ • ((-invNu z f n₁ p) • n₁ p) = n₁ p := by
          rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hν), one_smul]
        have hmem : (-invNu z f n₁ p)⁻¹ • ((-invNu z f n₁ p) • n₁ p) ∈ Submodule.span ℝ
            {invLambda1 z f n₁ p • n₁ p, -invNu z f n₁ p • n₁ p,
              invLambda2 z f n₁ p • n₁ p} :=
          Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        rwa [h1] at hmem
      · have h1 : (invLambda1 z f n₁ p)⁻¹ • (invLambda1 z f n₁ p • n₁ p) = n₁ p := by
          rw [smul_smul, inv_mul_cancel₀ hlam₁, one_smul]
        have hmem : (invLambda1 z f n₁ p)⁻¹ • (invLambda1 z f n₁ p • n₁ p) ∈ Submodule.span ℝ
            {invLambda1 z f n₁ p • n₁ p, -invNu z f n₁ p • n₁ p,
              invLambda2 z f n₁ p • n₁ p} :=
          Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        rwa [h1] at hmem
      · have h1 : (invLambda2 z f n₁ p)⁻¹ • (invLambda2 z f n₁ p • n₁ p) = n₁ p := by
          rw [smul_smul, inv_mul_cancel₀ hlam₂, one_smul]
        have hmem : (invLambda2 z f n₁ p)⁻¹ • (invLambda2 z f n₁ p • n₁ p) ∈ Submodule.span ℝ
            {invLambda1 z f n₁ p • n₁ p, -invNu z f n₁ p • n₁ p,
              invLambda2 z f n₁ p • n₁ p} :=
          Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        rwa [h1] at hmem
  have hn1_ne : n₁ p ≠ 0 := fun h0 ↦ by
    have h11 := (isMinkowskiGeomFrame_iff.mp (hfr.2.2.1 p hp)).2.2.2.1
    rw [h0, minkowskiInner_zero_left] at h11
    norm_num at h11
  exact ⟨hspan, hspan ▸ finrank_span_singleton hn1_ne⟩

/-- At any inflection point (`μ₁(p) = μ₂(p) = 0`), the first normal space satisfies
`dim Im σ_p ≤ 1`. -/
theorem finrank_firstNormalSpace_le_one_of_mu_eq_zero {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {n₁ n₂ : ℝ × ℝ → R41}
    (hiso : IsIsotropicTimelikeParam D z f) (hfr : IsAdaptedGeomFrame D z f n₁ n₂)
    {p : ℝ × ℝ} (hp : p ∈ D) (hμ₁ : invMu1 z f n₂ p = 0) (hμ₂ : invMu2 z f n₂ p = 0) :
    Module.finrank ℝ (firstNormalSpace z f p) ≤ 1 := by
  obtain ⟨hsxx, hsxy, hsyy, _⟩ := secondFundForm_formulas hD hiso hfr hp
  rw [hμ₁, zero_smul, add_zero] at hsxx
  rw [hμ₂, zero_smul, add_zero] at hsyy
  have hle : firstNormalSpace z f p ≤ Submodule.span ℝ {n₁ p} := by
    rw [firstNormalSpace_eq_span_basis hD hiso hfr hp, hsxx, hsxy, hsyy, Submodule.span_le]
    rintro w (rfl | rfl | rfl) <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hn1_ne : n₁ p ≠ 0 := fun h0 ↦ by
    have h11 := (isMinkowskiGeomFrame_iff.mp (hfr.2.2.1 p hp)).2.2.2.1
    rw [h0, minkowskiInner_zero_left] at h11
    norm_num at h11
  exact (Submodule.finrank_mono hle).trans_eq (finrank_span_singleton hn1_ne)

/-- At any non-minimal point with `μ₁(p) ≠ 0` or `μ₂(p) ≠ 0`, the first normal space equals
`span{n₁(p), n₂(p)}` and is two-dimensional. -/
theorem firstNormalSpace_eq_span_n1_n2 {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f : ℝ × ℝ → ℝ} {n₁ n₂ : ℝ × ℝ → R41}
    (hiso : IsIsotropicTimelikeParam D z f) (hfr : IsAdaptedGeomFrame D z f n₁ n₂)
    {p : ℝ × ℝ} (hp : p ∈ D) (hν : invNu z f n₁ p ≠ 0)
    (hμ : invMu1 z f n₂ p ≠ 0 ∨ invMu2 z f n₂ p ≠ 0) :
    firstNormalSpace z f p = Submodule.span ℝ {n₁ p, n₂ p} ∧
      Module.finrank ℝ (firstNormalSpace z f p) = 2 := by
  obtain ⟨hsxx, hsxy, hsyy, _⟩ := secondFundForm_formulas hD hiso hfr hp
  have hspan : firstNormalSpace z f p = Submodule.span ℝ {n₁ p, n₂ p} := by
    rw [firstNormalSpace_eq_span_basis hD hiso hfr hp, hsxx, hsxy, hsyy]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro w (rfl | rfl | rfl)
      · exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · rw [Submodule.span_le]
      have hn1_mem : n₁ p ∈ Submodule.span ℝ
          {invLambda1 z f n₁ p • n₁ p + invMu1 z f n₂ p • n₂ p,
           -invNu z f n₁ p • n₁ p,
           invLambda2 z f n₁ p • n₁ p + invMu2 z f n₂ p • n₂ p} := by
        have h1 : (-invNu z f n₁ p)⁻¹ • ((-invNu z f n₁ p) • n₁ p) = n₁ p := by
          rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hν), one_smul]
        have hmem : (-invNu z f n₁ p)⁻¹ • ((-invNu z f n₁ p) • n₁ p) ∈ Submodule.span ℝ
            {invLambda1 z f n₁ p • n₁ p + invMu1 z f n₂ p • n₂ p,
             -invNu z f n₁ p • n₁ p,
             invLambda2 z f n₁ p • n₁ p + invMu2 z f n₂ p • n₂ p} :=
          Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        rwa [h1] at hmem
      have hn2_mem : n₂ p ∈ Submodule.span ℝ
          {invLambda1 z f n₁ p • n₁ p + invMu1 z f n₂ p • n₂ p,
           -invNu z f n₁ p • n₁ p,
           invLambda2 z f n₁ p • n₁ p + invMu2 z f n₂ p • n₂ p} := by
        rcases hμ with hμ₁ | hμ₂
        · have h1 : (invMu1 z f n₂ p)⁻¹ •
              ((invLambda1 z f n₁ p • n₁ p + invMu1 z f n₂ p • n₂ p) -
                invLambda1 z f n₁ p • n₁ p) = n₂ p := by
            have hs : (invLambda1 z f n₁ p • n₁ p + invMu1 z f n₂ p • n₂ p) -
                invLambda1 z f n₁ p • n₁ p = invMu1 z f n₂ p • n₂ p := by module
            rw [hs, smul_smul, inv_mul_cancel₀ hμ₁, one_smul]
          have hmem : (invMu1 z f n₂ p)⁻¹ •
              ((invLambda1 z f n₁ p • n₁ p + invMu1 z f n₂ p • n₂ p) -
                invLambda1 z f n₁ p • n₁ p) ∈ Submodule.span ℝ
              {invLambda1 z f n₁ p • n₁ p + invMu1 z f n₂ p • n₂ p,
               -invNu z f n₁ p • n₁ p,
               invLambda2 z f n₁ p • n₁ p + invMu2 z f n₂ p • n₂ p} :=
            Submodule.smul_mem _ _ (Submodule.sub_mem _
              (Submodule.subset_span (by simp)) (Submodule.smul_mem _ _ hn1_mem))
          rwa [h1] at hmem
        · have h1 : (invMu2 z f n₂ p)⁻¹ •
              ((invLambda2 z f n₁ p • n₁ p + invMu2 z f n₂ p • n₂ p) -
                invLambda2 z f n₁ p • n₁ p) = n₂ p := by
            have hs : (invLambda2 z f n₁ p • n₁ p + invMu2 z f n₂ p • n₂ p) -
                invLambda2 z f n₁ p • n₁ p = invMu2 z f n₂ p • n₂ p := by module
            rw [hs, smul_smul, inv_mul_cancel₀ hμ₂, one_smul]
          have hmem : (invMu2 z f n₂ p)⁻¹ •
              ((invLambda2 z f n₁ p • n₁ p + invMu2 z f n₂ p • n₂ p) -
                invLambda2 z f n₁ p • n₁ p) ∈ Submodule.span ℝ
              {invLambda1 z f n₁ p • n₁ p + invMu1 z f n₂ p • n₂ p,
               -invNu z f n₁ p • n₁ p,
               invLambda2 z f n₁ p • n₁ p + invMu2 z f n₂ p • n₂ p} :=
            Submodule.smul_mem _ _ (Submodule.sub_mem _
              (Submodule.subset_span (by simp)) (Submodule.smul_mem _ _ hn1_mem))
          rwa [h1] at hmem
      rintro w (rfl | rfl)
      · exact hn1_mem
      · exact hn2_mem
  have hli : LinearIndependent ℝ ![n₁ p, n₂ p] := by
    have h4 := (geomFrame_linearIndependent (hfr.2.2.1 p hp)).comp ![2, 3] (by decide)
    convert h4 using 1
    ext i
    fin_cases i <;> rfl
  have hset : ({n₁ p, n₂ p} : Set R41) = Set.range ![n₁ p, n₂ p] := by
    ext w
    simp [or_comm]
  refine ⟨hspan, ?_⟩
  rw [hspan, hset, finrank_span_eq_card hli, Fintype.card_fin]

end FirstNormalSpace

/-! ### 3. Smooth Logarithmic and Second-Derivative Calculus Helpers -/

section SmoothLogCalculus

lemma contDiffOn_log_sq {n : ℕ∞} {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hf : ContDiffOn ℝ n f D) (hf0 : ∀ p ∈ D, f p ≠ 0) :
    ContDiffOn ℝ n (fun q ↦ Real.log (f q ^ 2)) D :=
  (hf.pow 2).log fun p hp ↦ pow_ne_zero 2 (hf0 p hp)

lemma contDiffOn_log_pow4 {n : ℕ∞} {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hf : ContDiffOn ℝ n f D) (hf0 : ∀ p ∈ D, f p ≠ 0) :
    ContDiffOn ℝ n (fun q ↦ Real.log (f q ^ 4)) D :=
  (hf.pow 4).log fun p hp ↦ pow_ne_zero 4 (hf0 p hp)

lemma contDiffOn_log_abs {n : ℕ∞} {φ : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hφ : ContDiffOn ℝ n φ D) (hφ0 : ∀ p ∈ D, φ p ≠ 0) :
    ContDiffOn ℝ n (fun q ↦ Real.log |φ q|) D := by
  intro p hp
  have hcont : ContinuousAt φ p := (hφ.continuousOn p hp).continuousAt (hD.mem_nhds hp)
  have hφat : ContDiffAt ℝ n φ p := hφ.contDiffAt (hD.mem_nhds hp)
  rcases ne_iff_lt_or_gt.mp (hφ0 p hp) with hneg | hpos
  · have hev : (fun q ↦ Real.log |φ q|) =ᶠ[𝓝 p] fun q ↦ Real.log (-φ q) := by
      filter_upwards [hcont (eventually_lt_nhds hneg)] with q hq
      rw [abs_of_neg hq]
    exact (hφat.neg.log (neg_ne_zero.mpr (hφ0 p hp))).congr_of_eventuallyEq hev
      |>.contDiffWithinAt
  · have hev : (fun q ↦ Real.log |φ q|) =ᶠ[𝓝 p] fun q ↦ Real.log (φ q) := by
      filter_upwards [hcont (eventually_gt_nhds hpos)] with q hq
      rw [abs_of_pos hq]
    exact (hφat.log (hφ0 p hp)).congr_of_eventuallyEq hev |>.contDiffWithinAt

lemma du_log_sq {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hf0 : f p ≠ 0) :
    du (fun q ↦ Real.log (f q ^ 2)) p = 2 * du f p / f p := by
  have h1 := du_log (hf.pow 2) (pow_ne_zero 2 hf0)
  have h2 := du_pow hf 2
  change du (fun q ↦ Real.log (f q ^ 2)) p = du (fun q ↦ f q ^ 2) p / f p ^ 2 at h1
  change du (fun q ↦ f q ^ 2) p = 2 * f p ^ (2 - 1) * du f p at h2
  rw [h1, h2]
  norm_num
  field_simp [hf0]

lemma dv_log_sq {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hf0 : f p ≠ 0) :
    dv (fun q ↦ Real.log (f q ^ 2)) p = 2 * dv f p / f p := by
  have h1 := dv_log (hf.pow 2) (pow_ne_zero 2 hf0)
  have h2 := dv_pow hf 2
  change dv (fun q ↦ Real.log (f q ^ 2)) p = dv (fun q ↦ f q ^ 2) p / f p ^ 2 at h1
  change dv (fun q ↦ f q ^ 2) p = 2 * f p ^ (2 - 1) * dv f p at h2
  rw [h1, h2]
  norm_num
  field_simp [hf0]

lemma du_log_pow4 {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hf0 : f p ≠ 0) :
    du (fun q ↦ Real.log (f q ^ 4)) p = 4 * du f p / f p := by
  have h1 := du_log (hf.pow 4) (pow_ne_zero 4 hf0)
  have h2 := du_pow hf 4
  change du (fun q ↦ Real.log (f q ^ 4)) p = du (fun q ↦ f q ^ 4) p / f p ^ 4 at h1
  change du (fun q ↦ f q ^ 4) p = 4 * f p ^ (4 - 1) * du f p at h2
  rw [h1, h2]
  norm_num
  field_simp [hf0]

lemma dv_log_pow4 {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hf0 : f p ≠ 0) :
    dv (fun q ↦ Real.log (f q ^ 4)) p = 4 * dv f p / f p := by
  have h1 := dv_log (hf.pow 4) (pow_ne_zero 4 hf0)
  have h2 := dv_pow hf 4
  change dv (fun q ↦ Real.log (f q ^ 4)) p = dv (fun q ↦ f q ^ 4) p / f p ^ 4 at h1
  change dv (fun q ↦ f q ^ 4) p = 4 * f p ^ (4 - 1) * dv f p at h2
  rw [h1, h2]
  norm_num
  field_simp [hf0]

lemma du_log_abs {D : Set (ℝ × ℝ)} (hD : IsOpen D) {φ : ℝ × ℝ → ℝ}
    (hφ : ContinuousOn φ D) (hφ0 : ∀ q ∈ D, φ q ≠ 0) {p : ℝ × ℝ} (hp : p ∈ D)
    (hdiff : DifferentiableAt ℝ φ p) :
    du (fun q ↦ Real.log |φ q|) p = du φ p / φ p := by
  have hcont : ContinuousAt φ p := (hφ p hp).continuousAt (hD.mem_nhds hp)
  rcases ne_iff_lt_or_gt.mp (hφ0 p hp) with hneg | hpos
  · have hev : (fun q ↦ Real.log |φ q|) =ᶠ[𝓝 p] fun q ↦ Real.log (-φ q) := by
      filter_upwards [hcont (eventually_lt_nhds hneg)] with q hq
      rw [abs_of_neg hq]
    have h1 := du_log hdiff.neg (neg_ne_zero.mpr (hφ0 p hp))
    have h2 : du (-φ) p = -du φ p := du_neg φ p
    change du (fun q ↦ Real.log (-φ q)) p = du (-φ) p / -φ p at h1
    rw [du_congr_of_eventuallyEq hev, h1, h2]
    field_simp [hφ0 p hp]
  · have hev : (fun q ↦ Real.log |φ q|) =ᶠ[𝓝 p] fun q ↦ Real.log (φ q) := by
      filter_upwards [hcont (eventually_gt_nhds hpos)] with q hq
      rw [abs_of_pos hq]
    exact (du_congr_of_eventuallyEq hev).trans (du_log hdiff (hφ0 p hp))

lemma dv_log_abs {D : Set (ℝ × ℝ)} (hD : IsOpen D) {φ : ℝ × ℝ → ℝ}
    (hφ : ContinuousOn φ D) (hφ0 : ∀ q ∈ D, φ q ≠ 0) {p : ℝ × ℝ} (hp : p ∈ D)
    (hdiff : DifferentiableAt ℝ φ p) :
    dv (fun q ↦ Real.log |φ q|) p = dv φ p / φ p := by
  have hcont : ContinuousAt φ p := (hφ p hp).continuousAt (hD.mem_nhds hp)
  rcases ne_iff_lt_or_gt.mp (hφ0 p hp) with hneg | hpos
  · have hev : (fun q ↦ Real.log |φ q|) =ᶠ[𝓝 p] fun q ↦ Real.log (-φ q) := by
      filter_upwards [hcont (eventually_lt_nhds hneg)] with q hq
      rw [abs_of_neg hq]
    have h1 := dv_log hdiff.neg (neg_ne_zero.mpr (hφ0 p hp))
    have h2 : dv (-φ) p = -dv φ p := dv_neg φ p
    change dv (fun q ↦ Real.log (-φ q)) p = dv (-φ) p / -φ p at h1
    rw [dv_congr_of_eventuallyEq hev, h1, h2]
    field_simp [hφ0 p hp]
  · have hev : (fun q ↦ Real.log |φ q|) =ᶠ[𝓝 p] fun q ↦ Real.log (φ q) := by
      filter_upwards [hcont (eventually_gt_nhds hpos)] with q hq
      rw [abs_of_pos hq]
    exact (dv_congr_of_eventuallyEq hev).trans (dv_log hdiff (hφ0 p hp))

lemma du_dv_log_sq {D : Set (ℝ × ℝ)} (hD : IsOpen D) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f D) (hf0 : ∀ q ∈ D, f q ≠ 0) {p : ℝ × ℝ} (hp : p ∈ D) :
    du (dv (fun q ↦ Real.log (f q ^ 2))) p =
      (2 * f p * du (dv f) p - 2 * du f p * dv f p) / f p ^ 2 := by
  have hfp : DifferentiableAt ℝ f p :=
    (hf.differentiableOn (by norm_num) p hp).differentiableAt (hD.mem_nhds hp)
  have hdv_sm : ContDiffOn ℝ 1 (dv f) D := ContDiffOn.dv hD hf
  have hdvp : DifferentiableAt ℝ (dv f) p :=
    (hdv_sm.differentiableOn one_ne_zero p hp).differentiableAt (hD.mem_nhds hp)
  have hev : dv (fun q ↦ Real.log (f q ^ 2)) =ᶠ[𝓝 p] fun q ↦ 2 * dv f q / f q := by
    filter_upwards [hD.mem_nhds hp] with q hq
    have hfq : DifferentiableAt ℝ f q :=
      (hf.differentiableOn (by norm_num) q hq).differentiableAt (hD.mem_nhds hq)
    exact dv_log_sq hfq (hf0 q hq)
  have h2dv : du (fun q ↦ 2 * dv f q) p = 2 * du (dv f) p := by
    rw [du_mul (differentiableAt_const (2 : ℝ)) hdvp, du_const, zero_mul, zero_add]
  rw [du_congr_of_eventuallyEq hev, du_div (hdvp.const_mul 2) hfp (hf0 p hp), h2dv]
  field_simp [hf0 p hp]

lemma dv_dv_log_sq {D : Set (ℝ × ℝ)} (hD : IsOpen D) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f D) (hf0 : ∀ q ∈ D, f q ≠ 0) {p : ℝ × ℝ} (hp : p ∈ D) :
    dv (dv (fun q ↦ Real.log (f q ^ 2))) p =
      (2 * f p * dv (dv f) p - 2 * dv f p ^ 2) / f p ^ 2 := by
  have hfp : DifferentiableAt ℝ f p :=
    (hf.differentiableOn (by norm_num) p hp).differentiableAt (hD.mem_nhds hp)
  have hdv_sm : ContDiffOn ℝ 1 (dv f) D := ContDiffOn.dv hD hf
  have hdvp : DifferentiableAt ℝ (dv f) p :=
    (hdv_sm.differentiableOn one_ne_zero p hp).differentiableAt (hD.mem_nhds hp)
  have hev : dv (fun q ↦ Real.log (f q ^ 2)) =ᶠ[𝓝 p] fun q ↦ 2 * dv f q / f q := by
    filter_upwards [hD.mem_nhds hp] with q hq
    have hfq : DifferentiableAt ℝ f q :=
      (hf.differentiableOn (by norm_num) q hq).differentiableAt (hD.mem_nhds hq)
    exact dv_log_sq hfq (hf0 q hq)
  have h2dv : dv (fun q ↦ 2 * dv f q) p = 2 * dv (dv f) p := by
    rw [dv_mul (differentiableAt_const (2 : ℝ)) hdvp, dv_const, zero_mul, zero_add]
  rw [dv_congr_of_eventuallyEq hev, dv_div (hdvp.const_mul 2) hfp (hf0 p hp), h2dv]
  field_simp [hf0 p hp]

/-- Expression of the Gauss curvature term `(γ₂)_u / f + (γ₁)_v / f + 2 γ₁ γ₂` in terms of `f`
and its second derivatives: `(2 f f_{uv} - 2 f_u f_v) / f⁴`. -/
theorem invGamma_second_deriv_eq {D : Set (ℝ × ℝ)} (hD : IsOpen D) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f D) {p : ℝ × ℝ} (hp : p ∈ D) (hf0 : f p ≠ 0) :
    du (invGamma2 f) p / f p + dv (invGamma1 f) p / f p + 2 * invGamma1 f p * invGamma2 f p =
      (2 * f p * du (dv f) p - 2 * du f p * dv f p) / f p ^ 4 := by
  have hfp : DifferentiableAt ℝ f p :=
    (hf.differentiableOn (by norm_num) p hp).differentiableAt (hD.mem_nhds hp)
  have hf2p : DifferentiableAt ℝ (fun q ↦ f q ^ 2) p := hfp.pow 2
  have hduf2 : du (fun q ↦ f q ^ 2) p = 2 * f p ^ (2 - 1) * du f p := du_pow hfp 2
  have hdvf2 : dv (fun q ↦ f q ^ 2) p = 2 * f p ^ (2 - 1) * dv f p := dv_pow hfp 2
  have hdu_sm : ContDiffOn ℝ 1 (du f) D := ContDiffOn.du hD hf
  have hdv_sm : ContDiffOn ℝ 1 (dv f) D := ContDiffOn.dv hD hf
  have hdup : DifferentiableAt ℝ (du f) p :=
    (hdu_sm.differentiableOn one_ne_zero p hp).differentiableAt (hD.mem_nhds hp)
  have hdvp : DifferentiableAt ℝ (dv f) p :=
    (hdv_sm.differentiableOn one_ne_zero p hp).differentiableAt (hD.mem_nhds hp)
  have hf20 : f p ^ 2 ≠ 0 := pow_ne_zero 2 hf0
  have hdu_g2 : du (invGamma2 f) p =
      (du (dv f) p * f p ^ 2 - dv f p * (2 * f p ^ (2 - 1) * du f p)) / (f p ^ 2) ^ 2 := by
    have h1 := du_div hdvp hf2p hf20
    have hfun : (fun x ↦ dv f x / f x ^ 2) = invGamma2 f := by
      ext q; exact (invGamma2_def f q).symm
    rwa [hfun, hduf2] at h1
  have hdv_g1 : dv (invGamma1 f) p =
      (dv (du f) p * f p ^ 2 - du f p * (2 * f p ^ (2 - 1) * dv f p)) / (f p ^ 2) ^ 2 := by
    have h1 := dv_div hdup hf2p hf20
    have hfun : (fun x ↦ du f x / f x ^ 2) = invGamma1 f := by
      ext q; exact (invGamma1_def f q).symm
    rwa [hfun, hdvf2] at h1
  have hschwarz : dv (du f) p = du (dv f) p := (du_dv_eq_dv_du hD hf le_rfl hp).symm
  rw [hdu_g2, hdv_g1, hschwarz, invGamma1_def, invGamma2_def]
  field_simp [hf0]
  ring

/-- Logarithmic expression of the Gauss curvature term:
`(γ₂)_u / f + (γ₁)_v / f + 2 γ₁ γ₂ = f⁻² (ln f²)_{uv}`. -/
theorem invGamma_second_deriv_eq_log_sq {D : Set (ℝ × ℝ)} (hD : IsOpen D) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f D) (hf0 : ∀ q ∈ D, f q ≠ 0) {p : ℝ × ℝ} (hp : p ∈ D) :
    du (invGamma2 f) p / f p + dv (invGamma1 f) p / f p + 2 * invGamma1 f p * invGamma2 f p =
      (f p ^ 2)⁻¹ * du (dv (fun q ↦ Real.log (f q ^ 2))) p := by
  rw [invGamma_second_deriv_eq hD hf hp (hf0 p hp), du_dv_log_sq hD hf hf0 hp]
  field_simp [hf0 p hp]

end SmoothLogCalculus

/-! ### 4. General Fundamental Reconstruction, Uniqueness, and Lorentz Rigidity -/

section FundamentalReconstruction

private lemma closed_one_form_of_pde {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {f ν lam₁ lam₂ μ₁ μ₂ β₁ β₂ : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f D) (hf_pos : ∀ p ∈ D, 0 < f p) {W : ℝ × ℝ → Frame4}
    (hW : ContDiffOn ℝ 1 W D)
    (hWpde : ∀ p ∈ D,
      du W p = frameAction (genMatA f ν lam₁ μ₁ β₁ p) (W p) ∧
      dv W p = frameAction (genMatB f ν lam₂ μ₂ β₂ p) (W p))
    {p : ℝ × ℝ} (hp : p ∈ D) :
    IsClosedOneFormAt (fun q ↦ f q • W q 0) (fun q ↦ f q • W q 1) p := by
  rw [isClosedOneFormAt_iff]
  have hfne : f p ≠ 0 := ne_of_gt (hf_pos p hp)
  have hfp : DifferentiableAt ℝ f p :=
    (hf.differentiableOn one_ne_zero p hp).differentiableAt (hD.mem_nhds hp)
  have hWp : DifferentiableAt ℝ W p :=
    (hW.differentiableOn one_ne_zero p hp).differentiableAt (hD.mem_nhds hp)
  have hW0 : DifferentiableAt ℝ (fun q ↦ W q 0) p := (differentiableAt_pi.mp hWp) 0
  have hW1 : DifferentiableAt ℝ (fun q ↦ W q 1) p := (differentiableAt_pi.mp hWp) 1
  have hdvW0 : dv (fun q ↦ W q 0) p = frameAction (genMatB f ν lam₂ μ₂ β₂ p) (W p) 0 := by
    have h1 : HasDerivAt (fun t ↦ W (p.1, t) 0) (dv W p 0) p.2 :=
      (hasDerivAt_pi.mp (hasDerivAt_dv hWp)) 0
    have h2 : dv (fun q ↦ W q 0) p = dv W p 0 := (dv_eq_deriv hW0).trans h1.deriv
    rw [h2, (hWpde p hp).2]
  have hduW1 : du (fun q ↦ W q 1) p = frameAction (genMatA f ν lam₁ μ₁ β₁ p) (W p) 1 := by
    have h1 : HasDerivAt (fun s ↦ W (s, p.2) 1) (du W p 1) p.1 :=
      (hasDerivAt_pi.mp (hasDerivAt_du hWp)) 1
    have h2 : du (fun q ↦ W q 1) p = du W p 1 := (du_eq_deriv hW1).trans h1.deriv
    rw [h2, (hWpde p hp).1]
  rw [dv_smul hfp hW0, du_smul hfp hW1, hdvW0, hduW1]
  simp only [frameAction_def, Fin.sum_univ_four, genMatA_def, genMatB_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [invGamma1_def, invGamma2_def]
  ext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hfne]
  ring

private lemma invariants_of_frame_pde {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {z : ℝ × ℝ → R41} {f ν lam₁ lam₂ μ₁ μ₂ β₁ β₂ : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f D) (hf_pos : ∀ p ∈ D, 0 < f p)
    {W : ℝ × ℝ → Frame4} (hW : ContDiffOn ℝ (⊤ : ℕ∞) W D)
    (hW_frame : ∀ p ∈ D, IsMinkowskiGeomFrame (W p 0) (W p 1) (W p 2) (W p 3))
    (hWpde : ∀ p ∈ D,
      du W p = frameAction (genMatA f ν lam₁ μ₁ β₁ p) (W p) ∧
      dv W p = frameAction (genMatB f ν lam₂ μ₂ β₂ p) (W p))
    (hz : ContDiffOn ℝ (⊤ : ℕ∞) z D)
    (hzpde : ∀ p ∈ D, du z p = f p • W p 0 ∧ dv z p = f p • W p 1) :
    IsIsotropicTimelikeParam D z f ∧
    IsAdaptedGeomFrame D z f (fun p ↦ W p 2) (fun p ↦ W p 3) ∧
    (∀ p ∈ D, isotropicUnitX z f p = W p 0 ∧ isotropicUnitY z f p = W p 1) ∧
    (∀ p ∈ D, meanCurvVec z f p = ν p • W p 2) ∧
    (∀ p ∈ D,
      invNu z f (fun q ↦ W q 2) p = ν p ∧
      invLambda1 z f (fun q ↦ W q 2) p = lam₁ p ∧
      invLambda2 z f (fun q ↦ W q 2) p = lam₂ p ∧
      invMu1 z f (fun q ↦ W q 3) p = μ₁ p ∧
      invMu2 z f (fun q ↦ W q 3) p = μ₂ p ∧
      invBeta1 f (fun q ↦ W q 2) (fun q ↦ W q 3) p = β₁ p ∧
      invBeta2 f (fun q ↦ W q 2) (fun q ↦ W q 3) p = β₂ p) := by
  have hfne : ∀ p ∈ D, f p ≠ 0 := fun p hp ↦ ne_of_gt (hf_pos p hp)
  have hxy_eq : ∀ p ∈ D, isotropicUnitX z f p = W p 0 ∧ isotropicUnitY z f p = W p 1 := by
    intro p hp
    constructor
    · rw [isotropicUnitX_def, (hzpde p hp).1, smul_smul, inv_mul_cancel₀ (hfne p hp), one_smul]
    · rw [isotropicUnitY_def, (hzpde p hp).2, smul_smul, inv_mul_cancel₀ (hfne p hp), one_smul]
  have hiso : IsIsotropicTimelikeParam D z f := by
    refine ⟨hz, hf, hf_pos, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · obtain ⟨hxx, _, _, _, _, _, _, _, _, _⟩ := hW_frame p hp
      rw [(hzpde p hp).1, minkowskiInner_smul_left, minkowskiInner_smul_right, hxx,
        mul_zero, mul_zero]
    · obtain ⟨_, hxy, _, _, _, _, _, _, _, _⟩ := hW_frame p hp
      rw [(hzpde p hp).1, (hzpde p hp).2, minkowskiInner_smul_left, minkowskiInner_smul_right,
        hxy]
      ring
    · obtain ⟨_, _, hyy, _, _, _, _, _, _, _⟩ := hW_frame p hp
      rw [(hzpde p hp).2, minkowskiInner_smul_left, minkowskiInner_smul_right, hyy,
        mul_zero, mul_zero]
  have hderivs : ∀ p ∈ D,
      du (fun q ↦ W q 0) p = frameAction (genMatA f ν lam₁ μ₁ β₁ p) (W p) 0 ∧
      dv (fun q ↦ W q 1) p = frameAction (genMatB f ν lam₂ μ₂ β₂ p) (W p) 1 ∧
      du (fun q ↦ W q 1) p = frameAction (genMatA f ν lam₁ μ₁ β₁ p) (W p) 1 ∧
      du (fun q ↦ W q 2) p = frameAction (genMatA f ν lam₁ μ₁ β₁ p) (W p) 2 ∧
      dv (fun q ↦ W q 2) p = frameAction (genMatB f ν lam₂ μ₂ β₂ p) (W p) 2 := by
    intro p hp
    have hWp : DifferentiableAt ℝ W p :=
      (hW.differentiableOn (by simp) p hp).differentiableAt (hD.mem_nhds hp)
    have hdu_i : ∀ i, du (fun q ↦ W q i) p = du W p i := fun i ↦
      (du_eq_deriv ((differentiableAt_pi.mp hWp) i)).trans
        ((hasDerivAt_pi.mp (hasDerivAt_du hWp)) i).deriv
    have hdv_i : ∀ i, dv (fun q ↦ W q i) p = dv W p i := fun i ↦
      (dv_eq_deriv ((differentiableAt_pi.mp hWp) i)).trans
        ((hasDerivAt_pi.mp (hasDerivAt_dv hWp)) i).deriv
    rw [hdu_i 0, hdv_i 1, hdu_i 1, hdu_i 2, hdv_i 2, (hWpde p hp).1, (hWpde p hp).2]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hdu_dv_z : ∀ p ∈ D, du (dv z) p = -(f p ^ 2 * ν p) • W p 2 := by
    intro p hp
    have hfp : DifferentiableAt ℝ f p :=
      (hf.differentiableOn (by simp) p hp).differentiableAt (hD.mem_nhds hp)
    have hWp : DifferentiableAt ℝ W p :=
      (hW.differentiableOn (by simp) p hp).differentiableAt (hD.mem_nhds hp)
    have hW1p : DifferentiableAt ℝ (fun q ↦ W q 1) p := (differentiableAt_pi.mp hWp) 1
    have hev : dv z =ᶠ[𝓝 p] fun q ↦ f q • W q 1 :=
      Filter.eventuallyEq_of_mem (hD.mem_nhds hp) fun q hq ↦ (hzpde q hq).2
    rw [du_congr_of_eventuallyEq hev, du_smul hfp hW1p, (hderivs p hp).2.2.1]
    simp only [frameAction_def, Fin.sum_univ_four, genMatA_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [invGamma1_def]
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hfne p hp]
    ring
  have hfr : IsAdaptedGeomFrame D z f (fun p ↦ W p 2) (fun p ↦ W p 3) := by
    refine ⟨contDiffOn_pi.mp hW 2, contDiffOn_pi.mp hW 3, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · obtain ⟨hx, hy⟩ := hxy_eq p hp
      rw [hx, hy]
      exact hW_frame p hp
    · rw [hdu_dv_z p hp, minkowskiInner_smul_left,
        (hW_frame p hp).2.2.2.2.2.1, mul_zero]
  have hH_eq : ∀ p ∈ D, meanCurvVec z f p = ν p • W p 2 := by
    intro p hp
    rw [meanCurvVec_def, hdu_dv_z p hp, smul_smul]
    have hc : -(f p ^ 2)⁻¹ * -(f p ^ 2 * ν p) = ν p := by
      field_simp [hfne p hp]
    rw [hc]
  refine ⟨hiso, hfr, hxy_eq, hH_eq, fun p hp ↦ ?_⟩
  have hevx : isotropicUnitX z f =ᶠ[𝓝 p] fun q ↦ W q 0 :=
    Filter.eventuallyEq_of_mem (hD.mem_nhds hp) fun q hq ↦ (hxy_eq q hq).1
  have hevy : isotropicUnitY z f =ᶠ[𝓝 p] fun q ↦ W q 1 :=
    Filter.eventuallyEq_of_mem (hD.mem_nhds hp) fun q hq ↦ (hxy_eq q hq).2
  have hdux : du (isotropicUnitX z f) p = du (fun q ↦ W q 0) p :=
    du_congr_of_eventuallyEq hevx
  have hdvy : dv (isotropicUnitY z f) p = dv (fun q ↦ W q 1) p :=
    dv_congr_of_eventuallyEq hevy
  rcases hW_frame p hp with ⟨hxx, hxy, hyy, hn11, hn22, hn12, hxn1, hxn2, hyn1, hyn2⟩
  have hyx : minkowskiInner (W p 1) (W p 0) = -1 := (minkowskiInner_comm _ _).trans hxy
  have hn1x : minkowskiInner (W p 2) (W p 0) = 0 := (minkowskiInner_comm _ _).trans hxn1
  have hn2x : minkowskiInner (W p 3) (W p 0) = 0 := (minkowskiInner_comm _ _).trans hxn2
  have hn1y : minkowskiInner (W p 2) (W p 1) = 0 := (minkowskiInner_comm _ _).trans hyn1
  have hn2y : minkowskiInner (W p 3) (W p 1) = 0 := (minkowskiInner_comm _ _).trans hyn2
  have hn21 : minkowskiInner (W p 3) (W p 2) = 0 := (minkowskiInner_comm _ _).trans hn12
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [invNu_def, hdu_dv_z p hp, minkowskiInner_smul_left, hn11]
    field_simp [hfne p hp]
  · rw [invLambda1_def, hdux, (hderivs p hp).1]
    simp only [frameAction_def, Fin.sum_univ_four, genMatA_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      minkowskiInner_add_left, minkowskiInner_smul_left, hxn1, hn11, hn21]
    field_simp [hfne p hp]
    ring
  · rw [invLambda2_def, hdvy, (hderivs p hp).2.1]
    simp only [frameAction_def, Fin.sum_univ_four, genMatB_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      minkowskiInner_add_left, minkowskiInner_smul_left, hyn1, hn11, hn21]
    field_simp [hfne p hp]
    ring
  · rw [invMu1_def, hdux, (hderivs p hp).1]
    simp only [frameAction_def, Fin.sum_univ_four, genMatA_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      minkowskiInner_add_left, minkowskiInner_smul_left, hxn2, hn12, hn22]
    field_simp [hfne p hp]
    ring
  · rw [invMu2_def, hdvy, (hderivs p hp).2.1]
    simp only [frameAction_def, Fin.sum_univ_four, genMatB_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      minkowskiInner_add_left, minkowskiInner_smul_left, hyn2, hn12, hn22]
    field_simp [hfne p hp]
    ring
  · rw [invBeta1_def, (hderivs p hp).2.2.2.1]
    simp only [frameAction_def, Fin.sum_univ_four, genMatA_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      minkowskiInner_add_left, minkowskiInner_smul_left, hxn2, hyn2, hn22]
    field_simp [hfne p hp]
    ring
  · rw [invBeta2_def, (hderivs p hp).2.2.2.2]
    simp only [frameAction_def, Fin.sum_univ_four, genMatB_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      minkowskiInner_add_left, minkowskiInner_smul_left, hxn2, hyn2, hn22]
    field_simp [hfne p hp]
    ring

/-- General local Bonnet-type reconstruction theorem: given any smooth solution
`(f, ν, λ₁, λ₂, μ₁, μ₂, β₁, β₂)` of `IntegrabilityConds6` on an open set `D` with `f > 0`, a
point `p₀ ∈ D`, a base point `z₀ ∈ ℝ⁴₁`, and a pseudo-orthonormal geometric frame
`{x₀, y₀, (n₁)₀, (n₂)₀}`, there exist an open ball `Metric.ball p₀ r ⊆ D` (`r > 0`) and a
smooth isotropic timelike surface `z` with adapted geometric frame `(n₁, n₂)` realizing all
given invariants and initial data. -/
theorem exists_timelikeSurface_of_integrabilityConds6 {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ D)
    {f ν lam₁ lam₂ μ₁ μ₂ β₁ β₂ : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f D) (hf_pos : ∀ p ∈ D, 0 < f p)
    (hν : ContDiffOn ℝ (⊤ : ℕ∞) ν D)
    (hlam₁ : ContDiffOn ℝ (⊤ : ℕ∞) lam₁ D) (hlam₂ : ContDiffOn ℝ (⊤ : ℕ∞) lam₂ D)
    (hμ₁ : ContDiffOn ℝ (⊤ : ℕ∞) μ₁ D) (hμ₂ : ContDiffOn ℝ (⊤ : ℕ∞) μ₂ D)
    (hβ₁ : ContDiffOn ℝ (⊤ : ℕ∞) β₁ D) (hβ₂ : ContDiffOn ℝ (⊤ : ℕ∞) β₂ D)
    (hcomp : ∀ p ∈ D, IntegrabilityConds6 f ν lam₁ lam₂ μ₁ μ₂ β₁ β₂ p)
    (z₀ x₀ y₀ n₁₀ n₂₀ : R41) (hfr₀ : IsMinkowskiGeomFrame x₀ y₀ n₁₀ n₂₀) :
    ∃ r > 0, Metric.ball p₀ r ⊆ D ∧
      ∃ z n₁ n₂ : ℝ × ℝ → R41,
        IsIsotropicTimelikeParam (Metric.ball p₀ r) z f ∧
        IsTimelikeSurface (Metric.ball p₀ r) z ∧
        IsAdaptedGeomFrame (Metric.ball p₀ r) z f n₁ n₂ ∧
        z p₀ = z₀ ∧
        isotropicUnitX z f p₀ = x₀ ∧
        isotropicUnitY z f p₀ = y₀ ∧
        n₁ p₀ = n₁₀ ∧
        n₂ p₀ = n₂₀ ∧
        (∀ p ∈ Metric.ball p₀ r, meanCurvVec z f p = ν p • n₁ p) ∧
        (∀ p ∈ Metric.ball p₀ r,
          invNu z f n₁ p = ν p ∧
          invLambda1 z f n₁ p = lam₁ p ∧
          invLambda2 z f n₁ p = lam₂ p ∧
          invMu1 z f n₂ p = μ₁ p ∧
          invMu2 z f n₂ p = μ₂ p ∧
          invBeta1 f n₁ n₂ p = β₁ p ∧
          invBeta2 f n₁ n₂ p = β₂ p) := by
  have hfne : ∀ p ∈ D, f p ≠ 0 := fun p hp ↦ ne_of_gt (hf_pos p hp)
  have hf2ne : ∀ p ∈ D, f p ^ 2 ≠ 0 := fun p hp ↦ pow_ne_zero 2 (hfne p hp)
  have hγ₁ : ContDiffOn ℝ (⊤ : ℕ∞) (invGamma1 f) D :=
    (ContDiffOn.du (n := ⊤) hD hf).div (hf.pow 2) hf2ne
  have hγ₂ : ContDiffOn ℝ (⊤ : ℕ∞) (invGamma2 f) D :=
    (ContDiffOn.dv (n := ⊤) hD hf).div (hf.pow 2) hf2ne
  let A := genMatA f ν lam₁ μ₁ β₁
  let B := genMatB f ν lam₂ μ₂ β₂
  have hA : ContDiffOn ℝ (⊤ : ℕ∞) A D := contDiffOn_genMatA hD hf hfne hν hlam₁ hμ₁ hβ₁
  have hB : ContDiffOn ℝ (⊤ : ℕ∞) B D := contDiffOn_genMatB hD hf hfne hν hlam₂ hμ₂ hβ₂
  have hmat_comp : ∀ p ∈ D, IsMatrixPDECompatible A B p := fun p hp ↦
    (isMatrixPDECompatible_genMat_iff
      ((hf.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hp)) (hfne p hp)
      ((hγ₁.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hp))
      ((hγ₂.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hp))
      ((hν.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hp))
      ((hlam₁.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hp))
      ((hlam₂.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hp))
      ((hμ₁.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hp))
      ((hμ₂.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hp))
      ((hβ₁.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hp))
      ((hβ₂.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hp))).mpr
      (hcomp p hp)
  let W₀ : Frame4 := ![x₀, y₀, n₁₀, n₂₀]
  obtain ⟨r₁, hr₁, hr₁D, W, hW_sm, hW0, hWpde⟩ :=
    exists_smooth_frame_pde hD hp₀ hA hB hmat_comp W₀
  have hW_sm1 : ContDiffOn ℝ 1 W (Metric.ball p₀ r₁) := hW_sm.of_le (by simp)
  have hW_frame : ∀ p ∈ Metric.ball p₀ r₁,
      IsMinkowskiGeomFrame (W p 0) (W p 1) (W p 2) (W p 3) :=
    isMinkowskiGeomFrame_of_frame_pde (hA.continuousOn.mono hr₁D) (hB.continuousOn.mono hr₁D)
      hW_sm1 (by simpa [W₀, hW0] using hfr₀) hWpde
      (fun p _ ↦ isGeomFrameGenerator_genMatA _ _ _ _ _ p)
      (fun p _ ↦ isGeomFrameGenerator_genMatB _ _ _ _ _ p)
  let P : ℝ × ℝ → R41 := fun p ↦ f p • W p 0
  let Q : ℝ × ℝ → R41 := fun p ↦ f p • W p 1
  have hP : ContDiffOn ℝ (⊤ : ℕ∞) P (Metric.ball p₀ r₁) :=
    (hf.mono hr₁D).smul (contDiffOn_pi.mp hW_sm 0)
  have hQ : ContDiffOn ℝ (⊤ : ℕ∞) Q (Metric.ball p₀ r₁) :=
    (hf.mono hr₁D).smul (contDiffOn_pi.mp hW_sm 1)
  have hf_sm1 : ContDiffOn ℝ 1 f (Metric.ball p₀ r₁) := (hf.mono hr₁D).of_le (by simp)
  have hclosed : ∀ p ∈ Metric.ball p₀ r₁, IsClosedOneFormAt P Q p := fun p hp ↦
    closed_one_form_of_pde Metric.isOpen_ball hf_sm1 (fun q hq ↦ hf_pos q (hr₁D hq))
      hW_sm1 hWpde hp
  obtain ⟨r₂, hr₂, hr₂r₁, z, hz_sm, hz0, hzpde⟩ :=
    exists_smooth_closed_one_form Metric.isOpen_ball (Metric.mem_ball_self hr₁)
      hP hQ hclosed z₀
  have hr₂D : Metric.ball p₀ r₂ ⊆ D := hr₂r₁.trans hr₁D
  obtain ⟨hiso, hfr, hxy, hH, hinv⟩ := invariants_of_frame_pde Metric.isOpen_ball
    (hf.mono hr₂D) (fun p hp ↦ hf_pos p (hr₂D hp))
    (hW_sm.mono hr₂r₁) (fun p hp ↦ hW_frame p (hr₂r₁ hp))
    (fun p hp ↦ hWpde p (hr₂r₁ hp)) hz_sm hzpde
  refine ⟨r₂, hr₂, hr₂D, z, (fun p ↦ W p 2), (fun p ↦ W p 3), hiso,
    (isTimelikeSurface_of_isotropic hiso).2.1, hfr, hz0, ?_, ?_, ?_, ?_, hH, hinv⟩
  · rw [(hxy p₀ (Metric.mem_ball_self hr₂)).1, hW0]; rfl
  · rw [(hxy p₀ (Metric.mem_ball_self hr₂)).2, hW0]; rfl
  · change W p₀ 2 = n₁₀; rw [hW0]; rfl
  · change W p₀ 3 = n₂₀; rw [hW0]; rfl

/-- Uniqueness on an open ball: two smooth isotropic timelike surfaces with the same conformal
factor `f`, the same invariants `(ν, λ₁, λ₂, μ₁, μ₂, β₁, β₂)` along adapted geometric frames
`(n₁, n₂)` and `(n₁', n₂')`, and the same position and geometric frame at `p₀` coincide
identically on `Metric.ball p₀ r`. -/
theorem timelikeSurface_unique_on_ball {p₀ : ℝ × ℝ} {r : ℝ}
    {z z' n₁ n₂ n₁' n₂' : ℝ × ℝ → R41}
    {f ν lam₁ lam₂ μ₁ μ₂ β₁ β₂ : ℝ × ℝ → ℝ}
    (hiso : IsIsotropicTimelikeParam (Metric.ball p₀ r) z f)
    (hiso' : IsIsotropicTimelikeParam (Metric.ball p₀ r) z' f)
    (hfr : IsAdaptedGeomFrame (Metric.ball p₀ r) z f n₁ n₂)
    (hfr' : IsAdaptedGeomFrame (Metric.ball p₀ r) z' f n₁' n₂')
    (hinv : ∀ p ∈ Metric.ball p₀ r,
      invNu z f n₁ p = ν p ∧ invLambda1 z f n₁ p = lam₁ p ∧
      invLambda2 z f n₁ p = lam₂ p ∧ invMu1 z f n₂ p = μ₁ p ∧
      invMu2 z f n₂ p = μ₂ p ∧ invBeta1 f n₁ n₂ p = β₁ p ∧
      invBeta2 f n₁ n₂ p = β₂ p)
    (hinv' : ∀ p ∈ Metric.ball p₀ r,
      invNu z' f n₁' p = ν p ∧ invLambda1 z' f n₁' p = lam₁ p ∧
      invLambda2 z' f n₁' p = lam₂ p ∧ invMu1 z' f n₂' p = μ₁ p ∧
      invMu2 z' f n₂' p = μ₂ p ∧ invBeta1 f n₁' n₂' p = β₁ p ∧
      invBeta2 f n₁' n₂' p = β₂ p)
    (hz0 : z' p₀ = z p₀)
    (hx0 : isotropicUnitX z' f p₀ = isotropicUnitX z f p₀)
    (hy0 : isotropicUnitY z' f p₀ = isotropicUnitY z f p₀)
    (hn10 : n₁' p₀ = n₁ p₀) (hn20 : n₂' p₀ = n₂ p₀) :
    ∀ p ∈ Metric.ball p₀ r, z' p = z p := by
  by_cases hr : r ≤ 0
  · intro p hp; exact absurd (Metric.pos_of_mem_ball hp) (not_lt.mpr hr)
  push Not at hr
  let B := Metric.ball p₀ r
  have hB : IsOpen B := Metric.isOpen_ball
  have hfne : ∀ p ∈ B, f p ≠ 0 := fun p hp ↦ ne_of_gt (hiso.2.2.1 p hp)
  let A := genMatA f (invNu z f n₁) (invLambda1 z f n₁) (invMu1 z f n₂) (invBeta1 f n₁ n₂)
  let Bmat := genMatB f (invNu z f n₁) (invLambda2 z f n₁) (invMu2 z f n₂) (invBeta2 f n₁ n₂)
  obtain ⟨hν, hlam₁, hm₁, hlam₂, hm₂, _, _, hβ₁, hβ₂⟩ := contDiffOn_invariants hB hiso hfr
  have hA_cont : ContinuousOn A B :=
    (contDiffOn_genMatA hB hiso.2.1 hfne hν hlam₁ hm₁ hβ₁).continuousOn
  have hB_cont : ContinuousOn Bmat B :=
    (contDiffOn_genMatB hB hiso.2.1 hfne hν hlam₂ hm₂ hβ₂).continuousOn
  have hx_sm : ContDiffOn ℝ 1 (isotropicUnitX z f) B :=
    (contDiffOn_isotropicUnitX hB hiso.1 hiso.2.1 hfne).of_le (by simp)
  have hy_sm : ContDiffOn ℝ 1 (isotropicUnitY z f) B :=
    (contDiffOn_isotropicUnitY hB hiso.1 hiso.2.1 hfne).of_le (by simp)
  have hn1_sm : ContDiffOn ℝ 1 n₁ B := hfr.1.of_le (by simp)
  have hn2_sm : ContDiffOn ℝ 1 n₂ B := hfr.2.1.of_le (by simp)
  have hx'_sm : ContDiffOn ℝ 1 (isotropicUnitX z' f) B :=
    (contDiffOn_isotropicUnitX hB hiso'.1 hiso'.2.1 hfne).of_le (by simp)
  have hy'_sm : ContDiffOn ℝ 1 (isotropicUnitY z' f) B :=
    (contDiffOn_isotropicUnitY hB hiso'.1 hiso'.2.1 hfne).of_le (by simp)
  have hn1'_sm : ContDiffOn ℝ 1 n₁' B := hfr'.1.of_le (by simp)
  have hn2'_sm : ContDiffOn ℝ 1 n₂' B := hfr'.2.1.of_le (by simp)
  let W : ℝ × ℝ → Frame4 := fun p ↦ ![isotropicUnitX z f p, isotropicUnitY z f p, n₁ p, n₂ p]
  let W' : ℝ × ℝ → Frame4 :=
    fun p ↦ ![isotropicUnitX z' f p, isotropicUnitY z' f p, n₁' p, n₂' p]
  have hW_sm : ContDiffOn ℝ 1 W B := by
    refine contDiffOn_pi.mpr fun i ↦ ?_
    fin_cases i <;> assumption
  have hW'_sm : ContDiffOn ℝ 1 W' B := by
    refine contDiffOn_pi.mpr fun i ↦ ?_
    fin_cases i <;> assumption
  have hW0 : W' p₀ = W p₀ := by
    ext i k
    fin_cases i
    · exact congrFun hx0 k
    · exact congrFun hy0 k
    · exact congrFun hn10 k
    · exact congrFun hn20 k
  have hA_eq : ∀ p ∈ B,
      genMatA f (invNu z' f n₁') (invLambda1 z' f n₁') (invMu1 z' f n₂')
        (invBeta1 f n₁' n₂') p = A p := fun p hp ↦ by
    obtain ⟨a1, a2, _, a4, _, a6, _⟩ := hinv p hp
    obtain ⟨b1, b2, _, b4, _, b6, _⟩ := hinv' p hp
    simp only [A, genMatA_def, b1, b2, b4, b6, a1, a2, a4, a6]
  have hB_eq : ∀ p ∈ B,
      genMatB f (invNu z' f n₁') (invLambda2 z' f n₁') (invMu2 z' f n₂')
        (invBeta2 f n₁' n₂') p = Bmat p := fun p hp ↦ by
    obtain ⟨a1, _, a3, _, a5, _, a7⟩ := hinv p hp
    obtain ⟨b1, _, b3, _, b5, _, b7⟩ := hinv' p hp
    simp only [Bmat, genMatB_def, b1, b3, b5, b7, a1, a3, a5, a7]
  have hWpde : ∀ p ∈ B, du W p = frameAction (A p) (W p) ∧ dv W p = frameAction (Bmat p) (W p) :=
    fun p hp ↦ frame_eq_pde_of_geomFrame hB hiso hfr hp
  have hW'pde : ∀ p ∈ B,
      du W' p = frameAction (A p) (W' p) ∧ dv W' p = frameAction (Bmat p) (W' p) := by
    intro p hp
    have h := frame_eq_pde_of_geomFrame hB hiso' hfr' hp
    rw [hA_eq p hp, hB_eq p hp] at h
    exact h
  have hW_eq : ∀ p ∈ B, W' p = W p :=
    frame_pde_unique_on_ball hA_cont hB_cont hW'_sm hW_sm hW0 hW'pde hWpde
  have hz'_sm1 : ContDiffOn ℝ 1 z' B := hiso'.1.of_le (by simp)
  have hz_sm1 : ContDiffOn ℝ 1 z B := hiso.1.of_le (by simp)
  refine closed_one_form_unique_on_ball hz'_sm1 hz_sm1 hz0
    (fun p hp ↦ ?_) (fun p hp ↦ ⟨du_eq_smul_isotropicUnitX (hfne p hp),
      dv_eq_smul_isotropicUnitY (hfne p hp)⟩)
  have hx_eq : isotropicUnitX z' f p = isotropicUnitX z f p := congrFun (hW_eq p hp) 0
  have hy_eq : isotropicUnitY z' f p = isotropicUnitY z f p := congrFun (hW_eq p hp) 1
  rw [du_eq_smul_isotropicUnitX (hfne p hp), dv_eq_smul_isotropicUnitY (hfne p hp), hx_eq, hy_eq]
  exact ⟨rfl, rfl⟩

/-- Lorentz rigidity (Bonnet uniqueness up to a rigid motion in `ℝ⁴₁`) on an open ball:
any two smooth isotropic timelike surfaces on `Metric.ball p₀ r` with the same conformal
factor `f` and the same invariants `(ν, λ₁, λ₂, μ₁, μ₂, β₁, β₂)` along adapted geometric
frames `(n₁, n₂)` and `(n₁', n₂')` differ by a global affine Lorentz transformation
`z' p = L (z p) + c` on `Metric.ball p₀ r`. -/
theorem timelikeSurface_lorentz_rigid_on_ball {p₀ : ℝ × ℝ} {r : ℝ}
    {z z' n₁ n₂ n₁' n₂' : ℝ × ℝ → R41}
    {f ν lam₁ lam₂ μ₁ μ₂ β₁ β₂ : ℝ × ℝ → ℝ}
    (hiso : IsIsotropicTimelikeParam (Metric.ball p₀ r) z f)
    (hiso' : IsIsotropicTimelikeParam (Metric.ball p₀ r) z' f)
    (hfr : IsAdaptedGeomFrame (Metric.ball p₀ r) z f n₁ n₂)
    (hfr' : IsAdaptedGeomFrame (Metric.ball p₀ r) z' f n₁' n₂')
    (hinv : ∀ p ∈ Metric.ball p₀ r,
      invNu z f n₁ p = ν p ∧ invLambda1 z f n₁ p = lam₁ p ∧
      invLambda2 z f n₁ p = lam₂ p ∧ invMu1 z f n₂ p = μ₁ p ∧
      invMu2 z f n₂ p = μ₂ p ∧ invBeta1 f n₁ n₂ p = β₁ p ∧
      invBeta2 f n₁ n₂ p = β₂ p)
    (hinv' : ∀ p ∈ Metric.ball p₀ r,
      invNu z' f n₁' p = ν p ∧ invLambda1 z' f n₁' p = lam₁ p ∧
      invLambda2 z' f n₁' p = lam₂ p ∧ invMu1 z' f n₂' p = μ₁ p ∧
      invMu2 z' f n₂' p = μ₂ p ∧ invBeta1 f n₁' n₂' p = β₁ p ∧
      invBeta2 f n₁' n₂' p = β₂ p) :
    ∃ (L : R41 →ₗ[ℝ] R41) (c : R41),
      PseudoEuclidean.IsLorentz31Transformation L ∧
      ∀ p ∈ Metric.ball p₀ r, z' p = L (z p) + c := by
  by_cases hr : r ≤ 0
  · refine ⟨LinearMap.id, 0, fun _ _ ↦ rfl, fun p hp ↦ ?_⟩
    exact absurd (Metric.pos_of_mem_ball hp) (not_lt.mpr hr)
  push Not at hr
  let B := Metric.ball p₀ r
  have hp₀ : p₀ ∈ B := Metric.mem_ball_self hr
  obtain ⟨L, hLor, hLx, hLy, hLn1, hLn2⟩ :=
    exists_lorentz_map_of_isMinkowskiGeomFrame (hfr.2.2.1 p₀ hp₀) (hfr'.2.2.1 p₀ hp₀)
  let Lc : R41 →L[ℝ] R41 := L.toContinuousLinearMap
  have hLc_apply : ∀ w, Lc w = L w := fun _ ↦ rfl
  let c : R41 := z' p₀ - L (z p₀)
  let zL : ℝ × ℝ → R41 := fun p ↦ L (z p) + c
  let n₁L : ℝ × ℝ → R41 := fun p ↦ L (n₁ p)
  let n₂L : ℝ × ℝ → R41 := fun p ↦ L (n₂ p)
  have hL_cont : ContDiff ℝ (⊤ : ℕ∞) Lc := Lc.contDiff
  have hzL_sm : ContDiffOn ℝ (⊤ : ℕ∞) zL B :=
    (hL_cont.comp_contDiffOn hiso.1).add contDiffOn_const
  have hn1L_sm : ContDiffOn ℝ (⊤ : ℕ∞) n₁L B := hL_cont.comp_contDiffOn hfr.1
  have hn2L_sm : ContDiffOn ℝ (⊤ : ℕ∞) n₂L B := hL_cont.comp_contDiffOn hfr.2.1
  have hdu_zL : ∀ p ∈ B, du zL p = L (du z p) := fun p hp ↦ by
    have hzp : DifferentiableAt ℝ z p :=
      (hiso.1.differentiableOn (by simp) p hp).differentiableAt (Metric.isOpen_ball.mem_nhds hp)
    have h1 : HasDerivAt (fun s ↦ zL (s, p.2)) (L (du z p)) p.1 := by
      simpa [zL, Lc] using (Lc.hasFDerivAt.comp_hasDerivAt p.1 (hasDerivAt_du hzp)).add_const c
    exact (du_eq_deriv ((Lc.differentiableAt.comp p hzp).add_const c)).trans h1.deriv
  have hdv_zL : ∀ p ∈ B, dv zL p = L (dv z p) := fun p hp ↦ by
    have hzp : DifferentiableAt ℝ z p :=
      (hiso.1.differentiableOn (by simp) p hp).differentiableAt (Metric.isOpen_ball.mem_nhds hp)
    have h1 : HasDerivAt (fun t ↦ zL (p.1, t)) (L (dv z p)) p.2 := by
      simpa [zL, Lc] using (Lc.hasFDerivAt.comp_hasDerivAt p.2 (hasDerivAt_dv hzp)).add_const c
    exact (dv_eq_deriv ((Lc.differentiableAt.comp p hzp).add_const c)).trans h1.deriv
  have hxL_eq : ∀ p ∈ B, isotropicUnitX zL f p = L (isotropicUnitX z f p) := fun p hp ↦ by
    rw [isotropicUnitX_def, isotropicUnitX_def, hdu_zL p hp, map_smul]
  have hyL_eq : ∀ p ∈ B, isotropicUnitY zL f p = L (isotropicUnitY z f p) := fun p hp ↦ by
    rw [isotropicUnitY_def, isotropicUnitY_def, hdv_zL p hp, map_smul]
  have hdu_xL : ∀ p ∈ B, du (isotropicUnitX zL f) p = L (du (isotropicUnitX z f) p) := by
    intro p hp
    have hfne : ∀ q ∈ B, f q ≠ 0 := fun q hq ↦ ne_of_gt (hiso.2.2.1 q hq)
    have hx_sm := contDiffOn_isotropicUnitX Metric.isOpen_ball hiso.1 hiso.2.1 hfne
    have hxp : DifferentiableAt ℝ (isotropicUnitX z f) p :=
      (hx_sm.differentiableOn (by simp) p hp).differentiableAt (Metric.isOpen_ball.mem_nhds hp)
    have hev : isotropicUnitX zL f =ᶠ[𝓝 p] fun q ↦ L (isotropicUnitX z f q) :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hp) hxL_eq
    have h1 : HasDerivAt (fun s ↦ Lc (isotropicUnitX z f (s, p.2)))
        (Lc (du (isotropicUnitX z f) p)) p.1 :=
      Lc.hasFDerivAt.comp_hasDerivAt p.1 (hasDerivAt_du hxp)
    rw [du_congr_of_eventuallyEq hev]
    exact (du_eq_deriv (Lc.differentiableAt.comp p hxp)).trans h1.deriv
  have hdv_yL : ∀ p ∈ B, dv (isotropicUnitY zL f) p = L (dv (isotropicUnitY z f) p) := by
    intro p hp
    have hfne : ∀ q ∈ B, f q ≠ 0 := fun q hq ↦ ne_of_gt (hiso.2.2.1 q hq)
    have hy_sm := contDiffOn_isotropicUnitY Metric.isOpen_ball hiso.1 hiso.2.1 hfne
    have hyp : DifferentiableAt ℝ (isotropicUnitY z f) p :=
      (hy_sm.differentiableOn (by simp) p hp).differentiableAt (Metric.isOpen_ball.mem_nhds hp)
    have hev : isotropicUnitY zL f =ᶠ[𝓝 p] fun q ↦ L (isotropicUnitY z f q) :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hp) hyL_eq
    have h1 : HasDerivAt (fun t ↦ Lc (isotropicUnitY z f (p.1, t)))
        (Lc (dv (isotropicUnitY z f) p)) p.2 :=
      Lc.hasFDerivAt.comp_hasDerivAt p.2 (hasDerivAt_dv hyp)
    rw [dv_congr_of_eventuallyEq hev]
    exact (dv_eq_deriv (Lc.differentiableAt.comp p hyp)).trans h1.deriv
  have hdu_n1L : ∀ p ∈ B, du n₁L p = L (du n₁ p) := fun p hp ↦ by
    have hn1p : DifferentiableAt ℝ n₁ p :=
      (hfr.1.differentiableOn (by simp) p hp).differentiableAt (Metric.isOpen_ball.mem_nhds hp)
    have h1 : HasDerivAt (fun s ↦ n₁L (s, p.2)) (L (du n₁ p)) p.1 :=
      Lc.hasFDerivAt.comp_hasDerivAt p.1 (hasDerivAt_du hn1p)
    exact (du_eq_deriv (Lc.differentiableAt.comp p hn1p)).trans h1.deriv
  have hdv_n1L : ∀ p ∈ B, dv n₁L p = L (dv n₁ p) := fun p hp ↦ by
    have hn1p : DifferentiableAt ℝ n₁ p :=
      (hfr.1.differentiableOn (by simp) p hp).differentiableAt (Metric.isOpen_ball.mem_nhds hp)
    have h1 : HasDerivAt (fun t ↦ n₁L (p.1, t)) (L (dv n₁ p)) p.2 :=
      Lc.hasFDerivAt.comp_hasDerivAt p.2 (hasDerivAt_dv hn1p)
    exact (dv_eq_deriv (Lc.differentiableAt.comp p hn1p)).trans h1.deriv
  have hdu_dv_zL : ∀ p ∈ B, du (dv zL) p = L (du (dv z) p) := fun p hp ↦ by
    have hdvz_sm := ContDiffOn.dv (n := ⊤) Metric.isOpen_ball hiso.1
    have hdvp : DifferentiableAt ℝ (dv z) p :=
      (hdvz_sm.differentiableOn (by simp) p hp).differentiableAt (Metric.isOpen_ball.mem_nhds hp)
    have hev : dv zL =ᶠ[𝓝 p] fun q ↦ L (dv z q) :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hp) hdv_zL
    have h1 : HasDerivAt (fun s ↦ Lc (dv z (s, p.2))) (Lc (du (dv z) p)) p.1 :=
      Lc.hasFDerivAt.comp_hasDerivAt p.1 (hasDerivAt_du hdvp)
    rw [du_congr_of_eventuallyEq hev]
    exact (du_eq_deriv (Lc.differentiableAt.comp p hdvp)).trans h1.deriv
  have hLor' : ∀ u v, minkowskiInner (L u) (L v) = minkowskiInner u v := fun u v ↦ by
    rw [minkowskiInner_def, minkowskiInner_def]
    exact hLor u v
  have hisoL : IsIsotropicTimelikeParam B zL f := by
    refine ⟨hzL_sm, hiso.2.1, hiso.2.2.1, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rw [hdu_zL p hp, hLor']; exact hiso.2.2.2.1 p hp
    · rw [hdu_zL p hp, hdv_zL p hp, hLor']; exact hiso.2.2.2.2.1 p hp
    · rw [hdv_zL p hp, hLor']; exact hiso.2.2.2.2.2 p hp
  have hfrL : IsAdaptedGeomFrame B zL f n₁L n₂L := by
    refine ⟨hn1L_sm, hn2L_sm, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rw [hxL_eq p hp, hyL_eq p hp]
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := isMinkowskiGeomFrame_iff.mp
        (hfr.2.2.1 p hp)
      rw [isMinkowskiGeomFrame_iff]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (hLor' _ _).trans h1
      · exact (hLor' _ _).trans h2
      · exact (hLor' _ _).trans h3
      · exact (hLor' _ _).trans h4
      · exact (hLor' _ _).trans h5
      · exact (hLor' _ _).trans h6
      · exact (hLor' _ _).trans h7
      · exact (hLor' _ _).trans h8
      · exact (hLor' _ _).trans h9
      · exact (hLor' _ _).trans h10
    · rw [hdu_dv_zL p hp]
      exact (hLor' _ _).trans (hfr.2.2.2 p hp)
  have hinvL : ∀ p ∈ B,
      invNu zL f n₁L p = ν p ∧ invLambda1 zL f n₁L p = lam₁ p ∧
      invLambda2 zL f n₁L p = lam₂ p ∧ invMu1 zL f n₂L p = μ₁ p ∧
      invMu2 zL f n₂L p = μ₂ p ∧ invBeta1 f n₁L n₂L p = β₁ p ∧
      invBeta2 f n₁L n₂L p = β₂ p := fun p hp ↦ by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hinv p hp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [invNu_def, hdu_dv_zL p hp]
      have h1 : minkowskiInner (L (du (dv z) p)) (L (n₁ p)) =
          minkowskiInner (du (dv z) p) (n₁ p) := hLor _ _
      rw [h1, ← invNu_def, a1]
    · rw [invLambda1_def, hdu_xL p hp]
      have h1 : minkowskiInner (L (du (isotropicUnitX z f) p)) (L (n₁ p)) =
          minkowskiInner (du (isotropicUnitX z f) p) (n₁ p) := hLor _ _
      rw [h1, ← invLambda1_def, a2]
    · rw [invLambda2_def, hdv_yL p hp]
      have h1 : minkowskiInner (L (dv (isotropicUnitY z f) p)) (L (n₁ p)) =
          minkowskiInner (dv (isotropicUnitY z f) p) (n₁ p) := hLor _ _
      rw [h1, ← invLambda2_def, a3]
    · rw [invMu1_def, hdu_xL p hp]
      have h1 : minkowskiInner (L (du (isotropicUnitX z f) p)) (L (n₂ p)) =
          minkowskiInner (du (isotropicUnitX z f) p) (n₂ p) := hLor _ _
      rw [h1, ← invMu1_def, a4]
    · rw [invMu2_def, hdv_yL p hp]
      have h1 : minkowskiInner (L (dv (isotropicUnitY z f) p)) (L (n₂ p)) =
          minkowskiInner (dv (isotropicUnitY z f) p) (n₂ p) := hLor _ _
      rw [h1, ← invMu2_def, a5]
    · rw [invBeta1_def, hdu_n1L p hp]
      have h1 : minkowskiInner (L (du n₁ p)) (L (n₂ p)) =
          minkowskiInner (du n₁ p) (n₂ p) := hLor _ _
      rw [h1, ← invBeta1_def, a6]
    · rw [invBeta2_def, hdv_n1L p hp]
      have h1 : minkowskiInner (L (dv n₁ p)) (L (n₂ p)) =
          minkowskiInner (dv n₁ p) (n₂ p) := hLor _ _
      rw [h1, ← invBeta2_def, a7]
  refine ⟨L, c, hLor, fun p hp ↦ ?_⟩
  exact timelikeSurface_unique_on_ball hisoL hiso' hfrL hfr' hinvL hinv'
    (by simp [zL, c])
    ((hxL_eq p₀ hp₀).trans hLx).symm
    ((hyL_eq p₀ hp₀).trans hLy).symm
    hLn1.symm hLn2.symm p hp

end FundamentalReconstruction

end Papers.arxiv_2403_06721
