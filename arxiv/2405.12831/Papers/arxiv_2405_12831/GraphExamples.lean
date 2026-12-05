module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Rafael López, Adela
   Mihai, "Constant sectional curvature surfaces with a semi-symmetric non-metric connection",
   arXiv:2405.12831, https://arxiv.org/abs/2405.12831, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128795. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Biharmonic
public import Papers.arxiv_2405_12831.InducedSurface

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Orthogonal Covariance, Affine Planes, and Graph Surfaces with $K = \widetilde{K}$

Orthogonal covariance, planar sectional curvature bounds, and separated-variable graph surfaces
with $K = \widetilde{K}$ for canonical semi-symmetric non-metric (snm) connections in $\mathbb{R}^3$
under standard Lean axioms:

1. **Orthogonal covariance and rigid-motion non-invariance**: post-composing by a
   cross-product-preserving linear isometry $Q$ pulls back $C$ to $Q^{-1} C$; under `quarterTurnX`,
   both $\widetilde{K}$ and $K$ of `xyPlaneSurface` under $\partial_z$ change from $0$ to $1 / 2$.
2. **Affine planes**: for `affinePlaneSurface p₀ u v` with linearly independent $u, v$, $G = H = 0$,
   $K = \widetilde{K}$ is constant, lies in $[0, 1 / 2]$ when $\|C\| = 1$, vanishes iff
   $\mathrm{span}\{u, v\} \perp C$, and equals $1 / 2$ iff $C \in \mathrm{span}\{u, v\}$.
3. **Graph surfaces**: PDE characterization of $K = \widetilde{K}$ under $\partial_z$ for smooth
   `graphSurface u`, separable equation on `separableGraph f g`, affine planar solutions, unique
   separation constant $c \notin \{0, 1 / 2\}$, and non-planar smooth families `exampleLogCosGraph`
   and `logCosProductGraph` ($c = 1$).

## Source correspondence

- `arXiv:2405.12831v1` (`Manuscript-Aydin,Lopez,Mihai.tex`):
  - Sec. 2, Remark 2.4 (`\label{re-23}`, L223–225): `surfaceCanonicalSnmSecCurvature_comp_isometry`,
    `quarterTurnX`, `ambient_and_surfaceCanonicalSnmSecCurvature_not_rigid_motion_invariant`.
  - Sec. 2, Corollary 2.5(1) (L229–231, 236): `affinePlaneSurface`,
    `surfaceCanonicalSnmSecCurvature_affinePlaneSurface*`.
  - Sec. 2, Example 2.6 (`\label{ex}`, Fig. 1 `\label{fig1}`, L242–266):
    `graphSurface`, `separableGraph`, `exampleLogCosGraph`, `logCosProductGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_12831

open Bundle CovariantDerivative Filter Function Manifold Module PaperLib.Analysis.PDE
  ParametricSurface Set TauCeti.Manifold TopologicalSpace WithLp
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

noncomputable section

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

private abbrev proj2 (i : Fin 2) : E2 →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i

/-- Ambient tangent `2`-plane of `σ : ℝ² → ℝ³` at `q`, embedded in `TangentSpace 𝓘(ℝ, ℝ³) (σ q)`. -/
abbrev tangentPlaneAt (σ : E2 → E3) (q : E2) : Submodule ℝ (TangentSpace 𝓘(ℝ, E3) (σ q)) :=
  (LinearMap.range (fderiv ℝ σ q).toLinearMap).map
    (tangentSpaceCastModel 𝓘(ℝ, E3) (σ q)).symm.toLinearMap

/-! ### Part 1: Orientation-preserving orthogonal covariance -/

/-- Post-composition by a cross-product-preserving linear isometry preserves Gaussian curvature. -/
theorem gaussCurvature_comp_isometry (Q : E3 ≃ₗᵢ[ℝ] E3)
    (hQ : ∀ u v : E3, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q v)) = Q (toLp 2 (ofLp u ⨯₃ ofLp v)))
    (σ : E2 → E3) (p : E2) : gaussCurvature (Q ∘ σ) p = gaussCurvature σ p := by
  rw [gaussCurvature_def, gaussCurvature_def, weingartenMatrix_def, weingartenMatrix_def,
    firstFundForm_comp_isometry, secondFundFormMat_comp_isometry Q hQ]

/-- Post-composition by a cross-product-preserving linear isometry preserves regularity. -/
theorem normalCross_comp_isometry_ne_zero (Q : E3 ≃ₗᵢ[ℝ] E3)
    (hQ : ∀ u v : E3, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q v)) = Q (toLp 2 (ofLp u ⨯₃ ofLp v)))
    {σ : E2 → E3} {p : E2} (hnc : normalCross σ p ≠ 0) : normalCross (Q ∘ σ) p ≠ 0 := by
  rw [normalCross_comp_isometry Q hQ]; exact (map_ne_zero_iff Q Q.injective).mpr hnc

private theorem range_fderiv_comp_isometry (Q : E3 ≃ₗᵢ[ℝ] E3) (σ : E2 → E3) (p : E2) :
    LinearMap.range (fderiv ℝ (Q ∘ σ) p).toLinearMap =
      (LinearMap.range (fderiv ℝ σ p).toLinearMap).map Q.toLinearEquiv.toLinearMap := by
  ext w; change w ∈ (fderiv ℝ (Q ∘ σ) p).range ↔
    w ∈ ((fderiv ℝ σ p).range).map Q.toLinearEquiv.toLinearMap
  rw [mem_range_fderiv_iff, Submodule.mem_map]; constructor
  · rintro ⟨c₀, c₁, rfl⟩
    exact ⟨c₀ • paramTangent σ p 0 + c₁ • paramTangent σ p 1,
      (mem_range_fderiv_iff σ p _).mpr ⟨c₀, c₁, rfl⟩, by simp [paramTangent_comp_isometry]⟩
  · rintro ⟨z, hz, rfl⟩; rcases (mem_range_fderiv_iff σ p z).mp hz with ⟨c₀, c₁, rfl⟩
    exact ⟨c₀, c₁, by simp [paramTangent_comp_isometry]⟩

private theorem inner_isometry_symm (Q : E3 ≃ₗᵢ[ℝ] E3) (x C : E3) :
    ⟪Q x, C⟫_ℝ = ⟪x, Q.symm C⟫_ℝ := by
  conv_lhs => rw [← Q.apply_symm_apply C, Q.inner_map_map]

private theorem symmPlaneSectionalCurvature_canonicalSnmConnection_map_isometry
    (Q : E3 ≃ₗᵢ[ℝ] E3) (C p q : E3) (P₀ : Submodule ℝ E3) :
    (canonicalSnmConnection C).symmPlaneSectionalCurvature q
        ((P₀.map Q.toLinearEquiv.toLinearMap).map
          (tangentSpaceCastModel 𝓘(ℝ, E3) q).symm.toLinearMap) =
      (canonicalSnmConnection (Q.symm C)).symmPlaneSectionalCurvature p
        (P₀.map (tangentSpaceCastModel 𝓘(ℝ, E3) p).symm.toLinearMap) := by
  by_cases hP₀ : Module.finrank ℝ P₀ = 2
  · let b := stdOrthonormalBasis ℝ P₀
    let u : E3 := b ⟨0, by omega⟩; let v : E3 := b ⟨1, by omega⟩
    have hb (i j : Fin (Module.finrank ℝ P₀)) :
        ⟪(b i : E3), (b j : E3)⟫_ℝ = if i = j then 1 else 0 := by
      simpa [Submodule.coe_inner] using orthonormal_iff_ite.mp b.orthonormal i j
    have huv : Orthonormal ℝ ![u, v] := by
      rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;> (dsimp; rw [hb]; simp)
    have hQuv : Orthonormal ℝ ![Q u, Q v] :=
      (show ![Q u, Q v] = Q ∘ ![u, v] by funext i; fin_cases i <;> rfl) ▸
        Q.toLinearIsometry.orthonormal_comp_iff.mpr huv
    have hQP₀ : Module.finrank ℝ (P₀.map Q.toLinearEquiv.toLinearMap) = 2 := by
      rw [LinearEquiv.finrank_map_eq Q.toLinearEquiv, hP₀]
    rw [symmPlaneSectionalCurvature_canonicalSnmConnection_map_of_orthonormal C q hQP₀
        (u := Q u) (v := Q v) ⟨u, (b ⟨0, by omega⟩).2, rfl⟩ ⟨v, (b ⟨1, by omega⟩).2, rfl⟩ hQuv,
      symmPlaneSectionalCurvature_canonicalSnmConnection_map_of_orthonormal (Q.symm C) p hP₀
        (b ⟨0, by omega⟩).2 (b ⟨1, by omega⟩).2 huv, inner_isometry_symm, inner_isometry_symm]
  · have hq : Module.finrank ℝ ((P₀.map Q.toLinearEquiv.toLinearMap).map
        (tangentSpaceCastModel 𝓘(ℝ, E3) q).symm.toLinearMap) ≠ 2 := by
      rwa [LinearEquiv.finrank_map_eq (tangentSpaceCastModel 𝓘(ℝ, E3) q).symm.toLinearEquiv,
        LinearEquiv.finrank_map_eq Q.toLinearEquiv]
    have hp : Module.finrank ℝ (P₀.map (tangentSpaceCastModel 𝓘(ℝ, E3) p).symm.toLinearMap) ≠ 2 :=
      by rwa [LinearEquiv.finrank_map_eq (tangentSpaceCastModel 𝓘(ℝ, E3) p).symm.toLinearEquiv]
    simp only [symmPlaneSectionalCurvature_def, hq, hp, ↓reduceDIte]

/-- **Orientation-preserving orthogonal covariance of intrinsic snm sectional curvature**:
post-composing `σ` by a cross-product-preserving linear isometry `Q` pulls back `C` to `Q.symm C`.
-/
theorem surfaceCanonicalSnmSecCurvature_comp_isometry (U : Opens E2) (Q : E3 ≃ₗᵢ[ℝ] E3)
    (hQ : ∀ u v : E3, toLp 2 (ofLp (Q u) ⨯₃ ofLp (Q v)) = Q (toLp 2 (ofLp u ⨯₃ ofLp v)))
    (σ : E2 → E3) (hσ : ContDiffOn ℝ ∞ σ U) (hreg : ∀ p ∈ U, normalCross σ p ≠ 0)
    (hσQ : ContDiffOn ℝ ∞ (Q ∘ σ) U) (hregQ : ∀ p ∈ U, normalCross (Q ∘ σ) p ≠ 0)
    (C : E3) (p : U) :
    surfaceCanonicalSnmSecCurvature U (Q ∘ σ) hσQ hregQ C p =
      surfaceCanonicalSnmSecCurvature U σ hσ hreg (Q.symm C) p := by
  rw [surfaceCanonicalSnmSecCurvature_eq, surfaceCanonicalSnmSecCurvature_eq,
    range_fderiv_comp_isometry Q σ p.1,
    symmPlaneSectionalCurvature_canonicalSnmConnection_map_isometry Q C (σ p.1) ((Q ∘ σ) p.1)
      (LinearMap.range (fderiv ℝ σ p.1).toLinearMap),
    gaussCurvature_comp_isometry Q hQ, meanCurvature_comp_isometry Q hQ,
    unitNormal_comp_isometry Q hQ, real_inner_comm (Q (unitNormal σ p.1)) C, inner_isometry_symm,
    real_inner_comm (Q.symm C)]

/-- Positive quarter-turn around the `x`-axis in `ℝ³`: `(x₀, x₁, x₂) ↦ (x₀, -x₂, x₁)`. -/
def quarterTurnX : E3 ≃ₗᵢ[ℝ] E3 where
  toFun x := toLp 2 ![x 0, -x 2, x 1]
  invFun x := toLp 2 ![x 0, x 2, -x 1]
  left_inv x := by ext k; fin_cases k <;> simp
  right_inv x := by ext k; fin_cases k <;> simp
  map_add' x y := by ext k; fin_cases k <;> simp; ring
  map_smul' c x := by ext k; fin_cases k <;> simp
  norm_map' x := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change x 0 ^ 2 + (-x 2) ^ 2 + x 1 ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2; ring
@[simp, grind =] theorem quarterTurnX_apply_zero (x : E3) : quarterTurnX x 0 = x 0 := by rfl
@[simp, grind =] theorem quarterTurnX_apply_one (x : E3) : quarterTurnX x 1 = -x 2 := by rfl
@[simp, grind =] theorem quarterTurnX_apply_two (x : E3) : quarterTurnX x 2 = x 1 := by rfl
/-- `quarterTurnX` preserves the Euclidean cross product. -/
theorem quarterTurnX_preserves_cross (u v : E3) :
    toLp 2 (ofLp (quarterTurnX u) ⨯₃ ofLp (quarterTurnX v)) =
      quarterTurnX (toLp 2 (ofLp u ⨯₃ ofLp v)) := by
  ext k; fin_cases k <;> simp [cross_apply] <;> ring
/-- `quarterTurnX.symm` maps `euclid3UnitZ` to `euclid3UnitY`. -/
@[simp, grind =]
theorem quarterTurnX_symm_euclid3UnitZ : quarterTurnX.symm euclid3UnitZ = euclid3UnitY := by
  apply quarterTurnX.injective; ext k; fin_cases k <;> simp [euclid3UnitY_apply, euclid3UnitZ_apply]

/-! ### Part 2: Affine planes in `ℝ³` and rigid-motion non-invariance -/

/-- Affine parametrization `(q₀, q₁) ↦ p₀ + q₀ • u + q₁ • v` of a plane in `ℝ³`. -/
def affinePlaneSurface (p₀ u v : E3) : E2 → E3 := fun q ↦ p₀ + q 0 • u + q 1 • v
/-- Unfolding identity for `affinePlaneSurface`. -/
theorem affinePlaneSurface_def (p₀ u v : E3) :
    affinePlaneSurface p₀ u v = fun q ↦ p₀ + q 0 • u + q 1 • v := by rfl
@[simp, grind =] theorem affinePlaneSurface_apply (p₀ u v : E3) (q : E2) :
    affinePlaneSurface p₀ u v q = p₀ + q 0 • u + q 1 • v := by rfl

private def affinePlaneLinear (u v : E3) : E2 →L[ℝ] E3 :=
  (proj2 0).smulRight u + (proj2 1).smulRight v
private theorem affinePlaneSurface_eq_add_linear (p₀ u v : E3) :
    affinePlaneSurface p₀ u v = fun z ↦ p₀ + affinePlaneLinear u v z := by
  funext z; simp [affinePlaneSurface_apply, affinePlaneLinear, proj2, add_assoc]
private theorem hasFDerivAt_affinePlaneSurface (p₀ u v : E3) (q : E2) :
    HasFDerivAt (affinePlaneSurface p₀ u v) (affinePlaneLinear u v) q := by
  rw [affinePlaneSurface_eq_add_linear]; exact (affinePlaneLinear u v).hasFDerivAt.const_add p₀
/-- Every `affinePlaneSurface p₀ u v` is globally smooth (`C^∞`). -/
theorem contDiff_affinePlaneSurface (p₀ u v : E3) : ContDiff ℝ ∞ (affinePlaneSurface p₀ u v) := by
  rw [affinePlaneSurface_eq_add_linear]; exact contDiff_const.add (affinePlaneLinear u v).contDiff
/-- Every `affinePlaneSurface p₀ u v` is smooth (`C^∞`) on any open set `U`. -/
theorem contDiffOn_affinePlaneSurface (p₀ u v : E3) (U : Opens E2) :
    ContDiffOn ℝ ∞ (affinePlaneSurface p₀ u v) U := (contDiff_affinePlaneSurface p₀ u v).contDiffOn

private theorem paramTangent_affinePlaneSurface (p₀ u v : E3) (q : E2) (i : Fin 2) :
    paramTangent (affinePlaneSurface p₀ u v) q i = if i = 0 then u else v := by
  rw [paramTangent_def, (hasFDerivAt_affinePlaneSurface p₀ u v q).fderiv]
  fin_cases i <;> simp [affinePlaneLinear, proj2]
/-- The cross-product normal of `affinePlaneSurface p₀ u v` is the constant vector `u × v`. -/
@[scoped simp] theorem normalCross_affinePlaneSurface (p₀ u v : E3) (q : E2) :
    normalCross (affinePlaneSurface p₀ u v) q = toLp 2 (ofLp u ⨯₃ ofLp v) := by
  rw [normalCross_def, paramTangent_affinePlaneSurface, paramTangent_affinePlaneSurface]; simp
/-- When `u` and `v` are linearly independent, `affinePlaneSurface p₀ u v` is regular everywhere. -/
theorem normalCross_affinePlaneSurface_ne_zero {u v : E3} (huv : LinearIndependent ℝ ![u, v])
    (p₀ : E3) (q : E2) : normalCross (affinePlaneSurface p₀ u v) q ≠ 0 := by
  rw [normalCross_ne_zero_iff_linearIndependent]
  rwa [show paramTangent (affinePlaneSurface p₀ u v) q = ![u, v] by
    funext i; fin_cases i <;> simp [paramTangent_affinePlaneSurface]]
/-- Regularity of `affinePlaneSurface p₀ u v` on `⊤ : Opens ℝ²`. -/
theorem normalCross_affinePlaneSurface_ne_zero_on {u v : E3} (huv : LinearIndependent ℝ ![u, v])
    (p₀ : E3) : ∀ q ∈ (⊤ : Opens E2), normalCross (affinePlaneSurface p₀ u v) q ≠ 0 :=
  fun q _ ↦ normalCross_affinePlaneSurface_ne_zero huv p₀ q

/-- The tangent plane of `affinePlaneSurface p₀ u v` at every parameter point is `span ℝ {u, v}`. -/
@[scoped simp] theorem range_fderiv_affinePlaneSurface (p₀ u v : E3) (q : E2) :
    LinearMap.range (fderiv ℝ (affinePlaneSurface p₀ u v) q).toLinearMap =
      Submodule.span ℝ {u, v} := by
  ext w; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe,
    (hasFDerivAt_affinePlaneSurface p₀ u v q).fderiv, Submodule.mem_span_pair, affinePlaneLinear,
    proj2, add_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z 0, z 1, hz⟩, fun ⟨a, b, hab⟩ ↦ ⟨toLp 2 ![a, b], by simpa using hab⟩⟩

private theorem secondFundFormMat_affinePlaneSurface (p₀ u v : E3) (q : E2) :
    secondFundFormMat (affinePlaneSurface p₀ u v) q = 0 := by
  have hsd (i j : Fin 2) : paramSecondDeriv (affinePlaneSurface p₀ u v) q i j = 0 := by
    rw [paramSecondDeriv_def]; simp_rw [paramTangent_affinePlaneSurface]; rw [fderiv_const_apply]
    rfl
  ext i j; simp [secondFundFormMat_apply, hsd]
/-- The Gaussian curvature of `affinePlaneSurface p₀ u v` vanishes identically. -/
@[scoped simp] theorem gaussCurvature_affinePlaneSurface (p₀ u v : E3) (q : E2) :
    gaussCurvature (affinePlaneSurface p₀ u v) q = 0 := by
  simp [gaussCurvature_def, weingartenMatrix_def, secondFundFormMat_affinePlaneSurface]
/-- The scalar mean curvature of `affinePlaneSurface p₀ u v` vanishes identically. -/
@[scoped simp] theorem meanCurvature_affinePlaneSurface (p₀ u v : E3) (q : E2) :
    meanCurvature (affinePlaneSurface p₀ u v) q = 0 := by
  simp [meanCurvature_def, weingartenMatrix_def, secondFundFormMat_affinePlaneSurface]

private theorem finrank_map_span_pair {u v : E3} (huv : LinearIndependent ℝ ![u, v]) (x : E3) :
    Module.finrank ℝ ((Submodule.span ℝ ({u, v} : Set E3)).map
      (tangentSpaceCastModel 𝓘(ℝ, E3) x).symm.toLinearMap) = 2 := by
  have hset : ({u, v} : Set E3) = Set.range ![u, v] := by ext y; simp [or_comm, eq_comm]
  rw [LinearEquiv.finrank_map_eq (tangentSpaceCastModel 𝓘(ℝ, E3) x).symm.toLinearEquiv, hset,
    finrank_span_eq_card huv, Fintype.card_fin]

/-- On an affine plane, `surfaceCanonicalSnmSecCurvature` equals ambient
`symmPlaneSectionalCurvature`. -/
theorem surfaceCanonicalSnmSecCurvature_affinePlaneSurface (p₀ : E3) {u v : E3}
    (huv : LinearIndependent ℝ ![u, v]) (C : E3) (p : (⊤ : Opens E2)) :
    surfaceCanonicalSnmSecCurvature ⊤ (affinePlaneSurface p₀ u v)
        (contDiffOn_affinePlaneSurface p₀ u v ⊤) (normalCross_affinePlaneSurface_ne_zero_on huv p₀)
        C p =
      (canonicalSnmConnection C).symmPlaneSectionalCurvature (affinePlaneSurface p₀ u v p.1)
        ((Submodule.span ℝ {u, v}).map
          (tangentSpaceCastModel 𝓘(ℝ, E3) (affinePlaneSurface p₀ u v p.1)).symm.toLinearMap) := by
  rw [surfaceCanonicalSnmSecCurvature_eq, range_fderiv_affinePlaneSurface,
    gaussCurvature_affinePlaneSurface, meanCurvature_affinePlaneSurface]; ring

/-- `surfaceCanonicalSnmSecCurvature` is constant across all points of an affine plane. -/
theorem surfaceCanonicalSnmSecCurvature_affinePlaneSurface_const (p₀ : E3) {u v : E3}
    (huv : LinearIndependent ℝ ![u, v]) (C : E3) (p q : (⊤ : Opens E2)) :
    surfaceCanonicalSnmSecCurvature ⊤ (affinePlaneSurface p₀ u v)
        (contDiffOn_affinePlaneSurface p₀ u v ⊤) (normalCross_affinePlaneSurface_ne_zero_on huv p₀)
        C p =
      surfaceCanonicalSnmSecCurvature ⊤ (affinePlaneSurface p₀ u v)
        (contDiffOn_affinePlaneSurface p₀ u v ⊤) (normalCross_affinePlaneSurface_ne_zero_on huv p₀)
        C q := by
  rw [surfaceCanonicalSnmSecCurvature_affinePlaneSurface p₀ huv,
    surfaceCanonicalSnmSecCurvature_affinePlaneSurface p₀ huv]
  exact symmPlaneSectionalCurvature_canonicalSnmConnection_map_symm C _ _ _

/-- On any affine plane, `0 ≤ surfaceCanonicalSnmSecCurvature` for every `C : ℝ³`. -/
theorem surfaceCanonicalSnmSecCurvature_affinePlaneSurface_nonneg (p₀ : E3) {u v : E3}
    (huv : LinearIndependent ℝ ![u, v]) (C : E3) (p : (⊤ : Opens E2)) :
    0 ≤ surfaceCanonicalSnmSecCurvature ⊤ (affinePlaneSurface p₀ u v)
        (contDiffOn_affinePlaneSurface p₀ u v ⊤) (normalCross_affinePlaneSurface_ne_zero_on huv p₀)
        C p := by
  rw [surfaceCanonicalSnmSecCurvature_affinePlaneSurface p₀ huv]
  exact symmPlaneSectionalCurvature_canonicalSnmConnection_nonneg C _ (finrank_map_span_pair huv _)

/-- When `‖C‖ = 1`, the canonical snm sectional curvature of an affine plane lies in `[0, 1 / 2]`.
-/
theorem surfaceCanonicalSnmSecCurvature_affinePlaneSurface_mem_Icc (p₀ : E3) {u v : E3}
    (huv : LinearIndependent ℝ ![u, v]) {C : E3} (hC : ‖C‖ = 1) (p : (⊤ : Opens E2)) :
    surfaceCanonicalSnmSecCurvature ⊤ (affinePlaneSurface p₀ u v)
        (contDiffOn_affinePlaneSurface p₀ u v ⊤) (normalCross_affinePlaneSurface_ne_zero_on huv p₀)
        C p ∈ Set.Icc 0 (1 / 2) := by
  refine ⟨surfaceCanonicalSnmSecCurvature_affinePlaneSurface_nonneg p₀ huv C p, ?_⟩
  rw [surfaceCanonicalSnmSecCurvature_affinePlaneSurface p₀ huv]
  exact symmPlaneSectionalCurvature_canonicalSnmConnection_le_half hC _
    (finrank_map_span_pair huv _)

/-- **Planar vanishing characterization**: `surfaceCanonicalSnmSecCurvature` of an affine plane
vanishes if and only if `span ℝ {u, v}` is orthogonal to `C`. -/
theorem surfaceCanonicalSnmSecCurvature_affinePlaneSurface_eq_zero_iff (p₀ : E3) {u v : E3}
    (huv : LinearIndependent ℝ ![u, v]) (C : E3) (p : (⊤ : Opens E2)) :
    surfaceCanonicalSnmSecCurvature ⊤ (affinePlaneSurface p₀ u v)
        (contDiffOn_affinePlaneSurface p₀ u v ⊤) (normalCross_affinePlaneSurface_ne_zero_on huv p₀)
        C p = 0 ↔ ∀ w ∈ Submodule.span ℝ {u, v}, ⟪w, C⟫_ℝ = 0 := by
  rw [surfaceCanonicalSnmSecCurvature_affinePlaneSurface p₀ huv,
    symmPlaneSectionalCurvature_canonicalSnmConnection_eq_zero_iff C _
      (finrank_map_span_pair huv _)]
  let e := (tangentSpaceCastModel 𝓘(ℝ, E3) (affinePlaneSurface p₀ u v p.1)).symm
  exact ⟨fun h w hw ↦ by simpa [e] using h (e w) (Submodule.mem_map_of_mem hw),
    by rintro h _ ⟨w, hw, rfl⟩; simpa using h w hw⟩

/-- **Planar maximal-curvature characterization**: when `‖C‖ = 1`,
`surfaceCanonicalSnmSecCurvature` of an affine plane equals `1 / 2` iff `C ∈ span ℝ {u, v}`. -/
theorem surfaceCanonicalSnmSecCurvature_affinePlaneSurface_eq_half_iff (p₀ : E3) {u v : E3}
    (huv : LinearIndependent ℝ ![u, v]) {C : E3} (hC : ‖C‖ = 1) (p : (⊤ : Opens E2)) :
    surfaceCanonicalSnmSecCurvature ⊤ (affinePlaneSurface p₀ u v)
        (contDiffOn_affinePlaneSurface p₀ u v ⊤) (normalCross_affinePlaneSurface_ne_zero_on huv p₀)
        C p = 1 / 2 ↔ C ∈ Submodule.span ℝ {u, v} := by
  rw [surfaceCanonicalSnmSecCurvature_affinePlaneSurface p₀ huv,
    symmPlaneSectionalCurvature_canonicalSnmConnection_eq_half_iff hC _
      (finrank_map_span_pair huv _),
    constFieldEuclid3_def]
  exact ⟨fun h ↦ by rcases Submodule.mem_map.mp h with ⟨w, hw, hwC⟩; exact
      (tangentSpaceCastModel 𝓘(ℝ, E3) _).symm.injective hwC ▸ hw,
    fun h ↦ Submodule.mem_map_of_mem h⟩

/-- Coordinate `xy`-plane parametrization `(q₀, q₁) ↦ (q₀, q₁, 0)`. -/
abbrev xyPlaneSurface : E2 → E3 := fun q ↦ toLp 2 ![q 0, q 1, 0]
private theorem affinePlaneSurface_zero_unitX_unitY :
    affinePlaneSurface 0 euclid3UnitX euclid3UnitY = xyPlaneSurface := by
  funext q; ext k; fin_cases k <;>
    simp [affinePlaneSurface_apply, euclid3UnitX_apply, euclid3UnitY_apply]
private theorem linearIndependent_unitX_unitY :
    LinearIndependent ℝ ![euclid3UnitX, euclid3UnitY] := by
  refine Orthonormal.linearIndependent ?_; rw [orthonormal_iff_ite]; intro i j
  fin_cases i <;> fin_cases j <;> simp [euclid3UnitX_apply, euclid3UnitY_apply]
/-- Smoothness of `xyPlaneSurface` on `⊤`. -/
theorem contDiffOn_xyPlane : ContDiffOn ℝ ∞ xyPlaneSurface (⊤ : Opens E2) :=
  affinePlaneSurface_zero_unitX_unitY ▸ contDiffOn_affinePlaneSurface 0 euclid3UnitX euclid3UnitY ⊤
/-- Regularity of `xyPlaneSurface` at every point of `ℝ²`. -/
theorem normalCross_xyPlane_ne_zero (q : E2) : normalCross xyPlaneSurface q ≠ 0 :=
  affinePlaneSurface_zero_unitX_unitY ▸
    normalCross_affinePlaneSurface_ne_zero linearIndependent_unitX_unitY 0 q

private theorem surfaceCanonicalSnmSecCurvature_congr_sigma (U : Opens E2) {σ₁ σ₂ : E2 → E3}
    (h : σ₁ = σ₂) (hσ₁ : ContDiffOn ℝ ∞ σ₁ U) (hreg₁ : ∀ z ∈ U, normalCross σ₁ z ≠ 0)
    (hσ₂ : ContDiffOn ℝ ∞ σ₂ U) (hreg₂ : ∀ z ∈ U, normalCross σ₂ z ≠ 0) (C : E3) (p : U) :
    surfaceCanonicalSnmSecCurvature U σ₁ hσ₁ hreg₁ C p =
      surfaceCanonicalSnmSecCurvature U σ₂ hσ₂ hreg₂ C p := by subst h; rfl

/-- Under `C = euclid3UnitZ`, `xyPlaneSurface` has canonical snm sectional curvature `0` at `0`. -/
theorem surfaceCanonicalSnmSecCurvature_xyPlane_euclid3UnitZ :
    surfaceCanonicalSnmSecCurvature ⊤ xyPlaneSurface contDiffOn_xyPlane
        (fun z _ ↦ normalCross_xyPlane_ne_zero z) euclid3UnitZ ⟨0, trivial⟩ = 0 := by
  rw [surfaceCanonicalSnmSecCurvature_congr_sigma ⊤ affinePlaneSurface_zero_unitX_unitY.symm _ _
      (contDiffOn_affinePlaneSurface 0 euclid3UnitX euclid3UnitY ⊤)
      (normalCross_affinePlaneSurface_ne_zero_on linearIndependent_unitX_unitY 0),
    surfaceCanonicalSnmSecCurvature_affinePlaneSurface_eq_zero_iff 0 linearIndependent_unitX_unitY]
  intro w hw; rcases Submodule.mem_span_pair.mp hw with ⟨a, b, rfl⟩
  simp [inner_add_left, real_inner_smul_left, euclid3UnitX_apply, euclid3UnitY_apply]

/-- Rotating `xyPlaneSurface` by `quarterTurnX` changes its canonical snm sectional curvature under
`euclid3UnitZ` from `0` to `1 / 2`. -/
theorem surfaceCanonicalSnmSecCurvature_quarterTurnX_xyPlane_euclid3UnitZ :
    surfaceCanonicalSnmSecCurvature ⊤ (quarterTurnX ∘ xyPlaneSurface)
        (quarterTurnX.contDiff.comp_contDiffOn contDiffOn_xyPlane)
        (fun z _ ↦ normalCross_comp_isometry_ne_zero quarterTurnX quarterTurnX_preserves_cross
          (normalCross_xyPlane_ne_zero z)) euclid3UnitZ ⟨0, trivial⟩ = 1 / 2 := by
  rw [surfaceCanonicalSnmSecCurvature_comp_isometry ⊤ quarterTurnX quarterTurnX_preserves_cross
      xyPlaneSurface contDiffOn_xyPlane (fun z _ ↦ normalCross_xyPlane_ne_zero z),
    quarterTurnX_symm_euclid3UnitZ,
    surfaceCanonicalSnmSecCurvature_congr_sigma ⊤ affinePlaneSurface_zero_unitX_unitY.symm _ _
      (contDiffOn_affinePlaneSurface 0 euclid3UnitX euclid3UnitY ⊤)
      (normalCross_affinePlaneSurface_ne_zero_on linearIndependent_unitX_unitY 0),
    surfaceCanonicalSnmSecCurvature_affinePlaneSurface_eq_half_iff 0 linearIndependent_unitX_unitY
      norm_euclid3UnitY]
  exact Submodule.subset_span (by simp)

/-- **Rigid-motion non-invariance of ambient and intrinsic canonical snm sectional curvatures**:
under `quarterTurnX`, both `K̃` and `K` of `xyPlaneSurface` under `euclid3UnitZ` change from `0` to
`1 / 2`. -/
theorem ambient_and_surfaceCanonicalSnmSecCurvature_not_rigid_motion_invariant :
    (canonicalSnmConnection euclid3UnitZ).symmPlaneSectionalCurvature (xyPlaneSurface 0)
        (tangentPlaneAt xyPlaneSurface 0) = 0 ∧
      (canonicalSnmConnection euclid3UnitZ).symmPlaneSectionalCurvature
        ((quarterTurnX ∘ xyPlaneSurface) 0) (tangentPlaneAt (quarterTurnX ∘ xyPlaneSurface) 0) =
        1 / 2 ∧
      surfaceCanonicalSnmSecCurvature ⊤ xyPlaneSurface contDiffOn_xyPlane
        (fun z _ ↦ normalCross_xyPlane_ne_zero z) euclid3UnitZ ⟨0, trivial⟩ = 0 ∧
      surfaceCanonicalSnmSecCurvature ⊤ (quarterTurnX ∘ xyPlaneSurface)
        (quarterTurnX.contDiff.comp_contDiffOn contDiffOn_xyPlane)
        (fun z _ ↦ normalCross_comp_isometry_ne_zero quarterTurnX quarterTurnX_preserves_cross
          (normalCross_xyPlane_ne_zero z)) euclid3UnitZ ⟨0, trivial⟩ = 1 / 2 := by
  have hK0 := surfaceCanonicalSnmSecCurvature_xyPlane_euclid3UnitZ
  have hK1 := surfaceCanonicalSnmSecCurvature_quarterTurnX_xyPlane_euclid3UnitZ
  have hG0 : gaussCurvature xyPlaneSurface 0 = 0 := by
    rw [← affinePlaneSurface_zero_unitX_unitY, gaussCurvature_affinePlaneSurface]
  have hH0 : meanCurvature xyPlaneSurface 0 = 0 := meanCurvature_plane 0
  have hamb0 := surfaceCanonicalSnmSecCurvature_eq ⊤ xyPlaneSurface contDiffOn_xyPlane
    (fun z _ ↦ normalCross_xyPlane_ne_zero z) euclid3UnitZ ⟨0, trivial⟩
  have hamb1 := surfaceCanonicalSnmSecCurvature_eq ⊤ (quarterTurnX ∘ xyPlaneSurface)
    (quarterTurnX.contDiff.comp_contDiffOn contDiffOn_xyPlane)
    (fun z _ ↦ normalCross_comp_isometry_ne_zero quarterTurnX quarterTurnX_preserves_cross
      (normalCross_xyPlane_ne_zero z)) euclid3UnitZ ⟨0, trivial⟩
  dsimp only at hamb0 hamb1
  rw [hK0, hG0, hH0, mul_zero, add_zero, sub_zero] at hamb0
  rw [hK1, gaussCurvature_comp_isometry quarterTurnX quarterTurnX_preserves_cross,
    meanCurvature_comp_isometry quarterTurnX quarterTurnX_preserves_cross, hG0, hH0, mul_zero,
    add_zero, sub_zero] at hamb1
  exact ⟨hamb0.symm, hamb1.symm, hK0, hK1⟩

/-! ### Part 3: Graph surfaces, PDE characterization, and separation of variables -/

/-- Graph parametrization `(q₀, q₁) ↦ (q₀, q₁, u(q₀, q₁))` of a scalar function `u : ℝ² → ℝ`. -/
def graphSurface (u : E2 → ℝ) : E2 → E3 := fun q ↦ toLp 2 ![q 0, q 1, u q]
/-- Unfolding identity for `graphSurface`. -/
theorem graphSurface_def (u : E2 → ℝ) : graphSurface u = fun q ↦ toLp 2 ![q 0, q 1, u q] := by rfl
@[simp, grind =] theorem graphSurface_apply (u : E2 → ℝ) (q : E2) :
    graphSurface u q = toLp 2 ![q 0, q 1, u q] := by rfl

private theorem graphSurface_eq_sum_units (u : E2 → ℝ) :
    graphSurface u =
      fun q ↦ proj2 0 q • euclid3UnitX + proj2 1 q • euclid3UnitY + u q • euclid3UnitZ := by
  funext q; ext k; fin_cases k <;>
    simp [graphSurface_apply, proj2, euclid3UnitX_apply, euclid3UnitY_apply, euclid3UnitZ_apply]
/-- If `u : ℝ² → ℝ` is smooth on `Ω`, then `graphSurface u` is smooth on `Ω`. -/
theorem contDiffOn_graphSurface {Ω : Opens E2} {u : E2 → ℝ} (hu : ContDiffOn ℝ ∞ u Ω) :
    ContDiffOn ℝ ∞ (graphSurface u) Ω := by
  rw [graphSurface_eq_sum_units]
  exact (((proj2 0).contDiff.contDiffOn.smul contDiffOn_const).add
    ((proj2 1).contDiff.contDiffOn.smul contDiffOn_const)).add (hu.smul contDiffOn_const)
private theorem hasFDerivAt_graphSurface {u : E2 → ℝ} {q : E2} (hu : DifferentiableAt ℝ u q) :
    HasFDerivAt (graphSurface u) ((proj2 0).smulRight euclid3UnitX +
      (proj2 1).smulRight euclid3UnitY + (fderiv ℝ u q).smulRight euclid3UnitZ) q := by
  rw [graphSurface_eq_sum_units]
  exact (((proj2 0).hasFDerivAt.smul_const euclid3UnitX).add
    ((proj2 1).hasFDerivAt.smul_const euclid3UnitY)).add (hu.hasFDerivAt.smul_const euclid3UnitZ)

/-- Coordinate tangent vectors of `graphSurface u`: `(1, 0, ∂₀u(q))` and `(0, 1, ∂₁u(q))`. -/
theorem paramTangent_graphSurface {u : E2 → ℝ} {q : E2} (hu : DifferentiableAt ℝ u q) (i : Fin 2) :
    paramTangent (graphSurface u) q i =
      (if i = 0 then euclid3UnitX else euclid3UnitY) + partialDeriv i u q • euclid3UnitZ := by
  rw [paramTangent_def, (hasFDerivAt_graphSurface hu).fderiv]
  fin_cases i <;> ext k <;> fin_cases k <;>
    simp [partialDeriv_apply, proj2, euclid3UnitX_apply, euclid3UnitY_apply, euclid3UnitZ_apply]
/-- Cross-product normal `(-∂₀u(q), -∂₁u(q), 1)` of `graphSurface u`. -/
theorem normalCross_graphSurface {u : E2 → ℝ} {q : E2} (hu : DifferentiableAt ℝ u q) :
    normalCross (graphSurface u) q = toLp 2 ![-partialDeriv 0 u q, -partialDeriv 1 u q, 1] := by
  rw [normalCross_def, paramTangent_graphSurface hu 0, paramTangent_graphSurface hu 1]
  ext k; fin_cases k <;>
    simp [cross_apply, euclid3UnitX_apply, euclid3UnitY_apply, euclid3UnitZ_apply]
/-- A smooth graph `graphSurface u` on `Ω` is regular at every point of `Ω`. -/
theorem normalCross_graphSurface_ne_zero_on {Ω : Opens E2} {u : E2 → ℝ}
    (hu : ContDiffOn ℝ ∞ u Ω) : ∀ q ∈ Ω, normalCross (graphSurface u) q ≠ 0 := by
  intro q hq
  rw [normalCross_graphSurface ((hu.contDiffAt (Ω.isOpen.mem_nhds hq)).differentiableAt (by simp))]
  intro h; simpa using congrArg (fun v : E3 ↦ v 2) h

/-- Unit normal vector `(-u_x, -u_y, 1) / √(1 + u_x² + u_y²)` of `graphSurface u`. -/
theorem unitNormal_graphSurface {u : E2 → ℝ} {q : E2} (hu : DifferentiableAt ℝ u q) :
    unitNormal (graphSurface u) q =
      (Real.sqrt (1 + partialDeriv 0 u q ^ 2 + partialDeriv 1 u q ^ 2))⁻¹ •
        toLp 2 ![-partialDeriv 0 u q, -partialDeriv 1 u q, 1] := by
  have hn : ‖normalCross (graphSurface u) q‖ =
      Real.sqrt (1 + partialDeriv 0 u q ^ 2 + partialDeriv 1 u q ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), normalCross_graphSurface hu]; congr 1
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change (-partialDeriv 0 u q) ^ 2 + (-partialDeriv 1 u q) ^ 2 + (1 : ℝ) ^ 2 = _; ring
  rw [unitNormal_def, hn, normalCross_graphSurface hu]

/-- First fundamental form matrix `!![1 + u_x², u_x u_y; u_x u_y, 1 + u_y²]` of `graphSurface u`.
-/
theorem firstFundForm_graphSurface {u : E2 → ℝ} {q : E2} (hu : DifferentiableAt ℝ u q) :
    firstFundForm (graphSurface u) q =
      !![1 + partialDeriv 0 u q ^ 2, partialDeriv 0 u q * partialDeriv 1 u q;
         partialDeriv 0 u q * partialDeriv 1 u q, 1 + partialDeriv 1 u q ^ 2] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [firstFundForm_apply, paramTangent_graphSurface hu, PiLp.inner_apply,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
      euclid3UnitX_apply, euclid3UnitY_apply, euclid3UnitZ_apply]; ring

/-- Second fundamental form matrix `(1 / √(1 + u_x² + u_y²)) • Hessian(u)` of `graphSurface u`. -/
theorem secondFundFormMat_graphSurface {Ω : Opens E2} {u : E2 → ℝ} (hu : ContDiffOn ℝ ∞ u Ω)
    {q : E2} (hq : q ∈ Ω) (i j : Fin 2) :
    secondFundFormMat (graphSurface u) q i j =
      partialDeriv i (partialDeriv j u) q /
        Real.sqrt (1 + partialDeriv 0 u q ^ 2 + partialDeriv 1 u q ^ 2) := by
  have hd_on (z : E2) (hz : z ∈ Ω) : DifferentiableAt ℝ u z :=
    (hu.contDiffAt (Ω.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hpdj : DifferentiableAt ℝ (partialDeriv j u) q :=
    ((hu.contDiffAt (Ω.isOpen.mem_nhds hq)).partialDeriv (m := 1) (by simp) j).differentiableAt
      one_ne_zero
  have hev : (fun z ↦ paramTangent (graphSurface u) z j) =ᶠ[𝓝 q] fun z ↦
      (if j = 0 then euclid3UnitX else euclid3UnitY) + partialDeriv j u z • euclid3UnitZ := by
    filter_upwards [Ω.isOpen.mem_nhds hq] with z hz using paramTangent_graphSurface (hd_on z hz) j
  have hsd : paramSecondDeriv (graphSurface u) q i j =
      partialDeriv i (partialDeriv j u) q • euclid3UnitZ := by
    change partialDeriv i (fun z ↦ paramTangent (graphSurface u) z j) q = _
    rw [partialDeriv_congr_nhds i hev,
      partialDeriv_add i (differentiableAt_const _) (hpdj.fun_smul (differentiableAt_const _)),
      partialDeriv_const, partialDeriv_fun_smul i hpdj (differentiableAt_const _),
      partialDeriv_const]; simp
  rw [secondFundFormMat_apply, hsd, real_inner_smul_left, inner_euclid3UnitZ_left,
    unitNormal_graphSurface (hd_on q hq)]; simp; ring

/-- Gaussian curvature `(u_xx u_yy - u_xy²) / (1 + u_x² + u_y²)²` of `graphSurface u`. -/
theorem gaussCurvature_graphSurface {Ω : Opens E2} {u : E2 → ℝ} (hu : ContDiffOn ℝ ∞ u Ω)
    {q : E2} (hq : q ∈ Ω) :
    gaussCurvature (graphSurface u) q =
      (partialDeriv 0 (partialDeriv 0 u) q * partialDeriv 1 (partialDeriv 1 u) q -
          partialDeriv 0 (partialDeriv 1 u) q ^ 2) /
        (1 + partialDeriv 0 u q ^ 2 + partialDeriv 1 u q ^ 2) ^ 2 := by
  have hu2 : ContDiffAt ℝ 2 u q := (hu.contDiffAt (Ω.isOpen.mem_nhds hq)).of_le (by simp)
  set W2 : ℝ := 1 + partialDeriv 0 u q ^ 2 + partialDeriv 1 u q ^ 2
  have hW2_pos : 0 < W2 := by positivity
  have hdetI : (firstFundForm (graphSurface u) q).det = W2 := by
    rw [firstFundForm_graphSurface (hu2.differentiableAt (by norm_num))]
    simp [Matrix.det_fin_two, W2]; ring
  rw [gaussCurvature_eq_det_div (normalCross_graphSurface_ne_zero_on hu q hq), hdetI,
    Matrix.det_fin_two, secondFundFormMat_graphSurface hu hq 0 0,
    secondFundFormMat_graphSurface hu hq 1 1, secondFundFormMat_graphSurface hu hq 0 1,
    secondFundFormMat_graphSurface hu hq 1 0, partialDeriv_comm hu2 1 0]
  change (partialDeriv 0 (partialDeriv 0 u) q / Real.sqrt W2 *
        (partialDeriv 1 (partialDeriv 1 u) q / Real.sqrt W2) -
      partialDeriv 0 (partialDeriv 1 u) q / Real.sqrt W2 *
        (partialDeriv 0 (partialDeriv 1 u) q / Real.sqrt W2)) / W2 = _ / W2 ^ 2
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hW2_pos), ne_of_gt hW2_pos]
  rw [Real.sq_sqrt hW2_pos.le]; ring

/-- Scalar mean curvature
`((1 + u_y²) u_xx - 2 u_x u_y u_xy + (1 + u_x²) u_yy) / (2 (1 + u_x² + u_y²)^(3/2))` of
`graphSurface u`. -/
theorem meanCurvature_graphSurface {Ω : Opens E2} {u : E2 → ℝ} (hu : ContDiffOn ℝ ∞ u Ω)
    {q : E2} (hq : q ∈ Ω) :
    meanCurvature (graphSurface u) q =
      ((1 + partialDeriv 1 u q ^ 2) * partialDeriv 0 (partialDeriv 0 u) q -
          2 * partialDeriv 0 u q * partialDeriv 1 u q * partialDeriv 0 (partialDeriv 1 u) q +
          (1 + partialDeriv 0 u q ^ 2) * partialDeriv 1 (partialDeriv 1 u) q) /
        (2 * (1 + partialDeriv 0 u q ^ 2 + partialDeriv 1 u q ^ 2) *
          Real.sqrt (1 + partialDeriv 0 u q ^ 2 + partialDeriv 1 u q ^ 2)) := by
  have hσ2 : ContDiffAt ℝ 2 (graphSurface u) q :=
    ((contDiffOn_graphSurface hu).contDiffAt (Ω.isOpen.mem_nhds hq)).of_le (by simp)
  have hI := firstFundForm_graphSurface ((hu.contDiffAt (Ω.isOpen.mem_nhds hq)).differentiableAt
    (by simp))
  set W2 : ℝ := 1 + partialDeriv 0 u q ^ 2 + partialDeriv 1 u q ^ 2
  have hW2_pos : 0 < W2 := by positivity
  have hI00 : firstFundForm (graphSurface u) q 0 0 = 1 + partialDeriv 0 u q ^ 2 := by rw [hI]; rfl
  have hI01 : firstFundForm (graphSurface u) q 0 1 = partialDeriv 0 u q * partialDeriv 1 u q := by
    rw [hI]; rfl
  have hI11 : firstFundForm (graphSurface u) q 1 1 = 1 + partialDeriv 1 u q ^ 2 := by rw [hI]; rfl
  have hhm := meanCurvature_eq_div_symm hσ2 (normalCross_graphSurface_ne_zero_on hu q hq)
  dsimp only at hhm
  rw [hhm, hI00, hI01, hI11, secondFundFormMat_graphSurface hu hq 0 0,
    secondFundFormMat_graphSurface hu hq 0 1, secondFundFormMat_graphSurface hu hq 1 1,
    show (1 + partialDeriv 0 u q ^ 2) * (1 + partialDeriv 1 u q ^ 2) -
      (partialDeriv 0 u q * partialDeriv 1 u q) ^ 2 = W2 by dsimp [W2]; ring]
  change (partialDeriv 0 (partialDeriv 0 u) q / Real.sqrt W2 * (1 + partialDeriv 1 u q ^ 2) -
      2 * (partialDeriv 0 (partialDeriv 1 u) q / Real.sqrt W2) *
        (partialDeriv 0 u q * partialDeriv 1 u q) +
      partialDeriv 1 (partialDeriv 1 u) q / Real.sqrt W2 * (1 + partialDeriv 0 u q ^ 2)) /
    (2 * W2) = _ / (2 * W2 * Real.sqrt W2)
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hW2_pos), ne_of_gt hW2_pos]

/-- **Graph PDE characterization of `K = K̃` under `euclid3UnitZ`**: at `p : Ω`,
`surfaceCanonicalSnmSecCurvature` of `graphSurface u` agrees with the ambient sectional curvature
iff `2 (u_xx u_yy - u_xy²) = (1 + u_y²) u_xx - 2 u_x u_y u_xy + (1 + u_x²) u_yy`. -/
theorem surfaceCanonicalSnmSecCurvature_graphSurface_eq_ambient_iff
    (Ω : Opens E2) (u : E2 → ℝ) (hu : ContDiffOn ℝ ∞ u Ω) (p : Ω) :
    surfaceCanonicalSnmSecCurvature Ω (graphSurface u) (contDiffOn_graphSurface hu)
        (normalCross_graphSurface_ne_zero_on hu) euclid3UnitZ p =
      (canonicalSnmConnection euclid3UnitZ).symmPlaneSectionalCurvature (graphSurface u p.1)
        (tangentPlaneAt (graphSurface u) p.1) ↔
      2 * (partialDeriv 0 (partialDeriv 0 u) p.1 * partialDeriv 1 (partialDeriv 1 u) p.1 -
          partialDeriv 0 (partialDeriv 1 u) p.1 ^ 2) =
        (1 + partialDeriv 1 u p.1 ^ 2) * partialDeriv 0 (partialDeriv 0 u) p.1 -
          2 * partialDeriv 0 u p.1 * partialDeriv 1 u p.1 *
            partialDeriv 0 (partialDeriv 1 u) p.1 +
          (1 + partialDeriv 0 u p.1 ^ 2) * partialDeriv 1 (partialDeriv 1 u) p.1 := by
  have hd := (hu.contDiffAt (Ω.isOpen.mem_nhds p.2)).differentiableAt (by simp)
  set W2 : ℝ := 1 + partialDeriv 0 u p.1 ^ 2 + partialDeriv 1 u p.1 ^ 2
  have hW2_pos : 0 < W2 := by positivity
  have hNz : ⟪euclid3UnitZ, unitNormal (graphSurface u) p.1⟫_ℝ = 1 / Real.sqrt W2 := by
    rw [inner_euclid3UnitZ_left, unitNormal_graphSurface hd]; simp [one_div, W2]
  rw [surfaceCanonicalSnmSecCurvature_eq_ambient_iff, gaussCurvature_graphSurface hu p.2, hNz,
    meanCurvature_graphSurface hu p.2]
  set A := partialDeriv 0 (partialDeriv 0 u) p.1 * partialDeriv 1 (partialDeriv 1 u) p.1 -
    partialDeriv 0 (partialDeriv 1 u) p.1 ^ 2
  set B := (1 + partialDeriv 1 u p.1 ^ 2) * partialDeriv 0 (partialDeriv 0 u) p.1 -
    2 * partialDeriv 0 u p.1 * partialDeriv 1 u p.1 * partialDeriv 0 (partialDeriv 1 u) p.1 +
    (1 + partialDeriv 0 u p.1 ^ 2) * partialDeriv 1 (partialDeriv 1 u) p.1
  change A / W2 ^ 2 = 1 / Real.sqrt W2 * (B / (2 * W2 * Real.sqrt W2)) ↔ 2 * A = B
  have hrhs : 1 / Real.sqrt W2 * (B / (2 * W2 * Real.sqrt W2)) = B / (2 * W2 ^ 2) := by
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hW2_pos), ne_of_gt hW2_pos]
    rw [Real.sq_sqrt hW2_pos.le]; ring
  rw [hrhs, div_eq_div_iff (pow_ne_zero 2 (ne_of_gt hW2_pos)) (by positivity)]
  constructor <;> intro h <;> nlinarith [pow_pos hW2_pos 2]

/-- Open rectangle `{q : ℝ² | q 0 ∈ I ∧ q 1 ∈ J}` formed from two open subsets `I, J` of `ℝ`. -/
def productOpen (I J : Opens ℝ) : Opens E2 where
  carrier := {q : E2 | q 0 ∈ I ∧ q 1 ∈ J}
  is_open' :=
    (I.isOpen.preimage (proj2 0).continuous).inter (J.isOpen.preimage (proj2 1).continuous)
/-- Unfolding identity for the carrier of `productOpen`. -/
theorem productOpen_def (I J : Opens ℝ) :
    (productOpen I J : Set E2) = {q : E2 | q 0 ∈ I ∧ q 1 ∈ J} := by rfl
@[simp, grind =] theorem mem_productOpen (I J : Opens ℝ) (q : E2) :
    q ∈ productOpen I J ↔ q 0 ∈ I ∧ q 1 ∈ J := by rfl

/-- Separable scalar function `(q₀, q₁) ↦ f(q₀) + g(q₁)` on `ℝ²`. -/
def separableGraph (f g : ℝ → ℝ) : E2 → ℝ := fun q ↦ f (q 0) + g (q 1)
/-- Unfolding identity for `separableGraph`. -/
theorem separableGraph_def (f g : ℝ → ℝ) : separableGraph f g = fun q ↦ f (q 0) + g (q 1) := by rfl
@[simp, grind =] theorem separableGraph_apply (f g : ℝ → ℝ) (q : E2) :
    separableGraph f g q = f (q 0) + g (q 1) := by rfl
/-- Smoothness of `separableGraph f g` on `productOpen I J`. -/
theorem contDiffOn_separableGraph {I J : Opens ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f I) (hg : ContDiffOn ℝ ∞ g J) :
    ContDiffOn ℝ ∞ (separableGraph f g) (productOpen I J) :=
  (hf.comp (proj2 0).contDiff.contDiffOn (fun (_ : E2) (hq : _ ∈ productOpen I J) ↦ hq.1)).add
    (hg.comp (proj2 1).contDiff.contDiffOn (fun (_ : E2) (hq : _ ∈ productOpen I J) ↦ hq.2))

private theorem partialDeriv_comp_proj (i j : Fin 2) {φ : ℝ → ℝ} {q : E2}
    (hφ : DifferentiableAt ℝ φ (q j)) :
    partialDeriv i (fun z : E2 ↦ φ (z j)) q = if i = j then deriv φ (q j) else 0 := by
  have hd : HasFDerivAt (fun z : E2 ↦ φ (z j)) (deriv φ (q j) • proj2 j) q :=
    hφ.hasDerivAt.comp_hasFDerivAt q (proj2 j).hasFDerivAt
  rw [partialDeriv_apply, hd.fderiv]; fin_cases i <;> fin_cases j <;> simp [proj2]

private theorem partialDerivs_separableGraph {I J : Opens ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f I) (hg : ContDiffOn ℝ ∞ g J) {q : E2} (hq : q ∈ productOpen I J) :
    partialDeriv 0 (separableGraph f g) q = deriv f (q 0) ∧
      partialDeriv 1 (separableGraph f g) q = deriv g (q 1) ∧
      partialDeriv 0 (partialDeriv 0 (separableGraph f g)) q = deriv (deriv f) (q 0) ∧
      partialDeriv 0 (partialDeriv 1 (separableGraph f g)) q = 0 ∧
      partialDeriv 1 (partialDeriv 1 (separableGraph f g)) q = deriv (deriv g) (q 1) := by
  have h1st (i : Fin 2) (z : E2) (hz : z ∈ productOpen I J) :
      partialDeriv i (separableGraph f g) z = if i = 0 then deriv f (z 0) else deriv g (z 1) := by
    have hfd := (hf.contDiffAt (I.isOpen.mem_nhds hz.1)).differentiableAt (by simp)
    have hgd := (hg.contDiffAt (J.isOpen.mem_nhds hz.2)).differentiableAt (by simp)
    have hd0 : DifferentiableAt ℝ (fun y : E2 ↦ f (y 0)) z := hfd.comp z (proj2 0).differentiableAt
    have hd1 : DifferentiableAt ℝ (fun y : E2 ↦ g (y 1)) z := hgd.comp z (proj2 1).differentiableAt
    rw [separableGraph_def, partialDeriv_add i hd0 hd1,
      partialDeriv_comp_proj i 0 hfd, partialDeriv_comp_proj i 1 hgd]; fin_cases i <;> simp
  have hev0 : partialDeriv 0 (separableGraph f g) =ᶠ[𝓝 q] fun z ↦ deriv f (z 0) := by
    filter_upwards [(productOpen I J).isOpen.mem_nhds hq] with z hz using h1st 0 z hz
  have hev1 : partialDeriv 1 (separableGraph f g) =ᶠ[𝓝 q] fun z ↦ deriv g (z 1) := by
    filter_upwards [(productOpen I J).isOpen.mem_nhds hq] with z hz using h1st 1 z hz
  have hdf' := ((hf.contDiffAt (I.isOpen.mem_nhds hq.1)).of_le (by simp)).differentiableAt_deriv_two
  have hdg' := ((hg.contDiffAt (J.isOpen.mem_nhds hq.2)).of_le (by simp)).differentiableAt_deriv_two
  refine ⟨h1st 0 q hq, h1st 1 q hq, ?_, ?_, ?_⟩
  · rw [partialDeriv_congr_nhds 0 hev0, partialDeriv_comp_proj 0 0 hdf']; simp
  · rw [partialDeriv_congr_nhds 0 hev1, partialDeriv_comp_proj 0 1 hdg']; simp
  · rw [partialDeriv_congr_nhds 1 hev1, partialDeriv_comp_proj 1 1 hdg']; simp

/-- **Separable graph equation for `K = K̃`**: for `u(x, y) = f(x) + g(y)`, `K = K̃` under
`euclid3UnitZ` at `p : productOpen I J` iff `2 f'' g'' = f'' (1 + g'²) + g'' (1 + f'²)`. -/
theorem surfaceCanonicalSnmSecCurvature_separableGraph_eq_ambient_iff (I J : Opens ℝ) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f I) (hg : ContDiffOn ℝ ∞ g J) (p : productOpen I J) :
    surfaceCanonicalSnmSecCurvature (productOpen I J) (graphSurface (separableGraph f g))
        (contDiffOn_graphSurface (contDiffOn_separableGraph hf hg))
        (normalCross_graphSurface_ne_zero_on (contDiffOn_separableGraph hf hg)) euclid3UnitZ p =
      (canonicalSnmConnection euclid3UnitZ).symmPlaneSectionalCurvature
        (graphSurface (separableGraph f g) p.1)
        (tangentPlaneAt (graphSurface (separableGraph f g)) p.1) ↔
      2 * deriv (deriv f) (p.1 0) * deriv (deriv g) (p.1 1) =
        deriv (deriv f) (p.1 0) * (1 + deriv g (p.1 1) ^ 2) +
          deriv (deriv g) (p.1 1) * (1 + deriv f (p.1 0) ^ 2) := by
  rcases partialDerivs_separableGraph hf hg p.2 with ⟨h0, h1, h00, h01, h11⟩
  rw [surfaceCanonicalSnmSecCurvature_graphSurface_eq_ambient_iff (productOpen I J)
    (separableGraph f g) (contDiffOn_separableGraph hf hg) p, h0, h1, h00, h01, h11]
  constructor <;> intro h <;> linarith

/-- When `f'' = 0` on `I` and `g'' = 0` on `J`, `graphSurface (separableGraph f g)` has `G = H = 0`
and satisfies `K = K̃` at every point of `productOpen I J`. -/
theorem separableGraph_eq_ambient_of_second_deriv_zero (I J : Opens ℝ) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f I) (hg : ContDiffOn ℝ ∞ g J)
    (hf'' : ∀ x ∈ I, deriv (deriv f) x = 0) (hg'' : ∀ y ∈ J, deriv (deriv g) y = 0)
    (p : productOpen I J) :
    gaussCurvature (graphSurface (separableGraph f g)) p.1 = 0 ∧
      meanCurvature (graphSurface (separableGraph f g)) p.1 = 0 ∧
      surfaceCanonicalSnmSecCurvature (productOpen I J) (graphSurface (separableGraph f g))
          (contDiffOn_graphSurface (contDiffOn_separableGraph hf hg))
          (normalCross_graphSurface_ne_zero_on (contDiffOn_separableGraph hf hg)) euclid3UnitZ p =
        (canonicalSnmConnection euclid3UnitZ).symmPlaneSectionalCurvature
          (graphSurface (separableGraph f g) p.1)
          (tangentPlaneAt (graphSurface (separableGraph f g)) p.1) := by
  rcases partialDerivs_separableGraph hf hg p.2 with ⟨-, -, h00, h01, h11⟩
  have hfx := hf'' (p.1 0) p.2.1; have hgy := hg'' (p.1 1) p.2.2
  refine ⟨?_, ?_, ?_⟩
  · rw [gaussCurvature_graphSurface (contDiffOn_separableGraph hf hg) p.2, h00, h01, h11, hfx, hgy]
    simp
  · rw [meanCurvature_graphSurface (contDiffOn_separableGraph hf hg) p.2, h00, h01, h11, hfx, hgy]
    simp
  · rw [surfaceCanonicalSnmSecCurvature_separableGraph_eq_ambient_iff I J hf hg p, hfx, hgy]; ring

/-- Affine separable functions `(a x + b) + (c y + d)` yield `affinePlaneSurface` (and when
`a = c = 0`, planes parallel to the `xy`-plane) with identically zero second derivatives. -/
theorem graphSurface_separableGraph_affine_eq_affinePlaneSurface (a b c d : ℝ) :
    graphSurface (separableGraph (fun x ↦ a * x + b) (fun y ↦ c * y + d)) =
      affinePlaneSurface (toLp 2 ![0, 0, b + d]) (toLp 2 ![1, 0, a]) (toLp 2 ![0, 1, c]) ∧
    (∀ x : ℝ, deriv (deriv fun t ↦ a * t + b) x = 0) ∧
    (∀ y : ℝ, deriv (deriv fun t ↦ c * t + d) y = 0) := by
  have hd1 (m k : ℝ) : deriv (fun t : ℝ ↦ m * t + k) = fun _ ↦ m := by
    funext t; exact (((hasDerivAt_id t).const_mul m).add_const k).deriv.trans (by ring)
  refine ⟨?_, fun x ↦ by simp [hd1], fun y ↦ by simp [hd1]⟩
  funext q; ext i; fin_cases i <;>
    simp [graphSurface_apply, separableGraph_apply, affinePlaneSurface_apply]; ring

/-- **Exclusion of `c = 1 / 2` in separation of variables**: if `g''(y) ≠ 0` and
`2 - (1 + g'(y)²) / g''(y) = 1 / c`, then `c ≠ 1 / 2` because `1 + g'(y)² > 0`. -/
theorem separation_of_variables_ne_half {g : ℝ → ℝ} {y c : ℝ} (hg'' : deriv (deriv g) y ≠ 0)
    (heq : 2 - (1 + deriv g y ^ 2) / deriv (deriv g) y = 1 / c) : c ≠ 1 / 2 := by
  rintro rfl; have htwo : (1 : ℝ) / (1 / 2) = 2 := by norm_num
  rcases div_eq_zero_iff.mp (by linarith : (1 + deriv g y ^ 2) / deriv (deriv g) y = 0) with h | h
  · nlinarith [sq_nonneg (deriv g y)]
  · exact hg'' h

/-- **Separation of variables for non-planar separable graphs**: when `I, J` are nonempty and
`f'' ≠ 0` on `I`, `g'' ≠ 0` on `J`, the separable PDE implies a unique constant `c` (`c ≠ 0`,
`c ≠ 1 / 2`) with `(1 + f'²) / f'' = 1 / c` on `I` and `2 - (1 + g'²) / g'' = 1 / c` on `J`. -/
theorem existsUnique_separation_constant_of_separableGraph_pde
    {I J : Set ℝ} (hI : I.Nonempty) (hJ : J.Nonempty) {f g : ℝ → ℝ}
    (hf'' : ∀ x ∈ I, deriv (deriv f) x ≠ 0) (hg'' : ∀ y ∈ J, deriv (deriv g) y ≠ 0)
    (hpde : ∀ x ∈ I, ∀ y ∈ J,
      2 * deriv (deriv f) x * deriv (deriv g) y =
        deriv (deriv f) x * (1 + deriv g y ^ 2) + deriv (deriv g) y * (1 + deriv f x ^ 2)) :
    ∃! c : ℝ, c ≠ 0 ∧ c ≠ 1 / 2 ∧
      (∀ x ∈ I, (1 + deriv f x ^ 2) / deriv (deriv f) x = 1 / c) ∧
      (∀ y ∈ J, 2 - (1 + deriv g y ^ 2) / deriv (deriv g) y = 1 / c) := by
  rcases hI with ⟨x₀, hx₀⟩; rcases hJ with ⟨y₀, hy₀⟩
  have hsep (x : ℝ) (hx : x ∈ I) (y : ℝ) (hy : y ∈ J) :
      2 - (1 + deriv g y ^ 2) / deriv (deriv g) y = (1 + deriv f x ^ 2) / deriv (deriv f) x := by
    have hxy := hpde x hx y hy; field_simp [hf'' x hx, hg'' y hy]; linarith
  let c : ℝ := deriv (deriv f) x₀ / (1 + deriv f x₀ ^ 2)
  have hc_ne : c ≠ 0 := div_ne_zero (hf'' x₀ hx₀) (by positivity)
  have hinv_c : 1 / c = (1 + deriv f x₀ ^ 2) / deriv (deriv f) x₀ := by dsimp [c]; rw [one_div_div]
  have hy_eq (y : ℝ) (hy : y ∈ J) : 2 - (1 + deriv g y ^ 2) / deriv (deriv g) y = 1 / c :=
    (hsep x₀ hx₀ y hy).trans hinv_c.symm
  have hx_eq (x : ℝ) (hx : x ∈ I) : (1 + deriv f x ^ 2) / deriv (deriv f) x = 1 / c :=
    (hsep x hx y₀ hy₀).symm.trans (hy_eq y₀ hy₀)
  refine ⟨c, ⟨hc_ne, separation_of_variables_ne_half (hg'' y₀ hy₀) (hy_eq y₀ hy₀), hx_eq, hy_eq⟩,
    fun c' ⟨_, _, hx_c', _⟩ ↦ ?_⟩
  have heq_inv : 1 / c' = 1 / c := (hx_c' x₀ hx₀).symm.trans (hx_eq x₀ hx₀)
  rw [one_div, one_div] at heq_inv; exact inv_inj.mp heq_inv

private def logCosInterval (α : ℝ) : Opens ℝ where
  carrier := {t : ℝ | |α * t| < Real.pi / 2}
  is_open' := isOpen_lt (continuous_abs.comp (continuous_const.mul continuous_id)) continuous_const
private def logCosAux (α : ℝ) (t : ℝ) : ℝ := -(1 / α) * Real.log (Real.cos (α * t))
private theorem cos_pos_of_mem_logCosInterval {α t : ℝ} (ht : t ∈ logCosInterval α) :
    0 < Real.cos (α * t) := Real.cos_pos_of_mem_Ioo (abs_lt.mp ht)
private theorem contDiffOn_logCosAux (α : ℝ) :
    ContDiffOn ℝ ∞ (logCosAux α) (logCosInterval α) :=
  contDiffOn_const.mul ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contDiffOn.log
    fun _ ht ↦ ne_of_gt (cos_pos_of_mem_logCosInterval ht))

private theorem deriv_logCosAux {α : ℝ} (hα : α ≠ 0) {t : ℝ} (ht : t ∈ logCosInterval α) :
    deriv (logCosAux α) t = Real.tan (α * t) := by
  have hcos_pos := cos_pos_of_mem_logCosInterval ht
  have hd_in : HasDerivAt (fun s : ℝ ↦ α * s) α t := by simpa using (hasDerivAt_id t).const_mul α
  have hd := (hd_in.cos.log (ne_of_gt hcos_pos)).const_mul (-(1 / α))
  rw [show logCosAux α = fun s ↦ -(1 / α) * Real.log (Real.cos (α * s)) from rfl, hd.deriv,
    Real.tan_eq_sin_div_cos]; field_simp [hα, ne_of_gt hcos_pos]

private theorem deriv_deriv_logCosAux {α : ℝ} (hα : α ≠ 0) {t : ℝ} (ht : t ∈ logCosInterval α) :
    deriv (deriv (logCosAux α)) t = α / Real.cos (α * t) ^ 2 ∧
      deriv (deriv (logCosAux α)) t = α * (1 + deriv (logCosAux α) t ^ 2) := by
  have hcos_pos := cos_pos_of_mem_logCosInterval ht
  have hev : deriv (logCosAux α) =ᶠ[𝓝 t] fun s ↦ Real.tan (α * s) := by
    filter_upwards [(logCosInterval α).isOpen.mem_nhds ht] with s hs using deriv_logCosAux hα hs
  have hd_in : HasDerivAt (fun s : ℝ ↦ α * s) α t := by simpa using (hasDerivAt_id t).const_mul α
  have hd_tan : HasDerivAt (fun s : ℝ ↦ Real.tan (α * s)) ((1 / Real.cos (α * t) ^ 2) * α) t :=
    (Real.hasDerivAt_tan (ne_of_gt hcos_pos)).comp t hd_in
  have hdd : deriv (deriv (logCosAux α)) t = α / Real.cos (α * t) ^ 2 := by
    rw [hev.deriv_eq, hd_tan.deriv]; ring
  refine ⟨hdd, ?_⟩; rw [hdd, deriv_logCosAux hα ht, Real.tan_eq_sin_div_cos]
  have hsc := Real.sin_sq_add_cos_sq (α * t); field_simp [ne_of_gt hcos_pos]; nlinarith [hsc]

/-- Open rectangle `{q : ℝ² | |c q₀| < π / 2 ∧ |c q₁ / (2c - 1)| < π / 2}` for
`exampleLogCosGraph c`. -/
def exampleLogCosDomain (c : ℝ) : Opens E2 where
  carrier := {q : E2 | |c * q 0| < Real.pi / 2 ∧ |c * q 1 / (2 * c - 1)| < Real.pi / 2}
  is_open' :=
    (isOpen_lt (continuous_abs.comp (continuous_const.mul (proj2 0).continuous))
        continuous_const).inter
      (isOpen_lt (continuous_abs.comp
        ((continuous_const.mul (proj2 1).continuous).div_const (2 * c - 1))) continuous_const)
/-- Unfolding identity for the carrier of `exampleLogCosDomain c`. -/
theorem exampleLogCosDomain_def (c : ℝ) :
    (exampleLogCosDomain c : Set E2) =
      {q : E2 | |c * q 0| < Real.pi / 2 ∧ |c * q 1 / (2 * c - 1)| < Real.pi / 2} := by rfl
@[simp, grind =] theorem mem_exampleLogCosDomain (c : ℝ) (q : E2) :
    q ∈ exampleLogCosDomain c ↔
      |c * q 0| < Real.pi / 2 ∧ |c * q 1 / (2 * c - 1)| < Real.pi / 2 := by rfl
/-- `0 ∈ exampleLogCosDomain c` for every `c : ℝ`, so `exampleLogCosDomain c` is always nonempty. -/
theorem zero_mem_exampleLogCosDomain (c : ℝ) : (0 : E2) ∈ exampleLogCosDomain c := by
  simp [Real.pi_pos]

/-- Non-planar separated-variables solution family
`u_c(x, y) = -(1 / c) log(cos(c x)) - ((2c - 1) / c) log(cos(c y / (2c - 1)))`. -/
def exampleLogCosGraph (c : ℝ) : E2 → ℝ :=
  fun q ↦ -(1 / c) * Real.log (Real.cos (c * q 0)) -
    ((2 * c - 1) / c) * Real.log (Real.cos (c * q 1 / (2 * c - 1)))
/-- Unfolding identity for `exampleLogCosGraph`. -/
theorem exampleLogCosGraph_def (c : ℝ) :
    exampleLogCosGraph c = fun q ↦ -(1 / c) * Real.log (Real.cos (c * q 0)) -
      ((2 * c - 1) / c) * Real.log (Real.cos (c * q 1 / (2 * c - 1))) := by rfl
@[simp, grind =] theorem exampleLogCosGraph_apply (c : ℝ) (q : E2) :
    exampleLogCosGraph c q = -(1 / c) * Real.log (Real.cos (c * q 0)) -
      ((2 * c - 1) / c) * Real.log (Real.cos (c * q 1 / (2 * c - 1))) := by rfl

private theorem exampleLogCosGraph_eq_separable {c : ℝ} (hc : c ≠ 0) (hc2 : c ≠ 1 / 2) :
    exampleLogCosGraph c = separableGraph (logCosAux c) (logCosAux (c / (2 * c - 1))) := by
  have h2c : 2 * c - 1 ≠ 0 := fun h ↦ hc2 (by linarith)
  funext q; simp only [exampleLogCosGraph_apply, separableGraph_apply, logCosAux]
  rw [show c / (2 * c - 1) * q 1 = c * q 1 / (2 * c - 1) by ring,
    show -(1 / (c / (2 * c - 1))) = -((2 * c - 1) / c) by field_simp [hc, h2c]]; ring
private theorem exampleLogCosDomain_eq_productOpen (c : ℝ) :
    exampleLogCosDomain c =
      productOpen (logCosInterval c) (logCosInterval (c / (2 * c - 1))) := by
  ext q; change |c * q 0| < Real.pi / 2 ∧ |c * q 1 / (2 * c - 1)| < Real.pi / 2 ↔
    |c * q 0| < Real.pi / 2 ∧ |c / (2 * c - 1) * q 1| < Real.pi / 2
  rw [show c / (2 * c - 1) * q 1 = c * q 1 / (2 * c - 1) by ring]
/-- Smoothness of `exampleLogCosGraph c` on `exampleLogCosDomain c` for `c ≠ 0`, `c ≠ 1 / 2`. -/
theorem contDiffOn_exampleLogCosGraph {c : ℝ} (hc : c ≠ 0) (hc2 : c ≠ 1 / 2) :
    ContDiffOn ℝ ∞ (exampleLogCosGraph c) (exampleLogCosDomain c) := by
  rw [exampleLogCosGraph_eq_separable hc hc2, exampleLogCosDomain_eq_productOpen]
  exact contDiffOn_separableGraph (contDiffOn_logCosAux c) (contDiffOn_logCosAux _)

private theorem gaussCurvature_exampleLogCosGraph_formula {c : ℝ} (hc : c ≠ 0) (hc2 : c ≠ 1 / 2)
    (p : exampleLogCosDomain c) :
    gaussCurvature (graphSurface (exampleLogCosGraph c)) p.1 =
      (c / Real.cos (c * p.1 0) ^ 2 *
          ((c / (2 * c - 1)) / Real.cos (c / (2 * c - 1) * p.1 1) ^ 2)) /
        (1 + partialDeriv 0 (exampleLogCosGraph c) p.1 ^ 2 +
          partialDeriv 1 (exampleLogCosGraph c) p.1 ^ 2) ^ 2 := by
  have hβ : c / (2 * c - 1) ≠ 0 := div_ne_zero hc (fun h ↦ hc2 (by linarith))
  have hp' : p.1 ∈ productOpen (logCosInterval c) (logCosInterval (c / (2 * c - 1))) :=
    exampleLogCosDomain_eq_productOpen c ▸ p.2
  have hsep := exampleLogCosGraph_eq_separable hc hc2
  rcases partialDerivs_separableGraph (contDiffOn_logCosAux c)
      (contDiffOn_logCosAux (c / (2 * c - 1))) hp' with ⟨-, -, h00, h01, h11⟩
  rw [← hsep] at h00 h01 h11
  rw [gaussCurvature_graphSurface (contDiffOn_exampleLogCosGraph hc hc2) p.2, h00, h01, h11,
    (deriv_deriv_logCosAux hc hp'.1).1, (deriv_deriv_logCosAux hβ hp'.2).1,
    zero_pow two_ne_zero, sub_zero]

/-- For `c ≠ 0` and `c ≠ 1 / 2`, `graphSurface (exampleLogCosGraph c)` has nonzero Gaussian
curvature everywhere on `exampleLogCosDomain c`. -/
theorem gaussCurvature_exampleLogCosGraph_ne_zero {c : ℝ} (hc : c ≠ 0) (hc2 : c ≠ 1 / 2)
    (p : exampleLogCosDomain c) :
    gaussCurvature (graphSurface (exampleLogCosGraph c)) p.1 ≠ 0 := by
  have hβ : c / (2 * c - 1) ≠ 0 := div_ne_zero hc (fun h ↦ hc2 (by linarith))
  have hp' : p.1 ∈ productOpen (logCosInterval c) (logCosInterval (c / (2 * c - 1))) :=
    exampleLogCosDomain_eq_productOpen c ▸ p.2
  rw [gaussCurvature_exampleLogCosGraph_formula hc hc2 p]
  exact div_ne_zero (mul_ne_zero
    (div_ne_zero hc (pow_ne_zero 2 (ne_of_gt (cos_pos_of_mem_logCosInterval hp'.1))))
    (div_ne_zero hβ (pow_ne_zero 2 (ne_of_gt (cos_pos_of_mem_logCosInterval hp'.2)))))
    (by positivity)

/-- **Main verification for `exampleLogCosGraph c`**: for `c ≠ 0`, `c ≠ 1 / 2`,
`graphSurface (exampleLogCosGraph c)` satisfies `K = K̃` under `euclid3UnitZ` everywhere on
`exampleLogCosDomain c`. -/
theorem surfaceCanonicalSnmSecCurvature_exampleLogCosGraph_eq_ambient {c : ℝ}
    (hc : c ≠ 0) (hc2 : c ≠ 1 / 2) (p : exampleLogCosDomain c) :
    surfaceCanonicalSnmSecCurvature (exampleLogCosDomain c) (graphSurface (exampleLogCosGraph c))
        (contDiffOn_graphSurface (contDiffOn_exampleLogCosGraph hc hc2))
        (normalCross_graphSurface_ne_zero_on (contDiffOn_exampleLogCosGraph hc hc2))
        euclid3UnitZ p =
      (canonicalSnmConnection euclid3UnitZ).symmPlaneSectionalCurvature
        (graphSurface (exampleLogCosGraph c) p.1)
        (tangentPlaneAt (graphSurface (exampleLogCosGraph c)) p.1) := by
  have h2c : 2 * c - 1 ≠ 0 := fun h ↦ hc2 (by linarith)
  have hβ : c / (2 * c - 1) ≠ 0 := div_ne_zero hc h2c
  have hp' : p.1 ∈ productOpen (logCosInterval c) (logCosInterval (c / (2 * c - 1))) :=
    exampleLogCosDomain_eq_productOpen c ▸ p.2
  rw [surfaceCanonicalSnmSecCurvature_graphSurface_eq_ambient_iff (exampleLogCosDomain c)
    (exampleLogCosGraph c) (contDiffOn_exampleLogCosGraph hc hc2) p]
  have hsep := exampleLogCosGraph_eq_separable hc hc2
  rcases partialDerivs_separableGraph (contDiffOn_logCosAux c)
      (contDiffOn_logCosAux (c / (2 * c - 1))) hp' with ⟨h0, h1, h00, h01, h11⟩
  rw [← hsep] at h0 h1 h00 h01 h11
  rw [h0, h1, h00, h01, h11, (deriv_deriv_logCosAux hc hp'.1).2,
    (deriv_deriv_logCosAux hβ hp'.2).2]; field_simp [h2c]; ring

/-- At `c = 1`, `exampleLogCosDomain 1` is the open square `(-π / 2, π / 2) × (-π / 2, π / 2)`. -/
theorem mem_exampleLogCosDomain_one_iff (q : E2) :
    q ∈ exampleLogCosDomain 1 ↔
      q 0 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
        q 1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  rw [mem_exampleLogCosDomain]; norm_num [abs_lt]

/-- Explicit `c = 1` logarithmic-cosine graph `z = -log(cos x * cos y)`. -/
def logCosProductGraph : E2 → ℝ := fun q ↦ -Real.log (Real.cos (q 0) * Real.cos (q 1))
/-- Unfolding identity for `logCosProductGraph`. -/
theorem logCosProductGraph_def :
    logCosProductGraph = fun q ↦ -Real.log (Real.cos (q 0) * Real.cos (q 1)) := by rfl
@[simp, grind =] theorem logCosProductGraph_apply (q : E2) :
    logCosProductGraph q = -Real.log (Real.cos (q 0) * Real.cos (q 1)) := by rfl
/-- On `exampleLogCosDomain 1`, `exampleLogCosGraph 1` agrees with `logCosProductGraph`. -/
theorem exampleLogCosGraph_one_eq_neg_log_cos_mul {q : E2} (hq : q ∈ exampleLogCosDomain 1) :
    exampleLogCosGraph 1 q = logCosProductGraph q := by
  rcases (mem_exampleLogCosDomain_one_iff q).mp hq with ⟨hq0, hq1⟩
  simp only [exampleLogCosGraph_apply, logCosProductGraph_apply]; norm_num
  rw [Real.log_mul (ne_of_gt (Real.cos_pos_of_mem_Ioo hq0))
    (ne_of_gt (Real.cos_pos_of_mem_Ioo hq1))]; ring
/-- `logCosProductGraph` is smooth (`C^∞`) on `exampleLogCosDomain 1`. -/
theorem contDiffOn_logCosProductGraph : ContDiffOn ℝ ∞ logCosProductGraph (exampleLogCosDomain 1) :=
  (contDiffOn_exampleLogCosGraph one_ne_zero (by norm_num)).congr
    fun _ hq ↦ (exampleLogCosGraph_one_eq_neg_log_cos_mul hq).symm

private theorem partialDerivs_congr_nhds {u₁ u₂ : E2 → ℝ} {q : E2} (h : u₁ =ᶠ[𝓝 q] u₂) :
    partialDeriv 0 u₁ q = partialDeriv 0 u₂ q ∧ partialDeriv 1 u₁ q = partialDeriv 1 u₂ q ∧
      partialDeriv 0 (partialDeriv 0 u₁) q = partialDeriv 0 (partialDeriv 0 u₂) q ∧
      partialDeriv 0 (partialDeriv 1 u₁) q = partialDeriv 0 (partialDeriv 1 u₂) q ∧
      partialDeriv 1 (partialDeriv 1 u₁) q = partialDeriv 1 (partialDeriv 1 u₂) q := by
  have hev0 : partialDeriv 0 u₁ =ᶠ[𝓝 q] partialDeriv 0 u₂ := by
    filter_upwards [h.eventually_nhds] with z hz using partialDeriv_congr_nhds 0 hz
  have hev1 : partialDeriv 1 u₁ =ᶠ[𝓝 q] partialDeriv 1 u₂ := by
    filter_upwards [h.eventually_nhds] with z hz using partialDeriv_congr_nhds 1 hz
  exact ⟨partialDeriv_congr_nhds 0 h, partialDeriv_congr_nhds 1 h, partialDeriv_congr_nhds 0 hev0,
    partialDeriv_congr_nhds 0 hev1, partialDeriv_congr_nhds 1 hev1⟩

/-- `graphSurface logCosProductGraph` has strictly positive Gaussian curvature everywhere on
`(-π / 2, π / 2)²`. -/
theorem gaussCurvature_logCosProductGraph_pos (p : exampleLogCosDomain 1) :
    0 < gaussCurvature (graphSurface logCosProductGraph) p.1 := by
  have hev : logCosProductGraph =ᶠ[𝓝 p.1] exampleLogCosGraph 1 := by
    filter_upwards [(exampleLogCosDomain 1).isOpen.mem_nhds p.2] with q hq using
      (exampleLogCosGraph_one_eq_neg_log_cos_mul hq).symm
  rcases partialDerivs_congr_nhds hev with ⟨h0, h1, h00, h01, h11⟩
  have hp' : p.1 ∈ productOpen (logCosInterval 1) (logCosInterval (1 / (2 * 1 - 1))) :=
    exampleLogCosDomain_eq_productOpen 1 ▸ p.2
  rw [gaussCurvature_graphSurface contDiffOn_logCosProductGraph p.2, h0, h1, h00, h01, h11,
    ← gaussCurvature_graphSurface (contDiffOn_exampleLogCosGraph one_ne_zero (by norm_num)) p.2,
    gaussCurvature_exampleLogCosGraph_formula one_ne_zero (by norm_num) p]
  have hcos0 := cos_pos_of_mem_logCosInterval hp'.1
  have hcos1 := cos_pos_of_mem_logCosInterval hp'.2
  have hc_pos : (0 : ℝ) < 1 / (2 * 1 - 1) := by norm_num
  positivity
/-- `graphSurface logCosProductGraph` has nonzero Gaussian curvature everywhere on
`exampleLogCosDomain 1`. -/
theorem gaussCurvature_logCosProductGraph_ne_zero (p : exampleLogCosDomain 1) :
    gaussCurvature (graphSurface logCosProductGraph) p.1 ≠ 0 :=
  ne_of_gt (gaussCurvature_logCosProductGraph_pos p)

/-- **Verification of the `c = 1` surface `z = -log(cos x * cos y)`**:
`graphSurface logCosProductGraph` satisfies `K = K̃` under `euclid3UnitZ` everywhere on
`(-π / 2, π / 2)²`. -/
theorem surfaceCanonicalSnmSecCurvature_logCosProductGraph_eq_ambient (p : exampleLogCosDomain 1) :
    surfaceCanonicalSnmSecCurvature (exampleLogCosDomain 1) (graphSurface logCosProductGraph)
        (contDiffOn_graphSurface contDiffOn_logCosProductGraph)
        (normalCross_graphSurface_ne_zero_on contDiffOn_logCosProductGraph) euclid3UnitZ p =
      (canonicalSnmConnection euclid3UnitZ).symmPlaneSectionalCurvature
        (graphSurface logCosProductGraph p.1)
        (tangentPlaneAt (graphSurface logCosProductGraph) p.1) := by
  have hev : logCosProductGraph =ᶠ[𝓝 p.1] exampleLogCosGraph 1 := by
    filter_upwards [(exampleLogCosDomain 1).isOpen.mem_nhds p.2] with q hq using
      (exampleLogCosGraph_one_eq_neg_log_cos_mul hq).symm
  rcases partialDerivs_congr_nhds hev with ⟨h0, h1, h00, h01, h11⟩
  rw [surfaceCanonicalSnmSecCurvature_graphSurface_eq_ambient_iff (exampleLogCosDomain 1)
    logCosProductGraph contDiffOn_logCosProductGraph p, h0, h1, h00, h01, h11]
  exact (surfaceCanonicalSnmSecCurvature_graphSurface_eq_ambient_iff (exampleLogCosDomain 1)
    (exampleLogCosGraph 1) (contDiffOn_exampleLogCosGraph one_ne_zero (by norm_num)) p).mp
    (surfaceCanonicalSnmSecCurvature_exampleLogCosGraph_eq_ambient one_ne_zero (by norm_num) p)

end

end Papers.arxiv_2405_12831

end
