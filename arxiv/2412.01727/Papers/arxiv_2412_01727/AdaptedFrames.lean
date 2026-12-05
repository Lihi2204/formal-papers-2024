module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khadidja Derkaoui, Fouzi Hathout, Murat
   Bekar, Yusuf Yayli, "Ruled surfaces and hyper-dual tangent sphere bundle", arXiv:2412.01727,
   https://arxiv.org/abs/2412.01727. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.Lancret
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic
public import PaperLib.Geometry.Sphere.Triangle

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Moving Frames, Slant Helices, Constant-Angle Surfaces, and Circular Helices

This module develops Euclidean moving-frame and parametric ruled-surface infrastructure in
`EuclideanSpace ℝ (Fin 3)` for the space-curve constructions in Section 5 of Derkaoui, Hathout,
Bekar, and Yayli, *Ruled surfaces and hyper-dual tangent sphere bundle* (`arXiv:2412.01727v1`):

1. **Right-handed orthonormal moving frames and coupled ruled surfaces**:
   `IsRightHandedOrthonormalTriple`, cross/triple-product and Parseval identities, coupled base
   curve `coupledBaseCurve`, `ruledSurfaceParam`, Gaussian-curvature developability formula
   `gaussCurvature_ruledSurfaceParam`, and mutual normal-ruling surface duality
   (`AreMutualNormalRulingSurfacesAt`) when `e₁'` and `e₃'` lie along `e₂`.
2. **Frenet frame coupled ruled surfaces**: `{T_α, N_α, B_α}` specialization with base curve
   `frenetBaseCurve α t = B_α(t) - T_α(t)`, vanishing developability determinants, and mutual
   normal-ruling duality (regular along `(t, 0)` whenever `κ_α(t) + τ_α(t) ≠ 0`).
3. **Adapted `{n, c, w}` Darboux frame, slant helices, and constant-angle surfaces**:
   `adaptedNormal`, `adaptedCentral`, `adaptedDarboux`, the unit-Darboux identification
   `w = ‖Ω_α‖⁻¹ • Ω_α`, `w' = ⟨w', c⟩ • c`, `IsSlantHelixOn`, `IsConstantAngleSurfaceOn`,
   constancy of `⟨w(t), d⟩` on `(a, b)`, constant-angle theorems for `adaptedNormalSurface` and
   `adaptedDarbouxSurface`, and the `C^∞` unit-speed witness `unitSpeedCircularHelix`.
4. **Circular helix surfaces and Study moments**: `helixCurve`, `helixUnitTangent`,
   `helixNormalVec`, coordinate formulas, developability of `helixTangentSurface` versus
   non-developability (`tripleProd = c` and `gaussCurvature < 0` for `c ≠ 0`) of
   `helixNormalSurface`, and exact Study moment cross products.

## Main declarations

- Frame & surface core: `IsRightHandedOrthonormalTriple`, `ruledSurfaceParam`, `coupledBaseCurve`,
  `AreMutualNormalRulingSurfacesAt`, `gaussCurvature_ruledSurfaceParam`.
- Frenet & adapted Darboux surfaces: `frenetBaseCurve`, `frenetTangentSurface`,
  `frenetBinormalSurface`, `adaptedNormal`, `adaptedCentral`, `adaptedDarboux`,
  `adaptedDarboux_eq_inv_norm_smul_darbouxVector`, `adaptedBaseCurve`, `adaptedNormalSurface`,
  `adaptedDarbouxSurface`, `IsSlantHelixOn`, `IsConstantAngleSurfaceOn`, `unitSpeedCircularHelix`.
- Circular helix: `helixCurve`, `helixUnitTangent`, `helixNormalVec`, `helixTangentSurface`,
  `helixNormalSurface`, `tripleProd_helixTangentSurface_eq_zero`,
  `tripleProd_helixNormalSurface_eq`, `cross_helixCurve_helixUnitTangent`,
  `cross_helixCurve_helixNormalVec`.

## Source correspondence (`arXiv:2412.01727v1`)

Read against Section 5 of `arXiv:2412.01727v1`:
- Example 14 (Frenet frame): `isRightHandedOrthonormalTriple_frenet`, `frenetBaseCurve`,
  `frenet_baseCurve_identity`, `frenetTangentSurface`, `frenetBinormalSurface`,
  `tripleProd_frenetTangentSurface_eq_zero`, `tripleProd_frenetBinormalSurface_eq_zero`,
  `areMutualNormalRulingSurfacesAt_frenet`, `normalCross_frenet_ne_zero_at_zero`.
- Example 15 (adapted Darboux frame): `adaptedNormal`, `adaptedCentral`, `adaptedDarboux`,
  `deriv_principalNormal_ne_zero`, `isRightHandedOrthonormalTriple_adapted`,
  `adaptedDarboux_eq_inv_norm_smul_darbouxVector`, `deriv_adaptedNormal`, `deriv_adaptedDarboux`,
  `adaptedBaseCurve`, `adapted_baseCurve_identity`, `adaptedNormalSurface`,
  `adaptedDarbouxSurface`, `areMutualNormalRulingSurfacesAt_adapted`, `IsSlantHelixOn`,
  `IsConstantAngleSurfaceOn`, `exists_inner_adaptedDarboux_const_on_Ioo`,
  `isConstantAngleSurfaceOn_adaptedNormalSurface`,
  `isConstantAngleSurfaceOn_adaptedDarbouxSurface`, `unitSpeedCircularHelix_slantHelix_witness`.
- Example 17 (circular helix): `helixCurve`, `helixUnitTangent`, `helixNormalVec`,
  `curveTangent_helixCurve`, `principalNormal_helixCurve_of_pos`, `helixTangentSurface_toLp`,
  `helixNormalSurface_toLp`, `tripleProd_helixTangentSurface_eq_zero`,
  `tripleProd_helixNormalSurface_eq`, `gaussCurvature_helixNormalSurface_neg`,
  `cross_helixCurve_helixUnitTangent`, `cross_helixCurve_helixNormalVec`.

## Formalization notes

In Section 5, Example 17 of `arXiv:2412.01727v1`:
1. Both `Φ₁(t, u)` and `Φ₂(t, v) = ((r - v) cos t, (r - v) sin t, c t)` are described as
   developable for nonzero `r, c`. While `Φ₁` is developable
   (`tripleProd_helixTangentSurface_eq_zero`), `Φ₂` has developability determinant `c`
   (`tripleProd_helixNormalSurface_eq`) and Gaussian curvature `-c² / ((r - v)² + c²)² < 0` for
   `c ≠ 0` (`gaussCurvature_helixNormalSurface_neg`).
2. The displayed formula for `𝔸 = t_K + ε (K × t_K)` prints the prefactor `1 / (r² + c²)` instead
   of `1 / √(r² + c²)` and `+c r (cos t + t sin t)` instead of `-c r (cos t + t sin t)` in the
   second dual component; see `cross_helixCurve_helixUnitTangent`.
-/

public section

open Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2412_01727

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Right-handed orthonormal moving frames and coupled ruled surfaces -/

section MovingFrameAlgebra

/-- Three vectors `e₁, e₂, e₃` in `ℝ³` form a right-handed orthonormal triple if `e₁` and `e₂`
are orthogonal unit vectors and `e₃ = e₁ × e₂`. -/
def IsRightHandedOrthonormalTriple (e₁ e₂ e₃ : ℝ³) : Prop :=
  ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧ e₃ = e₁.cross e₂

theorem isRightHandedOrthonormalTriple_def (e₁ e₂ e₃ : ℝ³) :
    IsRightHandedOrthonormalTriple e₁ e₂ e₃ =
      (‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧ e₃ = e₁.cross e₂) := by rfl

theorem isRightHandedOrthonormalTriple_iff {e₁ e₂ e₃ : ℝ³} :
    IsRightHandedOrthonormalTriple e₁ e₂ e₃ ↔
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧ e₃ = e₁.cross e₂ := by rfl

/-- First vector in a right-handed orthonormal triple has norm `1`. -/
theorem IsRightHandedOrthonormalTriple.norm_first {e₁ e₂ e₃ : ℝ³}
    (h : IsRightHandedOrthonormalTriple e₁ e₂ e₃) : ‖e₁‖ = 1 := h.1

/-- Second vector in a right-handed orthonormal triple has norm `1`. -/
theorem IsRightHandedOrthonormalTriple.norm_second {e₁ e₂ e₃ : ℝ³}
    (h : IsRightHandedOrthonormalTriple e₁ e₂ e₃) : ‖e₂‖ = 1 := h.2.1

/-- Orthogonality `⟪e₁, e₂⟫ = 0` in a right-handed orthonormal triple. -/
theorem IsRightHandedOrthonormalTriple.inner_first_second {e₁ e₂ e₃ : ℝ³}
    (h : IsRightHandedOrthonormalTriple e₁ e₂ e₃) : ⟪e₁, e₂⟫ = 0 := h.2.2.1

/-- Cross-product relation `e₁ × e₂ = e₃` in a right-handed orthonormal triple. -/
theorem IsRightHandedOrthonormalTriple.cross_first_second {e₁ e₂ e₃ : ℝ³}
    (h : IsRightHandedOrthonormalTriple e₁ e₂ e₃) : e₁.cross e₂ = e₃ := h.2.2.2.symm

/-- Third vector `e₃ = e₁ × e₂` in a right-handed orthonormal triple has norm `1`. -/
theorem IsRightHandedOrthonormalTriple.norm_third {e₁ e₂ e₃ : ℝ³}
    (h : IsRightHandedOrthonormalTriple e₁ e₂ e₃) : ‖e₃‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [h.2.2.2, EuclideanSpace.norm_sq_cross, h.1, h.2.1, h.2.2.1]; ring

/-- Orthogonality `⟪e₁, e₃⟫ = 0` in a right-handed orthonormal triple. -/
theorem IsRightHandedOrthonormalTriple.inner_first_third {e₁ e₂ e₃ : ℝ³}
    (h : IsRightHandedOrthonormalTriple e₁ e₂ e₃) : ⟪e₁, e₃⟫ = 0 := by
  rw [h.2.2.2, EuclideanSpace.inner_self_cross]

/-- Orthogonality `⟪e₂, e₃⟫ = 0` in a right-handed orthonormal triple. -/
theorem IsRightHandedOrthonormalTriple.inner_second_third {e₁ e₂ e₃ : ℝ³}
    (h : IsRightHandedOrthonormalTriple e₁ e₂ e₃) : ⟪e₂, e₃⟫ = 0 := by
  rw [h.2.2.2, EuclideanSpace.inner_cross_self]

/-- Cyclic cross-product identity `e₂ × e₃ = e₁` for a right-handed orthonormal triple. -/
theorem IsRightHandedOrthonormalTriple.cross_second_third {e₁ e₂ e₃ : ℝ³}
    (h : IsRightHandedOrthonormalTriple e₁ e₂ e₃) : e₂.cross e₃ = e₁ := by
  rw [h.2.2.2, EuclideanSpace.cross_cross_right, real_inner_self_eq_norm_sq, h.2.1,
    real_inner_comm e₁ e₂, h.2.2.1]; simp

/-- Cyclic cross-product identity `e₃ × e₁ = e₂` for a right-handed orthonormal triple. -/
theorem IsRightHandedOrthonormalTriple.cross_third_first {e₁ e₂ e₃ : ℝ³}
    (h : IsRightHandedOrthonormalTriple e₁ e₂ e₃) : e₃.cross e₁ = e₂ := by
  rw [h.2.2.2, EuclideanSpace.cross_cross_left, real_inner_self_eq_norm_sq, h.1,
    real_inner_comm e₁ e₂, h.2.2.1]; simp

/-- Anticyclic cross-product identity `e₂ × e₁ = -e₃` for a right-handed orthonormal triple. -/
theorem IsRightHandedOrthonormalTriple.cross_second_first {e₁ e₂ e₃ : ℝ³}
    (h : IsRightHandedOrthonormalTriple e₁ e₂ e₃) : e₂.cross e₁ = -e₃ := by
  rw [EuclideanSpace.cross_anticomm, h.cross_first_second]

/-- Anticyclic cross-product identity `e₃ × e₂ = -e₁` for a right-handed orthonormal triple. -/
theorem IsRightHandedOrthonormalTriple.cross_third_second {e₁ e₂ e₃ : ℝ³}
    (h : IsRightHandedOrthonormalTriple e₁ e₂ e₃) : e₃.cross e₂ = -e₁ := by
  rw [EuclideanSpace.cross_anticomm, h.cross_second_third]

/-- Positive orientation `⟨e₁, e₂ × e₃⟩ = 1` of a right-handed orthonormal triple. -/
@[simp]
theorem IsRightHandedOrthonormalTriple.tripleProd_first_second_third {e₁ e₂ e₃ : ℝ³}
    (h : IsRightHandedOrthonormalTriple e₁ e₂ e₃) : e₁.tripleProd e₂ e₃ = 1 := by
  rw [EuclideanSpace.tripleProd_def, h.cross_second_third, real_inner_self_eq_norm_sq, h.1,
    one_pow]

/-- Reversed scalar triple product `⟨e₃, e₂ × e₁⟩ = -1` of a right-handed orthonormal triple. -/
@[simp]
theorem IsRightHandedOrthonormalTriple.tripleProd_third_second_first {e₁ e₂ e₃ : ℝ³}
    (h : IsRightHandedOrthonormalTriple e₁ e₂ e₃) : e₃.tripleProd e₂ e₁ = -1 := by
  rw [EuclideanSpace.tripleProd_def, h.cross_second_first, inner_neg_right,
    real_inner_self_eq_norm_sq, h.norm_third, one_pow]

/-- A right-handed orthonormal triple forms an `Orthonormal` family in `ℝ³`. -/
theorem IsRightHandedOrthonormalTriple.orthonormal {e₁ e₂ e₃ : ℝ³}
    (h : IsRightHandedOrthonormalTriple e₁ e₂ e₃) : Orthonormal ℝ ![e₁, e₂, e₃] := by
  rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;>
    simp [h.norm_first, h.norm_second, h.norm_third, h.inner_first_second, h.inner_first_third,
      h.inner_second_third, real_inner_comm e₁, real_inner_comm e₂]

/-- **Parseval basis expansion** for any right-handed orthonormal triple `(e₁, e₂, e₃)` in `ℝ³`. -/
theorem IsRightHandedOrthonormalTriple.eq_sum_inner_smul {e₁ e₂ e₃ : ℝ³}
    (h : IsRightHandedOrthonormalTriple e₁ e₂ e₃) (v : ℝ³) :
    v = ⟪e₁, v⟫ • e₁ + ⟪e₂, v⟫ • e₂ + ⟪e₃, v⟫ • e₃ := by
  let b := (basisOfOrthonormalOfCardEqFinrank h.orthonormal (by simp)).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact h.orthonormal)
  simpa [b, Fin.sum_univ_three, coe_basisOfOrthonormalOfCardEqFinrank, add_assoc] using
    (b.sum_repr' v).symm

/-- **Coupled base-curve algebraic identity** (first form):
`e₁ × e₂ + ⟨e₃, e₂ × e₁⟩ • e₁ = e₃ - e₁`. -/
theorem IsRightHandedOrthonormalTriple.cross_add_tripleProd_smul_first {e₁ e₂ e₃ : ℝ³}
    (h : IsRightHandedOrthonormalTriple e₁ e₂ e₃) :
    e₁.cross e₂ + (e₃.tripleProd e₂ e₁) • e₁ = e₃ - e₁ := by
  rw [h.cross_first_second, h.tripleProd_third_second_first, neg_one_smul, sub_eq_add_neg]

/-- **Coupled base-curve algebraic identity** (second form):
`e₃ × e₂ + ⟨e₁, e₂ × e₃⟩ • e₃ = e₃ - e₁`. -/
theorem IsRightHandedOrthonormalTriple.cross_add_tripleProd_smul_third {e₁ e₂ e₃ : ℝ³}
    (h : IsRightHandedOrthonormalTriple e₁ e₂ e₃) :
    e₃.cross e₂ + (e₁.tripleProd e₂ e₃) • e₃ = e₃ - e₁ := by
  rw [h.cross_third_second, h.tripleProd_first_second_third, one_smul, sub_eq_neg_add]

end MovingFrameAlgebra

section ParametricRuledSurfaces

/-- The parametric ruled surface `σ(t, u) = k(t) + u • r(t)` in `ℝ³` with base curve `k : ℝ → ℝ³`
and ruling curve `r : ℝ → ℝ³`. -/
noncomputable def ruledSurfaceParam (k r : ℝ → ℝ³) (p : ℝ²) : ℝ³ :=
  k (p 0) + p 1 • r (p 0)

theorem ruledSurfaceParam_def (k r : ℝ → ℝ³) (p : ℝ²) :
    ruledSurfaceParam k r p = k (p 0) + p 1 • r (p 0) := by rfl

@[simp, grind =]
theorem ruledSurfaceParam_toLp (k r : ℝ → ℝ³) (t u : ℝ) :
    ruledSurfaceParam k r (toLp 2 ![t, u]) = k t + u • r t := by rfl

private def proj2 (i : Fin 2) : ℝ² →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i

private lemma hasFDerivAt_ruledSurfaceParam {k r : ℝ → ℝ³} {p : ℝ²}
    (hk : DifferentiableAt ℝ k (p 0)) (hr : DifferentiableAt ℝ r (p 0)) :
    HasFDerivAt (ruledSurfaceParam k r)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv k (p 0))).comp (proj2 0) +
        (p 1 • (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv r (p 0))).comp (proj2 0) +
          (proj2 1).smulRight (r (p 0)))) p :=
  (hk.hasDerivAt.hasFDerivAt.comp p (proj2 0).hasFDerivAt).add
    ((proj2 1).hasFDerivAt.smul (hr.hasDerivAt.hasFDerivAt.comp p (proj2 0).hasFDerivAt))

/-- Smoothness of `ruledSurfaceParam k r` at `p` from smoothness of `k` and `r` at `p 0`. -/
theorem contDiffAt_ruledSurfaceParam {n : WithTop ℕ∞} {k r : ℝ → ℝ³} {p : ℝ²}
    (hk : ContDiffAt ℝ n k (p 0)) (hr : ContDiffAt ℝ n r (p 0)) :
    ContDiffAt ℝ n (ruledSurfaceParam k r) p :=
  (hk.comp p (proj2 0).contDiff.contDiffAt).add
    ((proj2 1).contDiff.contDiffAt.smul (hr.comp p (proj2 0).contDiff.contDiffAt))

/-- First coordinate tangent `∂_t σ(p) = k'(p 0) + p 1 • r'(p 0)` of `ruledSurfaceParam k r`. -/
theorem paramTangent_ruledSurfaceParam_zero {k r : ℝ → ℝ³} {p : ℝ²}
    (hk : DifferentiableAt ℝ k (p 0)) (hr : DifferentiableAt ℝ r (p 0)) :
    ParametricSurface.paramTangent (ruledSurfaceParam k r) p 0 =
      deriv k (p 0) + p 1 • deriv r (p 0) := by
  rw [ParametricSurface.paramTangent_def, (hasFDerivAt_ruledSurfaceParam hk hr).fderiv]
  simp [proj2]

/-- Second coordinate tangent `∂_u σ(p) = r(p 0)` of `ruledSurfaceParam k r`. -/
theorem paramTangent_ruledSurfaceParam_one {k r : ℝ → ℝ³} {p : ℝ²}
    (hk : DifferentiableAt ℝ k (p 0)) (hr : DifferentiableAt ℝ r (p 0)) :
    ParametricSurface.paramTangent (ruledSurfaceParam k r) p 1 = r (p 0) := by
  rw [ParametricSurface.paramTangent_def, (hasFDerivAt_ruledSurfaceParam hk hr).fderiv]
  simp [proj2]

/-- Surface normal cross product `(k'(p 0) + p 1 • r'(p 0)) × r(p 0)` of a ruled surface. -/
theorem normalCross_ruledSurfaceParam {k r : ℝ → ℝ³} {p : ℝ²}
    (hk : DifferentiableAt ℝ k (p 0)) (hr : DifferentiableAt ℝ r (p 0)) :
    ParametricSurface.normalCross (ruledSurfaceParam k r) p =
      (deriv k (p 0) + p 1 • deriv r (p 0)).cross (r (p 0)) := by
  rw [ParametricSurface.normalCross_def, paramTangent_ruledSurfaceParam_zero hk hr,
    paramTangent_ruledSurfaceParam_one hk hr, EuclideanSpace.cross_def]

private lemma hasFDerivAt_paramTangent_ruledSurfaceParam_one {k r : ℝ → ℝ³} {p : ℝ²}
    (hk : ContDiffAt ℝ 2 k (p 0)) (hr : ContDiffAt ℝ 2 r (p 0)) :
    HasFDerivAt (fun q ↦ ParametricSurface.paramTangent (ruledSurfaceParam k r) q 1)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv r (p 0))).comp (proj2 0)) p := by
  have hr1 : HasDerivAt r (deriv r (p 0)) (p 0) := (hr.differentiableAt (by norm_num)).hasDerivAt
  have hk_ev : ∀ᶠ s in nhds (p 0), ContDiffAt ℝ 2 k s := hk.eventually (by simp)
  have hr_ev : ∀ᶠ s in nhds (p 0), ContDiffAt ℝ 2 r s := hr.eventually (by simp)
  have hev : (fun q : ℝ² ↦ ParametricSurface.paramTangent (ruledSurfaceParam k r) q 1) =ᶠ[nhds p]
      r ∘ proj2 0 := by
    filter_upwards [(proj2 0).continuous.continuousAt.eventually hk_ev,
      (proj2 0).continuous.continuousAt.eventually hr_ev] with q hkq hrq
    exact paramTangent_ruledSurfaceParam_one (hkq.differentiableAt (by norm_num))
      (hrq.differentiableAt (by norm_num))
  exact (hr1.hasFDerivAt.comp p (proj2 0).hasFDerivAt).congr_of_eventuallyEq hev

/-- **Gaussian curvature formula for parametric ruled surfaces**: at a regular `C²` point `p`,
`K(p) = -⟨k'(p 0), r(p 0) × r'(p 0)⟩² / ‖normalCross(p)‖⁴`. -/
theorem gaussCurvature_ruledSurfaceParam {k r : ℝ → ℝ³} {p : ℝ²}
    (hk : ContDiffAt ℝ 2 k (p 0)) (hr : ContDiffAt ℝ 2 r (p 0))
    (hnc : ParametricSurface.normalCross (ruledSurfaceParam k r) p ≠ 0) :
    ParametricSurface.gaussCurvature (ruledSurfaceParam k r) p =
      -((deriv k (p 0)).tripleProd (r (p 0)) (deriv r (p 0))) ^ 2 /
        ‖ParametricSurface.normalCross (ruledSurfaceParam k r) p‖ ^ 4 := by
  have hσ : ContDiffAt ℝ 2 (ruledSurfaceParam k r) p := contDiffAt_ruledSurfaceParam hk hr
  have hf1 := hasFDerivAt_paramTangent_ruledSurfaceParam_one hk hr
  have h01 : ParametricSurface.paramSecondDeriv (ruledSurfaceParam k r) p 0 1 = deriv r (p 0) := by
    rw [ParametricSurface.paramSecondDeriv_def, hf1.fderiv]; simp [proj2]
  have h11 : ParametricSurface.paramSecondDeriv (ruledSurfaceParam k r) p 1 1 = 0 := by
    rw [ParametricSurface.paramSecondDeriv_def, hf1.fderiv]; simp [proj2]
  have h10 : ParametricSurface.paramSecondDeriv (ruledSurfaceParam k r) p 1 0 = deriv r (p 0) :=
    (ParametricSurface.paramSecondDeriv_comm hσ 1 0).trans h01
  have hin : ⟪deriv r (p 0), ParametricSurface.normalCross (ruledSurfaceParam k r) p⟫ =
      (deriv k (p 0)).tripleProd (r (p 0)) (deriv r (p 0)) := by
    rw [normalCross_ruledSurfaceParam (hk.differentiableAt (by norm_num))
      (hr.differentiableAt (by norm_num)), EuclideanSpace.cross_add_left,
      EuclideanSpace.cross_smul_left, inner_add_right, real_inner_smul_right,
      EuclideanSpace.inner_self_cross, mul_zero, add_zero, ← EuclideanSpace.tripleProd_def,
      EuclideanSpace.tripleProd_cyclic]
  have hn0 : ‖ParametricSurface.normalCross (ruledSurfaceParam k r) p‖ ≠ 0 :=
    norm_ne_zero_iff.mpr hnc
  have hII : (ParametricSurface.secondFundFormMat (ruledSurfaceParam k r) p).det =
      -((deriv k (p 0)).tripleProd (r (p 0)) (deriv r (p 0))) ^ 2 /
        ‖ParametricSurface.normalCross (ruledSurfaceParam k r) p‖ ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [ParametricSurface.secondFundFormMat_apply, h01, h10, h11, inner_zero_left, mul_zero,
      zero_sub, ParametricSurface.unitNormal_def, real_inner_smul_right, hin]
    field_simp [hn0]
  rw [ParametricSurface.gaussCurvature_eq_det_div hnc, hII,
    ParametricSurface.firstFundForm_det_eq_norm_sq_normalCross]
  field_simp [hn0]

private lemma unitNormal_of_normalCross_eq_smul_unit {σ : ℝ² → ℝ³} {p : ℝ²} {c : ℝ} {w : ℝ³}
    (hnc : ParametricSurface.normalCross σ p = c • w) (hw : ‖w‖ = 1) (hc : c ≠ 0) :
    (ParametricSurface.unitNormal σ p = w ∨ ParametricSurface.unitNormal σ p = -w) ∧
      ∀ d : ℝ³, |⟪ParametricSurface.unitNormal σ p, d⟫| = |⟪w, d⟫| := by
  have hnorm : ‖ParametricSurface.normalCross σ p‖ = |c| := by
    rw [hnc, norm_smul, Real.norm_eq_abs, hw, mul_one]
  have hu : ParametricSurface.unitNormal σ p = (|c|⁻¹ * c) • w := by
    rw [ParametricSurface.unitNormal_def, hnorm, hnc, smul_smul]
  have hpm : |c|⁻¹ * c = 1 ∨ |c|⁻¹ * c = -1 := by
    rcases lt_or_gt_of_ne hc with hlt | hgt
    · right; rw [abs_of_neg hlt]; field_simp [hc]
    · left; rw [abs_of_pos hgt, inv_mul_cancel₀ hc]
  refine ⟨?_, fun d ↦ ?_⟩
  · rcases hpm with h1 | hm1
    · left; rw [hu, h1, one_smul]
    · right; rw [hu, hm1, neg_one_smul]
  · rw [hu, real_inner_smul_left, abs_mul]
    rcases hpm with h1 | hm1
    · simp [h1]
    · simp [hm1]

end ParametricRuledSurfaces

section CoupledMovingFrames

/-- The coupled base curve `k(t) = e₃(t) - e₁(t)` associated with `e₁, e₃ : ℝ → ℝ³`. -/
def coupledBaseCurve (e₁ e₃ : ℝ → ℝ³) (t : ℝ) : ℝ³ := e₃ t - e₁ t

theorem coupledBaseCurve_def (e₁ e₃ : ℝ → ℝ³) (t : ℝ) :
    coupledBaseCurve e₁ e₃ t = e₃ t - e₁ t := by rfl

/-- Two ruled surfaces `σ₁, σ₂ : ℝ² → ℝ³` with ruling curves `r₁, r₂ : ℝ → ℝ³` are *mutual
normal-ruling surfaces* at `t` along `(t, 0)` if `normalCross σ₁ (t, 0) ∈ ℝ ∙ r₂(t)` and
`normalCross σ₂ (t, 0) ∈ ℝ ∙ r₁(t)`. -/
def AreMutualNormalRulingSurfacesAt (σ₁ σ₂ : ℝ² → ℝ³) (r₁ r₂ : ℝ → ℝ³) (t : ℝ) : Prop :=
  ParametricSurface.normalCross σ₁ (toLp 2 ![t, 0]) ∈ Submodule.span ℝ {r₂ t} ∧
    ParametricSurface.normalCross σ₂ (toLp 2 ![t, 0]) ∈ Submodule.span ℝ {r₁ t}

theorem areMutualNormalRulingSurfacesAt_def (σ₁ σ₂ : ℝ² → ℝ³) (r₁ r₂ : ℝ → ℝ³) (t : ℝ) :
    AreMutualNormalRulingSurfacesAt σ₁ σ₂ r₁ r₂ t =
      (ParametricSurface.normalCross σ₁ (toLp 2 ![t, 0]) ∈ Submodule.span ℝ {r₂ t} ∧
        ParametricSurface.normalCross σ₂ (toLp 2 ![t, 0]) ∈ Submodule.span ℝ {r₁ t}) := by rfl

@[simp, grind =]
theorem areMutualNormalRulingSurfacesAt_iff {σ₁ σ₂ : ℝ² → ℝ³} {r₁ r₂ : ℝ → ℝ³} {t : ℝ} :
    AreMutualNormalRulingSurfacesAt σ₁ σ₂ r₁ r₂ t ↔
      ParametricSurface.normalCross σ₁ (toLp 2 ![t, 0]) ∈ Submodule.span ℝ {r₂ t} ∧
        ParametricSurface.normalCross σ₂ (toLp 2 ![t, 0]) ∈ Submodule.span ℝ {r₁ t} := by rfl

/-- In any right-handed orthonormal moving frame `(e₁, e₂, e₃)` near `t`, if `e₁'(t) = α₁ • e₂(t)`,
then `e₃'(t) = ⟨e₃'(t), e₂(t)⟩ • e₂(t)`. -/
theorem deriv_third_eq_inner_smul_of_isRightHandedOrthonormalTriple {e₁ e₂ e₃ : ℝ → ℝ³}
    {α₁ t : ℝ} (htriple : ∀ᶠ s in nhds t, IsRightHandedOrthonormalTriple (e₁ s) (e₂ s) (e₃ s))
    (he₁ : DifferentiableAt ℝ e₁ t) (he₃ : DifferentiableAt ℝ e₃ t)
    (he₁' : deriv e₁ t = α₁ • e₂ t) :
    deriv e₃ t = ⟪deriv e₃ t, e₂ t⟫ • e₂ t := by
  have ht : IsRightHandedOrthonormalTriple (e₁ t) (e₂ t) (e₃ t) := htriple.self_of_nhds
  have h13_deriv := (he₁.hasDerivAt.inner ℝ he₃.hasDerivAt).unique
    ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (htriple.mono fun _ hs ↦ hs.inner_first_third))
  rw [he₁', real_inner_smul_left, ht.inner_second_third, mul_zero, add_zero] at h13_deriv
  have h33_deriv := (he₃.hasDerivAt.inner ℝ he₃.hasDerivAt).unique
    ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
      (htriple.mono fun s hs ↦ by dsimp only; rw [real_inner_self_eq_norm_sq, hs.norm_third]; ring))
  have h33 : ⟪e₃ t, deriv e₃ t⟫ = 0 := by
    have hcomm := real_inner_comm (deriv e₃ t) (e₃ t); linarith
  have hexp := ht.eq_sum_inner_smul (deriv e₃ t)
  rw [h13_deriv, h33, zero_smul, zero_smul, zero_add, add_zero] at hexp
  rw [real_inner_comm (e₂ t) (deriv e₃ t)]; exact hexp

/-- Derivative `(α₃ - α₁) • e₂(t)` of `coupledBaseCurve e₁ e₃` when `e₁' = α₁ • e₂` and
`e₃' = α₃ • e₂`. -/
theorem deriv_coupledBaseCurve {e₁ e₂ e₃ : ℝ → ℝ³} {α₁ α₃ t : ℝ}
    (he₁ : DifferentiableAt ℝ e₁ t) (he₃ : DifferentiableAt ℝ e₃ t)
    (he₁' : deriv e₁ t = α₁ • e₂ t) (he₃' : deriv e₃ t = α₃ • e₂ t) :
    deriv (coupledBaseCurve e₁ e₃) t = (α₃ - α₁) • e₂ t := by
  have hd : HasDerivAt (coupledBaseCurve e₁ e₃) (deriv e₃ t - deriv e₁ t) t :=
    he₃.hasDerivAt.sub he₁.hasDerivAt
  rw [hd.deriv, he₃', he₁', ← sub_smul]

/-- Vanishing developability determinant `⟨k'(t), e₁(t) × e₁'(t)⟩ = 0` for `Φ₁`. -/
theorem tripleProd_coupledBaseCurve_first {e₁ e₂ e₃ : ℝ → ℝ³} {α₁ α₃ t : ℝ}
    (he₁ : DifferentiableAt ℝ e₁ t) (he₃ : DifferentiableAt ℝ e₃ t)
    (he₁' : deriv e₁ t = α₁ • e₂ t) (he₃' : deriv e₃ t = α₃ • e₂ t) :
    (deriv (coupledBaseCurve e₁ e₃) t).tripleProd (e₁ t) (deriv e₁ t) = 0 := by
  rw [deriv_coupledBaseCurve he₁ he₃ he₁' he₃', he₁', EuclideanSpace.tripleProd_def,
    EuclideanSpace.cross_smul_right, real_inner_smul_left, real_inner_smul_right,
    EuclideanSpace.inner_cross_self, mul_zero, mul_zero]

/-- Vanishing developability determinant `⟨k'(t), e₃(t) × e₃'(t)⟩ = 0` for `Φ₂`. -/
theorem tripleProd_coupledBaseCurve_third {e₁ e₂ e₃ : ℝ → ℝ³} {α₁ α₃ t : ℝ}
    (he₁ : DifferentiableAt ℝ e₁ t) (he₃ : DifferentiableAt ℝ e₃ t)
    (he₁' : deriv e₁ t = α₁ • e₂ t) (he₃' : deriv e₃ t = α₃ • e₂ t) :
    (deriv (coupledBaseCurve e₁ e₃) t).tripleProd (e₃ t) (deriv e₃ t) = 0 := by
  rw [deriv_coupledBaseCurve he₁ he₃ he₁' he₃', he₃', EuclideanSpace.tripleProd_def,
    EuclideanSpace.cross_smul_right, real_inner_smul_left, real_inner_smul_right,
    EuclideanSpace.inner_cross_self, mul_zero, mul_zero]

/-- Coordinate tangents and normal cross product `-(α₃ + (u - 1) α₁) • e₃(t)` of
`Φ₁(t, u) = (e₃(t) - e₁(t)) + u • e₁(t)`. -/
theorem coupledSurface_first_tangents_and_normalCross {e₁ e₂ e₃ : ℝ → ℝ³} {α₁ α₃ t : ℝ}
    (ht : IsRightHandedOrthonormalTriple (e₁ t) (e₂ t) (e₃ t))
    (he₁ : DifferentiableAt ℝ e₁ t) (he₃ : DifferentiableAt ℝ e₃ t)
    (he₁' : deriv e₁ t = α₁ • e₂ t) (he₃' : deriv e₃ t = α₃ • e₂ t) (u : ℝ) :
    let σ₁ := ruledSurfaceParam (coupledBaseCurve e₁ e₃) e₁
    ParametricSurface.paramTangent σ₁ (toLp 2 ![t, u]) 0 = (α₃ + (u - 1) * α₁) • e₂ t ∧
      ParametricSurface.paramTangent σ₁ (toLp 2 ![t, u]) 1 = e₁ t ∧
      ParametricSurface.normalCross σ₁ (toLp 2 ![t, u]) = -(α₃ + (u - 1) * α₁) • e₃ t := by
  have hk : DifferentiableAt ℝ (coupledBaseCurve e₁ e₃) t := he₃.sub he₁
  have h0 : ParametricSurface.paramTangent (ruledSurfaceParam (coupledBaseCurve e₁ e₃) e₁)
      (toLp 2 ![t, u]) 0 = (α₃ + (u - 1) * α₁) • e₂ t := by
    refine (paramTangent_ruledSurfaceParam_zero (p := toLp 2 ![t, u]) hk he₁).trans ?_
    change deriv (coupledBaseCurve e₁ e₃) t + u • deriv e₁ t = _
    rw [deriv_coupledBaseCurve he₁ he₃ he₁' he₃', he₁', smul_smul, ← add_smul]; congr 1; ring
  have h1 := paramTangent_ruledSurfaceParam_one (p := toLp 2 ![t, u]) hk he₁
  refine ⟨h0, h1, ?_⟩
  rw [ParametricSurface.normalCross_def, h0, h1, ← EuclideanSpace.cross_def,
    EuclideanSpace.cross_smul_left]
  change _ • (e₂ t).cross (e₁ t) = _; rw [ht.cross_second_first, smul_neg, neg_smul]

/-- Coordinate tangents and normal cross product `((1 + v) α₃ - α₁) • e₁(t)` of
`Φ₂(t, v) = (e₃(t) - e₁(t)) + v • e₃(t)`. -/
theorem coupledSurface_third_tangents_and_normalCross {e₁ e₂ e₃ : ℝ → ℝ³} {α₁ α₃ t : ℝ}
    (ht : IsRightHandedOrthonormalTriple (e₁ t) (e₂ t) (e₃ t))
    (he₁ : DifferentiableAt ℝ e₁ t) (he₃ : DifferentiableAt ℝ e₃ t)
    (he₁' : deriv e₁ t = α₁ • e₂ t) (he₃' : deriv e₃ t = α₃ • e₂ t) (v : ℝ) :
    let σ₂ := ruledSurfaceParam (coupledBaseCurve e₁ e₃) e₃
    ParametricSurface.paramTangent σ₂ (toLp 2 ![t, v]) 0 = ((1 + v) * α₃ - α₁) • e₂ t ∧
      ParametricSurface.paramTangent σ₂ (toLp 2 ![t, v]) 1 = e₃ t ∧
      ParametricSurface.normalCross σ₂ (toLp 2 ![t, v]) = ((1 + v) * α₃ - α₁) • e₁ t := by
  have hk : DifferentiableAt ℝ (coupledBaseCurve e₁ e₃) t := he₃.sub he₁
  have h0 : ParametricSurface.paramTangent (ruledSurfaceParam (coupledBaseCurve e₁ e₃) e₃)
      (toLp 2 ![t, v]) 0 = ((1 + v) * α₃ - α₁) • e₂ t := by
    refine (paramTangent_ruledSurfaceParam_zero (p := toLp 2 ![t, v]) hk he₃).trans ?_
    change deriv (coupledBaseCurve e₁ e₃) t + v • deriv e₃ t = _
    rw [deriv_coupledBaseCurve he₁ he₃ he₁' he₃', he₃', smul_smul, ← add_smul]; congr 1; ring
  have h1 := paramTangent_ruledSurfaceParam_one (p := toLp 2 ![t, v]) hk he₃
  refine ⟨h0, h1, ?_⟩
  rw [ParametricSurface.normalCross_def, h0, h1, ← EuclideanSpace.cross_def,
    EuclideanSpace.cross_smul_left]
  change _ • (e₂ t).cross (e₃ t) = _; rw [ht.cross_second_third]

/-- Along `u = 0` and `v = 0`, the surface normal cross products equal `(α₁ - α₃) • e₃(t)` and
`(α₃ - α₁) • e₁(t)`, establishing `AreMutualNormalRulingSurfacesAt` (and regularity for
`α₁ ≠ α₃`). -/
theorem coupledSurfaces_mutualNormalRuling_at_zero {e₁ e₂ e₃ : ℝ → ℝ³} {α₁ α₃ t : ℝ}
    (ht : IsRightHandedOrthonormalTriple (e₁ t) (e₂ t) (e₃ t))
    (he₁ : DifferentiableAt ℝ e₁ t) (he₃ : DifferentiableAt ℝ e₃ t)
    (he₁' : deriv e₁ t = α₁ • e₂ t) (he₃' : deriv e₃ t = α₃ • e₂ t) :
    let σ₁ := ruledSurfaceParam (coupledBaseCurve e₁ e₃) e₁
    let σ₂ := ruledSurfaceParam (coupledBaseCurve e₁ e₃) e₃
    ParametricSurface.normalCross σ₁ (toLp 2 ![t, 0]) = (α₁ - α₃) • e₃ t ∧
      ParametricSurface.normalCross σ₂ (toLp 2 ![t, 0]) = (α₃ - α₁) • e₁ t ∧
      AreMutualNormalRulingSurfacesAt σ₁ σ₂ e₁ e₃ t ∧
      (α₁ ≠ α₃ → ParametricSurface.normalCross σ₁ (toLp 2 ![t, 0]) ≠ 0 ∧
        ParametricSurface.normalCross σ₂ (toLp 2 ![t, 0]) ≠ 0) := by
  have hnc₁ := (coupledSurface_first_tangents_and_normalCross ht he₁ he₃ he₁' he₃' 0).2.2
  have hnc₂ := (coupledSurface_third_tangents_and_normalCross ht he₁ he₃ he₁' he₃' 0).2.2
  rw [show -(α₃ + (0 - 1) * α₁) = α₁ - α₃ by ring] at hnc₁
  rw [show (1 + (0 : ℝ)) * α₃ - α₁ = α₃ - α₁ by ring] at hnc₂
  refine ⟨hnc₁, hnc₂, ⟨?_, ?_⟩, fun hne ↦ ⟨?_, ?_⟩⟩
  · rw [hnc₁]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [hnc₂]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [hnc₁, smul_ne_zero_iff]
    exact ⟨sub_ne_zero.mpr hne, norm_ne_zero_iff.mp (by rw [ht.norm_third]; exact one_ne_zero)⟩
  · rw [hnc₂, smul_ne_zero_iff]
    exact ⟨sub_ne_zero.mpr hne.symm,
      norm_ne_zero_iff.mp (by rw [ht.norm_first]; exact one_ne_zero)⟩

end CoupledMovingFrames

/-! ### 2. Frenet moving-frame coupled ruled surfaces -/

section FrenetRuledSurfaces

/-- At any Frenet-regular parameter `t`, `(T_α(t), N_α(t), B_α(t))` is a right-handed orthonormal
triple in `ℝ³`. -/
theorem isRightHandedOrthonormalTriple_frenet {α : ℝ → ℝ³} {t : ℝ}
    (hreg : deriv α t ≠ 0) (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) :
    IsRightHandedOrthonormalTriple (InnerProductGeometry.curveTangent α t)
      (InnerProductGeometry.principalNormal α t) (InnerProductGeometry.curveBinormal α t) :=
  ⟨InnerProductGeometry.norm_curveTangent hreg, InnerProductGeometry.norm_principalNormal hacc,
    InnerProductGeometry.inner_curveTangent_principalNormal α t,
    by rw [InnerProductGeometry.curveBinormal_def, EuclideanSpace.cross_def]⟩

/-- The coupled Frenet base curve `k(t) = B_α(t) - T_α(t)` of a space curve `α : ℝ → ℝ³`. -/
noncomputable def frenetBaseCurve (α : ℝ → ℝ³) (t : ℝ) : ℝ³ :=
  InnerProductGeometry.curveBinormal α t - InnerProductGeometry.curveTangent α t

theorem frenetBaseCurve_def (α : ℝ → ℝ³) (t : ℝ) :
    frenetBaseCurve α t =
      InnerProductGeometry.curveBinormal α t - InnerProductGeometry.curveTangent α t := by rfl

/-- Algebraic base-curve identity `T_α × N_α + ⟨B_α, N_α × T_α⟩ T_α = B_α - T_α`. -/
theorem frenet_baseCurve_identity {α : ℝ → ℝ³} {t : ℝ}
    (hreg : deriv α t ≠ 0) (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) :
    (InnerProductGeometry.curveTangent α t).cross (InnerProductGeometry.principalNormal α t) +
      ((InnerProductGeometry.curveBinormal α t).tripleProd
        (InnerProductGeometry.principalNormal α t)
        (InnerProductGeometry.curveTangent α t)) • InnerProductGeometry.curveTangent α t =
      frenetBaseCurve α t :=
  (isRightHandedOrthonormalTriple_frenet hreg hacc).cross_add_tripleProd_smul_first

/-- The first coupled Frenet ruled surface `Φ₁(t, u) = (B_α(t) - T_α(t)) + u • T_α(t)`. -/
noncomputable def frenetTangentSurface (α : ℝ → ℝ³) : ℝ² → ℝ³ :=
  ruledSurfaceParam (frenetBaseCurve α) (InnerProductGeometry.curveTangent α)

theorem frenetTangentSurface_def (α : ℝ → ℝ³) :
    frenetTangentSurface α =
      ruledSurfaceParam (frenetBaseCurve α) (InnerProductGeometry.curveTangent α) := by rfl

/-- The second coupled Frenet ruled surface `Φ₂(t, v) = (B_α(t) - T_α(t)) + v • B_α(t)`. -/
noncomputable def frenetBinormalSurface (α : ℝ → ℝ³) : ℝ² → ℝ³ :=
  ruledSurfaceParam (frenetBaseCurve α) (InnerProductGeometry.curveBinormal α)

theorem frenetBinormalSurface_def (α : ℝ → ℝ³) :
    frenetBinormalSurface α =
      ruledSurfaceParam (frenetBaseCurve α) (InnerProductGeometry.curveBinormal α) := by rfl

/-- Vanishing developability determinant for `frenetTangentSurface α`. -/
theorem tripleProd_frenetTangentSurface_eq_zero {α : ℝ → ℝ³} {t : ℝ}
    (hα : ContDiffAt ℝ 3 α t) (hreg : deriv α t ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) :
    (deriv (frenetBaseCurve α) t).tripleProd (InnerProductGeometry.curveTangent α t)
      (deriv (InnerProductGeometry.curveTangent α) t) = 0 :=
  tripleProd_coupledBaseCurve_first
    (InnerProductGeometry.hasDerivAt_curveTangent (hα.of_le (by norm_num)) hreg).differentiableAt
    (InnerProductGeometry.hasDerivAt_curveBinormal hα hreg hacc).differentiableAt
    (InnerProductGeometry.hasDerivAt_curveTangent (hα.of_le (by norm_num)) hreg).deriv
    (InnerProductGeometry.hasDerivAt_curveBinormal hα hreg hacc).deriv

/-- Vanishing developability determinant for `frenetBinormalSurface α`. -/
theorem tripleProd_frenetBinormalSurface_eq_zero {α : ℝ → ℝ³} {t : ℝ}
    (hα : ContDiffAt ℝ 3 α t) (hreg : deriv α t ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) :
    (deriv (frenetBaseCurve α) t).tripleProd (InnerProductGeometry.curveBinormal α t)
      (deriv (InnerProductGeometry.curveBinormal α) t) = 0 :=
  tripleProd_coupledBaseCurve_third
    (InnerProductGeometry.hasDerivAt_curveTangent (hα.of_le (by norm_num)) hreg).differentiableAt
    (InnerProductGeometry.hasDerivAt_curveBinormal hα hreg hacc).differentiableAt
    (InnerProductGeometry.hasDerivAt_curveTangent (hα.of_le (by norm_num)) hreg).deriv
    (InnerProductGeometry.hasDerivAt_curveBinormal hα hreg hacc).deriv

/-- Surface normal cross product of `frenetTangentSurface α` at `(t, u)`. -/
theorem normalCross_frenetTangentSurface {α : ℝ → ℝ³} {t : ℝ}
    (hα : ContDiffAt ℝ 3 α t) (hreg : deriv α t ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) (u : ℝ) :
    ParametricSurface.normalCross (frenetTangentSurface α) (toLp 2 ![t, u]) =
      (‖deriv α t‖ * (InnerProductGeometry.frenetTorsion α t -
        (u - 1) * InnerProductGeometry.frenetCurvature α t)) •
        InnerProductGeometry.curveBinormal α t := by
  have hT := InnerProductGeometry.hasDerivAt_curveTangent (hα.of_le (by norm_num)) hreg
  have hB := InnerProductGeometry.hasDerivAt_curveBinormal hα hreg hacc
  refine (coupledSurface_first_tangents_and_normalCross
    (isRightHandedOrthonormalTriple_frenet hreg hacc) hT.differentiableAt hB.differentiableAt
    hT.deriv hB.deriv u).2.2.trans ?_; congr 1; ring

/-- Surface normal cross product of `frenetBinormalSurface α` at `(t, v)`. -/
theorem normalCross_frenetBinormalSurface {α : ℝ → ℝ³} {t : ℝ}
    (hα : ContDiffAt ℝ 3 α t) (hreg : deriv α t ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) (v : ℝ) :
    ParametricSurface.normalCross (frenetBinormalSurface α) (toLp 2 ![t, v]) =
      -(‖deriv α t‖ * ((1 + v) * InnerProductGeometry.frenetTorsion α t +
        InnerProductGeometry.frenetCurvature α t)) •
        InnerProductGeometry.curveTangent α t := by
  have hT := InnerProductGeometry.hasDerivAt_curveTangent (hα.of_le (by norm_num)) hreg
  have hB := InnerProductGeometry.hasDerivAt_curveBinormal hα hreg hacc
  refine (coupledSurface_third_tangents_and_normalCross
    (isRightHandedOrthonormalTriple_frenet hreg hacc) hT.differentiableAt hB.differentiableAt
    hT.deriv hB.deriv v).2.2.trans ?_; congr 1; ring

/-- Mutual normal-ruling surface property for `frenetTangentSurface α` and
`frenetBinormalSurface α`. -/
theorem areMutualNormalRulingSurfacesAt_frenet {α : ℝ → ℝ³} {t : ℝ}
    (hα : ContDiffAt ℝ 3 α t) (hreg : deriv α t ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) :
    AreMutualNormalRulingSurfacesAt (frenetTangentSurface α) (frenetBinormalSurface α)
      (InnerProductGeometry.curveTangent α) (InnerProductGeometry.curveBinormal α) t := by
  have hT := InnerProductGeometry.hasDerivAt_curveTangent (hα.of_le (by norm_num)) hreg
  have hB := InnerProductGeometry.hasDerivAt_curveBinormal hα hreg hacc
  exact (coupledSurfaces_mutualNormalRuling_at_zero
    (isRightHandedOrthonormalTriple_frenet hreg hacc) hT.differentiableAt hB.differentiableAt
    hT.deriv hB.deriv).2.2.1

/-- Nonvanishing surface normal cross products along `(t, 0)` whenever `κ_α(t) + τ_α(t) ≠ 0`
(including unit-speed curves `‖deriv α t‖ = 1`). -/
theorem normalCross_frenet_ne_zero_at_zero {α : ℝ → ℝ³} {t : ℝ}
    (hα : ContDiffAt ℝ 3 α t) (hreg : deriv α t ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0)
    (hκτ : InnerProductGeometry.frenetCurvature α t + InnerProductGeometry.frenetTorsion α t ≠ 0) :
    ParametricSurface.normalCross (frenetTangentSurface α) (toLp 2 ![t, 0]) ≠ 0 ∧
      ParametricSurface.normalCross (frenetBinormalSurface α) (toLp 2 ![t, 0]) ≠ 0 := by
  have hT := InnerProductGeometry.hasDerivAt_curveTangent (hα.of_le (by norm_num)) hreg
  have hB := InnerProductGeometry.hasDerivAt_curveBinormal hα hreg hacc
  have hne : ‖deriv α t‖ * InnerProductGeometry.frenetCurvature α t ≠
      -(‖deriv α t‖ * InnerProductGeometry.frenetTorsion α t) := fun heq ↦
    hκτ ((mul_eq_zero.mp (show ‖deriv α t‖ *
      (InnerProductGeometry.frenetCurvature α t + InnerProductGeometry.frenetTorsion α t) = 0 by
        linarith)).resolve_left (norm_ne_zero_iff.mpr hreg))
  exact (coupledSurfaces_mutualNormalRuling_at_zero
    (isRightHandedOrthonormalTriple_frenet hreg hacc) hT.differentiableAt hB.differentiableAt
    hT.deriv hB.deriv).2.2.2 hne

end FrenetRuledSurfaces

/-! ### 3. Adapted principal-normal / Darboux frame, slant helices & constant-angle surfaces -/

section AdaptedDarbouxFrame

/-- First vector `n(t) = N_α(t)` (principal normal) of the adapted moving frame `{n, c, w}`. -/
noncomputable def adaptedNormal (α : ℝ → ℝ³) (t : ℝ) : ℝ³ :=
  InnerProductGeometry.principalNormal α t

theorem adaptedNormal_def (α : ℝ → ℝ³) (t : ℝ) :
    adaptedNormal α t = InnerProductGeometry.principalNormal α t := by rfl

/-- Second vector `c(t) = ‖N'_α(t)‖⁻¹ • N'_α(t)` (central normal) of `{n, c, w}`. -/
noncomputable def adaptedCentral (α : ℝ → ℝ³) (t : ℝ) : ℝ³ :=
  ‖deriv (InnerProductGeometry.principalNormal α) t‖⁻¹ •
    deriv (InnerProductGeometry.principalNormal α) t

theorem adaptedCentral_def (α : ℝ → ℝ³) (t : ℝ) :
    adaptedCentral α t =
      ‖deriv (InnerProductGeometry.principalNormal α) t‖⁻¹ •
        deriv (InnerProductGeometry.principalNormal α) t := by rfl

/-- Third vector `w(t) = n(t) × c(t)` (unit Darboux vector) of `{n, c, w}`. -/
noncomputable def adaptedDarboux (α : ℝ → ℝ³) (t : ℝ) : ℝ³ :=
  (adaptedNormal α t).cross (adaptedCentral α t)

theorem adaptedDarboux_def (α : ℝ → ℝ³) (t : ℝ) :
    adaptedDarboux α t = (adaptedNormal α t).cross (adaptedCentral α t) := by rfl

private lemma norm_sq_smul_add_smul_of_orthonormal {u w : ℝ³} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (huw : ⟪u, w⟫ = 0) (a b : ℝ) : ‖a • u + b • w‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    huw, real_inner_comm u w, huw, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hw]
  ring

/-- Norm relation `‖N'_α(t)‖ = ‖α'(t)‖ * ‖Ω_α(t)‖` and `Ω_α(t) ≠ 0` at a `C³` Frenet-regular
point. -/
theorem norm_deriv_principalNormal_eq {α : ℝ → ℝ³} {t : ℝ}
    (hα : ContDiffAt ℝ 3 α t) (hreg : deriv α t ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) :
    ‖deriv (InnerProductGeometry.principalNormal α) t‖ =
        ‖deriv α t‖ * ‖InnerProductGeometry.darbouxVector α t‖ ∧
      InnerProductGeometry.darbouxVector α t ≠ 0 := by
  have hΩsq : ‖InnerProductGeometry.darbouxVector α t‖ ^ 2 =
      InnerProductGeometry.frenetTorsion α t ^ 2 + InnerProductGeometry.frenetCurvature α t ^ 2 :=
    by
    rw [InnerProductGeometry.darbouxVector_def]
    exact norm_sq_smul_add_smul_of_orthonormal (InnerProductGeometry.norm_curveTangent hreg)
      (InnerProductGeometry.norm_curveBinormal hreg hacc)
      (InnerProductGeometry.inner_curveTangent_curveBinormal α t) _ _
  have hκ : 0 < InnerProductGeometry.frenetCurvature α t :=
    InnerProductGeometry.frenetCurvature_pos_iff.mpr ⟨hreg, hacc⟩
  have hΩ0 : InnerProductGeometry.darbouxVector α t ≠ 0 :=
    norm_ne_zero_iff.mp ((pow_ne_zero_iff two_ne_zero).mp
      (show 0 < ‖InnerProductGeometry.darbouxVector α t‖ ^ 2 by rw [hΩsq]; positivity).ne')
  refine ⟨(sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_, hΩ0⟩
  rw [mul_pow, hΩsq, (InnerProductGeometry.frenet_serret_equations hα hreg hacc).2.1,
    norm_sq_smul_add_smul_of_orthonormal (InnerProductGeometry.norm_curveTangent hreg)
      (InnerProductGeometry.norm_curveBinormal hreg hacc)
      (InnerProductGeometry.inner_curveTangent_curveBinormal α t)]; ring

/-- For a `C³` space curve `α` at `t` with `α'(t) ≠ 0` and `(α''(t))^⊥ ≠ 0`, `N'_α(t) ≠ 0`. -/
theorem deriv_principalNormal_ne_zero {α : ℝ → ℝ³} {t : ℝ}
    (hα : ContDiffAt ℝ 3 α t) (hreg : deriv α t ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) :
    deriv (InnerProductGeometry.principalNormal α) t ≠ 0 := by
  obtain ⟨hn, hΩ0⟩ := norm_deriv_principalNormal_eq hα hreg hacc
  exact norm_ne_zero_iff.mp (hn ▸ mul_ne_zero (norm_ne_zero_iff.mpr hreg)
    (norm_ne_zero_iff.mpr hΩ0))

/-- The adapted moving frame `(n(t), c(t), w(t))` is a right-handed orthonormal triple in `ℝ³`. -/
theorem isRightHandedOrthonormalTriple_adapted {α : ℝ → ℝ³} {t : ℝ}
    (hα : ContDiffAt ℝ 3 α t) (hreg : deriv α t ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) :
    IsRightHandedOrthonormalTriple (adaptedNormal α t) (adaptedCentral α t)
      (adaptedDarboux α t) := by
  have hdN := deriv_principalNormal_ne_zero hα hreg hacc
  refine ⟨InnerProductGeometry.norm_principalNormal hacc, ?_, ?_, rfl⟩
  · rw [adaptedCentral_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hdN)
  · rw [adaptedNormal_def, adaptedCentral_def, real_inner_smul_right,
      (InnerProductGeometry.frenet_serret_equations hα hreg hacc).2.1, inner_add_right,
      real_inner_smul_right, real_inner_smul_right,
      InnerProductGeometry.inner_principalNormal_curveTangent,
      InnerProductGeometry.inner_principalNormal_curveBinormal]; ring

/-- **Darboux vector bridge**: `w(t) = n(t) × c(t)` equals `‖Ω_α(t)‖⁻¹ • Ω_α(t)`. -/
theorem adaptedDarboux_eq_inv_norm_smul_darbouxVector {α : ℝ → ℝ³} {t : ℝ}
    (hα : ContDiffAt ℝ 3 α t) (hreg : deriv α t ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) :
    adaptedDarboux α t =
      ‖InnerProductGeometry.darbouxVector α t‖⁻¹ • InnerProductGeometry.darbouxVector α t := by
  have hNΩ : ⟪InnerProductGeometry.principalNormal α t, InnerProductGeometry.darbouxVector α t⟫ =
      0 := by
    rw [InnerProductGeometry.darbouxVector_def, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, InnerProductGeometry.inner_principalNormal_curveTangent,
      InnerProductGeometry.inner_principalNormal_curveBinormal]; ring
  have hcross : (InnerProductGeometry.principalNormal α t).cross
      (deriv (InnerProductGeometry.principalNormal α) t) =
      ‖deriv α t‖ • InnerProductGeometry.darbouxVector α t := by
    rw [(InnerProductGeometry.darboux_equations hα hreg hacc).2.1, ← EuclideanSpace.cross_def,
      EuclideanSpace.cross_smul_right, EuclideanSpace.cross_cross_right,
      real_inner_self_eq_norm_sq, InnerProductGeometry.norm_principalNormal hacc, hNΩ]; simp
  rw [adaptedDarboux_def, adaptedNormal_def, adaptedCentral_def, EuclideanSpace.cross_smul_right,
    hcross, (norm_deriv_principalNormal_eq hα hreg hacc).1, smul_smul]
  have hv0 : ‖deriv α t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  congr 1; field_simp [hv0]

private lemma contDiffAt_norm_of_ne_zero {n : WithTop ℕ∞} {f : ℝ → ℝ³} {t : ℝ}
    (hf : ContDiffAt ℝ n f t) (h0 : f t ≠ 0) :
    ContDiffAt ℝ n (fun s ↦ ‖f s‖) t := by
  have heq : (fun s ↦ ‖f s‖) = fun s ↦ Real.sqrt ⟪f s, f s⟫ :=
    funext fun s ↦ norm_eq_sqrt_real_inner (f s)
  have hsq0 : ⟪f t, f t⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)
  rw [heq]; exact (Real.contDiffAt_sqrt hsq0).comp t (hf.inner ℝ hf)

private lemma contDiffAt_inv_norm_smul {n : WithTop ℕ∞} {f : ℝ → ℝ³} {t : ℝ}
    (hf : ContDiffAt ℝ n f t) (h0 : f t ≠ 0) :
    ContDiffAt ℝ n (fun s ↦ ‖f s‖⁻¹ • f s) t :=
  ((contDiffAt_norm_of_ne_zero hf h0).inv (norm_ne_zero_iff.mpr h0)).smul hf

private lemma contDiffAt_cross_euclidean {n : WithTop ℕ∞} {f g : ℝ → ℝ³} {t : ℝ}
    (hf : ContDiffAt ℝ n f t) (hg : ContDiffAt ℝ n g t) :
    ContDiffAt ℝ n (fun s ↦ (f s).cross (g s)) t := by
  have hfi := contDiffAt_euclidean.mp hf; have hgi := contDiffAt_euclidean.mp hg
  refine contDiffAt_euclidean.mpr fun i ↦ ?_
  fin_cases i
  · exact ((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))
  · exact ((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))
  · exact ((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))

/-- Smoothness (`C¹` at `t`) of the adapted moving frame `{n, c, w}` for a `C⁴` curve `α`. -/
theorem contDiffAt_adaptedFrame_of_contDiffAt_four {α : ℝ → ℝ³} {t : ℝ}
    (hα : ContDiffAt ℝ 4 α t) (hreg : deriv α t ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) :
    ContDiffAt ℝ 2 (adaptedNormal α) t ∧
      ContDiffAt ℝ 1 (adaptedCentral α) t ∧ ContDiffAt ℝ 1 (adaptedDarboux α) t := by
  have hd1 : ContDiffAt ℝ 3 (deriv α) t := hα.derivWithin (m := 3) (by norm_num)
  have hd2 : ContDiffAt ℝ 2 (deriv (deriv α)) t := hd1.derivWithin (m := 2) (by norm_num)
  have hd1_2 : ContDiffAt ℝ 2 (deriv α) t := hd1.of_le (by norm_num)
  have hn_sq0 : ‖deriv α t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hreg)
  have hacc_cd : ContDiffAt ℝ 2 (InnerProductGeometry.curveNormalAccel α) t := by
    rw [funext (InnerProductGeometry.curveNormalAccel_def α)]
    exact hd2.sub ((((contDiffAt_norm_of_ne_zero hd1_2 hreg).pow 2).inv hn_sq0).smul
      ((hd2.inner ℝ hd1_2).smul hd1_2))
  have hN_cd : ContDiffAt ℝ 2 (adaptedNormal α) t := by
    rw [funext (adaptedNormal_def α), funext (InnerProductGeometry.principalNormal_def α)]
    exact contDiffAt_inv_norm_smul hacc_cd hacc
  have hc_cd : ContDiffAt ℝ 1 (adaptedCentral α) t :=
    contDiffAt_inv_norm_smul (hN_cd.derivWithin (m := 1) (by norm_num))
      (deriv_principalNormal_ne_zero (hα.of_le (by norm_num)) hreg hacc)
  exact ⟨hN_cd, hc_cd, contDiffAt_cross_euclidean (hN_cd.of_le (by norm_num)) hc_cd⟩

/-- First adapted-frame derivative equation `n'(t) = ‖N'_α(t)‖ • c(t)`. -/
theorem deriv_adaptedNormal {α : ℝ → ℝ³} {t : ℝ}
    (hα : ContDiffAt ℝ 3 α t) (hreg : deriv α t ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) :
    deriv (adaptedNormal α) t =
      ‖deriv (InnerProductGeometry.principalNormal α) t‖ • adaptedCentral α t := by
  have hdN := norm_ne_zero_iff.mpr (deriv_principalNormal_ne_zero hα hreg hacc)
  rw [funext (adaptedNormal_def α), adaptedCentral_def, smul_smul, mul_inv_cancel₀ hdN, one_smul]

/-- Third adapted-frame derivative equation `w'(t) = ⟨w'(t), c(t)⟩ • c(t)` at a `C⁴` point. -/
theorem deriv_adaptedDarboux {α : ℝ → ℝ³} {t : ℝ}
    (hα : ContDiffAt ℝ 4 α t) (hreg : deriv α t ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) :
    deriv (adaptedDarboux α) t =
      ⟪deriv (adaptedDarboux α) t, adaptedCentral α t⟫ • adaptedCentral α t := by
  have hα3 : ContDiffAt ℝ 3 α t := hα.of_le (by norm_num)
  obtain ⟨hN_cd, _, hw_cd⟩ := contDiffAt_adaptedFrame_of_contDiffAt_four hα hreg hacc
  have hd1 : ContDiffAt ℝ 2 (deriv α) t := hα3.derivWithin (m := 2) (by norm_num)
  have hd2 : ContDiffAt ℝ 1 (deriv (deriv α)) t := hd1.derivWithin (m := 1) (by norm_num)
  have hW_cont := (contDiffAt_cross_euclidean (hd1.of_le (by norm_num)) hd2).continuousAt
  have hW0 : (deriv α t).cross (deriv (deriv α) t) ≠ 0 := by
    rw [EuclideanSpace.cross_def]
    exact (InnerProductGeometry.curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mp hacc
  have hev : ∀ᶠ s in nhds t, IsRightHandedOrthonormalTriple (adaptedNormal α s)
      (adaptedCentral α s) (adaptedDarboux α s) := by
    filter_upwards [hα3.eventually (by simp), hd1.continuousAt.eventually_ne hreg,
      hW_cont.eventually_ne hW0] with s hs3 hs_reg hs_W
    exact isRightHandedOrthonormalTriple_adapted hs3 hs_reg
      ((InnerProductGeometry.curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hs_reg).mpr hs_W)
  exact deriv_third_eq_inner_smul_of_isRightHandedOrthonormalTriple hev
    (hN_cd.differentiableAt (by norm_num)) (hw_cd.differentiableAt one_ne_zero)
    (deriv_adaptedNormal hα3 hreg hacc)

/-- The coupled adapted base curve `k(t) = w(t) - n(t)` associated with `{n, c, w}`. -/
noncomputable def adaptedBaseCurve (α : ℝ → ℝ³) (t : ℝ) : ℝ³ :=
  adaptedDarboux α t - adaptedNormal α t

theorem adaptedBaseCurve_def (α : ℝ → ℝ³) (t : ℝ) :
    adaptedBaseCurve α t = adaptedDarboux α t - adaptedNormal α t := by rfl

/-- Algebraic base-curve identity `n × c + ⟨w, c × n⟩ n = w - n` for `{n, c, w}`. -/
theorem adapted_baseCurve_identity {α : ℝ → ℝ³} {t : ℝ}
    (hα : ContDiffAt ℝ 3 α t) (hreg : deriv α t ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) :
    (adaptedNormal α t).cross (adaptedCentral α t) +
      ((adaptedDarboux α t).tripleProd (adaptedCentral α t) (adaptedNormal α t)) •
        adaptedNormal α t = adaptedBaseCurve α t :=
  (isRightHandedOrthonormalTriple_adapted hα hreg hacc).cross_add_tripleProd_smul_first

/-- The first coupled adapted ruled surface `Φ₁(t, u) = (w(t) - n(t)) + u • n(t)`. -/
noncomputable def adaptedNormalSurface (α : ℝ → ℝ³) : ℝ² → ℝ³ :=
  ruledSurfaceParam (adaptedBaseCurve α) (adaptedNormal α)

theorem adaptedNormalSurface_def (α : ℝ → ℝ³) :
    adaptedNormalSurface α = ruledSurfaceParam (adaptedBaseCurve α) (adaptedNormal α) := by rfl

/-- The second coupled adapted ruled surface `Φ₂(t, v) = (w(t) - n(t)) + v • w(t)`. -/
noncomputable def adaptedDarbouxSurface (α : ℝ → ℝ³) : ℝ² → ℝ³ :=
  ruledSurfaceParam (adaptedBaseCurve α) (adaptedDarboux α)

theorem adaptedDarbouxSurface_def (α : ℝ → ℝ³) :
    adaptedDarbouxSurface α = ruledSurfaceParam (adaptedBaseCurve α) (adaptedDarboux α) := by rfl

/-- Vanishing developability determinant for `adaptedNormalSurface α`. -/
theorem tripleProd_adaptedNormalSurface_eq_zero {α : ℝ → ℝ³} {t : ℝ}
    (hα : ContDiffAt ℝ 4 α t) (hreg : deriv α t ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) :
    (deriv (adaptedBaseCurve α) t).tripleProd (adaptedNormal α t)
      (deriv (adaptedNormal α) t) = 0 := by
  obtain ⟨hN_cd, _, hw_cd⟩ := contDiffAt_adaptedFrame_of_contDiffAt_four hα hreg hacc
  exact tripleProd_coupledBaseCurve_first (hN_cd.differentiableAt (by norm_num))
    (hw_cd.differentiableAt one_ne_zero) (deriv_adaptedNormal (hα.of_le (by norm_num)) hreg hacc)
    (deriv_adaptedDarboux hα hreg hacc)

/-- Vanishing developability determinant for `adaptedDarbouxSurface α`. -/
theorem tripleProd_adaptedDarbouxSurface_eq_zero {α : ℝ → ℝ³} {t : ℝ}
    (hα : ContDiffAt ℝ 4 α t) (hreg : deriv α t ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) :
    (deriv (adaptedBaseCurve α) t).tripleProd (adaptedDarboux α t)
      (deriv (adaptedDarboux α) t) = 0 := by
  obtain ⟨hN_cd, _, hw_cd⟩ := contDiffAt_adaptedFrame_of_contDiffAt_four hα hreg hacc
  exact tripleProd_coupledBaseCurve_third (hN_cd.differentiableAt (by norm_num))
    (hw_cd.differentiableAt one_ne_zero) (deriv_adaptedNormal (hα.of_le (by norm_num)) hreg hacc)
    (deriv_adaptedDarboux hα hreg hacc)

/-- Surface normal cross product of `adaptedNormalSurface α` at `(t, u)`. -/
theorem normalCross_adaptedNormalSurface {α : ℝ → ℝ³} {t : ℝ}
    (hα : ContDiffAt ℝ 4 α t) (hreg : deriv α t ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) (u : ℝ) :
    ParametricSurface.normalCross (adaptedNormalSurface α) (toLp 2 ![t, u]) =
      -(⟪deriv (adaptedDarboux α) t, adaptedCentral α t⟫ +
          (u - 1) * ‖deriv (InnerProductGeometry.principalNormal α) t‖) •
        adaptedDarboux α t := by
  obtain ⟨hN_cd, _, hw_cd⟩ := contDiffAt_adaptedFrame_of_contDiffAt_four hα hreg hacc
  exact (coupledSurface_first_tangents_and_normalCross
    (isRightHandedOrthonormalTriple_adapted (hα.of_le (by norm_num)) hreg hacc)
    (hN_cd.differentiableAt (by norm_num)) (hw_cd.differentiableAt one_ne_zero)
    (deriv_adaptedNormal (hα.of_le (by norm_num)) hreg hacc)
    (deriv_adaptedDarboux hα hreg hacc) u).2.2

/-- Surface normal cross product of `adaptedDarbouxSurface α` at `(t, v)`. -/
theorem normalCross_adaptedDarbouxSurface {α : ℝ → ℝ³} {t : ℝ}
    (hα : ContDiffAt ℝ 4 α t) (hreg : deriv α t ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) (v : ℝ) :
    ParametricSurface.normalCross (adaptedDarbouxSurface α) (toLp 2 ![t, v]) =
      ((1 + v) * ⟪deriv (adaptedDarboux α) t, adaptedCentral α t⟫ -
          ‖deriv (InnerProductGeometry.principalNormal α) t‖) • adaptedNormal α t := by
  obtain ⟨hN_cd, _, hw_cd⟩ := contDiffAt_adaptedFrame_of_contDiffAt_four hα hreg hacc
  exact (coupledSurface_third_tangents_and_normalCross
    (isRightHandedOrthonormalTriple_adapted (hα.of_le (by norm_num)) hreg hacc)
    (hN_cd.differentiableAt (by norm_num)) (hw_cd.differentiableAt one_ne_zero)
    (deriv_adaptedNormal (hα.of_le (by norm_num)) hreg hacc)
    (deriv_adaptedDarboux hα hreg hacc) v).2.2

/-- Mutual normal-ruling surface property for `adaptedNormalSurface α` and
`adaptedDarbouxSurface α`. -/
theorem areMutualNormalRulingSurfacesAt_adapted {α : ℝ → ℝ³} {t : ℝ}
    (hα : ContDiffAt ℝ 4 α t) (hreg : deriv α t ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) :
    AreMutualNormalRulingSurfacesAt (adaptedNormalSurface α) (adaptedDarbouxSurface α)
      (adaptedNormal α) (adaptedDarboux α) t := by
  obtain ⟨hN_cd, _, hw_cd⟩ := contDiffAt_adaptedFrame_of_contDiffAt_four hα hreg hacc
  exact (coupledSurfaces_mutualNormalRuling_at_zero
    (isRightHandedOrthonormalTriple_adapted (hα.of_le (by norm_num)) hreg hacc)
    (hN_cd.differentiableAt (by norm_num)) (hw_cd.differentiableAt one_ne_zero)
    (deriv_adaptedNormal (hα.of_le (by norm_num)) hreg hacc)
    (deriv_adaptedDarboux hα hreg hacc)).2.2.1

/-- Unit surface normal `± adaptedDarboux α t` of `adaptedNormalSurface α` at regular points. -/
theorem unitNormal_adaptedNormalSurface {α : ℝ → ℝ³} {p : ℝ²}
    (hα : ContDiffAt ℝ 4 α (p 0)) (hreg : deriv α (p 0) ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel α (p 0) ≠ 0)
    (hnc : ParametricSurface.normalCross (adaptedNormalSurface α) p ≠ 0) :
    (ParametricSurface.unitNormal (adaptedNormalSurface α) p = adaptedDarboux α (p 0) ∨
        ParametricSurface.unitNormal (adaptedNormalSurface α) p = -adaptedDarboux α (p 0)) ∧
      ∀ d : ℝ³, |⟪ParametricSurface.unitNormal (adaptedNormalSurface α) p, d⟫| =
        |⟪adaptedDarboux α (p 0), d⟫| := by
  have hp : p = toLp 2 ![p 0, p 1] := by ext i; fin_cases i <;> rfl
  have hnc_eq : ParametricSurface.normalCross (adaptedNormalSurface α) p =
      (-(⟪deriv (adaptedDarboux α) (p 0), adaptedCentral α (p 0)⟫ +
        (p 1 - 1) * ‖deriv (InnerProductGeometry.principalNormal α) (p 0)‖)) •
        adaptedDarboux α (p 0) := by
    nth_rw 1 [hp]; exact normalCross_adaptedNormalSurface hα hreg hacc (p 1)
  exact unitNormal_of_normalCross_eq_smul_unit hnc_eq
    (isRightHandedOrthonormalTriple_adapted (hα.of_le (by norm_num)) hreg hacc).norm_third
    fun h0 ↦ hnc (by rw [hnc_eq, h0, zero_smul])

/-- Unit surface normal `± adaptedNormal α t` of `adaptedDarbouxSurface α` at regular points. -/
theorem unitNormal_adaptedDarbouxSurface {α : ℝ → ℝ³} {p : ℝ²}
    (hα : ContDiffAt ℝ 4 α (p 0)) (hreg : deriv α (p 0) ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel α (p 0) ≠ 0)
    (hnc : ParametricSurface.normalCross (adaptedDarbouxSurface α) p ≠ 0) :
    (ParametricSurface.unitNormal (adaptedDarbouxSurface α) p = adaptedNormal α (p 0) ∨
        ParametricSurface.unitNormal (adaptedDarbouxSurface α) p = -adaptedNormal α (p 0)) ∧
      ∀ d : ℝ³, |⟪ParametricSurface.unitNormal (adaptedDarbouxSurface α) p, d⟫| =
        |⟪adaptedNormal α (p 0), d⟫| := by
  have hp : p = toLp 2 ![p 0, p 1] := by ext i; fin_cases i <;> rfl
  have hnc_eq : ParametricSurface.normalCross (adaptedDarbouxSurface α) p =
      ((1 + p 1) * ⟪deriv (adaptedDarboux α) (p 0), adaptedCentral α (p 0)⟫ -
        ‖deriv (InnerProductGeometry.principalNormal α) (p 0)‖) • adaptedNormal α (p 0) := by
    nth_rw 1 [hp]; exact normalCross_adaptedDarbouxSurface hα hreg hacc (p 1)
  exact unitNormal_of_normalCross_eq_smul_unit hnc_eq
    (isRightHandedOrthonormalTriple_adapted (hα.of_le (by norm_num)) hreg hacc).norm_first
    fun h0 ↦ hnc (by rw [hnc_eq, h0, zero_smul])

end AdaptedDarbouxFrame

section SlantHelicesAndConstantAngleSurfaces

/-- A space curve `α : ℝ → ℝ³` is a *slant helix* on `s ⊆ ℝ` if there exist a unit axis vector
`d ∈ ℝ³` (`‖d‖ = 1`) and a constant `c₀ ∈ ℝ` such that `⟨N_α(t), d⟩ = c₀` for all `t ∈ s`. -/
def IsSlantHelixOn (α : ℝ → ℝ³) (s : Set ℝ) : Prop :=
  ∃ d : ℝ³, ‖d‖ = 1 ∧ ∃ c₀ : ℝ, ∀ t ∈ s, ⟪InnerProductGeometry.principalNormal α t, d⟫ = c₀

theorem isSlantHelixOn_def (α : ℝ → ℝ³) (s : Set ℝ) :
    IsSlantHelixOn α s =
      (∃ d : ℝ³, ‖d‖ = 1 ∧ ∃ c₀ : ℝ,
        ∀ t ∈ s, ⟪InnerProductGeometry.principalNormal α t, d⟫ = c₀) := by rfl

@[simp, grind =]
theorem isSlantHelixOn_iff {α : ℝ → ℝ³} {s : Set ℝ} :
    IsSlantHelixOn α s ↔
      ∃ d : ℝ³, ‖d‖ = 1 ∧ ∃ c₀ : ℝ,
        ∀ t ∈ s, ⟪InnerProductGeometry.principalNormal α t, d⟫ = c₀ := by rfl

/-- A parametrized surface `σ : ℝ² → ℝ³` is a *constant-angle surface* on `Ω ⊆ ℝ²` if there exist
a unit axis vector `d ∈ ℝ³` (`‖d‖ = 1`) and a constant `c₀ ∈ ℝ` such that
`|⟨unitNormal σ p, d⟩| = c₀` for all `p ∈ Ω`. -/
def IsConstantAngleSurfaceOn (σ : ℝ² → ℝ³) (Ω : Set ℝ²) : Prop :=
  ∃ d : ℝ³, ‖d‖ = 1 ∧ ∃ c₀ : ℝ, ∀ p ∈ Ω, |⟪ParametricSurface.unitNormal σ p, d⟫| = c₀

theorem isConstantAngleSurfaceOn_def (σ : ℝ² → ℝ³) (Ω : Set ℝ²) :
    IsConstantAngleSurfaceOn σ Ω =
      (∃ d : ℝ³, ‖d‖ = 1 ∧ ∃ c₀ : ℝ,
        ∀ p ∈ Ω, |⟪ParametricSurface.unitNormal σ p, d⟫| = c₀) := by rfl

@[simp, grind =]
theorem isConstantAngleSurfaceOn_iff {σ : ℝ² → ℝ³} {Ω : Set ℝ²} :
    IsConstantAngleSurfaceOn σ Ω ↔
      ∃ d : ℝ³, ‖d‖ = 1 ∧ ∃ c₀ : ℝ,
        ∀ p ∈ Ω, |⟪ParametricSurface.unitNormal σ p, d⟫| = c₀ := by rfl

private lemma eq_of_hasDerivAt_zero_Ioo {a b : ℝ} {f : ℝ → ℝ}
    (hf : ∀ s ∈ Ioo a b, HasDerivAt f 0 s) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b) : f t₁ = f t₂ := by
  refine (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_) ht₁ ht₂
  rw [fderivWithin_of_isOpen isOpen_Ioo hs]; ext; simp [(hf s hs).deriv]

/-- Along a `C³` Frenet-regular curve on `(a, b)` with `⟨N_α(t), d⟩ = c₀`, `⟨c(t), d⟩ = 0`. -/
theorem inner_adaptedCentral_eq_zero_on_Ioo {α : ℝ → ℝ³} {a b c₀ : ℝ} {d : ℝ³}
    (hα : ContDiffOn ℝ 3 α (Ioo a b)) (hreg : ∀ t ∈ Ioo a b, deriv α t ≠ 0)
    (hacc : ∀ t ∈ Ioo a b, InnerProductGeometry.curveNormalAccel α t ≠ 0)
    (hconst : ∀ t ∈ Ioo a b, ⟪InnerProductGeometry.principalNormal α t, d⟫ = c₀) :
    ∀ t ∈ Ioo a b, ⟪adaptedCentral α t, d⟫ = 0 := by
  intro t ht
  have hαt : ContDiffAt ℝ 3 α t := hα.contDiffAt (isOpen_Ioo.mem_nhds ht)
  have hN_deriv : deriv (InnerProductGeometry.principalNormal α) t =
      ‖deriv (InnerProductGeometry.principalNormal α) t‖ • adaptedCentral α t := by
    rw [← funext (adaptedNormal_def α)]; exact deriv_adaptedNormal hαt (hreg t ht) (hacc t ht)
  have hNt : HasDerivAt (InnerProductGeometry.principalNormal α)
      (‖deriv (InnerProductGeometry.principalNormal α) t‖ • adaptedCentral α t) t :=
    hN_deriv ▸ (InnerProductGeometry.hasDerivAt_principalNormal hαt (hreg t ht)
      (hacc t ht)).differentiableAt.hasDerivAt
  have hin : HasDerivAt (fun s ↦ ⟪InnerProductGeometry.principalNormal α s, d⟫)
      (‖deriv (InnerProductGeometry.principalNormal α) t‖ * ⟪adaptedCentral α t, d⟫) t :=
    (hNt.inner ℝ (hasDerivAt_const t d)).congr_deriv
      (by rw [inner_zero_right, zero_add, real_inner_smul_left])
  have h0 := hin.unique ((hasDerivAt_const t c₀).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hconst))
  exact (mul_eq_zero.mp h0).resolve_left
    (norm_ne_zero_iff.mpr (deriv_principalNormal_ne_zero hαt (hreg t ht) (hacc t ht)))

/-- **Constancy of the unit Darboux angle for slant helices**: if `α` is `C⁴` and Frenet-regular on
`(a, b)` and `⟨N_α(t), d⟩ = c₀` on `(a, b)`, then `⟨adaptedDarboux α t, d⟩` is constant on
`(a, b)`. -/
theorem exists_inner_adaptedDarboux_const_on_Ioo {α : ℝ → ℝ³} {a b c₀ : ℝ} {d : ℝ³}
    (hα : ContDiffOn ℝ 4 α (Ioo a b)) (hreg : ∀ t ∈ Ioo a b, deriv α t ≠ 0)
    (hacc : ∀ t ∈ Ioo a b, InnerProductGeometry.curveNormalAccel α t ≠ 0)
    (hconst : ∀ t ∈ Ioo a b, ⟪InnerProductGeometry.principalNormal α t, d⟫ = c₀) :
    ∃ c₁ : ℝ, ∀ t ∈ Ioo a b, ⟪adaptedDarboux α t, d⟫ = c₁ := by
  rcases lt_or_ge a b with hab | hge
  · have hcd := inner_adaptedCentral_eq_zero_on_Ioo (hα.of_le (by norm_num)) hreg hacc hconst
    have hderiv0 : ∀ s ∈ Ioo a b, HasDerivAt (fun q ↦ ⟪adaptedDarboux α q, d⟫) 0 s := fun s hs ↦ by
      have hαs : ContDiffAt ℝ 4 α s := hα.contDiffAt (isOpen_Ioo.mem_nhds hs)
      obtain ⟨_, _, hw_cd⟩ := contDiffAt_adaptedFrame_of_contDiffAt_four hαs (hreg s hs) (hacc s hs)
      refine ((hw_cd.differentiableAt one_ne_zero).hasDerivAt.inner ℝ
        (hasDerivAt_const s d)).congr_deriv ?_
      rw [deriv_adaptedDarboux hαs (hreg s hs) (hacc s hs), real_inner_smul_left, hcd s hs,
        mul_zero, inner_zero_right, add_zero]
    let t₀ : ℝ := (a + b) / 2
    have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp only [t₀]; linarith, by dsimp only [t₀]; linarith⟩
    exact ⟨⟪adaptedDarboux α t₀, d⟫, fun t ht ↦ eq_of_hasDerivAt_zero_Ioo hderiv0 ht ht₀⟩
  · exact ⟨0, fun t ht ↦ False.elim (not_lt_of_ge hge (ht.1.trans ht.2))⟩

/-- If `α` is a `C⁴` Frenet-regular slant helix on `(a, b)`, `adaptedNormalSurface α` is a
constant-angle surface on every regular region `Ω ⊆ {p | p 0 ∈ (a, b) ∧ normalCross ≠ 0}`. -/
theorem isConstantAngleSurfaceOn_adaptedNormalSurface {α : ℝ → ℝ³} {a b : ℝ} {Ω : Set ℝ²}
    (hα : ContDiffOn ℝ 4 α (Ioo a b)) (hreg : ∀ t ∈ Ioo a b, deriv α t ≠ 0)
    (hacc : ∀ t ∈ Ioo a b, InnerProductGeometry.curveNormalAccel α t ≠ 0)
    (hslant : IsSlantHelixOn α (Ioo a b))
    (hΩ : ∀ p ∈ Ω, p 0 ∈ Ioo a b ∧
      ParametricSurface.normalCross (adaptedNormalSurface α) p ≠ 0) :
    IsConstantAngleSurfaceOn (adaptedNormalSurface α) Ω := by
  rcases hslant with ⟨d, hd, c₀, hc₀⟩
  obtain ⟨c₁, hc₁⟩ := exists_inner_adaptedDarboux_const_on_Ioo hα hreg hacc hc₀
  refine ⟨d, hd, |c₁|, fun p hp ↦ ?_⟩
  obtain ⟨hp0, hnc⟩ := hΩ p hp
  rw [(unitNormal_adaptedNormalSurface (hα.contDiffAt (isOpen_Ioo.mem_nhds hp0))
    (hreg (p 0) hp0) (hacc (p 0) hp0) hnc).2 d, hc₁ (p 0) hp0]

/-- If `α` is a `C⁴` Frenet-regular slant helix on `(a, b)`, `adaptedDarbouxSurface α` is a
constant-angle surface on every regular region `Ω ⊆ {p | p 0 ∈ (a, b) ∧ normalCross ≠ 0}`. -/
theorem isConstantAngleSurfaceOn_adaptedDarbouxSurface {α : ℝ → ℝ³} {a b : ℝ} {Ω : Set ℝ²}
    (hα : ContDiffOn ℝ 4 α (Ioo a b)) (hreg : ∀ t ∈ Ioo a b, deriv α t ≠ 0)
    (hacc : ∀ t ∈ Ioo a b, InnerProductGeometry.curveNormalAccel α t ≠ 0)
    (hslant : IsSlantHelixOn α (Ioo a b))
    (hΩ : ∀ p ∈ Ω, p 0 ∈ Ioo a b ∧
      ParametricSurface.normalCross (adaptedDarbouxSurface α) p ≠ 0) :
    IsConstantAngleSurfaceOn (adaptedDarbouxSurface α) Ω := by
  rcases hslant with ⟨d, hd, c₀, hc₀⟩
  refine ⟨d, hd, |c₀|, fun p hp ↦ ?_⟩
  obtain ⟨hp0, hnc⟩ := hΩ p hp
  rw [(unitNormal_adaptedDarbouxSurface (hα.contDiffAt (isOpen_Ioo.mem_nhds hp0))
    (hreg (p 0) hp0) (hacc (p 0) hp0) hnc).2 d, adaptedNormal_def, hc₀ (p 0) hp0]

end SlantHelicesAndConstantAngleSurfaces

/-! ### 4. Circular helix `K(t) = (r cos t, r sin t, c t)` and unit-speed slant-helix witness -/

section CircularHelixSurfaces

private lemma inner_toLp_vec3 (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪(toLp 2 ![a₀, a₁, a₂] : ℝ³), toLp 2 ![b₀, b₁, b₂]⟫ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, ofLp_toLp, ofLp_toLp,
    Matrix.vec3_dotProduct]; dsimp only [Matrix.cons_val]

private lemma norm_sq_toLp_vec3 (a₀ a₁ a₂ : ℝ) :
    ‖(toLp 2 ![a₀, a₁, a₂] : ℝ³)‖ ^ 2 = a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_vec3]; ring

private lemma hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ t : ℝ}
    (h₀ : HasDerivAt f₀ a₀ t) (h₁ : HasDerivAt f₁ a₁ t) (h₂ : HasDerivAt f₂ a₂ t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s] : ℝ³)) (toLp 2 ![a₀, a₁, a₂]) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]; intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![a₀, a₁, a₂] : ℝ³) =
      ContinuousLinearMap.toSpanSingleton ℝ ((![a₀, a₁, a₂] : Fin 3 → ℝ) i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i <;> assumption

/-- The circular helix `K(t) = (r cos t, r sin t, c t)` in `ℝ³`. -/
noncomputable def helixCurve (r c t : ℝ) : ℝ³ :=
  toLp 2 ![r * Real.cos t, r * Real.sin t, c * t]

theorem helixCurve_def (r c t : ℝ) :
    helixCurve r c t = toLp 2 ![r * Real.cos t, r * Real.sin t, c * t] := by rfl

/-- Agreement of `helixCurve` with `InnerProductGeometry.circularHelix`. -/
theorem helixCurve_eq_circularHelix (r c t : ℝ) :
    helixCurve r c t = InnerProductGeometry.circularHelix r c t := by
  rw [helixCurve_def, InnerProductGeometry.circularHelix_def]

/-- The unit tangent vector `(√(r² + c²))⁻¹ • (-r sin t, r cos t, c)` of `helixCurve r c`. -/
noncomputable def helixUnitTangent (r c t : ℝ) : ℝ³ :=
  (Real.sqrt (r ^ 2 + c ^ 2))⁻¹ • toLp 2 ![-r * Real.sin t, r * Real.cos t, c]

theorem helixUnitTangent_def (r c t : ℝ) :
    helixUnitTangent r c t =
      (Real.sqrt (r ^ 2 + c ^ 2))⁻¹ • toLp 2 ![-r * Real.sin t, r * Real.cos t, c] := by rfl

/-- The inward radial unit vector `n_K(t) = (-cos t, -sin t, 0)` along `helixCurve r c`. -/
noncomputable def helixNormalVec (t : ℝ) : ℝ³ :=
  toLp 2 ![-Real.cos t, -Real.sin t, 0]

theorem helixNormalVec_def (t : ℝ) :
    helixNormalVec t = toLp 2 ![-Real.cos t, -Real.sin t, 0] := by rfl

/-- Smoothness (`C^n` for all `n`) of `helixCurve r c`. -/
theorem contDiff_helixCurve (r c : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (helixCurve r c) := by
  rw [funext (helixCurve_eq_circularHelix r c)]
  exact InnerProductGeometry.contDiff_circularHelix r c

/-- Smoothness (`C^n` for all `n`) of `helixNormalVec`. -/
theorem contDiff_helixNormalVec {n : WithTop ℕ∞} : ContDiff ℝ n helixNormalVec := by
  rw [funext helixNormalVec_def]; refine contDiff_euclidean.mpr fun i ↦ ?_
  fin_cases i
  · exact Real.contDiff_cos.neg
  · exact Real.contDiff_sin.neg
  · exact contDiff_const

/-- Velocity `K'(t) = (-r sin t, r cos t, c)` of `helixCurve r c`. -/
theorem deriv_helixCurve (r c t : ℝ) :
    deriv (helixCurve r c) t = toLp 2 ![-r * Real.sin t, r * Real.cos t, c] := by
  rw [funext (helixCurve_def r c)]
  exact (hasDerivAt_vec3 (((Real.hasDerivAt_cos t).const_mul r).congr_deriv (by ring))
    (((Real.hasDerivAt_sin t).const_mul r).congr_deriv (by ring))
    (((hasDerivAt_id' t).const_mul c).congr_deriv (by ring))).deriv

/-- Constant speed `‖K'(t)‖ = √(r² + c²)` of `helixCurve r c`. -/
@[simp]
theorem norm_deriv_helixCurve (r c t : ℝ) :
    ‖deriv (helixCurve r c) t‖ = Real.sqrt (r ^ 2 + c ^ 2) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt (by positivity), deriv_helixCurve, norm_sq_toLp_vec3]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq t

/-- Acceleration `K''(t) = r • helixNormalVec t` of `helixCurve r c`. -/
theorem deriv_deriv_helixCurve (r c t : ℝ) :
    deriv (deriv (helixCurve r c)) t = r • helixNormalVec t := by
  rw [funext (deriv_helixCurve r c)]
  have hd : HasDerivAt (fun s ↦ (toLp 2 ![-r * Real.sin s, r * Real.cos s, c] : ℝ³))
      (toLp 2 ![-r * Real.cos t, -r * Real.sin t, 0]) t :=
    hasDerivAt_vec3 ((Real.hasDerivAt_sin t).const_mul (-r))
      (((Real.hasDerivAt_cos t).const_mul r).congr_deriv (by ring)) (hasDerivAt_const t c)
  rw [hd.deriv, helixNormalVec_def]; ext i; fin_cases i <;>
  · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, PiLp.smul_apply,
      ofLp_toLp, Matrix.cons_val]; ring

/-- Derivative `n'_K(t) = (sin t, -cos t, 0)` of `helixNormalVec`. -/
theorem deriv_helixNormalVec (t : ℝ) :
    deriv helixNormalVec t = toLp 2 ![Real.sin t, -Real.cos t, 0] := by
  rw [funext helixNormalVec_def]
  exact (hasDerivAt_vec3 ((Real.hasDerivAt_cos t).neg.congr_deriv (neg_neg _))
    (Real.hasDerivAt_sin t).neg (hasDerivAt_const t (0 : ℝ))).deriv

/-- Normal acceleration `curveNormalAccel (helixCurve r c) t = r • helixNormalVec t`. -/
theorem curveNormalAccel_helixCurve (r c t : ℝ) :
    InnerProductGeometry.curveNormalAccel (helixCurve r c) t = r • helixNormalVec t := by
  rw [InnerProductGeometry.curveNormalAccel_def, deriv_deriv_helixCurve, deriv_helixCurve,
    helixNormalVec_def, real_inner_smul_left, inner_toLp_vec3]
  have h0 : -Real.cos t * (-r * Real.sin t) + -Real.sin t * (r * Real.cos t) + 0 * c = 0 := by ring
  rw [h0, mul_zero, zero_smul, smul_zero, sub_zero]

/-- Agreement of `curveTangent (helixCurve r c)` with `helixUnitTangent r c`. -/
@[simp, grind =]
theorem curveTangent_helixCurve (r c t : ℝ) :
    InnerProductGeometry.curveTangent (helixCurve r c) t = helixUnitTangent r c t := by
  rw [InnerProductGeometry.curveTangent_def, norm_deriv_helixCurve, deriv_helixCurve,
    helixUnitTangent_def]

/-- Whenever `r² + c² ≠ 0`, `helixUnitTangent r c t` has Euclidean norm `1`. -/
theorem norm_helixUnitTangent {r c : ℝ} (hrc : r ^ 2 + c ^ 2 ≠ 0) (t : ℝ) :
    ‖helixUnitTangent r c t‖ = 1 := by
  have hreg : deriv (helixCurve r c) t ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_deriv_helixCurve]
    exact (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hrc.symm)).ne'
  rw [← curveTangent_helixCurve]; exact InnerProductGeometry.norm_curveTangent hreg

/-- `helixNormalVec t` has Euclidean norm `1` for every `t ∈ ℝ`. -/
@[simp, grind =]
theorem norm_helixNormalVec (t : ℝ) : ‖helixNormalVec t‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, helixNormalVec_def, norm_sq_toLp_vec3]; linear_combination Real.sin_sq_add_cos_sq t

/-- Orthogonality `⟨helixUnitTangent r c t, helixNormalVec t⟩ = 0` for all `r, c, t ∈ ℝ`. -/
@[simp, grind =]
theorem inner_helixUnitTangent_helixNormalVec (r c t : ℝ) :
    ⟪helixUnitTangent r c t, helixNormalVec t⟫ = 0 := by
  rw [helixUnitTangent_def, helixNormalVec_def, real_inner_smul_left, inner_toLp_vec3]; ring

/-- When `0 < r`, the Frenet principal normal of `helixCurve r c` equals `helixNormalVec t`. -/
theorem principalNormal_helixCurve_of_pos {r : ℝ} (hr : 0 < r) (c t : ℝ) :
    InnerProductGeometry.principalNormal (helixCurve r c) t = helixNormalVec t := by
  rw [InnerProductGeometry.principalNormal_def, curveNormalAccel_helixCurve, norm_smul,
    norm_helixNormalVec, mul_one, Real.norm_eq_abs, abs_of_pos hr, smul_smul,
    inv_mul_cancel₀ hr.ne', one_smul]

/-- When `r < 0`, the Frenet principal normal of `helixCurve r c` equals `-helixNormalVec t`. -/
theorem principalNormal_helixCurve_of_neg {r : ℝ} (hr : r < 0) (c t : ℝ) :
    InnerProductGeometry.principalNormal (helixCurve r c) t = -helixNormalVec t := by
  rw [InnerProductGeometry.principalNormal_def, curveNormalAccel_helixCurve, norm_smul,
    norm_helixNormalVec, mul_one, Real.norm_eq_abs, abs_of_neg hr, smul_smul]
  have h1 : (-r)⁻¹ * r = -1 := by field_simp [hr.ne]
  rw [h1, neg_one_smul]

/-- The tangent ruled surface `Φ₁(t, u) = K(t) + u • t_K(t)` of `helixCurve r c`. -/
noncomputable def helixTangentSurface (r c : ℝ) : ℝ² → ℝ³ :=
  ruledSurfaceParam (helixCurve r c) (helixUnitTangent r c)

theorem helixTangentSurface_def (r c : ℝ) :
    helixTangentSurface r c = ruledSurfaceParam (helixCurve r c) (helixUnitTangent r c) := by rfl

/-- The normal ruled surface `Φ₂(t, v) = K(t) + v • n_K(t)` (right helicoid) of `helixCurve r c`. -/
noncomputable def helixNormalSurface (r c : ℝ) : ℝ² → ℝ³ :=
  ruledSurfaceParam (helixCurve r c) helixNormalVec

theorem helixNormalSurface_def (r c : ℝ) :
    helixNormalSurface r c = ruledSurfaceParam (helixCurve r c) helixNormalVec := by rfl

/-- Exact coordinate formula for `helixTangentSurface r c` at `(t, u)`. -/
theorem helixTangentSurface_toLp (r c t u : ℝ) :
    helixTangentSurface r c (toLp 2 ![t, u]) =
      toLp 2 ![r * Real.cos t - u * r * Real.sin t / Real.sqrt (r ^ 2 + c ^ 2),
        r * Real.sin t + u * r * Real.cos t / Real.sqrt (r ^ 2 + c ^ 2),
        c * t + u * c / Real.sqrt (r ^ 2 + c ^ 2)] := by
  rw [helixTangentSurface_def, ruledSurfaceParam_toLp, helixCurve_def, helixUnitTangent_def]
  ext i; fin_cases i <;>
  · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, PiLp.add_apply,
      PiLp.smul_apply, ofLp_toLp, Matrix.cons_val]; ring

/-- Exact coordinate formula `((r - v) cos t, (r - v) sin t, c t)` for `helixNormalSurface r c`. -/
theorem helixNormalSurface_toLp (r c t v : ℝ) :
    helixNormalSurface r c (toLp 2 ![t, v]) =
      toLp 2 ![(r - v) * Real.cos t, (r - v) * Real.sin t, c * t] := by
  rw [helixNormalSurface_def, ruledSurfaceParam_toLp, helixCurve_def, helixNormalVec_def]
  ext i; fin_cases i <;>
  · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, PiLp.add_apply,
      PiLp.smul_apply, ofLp_toLp, Matrix.cons_val]; ring

/-- **Developability of `Φ₁`**: `⟨K'(t), t_K(t) × t'_K(t)⟩ = 0` for all `r, c, t ∈ ℝ`. -/
@[simp]
theorem tripleProd_helixTangentSurface_eq_zero (r c t : ℝ) :
    (deriv (helixCurve r c) t).tripleProd (helixUnitTangent r c t)
      (deriv (helixUnitTangent r c) t) = 0 := by
  have htK : helixUnitTangent r c t = (Real.sqrt (r ^ 2 + c ^ 2))⁻¹ • deriv (helixCurve r c) t :=
    by rw [helixUnitTangent_def, deriv_helixCurve]
  rw [htK, EuclideanSpace.tripleProd_cyclic, EuclideanSpace.tripleProd_cyclic,
    EuclideanSpace.tripleProd_def, EuclideanSpace.cross_smul_right, real_inner_smul_right,
    EuclideanSpace.cross_self, inner_zero_right, mul_zero]

/-- **Non-developability determinant of `Φ₂`**: `⟨K'(t), n_K(t) × n'_K(t)⟩ = c` for all
`r, c, t ∈ ℝ` (in particular nonzero for every `c ≠ 0`, including `r = 1, c = 1`). -/
@[simp]
theorem tripleProd_helixNormalSurface_eq (r c t : ℝ) :
    (deriv (helixCurve r c) t).tripleProd (helixNormalVec t) (deriv helixNormalVec t) = c := by
  have hcross : (helixNormalVec t).cross (deriv helixNormalVec t) = toLp 2 ![0, 0, 1] := by
    rw [helixNormalVec_def, deriv_helixNormalVec]; ext i; fin_cases i
    · dsimp only [Fin.zero_eta, Fin.isValue, EuclideanSpace.ofLp_cross, ofLp_toLp, cross_apply,
        Matrix.cons_val]; ring
    · dsimp only [Fin.mk_one, Fin.isValue, EuclideanSpace.ofLp_cross, ofLp_toLp, cross_apply,
        Matrix.cons_val]; ring
    · dsimp only [Fin.reduceFinMk, Fin.isValue, EuclideanSpace.ofLp_cross, ofLp_toLp, cross_apply,
        Matrix.cons_val]; linear_combination Real.sin_sq_add_cos_sq t
  rw [EuclideanSpace.tripleProd_def, hcross, deriv_helixCurve, inner_toLp_vec3]; ring

/-- Exact Gaussian curvature `-c² / ((r - v)² + c²)² < 0` of `helixNormalSurface r c` for
`c ≠ 0`. -/
theorem gaussCurvature_helixNormalSurface_neg {r c : ℝ} (hc : c ≠ 0) (t v : ℝ) :
    ParametricSurface.gaussCurvature (helixNormalSurface r c) (toLp 2 ![t, v]) =
        -c ^ 2 / ((r - v) ^ 2 + c ^ 2) ^ 2 ∧
      ParametricSurface.gaussCurvature (helixNormalSurface r c) (toLp 2 ![t, v]) < 0 := by
  have hnc_eq : ParametricSurface.normalCross (helixNormalSurface r c) (toLp 2 ![t, v]) =
      toLp 2 ![c * Real.sin t, -c * Real.cos t, r - v] := by
    rw [helixNormalSurface_def, normalCross_ruledSurfaceParam
      ((contDiff_helixCurve r c (n := 1)).contDiffAt.differentiableAt one_ne_zero)
      ((contDiff_helixNormalVec (n := 1)).contDiffAt.differentiableAt one_ne_zero)]
    change (deriv (helixCurve r c) t + v • deriv helixNormalVec t).cross (helixNormalVec t) = _
    rw [deriv_helixCurve, deriv_helixNormalVec, helixNormalVec_def]; ext i; fin_cases i
    · dsimp only [Fin.zero_eta, Fin.isValue, EuclideanSpace.ofLp_cross, PiLp.add_apply,
        PiLp.smul_apply, ofLp_toLp, cross_apply, Matrix.cons_val]; ring
    · dsimp only [Fin.mk_one, Fin.isValue, EuclideanSpace.ofLp_cross, PiLp.add_apply,
        PiLp.smul_apply, ofLp_toLp, cross_apply, Matrix.cons_val]; ring
    · dsimp only [Fin.reduceFinMk, Fin.isValue, EuclideanSpace.ofLp_cross, PiLp.add_apply,
        PiLp.smul_apply, ofLp_toLp, cross_apply, Matrix.cons_val]
      linear_combination (r - v) * Real.sin_sq_add_cos_sq t
  have hnsq : ‖ParametricSurface.normalCross (helixNormalSurface r c) (toLp 2 ![t, v])‖ ^ 2 =
      (r - v) ^ 2 + c ^ 2 := by
    rw [hnc_eq, norm_sq_toLp_vec3]; linear_combination c ^ 2 * Real.sin_sq_add_cos_sq t
  have hpos : 0 < (r - v) ^ 2 + c ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hc)
  have hnc0 : ParametricSurface.normalCross (helixNormalSurface r c) (toLp 2 ![t, v]) ≠ 0 :=
    fun h0 ↦ by rw [h0, norm_zero, zero_pow two_ne_zero] at hnsq; linarith
  have hK := gaussCurvature_ruledSurfaceParam (p := toLp 2 ![t, v])
    (contDiff_helixCurve r c).contDiffAt contDiff_helixNormalVec.contDiffAt hnc0
  have hp4 : ‖ParametricSurface.normalCross (helixNormalSurface r c) (toLp 2 ![t, v])‖ ^ 4 =
      ((r - v) ^ 2 + c ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hnsq]
  have hK_eq : ParametricSurface.gaussCurvature (helixNormalSurface r c) (toLp 2 ![t, v]) =
      -c ^ 2 / ((r - v) ^ 2 + c ^ 2) ^ 2 := by
    rw [helixNormalSurface_def, hK, ← helixNormalSurface_def, hp4]
    change -((deriv (helixCurve r c) t).tripleProd (helixNormalVec t)
      (deriv helixNormalVec t)) ^ 2 / ((r - v) ^ 2 + c ^ 2) ^ 2 = _
    rw [tripleProd_helixNormalSurface_eq]
  refine ⟨hK_eq, ?_⟩; rw [hK_eq, neg_div]
  exact neg_lt_zero.mpr (div_pos (sq_pos_of_ne_zero hc) (pow_pos hpos 2))

/-- Exact Study moment cross product `K(t) × t_K(t)`. -/
theorem cross_helixCurve_helixUnitTangent (r c t : ℝ) :
    (helixCurve r c t).cross (helixUnitTangent r c t) =
      (Real.sqrt (r ^ 2 + c ^ 2))⁻¹ •
        toLp 2 ![c * r * (Real.sin t - t * Real.cos t),
          -c * r * (Real.cos t + t * Real.sin t), r ^ 2] := by
  rw [helixCurve_def, helixUnitTangent_def, EuclideanSpace.cross_smul_right]
  congr 1; ext i; fin_cases i
  · dsimp only [Fin.zero_eta, Fin.isValue, EuclideanSpace.ofLp_cross, ofLp_toLp, cross_apply,
      Matrix.cons_val]; ring
  · dsimp only [Fin.mk_one, Fin.isValue, EuclideanSpace.ofLp_cross, ofLp_toLp, cross_apply,
      Matrix.cons_val]; ring
  · dsimp only [Fin.reduceFinMk, Fin.isValue, EuclideanSpace.ofLp_cross, ofLp_toLp, cross_apply,
      Matrix.cons_val]; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq t

/-- Exact Study moment cross product `K(t) × n_K(t) = (c t) • (sin t, -cos t, 0)`. -/
theorem cross_helixCurve_helixNormalVec (r c t : ℝ) :
    (helixCurve r c t).cross (helixNormalVec t) =
      (c * t) • toLp 2 ![Real.sin t, -Real.cos t, 0] := by
  rw [helixCurve_def, helixNormalVec_def]; ext i; fin_cases i <;>
  · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, EuclideanSpace.ofLp_cross,
      PiLp.smul_apply, ofLp_toLp, cross_apply, Matrix.cons_val]; ring

/-- Concrete `C^∞` unit-speed circular helix `α_wit(t) = ((√2)⁻¹ cos t, (√2)⁻¹ sin t, (√2)⁻¹ t)`. -/
noncomputable def unitSpeedCircularHelix (t : ℝ) : ℝ³ :=
  helixCurve (Real.sqrt 2)⁻¹ (Real.sqrt 2)⁻¹ t

theorem unitSpeedCircularHelix_def (t : ℝ) :
    unitSpeedCircularHelix t = helixCurve (Real.sqrt 2)⁻¹ (Real.sqrt 2)⁻¹ t := by rfl

/-- Joint non-vacuity witness on `(0, 1)` for the Frenet and adapted slant-helix theories. -/
theorem unitSpeedCircularHelix_slantHelix_witness :
    ContDiff ℝ (⊤ : ℕ∞) unitSpeedCircularHelix ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        ‖deriv unitSpeedCircularHelix t‖ = 1 ∧
          deriv unitSpeedCircularHelix t ≠ 0 ∧
          InnerProductGeometry.curveNormalAccel unitSpeedCircularHelix t ≠ 0 ∧
          InnerProductGeometry.frenetCurvature unitSpeedCircularHelix t +
            InnerProductGeometry.frenetTorsion unitSpeedCircularHelix t ≠ 0) ∧
      IsSlantHelixOn unitSpeedCircularHelix (Ioo 0 1) := by
  have hsq : ((Real.sqrt 2)⁻¹) ^ 2 + ((Real.sqrt 2)⁻¹) ^ 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hr_pos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr two_pos)
  refine ⟨contDiff_helixCurve _ _, fun t _ ↦ ?_, ?_⟩
  · have hunit : ‖deriv unitSpeedCircularHelix t‖ = 1 := by
      rw [funext unitSpeedCircularHelix_def, norm_deriv_helixCurve, hsq, Real.sqrt_one]
    have hreg : deriv unitSpeedCircularHelix t ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [hunit]; exact one_ne_zero)
    have hacc : InnerProductGeometry.curveNormalAccel unitSpeedCircularHelix t ≠ 0 := by
      rw [funext unitSpeedCircularHelix_def, curveNormalAccel_helixCurve, smul_ne_zero_iff]
      exact ⟨hr_pos.ne', norm_ne_zero_iff.mp (by rw [norm_helixNormalVec]; exact one_ne_zero)⟩
    have hκτ : InnerProductGeometry.frenetCurvature unitSpeedCircularHelix t +
        InnerProductGeometry.frenetTorsion unitSpeedCircularHelix t ≠ 0 := by
      rw [funext unitSpeedCircularHelix_def, funext (helixCurve_eq_circularHelix _ _),
        InnerProductGeometry.frenetCurvature_circularHelix hr_pos,
        InnerProductGeometry.frenetTorsion_circularHelix hr_pos, hsq]; linarith
    exact ⟨hunit, hreg, hacc, hκτ⟩
  · refine ⟨toLp 2 ![0, 0, 1], ?_, 0, fun t _ ↦ ?_⟩
    · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [one_pow, norm_sq_toLp_vec3]; norm_num
    · rw [funext unitSpeedCircularHelix_def, principalNormal_helixCurve_of_pos hr_pos,
        helixNormalVec_def, inner_toLp_vec3]; ring

end CircularHelixSurfaces

end Papers.arxiv_2412_01727
