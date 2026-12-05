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

public import Papers.arxiv_2412_01727.DualHyperDualFoundations
public import Papers.arxiv_2412_01727.AdaptedFrames

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Unit Tangent Sphere Bundle Curves and Perpendicular Ruled Surface Pairs

Section 5 of K. Derkaoui, F. Hathout, M. Bekar, and Y. Yayli, *Ruled surfaces and hyper-dual
tangent sphere bundle* (`arXiv:2412.01727v1`), formalized under standard Lean axioms:

1. **Curves on `U𝕊²_{𝔻₂}` and perpendicular ruled surface pairs**: shift functions `prop4ShiftF`
   and `prop4ShiftG`, shifted Plücker base points `prop4BasePoint1` and `prop4BasePoint2`, the
   pointwise coincidence `prop4BasePoint1_eq_prop4BasePoint2` on `unitHyperDualUnitSphereSet`,
   unique intersection of the two associated E. Study lines in `ℝ³`
   (`existsUnique_mem_studyLines`, `inter_studyLines_eq_singleton_prop4BasePoint1`), and the
   curve-to-ruled-pair construction `prop4_unitSphere_curve_ruled_pair`.
2. **Frenet frame ruled-surface pair**: `frenetHyperDualCurve` on `U𝕊²_{𝔻₂}`, recovery of
   `frenetBaseCurve = B_α - T_α`, `frenetTangentSurface`, and `frenetBinormalSurface`,
   perpendicular unit rulings, developability (`IsDevelopableRealAt` and vanishing Gaussian
   curvature at regular `C²` surface points), mutual normal-ruling duality
   (`AreMutualNormalRulingSurfacesAt`), and instantiation on `unitSpeedCircularHelix`.
3. **Adapted `{n, c, w}` Darboux frame and slant helices**: `adaptedHyperDualCurve` on
   `U𝕊²_{𝔻₂}`, recovery of `adaptedBaseCurve = w - n`, `adaptedNormalSurface`, and
   `adaptedDarbouxSurface`, developability, mutual normal-ruling duality, constant-angle surface
   theorems (`IsConstantAngleSurfaceOn`) for slant helices (`IsSlantHelixOn`), and instantiation
   on `unitSpeedCircularHelix` over a nonempty open regular domain.
4. **Inverse construction and round-trip bijection**: Plücker lifting `prop5DualVec`, hyper-dual
   curve pair `prop5Curve1` and `prop5Curve2`, distinctness when rulings differ, E. Study line
   incidence of `K(t)`, pure-real dual inner product `dualInner_prop5DualVec`, and mutual inverse
   equivalence (`unitSphereCurveEquivPerpRuledPair`) between curves on `U𝕊²_{𝔻₂}` and common-base
   perpendicular unit-ruling surface pairs.
5. **Circular helix ruled pair and verification notes**: `helixDualTangent`, `helixDualNormal`,
   `helixHyperDualCurve1`, `helixHyperDualCurve2`, exact closed-form dual moments, developability
   of `helixTangentSurface`, non-developability of the right helicoid `helixNormalSurface` for all
   `c ≠ 0`, and non-membership of the printed dual tangent expression in `unitDualSphereSet`.

## Main declarations

- `Papers.arxiv_2412_01727.{prop4ShiftF,prop4ShiftG,prop4BasePoint1,prop4BasePoint2,
  prop4BasePoint1_eq_prop4BasePoint2,existsUnique_mem_studyLines,
  inter_studyLines_eq_singleton_prop4BasePoint1,prop4BaseCurve1,prop4BaseCurve2,prop4Surface1,
  prop4Surface2,prop4_unitSphere_curve_ruled_pair}`
- `Papers.arxiv_2412_01727.{frenetHyperDualCurve,example1_frenet_unitSphere_ruled_pair,
  gaussCurvature_frenetSurfaces_eq_zero,example1_unitSpeedCircularHelix_witness}`
- `Papers.arxiv_2412_01727.{adaptedHyperDualCurve,example2_adapted_unitSphere_ruled_pair,
  example2_unitSpeedCircularHelix_witness}`
- `Papers.arxiv_2412_01727.{prop5DualVec,prop5Curve1,prop5Curve2,dualInner_prop5DualVec,
  prop5_common_base_ruled_pair_to_hyperDual_curves,prop5_perp_unit_ruled_pair_roundTrip,
  prop5Curve1_prop4BaseCurve1_eq_self,unitSphereCurveEquivPerpRuledPair}`
- `Papers.arxiv_2412_01727.{helixDualTangent,helixDualNormal,helixHyperDualCurve1,
  helixHyperDualCurve2,helixDualTangent_eq,helixDualNormal_eq,example3_circular_helix_ruled_pair,
  example3_circular_helix_one_one,erratum_example_3_helicoid_not_developable,
  printedHelixDualTangent,erratum_example_3_printed_dual_tangent_not_unit}`

## Source correspondence (`arXiv:2412.01727v1`)

- Section 5, Proposition 13: `prop4ShiftF`, `prop4ShiftG`, `prop4BasePoint1`, `prop4BasePoint2`,
  `prop4BasePoint1_eq_prop4BasePoint2`, `existsUnique_mem_studyLines`, `prop4BaseCurve1`,
  `prop4BaseCurve2`, `prop4Surface1`, `prop4Surface2`, `prop4_unitSphere_curve_ruled_pair`.
- Section 5, Example 14: `frenetHyperDualCurve`,
  `frenetHyperDualCurve_mem_unitHyperDualUnitSphereSet`, `prop4BaseCurve1_frenetHyperDualCurve`,
  `prop4Surfaces_frenetHyperDualCurve`, `example1_frenet_unitSphere_ruled_pair`,
  `gaussCurvature_frenetSurfaces_eq_zero`, `example1_unitSpeedCircularHelix_witness`.
- Section 5, Example 15: `adaptedHyperDualCurve`,
  `adaptedHyperDualCurve_mem_unitHyperDualUnitSphereSet`, `prop4BaseCurve1_adaptedHyperDualCurve`,
  `prop4Surfaces_adaptedHyperDualCurve`, `example2_adapted_unitSphere_ruled_pair`,
  `example2_unitSpeedCircularHelix_witness`.
- Section 5, Proposition 16: `prop5DualVec`, `prop5Curve1`, `prop5Curve2`,
  `prop5Curve1_ne_prop5Curve2`, `baseCurve_mem_studyLine_prop5DualVec`, `dualInner_prop5DualVec`,
  `prop5_common_base_ruled_pair_to_hyperDual_curves`, `prop5_perp_unit_ruled_pair_roundTrip`,
  `prop5Curve1_prop4BaseCurve1_eq_self`, `unitSphereCurveEquivPerpRuledPair`.
- Section 5, Example 17 & Figure 1: `helixDualTangent`, `helixDualNormal`,
  `helixHyperDualCurve1`, `helixHyperDualCurve2`, `helixDualTangent_eq`, `helixDualNormal_eq`,
  `isDevelopableReal_helixTangentSurface`, `example3_circular_helix_ruled_pair`,
  `example3_circular_helix_one_one`.

## Formalization notes

- **Section 5, Example 17 (`arXiv:2412.01727v1`)**: Both `Φ₁(t, u)` and
  `Φ₂(t, v) = ((r - v) cos t, (r - v) sin t, c t)` are described as developable surfaces for
  nonzero `r` and `c`. While `Φ₁` is developable (`isDevelopableReal_helixTangentSurface`), `Φ₂`
  is a right helicoid whose developability determinant equals `c` and whose Gaussian curvature is
  strictly negative everywhere for `c ≠ 0` (`erratum_example_3_helicoid_not_developable`,
  `erratum_example_3_helicoid_one_one_counterexample`).
- **Section 5, Example 17 (`arXiv:2412.01727v1`)**: The printed formula for
  `𝔸 = t_K + ε (K × t_K)` carries the prefactor `1 / (r² + c²)` rather than `1 / √(r² + c²)` and
  has `+c r (cos t + t sin t)` in place of `-c r (cos t + t sin t)` in the second dual coordinate.
  `helixDualTangent_eq` establishes the exact coordinate expression, while
  `erratum_example_3_printed_dual_tangent_not_unit` shows that for all `r ≠ 0` and `c ≠ 0` the
  printed vector at `t = 0` fails orthogonality `⟪a, a*⟫ = 0` (and at `r = c = 1` also fails
  `‖a‖ = 1`) and hence does not lie in `unitDualSphereSet`.
-/

public section

open DualNumber Function Matrix Set TrivSqZeroExt WithLp
open scoped ContDiff Matrix RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2412_01727

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Curves on `U𝕊²_{𝔻₂}`, common base curves, and E. Study line intersections -/

section Proposition4

/-- First striction-shift scalar `f(A₂) = ⟪a₂ × a₃, a₀⟫` aligning the first Study line base point
`a₀ × a₁` with the intersection of the two perpendicular Study lines of `A₂ ∈ U𝕊²_{𝔻₂}`. -/
def prop4ShiftF (A₂ : HyperDualVec) : ℝ := ⟪(hdVec2 A₂).cross (hdVec3 A₂), hdVec0 A₂⟫
/-- Definitional unfolding of `prop4ShiftF`. -/
theorem prop4ShiftF_def (A₂ : HyperDualVec) :
    prop4ShiftF A₂ = ⟪(hdVec2 A₂).cross (hdVec3 A₂), hdVec0 A₂⟫ := by rfl

/-- Scalar-triple-product form `prop4ShiftF A₂ = (hdVec0 A₂).tripleProd (hdVec2 A₂) (hdVec3 A₂)`. -/
theorem prop4ShiftF_eq_tripleProd (A₂ : HyperDualVec) :
    prop4ShiftF A₂ = (hdVec0 A₂).tripleProd (hdVec2 A₂) (hdVec3 A₂) := by
  rw [prop4ShiftF_def, real_inner_comm, EuclideanSpace.tripleProd_def]

/-- Second striction-shift scalar `g(A₂) = ⟪a₀ × a₁, a₂⟫` aligning the second Study line base
point `a₂ × a₃` with the intersection of the two perpendicular Study lines of `A₂ ∈ U𝕊²_{𝔻₂}`. -/
def prop4ShiftG (A₂ : HyperDualVec) : ℝ := ⟪(hdVec0 A₂).cross (hdVec1 A₂), hdVec2 A₂⟫
/-- Definitional unfolding of `prop4ShiftG`. -/
theorem prop4ShiftG_def (A₂ : HyperDualVec) :
    prop4ShiftG A₂ = ⟪(hdVec0 A₂).cross (hdVec1 A₂), hdVec2 A₂⟫ := by rfl

/-- Scalar-triple-product form `prop4ShiftG A₂ = (hdVec2 A₂).tripleProd (hdVec0 A₂) (hdVec1 A₂)`. -/
theorem prop4ShiftG_eq_tripleProd (A₂ : HyperDualVec) :
    prop4ShiftG A₂ = (hdVec2 A₂).tripleProd (hdVec0 A₂) (hdVec1 A₂) := by
  rw [prop4ShiftG_def, real_inner_comm, EuclideanSpace.tripleProd_def]

/-- Shifted Plücker base point `k₁(A₂) = a₀ × a₁ + f(A₂) • a₀` on the first Study line of `A₂`. -/
def prop4BasePoint1 (A₂ : HyperDualVec) : ℝ³ :=
  (hdVec0 A₂).cross (hdVec1 A₂) + prop4ShiftF A₂ • hdVec0 A₂
/-- Definitional unfolding of `prop4BasePoint1`. -/
theorem prop4BasePoint1_def (A₂ : HyperDualVec) :
    prop4BasePoint1 A₂ = (hdVec0 A₂).cross (hdVec1 A₂) + prop4ShiftF A₂ • hdVec0 A₂ := by rfl

/-- Shifted Plücker base point `k₂(A₂) = a₂ × a₃ + g(A₂) • a₂` on the second Study line of `A₂`. -/
def prop4BasePoint2 (A₂ : HyperDualVec) : ℝ³ :=
  (hdVec2 A₂).cross (hdVec3 A₂) + prop4ShiftG A₂ • hdVec2 A₂
/-- Definitional unfolding of `prop4BasePoint2`. -/
theorem prop4BasePoint2_def (A₂ : HyperDualVec) :
    prop4BasePoint2 A₂ = (hdVec2 A₂).cross (hdVec3 A₂) + prop4ShiftG A₂ • hdVec2 A₂ := by rfl

/-- First dual-vector component of `A₂ ∈ U𝕊²_{𝔻₂}` lies in `unitDualSphereSet`. -/
theorem hyperDualVecFst_mem_unitDualSphereSet {A₂ : HyperDualVec}
    (hA₂ : A₂ ∈ unitHyperDualUnitSphereSet) : hyperDualVecFst A₂ ∈ unitDualSphereSet := by
  rw [mem_unitDualSphereSet_iff]
  exact (isUnitHyperDualUnitVec_iff_dualPair.mp (mem_unitHyperDualUnitSphereSet_iff.mp hA₂)).1

/-- Second dual-vector component of `A₂ ∈ U𝕊²_{𝔻₂}` lies in `unitDualSphereSet`. -/
theorem hyperDualVecSnd_mem_unitDualSphereSet {A₂ : HyperDualVec}
    (hA₂ : A₂ ∈ unitHyperDualUnitSphereSet) : hyperDualVecSnd A₂ ∈ unitDualSphereSet := by
  rw [mem_unitDualSphereSet_iff]
  exact (isUnitHyperDualUnitVec_iff_dualPair.mp (mem_unitHyperDualUnitSphereSet_iff.mp hA₂)).2.1

/-- **Fundamental base-point coincidence on `U𝕊²_{𝔻₂}`.**
For every hyper-dual vector `A₂ ∈ unitHyperDualUnitSphereSet`, the two shifted Plücker points
`prop4BasePoint1 A₂` and `prop4BasePoint2 A₂` coincide in `ℝ³`. -/
theorem prop4BasePoint1_eq_prop4BasePoint2 {A₂ : HyperDualVec}
    (hA₂ : A₂ ∈ unitHyperDualUnitSphereSet) : prop4BasePoint1 A₂ = prop4BasePoint2 A₂ := by
  obtain ⟨ha₀, ha₂, h01, h02, h23, h03⟩ :=
    isUnitHyperDualUnitVec_iff_four_components.mp (mem_unitHyperDualUnitSphereSet_iff.mp hA₂)
  set a₀ := hdVec0 A₂; set a₁ := hdVec1 A₂; set a₂ := hdVec2 A₂; set a₃ := hdVec3 A₂
  set e₃ := a₀.cross a₂
  have ht : IsRightHandedOrthonormalTriple a₀ a₂ e₃ :=
    isRightHandedOrthonormalTriple_iff.mpr ⟨ha₀, ha₂, h02, rfl⟩
  have ha₀_inner : ⟪a₀, a₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha₀, one_pow]
  have ha₂_inner : ⟪a₂, a₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha₂, one_pow]
  have h20 : ⟪a₂, a₀⟫ = 0 := by rw [real_inner_comm, h02]
  have he₃_a₀ : ⟪e₃, a₀⟫ = 0 := by rw [real_inner_comm, ht.inner_first_third]
  have he₃_a₂ : ⟪e₃, a₂⟫ = 0 := by rw [real_inner_comm, ht.inner_second_third]
  have hin1_0 : ⟪a₀, prop4BasePoint1 A₂⟫ = ⟪a₂.cross a₃, a₀⟫ := by
    rw [prop4BasePoint1_def, prop4ShiftF_def, inner_add_right, real_inner_smul_right,
      EuclideanSpace.inner_self_cross, ha₀_inner, mul_one, zero_add]
  have hin2_0 : ⟪a₀, prop4BasePoint2 A₂⟫ = ⟪a₂.cross a₃, a₀⟫ := by
    rw [prop4BasePoint2_def, inner_add_right, real_inner_smul_right, h02, mul_zero, add_zero,
      real_inner_comm]
  have hin1_2 : ⟪a₂, prop4BasePoint1 A₂⟫ = ⟪a₀.cross a₁, a₂⟫ := by
    rw [prop4BasePoint1_def, inner_add_right, real_inner_smul_right, h20, mul_zero, add_zero,
      real_inner_comm]
  have hin2_2 : ⟪a₂, prop4BasePoint2 A₂⟫ = ⟪a₀.cross a₁, a₂⟫ := by
    rw [prop4BasePoint2_def, prop4ShiftG_def, inner_add_right, real_inner_smul_right,
      EuclideanSpace.inner_self_cross, ha₂_inner, mul_one, zero_add]
  have hin1_3 : ⟪e₃, prop4BasePoint1 A₂⟫ = ⟪a₁, a₂⟫ := by
    rw [prop4BasePoint1_def, inner_add_right, real_inner_smul_right, he₃_a₀, mul_zero, add_zero,
      EuclideanSpace.inner_cross_cross, ha₀_inner, h01, h20, real_inner_comm a₁ a₂]; ring
  have hin2_3 : ⟪e₃, prop4BasePoint2 A₂⟫ = ⟪a₁, a₂⟫ := by
    rw [prop4BasePoint2_def, inner_add_right, real_inner_smul_right, he₃_a₂, mul_zero, add_zero,
      EuclideanSpace.inner_cross_cross, h02, h23, ha₂_inner, h03]; ring
  rw [ht.eq_sum_inner_smul (prop4BasePoint1 A₂), ht.eq_sum_inner_smul (prop4BasePoint2 A₂),
    hin1_0, hin2_0, hin1_2, hin2_2, hin1_3, hin2_3]

/-- `prop4BasePoint1 A₂` lies on both E. Study lines in `ℝ³` associated with the two unit dual
components of `A₂ ∈ unitHyperDualUnitSphereSet`, and their directions are orthogonal. -/
theorem prop4BasePoint1_mem_studyLines {A₂ : HyperDualVec}
    (hA₂ : A₂ ∈ unitHyperDualUnitSphereSet) :
    let L₁ := studyMapEquiv.symm ⟨hyperDualVecFst A₂, hyperDualVecFst_mem_unitDualSphereSet hA₂⟩
    let L₂ := studyMapEquiv.symm ⟨hyperDualVecSnd A₂, hyperDualVecSnd_mem_unitDualSphereSet hA₂⟩
    prop4BasePoint1 A₂ ∈ L₁.carrier ∧ prop4BasePoint1 A₂ ∈ L₂.carrier ∧ ⟪L₁.dir, L₂.dir⟫ = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [studyMapEquiv_symm_carrier]
    exact ⟨prop4ShiftF A₂, by rw [prop4BasePoint1_def, hdVec0_def, hdVec1_def]⟩
  · rw [prop4BasePoint1_eq_prop4BasePoint2 hA₂, studyMapEquiv_symm_carrier]
    exact ⟨prop4ShiftG A₂, by rw [prop4BasePoint2_def, hdVec2_def, hdVec3_def]⟩
  · rw [studyMapEquiv_symm_dir, studyMapEquiv_symm_dir, ← hdVec0_def, ← hdVec2_def]
    exact (isUnitHyperDualUnitVec_iff_four_components.mp
      (mem_unitHyperDualUnitSphereSet_iff.mp hA₂)).2.2.2.1

/-- Characterization of the intersection of the two E. Study lines of `A₂ ∈ U𝕊²_{𝔻₂}`: a point
`q ∈ ℝ³` lies on both lines if and only if `q = prop4BasePoint1 A₂`. -/
theorem mem_studyLines_iff_eq_prop4BasePoint1 {A₂ : HyperDualVec}
    (hA₂ : A₂ ∈ unitHyperDualUnitSphereSet) (q : ℝ³) :
    let L₁ := studyMapEquiv.symm ⟨hyperDualVecFst A₂, hyperDualVecFst_mem_unitDualSphereSet hA₂⟩
    let L₂ := studyMapEquiv.symm ⟨hyperDualVecSnd A₂, hyperDualVecSnd_mem_unitDualSphereSet hA₂⟩
    (q ∈ L₁.carrier ∧ q ∈ L₂.carrier) ↔ q = prop4BasePoint1 A₂ := by
  intro L₁ L₂
  obtain ⟨hp₁, hp₂, horth⟩ := prop4BasePoint1_mem_studyLines hA₂
  have horth' : ⟪L₁.dir, L₂.dir⟫ = 0 := horth
  refine ⟨fun ⟨hq₁, hq₂⟩ ↦ ?_, fun hq ↦ hq ▸ ⟨hp₁, hp₂⟩⟩
  rw [L₁.carrier_eq_of_mem hp₁] at hq₁
  rw [L₂.carrier_eq_of_mem hp₂] at hq₂
  obtain ⟨u, rfl⟩ := hq₁
  obtain ⟨v, hv⟩ := hq₂
  have hin := congrArg (fun x : ℝ³ ↦ ⟪L₁.dir, x⟫) (add_left_cancel hv)
  simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, L₁.norm_dir, horth', one_pow,
    mul_one, mul_zero] at hin
  rw [hin, zero_smul, add_zero]

/-- **Unique E. Study line intersection theorem.**
For every `A₂ ∈ unitHyperDualUnitSphereSet`, `prop4BasePoint1 A₂` is the unique point in `ℝ³`
lying on both E. Study lines `(studyMapEquiv.symm ⟨hyperDualVecFst A₂, ...⟩).carrier` and
`(studyMapEquiv.symm ⟨hyperDualVecSnd A₂, ...⟩).carrier`. -/
theorem existsUnique_mem_studyLines {A₂ : HyperDualVec}
    (hA₂ : A₂ ∈ unitHyperDualUnitSphereSet) :
    let L₁ := studyMapEquiv.symm ⟨hyperDualVecFst A₂, hyperDualVecFst_mem_unitDualSphereSet hA₂⟩
    let L₂ := studyMapEquiv.symm ⟨hyperDualVecSnd A₂, hyperDualVecSnd_mem_unitDualSphereSet hA₂⟩
    ∃! q : ℝ³, q ∈ L₁.carrier ∧ q ∈ L₂.carrier := by
  refine ⟨prop4BasePoint1 A₂, ?_, fun q hq ↦ (mem_studyLines_iff_eq_prop4BasePoint1 hA₂ q).mp hq⟩
  exact (mem_studyLines_iff_eq_prop4BasePoint1 hA₂ (prop4BasePoint1 A₂)).mpr rfl

/-- Set-theoretic intersection of the two E. Study lines of `A₂ ∈ U𝕊²_{𝔻₂}` is the singleton
`{prop4BasePoint1 A₂}`. -/
theorem inter_studyLines_eq_singleton_prop4BasePoint1 {A₂ : HyperDualVec}
    (hA₂ : A₂ ∈ unitHyperDualUnitSphereSet) :
    (studyMapEquiv.symm ⟨hyperDualVecFst A₂, hyperDualVecFst_mem_unitDualSphereSet hA₂⟩).carrier ∩
      (studyMapEquiv.symm ⟨hyperDualVecSnd A₂,
        hyperDualVecSnd_mem_unitDualSphereSet hA₂⟩).carrier = {prop4BasePoint1 A₂} := by
  ext q
  simpa only [Set.mem_inter_iff, Set.mem_singleton_iff] using
    mem_studyLines_iff_eq_prop4BasePoint1 hA₂ q

/-- First shifted base curve `k₁(t) = (a₀ × a₁)(t) + f(Γ₂(t)) • a₀(t)` of a hyper-dual curve
`Γ₂`. -/
def prop4BaseCurve1 (Γ₂ : ℝ → HyperDualVec) (t : ℝ) : ℝ³ := prop4BasePoint1 (Γ₂ t)
/-- Definitional unfolding of `prop4BaseCurve1`. -/
theorem prop4BaseCurve1_def (Γ₂ : ℝ → HyperDualVec) (t : ℝ) :
    prop4BaseCurve1 Γ₂ t = prop4BasePoint1 (Γ₂ t) := by rfl

/-- Second shifted base curve `k₂(t) = (a₂ × a₃)(t) + g(Γ₂(t)) • a₂(t)` of a hyper-dual curve
`Γ₂`. -/
def prop4BaseCurve2 (Γ₂ : ℝ → HyperDualVec) (t : ℝ) : ℝ³ := prop4BasePoint2 (Γ₂ t)
/-- Definitional unfolding of `prop4BaseCurve2`. -/
theorem prop4BaseCurve2_def (Γ₂ : ℝ → HyperDualVec) (t : ℝ) :
    prop4BaseCurve2 Γ₂ t = prop4BasePoint2 (Γ₂ t) := by rfl

/-- First associated ruled surface `Φ₁(t, u) = k₁(t) + u • a₀(t)` in `ℝ³` of `Γ₂`. -/
def prop4Surface1 (Γ₂ : ℝ → HyperDualVec) : ℝ → ℝ → ℝ³ :=
  realRuledSurface (prop4BaseCurve1 Γ₂) (fun t ↦ hdVec0 (Γ₂ t))
/-- Definitional unfolding of `prop4Surface1`. -/
theorem prop4Surface1_def (Γ₂ : ℝ → HyperDualVec) :
    prop4Surface1 Γ₂ = realRuledSurface (prop4BaseCurve1 Γ₂) (fun t ↦ hdVec0 (Γ₂ t)) := by rfl

@[simp, grind =] theorem prop4Surface1_zero_right (Γ₂ : ℝ → HyperDualVec) (t : ℝ) :
    prop4Surface1 Γ₂ t 0 = prop4BaseCurve1 Γ₂ t := by
  rw [prop4Surface1_def, realRuledSurface_zero_right]

/-- Second associated ruled surface `Φ₂(t, v) = k₂(t) + v • a₂(t)` in `ℝ³` of `Γ₂`. -/
def prop4Surface2 (Γ₂ : ℝ → HyperDualVec) : ℝ → ℝ → ℝ³ :=
  realRuledSurface (prop4BaseCurve2 Γ₂) (fun t ↦ hdVec2 (Γ₂ t))
/-- Definitional unfolding of `prop4Surface2`. -/
theorem prop4Surface2_def (Γ₂ : ℝ → HyperDualVec) :
    prop4Surface2 Γ₂ = realRuledSurface (prop4BaseCurve2 Γ₂) (fun t ↦ hdVec2 (Γ₂ t)) := by rfl

@[simp, grind =] theorem prop4Surface2_zero_right (Γ₂ : ℝ → HyperDualVec) (t : ℝ) :
    prop4Surface2 Γ₂ t 0 = prop4BaseCurve2 Γ₂ t := by
  rw [prop4Surface2_def, realRuledSurface_zero_right]

/-- Agreement of `realRuledPatch` and `ruledSurfaceParam` on `ℝ²`. -/
theorem realRuledPatch_eq_ruledSurfaceParam (β α : ℝ → ℝ³) :
    realRuledPatch β α = ruledSurfaceParam β α := by
  ext p i; rw [realRuledPatch_def, realRuledSurface_def, ruledSurfaceParam_def]

/-- Two-parameter `ℝ² → ℝ³` surface patch of `prop4Surface1 Γ₂`. -/
def prop4SurfacePatch1 (Γ₂ : ℝ → HyperDualVec) : ℝ² → ℝ³ :=
  realRuledPatch (prop4BaseCurve1 Γ₂) (fun t ↦ hdVec0 (Γ₂ t))
/-- Definitional unfolding of `prop4SurfacePatch1`. -/
theorem prop4SurfacePatch1_def (Γ₂ : ℝ → HyperDualVec) :
    prop4SurfacePatch1 Γ₂ = realRuledPatch (prop4BaseCurve1 Γ₂) (fun t ↦ hdVec0 (Γ₂ t)) := by rfl

@[simp, grind =] theorem prop4SurfacePatch1_toLp (Γ₂ : ℝ → HyperDualVec) (t u : ℝ) :
    prop4SurfacePatch1 Γ₂ (toLp 2 ![t, u]) = prop4Surface1 Γ₂ t u := by
  rw [prop4SurfacePatch1_def, realRuledPatch_toLp, prop4Surface1_def]

/-- Two-parameter `ℝ² → ℝ³` surface patch of `prop4Surface2 Γ₂`. -/
def prop4SurfacePatch2 (Γ₂ : ℝ → HyperDualVec) : ℝ² → ℝ³ :=
  realRuledPatch (prop4BaseCurve2 Γ₂) (fun t ↦ hdVec2 (Γ₂ t))
/-- Definitional unfolding of `prop4SurfacePatch2`. -/
theorem prop4SurfacePatch2_def (Γ₂ : ℝ → HyperDualVec) :
    prop4SurfacePatch2 Γ₂ = realRuledPatch (prop4BaseCurve2 Γ₂) (fun t ↦ hdVec2 (Γ₂ t)) := by rfl

@[simp, grind =] theorem prop4SurfacePatch2_toLp (Γ₂ : ℝ → HyperDualVec) (t v : ℝ) :
    prop4SurfacePatch2 Γ₂ (toLp 2 ![t, v]) = prop4Surface2 Γ₂ t v := by
  rw [prop4SurfacePatch2_def, realRuledPatch_toLp, prop4Surface2_def]

/-- Pointwise base-curve coincidence `prop4BaseCurve1 Γ₂ t = prop4BaseCurve2 Γ₂ t` whenever
`Γ₂ t ∈ unitHyperDualUnitSphereSet`. -/
theorem prop4BaseCurve1_apply_eq_prop4BaseCurve2_apply {Γ₂ : ℝ → HyperDualVec} {t : ℝ}
    (hΓ₂ : Γ₂ t ∈ unitHyperDualUnitSphereSet) :
    prop4BaseCurve1 Γ₂ t = prop4BaseCurve2 Γ₂ t := prop4BasePoint1_eq_prop4BasePoint2 hΓ₂

/-- Global base-curve coincidence `prop4BaseCurve1 Γ₂ = prop4BaseCurve2 Γ₂` for curves on
`U𝕊²_{𝔻₂}`. -/
theorem prop4BaseCurve1_eq_prop4BaseCurve2 {Γ₂ : ℝ → HyperDualVec}
    (hΓ₂ : ∀ t, Γ₂ t ∈ unitHyperDualUnitSphereSet) :
    prop4BaseCurve1 Γ₂ = prop4BaseCurve2 Γ₂ :=
  funext fun t ↦ prop4BasePoint1_eq_prop4BasePoint2 (hΓ₂ t)

/-- **Perpendicular ruled-surface pair of a curve on `U𝕊²_{𝔻₂}`.**
Every curve `Γ₂ : ℝ → HyperDualVec` lying on `unitHyperDualUnitSphereSet` determines two ruled
surfaces `prop4Surface1 Γ₂` and `prop4Surface2 Γ₂` in `ℝ³` sharing the common base curve
`prop4BaseCurve1 Γ₂ = prop4BaseCurve2 Γ₂` and having perpendicular unit rulings `hdVec0 (Γ₂ t)`
and `hdVec2 (Γ₂ t)`. -/
theorem prop4_unitSphere_curve_ruled_pair {Γ₂ : ℝ → HyperDualVec}
    (hΓ₂ : ∀ t, Γ₂ t ∈ unitHyperDualUnitSphereSet) :
    prop4BaseCurve1 Γ₂ = prop4BaseCurve2 Γ₂ ∧
      prop4Surface1 Γ₂ = realRuledSurface (prop4BaseCurve1 Γ₂) (fun t ↦ hdVec0 (Γ₂ t)) ∧
      prop4Surface2 Γ₂ = realRuledSurface (prop4BaseCurve1 Γ₂) (fun t ↦ hdVec2 (Γ₂ t)) ∧
      (∀ t, ‖hdVec0 (Γ₂ t)‖ = 1) ∧
      (∀ t, ‖hdVec2 (Γ₂ t)‖ = 1) ∧
      (∀ t, ⟪hdVec0 (Γ₂ t), hdVec2 (Γ₂ t)⟫ = 0) := by
  have hbase : prop4BaseCurve1 Γ₂ = prop4BaseCurve2 Γ₂ := prop4BaseCurve1_eq_prop4BaseCurve2 hΓ₂
  refine ⟨hbase, rfl, by rw [prop4Surface2_def, ← hbase], fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · exact (isUnitHyperDualUnitVec_iff_four_components.mp
      (mem_unitHyperDualUnitSphereSet_iff.mp (hΓ₂ t))).1
  · exact (isUnitHyperDualUnitVec_iff_four_components.mp
      (mem_unitHyperDualUnitSphereSet_iff.mp (hΓ₂ t))).2.1
  · exact (isUnitHyperDualUnitVec_iff_four_components.mp
      (mem_unitHyperDualUnitSphereSet_iff.mp (hΓ₂ t))).2.2.2.1

/-- Interval-localized ruled-surface pair correspondence for curves taking values in
`unitHyperDualUnitSphereSet` on `s ⊆ ℝ`. -/
theorem prop4_unitSphere_curve_ruled_pair_on {Γ₂ : ℝ → HyperDualVec} {s : Set ℝ}
    (hΓ₂ : ∀ t ∈ s, Γ₂ t ∈ unitHyperDualUnitSphereSet) :
    (∀ t ∈ s, prop4BaseCurve1 Γ₂ t = prop4BaseCurve2 Γ₂ t) ∧
      (∀ t ∈ s, ∀ u,
        prop4Surface1 Γ₂ t u =
          realRuledSurface (prop4BaseCurve1 Γ₂) (fun r ↦ hdVec0 (Γ₂ r)) t u) ∧
      (∀ t ∈ s, ∀ v,
        prop4Surface2 Γ₂ t v =
          realRuledSurface (prop4BaseCurve1 Γ₂) (fun r ↦ hdVec2 (Γ₂ r)) t v) ∧
      (∀ t ∈ s, ‖hdVec0 (Γ₂ t)‖ = 1 ∧ ‖hdVec2 (Γ₂ t)‖ = 1 ∧
        ⟪hdVec0 (Γ₂ t), hdVec2 (Γ₂ t)⟫ = 0) := by
  refine ⟨fun t ht ↦ prop4BasePoint1_eq_prop4BasePoint2 (hΓ₂ t ht), fun _ _ _ ↦ rfl,
    fun t ht v ↦ ?_, fun t ht ↦ ?_⟩
  · rw [prop4Surface2_def, realRuledSurface_def, realRuledSurface_def, prop4BaseCurve1_def,
      prop4BaseCurve2_def, prop4BasePoint1_eq_prop4BasePoint2 (hΓ₂ t ht)]
  · obtain ⟨h0, h2, _, h02, _, _⟩ := isUnitHyperDualUnitVec_iff_four_components.mp
      (mem_unitHyperDualUnitSphereSet_iff.mp (hΓ₂ t ht))
    exact ⟨h0, h2, h02⟩

end Proposition4

/-! ### 2. Frenet moving-frame coupled ruled surfaces on `U𝕊²_{𝔻₂}` -/

section FrenetExample

/-- Hyper-dual curve `Γ₂(t) = (T_α(t) + ε N_α(t)) + ε* (B_α(t) + ε N_α(t))` constructed from the
Frenet frame `{T_α, N_α, B_α}` of a space curve `α : ℝ → ℝ³`. -/
def frenetHyperDualCurve (α : ℝ → ℝ³) (t : ℝ) : HyperDualVec :=
  mkHyperDualVec
    (mkDualVec (InnerProductGeometry.curveTangent α t)
      (InnerProductGeometry.principalNormal α t))
    (mkDualVec (InnerProductGeometry.curveBinormal α t)
      (InnerProductGeometry.principalNormal α t))

/-- Definitional unfolding of `frenetHyperDualCurve`. -/
theorem frenetHyperDualCurve_def (α : ℝ → ℝ³) (t : ℝ) :
    frenetHyperDualCurve α t =
      mkHyperDualVec
        (mkDualVec (InnerProductGeometry.curveTangent α t)
          (InnerProductGeometry.principalNormal α t))
        (mkDualVec (InnerProductGeometry.curveBinormal α t)
          (InnerProductGeometry.principalNormal α t)) := by rfl

@[simp, grind =] theorem hyperDualVecFst_frenetHyperDualCurve (α : ℝ → ℝ³) (t : ℝ) :
    hyperDualVecFst (frenetHyperDualCurve α t) =
      mkDualVec (InnerProductGeometry.curveTangent α t)
        (InnerProductGeometry.principalNormal α t) := by
  rw [frenetHyperDualCurve_def, hyperDualVecFst_mkHyperDualVec]
@[simp, grind =] theorem hyperDualVecSnd_frenetHyperDualCurve (α : ℝ → ℝ³) (t : ℝ) :
    hyperDualVecSnd (frenetHyperDualCurve α t) =
      mkDualVec (InnerProductGeometry.curveBinormal α t)
        (InnerProductGeometry.principalNormal α t) := by
  rw [frenetHyperDualCurve_def, hyperDualVecSnd_mkHyperDualVec]
@[simp, grind =] theorem hdVec0_frenetHyperDualCurve (α : ℝ → ℝ³) (t : ℝ) :
    hdVec0 (frenetHyperDualCurve α t) = InnerProductGeometry.curveTangent α t := by
  simp [frenetHyperDualCurve_def]
@[simp, grind =] theorem hdVec1_frenetHyperDualCurve (α : ℝ → ℝ³) (t : ℝ) :
    hdVec1 (frenetHyperDualCurve α t) = InnerProductGeometry.principalNormal α t := by
  simp [frenetHyperDualCurve_def]
@[simp, grind =] theorem hdVec2_frenetHyperDualCurve (α : ℝ → ℝ³) (t : ℝ) :
    hdVec2 (frenetHyperDualCurve α t) = InnerProductGeometry.curveBinormal α t := by
  simp [frenetHyperDualCurve_def]
@[simp, grind =] theorem hdVec3_frenetHyperDualCurve (α : ℝ → ℝ³) (t : ℝ) :
    hdVec3 (frenetHyperDualCurve α t) = InnerProductGeometry.principalNormal α t := by
  simp [frenetHyperDualCurve_def]

/-- At any Frenet-regular point (`deriv α t ≠ 0` and `curveNormalAccel α t ≠ 0`),
`frenetHyperDualCurve α t` lies on `unitHyperDualUnitSphereSet`. -/
theorem frenetHyperDualCurve_mem_unitHyperDualUnitSphereSet {α : ℝ → ℝ³} {t : ℝ}
    (hreg : deriv α t ≠ 0) (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) :
    frenetHyperDualCurve α t ∈ unitHyperDualUnitSphereSet := by
  have ht := isRightHandedOrthonormalTriple_frenet hreg hacc
  rw [mem_unitHyperDualUnitSphereSet_iff, isUnitHyperDualUnitVec_iff_four_components]
  simp only [hdVec0_frenetHyperDualCurve, hdVec1_frenetHyperDualCurve,
    hdVec2_frenetHyperDualCurve, hdVec3_frenetHyperDualCurve]
  refine ⟨ht.norm_first, ht.norm_third, ht.inner_first_second, ht.inner_first_third, ?_, ?_⟩
  · rw [real_inner_comm, ht.inner_second_third]
  · rw [ht.inner_first_second, ht.inner_second_third, neg_zero]

/-- Shift scalars `f = -1` and `g = 1` for `frenetHyperDualCurve α t` at a Frenet-regular point. -/
theorem prop4Shifts_frenetHyperDualCurve {α : ℝ → ℝ³} {t : ℝ}
    (hreg : deriv α t ≠ 0) (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) :
    prop4ShiftF (frenetHyperDualCurve α t) =
        (InnerProductGeometry.curveBinormal α t).tripleProd
          (InnerProductGeometry.principalNormal α t)
          (InnerProductGeometry.curveTangent α t) ∧
      prop4ShiftF (frenetHyperDualCurve α t) = -1 ∧
      prop4ShiftG (frenetHyperDualCurve α t) = 1 := by
  have ht := isRightHandedOrthonormalTriple_frenet hreg hacc
  have hf_tp : prop4ShiftF (frenetHyperDualCurve α t) =
      (InnerProductGeometry.curveBinormal α t).tripleProd
        (InnerProductGeometry.principalNormal α t)
        (InnerProductGeometry.curveTangent α t) := by
    rw [prop4ShiftF_eq_tripleProd, hdVec0_frenetHyperDualCurve, hdVec2_frenetHyperDualCurve,
      hdVec3_frenetHyperDualCurve, EuclideanSpace.tripleProd_cyclic]
  refine ⟨hf_tp, by rw [hf_tp, ht.tripleProd_third_second_first], ?_⟩
  rw [prop4ShiftG_def, hdVec0_frenetHyperDualCurve, hdVec1_frenetHyperDualCurve,
    hdVec2_frenetHyperDualCurve, ht.cross_first_second, real_inner_self_eq_norm_sq, ht.norm_third,
    one_pow]

/-- At any Frenet-regular point `t`, both `prop4BaseCurve1` and `prop4BaseCurve2` of
`frenetHyperDualCurve α` evaluate to `frenetBaseCurve α t = B_α(t) - T_α(t)`. -/
theorem prop4BaseCurve1_frenetHyperDualCurve {α : ℝ → ℝ³} {t : ℝ}
    (hreg : deriv α t ≠ 0) (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) :
    prop4BaseCurve1 (frenetHyperDualCurve α) t = frenetBaseCurve α t ∧
      prop4BaseCurve2 (frenetHyperDualCurve α) t = frenetBaseCurve α t := by
  have h1 : prop4BaseCurve1 (frenetHyperDualCurve α) t = frenetBaseCurve α t := by
    rw [prop4BaseCurve1_def, prop4BasePoint1_def, (prop4Shifts_frenetHyperDualCurve hreg hacc).1,
      hdVec0_frenetHyperDualCurve, hdVec1_frenetHyperDualCurve,
      frenet_baseCurve_identity hreg hacc]
  exact ⟨h1, (prop4BasePoint1_eq_prop4BasePoint2
    (frenetHyperDualCurve_mem_unitHyperDualUnitSphereSet hreg hacc)).symm.trans h1⟩

/-- Agreement of `prop4Surface1 (frenetHyperDualCurve α)` and
`prop4Surface2 (frenetHyperDualCurve α)` with `frenetTangentSurface α` and
`frenetBinormalSurface α` at any Frenet-regular parameter `t`. -/
theorem prop4Surfaces_frenetHyperDualCurve {α : ℝ → ℝ³} {t : ℝ}
    (hreg : deriv α t ≠ 0) (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) (u v : ℝ) :
    prop4Surface1 (frenetHyperDualCurve α) t u = frenetTangentSurface α (toLp 2 ![t, u]) ∧
      prop4Surface2 (frenetHyperDualCurve α) t v = frenetBinormalSurface α (toLp 2 ![t, v]) := by
  obtain ⟨hb1, hb2⟩ := prop4BaseCurve1_frenetHyperDualCurve hreg hacc
  exact ⟨by rw [prop4Surface1_def, realRuledSurface_def, hb1, hdVec0_frenetHyperDualCurve,
      frenetTangentSurface_def, ruledSurfaceParam_toLp],
    by rw [prop4Surface2_def, realRuledSurface_def, hb2, hdVec2_frenetHyperDualCurve,
      frenetBinormalSurface_def, ruledSurfaceParam_toLp]⟩

private lemma eventually_frenet_regular {α : ℝ → ℝ³} {t : ℝ}
    (hα : ContDiffAt ℝ 2 α t) (hreg : deriv α t ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) :
    ∀ᶠ s in nhds t, deriv α s ≠ 0 ∧ InnerProductGeometry.curveNormalAccel α s ≠ 0 := by
  have hd1 : ContDiffAt ℝ 1 (deriv α) t := hα.derivWithin (m := 1) (by norm_num)
  have hd2 : ContDiffAt ℝ 0 (deriv (deriv α)) t := hd1.derivWithin (m := 0) (by norm_num)
  have hcross_cont : ContinuousAt (fun s ↦ (deriv α s).cross (deriv (deriv α) s)) t := by
    have h1i := contDiffAt_euclidean.mp (hd1.of_le zero_le_one)
    have h2i := contDiffAt_euclidean.mp hd2
    have hcd : ContDiffAt ℝ 0 (fun s ↦ (deriv α s).cross (deriv (deriv α) s)) t := by
      refine contDiffAt_euclidean.mpr fun i ↦ ?_
      fin_cases i
      · exact ((h1i 1).mul (h2i 2)).sub ((h1i 2).mul (h2i 1))
      · exact ((h1i 2).mul (h2i 0)).sub ((h1i 0).mul (h2i 2))
      · exact ((h1i 0).mul (h2i 1)).sub ((h1i 1).mul (h2i 0))
    exact hcd.continuousAt
  have hW0 : (deriv α t).cross (deriv (deriv α) t) ≠ 0 := by
    rw [EuclideanSpace.cross_def]
    exact (InnerProductGeometry.curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mp hacc
  filter_upwards [hd1.continuousAt.eventually_ne hreg, hcross_cont.eventually_ne hW0] with s hs1 hs2
  refine ⟨hs1, (InnerProductGeometry.curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hs1).mpr ?_⟩
  rwa [← EuclideanSpace.cross_def]

/-- Pointwise developability (`IsDevelopableRealAt`) of both Frenet coupled ruled surfaces at a
`C³` Frenet-regular parameter `t`. -/
theorem isDevelopableRealAt_frenetSurfaces {α : ℝ → ℝ³} {t : ℝ}
    (hα : ContDiffAt ℝ 3 α t) (hreg : deriv α t ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) :
    IsDevelopableRealAt (frenetBaseCurve α) (InnerProductGeometry.curveTangent α) t ∧
      IsDevelopableRealAt (frenetBaseCurve α) (InnerProductGeometry.curveBinormal α) t ∧
      IsDevelopableRealAt (prop4BaseCurve1 (frenetHyperDualCurve α))
        (fun s ↦ hdVec0 (frenetHyperDualCurve α s)) t ∧
      IsDevelopableRealAt (prop4BaseCurve2 (frenetHyperDualCurve α))
        (fun s ↦ hdVec2 (frenetHyperDualCurve α s)) t := by
  have hev := eventually_frenet_regular (hα.of_le (by norm_num)) hreg hacc
  have hb1_ev : prop4BaseCurve1 (frenetHyperDualCurve α) =ᶠ[nhds t] frenetBaseCurve α :=
    hev.mono fun s hs ↦ (prop4BaseCurve1_frenetHyperDualCurve hs.1 hs.2).1
  have hb2_ev : prop4BaseCurve2 (frenetHyperDualCurve α) =ᶠ[nhds t] frenetBaseCurve α :=
    hev.mono fun s hs ↦ (prop4BaseCurve1_frenetHyperDualCurve hs.1 hs.2).2
  refine ⟨by
      rw [isDevelopableRealAt_def]; exact tripleProd_frenetTangentSurface_eq_zero hα hreg hacc,
    by rw [isDevelopableRealAt_def]; exact tripleProd_frenetBinormalSurface_eq_zero hα hreg hacc,
    ?_, ?_⟩
  · rw [isDevelopableRealAt_def, hb1_ev.deriv_eq,
      funext (hdVec0_frenetHyperDualCurve α), hdVec0_frenetHyperDualCurve]
    exact tripleProd_frenetTangentSurface_eq_zero hα hreg hacc
  · rw [isDevelopableRealAt_def, hb2_ev.deriv_eq,
      funext (hdVec2_frenetHyperDualCurve α), hdVec2_frenetHyperDualCurve]
    exact tripleProd_frenetBinormalSurface_eq_zero hα hreg hacc

private lemma contDiffAt_two_frenetFrame {α : ℝ → ℝ³} {t : ℝ}
    (hα : ContDiffAt ℝ 4 α t) (hreg : deriv α t ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) :
    ContDiffAt ℝ 2 (InnerProductGeometry.curveTangent α) t ∧
      ContDiffAt ℝ 2 (InnerProductGeometry.curveBinormal α) t ∧
      ContDiffAt ℝ 2 (frenetBaseCurve α) t := by
  have hd1 : ContDiffAt ℝ 2 (deriv α) t :=
    (hα.derivWithin (m := 3) (by norm_num)).of_le (by norm_num)
  have hnorm_d1 : ContDiffAt ℝ 2 (fun s ↦ ‖deriv α s‖) t := by
    have heq : (fun s ↦ ‖deriv α s‖) = fun s ↦ Real.sqrt ⟪deriv α s, deriv α s⟫ :=
      funext fun s ↦ norm_eq_sqrt_real_inner (deriv α s)
    have hsq0 : ⟪deriv α t, deriv α t⟫ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hreg)
    rw [heq]; exact (Real.contDiffAt_sqrt hsq0).comp t (hd1.inner ℝ hd1)
  have hT : ContDiffAt ℝ 2 (InnerProductGeometry.curveTangent α) t := by
    rw [funext (InnerProductGeometry.curveTangent_def α)]
    exact (hnorm_d1.inv (norm_ne_zero_iff.mpr hreg)).smul hd1
  have hN : ContDiffAt ℝ 2 (InnerProductGeometry.principalNormal α) t := by
    simpa only [funext (adaptedNormal_def α)] using
      (contDiffAt_adaptedFrame_of_contDiffAt_four hα hreg hacc).1
  have hB_eq : InnerProductGeometry.curveBinormal α = fun s ↦
      (InnerProductGeometry.curveTangent α s).cross (InnerProductGeometry.principalNormal α s) :=
    funext fun s ↦ by rw [InnerProductGeometry.curveBinormal_def, EuclideanSpace.cross_def]
  have hB : ContDiffAt ℝ 2 (InnerProductGeometry.curveBinormal α) t := by
    rw [hB_eq]
    have hTi := contDiffAt_euclidean.mp hT; have hNi := contDiffAt_euclidean.mp hN
    refine contDiffAt_euclidean.mpr fun i ↦ ?_
    fin_cases i
    · exact ((hTi 1).mul (hNi 2)).sub ((hTi 2).mul (hNi 1))
    · exact ((hTi 2).mul (hNi 0)).sub ((hTi 0).mul (hNi 2))
    · exact ((hTi 0).mul (hNi 1)).sub ((hTi 1).mul (hNi 0))
  exact ⟨hT, hB, by rw [funext (frenetBaseCurve_def α)]; exact hB.sub hT⟩

/-- Vanishing Gaussian curvature at regular points of `frenetTangentSurface α` and
`frenetBinormalSurface α` when `α` is `C⁴` at `t` (so both Frenet surfaces are `C²` at `t`). -/
theorem gaussCurvature_frenetSurfaces_eq_zero {α : ℝ → ℝ³} {t : ℝ}
    (hα : ContDiffAt ℝ 4 α t) (hreg : deriv α t ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) :
    (∀ u, ParametricSurface.normalCross (frenetTangentSurface α) (toLp 2 ![t, u]) ≠ 0 →
      ParametricSurface.gaussCurvature (frenetTangentSurface α) (toLp 2 ![t, u]) = 0) ∧
    (∀ v, ParametricSurface.normalCross (frenetBinormalSurface α) (toLp 2 ![t, v]) ≠ 0 →
      ParametricSurface.gaussCurvature (frenetBinormalSurface α) (toLp 2 ![t, v]) = 0) := by
  obtain ⟨hT2, hB2, hk2⟩ := contDiffAt_two_frenetFrame hα hreg hacc
  have hα3 : ContDiffAt ℝ 3 α t := hα.of_le (by norm_num)
  refine ⟨fun u hnc ↦ ?_, fun v hnc ↦ ?_⟩
  · rw [frenetTangentSurface_def] at hnc ⊢
    rw [gaussCurvature_ruledSurfaceParam hk2 hT2 hnc]
    change -((deriv (frenetBaseCurve α) t).tripleProd (InnerProductGeometry.curveTangent α t)
      (deriv (InnerProductGeometry.curveTangent α) t)) ^ 2 / _ = 0
    rw [tripleProd_frenetTangentSurface_eq_zero hα3 hreg hacc]; simp
  · rw [frenetBinormalSurface_def] at hnc ⊢
    rw [gaussCurvature_ruledSurfaceParam hk2 hB2 hnc]
    change -((deriv (frenetBaseCurve α) t).tripleProd (InnerProductGeometry.curveBinormal α t)
      (deriv (InnerProductGeometry.curveBinormal α) t)) ^ 2 / _ = 0
    rw [tripleProd_frenetBinormalSurface_eq_zero hα3 hreg hacc]; simp

/-- **Frenet frame ruled-surface pair on `U𝕊²_{𝔻₂}`.**
For any `C³` space curve `α : ℝ → ℝ³` at `t` with `deriv α t ≠ 0` and
`curveNormalAccel α t ≠ 0`:
1. `frenetHyperDualCurve α t ∈ unitHyperDualUnitSphereSet`;
2. `prop4BaseCurve1 (frenetHyperDualCurve α) t = frenetBaseCurve α t` (`= B_α(t) - T_α(t)`);
3. `prop4Surface1` and `prop4Surface2` agree at `t` with `frenetTangentSurface α` and
   `frenetBinormalSurface α`;
4. the unit rulings `T_α(t)` and `B_α(t)` are perpendicular, both surfaces satisfy
   `IsDevelopableRealAt` at `t`, and they satisfy `AreMutualNormalRulingSurfacesAt` (with
   nonvanishing normal cross products at `(t, 0)` whenever `κ_α(t) + τ_α(t) ≠ 0`). -/
theorem example1_frenet_unitSphere_ruled_pair {α : ℝ → ℝ³} {t : ℝ}
    (hα : ContDiffAt ℝ 3 α t) (hreg : deriv α t ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) :
    frenetHyperDualCurve α t ∈ unitHyperDualUnitSphereSet ∧
      prop4BaseCurve1 (frenetHyperDualCurve α) t = frenetBaseCurve α t ∧
      (∀ u, prop4Surface1 (frenetHyperDualCurve α) t u =
        frenetTangentSurface α (toLp 2 ![t, u])) ∧
      (∀ v, prop4Surface2 (frenetHyperDualCurve α) t v =
        frenetBinormalSurface α (toLp 2 ![t, v])) ∧
      ‖InnerProductGeometry.curveTangent α t‖ = 1 ∧
      ‖InnerProductGeometry.curveBinormal α t‖ = 1 ∧
      ⟪InnerProductGeometry.curveTangent α t, InnerProductGeometry.curveBinormal α t⟫ = 0 ∧
      IsDevelopableRealAt (frenetBaseCurve α) (InnerProductGeometry.curveTangent α) t ∧
      IsDevelopableRealAt (frenetBaseCurve α) (InnerProductGeometry.curveBinormal α) t ∧
      AreMutualNormalRulingSurfacesAt (frenetTangentSurface α) (frenetBinormalSurface α)
        (InnerProductGeometry.curveTangent α) (InnerProductGeometry.curveBinormal α) t ∧
      (InnerProductGeometry.frenetCurvature α t + InnerProductGeometry.frenetTorsion α t ≠ 0 →
        ParametricSurface.normalCross (frenetTangentSurface α) (toLp 2 ![t, 0]) ≠ 0 ∧
          ParametricSurface.normalCross (frenetBinormalSurface α) (toLp 2 ![t, 0]) ≠ 0) := by
  have ht := isRightHandedOrthonormalTriple_frenet hreg hacc
  obtain ⟨hdT, hdB, _, _⟩ := isDevelopableRealAt_frenetSurfaces hα hreg hacc
  exact ⟨frenetHyperDualCurve_mem_unitHyperDualUnitSphereSet hreg hacc,
    (prop4BaseCurve1_frenetHyperDualCurve hreg hacc).1,
    fun u ↦ (prop4Surfaces_frenetHyperDualCurve hreg hacc u 0).1,
    fun v ↦ (prop4Surfaces_frenetHyperDualCurve hreg hacc 0 v).2,
    ht.norm_first, ht.norm_third, ht.inner_first_third, hdT, hdB,
    areMutualNormalRulingSurfacesAt_frenet hα hreg hacc,
    normalCross_frenet_ne_zero_at_zero hα hreg hacc⟩

/-- Unit-speed specialization (`‖deriv α t‖ = 1`) of `example1_frenet_unitSphere_ruled_pair`. -/
theorem example1_frenet_unitSpeed_ruled_pair {α : ℝ → ℝ³} {t : ℝ}
    (hα : ContDiffAt ℝ 3 α t) (hunit : ‖deriv α t‖ = 1)
    (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) :
    frenetHyperDualCurve α t ∈ unitHyperDualUnitSphereSet ∧
      prop4BaseCurve1 (frenetHyperDualCurve α) t = frenetBaseCurve α t ∧
      IsDevelopableRealAt (frenetBaseCurve α) (InnerProductGeometry.curveTangent α) t ∧
      IsDevelopableRealAt (frenetBaseCurve α) (InnerProductGeometry.curveBinormal α) t ∧
      AreMutualNormalRulingSurfacesAt (frenetTangentSurface α) (frenetBinormalSurface α)
        (InnerProductGeometry.curveTangent α) (InnerProductGeometry.curveBinormal α) t := by
  have hreg : deriv α t ≠ 0 := norm_ne_zero_iff.mp (by rw [hunit]; exact one_ne_zero)
  have hex := example1_frenet_unitSphere_ruled_pair hα hreg hacc
  exact ⟨hex.1, hex.2.1, hex.2.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.2.2.1⟩

/-- Concrete non-degenerate unit-speed instantiation of the Frenet hyper-dual ruled-surface pair
on `unitSpeedCircularHelix` over `(0, 1)`. -/
theorem example1_unitSpeedCircularHelix_witness :
    ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖deriv unitSpeedCircularHelix t‖ = 1 ∧
      frenetHyperDualCurve unitSpeedCircularHelix t ∈ unitHyperDualUnitSphereSet ∧
      prop4BaseCurve1 (frenetHyperDualCurve unitSpeedCircularHelix) t =
        frenetBaseCurve unitSpeedCircularHelix t ∧
      IsDevelopableRealAt (frenetBaseCurve unitSpeedCircularHelix)
        (InnerProductGeometry.curveTangent unitSpeedCircularHelix) t ∧
      IsDevelopableRealAt (frenetBaseCurve unitSpeedCircularHelix)
        (InnerProductGeometry.curveBinormal unitSpeedCircularHelix) t ∧
      AreMutualNormalRulingSurfacesAt (frenetTangentSurface unitSpeedCircularHelix)
        (frenetBinormalSurface unitSpeedCircularHelix)
        (InnerProductGeometry.curveTangent unitSpeedCircularHelix)
        (InnerProductGeometry.curveBinormal unitSpeedCircularHelix) t ∧
      ParametricSurface.normalCross (frenetTangentSurface unitSpeedCircularHelix)
        (toLp 2 ![t, 0]) ≠ 0 ∧
      ParametricSurface.normalCross (frenetBinormalSurface unitSpeedCircularHelix)
        (toLp 2 ![t, 0]) ≠ 0 ∧
      ParametricSurface.gaussCurvature (frenetTangentSurface unitSpeedCircularHelix)
        (toLp 2 ![t, 0]) = 0 ∧
      ParametricSurface.gaussCurvature (frenetBinormalSurface unitSpeedCircularHelix)
        (toLp 2 ![t, 0]) = 0 := by
  obtain ⟨hcd, hpt, _⟩ := unitSpeedCircularHelix_slantHelix_witness
  intro t ht
  obtain ⟨hunit, hreg, hacc, hκτ⟩ := hpt t ht
  have hcd4 : ContDiffAt ℝ 4 unitSpeedCircularHelix t := (hcd.of_le (by simp)).contDiffAt
  have hex := example1_frenet_unitSphere_ruled_pair (hcd4.of_le (by norm_num)) hreg hacc
  obtain ⟨hnc1, hnc2⟩ := hex.2.2.2.2.2.2.2.2.2.2 hκτ
  obtain ⟨hK1, hK2⟩ := gaussCurvature_frenetSurfaces_eq_zero hcd4 hreg hacc
  exact ⟨hunit, hex.1, hex.2.1, hex.2.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.2.1,
    hex.2.2.2.2.2.2.2.2.2.1, hnc1, hnc2, hK1 0 hnc1, hK2 0 hnc2⟩

end FrenetExample

/-! ### 3. Adapted `{n, c, w}` Darboux frame and slant-helix constant-angle surfaces -/

section AdaptedDarbouxExample

/-- Hyper-dual curve `Γ₂(t) = (n(t) + ε c(t)) + ε* (w(t) + ε c(t))` constructed from the adapted
moving frame `{n, c, w}` of a space curve `α : ℝ → ℝ³`. -/
def adaptedHyperDualCurve (α : ℝ → ℝ³) (t : ℝ) : HyperDualVec :=
  mkHyperDualVec (mkDualVec (adaptedNormal α t) (adaptedCentral α t))
    (mkDualVec (adaptedDarboux α t) (adaptedCentral α t))

/-- Definitional unfolding of `adaptedHyperDualCurve`. -/
theorem adaptedHyperDualCurve_def (α : ℝ → ℝ³) (t : ℝ) :
    adaptedHyperDualCurve α t =
      mkHyperDualVec (mkDualVec (adaptedNormal α t) (adaptedCentral α t))
        (mkDualVec (adaptedDarboux α t) (adaptedCentral α t)) := by rfl

@[simp, grind =] theorem hyperDualVecFst_adaptedHyperDualCurve (α : ℝ → ℝ³) (t : ℝ) :
    hyperDualVecFst (adaptedHyperDualCurve α t) =
      mkDualVec (adaptedNormal α t) (adaptedCentral α t) := by
  rw [adaptedHyperDualCurve_def, hyperDualVecFst_mkHyperDualVec]
@[simp, grind =] theorem hyperDualVecSnd_adaptedHyperDualCurve (α : ℝ → ℝ³) (t : ℝ) :
    hyperDualVecSnd (adaptedHyperDualCurve α t) =
      mkDualVec (adaptedDarboux α t) (adaptedCentral α t) := by
  rw [adaptedHyperDualCurve_def, hyperDualVecSnd_mkHyperDualVec]
@[simp, grind =] theorem hdVec0_adaptedHyperDualCurve (α : ℝ → ℝ³) (t : ℝ) :
    hdVec0 (adaptedHyperDualCurve α t) = adaptedNormal α t := by simp [adaptedHyperDualCurve_def]
@[simp, grind =] theorem hdVec1_adaptedHyperDualCurve (α : ℝ → ℝ³) (t : ℝ) :
    hdVec1 (adaptedHyperDualCurve α t) = adaptedCentral α t := by simp [adaptedHyperDualCurve_def]
@[simp, grind =] theorem hdVec2_adaptedHyperDualCurve (α : ℝ → ℝ³) (t : ℝ) :
    hdVec2 (adaptedHyperDualCurve α t) = adaptedDarboux α t := by simp [adaptedHyperDualCurve_def]
@[simp, grind =] theorem hdVec3_adaptedHyperDualCurve (α : ℝ → ℝ³) (t : ℝ) :
    hdVec3 (adaptedHyperDualCurve α t) = adaptedCentral α t := by simp [adaptedHyperDualCurve_def]

/-- At any `C³` Frenet-regular parameter `t`, `adaptedHyperDualCurve α t` lies in
`unitHyperDualUnitSphereSet`. -/
theorem adaptedHyperDualCurve_mem_unitHyperDualUnitSphereSet {α : ℝ → ℝ³} {t : ℝ}
    (hα : ContDiffAt ℝ 3 α t) (hreg : deriv α t ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) :
    adaptedHyperDualCurve α t ∈ unitHyperDualUnitSphereSet := by
  have ht := isRightHandedOrthonormalTriple_adapted hα hreg hacc
  rw [mem_unitHyperDualUnitSphereSet_iff, isUnitHyperDualUnitVec_iff_four_components]
  simp only [hdVec0_adaptedHyperDualCurve, hdVec1_adaptedHyperDualCurve,
    hdVec2_adaptedHyperDualCurve, hdVec3_adaptedHyperDualCurve]
  refine ⟨ht.norm_first, ht.norm_third, ht.inner_first_second, ht.inner_first_third, ?_, ?_⟩
  · rw [real_inner_comm, ht.inner_second_third]
  · rw [ht.inner_first_second, ht.inner_second_third, neg_zero]

/-- Shift scalars `f = det(w, c, n) = -1` and `g = 1` for `adaptedHyperDualCurve α t`. -/
theorem prop4Shifts_adaptedHyperDualCurve {α : ℝ → ℝ³} {t : ℝ}
    (hα : ContDiffAt ℝ 3 α t) (hreg : deriv α t ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) :
    prop4ShiftF (adaptedHyperDualCurve α t) =
        (adaptedDarboux α t).tripleProd (adaptedCentral α t) (adaptedNormal α t) ∧
      prop4ShiftF (adaptedHyperDualCurve α t) = -1 ∧
      prop4ShiftG (adaptedHyperDualCurve α t) = 1 := by
  have ht := isRightHandedOrthonormalTriple_adapted hα hreg hacc
  have hf_tp : prop4ShiftF (adaptedHyperDualCurve α t) =
      (adaptedDarboux α t).tripleProd (adaptedCentral α t) (adaptedNormal α t) := by
    rw [prop4ShiftF_eq_tripleProd, hdVec0_adaptedHyperDualCurve, hdVec2_adaptedHyperDualCurve,
      hdVec3_adaptedHyperDualCurve, EuclideanSpace.tripleProd_cyclic]
  refine ⟨hf_tp, by rw [hf_tp, ht.tripleProd_third_second_first], ?_⟩
  rw [prop4ShiftG_def, hdVec0_adaptedHyperDualCurve, hdVec1_adaptedHyperDualCurve,
    hdVec2_adaptedHyperDualCurve, ht.cross_first_second, real_inner_self_eq_norm_sq, ht.norm_third,
    one_pow]

/-- At any `C³` Frenet-regular point `t`, both `prop4BaseCurve1` and `prop4BaseCurve2` of
`adaptedHyperDualCurve α` equal `adaptedBaseCurve α t = w(t) - n(t)`. -/
theorem prop4BaseCurve1_adaptedHyperDualCurve {α : ℝ → ℝ³} {t : ℝ}
    (hα : ContDiffAt ℝ 3 α t) (hreg : deriv α t ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) :
    prop4BaseCurve1 (adaptedHyperDualCurve α) t = adaptedBaseCurve α t ∧
      prop4BaseCurve2 (adaptedHyperDualCurve α) t = adaptedBaseCurve α t := by
  have h1 : prop4BaseCurve1 (adaptedHyperDualCurve α) t = adaptedBaseCurve α t := by
    rw [prop4BaseCurve1_def, prop4BasePoint1_def,
      (prop4Shifts_adaptedHyperDualCurve hα hreg hacc).1, hdVec0_adaptedHyperDualCurve,
      hdVec1_adaptedHyperDualCurve, adapted_baseCurve_identity hα hreg hacc]
  exact ⟨h1, (prop4BasePoint1_eq_prop4BasePoint2
    (adaptedHyperDualCurve_mem_unitHyperDualUnitSphereSet hα hreg hacc)).symm.trans h1⟩

/-- Agreement of `prop4Surface1 (adaptedHyperDualCurve α)` and
`prop4Surface2 (adaptedHyperDualCurve α)` with `adaptedNormalSurface α` and
`adaptedDarbouxSurface α` at a `C³` Frenet-regular parameter `t`. -/
theorem prop4Surfaces_adaptedHyperDualCurve {α : ℝ → ℝ³} {t : ℝ}
    (hα : ContDiffAt ℝ 3 α t) (hreg : deriv α t ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) (u v : ℝ) :
    prop4Surface1 (adaptedHyperDualCurve α) t u = adaptedNormalSurface α (toLp 2 ![t, u]) ∧
      prop4Surface2 (adaptedHyperDualCurve α) t v = adaptedDarbouxSurface α (toLp 2 ![t, v]) := by
  obtain ⟨hb1, hb2⟩ := prop4BaseCurve1_adaptedHyperDualCurve hα hreg hacc
  exact ⟨by rw [prop4Surface1_def, realRuledSurface_def, hb1, hdVec0_adaptedHyperDualCurve,
      adaptedNormalSurface_def, ruledSurfaceParam_toLp],
    by rw [prop4Surface2_def, realRuledSurface_def, hb2, hdVec2_adaptedHyperDualCurve,
      adaptedDarbouxSurface_def, ruledSurfaceParam_toLp]⟩

/-- Pointwise developability (`IsDevelopableRealAt`) of both adapted Darboux coupled ruled
surfaces at any `C⁴` Frenet-regular point `t`. -/
theorem isDevelopableRealAt_adaptedSurfaces {α : ℝ → ℝ³} {t : ℝ}
    (hα : ContDiffAt ℝ 4 α t) (hreg : deriv α t ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel α t ≠ 0) :
    IsDevelopableRealAt (adaptedBaseCurve α) (adaptedNormal α) t ∧
      IsDevelopableRealAt (adaptedBaseCurve α) (adaptedDarboux α) t ∧
      IsDevelopableRealAt (prop4BaseCurve1 (adaptedHyperDualCurve α))
        (fun s ↦ hdVec0 (adaptedHyperDualCurve α s)) t ∧
      IsDevelopableRealAt (prop4BaseCurve2 (adaptedHyperDualCurve α))
        (fun s ↦ hdVec2 (adaptedHyperDualCurve α s)) t := by
  have hα3 : ContDiffAt ℝ 3 α t := hα.of_le (by norm_num)
  have hev := eventually_frenet_regular (hα.of_le (by norm_num)) hreg hacc
  have hb1_ev : prop4BaseCurve1 (adaptedHyperDualCurve α) =ᶠ[nhds t] adaptedBaseCurve α := by
    filter_upwards [hα3.eventually (by simp), hev] with s hs3 hs
    exact (prop4BaseCurve1_adaptedHyperDualCurve hs3 hs.1 hs.2).1
  have hb2_ev : prop4BaseCurve2 (adaptedHyperDualCurve α) =ᶠ[nhds t] adaptedBaseCurve α := by
    filter_upwards [hα3.eventually (by simp), hev] with s hs3 hs
    exact (prop4BaseCurve1_adaptedHyperDualCurve hs3 hs.1 hs.2).2
  refine ⟨by
      rw [isDevelopableRealAt_def]; exact tripleProd_adaptedNormalSurface_eq_zero hα hreg hacc,
    by rw [isDevelopableRealAt_def]; exact tripleProd_adaptedDarbouxSurface_eq_zero hα hreg hacc,
    ?_, ?_⟩
  · rw [isDevelopableRealAt_def, hb1_ev.deriv_eq,
      funext (hdVec0_adaptedHyperDualCurve α), hdVec0_adaptedHyperDualCurve]
    exact tripleProd_adaptedNormalSurface_eq_zero hα hreg hacc
  · rw [isDevelopableRealAt_def, hb2_ev.deriv_eq,
      funext (hdVec2_adaptedHyperDualCurve α), hdVec2_adaptedHyperDualCurve]
    exact tripleProd_adaptedDarbouxSurface_eq_zero hα hreg hacc

/-- **Adapted `{n, c, w}` Darboux frame ruled-surface pair and slant-helix theorem on `U𝕊²_{𝔻₂}`.**
For any `C⁴` curve `α : ℝ → ℝ³` on `(a, b)` with `deriv α t ≠ 0` and `curveNormalAccel α t ≠ 0`
for all `t ∈ (a, b)`:
1. `adaptedHyperDualCurve α t ∈ unitHyperDualUnitSphereSet` on `(a, b)`;
2. `prop4BaseCurve1 (adaptedHyperDualCurve α) t = adaptedBaseCurve α t` (`= w(t) - n(t)`) on
   `(a, b)`;
3. `prop4Surface1` and `prop4Surface2` agree on `(a, b)` with `adaptedNormalSurface α` and
   `adaptedDarbouxSurface α`;
4. the unit rulings `n(t)` and `w(t)` are perpendicular, both surfaces satisfy
   `IsDevelopableRealAt` and `AreMutualNormalRulingSurfacesAt` on `(a, b)`, and whenever `α` is a
   slant helix on `(a, b)`, both surfaces are constant-angle surfaces on every regular subset over
   `(a, b)`. -/
theorem example2_adapted_unitSphere_ruled_pair {α : ℝ → ℝ³} {a b : ℝ}
    (hα : ContDiffOn ℝ 4 α (Ioo a b))
    (hreg : ∀ t ∈ Ioo a b, deriv α t ≠ 0 ∧ InnerProductGeometry.curveNormalAccel α t ≠ 0) :
    (∀ t ∈ Ioo a b, adaptedHyperDualCurve α t ∈ unitHyperDualUnitSphereSet) ∧
      (∀ t ∈ Ioo a b, prop4BaseCurve1 (adaptedHyperDualCurve α) t = adaptedBaseCurve α t) ∧
      (∀ t ∈ Ioo a b, ∀ u, prop4Surface1 (adaptedHyperDualCurve α) t u =
        adaptedNormalSurface α (toLp 2 ![t, u])) ∧
      (∀ t ∈ Ioo a b, ∀ v, prop4Surface2 (adaptedHyperDualCurve α) t v =
        adaptedDarbouxSurface α (toLp 2 ![t, v])) ∧
      (∀ t ∈ Ioo a b, ‖adaptedNormal α t‖ = 1 ∧ ‖adaptedDarboux α t‖ = 1 ∧
        ⟪adaptedNormal α t, adaptedDarboux α t⟫ = 0) ∧
      (∀ t ∈ Ioo a b, IsDevelopableRealAt (adaptedBaseCurve α) (adaptedNormal α) t ∧
        IsDevelopableRealAt (adaptedBaseCurve α) (adaptedDarboux α) t) ∧
      (∀ t ∈ Ioo a b, AreMutualNormalRulingSurfacesAt (adaptedNormalSurface α)
        (adaptedDarbouxSurface α) (adaptedNormal α) (adaptedDarboux α) t) ∧
      (IsSlantHelixOn α (Ioo a b) →
        (∀ Ω : Set ℝ²,
          (∀ p ∈ Ω, p 0 ∈ Ioo a b ∧
            ParametricSurface.normalCross (adaptedNormalSurface α) p ≠ 0) →
          IsConstantAngleSurfaceOn (adaptedNormalSurface α) Ω) ∧
        (∀ Ω : Set ℝ²,
          (∀ p ∈ Ω, p 0 ∈ Ioo a b ∧
            ParametricSurface.normalCross (adaptedDarbouxSurface α) p ≠ 0) →
          IsConstantAngleSurfaceOn (adaptedDarbouxSurface α) Ω)) := by
  have hα4_at : ∀ t ∈ Ioo a b, ContDiffAt ℝ 4 α t :=
    fun t ht ↦ hα.contDiffAt (isOpen_Ioo.mem_nhds ht)
  have hα3_at : ∀ t ∈ Ioo a b, ContDiffAt ℝ 3 α t :=
    fun t ht ↦ (hα4_at t ht).of_le (by norm_num)
  refine ⟨fun t ht ↦ adaptedHyperDualCurve_mem_unitHyperDualUnitSphereSet (hα3_at t ht)
      (hreg t ht).1 (hreg t ht).2,
    fun t ht ↦ (prop4BaseCurve1_adaptedHyperDualCurve (hα3_at t ht)
      (hreg t ht).1 (hreg t ht).2).1,
    fun t ht u ↦ (prop4Surfaces_adaptedHyperDualCurve (hα3_at t ht)
      (hreg t ht).1 (hreg t ht).2 u 0).1,
    fun t ht v ↦ (prop4Surfaces_adaptedHyperDualCurve (hα3_at t ht)
      (hreg t ht).1 (hreg t ht).2 0 v).2,
    fun t ht ↦ ?_, fun t ht ↦ ?_,
    fun t ht ↦ areMutualNormalRulingSurfacesAt_adapted (hα4_at t ht) (hreg t ht).1 (hreg t ht).2,
    fun hslant ↦ ⟨fun Ω hΩ ↦ isConstantAngleSurfaceOn_adaptedNormalSurface hα
      (fun t ht ↦ (hreg t ht).1) (fun t ht ↦ (hreg t ht).2) hslant hΩ,
      fun Ω hΩ ↦ isConstantAngleSurfaceOn_adaptedDarbouxSurface hα
        (fun t ht ↦ (hreg t ht).1) (fun t ht ↦ (hreg t ht).2) hslant hΩ⟩⟩
  · have htr := isRightHandedOrthonormalTriple_adapted (hα3_at t ht) (hreg t ht).1 (hreg t ht).2
    exact ⟨htr.norm_first, htr.norm_third, htr.inner_first_third⟩
  · obtain ⟨hd1, hd2, _, _⟩ :=
      isDevelopableRealAt_adaptedSurfaces (hα4_at t ht) (hreg t ht).1 (hreg t ht).2
    exact ⟨hd1, hd2⟩

private lemma deriv_adaptedDarboux_unitSpeedCircularHelix (t : ℝ) :
    deriv (adaptedDarboux unitSpeedCircularHelix) t = 0 := by
  have hr_pos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr two_pos)
  have hN_eq : InnerProductGeometry.principalNormal unitSpeedCircularHelix = helixNormalVec :=
    funext fun q ↦ by
      rw [funext unitSpeedCircularHelix_def, principalNormal_helixCurve_of_pos hr_pos]
  have hconst : adaptedDarboux unitSpeedCircularHelix = fun _ ↦ toLp 2 ![0, 0, 1] := by
    funext s
    have hc_eq : adaptedCentral unitSpeedCircularHelix s =
        toLp 2 ![Real.sin s, -Real.cos s, 0] := by
      rw [adaptedCentral_def, hN_eq, deriv_helixNormalVec]
      have hn1 : ‖(toLp 2 ![Real.sin s, -Real.cos s, 0] : ℝ³)‖ = 1 := by
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        rw [one_pow, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
          star_trivial, dotProduct_comm, ofLp_toLp, Matrix.vec3_dotProduct]
        dsimp only [Matrix.cons_val]; linear_combination Real.sin_sq_add_cos_sq s
      rw [hn1, inv_one, one_smul]
    rw [adaptedDarboux_def, adaptedNormal_def, hN_eq, helixNormalVec_def, hc_eq]
    ext i; fin_cases i
    · dsimp only [Fin.zero_eta, Fin.isValue, EuclideanSpace.ofLp_cross, ofLp_toLp, cross_apply,
        Matrix.cons_val]; ring
    · dsimp only [Fin.mk_one, Fin.isValue, EuclideanSpace.ofLp_cross, ofLp_toLp, cross_apply,
        Matrix.cons_val]; ring
    · dsimp only [Fin.reduceFinMk, Fin.isValue, EuclideanSpace.ofLp_cross, ofLp_toLp, cross_apply,
        Matrix.cons_val]; linear_combination Real.sin_sq_add_cos_sq s
  rw [hconst, deriv_const]

/-- Concrete non-vacuity instantiation of the adapted Darboux slant-helix ruled-surface pair on
`unitSpeedCircularHelix`, including an explicit nonempty open regular domain
`Ω = { p ∈ ℝ² | p 0 ∈ (0, 1) ∧ p 1 < 1 }` on which both surfaces are regular constant-angle
developable surfaces. -/
theorem example2_unitSpeedCircularHelix_witness :
    let Ω : Set ℝ² := {p : ℝ² | p 0 ∈ Ioo (0 : ℝ) 1 ∧ p 1 < 1}
    IsOpen Ω ∧ Ω.Nonempty ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        adaptedHyperDualCurve unitSpeedCircularHelix t ∈ unitHyperDualUnitSphereSet ∧
        prop4BaseCurve1 (adaptedHyperDualCurve unitSpeedCircularHelix) t =
          adaptedBaseCurve unitSpeedCircularHelix t ∧
        IsDevelopableRealAt (adaptedBaseCurve unitSpeedCircularHelix)
          (adaptedNormal unitSpeedCircularHelix) t ∧
        IsDevelopableRealAt (adaptedBaseCurve unitSpeedCircularHelix)
          (adaptedDarboux unitSpeedCircularHelix) t ∧
        AreMutualNormalRulingSurfacesAt (adaptedNormalSurface unitSpeedCircularHelix)
          (adaptedDarbouxSurface unitSpeedCircularHelix)
          (adaptedNormal unitSpeedCircularHelix)
          (adaptedDarboux unitSpeedCircularHelix) t) ∧
      (∀ p ∈ Ω,
        ParametricSurface.normalCross (adaptedNormalSurface unitSpeedCircularHelix) p ≠ 0 ∧
        ParametricSurface.normalCross (adaptedDarbouxSurface unitSpeedCircularHelix) p ≠ 0) ∧
      IsConstantAngleSurfaceOn (adaptedNormalSurface unitSpeedCircularHelix) Ω ∧
      IsConstantAngleSurfaceOn (adaptedDarbouxSurface unitSpeedCircularHelix) Ω := by
  intro Ω
  obtain ⟨hcd, hpt, hslant⟩ := unitSpeedCircularHelix_slantHelix_witness
  have hcd_on : ContDiffOn ℝ 4 unitSpeedCircularHelix (Ioo 0 1) :=
    (hcd.of_le (by simp)).contDiffOn
  have hreg_on : ∀ t ∈ Ioo (0 : ℝ) 1, deriv unitSpeedCircularHelix t ≠ 0 ∧
      InnerProductGeometry.curveNormalAccel unitSpeedCircularHelix t ≠ 0 :=
    fun t ht ↦ ⟨(hpt t ht).2.1, (hpt t ht).2.2.1⟩
  have hex := example2_adapted_unitSphere_ruled_pair hcd_on hreg_on
  have hopen : IsOpen Ω :=
    (isOpen_Ioo.preimage (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).continuous).inter
      (isOpen_Iio.preimage (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).continuous)
  have hne : Ω.Nonempty := ⟨toLp 2 ![1 / 2, 0], ⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hnc_Ω : ∀ p ∈ Ω,
      ParametricSurface.normalCross (adaptedNormalSurface unitSpeedCircularHelix) p ≠ 0 ∧
        ParametricSurface.normalCross (adaptedDarbouxSurface unitSpeedCircularHelix) p ≠ 0 := by
    intro p ⟨hp0, hp1⟩
    have hp_eq : p = toLp 2 ![p 0, p 1] := by ext i; fin_cases i <;> rfl
    have hcd4 : ContDiffAt ℝ 4 unitSpeedCircularHelix (p 0) :=
      hcd_on.contDiffAt (isOpen_Ioo.mem_nhds hp0)
    have hcd3 : ContDiffAt ℝ 3 unitSpeedCircularHelix (p 0) := hcd4.of_le (by norm_num)
    obtain ⟨hreg, hacc⟩ := hreg_on (p 0) hp0
    have htr := isRightHandedOrthonormalTriple_adapted hcd3 hreg hacc
    have hdN_ne : ‖deriv (InnerProductGeometry.principalNormal unitSpeedCircularHelix) (p 0)‖ ≠
        0 := norm_ne_zero_iff.mpr (deriv_principalNormal_ne_zero hcd3 hreg hacc)
    have hnc1 := normalCross_adaptedNormalSurface hcd4 hreg hacc (p 1)
    have hnc2 := normalCross_adaptedDarbouxSurface hcd4 hreg hacc (p 1)
    rw [deriv_adaptedDarboux_unitSpeedCircularHelix, inner_zero_left, zero_add] at hnc1
    rw [deriv_adaptedDarboux_unitSpeedCircularHelix, inner_zero_left, mul_zero, zero_sub] at hnc2
    rw [hp_eq]
    exact ⟨by rw [hnc1, neg_smul, neg_ne_zero, smul_ne_zero_iff]
              exact ⟨mul_ne_zero (sub_ne_zero.mpr hp1.ne) hdN_ne,
                norm_ne_zero_iff.mp (by rw [htr.norm_third]; exact one_ne_zero)⟩,
      by rw [hnc2, neg_smul, neg_ne_zero, smul_ne_zero_iff]
         exact ⟨hdN_ne, norm_ne_zero_iff.mp (by rw [htr.norm_first]; exact one_ne_zero)⟩⟩
  obtain ⟨hca1, hca2⟩ := hex.2.2.2.2.2.2.2 hslant
  exact ⟨hopen, hne, fun t ht ↦ ⟨hex.1 t ht, hex.2.1 t ht, (hex.2.2.2.2.2.1 t ht).1,
    (hex.2.2.2.2.2.1 t ht).2, hex.2.2.2.2.2.2.1 t ht⟩, hnc_Ω,
    hca1 Ω (fun p hp ↦ ⟨hp.1, (hnc_Ω p hp).1⟩), hca2 Ω (fun p hp ↦ ⟨hp.1, (hnc_Ω p hp).2⟩)⟩

end AdaptedDarbouxExample

/-! ### 4. Inverse construction from common-base ruled pairs and round-trip equivalence -/

section Proposition5

/-- Plücker dual-vector curve `𝔸(t) = a(t) + ε (K(t) × a(t))` associated with a base curve
`K : ℝ → ℝ³` and ruling curve `a : ℝ → ℝ³`. -/
def prop5DualVec (K a : ℝ → ℝ³) (t : ℝ) : DualVec := mkDualVec (a t) ((K t).cross (a t))
/-- Definitional unfolding of `prop5DualVec`. -/
theorem prop5DualVec_def (K a : ℝ → ℝ³) (t : ℝ) :
    prop5DualVec K a t = mkDualVec (a t) ((K t).cross (a t)) := by rfl

@[simp, grind =] theorem dualVecFst_prop5DualVec (K a : ℝ → ℝ³) (t : ℝ) :
    dualVecFst (prop5DualVec K a t) = a t := by simp [prop5DualVec_def]
@[simp, grind =] theorem dualVecSnd_prop5DualVec (K a : ℝ → ℝ³) (t : ℝ) :
    dualVecSnd (prop5DualVec K a t) = (K t).cross (a t) := by simp [prop5DualVec_def]

/-- First hyper-dual curve `Γ₁(t) = 𝔸(t) + ε* 𝔸*(t)` in `𝔻₂` associated with two ruled surfaces
`Φ₁(t, u) = K(t) + u • a(t)` and `Φ₂(t, v) = K(t) + v • a*(t)` sharing base curve `K`. -/
def prop5Curve1 (K a aStar : ℝ → ℝ³) (t : ℝ) : HyperDualVec :=
  mkHyperDualVec (prop5DualVec K a t) (prop5DualVec K aStar t)
/-- Definitional unfolding of `prop5Curve1`. -/
theorem prop5Curve1_def (K a aStar : ℝ → ℝ³) (t : ℝ) :
    prop5Curve1 K a aStar t = mkHyperDualVec (prop5DualVec K a t) (prop5DualVec K aStar t) := by
  rfl

/-- Second hyper-dual curve `Γ₂(t) = 𝔸*(t) + ε* 𝔸(t)` in `𝔻₂` obtained by swapping the order of
the two common-base ruled surfaces. -/
def prop5Curve2 (K a aStar : ℝ → ℝ³) (t : ℝ) : HyperDualVec :=
  mkHyperDualVec (prop5DualVec K aStar t) (prop5DualVec K a t)
/-- Definitional unfolding of `prop5Curve2`. -/
theorem prop5Curve2_def (K a aStar : ℝ → ℝ³) (t : ℝ) :
    prop5Curve2 K a aStar t = mkHyperDualVec (prop5DualVec K aStar t) (prop5DualVec K a t) := by
  rfl

/-- Symmetry `prop5Curve2 K a aStar = prop5Curve1 K aStar a`. -/
theorem prop5Curve2_eq_prop5Curve1_swap (K a aStar : ℝ → ℝ³) :
    prop5Curve2 K a aStar = prop5Curve1 K aStar a := by rfl

@[simp, grind =] theorem hyperDualVecFst_prop5Curve1 (K a aStar : ℝ → ℝ³) (t : ℝ) :
    hyperDualVecFst (prop5Curve1 K a aStar t) = prop5DualVec K a t := by
  rw [prop5Curve1_def, hyperDualVecFst_mkHyperDualVec]
@[simp, grind =] theorem hyperDualVecSnd_prop5Curve1 (K a aStar : ℝ → ℝ³) (t : ℝ) :
    hyperDualVecSnd (prop5Curve1 K a aStar t) = prop5DualVec K aStar t := by
  rw [prop5Curve1_def, hyperDualVecSnd_mkHyperDualVec]
@[simp, grind =] theorem hdVec0_prop5Curve1 (K a aStar : ℝ → ℝ³) (t : ℝ) :
    hdVec0 (prop5Curve1 K a aStar t) = a t := by simp [prop5Curve1_def]
@[simp, grind =] theorem hdVec1_prop5Curve1 (K a aStar : ℝ → ℝ³) (t : ℝ) :
    hdVec1 (prop5Curve1 K a aStar t) = (K t).cross (a t) := by simp [prop5Curve1_def]
@[simp, grind =] theorem hdVec2_prop5Curve1 (K a aStar : ℝ → ℝ³) (t : ℝ) :
    hdVec2 (prop5Curve1 K a aStar t) = aStar t := by simp [prop5Curve1_def]
@[simp, grind =] theorem hdVec3_prop5Curve1 (K a aStar : ℝ → ℝ³) (t : ℝ) :
    hdVec3 (prop5Curve1 K a aStar t) = (K t).cross (aStar t) := by simp [prop5Curve1_def]

@[simp, grind =] theorem hyperDualVecFst_prop5Curve2 (K a aStar : ℝ → ℝ³) (t : ℝ) :
    hyperDualVecFst (prop5Curve2 K a aStar t) = prop5DualVec K aStar t := by
  rw [prop5Curve2_def, hyperDualVecFst_mkHyperDualVec]
@[simp, grind =] theorem hyperDualVecSnd_prop5Curve2 (K a aStar : ℝ → ℝ³) (t : ℝ) :
    hyperDualVecSnd (prop5Curve2 K a aStar t) = prop5DualVec K a t := by
  rw [prop5Curve2_def, hyperDualVecSnd_mkHyperDualVec]
@[simp, grind =] theorem hdVec0_prop5Curve2 (K a aStar : ℝ → ℝ³) (t : ℝ) :
    hdVec0 (prop5Curve2 K a aStar t) = aStar t := by simp [prop5Curve2_def]
@[simp, grind =] theorem hdVec1_prop5Curve2 (K a aStar : ℝ → ℝ³) (t : ℝ) :
    hdVec1 (prop5Curve2 K a aStar t) = (K t).cross (aStar t) := by simp [prop5Curve2_def]
@[simp, grind =] theorem hdVec2_prop5Curve2 (K a aStar : ℝ → ℝ³) (t : ℝ) :
    hdVec2 (prop5Curve2 K a aStar t) = a t := by simp [prop5Curve2_def]
@[simp, grind =] theorem hdVec3_prop5Curve2 (K a aStar : ℝ → ℝ³) (t : ℝ) :
    hdVec3 (prop5Curve2 K a aStar t) = (K t).cross (a t) := by simp [prop5Curve2_def]

/-- Exact characterization `prop5Curve1 K a aStar = prop5Curve2 K a aStar ↔ a = aStar`. -/
theorem prop5Curve1_eq_prop5Curve2_iff (K a aStar : ℝ → ℝ³) :
    prop5Curve1 K a aStar = prop5Curve2 K a aStar ↔ a = aStar := by
  refine ⟨fun h ↦ funext fun t ↦ ?_, fun h ↦ h ▸ rfl⟩
  simpa only [hdVec0_prop5Curve1, hdVec0_prop5Curve2] using congrArg hdVec0 (congrFun h t)

/-- Whenever `a ≠ aStar`, `prop5Curve1 K a aStar` and `prop5Curve2 K a aStar` are two distinct
curves in `𝔻₂`. -/
theorem prop5Curve1_ne_prop5Curve2 {K a aStar : ℝ → ℝ³} (hne : a ≠ aStar) :
    prop5Curve1 K a aStar ≠ prop5Curve2 K a aStar :=
  mt (prop5Curve1_eq_prop5Curve2_iff K a aStar).mp hne

/-- Whenever `‖a t‖ = 1`, `prop5DualVec K a t` lies on `unitDualSphereSet`. -/
theorem prop5DualVec_mem_unitDualSphereSet (K : ℝ → ℝ³) {a : ℝ → ℝ³} {t : ℝ} (ha : ‖a t‖ = 1) :
    prop5DualVec K a t ∈ unitDualSphereSet := by
  rw [mem_unitDualSphereSet_iff, isUnitDualVec_iff, dualVecFst_prop5DualVec,
    dualVecSnd_prop5DualVec]
  exact ⟨ha, EuclideanSpace.inner_cross_self (K t) (a t)⟩

/-- Whenever `‖a t‖ = 1`, the base point `K t` lies on the E. Study line of `prop5DualVec K a t`,
and that line coincides with the `t`-th ruling `{ K(t) + u • a(t) | u : ℝ }` of
`realRuledSurface K a`. -/
theorem baseCurve_mem_studyLine_prop5DualVec (K : ℝ → ℝ³) {a : ℝ → ℝ³} {t : ℝ} (ha : ‖a t‖ = 1) :
    let L := studyMapEquiv.symm ⟨prop5DualVec K a t, prop5DualVec_mem_unitDualSphereSet K ha⟩
    K t ∈ L.carrier ∧ L.dir = a t ∧
      L.carrier = {q : ℝ³ | ∃ u : ℝ, q = realRuledSurface K a t u} := by
  intro L
  have hdir : L.dir = a t := by simp [L]
  have hmem : K t ∈ L.carrier := by
    rw [studyMapEquiv_symm_carrier, dualVecFst_prop5DualVec, dualVecSnd_prop5DualVec]
    refine ⟨⟪a t, K t⟫, ?_⟩
    rw [EuclideanSpace.cross_cross_right, real_inner_self_eq_norm_sq, ha, one_pow, one_smul,
      sub_add_cancel]
  refine ⟨hmem, hdir, ?_⟩
  rw [L.carrier_eq_of_mem hmem, hdir]; ext q; simp [realRuledSurface_def]

/-- **Exact dual-angle identity for intersecting rulings.**
For every common base curve `K : ℝ → ℝ³` and arbitrary director curves `a, aStar : ℝ → ℝ³`,
`dualInner (prop5DualVec K a t) (prop5DualVec K aStar t)` is purely real and equals
`inl ⟪a t, aStar t⟫` (its `ε` part vanishes identically because both lines pass through `K t`). -/
theorem dualInner_prop5DualVec (K a aStar : ℝ → ℝ³) (t : ℝ) :
    dualInner (prop5DualVec K a t) (prop5DualVec K aStar t) = inl ⟪a t, aStar t⟫ := by
  refine TrivSqZeroExt.ext (by simp) ?_
  rw [snd_dualInner, dualVecFst_prop5DualVec, dualVecFst_prop5DualVec, dualVecSnd_prop5DualVec,
    dualVecSnd_prop5DualVec, TrivSqZeroExt.snd_inl, real_inner_comm (aStar t) ((K t).cross (a t)),
    ← EuclideanSpace.tripleProd_def, ← EuclideanSpace.tripleProd_def,
    EuclideanSpace.tripleProd_cyclic (aStar t), EuclideanSpace.tripleProd_cyclic (K t),
    EuclideanSpace.tripleProd_swap_last (a t) (K t) (aStar t)]
  ring

/-- Vanishing of the dual part of `dualInner (prop5DualVec K a t) (prop5DualVec K aStar t)`. -/
theorem snd_dualInner_prop5DualVec (K a aStar : ℝ → ℝ³) (t : ℝ) :
    (dualInner (prop5DualVec K a t) (prop5DualVec K aStar t)).snd = 0 := by
  rw [dualInner_prop5DualVec, TrivSqZeroExt.snd_inl]

/-- When `‖a t‖ = 1`, `‖aStar t‖ = 1`, and `⟪a t, aStar t⟫ = 0`, both `prop5Curve1 K a aStar t`
and `prop5Curve2 K a aStar t` lie on `unitHyperDualUnitSphereSet`. -/
theorem prop5Curves_mem_unitHyperDualUnitSphereSet (K : ℝ → ℝ³) {a aStar : ℝ → ℝ³} {t : ℝ}
    (ha : ‖a t‖ = 1) (haStar : ‖aStar t‖ = 1) (horth : ⟪a t, aStar t⟫ = 0) :
    prop5Curve1 K a aStar t ∈ unitHyperDualUnitSphereSet ∧
      prop5Curve2 K a aStar t ∈ unitHyperDualUnitSphereSet := by
  have hm1 : prop5Curve1 K a aStar t ∈ unitHyperDualUnitSphereSet := by
    rw [mem_unitHyperDualUnitSphereSet_iff, isUnitHyperDualUnitVec_iff_dualPair,
      hyperDualVecFst_prop5Curve1, hyperDualVecSnd_prop5Curve1, dualInner_prop5DualVec, horth]
    exact ⟨mem_unitDualSphereSet_iff.mp (prop5DualVec_mem_unitDualSphereSet K ha),
      mem_unitDualSphereSet_iff.mp (prop5DualVec_mem_unitDualSphereSet K haStar), rfl⟩
  have hm2 : prop5Curve2 K a aStar t ∈ unitHyperDualUnitSphereSet := by
    rw [prop5Curve2_eq_prop5Curve1_swap]
    have horth' : ⟪aStar t, a t⟫ = 0 := by rw [real_inner_comm, horth]
    rw [mem_unitHyperDualUnitSphereSet_iff, isUnitHyperDualUnitVec_iff_dualPair,
      hyperDualVecFst_prop5Curve1, hyperDualVecSnd_prop5Curve1, dualInner_prop5DualVec, horth']
    exact ⟨mem_unitDualSphereSet_iff.mp (prop5DualVec_mem_unitDualSphereSet K haStar),
      mem_unitDualSphereSet_iff.mp (prop5DualVec_mem_unitDualSphereSet K ha), rfl⟩
  exact ⟨hm1, hm2⟩

/-- Pointwise round-trip recovery `prop4BasePoint1 (prop5Curve1 K a aStar t) = K t` and
`prop4BasePoint2 (prop5Curve1 K a aStar t) = K t` for perpendicular unit rulings. -/
theorem prop4BasePoints_prop5Curve1 (K : ℝ → ℝ³) {a aStar : ℝ → ℝ³} {t : ℝ}
    (ha : ‖a t‖ = 1) (haStar : ‖aStar t‖ = 1) (horth : ⟪a t, aStar t⟫ = 0) :
    prop4BasePoint1 (prop5Curve1 K a aStar t) = K t ∧
      prop4BasePoint2 (prop5Curve1 K a aStar t) = K t := by
  have hm1 := (prop5Curves_mem_unitHyperDualUnitSphereSet K ha haStar horth).1
  have hcc1 : (a t).cross ((K t).cross (a t)) = K t - ⟪a t, K t⟫ • a t := by
    rw [EuclideanSpace.cross_cross_right, real_inner_self_eq_norm_sq, ha, one_pow, one_smul]
  have hcc2 : (aStar t).cross ((K t).cross (aStar t)) = K t - ⟪aStar t, K t⟫ • aStar t := by
    rw [EuclideanSpace.cross_cross_right, real_inner_self_eq_norm_sq, haStar, one_pow, one_smul]
  have hf : prop4ShiftF (prop5Curve1 K a aStar t) = ⟪a t, K t⟫ := by
    rw [prop4ShiftF_def, hdVec0_prop5Curve1, hdVec2_prop5Curve1, hdVec3_prop5Curve1, hcc2,
      inner_sub_left, real_inner_smul_left, real_inner_comm (a t) (aStar t), horth, mul_zero,
      sub_zero, real_inner_comm]
  have hp1 : prop4BasePoint1 (prop5Curve1 K a aStar t) = K t := by
    rw [prop4BasePoint1_def, hdVec0_prop5Curve1, hdVec1_prop5Curve1, hcc1, hf, sub_add_cancel]
  exact ⟨hp1, (prop4BasePoint1_eq_prop4BasePoint2 hm1).symm.trans hp1⟩

/-- **Inverse construction from two common-base ruled surfaces to hyper-dual curves.**
Given any base curve `K : ℝ → ℝ³` and director curves `a, aStar : ℝ → ℝ³`:
1. when `a ≠ aStar`, `prop5Curve1 K a aStar` and `prop5Curve2 K a aStar` are two distinct curves in
   `𝔻₂`;
2. when `‖a t‖ = 1` and `‖aStar t‖ = 1`, `prop5DualVec K a t` and `prop5DualVec K aStar t` lie on
   `unitDualSphereSet` and `K t` lies on both E. Study lines;
3. `dualInner (prop5DualVec K a t) (prop5DualVec K aStar t) = inl ⟪a t, aStar t⟫`. -/
theorem prop5_common_base_ruled_pair_to_hyperDual_curves (K a aStar : ℝ → ℝ³) :
    (a ≠ aStar → prop5Curve1 K a aStar ≠ prop5Curve2 K a aStar) ∧
      (∀ t, ‖a t‖ = 1 → ‖aStar t‖ = 1 →
        ∃ (h1 : prop5DualVec K a t ∈ unitDualSphereSet)
          (h2 : prop5DualVec K aStar t ∈ unitDualSphereSet),
          K t ∈ (studyMapEquiv.symm ⟨prop5DualVec K a t, h1⟩).carrier ∧
          K t ∈ (studyMapEquiv.symm ⟨prop5DualVec K aStar t, h2⟩).carrier) ∧
      (∀ t, dualInner (prop5DualVec K a t) (prop5DualVec K aStar t) = inl ⟪a t, aStar t⟫) :=
  ⟨prop5Curve1_ne_prop5Curve2, fun _ ha haStar ↦ ⟨prop5DualVec_mem_unitDualSphereSet K ha,
    prop5DualVec_mem_unitDualSphereSet K haStar, (baseCurve_mem_studyLine_prop5DualVec K ha).1,
    (baseCurve_mem_studyLine_prop5DualVec K haStar).1⟩, dualInner_prop5DualVec K a aStar⟩

/-- **Round-trip recovery of common-base perpendicular ruled surface pairs.**
Whenever `‖a t‖ = 1`, `‖aStar t‖ = 1`, and `⟪a t, aStar t⟫ = 0` for all `t`:
- both `prop5Curve1 K a aStar` and `prop5Curve2 K a aStar` take values in
  `unitHyperDualUnitSphereSet` (and are distinct);
- `prop4BaseCurve1`, `prop4Surface1`, and `prop4Surface2` applied to `prop5Curve1 K a aStar`
  recover `K`, `realRuledSurface K a`, and `realRuledSurface K aStar`;
- `prop4BaseCurve1`, `prop4Surface1`, and `prop4Surface2` applied to `prop5Curve2 K a aStar`
  recover `K`, `realRuledSurface K aStar`, and `realRuledSurface K a`. -/
theorem prop5_perp_unit_ruled_pair_roundTrip (K : ℝ → ℝ³) {a aStar : ℝ → ℝ³}
    (ha : ∀ t, ‖a t‖ = 1) (haStar : ∀ t, ‖aStar t‖ = 1) (horth : ∀ t, ⟪a t, aStar t⟫ = 0) :
    prop5Curve1 K a aStar ≠ prop5Curve2 K a aStar ∧
      (∀ t, prop5Curve1 K a aStar t ∈ unitHyperDualUnitSphereSet ∧
        prop5Curve2 K a aStar t ∈ unitHyperDualUnitSphereSet) ∧
      prop4BaseCurve1 (prop5Curve1 K a aStar) = K ∧
      prop4Surface1 (prop5Curve1 K a aStar) = realRuledSurface K a ∧
      prop4Surface2 (prop5Curve1 K a aStar) = realRuledSurface K aStar ∧
      prop4BaseCurve1 (prop5Curve2 K a aStar) = K ∧
      prop4Surface1 (prop5Curve2 K a aStar) = realRuledSurface K aStar ∧
      prop4Surface2 (prop5Curve2 K a aStar) = realRuledSurface K a := by
  have hne : a ≠ aStar := fun heq ↦ by
    have h0 := horth 0; rw [← heq, real_inner_self_eq_norm_sq, ha 0, one_pow] at h0
    exact one_ne_zero h0
  have hbase1 : prop4BaseCurve1 (prop5Curve1 K a aStar) = K :=
    funext fun t ↦ (prop4BasePoints_prop5Curve1 K (ha t) (haStar t) (horth t)).1
  have hbase1' : prop4BaseCurve2 (prop5Curve1 K a aStar) = K :=
    funext fun t ↦ (prop4BasePoints_prop5Curve1 K (ha t) (haStar t) (horth t)).2
  have horth' : ∀ t, ⟪aStar t, a t⟫ = 0 := fun t ↦ by rw [real_inner_comm, horth t]
  have hbase2 : prop4BaseCurve1 (prop5Curve2 K a aStar) = K := by
    rw [prop5Curve2_eq_prop5Curve1_swap]
    exact funext fun t ↦ (prop4BasePoints_prop5Curve1 K (haStar t) (ha t) (horth' t)).1
  have hbase2' : prop4BaseCurve2 (prop5Curve2 K a aStar) = K := by
    rw [prop5Curve2_eq_prop5Curve1_swap]
    exact funext fun t ↦ (prop4BasePoints_prop5Curve1 K (haStar t) (ha t) (horth' t)).2
  exact ⟨prop5Curve1_ne_prop5Curve2 hne,
    fun t ↦ prop5Curves_mem_unitHyperDualUnitSphereSet K (ha t) (haStar t) (horth t),
    hbase1, by rw [prop4Surface1_def, hbase1, funext (hdVec0_prop5Curve1 K a aStar)],
    by rw [prop4Surface2_def, hbase1', funext (hdVec2_prop5Curve1 K a aStar)],
    hbase2, by rw [prop4Surface1_def, hbase2, funext (hdVec0_prop5Curve2 K a aStar)],
    by rw [prop4Surface2_def, hbase2', funext (hdVec2_prop5Curve2 K a aStar)]⟩

/-- **Converse round-trip identity on `U𝕊²_{𝔻₂}`.**
Rebuilding the hyper-dual curve via `prop5Curve1` from `prop4BaseCurve1 Γ₂` and the perpendicular
unit rulings `hdVec0 (Γ₂ ·)` and `hdVec2 (Γ₂ ·)` recovers `Γ₂` identically. -/
theorem prop5Curve1_prop4BaseCurve1_eq_self {Γ₂ : ℝ → HyperDualVec}
    (hΓ₂ : ∀ t, Γ₂ t ∈ unitHyperDualUnitSphereSet) :
    prop5Curve1 (prop4BaseCurve1 Γ₂) (fun t ↦ hdVec0 (Γ₂ t)) (fun t ↦ hdVec2 (Γ₂ t)) = Γ₂ := by
  funext t
  obtain ⟨ha₀, ha₂, h01, _, h23, _⟩ :=
    isUnitHyperDualUnitVec_iff_four_components.mp (mem_unitHyperDualUnitSphereSet_iff.mp (hΓ₂ t))
  refine hyperDualVec_ext4 (by simp) ?_ (by simp) ?_
  · rw [hdVec1_prop5Curve1, prop4BaseCurve1_def, prop4BasePoint1_def,
      EuclideanSpace.cross_add_left, EuclideanSpace.cross_smul_left, EuclideanSpace.cross_self,
      smul_zero, add_zero, EuclideanSpace.cross_cross_left, real_inner_self_eq_norm_sq, ha₀,
      real_inner_comm (hdVec0 (Γ₂ t)) (hdVec1 (Γ₂ t)), h01]; simp
  · rw [hdVec3_prop5Curve1, prop4BaseCurve1_def, prop4BasePoint1_eq_prop4BasePoint2 (hΓ₂ t),
      prop4BasePoint2_def, EuclideanSpace.cross_add_left, EuclideanSpace.cross_smul_left,
      EuclideanSpace.cross_self, smul_zero, add_zero, EuclideanSpace.cross_cross_left,
      real_inner_self_eq_norm_sq, ha₂, real_inner_comm (hdVec2 (Γ₂ t)) (hdVec3 (Γ₂ t)), h23]; simp

/-- **Canonical two-way equivalence between curves on `U𝕊²_{𝔻₂}` and common-base perpendicular
unit-ruling curve triples `(K, (a, aStar))`.** -/
def unitSphereCurveEquivPerpRuledPair :
    {Γ₂ : ℝ → HyperDualVec // ∀ t, Γ₂ t ∈ unitHyperDualUnitSphereSet} ≃
      (ℝ → ℝ³) × {p : (ℝ → ℝ³) × (ℝ → ℝ³) // ∀ t, (p.1 t, p.2 t) ∈ unitTangentSphereSet} where
  toFun Γ₂ :=
    let hp := prop4_unitSphere_curve_ruled_pair Γ₂.2
    (prop4BaseCurve1 Γ₂.1,
      ⟨(fun t ↦ hdVec0 (Γ₂.1 t), fun t ↦ hdVec2 (Γ₂.1 t)), fun t ↦ by
        rw [mem_unitTangentSphereSet_iff]
        exact ⟨hp.2.2.2.1 t, hp.2.2.2.2.1 t, hp.2.2.2.2.2 t⟩⟩)
  invFun q :=
    ⟨prop5Curve1 q.1 q.2.1.1 q.2.1.2, fun t ↦ by
      obtain ⟨ha, haStar, horth⟩ := mem_unitTangentSphereSet_iff.mp (q.2.2 t)
      exact (prop5Curves_mem_unitHyperDualUnitSphereSet q.1 ha haStar horth).1⟩
  left_inv Γ₂ := Subtype.ext (prop5Curve1_prop4BaseCurve1_eq_self Γ₂.2)
  right_inv q := by
    have ha : ∀ t, ‖q.2.1.1 t‖ = 1 := fun t ↦ (mem_unitTangentSphereSet_iff.mp (q.2.2 t)).1
    have haStar : ∀ t, ‖q.2.1.2 t‖ = 1 :=
      fun t ↦ (mem_unitTangentSphereSet_iff.mp (q.2.2 t)).2.1
    have horth : ∀ t, ⟪q.2.1.1 t, q.2.1.2 t⟫ = 0 :=
      fun t ↦ (mem_unitTangentSphereSet_iff.mp (q.2.2 t)).2.2
    apply Prod.ext
    · exact (prop5_perp_unit_ruled_pair_roundTrip q.1 ha haStar horth).2.2.1
    · apply Subtype.ext; apply Prod.ext <;> ext t i <;> simp

end Proposition5

/-! ### 5. Circular helix ruled pair and verified counterexamples -/

section CircularHelixExampleAndErrata

/-- Dual unit tangent curve `𝔸(t) = t_K(t) + ε (K(t) × t_K(t))` of `helixCurve r c`. -/
def helixDualTangent (r c t : ℝ) : DualVec :=
  prop5DualVec (helixCurve r c) (helixUnitTangent r c) t
/-- Definitional unfolding of `helixDualTangent`. -/
theorem helixDualTangent_def (r c t : ℝ) :
    helixDualTangent r c t = prop5DualVec (helixCurve r c) (helixUnitTangent r c) t := by rfl

/-- Dual normal curve `𝔸*(t) = n_K(t) + ε (K(t) × n_K(t))` of `helixCurve r c`. -/
def helixDualNormal (r c t : ℝ) : DualVec := prop5DualVec (helixCurve r c) helixNormalVec t
/-- Definitional unfolding of `helixDualNormal`. -/
theorem helixDualNormal_def (r c t : ℝ) :
    helixDualNormal r c t = prop5DualVec (helixCurve r c) helixNormalVec t := by rfl

/-- First hyper-dual curve `Γ₁(t) = 𝔸(t) + ε* 𝔸*(t)` of `helixCurve r c`. -/
def helixHyperDualCurve1 (r c : ℝ) : ℝ → HyperDualVec :=
  prop5Curve1 (helixCurve r c) (helixUnitTangent r c) helixNormalVec
/-- Definitional unfolding of `helixHyperDualCurve1`. -/
theorem helixHyperDualCurve1_def (r c : ℝ) :
    helixHyperDualCurve1 r c =
      prop5Curve1 (helixCurve r c) (helixUnitTangent r c) helixNormalVec := by rfl

/-- Second hyper-dual curve `Γ₂(t) = 𝔸*(t) + ε* 𝔸(t)` of `helixCurve r c`. -/
def helixHyperDualCurve2 (r c : ℝ) : ℝ → HyperDualVec :=
  prop5Curve2 (helixCurve r c) (helixUnitTangent r c) helixNormalVec
/-- Definitional unfolding of `helixHyperDualCurve2`. -/
theorem helixHyperDualCurve2_def (r c : ℝ) :
    helixHyperDualCurve2 r c =
      prop5Curve2 (helixCurve r c) (helixUnitTangent r c) helixNormalVec := by rfl

/-- **Exact closed-form coordinate formula for `helixDualTangent r c t`.**
Note the factor `(√(r² + c²))⁻¹` and the minus sign in `-c * r * (cos t + t * sin t)`. -/
theorem helixDualTangent_eq (r c t : ℝ) :
    helixDualTangent r c t =
      mkDualVec (helixUnitTangent r c t)
        ((Real.sqrt (r ^ 2 + c ^ 2))⁻¹ •
          toLp 2 ![c * r * (Real.sin t - t * Real.cos t),
            -c * r * (Real.cos t + t * Real.sin t), r ^ 2]) := by
  rw [helixDualTangent_def, prop5DualVec_def, cross_helixCurve_helixUnitTangent]

/-- Factored coordinate formula for `helixDualTangent r c t` with scalar prefactor
`(√(r² + c²))⁻¹`. -/
theorem helixDualTangent_eq_smul (r c t : ℝ) :
    helixDualTangent r c t =
      (Real.sqrt (r ^ 2 + c ^ 2))⁻¹ •
        mkDualVec (toLp 2 ![-r * Real.sin t, r * Real.cos t, c])
          (toLp 2 ![c * r * (Real.sin t - t * Real.cos t),
            -c * r * (Real.cos t + t * Real.sin t), r ^ 2]) := by
  rw [helixDualTangent_eq, helixUnitTangent_def, smul_real_mkDualVec]

/-- **Exact closed-form coordinate formula for `helixDualNormal r c t`.** -/
theorem helixDualNormal_eq (r c t : ℝ) :
    helixDualNormal r c t =
      mkDualVec (helixNormalVec t) ((c * t) • toLp 2 ![Real.sin t, -Real.cos t, 0]) := by
  rw [helixDualNormal_def, prop5DualVec_def, cross_helixCurve_helixNormalVec]

/-- Whenever `r² + c² ≠ 0`, `helixDualTangent r c t` lies on `unitDualSphereSet`. -/
theorem helixDualTangent_mem_unitDualSphereSet {r c : ℝ} (hrc : r ^ 2 + c ^ 2 ≠ 0) (t : ℝ) :
    helixDualTangent r c t ∈ unitDualSphereSet :=
  prop5DualVec_mem_unitDualSphereSet (helixCurve r c) (norm_helixUnitTangent hrc t)

/-- For all `r, c, t ∈ ℝ`, `helixDualNormal r c t` lies on `unitDualSphereSet`. -/
theorem helixDualNormal_mem_unitDualSphereSet (r c t : ℝ) :
    helixDualNormal r c t ∈ unitDualSphereSet :=
  prop5DualVec_mem_unitDualSphereSet (helixCurve r c) (norm_helixNormalVec t)

/-- Distinctness `helixHyperDualCurve1 r c ≠ helixHyperDualCurve2 r c` for all `r, c ∈ ℝ`. -/
theorem helixHyperDualCurve1_ne_helixHyperDualCurve2 (r c : ℝ) :
    helixHyperDualCurve1 r c ≠ helixHyperDualCurve2 r c := by
  rw [helixHyperDualCurve1_def, helixHyperDualCurve2_def]
  refine prop5Curve1_ne_prop5Curve2 fun h ↦ ?_
  have h0 := congrArg (fun v : ℝ³ ↦ ofLp v 0) (congrFun h 0)
  simp [helixUnitTangent_def, helixNormalVec_def] at h0

/-- Global developability `IsDevelopableReal (helixCurve r c) (helixUnitTangent r c)` of the
circular-helix tangent surface `Φ₁` for all `r, c ∈ ℝ`. -/
theorem isDevelopableReal_helixTangentSurface (r c : ℝ) :
    IsDevelopableReal (helixCurve r c) (helixUnitTangent r c) := by
  rw [isDevelopableReal_def]; intro t; rw [isDevelopableRealAt_def]
  exact tripleProd_helixTangentSurface_eq_zero r c t

/-- **Circular helix common-base ruled-surface pair and hyper-dual sphere correspondence.**
Whenever `r² + c² ≠ 0` (in particular whenever `r ≠ 0` or `c ≠ 0`):
1. `helixHyperDualCurve1 r c` and `helixHyperDualCurve2 r c` are distinct curves lying in
   `unitHyperDualUnitSphereSet`;
2. the tangent surface `helixTangentSurface r c` is globally developable (`IsDevelopableReal`);
3. applying `prop4BaseCurve1`, `prop4Surface1`, and `prop4Surface2` to `helixHyperDualCurve1 r c`
   recovers `helixCurve r c`, `helixTangentSurface r c`, and `helixNormalSurface r c`. -/
theorem example3_circular_helix_ruled_pair {r c : ℝ} (hrc : r ^ 2 + c ^ 2 ≠ 0) :
    helixHyperDualCurve1 r c ≠ helixHyperDualCurve2 r c ∧
      (∀ t, helixHyperDualCurve1 r c t ∈ unitHyperDualUnitSphereSet ∧
        helixHyperDualCurve2 r c t ∈ unitHyperDualUnitSphereSet) ∧
      IsDevelopableReal (helixCurve r c) (helixUnitTangent r c) ∧
      prop4BaseCurve1 (helixHyperDualCurve1 r c) = helixCurve r c ∧
      (∀ t u, prop4Surface1 (helixHyperDualCurve1 r c) t u =
        helixTangentSurface r c (toLp 2 ![t, u])) ∧
      (∀ t v, prop4Surface2 (helixHyperDualCurve1 r c) t v =
        helixNormalSurface r c (toLp 2 ![t, v])) := by
  have hrt := prop5_perp_unit_ruled_pair_roundTrip (helixCurve r c)
    (norm_helixUnitTangent hrc) norm_helixNormalVec (inner_helixUnitTangent_helixNormalVec r c)
  refine ⟨helixHyperDualCurve1_ne_helixHyperDualCurve2 r c, ?_,
    isDevelopableReal_helixTangentSurface r c, ?_, ?_, ?_⟩
  · intro t; rw [helixHyperDualCurve1_def, helixHyperDualCurve2_def]; exact hrt.2.1 t
  · rw [helixHyperDualCurve1_def]; exact hrt.2.2.1
  · intro t u; rw [helixHyperDualCurve1_def, hrt.2.2.2.1, realRuledSurface_def,
      helixTangentSurface_def, ruledSurfaceParam_toLp]
  · intro t v; rw [helixHyperDualCurve1_def, hrt.2.2.2.2.1, realRuledSurface_def,
      helixNormalSurface_def, ruledSurfaceParam_toLp]

/-- Specialized benchmark at `r = 1, c = 1` for the circular helix ruled-surface pair. -/
theorem example3_circular_helix_one_one :
    helixHyperDualCurve1 1 1 ≠ helixHyperDualCurve2 1 1 ∧
      (∀ t, helixHyperDualCurve1 1 1 t ∈ unitHyperDualUnitSphereSet ∧
        helixHyperDualCurve2 1 1 t ∈ unitHyperDualUnitSphereSet) ∧
      IsDevelopableReal (helixCurve 1 1) (helixUnitTangent 1 1) ∧
      prop4BaseCurve1 (helixHyperDualCurve1 1 1) = helixCurve 1 1 ∧
      (∀ t u, prop4Surface1 (helixHyperDualCurve1 1 1) t u =
        helixTangentSurface 1 1 (toLp 2 ![t, u])) ∧
      (∀ t v, prop4Surface2 (helixHyperDualCurve1 1 1) t v =
        helixNormalSurface 1 1 (toLp 2 ![t, v])) :=
  example3_circular_helix_ruled_pair (by norm_num)

/-- Pointwise non-developability `¬ IsDevelopableRealAt (helixCurve r c) helixNormalVec t` of the
circular-helix normal surface (right helicoid) for every `r : ℝ`, `c ≠ 0`, and `t : ℝ`. -/
theorem not_isDevelopableRealAt_helixNormalSurface (r : ℝ) {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    ¬ IsDevelopableRealAt (helixCurve r c) helixNormalVec t := by
  rw [isDevelopableRealAt_def, tripleProd_helixNormalSurface_eq]; exact hc

/-- **Counterexample to developability of the circular-helix normal surface `Φ₂`.**
For every `r : ℝ` and `c ≠ 0` (including every nonzero parameter pair `(r, c)`), the right helicoid
`Φ₂(t, v) = K(t) + v • n_K(t)` is not developable (`¬ IsDevelopableReal (helixCurve r c)
helixNormalVec`), and its Gaussian curvature is strictly negative at every point `(t, v)`. -/
theorem erratum_example_3_helicoid_not_developable (r : ℝ) {c : ℝ} (hc : c ≠ 0) :
    ¬ IsDevelopableReal (helixCurve r c) helixNormalVec ∧
      ∀ t v, ParametricSurface.gaussCurvature (helixNormalSurface r c) (toLp 2 ![t, v]) < 0 :=
  ⟨fun h ↦ not_isDevelopableRealAt_helixNormalSurface r hc 0 ((isDevelopableReal_def _ _).mp h 0),
    fun t v ↦ (gaussCurvature_helixNormalSurface_neg hc t v).2⟩

/-- Concrete `r = 1, c = 1` counterexample for the right helicoid `helixNormalSurface 1 1`:
`¬ IsDevelopableRealAt (helixCurve 1 1) helixNormalVec 0`,
`¬ IsDevelopableReal (helixCurve 1 1) helixNormalVec`, and strictly negative Gaussian curvature
everywhere (with `gaussCurvature = -1 / 4 < 0` at `(0, 0)`). -/
theorem erratum_example_3_helicoid_one_one_counterexample :
    ¬ IsDevelopableRealAt (helixCurve 1 1) helixNormalVec 0 ∧
      ¬ IsDevelopableReal (helixCurve 1 1) helixNormalVec ∧
      ParametricSurface.gaussCurvature (helixNormalSurface 1 1) (toLp 2 ![0, 0]) = -1 / 4 ∧
      ∀ t v, ParametricSurface.gaussCurvature (helixNormalSurface 1 1) (toLp 2 ![t, v]) < 0 := by
  have hc : (1 : ℝ) ≠ 0 := one_ne_zero
  have hK0 := (gaussCurvature_helixNormalSurface_neg (r := 1) hc 0 0).1
  exact ⟨not_isDevelopableRealAt_helixNormalSurface 1 hc 0,
    (erratum_example_3_helicoid_not_developable 1 hc).1, by rw [hK0]; norm_num,
    (erratum_example_3_helicoid_not_developable 1 hc).2⟩

/-- Verbatim printed dual-tangent expression from the circular-helix example, carrying prefactor
`(r² + c²)⁻¹` instead of `(√(r² + c²))⁻¹` and `+c * r * (cos t + t * sin t)` instead of
`-c * r * (cos t + t * sin t)` in the second dual coordinate. -/
def printedHelixDualTangent (r c t : ℝ) : DualVec :=
  mkDualVec ((r ^ 2 + c ^ 2)⁻¹ • toLp 2 ![-r * Real.sin t, r * Real.cos t, c])
    ((r ^ 2 + c ^ 2)⁻¹ • toLp 2 ![c * r * (Real.sin t - t * Real.cos t),
      c * r * (Real.cos t + t * Real.sin t), r ^ 2])

/-- Definitional unfolding of `printedHelixDualTangent`. -/
theorem printedHelixDualTangent_def (r c t : ℝ) :
    printedHelixDualTangent r c t =
      mkDualVec ((r ^ 2 + c ^ 2)⁻¹ • toLp 2 ![-r * Real.sin t, r * Real.cos t, c])
        ((r ^ 2 + c ^ 2)⁻¹ • toLp 2 ![c * r * (Real.sin t - t * Real.cos t),
          c * r * (Real.cos t + t * Real.sin t), r ^ 2]) := by rfl

/-- At `t = 0`, the inner product between the real and dual parts of
`printedHelixDualTangent r c 0` equals `2 * c * r ^ 2 / (r ^ 2 + c ^ 2) ^ 2`. -/
theorem inner_printedHelixDualTangent_zero (r c : ℝ) :
    ⟪dualVecFst (printedHelixDualTangent r c 0),
      dualVecSnd (printedHelixDualTangent r c 0)⟫ =
      2 * c * r ^ 2 / (r ^ 2 + c ^ 2) ^ 2 := by
  rw [printedHelixDualTangent_def, dualVecFst_mkDualVec, dualVecSnd_mkDualVec,
    real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct_comm, ofLp_toLp, ofLp_toLp, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]
  rw [Real.sin_zero, Real.cos_zero, div_eq_mul_inv, ← inv_pow]
  ring

/-- Euclidean norm `(√(r² + c²))⁻¹` of the real part of `printedHelixDualTangent r c t` whenever
`r² + c² ≠ 0`. -/
theorem norm_dualVecFst_printedHelixDualTangent {r c : ℝ} (hrc : r ^ 2 + c ^ 2 ≠ 0) (t : ℝ) :
    ‖dualVecFst (printedHelixDualTangent r c t)‖ = (Real.sqrt (r ^ 2 + c ^ 2))⁻¹ := by
  have hpos : 0 < r ^ 2 + c ^ 2 := lt_of_le_of_ne (by positivity) hrc.symm
  have hv_norm : ‖(toLp 2 ![-r * Real.sin t, r * Real.cos t, c] : ℝ³)‖ =
      Real.sqrt (r ^ 2 + c ^ 2) := by rw [← deriv_helixCurve, norm_deriv_helixCurve]
  rw [printedHelixDualTangent_def, dualVecFst_mkDualVec, norm_smul, hv_norm, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hpos)]
  have hsq : r ^ 2 + c ^ 2 = Real.sqrt (r ^ 2 + c ^ 2) * Real.sqrt (r ^ 2 + c ^ 2) :=
    (Real.mul_self_sqrt hpos.le).symm
  have hs0 : Real.sqrt (r ^ 2 + c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  nth_rw 1 [hsq]; field_simp [hs0]

/-- At `r = 1, c = 1`, the real part of `printedHelixDualTangent 1 1 t` has norm `(√2)⁻¹ ≠ 1` for
every `t ∈ ℝ`. -/
theorem norm_dualVecFst_printedHelixDualTangent_one_one_ne_one (t : ℝ) :
    ‖dualVecFst (printedHelixDualTangent 1 1 t)‖ ≠ 1 := by
  rw [norm_dualVecFst_printedHelixDualTangent (by norm_num) t]
  intro h1
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) (inv_eq_one.mp h1)
  rw [Real.sq_sqrt (by positivity)] at hsq
  norm_num at hsq

/-- **Counterexample to unit-dual-sphere membership of `printedHelixDualTangent`.**
For all nonzero real parameters `r ≠ 0` and `c ≠ 0`:
1. `⟪dualVecFst (printedHelixDualTangent r c 0), dualVecSnd (printedHelixDualTangent r c 0)⟫ =
   2 * c * r ^ 2 / (r ^ 2 + c ^ 2) ^ 2 ≠ 0`;
2. `printedHelixDualTangent r c 0 ∉ unitDualSphereSet` (and hence differs from
   `helixDualTangent r c 0`, which lies in `unitDualSphereSet`);
3. at `r = 1, c = 1`, `‖dualVecFst (printedHelixDualTangent 1 1 t)‖ ≠ 1` for every `t ∈ ℝ` as
   well. -/
theorem erratum_example_3_printed_dual_tangent_not_unit {r c : ℝ} (hr : r ≠ 0) (hc : c ≠ 0) :
    ⟪dualVecFst (printedHelixDualTangent r c 0),
        dualVecSnd (printedHelixDualTangent r c 0)⟫ =
        2 * c * r ^ 2 / (r ^ 2 + c ^ 2) ^ 2 ∧
      2 * c * r ^ 2 / (r ^ 2 + c ^ 2) ^ 2 ≠ 0 ∧
      printedHelixDualTangent r c 0 ∉ unitDualSphereSet ∧
      printedHelixDualTangent r c 0 ≠ helixDualTangent r c 0 ∧
      ∀ t, ‖dualVecFst (printedHelixDualTangent 1 1 t)‖ ≠ 1 := by
  have hrc_pos : 0 < r ^ 2 + c ^ 2 := add_pos (sq_pos_of_ne_zero hr) (sq_pos_of_ne_zero hc)
  have hdiv_ne : 2 * c * r ^ 2 / (r ^ 2 + c ^ 2) ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) (pow_ne_zero 2 hr))
      (pow_ne_zero 2 hrc_pos.ne')
  have hnot_mem : printedHelixDualTangent r c 0 ∉ unitDualSphereSet := by
    rw [mem_unitDualSphereSet_iff, isUnitDualVec_iff, inner_printedHelixDualTangent_zero]
    exact fun ⟨_, h0⟩ ↦ hdiv_ne h0
  have htrue_mem : helixDualTangent r c 0 ∈ unitDualSphereSet :=
    helixDualTangent_mem_unitDualSphereSet hrc_pos.ne' 0
  exact ⟨inner_printedHelixDualTangent_zero r c, hdiv_ne, hnot_mem,
    fun heq ↦ hnot_mem (heq ▸ htrue_mem),
    norm_dualVecFst_printedHelixDualTangent_one_one_ne_one⟩

end CircularHelixExampleAndErrata

end Papers.arxiv_2412_01727
