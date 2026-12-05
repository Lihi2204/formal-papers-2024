module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elliott Ginder, Karel Svadlenka, Takuma
   Muramatsu, "Approximation and application of minimizing movements for surface PDE",
   arXiv:2409.03139 (v1), https://arxiv.org/abs/2409.03139v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Foundational Definitions for Surface PDE Minimizing Movements and the Closest Point Method

This module develops the shared continuous and time-discrete carriers used to formalize the
combination of the Closest Point Method (CPM) and minimizing movements (MM) for partial
differential equations on smooth boundaryless surfaces, verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_03139.extrinsicSurfaceGrad`: extrinsic surface gradient
  `∇ u x - ⟪n, ∇ u x⟫_ℝ • n` projecting out the normal component of an ambient gradient.
- `Papers.arxiv_2409_03139.IsClosestPointMap`: metric closest-point selection predicate for a
  subset `S` of a pseudo-metric space, together with existence on closed nonempty subsets of
  proper spaces (`exists_isClosestPointMap`).
- `Papers.arxiv_2409_03139.sphereClosestPointSub` and
  `Papers.arxiv_2409_03139.sphereClosestPoint`: explicit closest-point map onto the unit sphere
  `Metric.sphere 0 1` sending `x ≠ 0` to `‖x‖⁻¹ • x` and `0` to a chosen basepoint `p₀`.
- `Papers.arxiv_2409_03139.SolvesSurfaceHeat` and
  `Papers.arxiv_2409_03139.SolvesSurfaceWave`: classical solution predicates for the continuous
  heat and wave equations driven by `TauCeti.Manifold.laplaceBeltrami` on a `C²` Riemannian
  manifold.
- `Papers.arxiv_2409_03139.surfaceHeatStep`, `Papers.arxiv_2409_03139.surfaceWaveStep`,
  `Papers.arxiv_2409_03139.surfaceWaveGhost`, `Papers.arxiv_2409_03139.cpmHeatExtStep`,
  `Papers.arxiv_2409_03139.cpmWaveExtStep`, and `Papers.arxiv_2409_03139.cpmWaveExtGhost`:
  explicit intrinsic and ambient CPM time-stepping operators.
- `Papers.arxiv_2409_03139.continuousBand`, `Papers.arxiv_2409_03139.cpmBandwidth`,
  `Papers.arxiv_2409_03139.cpmHeatMMFunctional`, and
  `Papers.arxiv_2409_03139.cpmWaveMMFunctional`: continuous narrow-band domain, polynomial
  interpolation bandwidth `λ`, and continuous CPM minimizing-movement functionals.

## Source correspondence

All declarations correspond to `arXiv:2409.03139v1` (`main.tex`):
- Extrinsic surface gradient `\label{SG}` (`main.tex:92-95`): `extrinsicSurfaceGrad`,
  `inner_extrinsicSurfaceGrad_self_of_norm_eq_one`, `extrinsicSurfaceGrad_eq_gradient_iff`.
- Closest-point map and unit-sphere radial projection `\label{CPF}` (`main.tex:100-112`):
  `IsClosestPointMap`, `exists_isClosestPointMap`, `sphereClosestPointSub`, `sphereClosestPoint`,
  `isClosestPointMap_sphereClosestPoint`.
- Surface heat and wave PDEs `\label{spde}`, `\label{spde2}` (`main.tex:200-212`):
  `SolvesSurfaceHeat`, `SolvesSurfaceWave`, `solvesSurfaceHeat_const`, `solvesSurfaceWave_const`.
- Explicit intrinsic and CPM-extended time discretizations `\label{heat_cpm}`,
  `\label{wave_cpm_ext}` (`main.tex:217-250`): `surfaceHeatStep`,
  `surfaceWaveStep`, `surfaceWaveGhost`, `cpmHeatExtStep`, `cpmWaveExtStep`, `cpmWaveExtGhost`.
- Continuous CPM-MM functionals `\label{mmheat}`, `\label{mmwave}` (`main.tex:271-279`):
  `cpmHeatMMFunctional`, `cpmWaveMMFunctional`.
- Continuous narrow band `\label{getband_cont}` (`main.tex:415-417`) and bandwidth formula
  `\label{lambda}` (`main.tex:428-432, 2294`): `continuousBand`, `cpmBandwidth`,
  `cpmBandwidth_three_three`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2409_03139

open Bundle MeasureTheory
open scoped Gradient InnerProductSpace Laplacian Manifold

/-! ### Extrinsic surface gradient -/

section ExtrinsicSurfaceGrad

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The extrinsic surface gradient `∇ u x - ⟪n, ∇ u x⟫_ℝ • n` of a scalar function `u : F → ℝ`
at `x : F` relative to a normal vector `n : F`. -/
def extrinsicSurfaceGrad (n : F) (u : F → ℝ) (x : F) : F :=
  ∇ u x - ⟪n, ∇ u x⟫_ℝ • n

theorem extrinsicSurfaceGrad_def (n : F) (u : F → ℝ) (x : F) :
    extrinsicSurfaceGrad n u x = ∇ u x - ⟪n, ∇ u x⟫_ℝ • n := by
  rfl

@[simp]
theorem extrinsicSurfaceGrad_zero_left (u : F → ℝ) (x : F) :
    extrinsicSurfaceGrad (0 : F) u x = ∇ u x := by
  simp [extrinsicSurfaceGrad]

/-- When `n` has unit norm, the extrinsic surface gradient `extrinsicSurfaceGrad n u x` is
orthogonal to `n`. -/
theorem inner_extrinsicSurfaceGrad_self_of_norm_eq_one {n : F} (hn : ‖n‖ = 1)
    (u : F → ℝ) (x : F) :
    ⟪n, extrinsicSurfaceGrad n u x⟫_ℝ = 0 := by
  rw [extrinsicSurfaceGrad_def, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hn, one_pow, mul_one, sub_self]

/-- When `n` has unit norm, the extrinsic surface gradient coincides with the ambient gradient
`∇ u x` if and only if `∇ u x` is orthogonal to `n`. -/
theorem extrinsicSurfaceGrad_eq_gradient_iff {n : F} (hn : ‖n‖ = 1) (u : F → ℝ) (x : F) :
    extrinsicSurfaceGrad n u x = ∇ u x ↔ ⟪n, ∇ u x⟫_ℝ = 0 := by
  have hn₀ : n ≠ 0 := by
    intro h0
    simp [h0] at hn
  rw [extrinsicSurfaceGrad_def, sub_eq_self, smul_eq_zero, or_iff_left hn₀]

end ExtrinsicSurfaceGrad

/-! ### Metric closest-point maps and the unit sphere -/

section ClosestPointMap

/-- A map `c : X → X` is a closest-point map onto `S ⊆ X` if every image `c x` belongs to `S`
and minimizes the distance from `x` among all points of `S`. -/
def IsClosestPointMap {X : Type*} [PseudoMetricSpace X] (S : Set X) (c : X → X) : Prop :=
  ∀ x, c x ∈ S ∧ ∀ y ∈ S, dist x (c x) ≤ dist x y

theorem isClosestPointMap_def {X : Type*} [PseudoMetricSpace X] (S : Set X) (c : X → X) :
    IsClosestPointMap S c ↔ ∀ x, c x ∈ S ∧ ∀ y ∈ S, dist x (c x) ≤ dist x y := by
  rfl

/-- Every value of a closest-point map `c` for `S` belongs to `S`. -/
theorem IsClosestPointMap.mem {X : Type*} [PseudoMetricSpace X] {S : Set X} {c : X → X}
    (hc : IsClosestPointMap S c) (x : X) : c x ∈ S :=
  (hc x).1

/-- A closest-point map `c` for `S` realizes a minimal distance from `x` to any point of `S`. -/
theorem IsClosestPointMap.dist_le {X : Type*} [PseudoMetricSpace X] {S : Set X} {c : X → X}
    (hc : IsClosestPointMap S c) (x : X) {y : X} (hy : y ∈ S) :
    dist x (c x) ≤ dist x y :=
  (hc x).2 y hy

/-- Normed-group form of the closest-point optimality inequality `‖x - c x‖ ≤ ‖x - y‖` for
`y ∈ S`. -/
theorem IsClosestPointMap.norm_sub_le {F : Type*} [SeminormedAddCommGroup F] {S : Set F}
    {c : F → F} (hc : IsClosestPointMap S c) (x : F) {y : F} (hy : y ∈ S) :
    ‖x - c x‖ ≤ ‖x - y‖ := by
  simpa only [dist_eq_norm] using hc.dist_le x hy

/-- In a metric space, any closest-point map onto `S` fixes every point of `S`. -/
theorem IsClosestPointMap.eq_self_of_mem {X : Type*} [MetricSpace X] {S : Set X} {c : X → X}
    (hc : IsClosestPointMap S c) {x : X} (hx : x ∈ S) :
    c x = x := by
  have h := hc.dist_le x hx
  rw [dist_self] at h
  exact (dist_eq_zero.mp (le_antisymm h dist_nonneg)).symm

/-- For any closest-point map `c` onto `S`, the distance `dist x (c x)` equals the metric infimum
distance `Metric.infDist x S` (where `c x ∈ S` witnesses that `S` is nonempty). -/
theorem IsClosestPointMap.dist_eq_infDist {X : Type*} [PseudoMetricSpace X] {S : Set X}
    {c : X → X} (hc : IsClosestPointMap S c) (x : X) :
    dist x (c x) = Metric.infDist x S :=
  le_antisymm
    ((Metric.le_infDist ⟨c x, hc.mem x⟩).mpr fun _ hy ↦ hc.dist_le x hy)
    (Metric.infDist_le_dist_of_mem (hc.mem x))

/-- Every nonempty closed subset of a proper metric space admits a closest-point map. -/
theorem exists_isClosestPointMap {X : Type*} [MetricSpace X] [ProperSpace X] {S : Set X}
    (hS : IsClosed S) (hne : S.Nonempty) :
    ∃ c : X → X, IsClosestPointMap S c := by
  have hex : ∀ x : X, ∃ y ∈ S, Metric.infDist x S = dist x y :=
    fun x ↦ hS.exists_infDist_eq_dist hne x
  refine ⟨fun x ↦ (hex x).choose, fun x ↦ ?_⟩
  obtain ⟨hyS, hydist⟩ := (hex x).choose_spec
  exact ⟨hyS, fun y hy ↦ hydist ▸ Metric.infDist_le_dist_of_mem hy⟩

end ClosestPointMap

section SphereClosestPoint

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Normalizing any nonzero vector `x : F` by `‖x‖⁻¹` produces a point on the unit sphere
`Metric.sphere 0 1`. -/
theorem norm_inv_smul_mem_sphere {x : F} (hx : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ Metric.sphere (0 : F) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Closest-point retraction from `F` onto the subtype `Metric.sphere (0 : F) 1`, sending every
nonzero `x : F` to `‖x‖⁻¹ • x` and sending the origin `0` to the chosen basepoint `p₀`. -/
def sphereClosestPointSub (p₀ : Metric.sphere (0 : F) 1) (x : F) : Metric.sphere (0 : F) 1 := by
  classical
  exact if hx : x ≠ 0 then ⟨‖x‖⁻¹ • x, norm_inv_smul_mem_sphere hx⟩ else p₀

/-- Ambient closest-point map `F → F` onto the unit sphere `Metric.sphere (0 : F) 1`, sending
`x ≠ 0` to `‖x‖⁻¹ • x` and `0` to `p₀`. -/
def sphereClosestPoint (p₀ : Metric.sphere (0 : F) 1) (x : F) : F :=
  (sphereClosestPointSub p₀ x : F)

theorem sphereClosestPoint_def (p₀ : Metric.sphere (0 : F) 1) (x : F) :
    sphereClosestPoint p₀ x = (sphereClosestPointSub p₀ x : F) := by
  rfl

/-- Evaluation of `sphereClosestPointSub` at a nonzero vector `x ≠ 0`. -/
theorem sphereClosestPointSub_of_ne_zero (p₀ : Metric.sphere (0 : F) 1) {x : F} (hx : x ≠ 0) :
    sphereClosestPointSub p₀ x = ⟨‖x‖⁻¹ • x, norm_inv_smul_mem_sphere hx⟩ := by
  simp [sphereClosestPointSub, hx]

@[simp]
theorem sphereClosestPointSub_zero (p₀ : Metric.sphere (0 : F) 1) :
    sphereClosestPointSub p₀ 0 = p₀ := by
  simp [sphereClosestPointSub]

@[simp]
theorem sphereClosestPointSub_coe (p₀ p : Metric.sphere (0 : F) 1) :
    sphereClosestPointSub p₀ (p : F) = p := by
  have hpnorm : ‖(p : F)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hp0 : (p : F) ≠ 0 := by
    intro h0
    simp [h0] at hpnorm
  ext
  simp [sphereClosestPointSub_of_ne_zero p₀ hp0, hpnorm]

/-- Evaluation of `sphereClosestPoint` at a nonzero vector `x ≠ 0`. -/
theorem sphereClosestPoint_of_ne_zero (p₀ : Metric.sphere (0 : F) 1) {x : F} (hx : x ≠ 0) :
    sphereClosestPoint p₀ x = ‖x‖⁻¹ • x := by
  rw [sphereClosestPoint_def, sphereClosestPointSub_of_ne_zero p₀ hx]

@[simp]
theorem sphereClosestPoint_zero (p₀ : Metric.sphere (0 : F) 1) :
    sphereClosestPoint p₀ 0 = (p₀ : F) := by
  rw [sphereClosestPoint_def, sphereClosestPointSub_zero]

@[simp]
theorem norm_sphereClosestPoint (p₀ : Metric.sphere (0 : F) 1) (x : F) :
    ‖sphereClosestPoint p₀ x‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (sphereClosestPointSub p₀ x).2

/-- Every image of `sphereClosestPoint p₀` lies on the unit sphere `Metric.sphere (0 : F) 1`. -/
theorem sphereClosestPoint_mem_sphere (p₀ : Metric.sphere (0 : F) 1) (x : F) :
    sphereClosestPoint p₀ x ∈ Metric.sphere (0 : F) 1 :=
  (sphereClosestPointSub p₀ x).2

/-- `sphereClosestPoint p₀` fixes every point on the unit sphere `Metric.sphere (0 : F) 1`. -/
theorem sphereClosestPoint_eq_self_of_mem (p₀ : Metric.sphere (0 : F) 1) {x : F}
    (hx : x ∈ Metric.sphere (0 : F) 1) :
    sphereClosestPoint p₀ x = x := by
  simpa only [sphereClosestPoint_def] using
    congrArg Subtype.val (sphereClosestPointSub_coe p₀ ⟨x, hx⟩)

/-- For any nonzero vector `x`, the displacement `x - sphereClosestPoint p₀ x` is radially
collinear with `sphereClosestPoint p₀ x` with scalar factor `‖x‖ - 1`. -/
theorem sub_sphereClosestPoint_eq_smul (p₀ : Metric.sphere (0 : F) 1) {x : F} (hx : x ≠ 0) :
    x - sphereClosestPoint p₀ x = (‖x‖ - 1) • sphereClosestPoint p₀ x := by
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [sphereClosestPoint_of_ne_zero p₀ hx, sub_smul, one_smul, smul_smul,
    mul_inv_cancel₀ hnorm, one_smul]

/-- The Euclidean distance from any point `x : F` to `sphereClosestPoint p₀ x` is `|‖x‖ - 1|`. -/
@[simp]
theorem norm_sub_sphereClosestPoint (p₀ : Metric.sphere (0 : F) 1) (x : F) :
    ‖x - sphereClosestPoint p₀ x‖ = |‖x‖ - 1| := by
  by_cases hx : x = 0
  · subst hx
    simp [mem_sphere_zero_iff_norm.mp p₀.2]
  · rw [sub_sphereClosestPoint_eq_smul p₀ hx, norm_smul, Real.norm_eq_abs,
      norm_sphereClosestPoint, mul_one]

/-- For every choice of origin basepoint `p₀`, `sphereClosestPoint p₀` is a valid closest-point
map onto the unit sphere `Metric.sphere (0 : F) 1`. -/
theorem isClosestPointMap_sphereClosestPoint (p₀ : Metric.sphere (0 : F) 1) :
    IsClosestPointMap (Metric.sphere (0 : F) 1) (sphereClosestPoint p₀) := by
  refine fun x ↦ ⟨sphereClosestPoint_mem_sphere p₀ x, fun y hy ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, norm_sub_sphereClosestPoint]
  have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
  simpa only [hy1] using abs_norm_sub_norm_le x y

end SphereClosestPoint

/-! ### Continuous surface heat and wave PDEs -/

section SurfacePDE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Classical solution predicate for the continuous surface heat equation `u_t = α Δ_S u` on a
boundaryless `C²` Riemannian manifold `M` with initial data `f` at `t = 0`. -/
def SolvesSurfaceHeat (α : ℝ) (f : M → ℝ) (u : ℝ → M → ℝ) : Prop :=
  (∀ t > 0, ContMDiff I 𝓘(ℝ) 2 (u t)) ∧
    (∀ p, u 0 p = f p) ∧
    ∀ t > 0, ∀ p, HasDerivAt (fun s ↦ u s p) (α * TauCeti.Manifold.laplaceBeltrami I (u t) p) t

theorem solvesSurfaceHeat_def (α : ℝ) (f : M → ℝ) (u : ℝ → M → ℝ) :
    SolvesSurfaceHeat I α f u ↔
      (∀ t > 0, ContMDiff I 𝓘(ℝ) 2 (u t)) ∧
        (∀ p, u 0 p = f p) ∧
        ∀ t > 0, ∀ p,
          HasDerivAt (fun s ↦ u s p) (α * TauCeti.Manifold.laplaceBeltrami I (u t) p) t := by
  rfl

/-- Classical solution predicate for the continuous surface wave equation `u_{tt} = α Δ_S u` on a
boundaryless `C²` Riemannian manifold `M` with initial displacement `f` and initial velocity `V₀`
at `t = 0`. -/
def SolvesSurfaceWave (α : ℝ) (f V₀ : M → ℝ) (u : ℝ → M → ℝ) : Prop :=
  (∀ t > 0, ContMDiff I 𝓘(ℝ) 2 (u t)) ∧
    (∀ p, u 0 p = f p) ∧
    (∀ p, HasDerivAt (fun s ↦ u s p) (V₀ p) 0) ∧
    (∀ p, DifferentiableOn ℝ (fun s ↦ u s p) (Set.Ioi 0)) ∧
    ∀ t > 0, ∀ p,
      HasDerivAt (fun s ↦ deriv (fun r ↦ u r p) s)
        (α * TauCeti.Manifold.laplaceBeltrami I (u t) p) t

theorem solvesSurfaceWave_def (α : ℝ) (f V₀ : M → ℝ) (u : ℝ → M → ℝ) :
    SolvesSurfaceWave I α f V₀ u ↔
      (∀ t > 0, ContMDiff I 𝓘(ℝ) 2 (u t)) ∧
        (∀ p, u 0 p = f p) ∧
        (∀ p, HasDerivAt (fun s ↦ u s p) (V₀ p) 0) ∧
        (∀ p, DifferentiableOn ℝ (fun s ↦ u s p) (Set.Ioi 0)) ∧
        ∀ t > 0, ∀ p,
          HasDerivAt (fun s ↦ deriv (fun r ↦ u r p) s)
            (α * TauCeti.Manifold.laplaceBeltrami I (u t) p) t := by
  rfl

/-- Any spatially and temporally constant function solves the surface heat equation with matching
constant initial condition. -/
theorem solvesSurfaceHeat_const (α c : ℝ) :
    SolvesSurfaceHeat I α (fun _ : M ↦ c) (fun _ _ ↦ c) := by
  refine ⟨fun _ _ ↦ contMDiff_const, fun _ ↦ rfl, fun t _ p ↦ ?_⟩
  rw [TauCeti.Manifold.laplaceBeltrami_const, mul_zero]
  exact hasDerivAt_const t c

/-- Any spatially and temporally constant function solves the surface wave equation with matching
constant initial displacement and zero initial velocity. -/
theorem solvesSurfaceWave_const (α c : ℝ) :
    SolvesSurfaceWave I α (fun _ : M ↦ c) 0 (fun _ _ ↦ c) := by
  refine ⟨fun _ _ ↦ contMDiff_const, fun _ ↦ rfl, fun _ ↦ hasDerivAt_const 0 c,
    fun _ ↦ differentiableOn_const c, fun t _ p ↦ ?_⟩
  rw [TauCeti.Manifold.laplaceBeltrami_const, mul_zero]
  simpa only [deriv_const'] using hasDerivAt_const t (0 : ℝ)

/-! ### Explicit intrinsic and ambient CPM time-discretization operators -/

/-- Explicit forward-Euler time-step operator `u p + h * α * Δ_S u p` for the surface heat
equation on `M`. -/
def surfaceHeatStep (h α : ℝ) (u : M → ℝ) (p : M) : ℝ :=
  u p + h * α * TauCeti.Manifold.laplaceBeltrami I u p

theorem surfaceHeatStep_def (h α : ℝ) (u : M → ℝ) :
    surfaceHeatStep I h α u = fun p ↦ u p + h * α * TauCeti.Manifold.laplaceBeltrami I u p := by
  rfl

@[simp]
theorem surfaceHeatStep_apply (h α : ℝ) (u : M → ℝ) (p : M) :
    surfaceHeatStep I h α u p = u p + h * α * TauCeti.Manifold.laplaceBeltrami I u p := by
  rfl

/-- Explicit centered-difference time-step operator `2 * u p - uPrev p + h ^ 2 * α * Δ_S u p`
for the surface wave equation on `M`. -/
def surfaceWaveStep (h α : ℝ) (u uPrev : M → ℝ) (p : M) : ℝ :=
  2 * u p - uPrev p + h ^ 2 * α * TauCeti.Manifold.laplaceBeltrami I u p

theorem surfaceWaveStep_def (h α : ℝ) (u uPrev : M → ℝ) :
    surfaceWaveStep I h α u uPrev =
      fun p ↦ 2 * u p - uPrev p + h ^ 2 * α * TauCeti.Manifold.laplaceBeltrami I u p := by
  rfl

@[simp]
theorem surfaceWaveStep_apply (h α : ℝ) (u uPrev : M → ℝ) (p : M) :
    surfaceWaveStep I h α u uPrev p =
      2 * u p - uPrev p + h ^ 2 * α * TauCeti.Manifold.laplaceBeltrami I u p := by
  rfl

end SurfacePDE

section CPMExplicitSteps

/-- Backward-difference ghost-step initialization `u₀ p - h * V₀ p` at `t = -h` for the explicit
surface wave scheme. -/
def surfaceWaveGhost {M : Type*} (h : ℝ) (u₀ V₀ : M → ℝ) (p : M) : ℝ :=
  u₀ p - h * V₀ p

theorem surfaceWaveGhost_def {M : Type*} (h : ℝ) (u₀ V₀ : M → ℝ) :
    surfaceWaveGhost h u₀ V₀ = fun p ↦ u₀ p - h * V₀ p := by
  rfl

@[simp]
theorem surfaceWaveGhost_apply {M : Type*} (h : ℝ) (u₀ V₀ : M → ℝ) (p : M) :
    surfaceWaveGhost h u₀ V₀ p = u₀ p - h * V₀ p := by
  rfl

/-- Ambient Closest Point Method explicit heat step `u (c x) + h * α * Δ (u ∘ c) x`, re-extending
`u` along `c` before applying the Euclidean Laplacian `Δ`. -/
def cpmHeatExtStep {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (c : F → F) (h α : ℝ) (u : F → ℝ) (x : F) : ℝ :=
  u (c x) + h * α * (Δ (u ∘ c)) x

theorem cpmHeatExtStep_def {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (c : F → F) (h α : ℝ) (u : F → ℝ) :
    cpmHeatExtStep c h α u = fun x ↦ u (c x) + h * α * (Δ (u ∘ c)) x := by
  rfl

@[simp]
theorem cpmHeatExtStep_apply {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (c : F → F) (h α : ℝ) (u : F → ℝ) (x : F) :
    cpmHeatExtStep c h α u x = u (c x) + h * α * (Δ (u ∘ c)) x := by
  rfl

/-- Ambient Closest Point Method explicit wave step
`2 * u (c x) - uPrev (c x) + h ^ 2 * α * Δ (u ∘ c) x`. -/
def cpmWaveExtStep {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (c : F → F) (h α : ℝ) (u uPrev : F → ℝ) (x : F) : ℝ :=
  2 * u (c x) - uPrev (c x) + h ^ 2 * α * (Δ (u ∘ c)) x

theorem cpmWaveExtStep_def {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (c : F → F) (h α : ℝ) (u uPrev : F → ℝ) :
    cpmWaveExtStep c h α u uPrev =
      fun x ↦ 2 * u (c x) - uPrev (c x) + h ^ 2 * α * (Δ (u ∘ c)) x := by
  rfl

@[simp]
theorem cpmWaveExtStep_apply {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (c : F → F) (h α : ℝ) (u uPrev : F → ℝ) (x : F) :
    cpmWaveExtStep c h α u uPrev x =
      2 * u (c x) - uPrev (c x) + h ^ 2 * α * (Δ (u ∘ c)) x := by
  rfl

/-- Ambient Closest Point Method ghost-step initialization `u₀ (c x) - h * V₀ (c x)` at `t = -h`
for the explicit wave scheme. -/
def cpmWaveExtGhost {F : Type*} (c : F → F) (h : ℝ) (u₀ V₀ : F → ℝ) (x : F) : ℝ :=
  u₀ (c x) - h * V₀ (c x)

theorem cpmWaveExtGhost_def {F : Type*} (c : F → F) (h : ℝ) (u₀ V₀ : F → ℝ) :
    cpmWaveExtGhost c h u₀ V₀ = fun x ↦ u₀ (c x) - h * V₀ (c x) := by
  rfl

@[simp]
theorem cpmWaveExtGhost_apply {F : Type*} (c : F → F) (h : ℝ) (u₀ V₀ : F → ℝ) (x : F) :
    cpmWaveExtGhost c h u₀ V₀ x = u₀ (c x) - h * V₀ (c x) := by
  rfl

end CPMExplicitSteps

/-! ### Continuous narrow band, interpolation bandwidth, and CPM-MM functionals -/

section BandAndFunctionals

/-- The continuous narrow-band tubular neighborhood `{x ∈ Ω | ‖x - c x‖ ≤ lam}` of radius `lam`
inside an ambient domain `Ω` determined by a closest-point map `c`. -/
def continuousBand {F : Type*} [NormedAddCommGroup F] (Ω : Set F) (c : F → F) (lam : ℝ) : Set F :=
  {x ∈ Ω | ‖x - c x‖ ≤ lam}

theorem continuousBand_def {F : Type*} [NormedAddCommGroup F] (Ω : Set F) (c : F → F)
    (lam : ℝ) :
    continuousBand Ω c lam = {x ∈ Ω | ‖x - c x‖ ≤ lam} := by
  rfl

@[simp]
theorem mem_continuousBand {F : Type*} [NormedAddCommGroup F] {Ω : Set F} {c : F → F}
    {lam : ℝ} {x : F} :
    x ∈ continuousBand Ω c lam ↔ x ∈ Ω ∧ ‖x - c x‖ ≤ lam := by
  rfl

/-- Every point of `continuousBand Ω c lam` lies in the ambient domain `Ω`. -/
theorem continuousBand_subset {F : Type*} [NormedAddCommGroup F] (Ω : Set F) (c : F → F)
    (lam : ℝ) :
    continuousBand Ω c lam ⊆ Ω :=
  fun _ hx ↦ hx.1

/-- When `c` is a closest-point map onto `S ⊆ Ω` and `0 ≤ lam`, the surface `S` is contained in
`continuousBand Ω c lam`. -/
theorem subset_continuousBand_of_isClosestPointMap {F : Type*} [NormedAddCommGroup F]
    {S Ω : Set F} {c : F → F} {lam : ℝ} (hc : IsClosestPointMap S c) (hSΩ : S ⊆ Ω)
    (hlam : 0 ≤ lam) :
    S ⊆ continuousBand Ω c lam := by
  intro x hx
  refine ⟨hSΩ hx, ?_⟩
  rw [hc.eq_self_of_mem hx, sub_self, norm_zero]
  exact hlam

/-- Narrow-band radius `λ = √((d - 1) ((p + 1) / 2)² + (1 + (p + 1) / 2)²) Δx` sufficient to
enclose a 1-step central-difference stencil combined with degree-`p` Lagrange interpolation in
ambient dimension `d` at uniform grid spacing `dx`. -/
def cpmBandwidth (d p : ℕ) (dx : ℝ) : ℝ :=
  Real.sqrt (((d : ℝ) - 1) * (((p : ℝ) + 1) / 2) ^ 2 + (1 + ((p : ℝ) + 1) / 2) ^ 2) * dx

theorem cpmBandwidth_def (d p : ℕ) (dx : ℝ) :
    cpmBandwidth d p dx =
      Real.sqrt (((d : ℝ) - 1) * (((p : ℝ) + 1) / 2) ^ 2 + (1 + ((p : ℝ) + 1) / 2) ^ 2) * dx := by
  rfl

/-- For nonnegative grid spacing `0 ≤ dx`, the CPM bandwidth `cpmBandwidth d p dx` is
nonnegative (with strictly positive radicand for all `d, p : ℕ`). -/
theorem cpmBandwidth_nonneg (d p : ℕ) {dx : ℝ} (hdx : 0 ≤ dx) :
    0 ≤ cpmBandwidth d p dx :=
  mul_nonneg (Real.sqrt_nonneg _) hdx

/-- For strictly positive grid spacing `0 < dx`, the CPM bandwidth `cpmBandwidth d p dx` is
strictly positive for every `d ≥ 1` and `p : ℕ`. -/
theorem cpmBandwidth_pos {d : ℕ} (hd : 1 ≤ d) (p : ℕ) {dx : ℝ} (hdx : 0 < dx) :
    0 < cpmBandwidth d p dx := by
  rw [cpmBandwidth_def]
  refine mul_pos (Real.sqrt_pos.mpr ?_) hdx
  have hd' : 0 ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    linarith
  have hp : 0 < 1 + ((p : ℝ) + 1) / 2 := by positivity
  exact add_pos_of_nonneg_of_pos (mul_nonneg hd' (sq_nonneg _)) (sq_pos_of_pos hp)

/-- Three-dimensional specialization `λ = √(2 ((p + 1) / 2)² + (1 + (p + 1) / 2)²) Δx` of the
CPM bandwidth formula. -/
theorem cpmBandwidth_three (p : ℕ) (dx : ℝ) :
    cpmBandwidth 3 p dx =
      Real.sqrt (2 * (((p : ℝ) + 1) / 2) ^ 2 + (1 + ((p : ℝ) + 1) / 2) ^ 2) * dx := by
  rw [cpmBandwidth_def]
  exact congrArg (· * dx) (congrArg Real.sqrt (by ring))

/-- Three-dimensional cubic-interpolation bandwidth `cpmBandwidth 3 3 dx = √17 * dx`. -/
@[simp]
theorem cpmBandwidth_three_three (dx : ℝ) :
    cpmBandwidth 3 3 dx = Real.sqrt 17 * dx := by
  rw [cpmBandwidth_def]
  exact congrArg (· * dx) (congrArg Real.sqrt (by norm_num))

/-- Continuous Closest Point Method minimizing-movement functional
`∫ x in Ω, ((u x - uPrev (c x))² / (2 h) + α ‖∇ u x‖² / 2) ∂μ` for one implicit step of the
surface heat equation. -/
def cpmHeatMMFunctional {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [MeasurableSpace F] (Ω : Set F) (c : F → F) (h α : ℝ)
    (uPrev u : F → ℝ) (μ : Measure F := by volume_tac) : ℝ :=
  ∫ x in Ω, ((u x - uPrev (c x)) ^ 2 / (2 * h) + α * ‖∇ u x‖ ^ 2 / 2) ∂μ

theorem cpmHeatMMFunctional_def {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [MeasurableSpace F] (Ω : Set F) (c : F → F) (h α : ℝ)
    (uPrev u : F → ℝ) (μ : Measure F) :
    cpmHeatMMFunctional Ω c h α uPrev u μ =
      ∫ x in Ω, ((u x - uPrev (c x)) ^ 2 / (2 * h) + α * ‖∇ u x‖ ^ 2 / 2) ∂μ := by
  rfl

@[simp]
theorem cpmHeatMMFunctional_empty {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [MeasurableSpace F] (c : F → F) (h α : ℝ)
    (uPrev u : F → ℝ) (μ : Measure F) :
    cpmHeatMMFunctional (∅ : Set F) c h α uPrev u μ = 0 := by
  simp [cpmHeatMMFunctional]

/-- For positive time step `0 < h` and nonnegative diffusivity `0 ≤ α`, the CPM heat
minimizing-movement functional is nonnegative. -/
theorem cpmHeatMMFunctional_nonneg {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [MeasurableSpace F] (Ω : Set F) (c : F → F) {h α : ℝ}
    (hh : 0 < h) (hα : 0 ≤ α) (uPrev u : F → ℝ) (μ : Measure F) :
    0 ≤ cpmHeatMMFunctional Ω c h α uPrev u μ := by
  rw [cpmHeatMMFunctional_def]
  exact integral_nonneg fun x ↦ by positivity

/-- Continuous Closest Point Method minimizing-movement functional
`∫ x in Ω, ((u x - 2 uCurr (c x) + uPrev (c x))² / (2 h²) + α ‖∇ u x‖² / 2) ∂μ` for one
implicit step of the surface wave equation. -/
def cpmWaveMMFunctional {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [MeasurableSpace F] (Ω : Set F) (c : F → F) (h α : ℝ)
    (uCurr uPrev u : F → ℝ) (μ : Measure F := by volume_tac) : ℝ :=
  ∫ x in Ω, ((u x - 2 * uCurr (c x) + uPrev (c x)) ^ 2 / (2 * h ^ 2) + α * ‖∇ u x‖ ^ 2 / 2) ∂μ

theorem cpmWaveMMFunctional_def {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [MeasurableSpace F] (Ω : Set F) (c : F → F) (h α : ℝ)
    (uCurr uPrev u : F → ℝ) (μ : Measure F) :
    cpmWaveMMFunctional Ω c h α uCurr uPrev u μ =
      ∫ x in Ω,
        ((u x - 2 * uCurr (c x) + uPrev (c x)) ^ 2 / (2 * h ^ 2) + α * ‖∇ u x‖ ^ 2 / 2) ∂μ := by
  rfl

@[simp]
theorem cpmWaveMMFunctional_empty {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [MeasurableSpace F] (c : F → F) (h α : ℝ)
    (uCurr uPrev u : F → ℝ) (μ : Measure F) :
    cpmWaveMMFunctional (∅ : Set F) c h α uCurr uPrev u μ = 0 := by
  simp [cpmWaveMMFunctional]

/-- For positive time step `0 < h` and nonnegative wave speed parameter `0 ≤ α`, the CPM wave
minimizing-movement functional is nonnegative. -/
theorem cpmWaveMMFunctional_nonneg {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [MeasurableSpace F] (Ω : Set F) (c : F → F) {h α : ℝ}
    (hh : 0 < h) (hα : 0 ≤ α) (uCurr uPrev u : F → ℝ) (μ : Measure F) :
    0 ≤ cpmWaveMMFunctional Ω c h α uCurr uPrev u μ := by
  rw [cpmWaveMMFunctional_def]
  exact integral_nonneg fun x ↦ by positivity

end BandAndFunctionals

end Papers.arxiv_2409_03139
