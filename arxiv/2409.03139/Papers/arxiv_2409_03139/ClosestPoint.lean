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

public import Papers.arxiv_2409_03139.Defs
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Euclidean
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion

/-!
# Closest Point Method Operators, Surface Differential Identities, and Sphere Retraction

This module formalizes the geometric differential identities of the Closest Point Method (CPM) for
smooth submanifolds immersed in finite-dimensional Euclidean spaces, unit-sphere closest points,
local normal retractions, and equivalence of explicit CPM and intrinsic surface time-stepping
schemes for the heat and wave equations, verified under standard Lean axioms.

## Main declarations

- `eq_sphereClosestPoint_of_forall_norm_sub_le`, `exists_ne_sphereClosestPoint`,
  `sphereClosestPoint_fin2_apply`, `sphereClosestPoint_fin3_apply`: off-origin uniqueness, origin
  non-uniqueness, and explicit 2D/3D coordinate formulas on `S¹` and `S²`.
- `mvfderiv_mgradient_comp_eq_starProjection`, `mvfderiv_mgradient_comp_eq_extrinsicSurfaceGrad`,
  `gradient_eq_mgradient_of_const_along_normal`,
  `gradient_eq_extrinsicSurfaceGrad_of_const_along_unitNormal`,
  `gradient_eq_mgradient_of_const_along_unitNormal`: extrinsic vs. intrinsic surface gradient and
  coincidence with ambient `∇` under normal constancy.
- `radialVanishingField`, `not_divergence_eq_surface_divergence_of_tangent_only`,
  `divergence_eq_surface_divergence_of_parallel_tangent`,
  `divergence_eq_surface_divergence_of_parallel_tangent_unitNormal`: tangency-only counterexample
  on `S²` and parallel-tangent divergence coincidence.
- `gradient_comp_normalRetraction_eq_mgradient`,
  `laplacian_comp_normalRetraction_eq_laplaceBeltrami`,
  `laplacian_comp_sphereClosestPointSub_eq_laplaceBeltrami`, `cpmHeatExtStep_eq_surfaceHeatStep`,
  `cpmWaveExtStep_eq_surfaceWaveStep`: CPM gradient, Laplace–Beltrami, and explicit step
  identities for local normal retractions and the unit sphere.

## Source correspondence

All declarations correspond to `arXiv:2409.03139v1` (`main.tex`):
- Surface gradient `\label{SG}` (`main.tex:92-95`): `mvfderiv_mgradient_comp_eq_starProjection`,
  `mvfderiv_mgradient_comp_eq_extrinsicSurfaceGrad`.
- Closest-point formulas `\label{CPF}` (`main.tex:100-114`):
  `eq_sphereClosestPoint_of_forall_norm_sub_le`, `exists_ne_sphereClosestPoint`,
  `sphereClosestPoint_fin2_apply`, `sphereClosestPoint_fin3_apply`.
- Normal-constancy gradient `\label{na0}` (`main.tex:124-133`):
  `gradient_eq_mgradient_of_const_along_normal`, `gradient_eq_mgradient_of_const_along_unitNormal`.
- Surface divergence `\label{na1}` (`main.tex:134-141`): `radialVanishingField`,
  `not_divergence_eq_surface_divergence_of_tangent_only`,
  `divergence_eq_surface_divergence_of_parallel_tangent`.
- CPM Laplace–Beltrami and explicit steps `\label{heat_cpm}`, `\label{wave_cpm_ext}`
  (`main.tex:142-152, 217-250`):
  `laplacian_comp_normalRetraction_eq_laplaceBeltrami`,
  `laplacian_comp_sphereClosestPointSub_eq_laplaceBeltrami`,
  `cpmHeatExtStep_eq_surfaceHeatStep`, `cpmWaveExtStep_eq_surfaceWaveStep`.

## Formalization Notes

- Statement discrepancy in `\label{na1}` (`arXiv:2409.03139v1`, `main.tex:134-141`): the prose
  reads "tangent to the surface $S$ or to a surface that is at a fixed distance from the surface
  $S$". Tangency on $S$ alone does not control normal derivatives: on $S^2 \subset \mathbb{R}^3$,
  $v(x) = (\lVert x \rVert^2 - 1) x$ (`radialVanishingField`) is smooth and vanishes on $S^2$
  (surface divergence $0$), yet its Euclidean divergence on $S^2$ equals $2 \neq 0$
  (`not_divergence_eq_surface_divergence_of_tangent_only`). Requiring tangency on $S$ and on
  displaced parallel surfaces near $S$ (`main.tex:147-150`, Ruuth–Merriman (2008)) gives
  `divergence_eq_surface_divergence_of_parallel_tangent`.
-/

public section
noncomputable section

namespace Papers.arxiv_2409_03139

open Bundle Filter Set Topology
open scoped ContDiff Gradient InnerProductSpace Laplacian Manifold

/-! ### Unit-sphere closest-point uniqueness, origin non-uniqueness, and 2D/3D formulas -/

section SphereClosestPointProperties

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- For any `x ≠ 0` and basepoint `p₀`, `sphereClosestPoint p₀ x` is the unique closest point to
`x` on `Metric.sphere (0 : F) 1`. -/
theorem eq_sphereClosestPoint_of_forall_norm_sub_le (p₀ : Metric.sphere (0 : F) 1) {x y : F}
    (hx : x ≠ 0) (hy : y ∈ Metric.sphere (0 : F) 1)
    (hmin : ∀ z ∈ Metric.sphere (0 : F) 1, ‖x - y‖ ≤ ‖x - z‖) :
    y = sphereClosestPoint p₀ x := by
  have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hle : ‖x - y‖ ≤ |‖x‖ - 1| := by simpa using hmin _ (sphereClosestPoint_mem_sphere p₀ x)
  have hsq : ‖x - y‖ ^ 2 ≤ (‖x‖ - 1) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hinner_ge : ‖x‖ ≤ ⟪x, y⟫_ℝ := by
    have hxy : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1 := by rw [norm_sub_sq_real, hy1, one_pow]
    nlinarith [hsq, hxy]
  have hinv_inner : 1 ≤ ‖x‖⁻¹ * ⟪x, y⟫_ℝ := by
    simpa only [inv_mul_cancel₀ hxpos.ne'] using
      mul_le_mul_of_nonneg_left hinner_ge (inv_nonneg.mpr hxpos.le)
  have hyz_sq : ‖y - sphereClosestPoint p₀ x‖ ^ 2 = 2 - 2 * (‖x‖⁻¹ * ⟪x, y⟫_ℝ) := by
    rw [norm_sub_sq_real, hy1, norm_sphereClosestPoint, one_pow,
      sphereClosestPoint_of_ne_zero p₀ hx, real_inner_smul_right, real_inner_comm y x]; ring
  have hyz_eq : ‖y - sphereClosestPoint p₀ x‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith [hyz_sq, hinv_inner]) (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp hyz_eq)

/-- Every closest-point map `c` onto `Metric.sphere (0 : F) 1` agrees with `sphereClosestPoint p₀`
at every `x ≠ 0`. -/
theorem IsClosestPointMap.eq_sphereClosestPoint_of_ne_zero {c : F → F}
    (hc : IsClosestPointMap (Metric.sphere (0 : F) 1) c) (p₀ : Metric.sphere (0 : F) 1)
    {x : F} (hx : x ≠ 0) : c x = sphereClosestPoint p₀ x :=
  eq_sphereClosestPoint_of_forall_norm_sub_le p₀ hx (hc.mem x) fun _ hz ↦ hc.norm_sub_le x hz

end SphereClosestPointProperties

/-- In any nontrivial real inner product space `F`, there exist `p₁ ≠ p₂` on
`Metric.sphere (0 : F) 1` whose closest-point maps both satisfy `IsClosestPointMap`, agree off `0`,
and differ at `0`. -/
theorem exists_ne_sphereClosestPoint (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [Nontrivial F] :
    ∃ p₁ p₂ : Metric.sphere (0 : F) 1, p₁ ≠ p₂ ∧
      IsClosestPointMap (Metric.sphere (0 : F) 1) (sphereClosestPoint p₁) ∧
      IsClosestPointMap (Metric.sphere (0 : F) 1) (sphereClosestPoint p₂) ∧
      sphereClosestPoint p₁ 0 ≠ sphereClosestPoint p₂ 0 ∧
      ∀ x ≠ 0, sphereClosestPoint p₁ x = sphereClosestPoint p₂ x := by
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  let p₁ : Metric.sphere (0 : F) 1 := ⟨‖v‖⁻¹ • v, norm_inv_smul_mem_sphere hv⟩
  have hp : p₁ ≠ -p₁ := ne_neg_of_mem_unit_sphere ℝ p₁
  refine ⟨p₁, -p₁, hp, isClosestPointMap_sphereClosestPoint p₁,
    isClosestPointMap_sphereClosestPoint (-p₁),
    by simpa only [sphereClosestPoint_zero] using Subtype.coe_ne_coe.mpr hp, fun x hx ↦ ?_⟩
  rw [sphereClosestPoint_of_ne_zero p₁ hx, sphereClosestPoint_of_ne_zero (-p₁) hx]

/-- Explicit 2D coordinate formula on `S¹ ⊂ EuclideanSpace ℝ (Fin 2)` for `x ≠ 0`:
`sphereClosestPoint p₀ x i = x i / √(x 0 ^ 2 + x 1 ^ 2)`. -/
theorem sphereClosestPoint_fin2_apply (p₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (i : Fin 2) :
    sphereClosestPoint p₀ x i = x i / Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
  rw [sphereClosestPoint_of_ne_zero p₀ hx, PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div,
    EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Explicit 3D coordinate formula on `S² ⊂ EuclideanSpace ℝ (Fin 3)` for `x ≠ 0`:
`sphereClosestPoint p₀ x i = x i / √(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)`. -/
theorem sphereClosestPoint_fin3_apply (p₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) (i : Fin 3) :
    sphereClosestPoint p₀ x i = x i / Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
  rw [sphereClosestPoint_of_ne_zero p₀ hx, PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div,
    EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

/-! ### Extrinsic vs. intrinsic surface gradient and normal-constancy gradient identity -/

private lemma inner_gradient_eq_zero_of_eventually_const {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {u : F → ℝ} {x w : F}
    (hu : DifferentiableAt ℝ u x) (hconst : ∀ᶠ t in 𝓝 (0 : ℝ), u (x + t • w) = u x) :
    ⟪∇ u x, w⟫_ℝ = 0 := by
  have hγ : HasDerivAt (fun t : ℝ ↦ x + t • w) w 0 := by
    simpa only [zero_add, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add x
  have hu' : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • w) := by
    simpa only [zero_smul, add_zero] using hu.hasFDerivAt
  rw [inner_gradient_left]
  exact (hu'.comp_hasDerivAt 0 hγ).unique
    ((hasDerivAt_const (0 : ℝ) (u x)).congr_of_eventuallyEq hconst)

/-- For a unit vector `n` (`‖n‖ = 1`) and `u : F → ℝ` differentiable at `x` and locally constant
along `t ↦ x + t • n` near `t = 0`, `∇ u x = extrinsicSurfaceGrad n u x`. -/
theorem gradient_eq_extrinsicSurfaceGrad_of_const_along_unitNormal {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {n x : F} (hn : ‖n‖ = 1)
    {u : F → ℝ} (hu : DifferentiableAt ℝ u x)
    (hconst : ∀ᶠ t in 𝓝 (0 : ℝ), u (x + t • n) = u x) :
    ∇ u x = extrinsicSurfaceGrad n u x := by
  symm; rw [extrinsicSurfaceGrad_eq_gradient_iff hn, real_inner_comm]
  exact inner_gradient_eq_zero_of_eventually_const hu hconst

section NormalSubspaceBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The orthogonal complement of `(mvfderiv I f p).range` in `F` coincides with
`TauCeti.normalSubspace I f p`. -/
theorem orthogonal_range_mvfderiv_eq_normalSubspace (f : M → F) (p : M) :
    (mvfderiv I f p).rangeᗮ = TauCeti.normalSubspace I f p := by
  ext y
  rw [Submodule.mem_orthogonal, TauCeti.mem_normalSubspace_iff]
  constructor
  · intro hy u
    rw [← mvfderiv_apply_eq_mfderiv_apply f p u, real_inner_comm]
    exact hy _ (LinearMap.mem_range_self _ u)
  · intro hy w hw
    rcases hw with ⟨u, rfl⟩
    rw [ContinuousLinearMap.coe_coe, real_inner_comm, mvfderiv_apply_eq_mfderiv_apply f p u]
    exact hy u

private lemma injective_mvfderiv_of_isometric [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {f : M → F} {p : M}
    (hiso : ∀ v w : TangentSpace I p, ⟪v, w⟫_ℝ = ⟪mvfderiv I f p v, mvfderiv I f p w⟫_ℝ) :
    Function.Injective (mvfderiv I f p) := by
  rw [injective_iff_map_eq_zero]
  exact fun v hv ↦ inner_self_eq_zero.mp (by rw [hiso v v, hv, inner_zero_left])

/-- For a codimension-`1` immersion (`Module.finrank ℝ F = Module.finrank ℝ E + 1`), any unit
normal vector `n ∈ TauCeti.normalSubspace I f p` spans `TauCeti.normalSubspace I f p`. -/
theorem normalSubspace_eq_span_unitNormal [FiniteDimensional ℝ F] {f : M → F} {p : M}
    (hinj : Function.Injective (mvfderiv I f p))
    (hdim : Module.finrank ℝ F = Module.finrank ℝ E + 1)
    {n : F} (hn_mem : n ∈ TauCeti.normalSubspace I f p) (hn_norm : ‖n‖ = 1) :
    TauCeti.normalSubspace I f p = ℝ ∙ n := by
  have hn0 : n ≠ 0 := fun h0 ↦ by simp [h0] at hn_norm
  have hfin : Module.finrank ℝ (TauCeti.normalSubspace I f p) = 1 := by
    rw [TauCeti.finrank_normalSubspace (TauCeti.injective_mvfderiv_iff.mp hinj), hdim]; omega
  exact (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hn_mem))
    ((finrank_span_singleton hn0).trans hfin.symm)).symm

end NormalSubspaceBridge

section SurfaceGradientTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Along `f : M → F` differentiable at `p` with isometric differential, the pushforward of
`TauCeti.Manifold.mgradient I (u ∘ f) p` is `(mvfderiv I f p).range.starProjection (∇ u (f p))`. -/
theorem mvfderiv_mgradient_comp_eq_starProjection {f : M → F} {p : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f p)
    (hiso : ∀ v w : TangentSpace I p, ⟪v, w⟫_ℝ = ⟪mvfderiv I f p v, mvfderiv I f p w⟫_ℝ)
    {u : F → ℝ} (hu : DifferentiableAt ℝ u (f p)) :
    mvfderiv I f p (TauCeti.Manifold.mgradient I (u ∘ f) p) =
      (mvfderiv I f p).range.starProjection (∇ u (f p)) := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (LinearMap.mem_range_self _ _) ?_
  rintro _ ⟨z, rfl⟩
  simp only [ContinuousLinearMap.coe_coe]
  rw [inner_sub_left, inner_gradient_left, ← hiso, TauCeti.Manifold.inner_mgradient,
    TauCeti.mvfderiv_comp_apply_of_differentiableAt hu hf, sub_self]

/-- If `f : M → F` has isometric differential at `p` and `u : F → ℝ` is differentiable at `f p` and
locally constant along every normal ray `t ↦ f p + t • w` (`w ∈ TauCeti.normalSubspace I f p`), then
`∇ u (f p) = mvfderiv I f p (TauCeti.Manifold.mgradient I (u ∘ f) p)`. -/
theorem gradient_eq_mgradient_of_const_along_normal {f : M → F} {p : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f p)
    (hiso : ∀ v w : TangentSpace I p, ⟪v, w⟫_ℝ = ⟪mvfderiv I f p v, mvfderiv I f p w⟫_ℝ)
    {u : F → ℝ} (hu : DifferentiableAt ℝ u (f p))
    (hconst : ∀ w ∈ TauCeti.normalSubspace I f p, ∀ᶠ t in 𝓝 (0 : ℝ), u (f p + t • w) = u (f p)) :
    ∇ u (f p) = mvfderiv I f p (TauCeti.Manifold.mgradient I (u ∘ f) p) := by
  rw [mvfderiv_mgradient_comp_eq_starProjection I hf hiso hu]
  set K := (mvfderiv I f p).range
  set z := ∇ u (f p) - K.starProjection (∇ u (f p))
  have hz_orth : z ∈ Kᗮ := K.sub_starProjection_mem_orthogonal (∇ u (f p))
  have hz_norm : z ∈ TauCeti.normalSubspace I f p :=
    orthogonal_range_mvfderiv_eq_normalSubspace I f p ▸ hz_orth
  have h1 : ⟪∇ u (f p), z⟫_ℝ = 0 :=
    inner_gradient_eq_zero_of_eventually_const hu (hconst z hz_norm)
  have h2 : ⟪K.starProjection (∇ u (f p)), z⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (K.starProjection_apply_mem (∇ u (f p))) hz_orth
  have hself : ⟪z, z⟫_ℝ = 0 := by dsimp [z]; rw [inner_sub_left, h1, h2, sub_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

/-- In codimension `1`, the pushforward of `TauCeti.Manifold.mgradient I (u ∘ f) p` along an
isometric immersion `f` equals `extrinsicSurfaceGrad n u (f p)` for unit normal `n`. -/
theorem mvfderiv_mgradient_comp_eq_extrinsicSurfaceGrad {f : M → F} {p : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f p)
    (hiso : ∀ v w : TangentSpace I p, ⟪v, w⟫_ℝ = ⟪mvfderiv I f p v, mvfderiv I f p w⟫_ℝ)
    (hdim : Module.finrank ℝ F = Module.finrank ℝ E + 1)
    {n : F} (hn_mem : n ∈ TauCeti.normalSubspace I f p) (hn_norm : ‖n‖ = 1)
    {u : F → ℝ} (hu : DifferentiableAt ℝ u (f p)) :
    mvfderiv I f p (TauCeti.Manifold.mgradient I (u ∘ f) p) = extrinsicSurfaceGrad n u (f p) := by
  rw [mvfderiv_mgradient_comp_eq_starProjection I hf hiso hu]
  set K := (mvfderiv I f p).range
  have hK_orth : Kᗮ = ℝ ∙ n := (orthogonal_range_mvfderiv_eq_normalSubspace I f p).trans
    (normalSubspace_eq_span_unitNormal I (injective_mvfderiv_of_isometric I hiso) hdim hn_mem
      hn_norm)
  have hproj : K.starProjection (∇ u (f p)) = ∇ u (f p) - Kᗮ.starProjection (∇ u (f p)) := by
    rw [K.starProjection_orthogonal_val, sub_sub_cancel]
  have hstar : Kᗮ.starProjection (∇ u (f p)) = (ℝ ∙ n).starProjection (∇ u (f p)) :=
    (by rintro S₁ _ rfl; rfl : ∀ S₁ S₂ : Submodule ℝ F, S₁ = S₂ →
      S₁.starProjection (∇ u (f p)) = S₂.starProjection (∇ u (f p))) Kᗮ (ℝ ∙ n) hK_orth
  rw [hproj, hstar, Submodule.starProjection_unit_singleton ℝ hn_norm, extrinsicSurfaceGrad_def]

/-- Codimension-`1` single-unit-normal form of `gradient_eq_mgradient_of_const_along_normal`. -/
theorem gradient_eq_mgradient_of_const_along_unitNormal {f : M → F} {p : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f p)
    (hiso : ∀ v w : TangentSpace I p, ⟪v, w⟫_ℝ = ⟪mvfderiv I f p v, mvfderiv I f p w⟫_ℝ)
    (hdim : Module.finrank ℝ F = Module.finrank ℝ E + 1)
    {n : F} (hn_mem : n ∈ TauCeti.normalSubspace I f p) (hn_norm : ‖n‖ = 1)
    {u : F → ℝ} (hu : DifferentiableAt ℝ u (f p))
    (hconst : ∀ᶠ t in 𝓝 (0 : ℝ), u (f p + t • n) = u (f p)) :
    ∇ u (f p) = mvfderiv I f p (TauCeti.Manifold.mgradient I (u ∘ f) p) :=
  (gradient_eq_extrinsicSurfaceGrad_of_const_along_unitNormal hn_norm hu hconst).trans
    (mvfderiv_mgradient_comp_eq_extrinsicSurfaceGrad I hf hiso hdim hn_mem hn_norm hu).symm

end SurfaceGradientTheorems

/-! ### Surface divergence: counterexample to tangency-only and parallel-tangent theorem -/

section Counterexample

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- Smooth radial vector field `(‖x‖² - 1) • x` on `EuclideanSpace ℝ (Fin 3)` vanishing on `S²`
whose ambient divergence on `S²` equals `2`. -/
def radialVanishingField (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (‖x‖ ^ 2 - 1) • x

theorem radialVanishingField_def :
    radialVanishingField = fun x : EuclideanSpace ℝ (Fin 3) ↦ (‖x‖ ^ 2 - 1) • x := by rfl

@[simp]
theorem radialVanishingField_apply (x : EuclideanSpace ℝ (Fin 3)) :
    radialVanishingField x = (‖x‖ ^ 2 - 1) • x := by rfl

/-- `radialVanishingField` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_radialVanishingField : ContDiff ℝ ∞ radialVanishingField :=
  ((contDiff_norm_sq ℝ).sub contDiff_const).smul contDiff_id

/-- `radialVanishingField` vanishes at every point of `S² ⊂ EuclideanSpace ℝ (Fin 3)`. -/
theorem radialVanishingField_coe_sphere (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    radialVanishingField (p : EuclideanSpace ℝ (Fin 3)) = 0 := by
  rw [radialVanishingField_apply, mem_sphere_zero_iff_norm.mp p.2, one_pow, sub_self, zero_smul]

/-- At every point `p` of `S² ⊂ EuclideanSpace ℝ (Fin 3)`, the Euclidean divergence of
`radialVanishingField` equals `2`. -/
theorem divergence_radialVanishingField_coe_sphere
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    TauCeti.Manifold.divergence 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) radialVanishingField
      (p : EuclideanSpace ℝ (Fin 3)) = 2 := by
  set x : EuclideanSpace ℝ (Fin 3) := (p : EuclideanSpace ℝ (Fin 3))
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  rw [TauCeti.Manifold.divergence_eq_trace_fderiv_model_space
    ((contDiff_radialVanishingField.differentiable (by simp)) x)]
  have hfd : HasFDerivAt radialVanishingField
      ((‖x‖ ^ 2 - 1) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) +
        (2 • innerSL ℝ x).smulRight x) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1).smul (hasFDerivAt_id x)
  have hlin : (fderiv ℝ radialVanishingField x).toLinearMap =
      (2 • innerSL ℝ x).toLinearMap.smulRight x := by rw [hfd.fderiv]; ext v; simp [hx1]
  rw [hlin, LinearMap.trace_smulRight]
  change (2 • innerSL ℝ x) x = 2
  rw [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, hx1]; norm_num

/-- Counterexample on `S² ⊂ EuclideanSpace ℝ (Fin 3)` showing that tangency of a smooth ambient
vector field on `S²` alone does not imply equality of ambient and surface divergences:
`radialVanishingField` is `C^∞` and represents `0` on `S²` (surface divergence `0`), yet its
ambient Euclidean divergence at `p` equals `2 ≠ 0`. -/
theorem not_divergence_eq_surface_divergence_of_tangent_only
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ContDiff ℝ ∞ radialVanishingField ∧
      (∀ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        radialVanishingField (q : EuclideanSpace ℝ (Fin 3)) =
          mvfderiv (𝓡 2) Subtype.val q (0 : TangentSpace (𝓡 2) q)) ∧
      TauCeti.Manifold.divergence (𝓡 2)
        (0 : ∀ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, TangentSpace (𝓡 2) q) p = 0 ∧
      TauCeti.Manifold.divergence 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) radialVanishingField
        (p : EuclideanSpace ℝ (Fin 3)) = 2 ∧
      TauCeti.Manifold.divergence 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) radialVanishingField
        (p : EuclideanSpace ℝ (Fin 3)) ≠
        TauCeti.Manifold.divergence (𝓡 2)
          (0 : ∀ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, TangentSpace (𝓡 2) q) p := by
  have hsurf := TauCeti.Manifold.divergence_zero (𝓡 2)
    (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p
  have hamb := divergence_radialVanishingField_coe_sphere p
  refine ⟨contDiff_radialVanishingField, fun q ↦ ?_, hsurf, hamb, by rw [hamb, hsurf]; norm_num⟩
  rw [radialVanishingField_coe_sphere]; exact (map_zero (mvfderiv (𝓡 2) Subtype.val q)).symm

end Counterexample

private lemma trace_eq_sum_orthogonal {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (K : Submodule ℝ F) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (bK : OrthonormalBasis ι ℝ K) (bN : OrthonormalBasis κ ℝ Kᗮ) (T : F →L[ℝ] F) :
    LinearMap.trace ℝ F T.toLinearMap =
      (∑ i, ⟪(bK i : F), T (bK i : F)⟫_ℝ) + ∑ j, ⟪(bN j : F), T (bN j : F)⟫_ℝ := by
  have hid : K.starProjection + Kᗮ.starProjection = ContinuousLinearMap.id ℝ F := by
    ext x; simp [K.starProjection_orthogonal_val]
  have hT : T = (∑ i, T ∘L InnerProductSpace.rankOne ℝ (bK i : F) (bK i : F)) +
      ∑ j, T ∘L InnerProductSpace.rankOne ℝ (bN j : F) (bN j : F) := by
    calc T = T ∘L (K.starProjection + Kᗮ.starProjection) := by rw [hid]; rfl
      _ = T ∘L K.starProjection + T ∘L Kᗮ.starProjection := ContinuousLinearMap.comp_add _ _ _
      _ = _ := by
        rw [bK.starProjection_eq_sum_rankOne, bN.starProjection_eq_sum_rankOne,
          ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.comp_finsetSum]
  have hrank : ∀ u : F,
      LinearMap.trace ℝ F (T ∘L InnerProductSpace.rankOne ℝ u u).toLinearMap = ⟪u, T u⟫_ℝ := by
    intro u
    have hsmul : (T ∘L InnerProductSpace.rankOne ℝ u u).toLinearMap =
        (innerSL ℝ u).toLinearMap.smulRight (T u) := by
      ext x; simp [InnerProductSpace.rankOne_apply]
    rw [hsmul, LinearMap.trace_smulRight]; rfl
  conv_lhs => rw [hT]
  rw [ContinuousLinearMap.toLinearMap_add, map_add]
  congr 1
  · rw [show (∑ i, T ∘L InnerProductSpace.rankOne ℝ (bK i : F) (bK i : F)).toLinearMap =
        ∑ i, (T ∘L InnerProductSpace.rankOne ℝ (bK i : F) (bK i : F)).toLinearMap by ext x; simp,
      map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hrank (bK i : F)
  · rw [show (∑ j, T ∘L InnerProductSpace.rankOne ℝ (bN j : F) (bN j : F)).toLinearMap =
        ∑ j, (T ∘L InnerProductSpace.rankOne ℝ (bN j : F) (bN j : F)).toLinearMap by ext x; simp,
      map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hrank (bN j : F)

private lemma inner_fderiv_self_eq_zero_of_eventually_orth {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {v : F → F} {x w : F} (hv : DifferentiableAt ℝ v x)
    (horth : ∀ᶠ t in 𝓝 (0 : ℝ), ⟪v (x + t • w), w⟫_ℝ = 0) :
    ⟪w, fderiv ℝ v x w⟫_ℝ = 0 := by
  have hγ : HasDerivAt (fun t : ℝ ↦ x + t • w) w 0 := by
    simpa only [zero_add, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add x
  have hv' : HasFDerivAt v (fderiv ℝ v x) (x + (0 : ℝ) • w) := by
    simpa only [zero_smul, add_zero] using hv.hasFDerivAt
  have hvγ : HasDerivAt (fun t : ℝ ↦ v (x + t • w)) (fderiv ℝ v x w) 0 := hv'.comp_hasDerivAt 0 hγ
  have hinner : HasDerivAt (fun t : ℝ ↦ ⟪v (x + t • w), w⟫_ℝ) ⟪fderiv ℝ v x w, w⟫_ℝ 0 := by
    simpa only [inner_zero_right, zero_add, add_zero] using
      hvγ.inner ℝ (hasDerivAt_const (0 : ℝ) w)
  rw [real_inner_comm]
  exact hinner.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq horth)

section ParallelTangentTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Divergence coincidence for parallel-tangent ambient vector fields: if `f : M → F` is `C²` at
`p` with isometric differential, `v : F → F` is differentiable at `f p`, `Y` is a differentiable
tangent vector field on `M` at `p` whose pushforward agrees with `v ∘ f` near `p`, and `v` is
orthogonal to every normal vector `w ∈ TauCeti.normalSubspace I f p` along `t ↦ f p + t • w` near
`t = 0`, then `TauCeti.Manifold.divergence 𝓘(ℝ, F) v (f p) = TauCeti.Manifold.divergence I Y p`. -/
theorem divergence_eq_surface_divergence_of_parallel_tangent {f : M → F} {p : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f p)
    (hiso : ∀ q (u w : TangentSpace I q), ⟪u, w⟫_ℝ = ⟪mvfderiv I f q u, mvfderiv I f q w⟫_ℝ)
    {v : F → F} (hv : DifferentiableAt ℝ v (f p)) {Y : ∀ q : M, TangentSpace I q}
    (hY : MDifferentiableAt I I.tangent (fun q ↦ (⟨q, Y q⟩ : TangentBundle I M)) p)
    (htan : ∀ᶠ q in 𝓝 p, v (f q) = mvfderiv I f q (Y q))
    (hpar : ∀ w ∈ TauCeti.normalSubspace I f p,
      ∀ᶠ t in 𝓝 (0 : ℝ), ⟪v (f p + t • w), w⟫_ℝ = 0) :
    TauCeti.Manifold.divergence 𝓘(ℝ, F) v (f p) = TauCeti.Manifold.divergence I Y p := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := 2) (by norm_num)
  let b := stdOrthonormalBasis ℝ (TangentSpace I p)
  let L : TangentSpace I p →ₗᵢ[ℝ] F :=
    { toLinearMap := (mvfderiv I f p).toLinearMap
      norm_map' := fun u ↦ by
        simp only [ContinuousLinearMap.coe_coe]
        rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, ← hiso p u u] }
  set K : Submodule ℝ F := (mvfderiv I f p).range
  let bK : OrthonormalBasis _ ℝ K := b.map L.equivRange
  let bN := stdOrthonormalBasis ℝ Kᗮ
  rw [TauCeti.Manifold.divergence_eq_trace_fderiv_model_space hv,
    trace_eq_sum_orthogonal K bK bN (fderiv ℝ v (f p)),
    TauCeti.Manifold.divergence_eq_sum_inner I Y p b]
  have hnorm_zero : ∑ j, ⟪(bN j : F), fderiv ℝ v (f p) (bN j : F)⟫_ℝ = 0 :=
    Finset.sum_eq_zero fun j _ ↦ inner_fderiv_self_eq_zero_of_eventually_orth hv
      (hpar (bN j : F) (orthogonal_range_mvfderiv_eq_normalSubspace I f p ▸ (bN j).2))
  rw [hnorm_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbK : (bK i : F) = mvfderiv I f p (b i) := rfl
  have hXi := FiberBundle.mdifferentiableAt_extend I E (b i)
  have hgauss := (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I
    ).inner_apply_eq_inner_mvfderiv hf hiso hXi hY (b i)
  rw [show FiberBundle.extend E (b i) p = b i by simp] at hgauss
  have htan' : mvfderiv I (fun q ↦ mvfderiv I f q (Y q)) p (b i) =
      fderiv ℝ v (f p) (mvfderiv I f p (b i)) := by
    have hev : (fun q ↦ mvfderiv I f q (Y q)) =ᶠ[𝓝 p] (v ∘ f) := Filter.EventuallyEq.symm htan
    rw [hev.mvfderiv_eq,
      TauCeti.mvfderiv_comp_apply_of_differentiableAt hv (hf.mdifferentiableAt (by simp))]
  rw [hbK, hgauss, htan', real_inner_comm]

/-- Codimension-`1` single-unit-normal form of
`divergence_eq_surface_divergence_of_parallel_tangent`. -/
theorem divergence_eq_surface_divergence_of_parallel_tangent_unitNormal {f : M → F} {p : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f p)
    (hiso : ∀ q (u w : TangentSpace I q), ⟪u, w⟫_ℝ = ⟪mvfderiv I f q u, mvfderiv I f q w⟫_ℝ)
    (hdim : Module.finrank ℝ F = Module.finrank ℝ E + 1)
    {n : F} (hn_mem : n ∈ TauCeti.normalSubspace I f p) (hn_norm : ‖n‖ = 1)
    {v : F → F} (hv : DifferentiableAt ℝ v (f p)) {Y : ∀ q : M, TangentSpace I q}
    (hY : MDifferentiableAt I I.tangent (fun q ↦ (⟨q, Y q⟩ : TangentBundle I M)) p)
    (htan : ∀ᶠ q in 𝓝 p, v (f q) = mvfderiv I f q (Y q))
    (hpar : ∀ᶠ t in 𝓝 (0 : ℝ), ⟪v (f p + t • n), n⟫_ℝ = 0) :
    TauCeti.Manifold.divergence 𝓘(ℝ, F) v (f p) = TauCeti.Manifold.divergence I Y p := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := 2) (by norm_num)
  refine divergence_eq_surface_divergence_of_parallel_tangent I hf hiso hv hY htan fun w hw ↦ ?_
  rw [normalSubspace_eq_span_unitNormal I (injective_mvfderiv_of_isometric I (hiso p))
    hdim hn_mem hn_norm, Submodule.mem_span_singleton] at hw
  obtain ⟨c, rfl⟩ := hw
  have hcont : ContinuousAt (fun t : ℝ ↦ t * c) 0 :=
    (continuous_id.mul continuous_const).continuousAt
  filter_upwards [hcont.eventually (by simpa only [zero_mul] using hpar)] with t ht
  rw [smul_smul, real_inner_smul_right, ht, mul_zero]

end ParallelTangentTheorem

/-! ### Normal retractions, CPM gradient & Laplace–Beltrami identities, and sphere retraction -/

section RetractionHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma normalRetraction_apply_self {f : M → F} {r : F → M} {V : Set M} {δ : ℝ} (hδ : 0 < δ)
    (hret : ∀ q ∈ V, ∀ w ∈ TauCeti.normalSubspace I f q, ‖w‖ < δ → r (f q + w) = q)
    {q : M} (hq : q ∈ V) : r (f q) = q := by
  simpa only [add_zero] using hret q hq 0 (Submodule.zero_mem _) (by simpa using hδ)

private lemma eventually_normalRetraction_add_smul {f : M → F} {r : F → M} {V : Set M} {δ : ℝ}
    (hret : ∀ q ∈ V, ∀ w ∈ TauCeti.normalSubspace I f q, ‖w‖ < δ → r (f q + w) = q)
    {q : M} (hq : q ∈ V) {w w' : F} (hw : w ∈ TauCeti.normalSubspace I f q) (hwδ : ‖w‖ < δ)
    (hw' : w' ∈ TauCeti.normalSubspace I f q) :
    ∀ᶠ t in 𝓝 (0 : ℝ), r ((f q + w) + t • w') = q := by
  have hcont : ContinuousAt (fun t : ℝ ↦ ‖w + t • w'‖) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).norm.continuousAt
  filter_upwards [hcont.eventually (isOpen_Iio.mem_nhds (by simpa using hwδ))] with t ht
  rw [add_assoc]
  exact hret q hq (w + t • w') (Submodule.add_mem _ hw (Submodule.smul_mem _ t hw')) ht

end RetractionHelpers

section GeneralRetraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- CPM gradient identity for a local normal retraction: if `f : M → F` has isometric differential
at `p`, `r : F → M` is differentiable at `f p` and retracts normal fibers of radius `δ > 0` over
an open neighborhood `V` of `p`, and `u : M → ℝ` is differentiable at `p`, then
`∇ (u ∘ r) (f p) = mvfderiv I f p (TauCeti.Manifold.mgradient I u p)`. -/
theorem gradient_comp_normalRetraction_eq_mgradient [IsManifold I 1 M] {f : M → F} {p : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f p)
    (hiso : ∀ v w : TangentSpace I p, ⟪v, w⟫_ℝ = ⟪mvfderiv I f p v, mvfderiv I f p w⟫_ℝ)
    {r : F → M} (hr : MDifferentiableAt 𝓘(ℝ, F) I r (f p)) {V : Set M} (hV : IsOpen V)
    (hp : p ∈ V) {δ : ℝ} (hδ : 0 < δ)
    (hret : ∀ q ∈ V, ∀ w ∈ TauCeti.normalSubspace I f q, ‖w‖ < δ → r (f q + w) = q)
    {u : M → ℝ} (hu : MDifferentiableAt I 𝓘(ℝ) u p) :
    ∇ (u ∘ r) (f p) = mvfderiv I f p (TauCeti.Manifold.mgradient I u p) := by
  have hrfp : r (f p) = p := normalRetraction_apply_self hδ hret hp
  have hur_diff : DifferentiableAt ℝ (u ∘ r) (f p) :=
    mdifferentiableAt_iff_differentiableAt.mp ((hrfp ▸ hu).comp (f p) hr)
  have hconst : ∀ w ∈ TauCeti.normalSubspace I f p,
      ∀ᶠ t in 𝓝 (0 : ℝ), (u ∘ r) (f p + t • w) = (u ∘ r) (f p) := fun w hw ↦ by
    filter_upwards [eventually_normalRetraction_add_smul hret hp (Submodule.zero_mem _)
      (by simpa using hδ) hw] with t ht
    simp only [Function.comp_apply, add_zero] at ht ⊢; rw [ht, hrfp]
  have hgrad := gradient_eq_mgradient_of_const_along_normal I hf hiso hur_diff hconst
  have hev : (u ∘ r) ∘ f =ᶠ[𝓝 p] u := by
    filter_upwards [hV.mem_nhds hp] with q hq
    simp [Function.comp_apply, normalRetraction_apply_self hδ hret hq]
  rwa [TauCeti.Manifold.mgradient_def, hev.mvfderiv_eq, ← TauCeti.Manifold.mgradient_def] at hgrad

section C2Retraction

variable [IsManifold I 2 M] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- CPM Laplace–Beltrami identity for a local `C²` normal retraction: if `f : M → F` is a `C²`
isometric immersion, `r : F → M` is `C²` on an open neighborhood `U` of `f p` retracting normal
fibers of radius `δ > 0` over an open neighborhood `V` of `p`, and `u : M → ℝ` is `C²`, then
`Δ (u ∘ r) (f p) = TauCeti.Manifold.laplaceBeltrami I u p`. -/
theorem laplacian_comp_normalRetraction_eq_laplaceBeltrami {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) 2 f)
    (hiso : ∀ q (v₁ v₂ : TangentSpace I q), ⟪v₁, v₂⟫_ℝ = ⟪mvfderiv I f q v₁, mvfderiv I f q v₂⟫_ℝ)
    {r : F → M} {U : Set F} (hU : IsOpen U) {p : M} (hfp : f p ∈ U)
    (hr : ContMDiffOn 𝓘(ℝ, F) I 2 r U) {V : Set M} (hV : IsOpen V) (hp : p ∈ V) {δ : ℝ}
    (hδ : 0 < δ) (hret : ∀ q ∈ V, ∀ w ∈ TauCeti.normalSubspace I f q, ‖w‖ < δ → r (f q + w) = q)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) :
    Δ (u ∘ r) (f p) = TauCeti.Manifold.laplaceBeltrami I u p := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := 2) (by norm_num)
  have hur_c2 : ContDiffAt ℝ 2 (u ∘ r) (f p) :=
    contMDiffAt_iff_contDiffAt.mp (hu.contMDiffAt.comp (f p) (hr.contMDiffAt (hU.mem_nhds hfp)))
  have hgrad_diff : DifferentiableAt ℝ (∇ (u ∘ r)) (f p) :=
    (InnerProductSpace.toDual ℝ F).symm.differentiableAt.comp (f p)
      ((hur_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  have hlap_eq : Δ (u ∘ r) (f p) = TauCeti.Manifold.divergence 𝓘(ℝ, F) (∇ (u ∘ r)) (f p) := by
    rw [← TauCeti.Manifold.laplaceBeltrami_eq_laplacian_of_differentiableAt_gradient hgrad_diff,
      TauCeti.Manifold.laplaceBeltrami_def,
      show TauCeti.Manifold.mgradient 𝓘(ℝ, F) (u ∘ r) = ∇ (u ∘ r) from
        funext fun y ↦ TauCeti.Manifold.mgradient_eq_gradient_of_eq rfl (u ∘ r) y]
  rw [hlap_eq, TauCeti.Manifold.laplaceBeltrami_def]
  refine divergence_eq_surface_divergence_of_parallel_tangent I (hf p) hiso hgrad_diff
    (TauCeti.Manifold.mdifferentiable_mgradient hu p) ?_ ?_
  · filter_upwards [hV.mem_nhds hp, hf.continuous.continuousAt.eventually (hU.mem_nhds hfp)]
      with q hqV hqU
    exact gradient_comp_normalRetraction_eq_mgradient I ((hf q).mdifferentiableAt (by simp))
      (hiso q) ((hr.contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp))
      hV hqV hδ hret ((hu q).mdifferentiableAt (by simp))
  · intro w hw
    have hcont_ray : ContinuousAt (fun t : ℝ ↦ f p + t • w) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hrayδ : ∀ᶠ t in 𝓝 (0 : ℝ), ‖t • w‖ < δ :=
      ((continuous_id.smul continuous_const).norm.continuousAt).eventually
        (isOpen_Iio.mem_nhds (by simpa using hδ))
    filter_upwards [hcont_ray.eventually (hU.mem_nhds (by simpa using hfp)), hrayδ] with t htU htδ
    have hry : r (f p + t • w) = p := hret p hp (t • w) (Submodule.smul_mem _ t hw) htδ
    have hur_y : DifferentiableAt ℝ (u ∘ r) (f p + t • w) :=
      mdifferentiableAt_iff_differentiableAt.mp (((hry ▸ hu p).mdifferentiableAt (by simp)).comp _
        ((hr.contMDiffAt (hU.mem_nhds htU)).mdifferentiableAt (by simp)))
    have hconst_s : ∀ᶠ s in 𝓝 (0 : ℝ),
        (u ∘ r) ((f p + t • w) + s • w) = (u ∘ r) (f p + t • w) := by
      filter_upwards [eventually_normalRetraction_add_smul hret hp
        (Submodule.smul_mem _ t hw) htδ hw] with s hs
      simp only [Function.comp_apply, hs, hry]
    exact inner_gradient_eq_zero_of_eventually_const hur_y hconst_s

private lemma laplacian_reextended_eq {f : M → F} {r : F → M} {x : F} (hr : ContinuousAt r x)
    {V : Set M} (hV : IsOpen V) (hrx : r x ∈ V) (hretV : ∀ q ∈ V, r (f q) = q) (uS : M → ℝ) :
    (Δ ((uS ∘ r) ∘ (f ∘ r))) x = Δ (uS ∘ r) x :=
  (InnerProductSpace.laplacian_congr_nhds
    ((hr.eventually (hV.mem_nhds hrx)).mono fun _ hy ↦ by
      simp [Function.comp_apply, hretV _ hy])).eq_of_nhds

/-- On `S`, the explicit ambient CPM heat step `cpmHeatExtStep (f ∘ r) h α (uS ∘ r) (f p)`
coincides with the intrinsic forward-Euler surface heat step `surfaceHeatStep I h α uS p`. -/
theorem cpmHeatExtStep_eq_surfaceHeatStep {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) 2 f)
    (hiso : ∀ q (v₁ v₂ : TangentSpace I q), ⟪v₁, v₂⟫_ℝ = ⟪mvfderiv I f q v₁, mvfderiv I f q v₂⟫_ℝ)
    {r : F → M} {U : Set F} (hU : IsOpen U) {p : M} (hfp : f p ∈ U)
    (hr : ContMDiffOn 𝓘(ℝ, F) I 2 r U) {V : Set M} (hV : IsOpen V) (hp : p ∈ V) {δ : ℝ}
    (hδ : 0 < δ) (hret : ∀ q ∈ V, ∀ w ∈ TauCeti.normalSubspace I f q, ‖w‖ < δ → r (f q + w) = q)
    (h α : ℝ) {uS : M → ℝ} (huS : ContMDiff I 𝓘(ℝ) 2 uS) :
    cpmHeatExtStep (f ∘ r) h α (uS ∘ r) (f p) = surfaceHeatStep I h α uS p := by
  have hrfp : r (f p) = p := normalRetraction_apply_self hδ hret hp
  rw [cpmHeatExtStep_apply, surfaceHeatStep_apply]
  simp only [Function.comp_apply, hrfp]
  rw [laplacian_reextended_eq (hr.continuousOn.continuousAt (hU.mem_nhds hfp)) hV (hrfp.symm ▸ hp)
      (fun _ hq ↦ normalRetraction_apply_self hδ hret hq) uS,
    laplacian_comp_normalRetraction_eq_laplaceBeltrami I hf hiso hU hfp hr hV hp hδ hret huS]

/-- On `S`, the explicit ambient CPM wave step
`cpmWaveExtStep (f ∘ r) h α (uS ∘ r) (uPrevS ∘ r) (f p)` coincides with the intrinsic
centered-difference surface wave step `surfaceWaveStep I h α uS uPrevS p`. -/
theorem cpmWaveExtStep_eq_surfaceWaveStep {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) 2 f)
    (hiso : ∀ q (v₁ v₂ : TangentSpace I q), ⟪v₁, v₂⟫_ℝ = ⟪mvfderiv I f q v₁, mvfderiv I f q v₂⟫_ℝ)
    {r : F → M} {U : Set F} (hU : IsOpen U) {p : M} (hfp : f p ∈ U)
    (hr : ContMDiffOn 𝓘(ℝ, F) I 2 r U) {V : Set M} (hV : IsOpen V) (hp : p ∈ V) {δ : ℝ}
    (hδ : 0 < δ) (hret : ∀ q ∈ V, ∀ w ∈ TauCeti.normalSubspace I f q, ‖w‖ < δ → r (f q + w) = q)
    (h α : ℝ) {uS : M → ℝ} (huS : ContMDiff I 𝓘(ℝ) 2 uS) (uPrevS : M → ℝ) :
    cpmWaveExtStep (f ∘ r) h α (uS ∘ r) (uPrevS ∘ r) (f p) =
      surfaceWaveStep I h α uS uPrevS p := by
  have hrfp : r (f p) = p := normalRetraction_apply_self hδ hret hp
  rw [cpmWaveExtStep_apply, surfaceWaveStep_apply]
  simp only [Function.comp_apply, hrfp]
  rw [laplacian_reextended_eq (hr.continuousOn.continuousAt (hU.mem_nhds hfp)) hV (hrfp.symm ▸ hp)
      (fun _ hq ↦ normalRetraction_apply_self hδ hret hq) uS,
    laplacian_comp_normalRetraction_eq_laplaceBeltrami I hf hiso hU hfp hr hV hp hδ hret huS]

end C2Retraction

end GeneralRetraction

/-- On `S`, the ambient CPM wave ghost-step initialization agrees with `surfaceWaveGhost` whenever
`r (f p) = p`. -/
theorem cpmWaveExtGhost_eq_surfaceWaveGhost {N G : Type*} {f : N → G} {r : G → N} {p : N}
    (hrfp : r (f p) = p) (h : ℝ) (u₀ V₀ : N → ℝ) :
    cpmWaveExtGhost (f ∘ r) h (u₀ ∘ r) (V₀ ∘ r) (f p) = surfaceWaveGhost h u₀ V₀ p := by
  simp [Function.comp_apply, hrfp]

/-! ### Concrete unit-sphere CPM identities -/

section UnitSphereCPM

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {n : ℕ} [Fact (Module.finrank ℝ F = n + 1)]

/-- At every `p : Metric.sphere (0 : F) 1`, `TauCeti.normalSubspace (𝓡 n) Subtype.val p = ℝ ∙ p`. -/
theorem normalSubspace_coe_sphere (p : Metric.sphere (0 : F) 1) :
    TauCeti.normalSubspace (𝓡 n) (Subtype.val : Metric.sphere (0 : F) 1 → F) p = ℝ ∙ (p : F) := by
  rw [← orthogonal_range_mvfderiv_eq_normalSubspace (𝓡 n), range_mvfderiv_subtypeVal,
    Submodule.orthogonal_orthogonal]

/-- The radial closest-point retraction `sphereClosestPointSub p₀` is `C^m` on `{0}ᶜ`. -/
theorem contMDiffOn_sphereClosestPointSub_compl_zero {m : ℕ∞ω} (p₀ : Metric.sphere (0 : F) 1) :
    ContMDiffOn 𝓘(ℝ, F) (𝓡 n) m (sphereClosestPointSub p₀) ({0}ᶜ : Set F) := by
  let U : TopologicalSpace.Opens F := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hnorm : ContMDiff 𝓘(ℝ, F) (𝓡 n) m (sphereClosestPointSub p₀ ∘ (Subtype.val : U → F)) := by
    refine (TauCeti.contMDiff_normalize_sphere (E := F) (n := n) (m := m)).congr fun x ↦ ?_
    ext; rw [Function.comp_apply, sphereClosestPointSub_of_ne_zero p₀ x.2]; rfl
  exact fun y hy ↦ (contMDiffAt_subtype_iff.mp (hnorm ⟨y, hy⟩)).contMDiffWithinAt

/-- Normal vectors `w ∈ TauCeti.normalSubspace (𝓡 n) Subtype.val q` with `‖w‖ < 1` satisfy
`sphereClosestPointSub p₀ (q + w) = q`. -/
theorem sphereClosestPointSub_add_normal (p₀ q : Metric.sphere (0 : F) 1) {w : F}
    (hw : w ∈ TauCeti.normalSubspace (𝓡 n) (Subtype.val : Metric.sphere (0 : F) 1 → F) q)
    (hw1 : ‖w‖ < 1) : sphereClosestPointSub p₀ ((q : F) + w) = q := by
  rw [normalSubspace_coe_sphere] at hw
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hq1 : ‖(q : F)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  have ht_abs : |t| < 1 := by simpa only [norm_smul, Real.norm_eq_abs, hq1, mul_one] using hw1
  have ht_pos : 0 < 1 + t := by linarith [(abs_lt.mp ht_abs).1]
  have hne : (1 + t) • (q : F) ≠ 0 := smul_ne_zero ht_pos.ne' (ne_zero_of_mem_unit_sphere q)
  rw [show (q : F) + t • (q : F) = (1 + t) • (q : F) by rw [add_smul, one_smul]]
  ext; rw [sphereClosestPointSub_of_ne_zero p₀ hne]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hq1, mul_one, smul_smul,
    inv_mul_cancel₀ ht_pos.ne', one_smul]

variable [FiniteDimensional ℝ F]

/-- Unit-sphere CPM gradient theorem for `u : Metric.sphere (0 : F) 1 → ℝ` differentiable at `p`. -/
theorem gradient_comp_sphereClosestPointSub_eq_mgradient (p₀ p : Metric.sphere (0 : F) 1)
    {u : Metric.sphere (0 : F) 1 → ℝ} (hu : MDifferentiableAt (𝓡 n) 𝓘(ℝ) u p) :
    ∇ (u ∘ sphereClosestPointSub p₀) (p : F) =
      mvfderiv (𝓡 n) Subtype.val p (TauCeti.Manifold.mgradient (𝓡 n) u p) :=
  gradient_comp_normalRetraction_eq_mgradient (𝓡 n)
    ((contMDiff_coe_sphere p).mdifferentiableAt one_ne_zero) (TauCeti.inner_tangentSpace_sphere p)
    (((contMDiffOn_sphereClosestPointSub_compl_zero (m := 1) p₀).contMDiffAt
      (isOpen_compl_singleton.mem_nhds (ne_zero_of_mem_unit_sphere p))).mdifferentiableAt
      one_ne_zero)
    isOpen_univ (mem_univ p) zero_lt_one
    (fun q _ _ hw hw1 ↦ sphereClosestPointSub_add_normal p₀ q hw hw1) hu

/-- Unit-sphere CPM Laplace–Beltrami theorem for `C²` functions `u : Metric.sphere (0 : F) 1 → ℝ`.
-/
theorem laplacian_comp_sphereClosestPointSub_eq_laplaceBeltrami (p₀ p : Metric.sphere (0 : F) 1)
    {u : Metric.sphere (0 : F) 1 → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 u) :
    Δ (u ∘ sphereClosestPointSub p₀) (p : F) = TauCeti.Manifold.laplaceBeltrami (𝓡 n) u p :=
  laplacian_comp_normalRetraction_eq_laplaceBeltrami (𝓡 n) contMDiff_coe_sphere
    TauCeti.inner_tangentSpace_sphere isOpen_compl_singleton (ne_zero_of_mem_unit_sphere p)
    (contMDiffOn_sphereClosestPointSub_compl_zero p₀) isOpen_univ (mem_univ p) zero_lt_one
    (fun q _ _ hw hw1 ↦ sphereClosestPointSub_add_normal p₀ q hw hw1) hu

/-- Unit-sphere specialization of `cpmHeatExtStep_eq_surfaceHeatStep`. -/
theorem cpmHeatExtStep_sphereClosestPoint_eq_surfaceHeatStep (p₀ p : Metric.sphere (0 : F) 1)
    (h α : ℝ) {uS : Metric.sphere (0 : F) 1 → ℝ} (huS : ContMDiff (𝓡 n) 𝓘(ℝ) 2 uS) :
    cpmHeatExtStep (sphereClosestPoint p₀) h α (uS ∘ sphereClosestPointSub p₀) (p : F) =
      surfaceHeatStep (𝓡 n) h α uS p := by
  have hcomp : (uS ∘ sphereClosestPointSub p₀) ∘ sphereClosestPoint p₀ =
      uS ∘ sphereClosestPointSub p₀ := funext fun x ↦ by simp [sphereClosestPoint_def]
  rw [cpmHeatExtStep_apply, surfaceHeatStep_apply, hcomp]
  simp only [Function.comp_apply, sphereClosestPoint_def, sphereClosestPointSub_coe]
  rw [laplacian_comp_sphereClosestPointSub_eq_laplaceBeltrami p₀ p huS]

/-- Unit-sphere specialization of `cpmWaveExtStep_eq_surfaceWaveStep`. -/
theorem cpmWaveExtStep_sphereClosestPoint_eq_surfaceWaveStep (p₀ p : Metric.sphere (0 : F) 1)
    (h α : ℝ) {uS : Metric.sphere (0 : F) 1 → ℝ} (huS : ContMDiff (𝓡 n) 𝓘(ℝ) 2 uS)
    (uPrevS : Metric.sphere (0 : F) 1 → ℝ) :
    cpmWaveExtStep (sphereClosestPoint p₀) h α (uS ∘ sphereClosestPointSub p₀)
      (uPrevS ∘ sphereClosestPointSub p₀) (p : F) = surfaceWaveStep (𝓡 n) h α uS uPrevS p := by
  have hcomp : (uS ∘ sphereClosestPointSub p₀) ∘ sphereClosestPoint p₀ =
      uS ∘ sphereClosestPointSub p₀ := funext fun x ↦ by simp [sphereClosestPoint_def]
  rw [cpmWaveExtStep_apply, surfaceWaveStep_apply, hcomp]
  simp only [Function.comp_apply, sphereClosestPoint_def, sphereClosestPointSub_coe]
  rw [laplacian_comp_sphereClosestPointSub_eq_laplaceBeltrami p₀ p huS]

end UnitSphereCPM

section TwoSphereCPM

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- Specialization of `gradient_comp_sphereClosestPointSub_eq_mgradient` to `S² ⊂ ℝ³`. -/
theorem gradient_comp_sphereClosestPointSub_fin3_eq_mgradient
    (p₀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ}
    (hu : MDifferentiableAt (𝓡 2) 𝓘(ℝ) u p) :
    ∇ (u ∘ sphereClosestPointSub p₀) (p : EuclideanSpace ℝ (Fin 3)) =
      mvfderiv (𝓡 2) Subtype.val p (TauCeti.Manifold.mgradient (𝓡 2) u p) :=
  gradient_comp_sphereClosestPointSub_eq_mgradient p₀ p hu

/-- Specialization of `laplacian_comp_sphereClosestPointSub_eq_laplaceBeltrami` to `S² ⊂ ℝ³`. -/
theorem laplacian_comp_sphereClosestPointSub_fin3_eq_laplaceBeltrami
    (p₀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ} (hu : ContMDiff (𝓡 2) 𝓘(ℝ) 2 u) :
    Δ (u ∘ sphereClosestPointSub p₀) (p : EuclideanSpace ℝ (Fin 3)) =
      TauCeti.Manifold.laplaceBeltrami (𝓡 2) u p :=
  laplacian_comp_sphereClosestPointSub_eq_laplaceBeltrami p₀ p hu

end TwoSphereCPM

end Papers.arxiv_2409_03139
