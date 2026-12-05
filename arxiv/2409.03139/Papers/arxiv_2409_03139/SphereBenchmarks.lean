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

public import PaperLib.Geometry.Sphere.ColatitudeChart
public import Papers.arxiv_2409_03139.ClosestPoint
public import Papers.arxiv_2409_03139.MinimizingMovements
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Unit-Sphere Spherical Harmonics, Exact Heat and Wave Benchmarks, and Discrete `L_∞` Error

Analytical benchmark solutions and discrete narrow-band error metrics for minimizing movements
combined with the Closest Point Method on `S² ⊂ ℝ³`, verified under standard Lean axioms.

## Main declarations

- `sphereParam`, `image2_sphereParam_Icc_eq_sphere`, `exists_sphereParam_eq`: colatitude-azimuthal
  parametrization of `S²` over `[0, π] × [0, 2π]` and surjectivity.
- `laplaceBeltrami_add_smul_eigenfunctions`, `solvesSurfaceHeat_of_laplaceBeltrami_eigenfunction`,
  `solvesSurfaceWave_of_laplaceBeltrami_eigenfunction`, `eigenfunctionWave_add_period`: classical
  eigenfunction PDE solutions and temporal periods on `C²` Riemannian manifolds.
- `inner_gradient_of_homogeneous`, `laplaceBeltrami_sphere_of_homogeneous_harmonic`: Euler's
  homogeneous gradient identity and CPM restriction of degree-`l` harmonic functions to spheres.
- `sphereHarmonicZ`, `polyY60`, `polyY65`, `sphericalHarmonicCond2`,
  `sphericalHarmonicCond2_icosahedral_peaks`, `exactSphereHeatCond1`, `exactSphereHeatCond2`,
  `exactSphereWaveCond1`, `exactSphereWaveCond2`: exact unit-sphere spherical-harmonic heat and
  wave solutions and icosahedral peak symmetry.
- `discreteBandReextend`, `discreteClosestPointSupError`, `nonempty_discreteBand_sphere`: discrete
  narrow-band re-extension and `L_∞` closest-point error semi-metric properties.

## Source correspondence

Corresponds to `arXiv:2409.03139v1` (`main.tex`, lines 517–807):
`\label{heat_interp}`–`\label{extrapolate2}`, unit-sphere heat and wave
benchmarks, and discrete `L_∞` closest-point error. Source discrepancies: None.
-/

public section
noncomputable section

namespace Papers.arxiv_2409_03139

open Bundle Filter InnerProductSpace Set Topology
open scoped ContDiff Gradient InnerProductSpace Laplacian Manifold Matrix

/-! ### Colatitude-azimuthal parametrization of the unit sphere `S²` -/

/-- `WithLp.toLp 2 (Geometry.Sphere.colatUnitRadial θ φ)` lies on `Metric.sphere 0 1`. -/
theorem mem_sphere_toLp_colatUnitRadial (θ φ : ℝ) :
    (WithLp.toLp 2 (Geometry.Sphere.colatUnitRadial θ φ) : EuclideanSpace ℝ (Fin 3)) ∈
      Metric.sphere 0 1 := by
  let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (Geometry.Sphere.colatUnitRadial θ φ)
  have hsq : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [v, Real.norm_eq_abs, sq_abs]
    simpa only [dotProduct, sq] using Geometry.Sphere.colatUnitRadial_dot_self θ φ
  exact mem_sphere_zero_iff_norm.mpr ((sq_eq_one_iff.mp hsq).resolve_right
    (by linarith [norm_nonneg v]))

/-- Spherical-coordinate map `(θ, φ) ↦ (sin θ cos φ, sin θ sin φ, cos θ)` into `S²`. -/
def sphereParam (θ φ : ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨WithLp.toLp 2 (Geometry.Sphere.colatUnitRadial θ φ), mem_sphere_toLp_colatUnitRadial θ φ⟩
theorem sphereParam_def (θ φ : ℝ) :
    sphereParam θ φ = ⟨WithLp.toLp 2 (Geometry.Sphere.colatUnitRadial θ φ),
      mem_sphere_toLp_colatUnitRadial θ φ⟩ := by rfl
/-- Ambient coercion of `sphereParam θ φ` to `EuclideanSpace ℝ (Fin 3)`. -/
theorem coe_sphereParam (θ φ : ℝ) : (sphereParam θ φ : EuclideanSpace ℝ (Fin 3)) =
    WithLp.toLp 2 (Geometry.Sphere.colatUnitRadial θ φ) := by rfl
@[simp] theorem coe_sphereParam_apply_zero (θ φ : ℝ) :
    (sphereParam θ φ : EuclideanSpace ℝ (Fin 3)) 0 = Real.sin θ * Real.cos φ := by rfl
@[simp] theorem coe_sphereParam_apply_one (θ φ : ℝ) :
    (sphereParam θ φ : EuclideanSpace ℝ (Fin 3)) 1 = Real.sin θ * Real.sin φ := by rfl
@[simp] theorem coe_sphereParam_apply_two (θ φ : ℝ) :
    (sphereParam θ φ : EuclideanSpace ℝ (Fin 3)) 2 = Real.cos θ := by rfl

/-- Surjectivity of `sphereParam` onto `Metric.sphere 0 1` over `θ ∈ [0, π]` and `φ ∈ [0, 2π]`. -/
theorem image2_sphereParam_Icc_eq_sphere :
    {x : EuclideanSpace ℝ (Fin 3) | ∃ θ ∈ Set.Icc 0 Real.pi, ∃ φ ∈ Set.Icc 0 (2 * Real.pi),
      (sphereParam θ φ : EuclideanSpace ℝ (Fin 3)) = x} = Metric.sphere 0 1 := by
  ext x; simp only [Set.mem_ofPred]
  refine ⟨fun ⟨θ, _, φ, _, h⟩ ↦ h ▸ (sphereParam θ φ).2, fun hx ↦ ?_⟩
  have hx_sq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    have h2 : ‖x‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp hx, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h2
    simpa only [Real.norm_eq_abs, sq_abs, add_assoc] using h2
  have hx2_sq : x 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  let θ : ℝ := Real.arccos (x 2); let z : ℂ := ⟨x 0, x 1⟩
  have hcosθ : Real.cos θ = x 2 := Real.cos_arccos (by nlinarith) (by nlinarith)
  have hznorm : ‖z‖ = Real.sin θ := by
    rw [Complex.norm_def, Complex.normSq_mk, Real.sin_arccos]
    exact congrArg Real.sqrt (by nlinarith [hx_sq])
  have hz_cos : Real.sin θ * Real.cos (Complex.arg z) = x 0 := by
    simpa only [hznorm] using Complex.norm_mul_cos_arg z
  have hz_sin : Real.sin θ * Real.sin (Complex.arg z) = x 1 := by
    simpa only [hznorm] using Complex.norm_mul_sin_arg z
  let φ : ℝ := if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi
  have hφ_mem : φ ∈ Set.Icc 0 (2 * Real.pi) := by
    dsimp only [φ]; split_ifs with harg
    · exact ⟨harg, (Complex.arg_le_pi z).trans (by linarith [Real.pi_pos])⟩
    · exact ⟨by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos], by linarith⟩
  refine ⟨θ, ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, φ, hφ_mem, ?_⟩
  ext i; fin_cases i
  · dsimp only [φ]; split_ifs <;> simpa [coe_sphereParam, Geometry.Sphere.colatUnitRadial_def,
      Real.cos_add_two_pi] using hz_cos
  · dsimp only [φ]; split_ifs <;> simpa [coe_sphereParam, Geometry.Sphere.colatUnitRadial_def,
      Real.sin_add_two_pi] using hz_sin
  · simpa [coe_sphereParam, Geometry.Sphere.colatUnitRadial_def] using hcosθ

/-- Every point on `Metric.sphere 0 1` in `ℝ³` equals `sphereParam θ φ` for some `θ ∈ [0, π]`
and `φ ∈ [0, 2π]`. -/
theorem exists_sphereParam_eq (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ θ ∈ Set.Icc 0 Real.pi, ∃ φ ∈ Set.Icc 0 (2 * Real.pi), sphereParam θ φ = p := by
  have hp : (p : EuclideanSpace ℝ (Fin 3)) ∈ {x : EuclideanSpace ℝ (Fin 3) |
      ∃ θ ∈ Set.Icc 0 Real.pi, ∃ φ ∈ Set.Icc 0 (2 * Real.pi),
        (sphereParam θ φ : EuclideanSpace ℝ (Fin 3)) = x} :=
    image2_sphereParam_Icc_eq_sphere.symm ▸ p.2
  rcases hp with ⟨θ, hθ, φ, hφ, heq⟩; exact ⟨θ, hθ, φ, hφ, Subtype.ext heq⟩

/-! ### Separation of variables for surface heat and wave equations on Riemannian manifolds -/

section EigenfunctionPDE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- For `C²` `laplaceBeltrami` eigenfunctions `Φ₁` and `Φ₂` sharing eigenvalue `-μ`, `Φ₁ + b • Φ₂`
is `C²` and has `laplaceBeltrami` eigenvalue `-μ`. -/
theorem laplaceBeltrami_add_smul_eigenfunctions {Φ₁ Φ₂ : M → ℝ} {μ : ℝ} (b : ℝ)
    (hΦ₁ : ContMDiff I 𝓘(ℝ) 2 Φ₁) (hΦ₂ : ContMDiff I 𝓘(ℝ) 2 Φ₂)
    (heig₁ : ∀ p, TauCeti.Manifold.laplaceBeltrami I Φ₁ p = -μ * Φ₁ p)
    (heig₂ : ∀ p, TauCeti.Manifold.laplaceBeltrami I Φ₂ p = -μ * Φ₂ p) :
    ContMDiff I 𝓘(ℝ) 2 (fun p ↦ Φ₁ p + b * Φ₂ p) ∧ ∀ p,
      TauCeti.Manifold.laplaceBeltrami I (fun q ↦ Φ₁ q + b * Φ₂ q) p =
        -μ * (Φ₁ p + b * Φ₂ p) := by
  have hb : ContMDiff I 𝓘(ℝ) 2 (b • Φ₂) := (contMDiff_const (I' := 𝓘(ℝ)) (c := b)).smul hΦ₂
  refine ⟨hΦ₁.add hb, fun p ↦ ?_⟩
  rw [show (fun q ↦ Φ₁ q + b * Φ₂ q) = Φ₁ + b • Φ₂ from rfl,
    TauCeti.Manifold.laplaceBeltrami_add I hΦ₁ hb p,
    TauCeti.Manifold.laplaceBeltrami_smul I b hΦ₂ p, heig₁ p, heig₂ p]; ring

/-- Separation of variables for `SolvesSurfaceHeat` from a `C²` eigenfunction of
`laplaceBeltrami`. -/
theorem solvesSurfaceHeat_of_laplaceBeltrami_eigenfunction (α : ℝ) {Φ : M → ℝ} {μ : ℝ}
    (hΦ : ContMDiff I 𝓘(ℝ) 2 Φ)
    (heig : ∀ p, TauCeti.Manifold.laplaceBeltrami I Φ p = -μ * Φ p) :
    SolvesSurfaceHeat I α Φ (fun t p ↦ Real.exp (-(α * μ) * t) * Φ p) := by
  rw [solvesSurfaceHeat_def]
  refine ⟨fun t _ ↦ (contMDiff_const (I' := 𝓘(ℝ)) (c := Real.exp (-(α * μ) * t))).smul hΦ,
    fun p ↦ by simp, fun t _ p ↦ ?_⟩
  rw [show (fun q ↦ Real.exp (-(α * μ) * t) * Φ q) = Real.exp (-(α * μ) * t) • Φ from rfl,
    TauCeti.Manifold.laplaceBeltrami_smul I _ hΦ p, heig p]
  exact ((((hasDerivAt_id' t).const_mul (-(α * μ))).exp).mul_const (Φ p)).congr_deriv (by ring)

/-- Separation of variables for `SolvesSurfaceWave` with zero initial velocity (`0 ≤ α * μ`). -/
theorem solvesSurfaceWave_of_laplaceBeltrami_eigenfunction {α : ℝ} {Φ : M → ℝ} {μ : ℝ}
    (hΦ : ContMDiff I 𝓘(ℝ) 2 Φ) (hαμ : 0 ≤ α * μ)
    (heig : ∀ p, TauCeti.Manifold.laplaceBeltrami I Φ p = -μ * Φ p) :
    SolvesSurfaceWave I α Φ 0 (fun t p ↦ Real.cos (Real.sqrt (α * μ) * t) * Φ p) := by
  set w : ℝ := Real.sqrt (α * μ); have hw_sq : w ^ 2 = α * μ := Real.sq_sqrt hαμ
  have hd1 : ∀ (s : ℝ) (p : M),
      HasDerivAt (fun r ↦ Real.cos (w * r) * Φ p) (-w * Real.sin (w * s) * Φ p) s := fun s p ↦
    ((((hasDerivAt_id' s).const_mul w).cos).mul_const (Φ p)).congr_deriv (by ring)
  rw [solvesSurfaceWave_def]
  refine ⟨fun t _ ↦ (contMDiff_const (I' := 𝓘(ℝ)) (c := Real.cos (w * t))).smul hΦ,
    fun p ↦ by simp, fun p ↦ (hd1 0 p).congr_deriv (by simp),
    fun p s _ ↦ (hd1 s p).differentiableAt.differentiableWithinAt, fun t _ p ↦ ?_⟩
  rw [show (fun s ↦ deriv (fun r ↦ Real.cos (w * r) * Φ p) s) =
      fun s ↦ -w * Real.sin (w * s) * Φ p from funext fun s ↦ (hd1 s p).deriv,
    show (fun q ↦ Real.cos (w * t) * Φ q) = Real.cos (w * t) • Φ from rfl,
    TauCeti.Manifold.laplaceBeltrami_smul I _ hΦ p, heig p]
  refine (((((hasDerivAt_id' t).const_mul w).sin).const_mul (-w)).mul_const (Φ p)).congr_deriv ?_
  linear_combination -(Real.cos (w * t) * Φ p) * hw_sq

end EigenfunctionPDE

/-- Temporal periodicity of `cos (√(α * μ) * t) * Φ p` with period `2 * π / √(α * μ)`. -/
theorem eigenfunctionWave_add_period {M : Type*} {α μ : ℝ} (hαμ : 0 < α * μ) (Φ : M → ℝ) (t : ℝ)
    (p : M) : Real.cos (Real.sqrt (α * μ) * (t + 2 * Real.pi / Real.sqrt (α * μ))) * Φ p =
      Real.cos (Real.sqrt (α * μ) * t) * Φ p := by
  have hsqrt : Real.sqrt (α * μ) ≠ 0 := (Real.sqrt_pos.mpr hαμ).ne'
  rw [show Real.sqrt (α * μ) * (t + 2 * Real.pi / Real.sqrt (α * μ)) =
    Real.sqrt (α * μ) * t + 2 * Real.pi by field_simp [hsqrt], Real.cos_add_two_pi]
/-- At one temporal period `t = 2 * π / √(α * μ)`, `cos (√(α * μ) * t) * Φ p` recovers `Φ p`. -/
theorem eigenfunctionWave_at_period {M : Type*} {α μ : ℝ} (hαμ : 0 < α * μ) (Φ : M → ℝ) (p : M) :
    Real.cos (Real.sqrt (α * μ) * (2 * Real.pi / Real.sqrt (α * μ))) * Φ p = Φ p := by
  simpa only [zero_add, mul_zero, Real.cos_zero, one_mul] using
    eigenfunctionWave_add_period hαμ Φ 0 p

/-! ### Homogeneous harmonic restriction theorem via the Closest Point Method -/

/-- Euler's homogeneous function identity `⟪x, ∇ P x⟫_ℝ = l * P x` for degree-`l` `P`. -/
theorem inner_gradient_of_homogeneous {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {P : F → ℝ} {x : F} (hP : DifferentiableAt ℝ P x) {l : ℕ}
    (hhom : ∀ r > 0, ∀ y, P (r • y) = r ^ l * P y) : ⟪x, ∇ P x⟫_ℝ = (l : ℝ) * P x := by
  have hγ : HasDerivAt (fun t : ℝ ↦ t • x) x 1 := by
    simpa only [one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const x
  have hP1 : HasFDerivAt P (fderiv ℝ P x) ((1 : ℝ) • x) := by
    simpa only [one_smul] using hP.hasFDerivAt
  have hev : (fun t : ℝ ↦ P (t • x)) =ᶠ[𝓝 (1 : ℝ)] fun t : ℝ ↦ t ^ l * P x := by
    filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with t ht using hhom t ht x
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ l * P x) ((l : ℝ) * P x) 1 :=
    ((hasDerivAt_pow l (1 : ℝ)).mul_const (P x)).congr_deriv (by simp)
  rw [real_inner_comm, inner_gradient_left]
  exact (hP1.comp_hasDerivAt 1 hγ).unique (hd.congr_of_eventuallyEq hev)

/-- Restriction of a `C²` positively homogeneous degree-`l` harmonic function `P : F → ℝ` to
`Metric.sphere (0 : F) 1` (`dim F = n + 1`) has `laplaceBeltrami` eigenvalue `-l(l + n - 1)`. -/
theorem laplaceBeltrami_sphere_of_homogeneous_harmonic {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ} [Fact (Module.finrank ℝ F = n + 1)]
    {P : F → ℝ} (hP : ContDiff ℝ 2 P) {l : ℕ}
    (hhom : ∀ r > 0, ∀ x, P (r • x) = r ^ l * P x) (hharm : ∀ x, Δ P x = 0) :
    ContMDiff (𝓡 n) 𝓘(ℝ) 2 (fun p : Metric.sphere (0 : F) 1 ↦ P p) ∧
      ∀ p : Metric.sphere (0 : F) 1,
        TauCeti.Manifold.laplaceBeltrami (𝓡 n) (fun q : Metric.sphere (0 : F) 1 ↦ P q) p =
          -((l : ℝ) * ((l : ℝ) + (n : ℝ) - 1)) * P p := by
  have hu : ContMDiff (𝓡 n) 𝓘(ℝ) 2 (fun p : Metric.sphere (0 : F) 1 ↦ P p) :=
    hP.contMDiff.comp (I' := 𝓘(ℝ, F)) contMDiff_coe_sphere
  refine ⟨hu, fun p ↦ ?_⟩
  rw [← laplacian_comp_sphereClosestPointSub_eq_laplaceBeltrami p p hu]
  set x : F := (p : F); have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hx0 : x ≠ 0 := ne_zero_of_mem_unit_sphere p
  have hev : ((fun q : Metric.sphere (0 : F) 1 ↦ P q) ∘ sphereClosestPointSub p) =ᶠ[𝓝 x]
      fun y : F ↦ ‖y‖ ^ (-(l : ℝ)) * P y := by
    filter_upwards [eventually_ne_nhds hx0] with y hy
    simp only [Function.comp_apply, sphereClosestPointSub_of_ne_zero p hy]
    rw [hhom ‖y‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr hy)) y, inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_neg (norm_nonneg y)]
  rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds,
    ((contDiffAt_norm ℝ hx0).rpow_const_of_ne (norm_ne_zero_iff.mpr hx0)).laplacian_fun_mul
      hP.contDiffAt, hharm x, mul_zero, zero_add,
    TauCeti.laplacian_norm_rpow_of_ne (-(l : ℝ)) hx0,
    (Fact.out : Module.finrank ℝ F = n + 1), Nat.cast_add, Nat.cast_one,
    inner_gradient_left, TauCeti.fderiv_norm_rpow_of_ne (-(l : ℝ)) hx0]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, hx1, Real.one_rpow, mul_one]
  rw [inner_gradient_of_homogeneous (hP.differentiable two_ne_zero x) hhom]; ring

/-! ### Degree-`1` and degree-`6` spherical harmonics and exact unit-sphere PDE benchmarks -/

section SphericalHarmonicsAndBenchmarks

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private lemma deriv_deriv_pow_real (k : ℕ) (t : ℝ) :
    deriv (deriv fun s : ℝ ↦ s ^ k) t = (k : ℝ) * ((k - 1 : ℕ) : ℝ) * t ^ (k - 2) := by
  rw [show deriv (fun s : ℝ ↦ s ^ k) = fun s ↦ (k : ℝ) * s ^ (k - 1) from
    funext fun s ↦ (hasDerivAt_pow k s).deriv]
  exact (((hasDerivAt_pow (k - 1) t).const_mul (k : ℝ)).deriv).trans (by rw [Nat.sub_sub]; ring)

private lemma gradient_coord_pow (i : Fin 3) (k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i ^ k) x =
      ((k : ℝ) * x i ^ (k - 1)) • EuclideanSpace.single i 1 := by
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  refine ((hasDerivAt_pow k (x i)).comp_hasFDerivAt x
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt).congr_fderiv ?_
  ext v; simp [toDual_apply_apply, EuclideanSpace.inner_single_left, mul_assoc]

private lemma laplacian_coord_pow (i : Fin 3) (k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i ^ k) x =
      (k : ℝ) * ((k - 1 : ℕ) : ℝ) * x i ^ (k - 2) := by
  let q : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hq_eq : ∀ y, q y = y i := fun y ↦ by simp [q]
  have h0 : Δ (⇑q) x = 0 := by
    rw [TauCeti.laplacian_eq_traceL, show fderiv ℝ (⇑q) = fun _ ↦ q from funext fun _ ↦ q.fderiv]
    simp
  have hg : ‖∇ (⇑q) x‖ = 1 := by
    rw [show (⇑q : _ → ℝ) = fun y ↦ y i ^ 1 by ext y; simp [q], gradient_coord_pow i 1 x]
    simp [pow_zero]
  simpa only [hq_eq, Function.comp_def, id_eq, deriv_deriv_pow_real, hg, h0, one_pow, mul_one,
    mul_zero, add_zero] using ((contDiff_id.pow k).contDiffAt (x := q x)).laplacian_comp (q := ⇑q)
      q.contDiff.contDiffAt

private lemma laplacian_monomial (a b c : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ a * (y 1 ^ b * y 2 ^ c)) x =
      (a : ℝ) * ((a - 1 : ℕ) : ℝ) * x 0 ^ (a - 2) * (x 1 ^ b * x 2 ^ c) +
        (b : ℝ) * ((b - 1 : ℕ) : ℝ) * x 0 ^ a * (x 1 ^ (b - 2) * x 2 ^ c) +
        (c : ℝ) * ((c - 1 : ℕ) : ℝ) * x 0 ^ a * (x 1 ^ b * x 2 ^ (c - 2)) := by
  have hf₀ : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ a) :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.pow a
  have hf₁ : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1 ^ b) :=
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.pow b
  have hf₂ : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2 ^ c) :=
    (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.pow c
  have h12 : ⟪∇ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1 ^ b) x,
      ∇ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2 ^ c) x⟫_ℝ = 0 := by
    rw [gradient_coord_pow, gradient_coord_pow]
    simp [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left]
  have h0_12 : ⟪∇ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ a) x,
      ∇ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1 ^ b * y 2 ^ c) x⟫_ℝ = 0 := by
    rw [gradient_coord_pow 0 a x, real_inner_smul_left, real_inner_comm, inner_gradient_left,
      fderiv_fun_mul (hf₁.differentiable two_ne_zero x) (hf₂.differentiable two_ne_zero x)]
    simp only [add_apply, smul_apply, smul_eq_mul, ← inner_gradient_left, gradient_coord_pow]
    simp [real_inner_smul_left, EuclideanSpace.inner_single_left]
  rw [hf₀.contDiffAt.laplacian_fun_mul (hf₁.mul hf₂).contDiffAt, h0_12,
    hf₁.contDiffAt.laplacian_fun_mul hf₂.contDiffAt, h12,
    laplacian_coord_pow, laplacian_coord_pow, laplacian_coord_pow]; ring

private lemma contDiff_and_laplacian_sum_monomial {m : ℕ} (w : Fin m → ℝ) (a b d : Fin m → ℕ) :
    (∀ {s}, ContDiff ℝ s (fun y : EuclideanSpace ℝ (Fin 3) ↦
      ∑ i, w i * (y 0 ^ a i * (y 1 ^ b i * y 2 ^ d i)))) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3),
        Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦
          ∑ i, w i * (y 0 ^ a i * (y 1 ^ b i * y 2 ^ d i))) x =
          ∑ i, w i * Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦
            y 0 ^ a i * (y 1 ^ b i * y 2 ^ d i)) x := by
  induction m with
  | zero => exact ⟨fun {_} ↦ by simpa [Fin.sum_univ_zero] using contDiff_const, fun x ↦ by simp⟩
  | succ m ih =>
    let f₀ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ y 0 ^ a 0 * (y 1 ^ b 0 * y 2 ^ d 0)
    have hf₀ : ∀ {s}, ContDiff ℝ s f₀ :=
      ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.pow (a 0)).mul
        (((EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.pow (b 0)).mul
          ((EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.pow (d 0)))
    obtain ⟨hG_s, hG_Δ⟩ := ih (fun i ↦ w i.succ) (fun i ↦ a i.succ) (fun i ↦ b i.succ)
      (fun i ↦ d i.succ)
    let G : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦
      ∑ i : Fin m, w i.succ * (y 0 ^ a i.succ * (y 1 ^ b i.succ * y 2 ^ d i.succ))
    have heq : (fun y : EuclideanSpace ℝ (Fin 3) ↦
        ∑ i : Fin (m + 1), w i * (y 0 ^ a i * (y 1 ^ b i * y 2 ^ d i))) = w 0 • f₀ + G := by
      ext y; simp [Fin.sum_univ_succ, f₀, G, smul_eq_mul]
    have hw0 : ContDiff ℝ 2 (w 0 • f₀) := hf₀.const_smul (w 0)
    have hG2 : ContDiff ℝ 2 G := hG_s
    refine ⟨fun {_} ↦ heq ▸ (hf₀.const_smul (w 0)).add hG_s, fun x ↦ ?_⟩
    rw [heq, hw0.contDiffAt.laplacian_add hG2.contDiffAt,
      InnerProductSpace.laplacian_smul (w 0) hf₀.contDiffAt, hG_Δ x, Fin.sum_univ_succ,
      smul_eq_mul]

/-- Degree-`1` zonal spherical harmonic `p ↦ p 2` (`cos θ` in colatitude coordinates) on `S²`. -/
def sphereHarmonicZ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  (p : EuclideanSpace ℝ (Fin 3)) 2
theorem sphereHarmonicZ_def (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereHarmonicZ p = (p : EuclideanSpace ℝ (Fin 3)) 2 := by rfl
@[simp] theorem sphereHarmonicZ_apply (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereHarmonicZ p = (p : EuclideanSpace ℝ (Fin 3)) 2 := by rfl
/-- In spherical coordinates `sphereParam θ φ`, `sphereHarmonicZ` evaluates to `cos θ`. -/
theorem sphereHarmonicZ_sphereParam (θ φ : ℝ) :
    sphereHarmonicZ (sphereParam θ φ) = Real.cos θ := by rfl
/-- `sphereHarmonicZ` is `C²` on `S²` with `laplaceBeltrami` eigenvalue `-2`. -/
theorem laplaceBeltrami_sphereHarmonicZ : ContMDiff (𝓡 2) 𝓘(ℝ) 2 sphereHarmonicZ ∧
    ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      TauCeti.Manifold.laplaceBeltrami (𝓡 2) sphereHarmonicZ p = -2 * sphereHarmonicZ p := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
  obtain ⟨hu, heig⟩ := laplaceBeltrami_sphere_of_homogeneous_harmonic (n := 2) (P := fun y ↦ L y)
    L.contDiff (l := 1) (fun r _ y ↦ by rw [map_smul, smul_eq_mul, pow_one])
    (fun x ↦ by simpa [L] using laplacian_coord_pow 2 1 x)
  exact ⟨hu, fun p ↦ (heig p).trans (by simp [L, sphereHarmonicZ_apply])⟩
/-- `sphereHarmonicZ` takes distinct values at the north and south poles of `S²`. -/
theorem exists_sphereHarmonicZ_ne :
    sphereHarmonicZ (sphereParam 0 0) ≠ sphereHarmonicZ (sphereParam Real.pi 0) := by
  simp; norm_num

/-- Homogeneous degree-`6` harmonic polynomial on `ℝ³` extending `Y_6^0`. -/
def polyY60 (x : EuclideanSpace ℝ (Fin 3)) : ℝ := (Real.sqrt (13 / Real.pi) / 32) *
  (231 * x 2 ^ 6 - 315 * x 2 ^ 4 * ‖x‖ ^ 2 + 105 * x 2 ^ 2 * ‖x‖ ^ 4 - 5 * ‖x‖ ^ 6)
theorem polyY60_def (x : EuclideanSpace ℝ (Fin 3)) :
    polyY60 x = (Real.sqrt (13 / Real.pi) / 32) *
      (231 * x 2 ^ 6 - 315 * x 2 ^ 4 * ‖x‖ ^ 2 + 105 * x 2 ^ 2 * ‖x‖ ^ 4 - 5 * ‖x‖ ^ 6) := by rfl
/-- `polyY60` is smooth (`C^∞`), positively homogeneous of degree `6`, and harmonic on `ℝ³`. -/
theorem contDiff_and_harmonic_polyY60 : ContDiff ℝ ∞ polyY60 ∧
    (∀ r > 0, ∀ x, polyY60 (r • x) = r ^ 6 * polyY60 x) ∧ ∀ x, Δ polyY60 x = 0 := by
  set c : ℝ := Real.sqrt (13 / Real.pi) / 32
  let w : Fin 10 → ℝ :=
    ![16 * c, -120 * c, -120 * c, 90 * c, 90 * c, 180 * c, -5 * c, -5 * c, -15 * c, -15 * c]
  let a : Fin 10 → ℕ := ![0, 2, 0, 4, 0, 2, 6, 0, 4, 2]
  let b : Fin 10 → ℕ := ![0, 0, 2, 0, 4, 2, 0, 6, 2, 4]
  let d : Fin 10 → ℕ := ![6, 4, 4, 2, 2, 2, 0, 0, 0, 0]
  obtain ⟨hs, hΔ⟩ := contDiff_and_laplacian_sum_monomial w a b d
  have hQ : polyY60 = fun y ↦ ∑ i : Fin 10, w i * (y 0 ^ a i * (y 1 ^ b i * y 2 ^ d i)) := by
    ext y; have hn : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs, add_assoc]
    rw [polyY60_def, show ‖y‖ ^ 4 = (‖y‖ ^ 2) ^ 2 by ring,
      show ‖y‖ ^ 6 = (‖y‖ ^ 2) ^ 3 by ring, hn]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, w, a, b, d, Matrix.cons_val_zero,
      Matrix.cons_val_succ]; ring
  refine ⟨hQ ▸ hs, fun r hr x ↦ ?_, fun x ↦ ?_⟩
  · simp only [polyY60_def, PiLp.smul_apply, smul_eq_mul, norm_smul,
      Real.norm_of_nonneg hr.le]; ring
  · rw [hQ, hΔ x]
    simp only [laplacian_monomial, Fin.sum_univ_succ, Fin.sum_univ_zero, w, a, b, d,
      Matrix.cons_val_zero, Matrix.cons_val_succ]; push_cast; ring

/-- Homogeneous degree-`6` harmonic polynomial on `ℝ³` extending `Y_6^5`. -/
def polyY65 (x : EuclideanSpace ℝ (Fin 3)) : ℝ := -(3 * Real.sqrt (2002 / Real.pi) / 32) * x 2 *
  (x 0 ^ 5 - 10 * x 0 ^ 3 * x 1 ^ 2 + 5 * x 0 * x 1 ^ 4)
theorem polyY65_def (x : EuclideanSpace ℝ (Fin 3)) :
    polyY65 x = -(3 * Real.sqrt (2002 / Real.pi) / 32) * x 2 *
      (x 0 ^ 5 - 10 * x 0 ^ 3 * x 1 ^ 2 + 5 * x 0 * x 1 ^ 4) := by rfl
/-- `polyY65` is smooth (`C^∞`), positively homogeneous of degree `6`, and harmonic on `ℝ³`. -/
theorem contDiff_and_harmonic_polyY65 : ContDiff ℝ ∞ polyY65 ∧
    (∀ r > 0, ∀ x, polyY65 (r • x) = r ^ 6 * polyY65 x) ∧ ∀ x, Δ polyY65 x = 0 := by
  set c : ℝ := -(3 * Real.sqrt (2002 / Real.pi) / 32)
  let w : Fin 3 → ℝ := ![c, -10 * c, 5 * c]; let a : Fin 3 → ℕ := ![5, 3, 1]
  let b : Fin 3 → ℕ := ![0, 2, 4]; let d : Fin 3 → ℕ := ![1, 1, 1]
  obtain ⟨hs, hΔ⟩ := contDiff_and_laplacian_sum_monomial w a b d
  have hQ : polyY65 = fun y ↦ ∑ i : Fin 3, w i * (y 0 ^ a i * (y 1 ^ b i * y 2 ^ d i)) := by
    ext y; rw [polyY65_def]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, w, a, b, d,
      Matrix.cons_val_zero, Matrix.cons_val_succ]; ring
  refine ⟨hQ ▸ hs,
    fun r _ x ↦ by simp only [polyY65_def, PiLp.smul_apply, smul_eq_mul]; ring, fun x ↦ ?_⟩
  rw [hQ, hΔ x]; simp only [laplacian_monomial, Fin.sum_univ_succ, Fin.sum_univ_zero, w, a, b, d,
    Matrix.cons_val_zero, Matrix.cons_val_succ]; push_cast; ring

/-- Degree-`6`, order-`0` zonal spherical harmonic `Y_6^0` on `S²`. -/
def sphericalHarmonicY60 (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ := polyY60 p
theorem sphericalHarmonicY60_def (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphericalHarmonicY60 p = polyY60 p := by rfl
@[simp] theorem sphericalHarmonicY60_apply (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphericalHarmonicY60 p = polyY60 p := by rfl
/-- Degree-`6`, order-`5` tesseral spherical harmonic `Y_6^5` on `S²`. -/
def sphericalHarmonicY65 (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ := polyY65 p
theorem sphericalHarmonicY65_def (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphericalHarmonicY65 p = polyY65 p := by rfl
@[simp] theorem sphericalHarmonicY65_apply (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphericalHarmonicY65 p = polyY65 p := by rfl
/-- Combined degree-`6` spherical harmonic `Y_6^0 + √(14 / 11) * Y_6^5` on `S²`. -/
def sphericalHarmonicCond2 (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  sphericalHarmonicY60 p + Real.sqrt (14 / 11) * sphericalHarmonicY65 p
theorem sphericalHarmonicCond2_def (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphericalHarmonicCond2 p =
      sphericalHarmonicY60 p + Real.sqrt (14 / 11) * sphericalHarmonicY65 p := by rfl
@[simp] theorem sphericalHarmonicCond2_apply
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphericalHarmonicCond2 p =
      sphericalHarmonicY60 p + Real.sqrt (14 / 11) * sphericalHarmonicY65 p := by rfl

/-- Colatitude-azimuthal expression for `sphericalHarmonicY60 (sphereParam θ φ)`. -/
theorem sphericalHarmonicY60_sphereParam (θ φ : ℝ) :
    sphericalHarmonicY60 (sphereParam θ φ) = (Real.sqrt (13 / Real.pi) / 32) *
      (231 * Real.cos θ ^ 6 - 315 * Real.cos θ ^ 4 + 105 * Real.cos θ ^ 2 - 5) := by
  rw [sphericalHarmonicY60_apply, polyY60_def, mem_sphere_zero_iff_norm.mp (sphereParam θ φ).2,
    coe_sphereParam_apply_two]; ring
/-- Colatitude-azimuthal expression for `sphericalHarmonicY65 (sphereParam θ φ)`. -/
theorem sphericalHarmonicY65_sphereParam (θ φ : ℝ) :
    sphericalHarmonicY65 (sphereParam θ φ) = -(3 * Real.sqrt (2002 / Real.pi) / 32) *
      Real.sin θ ^ 5 * Real.cos θ * Real.cos (5 * φ) := by
  have hcos5 : Real.cos (5 * φ) = Real.cos φ ^ 5 -
      10 * Real.cos φ ^ 3 * Real.sin φ ^ 2 + 5 * Real.cos φ * Real.sin φ ^ 4 := by
    rw [show (5 : ℝ) * φ = 2 * (2 * φ) + φ by ring]
    simp only [Real.cos_add, Real.cos_two_mul', Real.sin_two_mul]; ring
  rw [sphericalHarmonicY65_apply, polyY65_def, coe_sphereParam_apply_zero,
    coe_sphereParam_apply_one, coe_sphereParam_apply_two, hcos5]; ring

/-- `sphericalHarmonicY60` is `C²` on `S²` with `laplaceBeltrami` eigenvalue `-42`. -/
theorem laplaceBeltrami_sphericalHarmonicY60 : ContMDiff (𝓡 2) 𝓘(ℝ) 2 sphericalHarmonicY60 ∧
    ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      TauCeti.Manifold.laplaceBeltrami (𝓡 2) sphericalHarmonicY60 p =
        -42 * sphericalHarmonicY60 p := by
  obtain ⟨hs, hhom, hharm⟩ := contDiff_and_harmonic_polyY60
  obtain ⟨hu, heig⟩ :=
    laplaceBeltrami_sphere_of_homogeneous_harmonic (n := 2) (hs.of_le (by simp)) hhom hharm
  exact ⟨hu, fun p ↦ (heig p).trans (by push_cast; ring_nf; rfl)⟩
/-- `sphericalHarmonicY65` is `C²` on `S²` with `laplaceBeltrami` eigenvalue `-42`. -/
theorem laplaceBeltrami_sphericalHarmonicY65 : ContMDiff (𝓡 2) 𝓘(ℝ) 2 sphericalHarmonicY65 ∧
    ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      TauCeti.Manifold.laplaceBeltrami (𝓡 2) sphericalHarmonicY65 p =
        -42 * sphericalHarmonicY65 p := by
  obtain ⟨hs, hhom, hharm⟩ := contDiff_and_harmonic_polyY65
  obtain ⟨hu, heig⟩ :=
    laplaceBeltrami_sphere_of_homogeneous_harmonic (n := 2) (hs.of_le (by simp)) hhom hharm
  exact ⟨hu, fun p ↦ (heig p).trans (by push_cast; ring_nf; rfl)⟩
/-- `sphericalHarmonicCond2` is `C²` on `S²` with `laplaceBeltrami` eigenvalue `-42`. -/
theorem laplaceBeltrami_sphericalHarmonicCond2 : ContMDiff (𝓡 2) 𝓘(ℝ) 2 sphericalHarmonicCond2 ∧
    ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      TauCeti.Manifold.laplaceBeltrami (𝓡 2) sphericalHarmonicCond2 p =
        -42 * sphericalHarmonicCond2 p := by
  obtain ⟨hc0, he0⟩ := laplaceBeltrami_sphericalHarmonicY60
  obtain ⟨hc5, he5⟩ := laplaceBeltrami_sphericalHarmonicY65
  exact laplaceBeltrami_add_smul_eigenfunctions (𝓡 2) (Real.sqrt (14 / 11)) hc0 hc5 he0 he5

/-- Icosahedral peak symmetry: `sphericalHarmonicCond2` attains the identical peak value
`(1 / 2) * √(13 / π)` at the north pole `sphereParam 0 0` and at the off-axis icosahedral vertex
`sphereParam (arccos (1 / √5)) (π / 5)`. -/
theorem sphericalHarmonicCond2_icosahedral_peaks :
    sphericalHarmonicCond2 (sphereParam 0 0) = (1 / 2) * Real.sqrt (13 / Real.pi) ∧
      sphericalHarmonicCond2 (sphereParam (Real.arccos (1 / Real.sqrt 5)) (Real.pi / 5)) =
        (1 / 2) * Real.sqrt (13 / Real.pi) := by
  refine ⟨?_, ?_⟩
  · rw [sphericalHarmonicCond2_apply, sphericalHarmonicY60_sphereParam,
      sphericalHarmonicY65_sphereParam, Real.cos_zero, Real.sin_zero]; ring
  · set θ : ℝ := Real.arccos (1 / Real.sqrt 5)
    have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hs5_ne : Real.sqrt 5 ≠ 0 := hs5_pos.ne'
    have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hcos : Real.cos θ = 1 / Real.sqrt 5 :=
      Real.cos_arccos (by linarith [div_nonneg zero_le_one hs5_pos.le])
        ((div_le_one hs5_pos).mpr (by nlinarith [hs5_sq, hs5_pos]))
    have hsin : Real.sin θ = 2 / Real.sqrt 5 := by
      dsimp only [θ]; rw [Real.sin_arccos, show 1 - (1 / Real.sqrt 5) ^ 2 =
        (2 / Real.sqrt 5) ^ 2 by field_simp [hs5_ne]; nlinarith [hs5_sq],
        Real.sqrt_sq (by positivity)]
    have hcos2 : Real.cos θ ^ 2 = 1 / 5 := by rw [hcos, div_pow, one_pow, hs5_sq]
    have hsin5cos : Real.sin θ ^ 5 * Real.cos θ = 32 / 125 := by
      rw [hsin, hcos, show (2 / Real.sqrt 5) ^ 5 * (1 / Real.sqrt 5) =
        32 / (Real.sqrt 5 ^ 2) ^ 3 by field_simp [hs5_ne]; ring, hs5_sq]; norm_num
    have hcos5φ : Real.cos (5 * (Real.pi / 5)) = -1 := by
      rw [mul_div_cancel₀ _ (by norm_num), Real.cos_pi]
    have hsqrt : Real.sqrt (14 / 11) * Real.sqrt (2002 / Real.pi) =
        14 * Real.sqrt (13 / Real.pi) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 14 / 11),
        show (14 / 11 : ℝ) * (2002 / Real.pi) = (14 : ℝ) ^ 2 * (13 / Real.pi) by
          field_simp [Real.pi_pos.ne']; ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 14 ^ 2), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14)]
    rw [sphericalHarmonicCond2_apply, sphericalHarmonicY60_sphereParam,
      sphericalHarmonicY65_sphereParam, mul_assoc (-(3 * Real.sqrt (2002 / Real.pi) / 32)),
      show Real.cos θ ^ 6 = (Real.cos θ ^ 2) ^ 3 by ring,
      show Real.cos θ ^ 4 = (Real.cos θ ^ 2) ^ 2 by ring, hcos2, hsin5cos, hcos5φ]
    linear_combination (3 / 125) * hsqrt
/-- `sphericalHarmonicCond2` takes distinct values at the north pole and equator of `S²`. -/
theorem exists_sphericalHarmonicCond2_ne :
    sphericalHarmonicCond2 (sphereParam 0 0) ≠
      sphericalHarmonicCond2 (sphereParam (Real.pi / 2) 0) := by
  rw [sphericalHarmonicCond2_icosahedral_peaks.1, sphericalHarmonicCond2_apply,
    sphericalHarmonicY60_sphereParam, sphericalHarmonicY65_sphereParam]
  simp only [Real.cos_pi_div_two, zero_pow (by decide : 6 ≠ 0), zero_pow (by decide : 4 ≠ 0),
    zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, sub_zero, add_zero]
  linarith [Real.sqrt_pos.mpr (div_pos (by norm_num : (0 : ℝ) < 13) Real.pi_pos)]

/-! ### Exact classical solutions for the four unit-sphere heat and wave PDE benchmarks -/

/-- Decaying degree-`1` spherical-harmonic heat mode `u(t, p) = exp (-2 t) * p_z` on `S²`. -/
def exactSphereHeatCond1 (t : ℝ) (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  Real.exp (-2 * t) * sphereHarmonicZ p
theorem exactSphereHeatCond1_def (t : ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    exactSphereHeatCond1 t p = Real.exp (-2 * t) * sphereHarmonicZ p := by rfl
@[simp] theorem exactSphereHeatCond1_apply (t : ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    exactSphereHeatCond1 t p = Real.exp (-2 * t) * sphereHarmonicZ p := by rfl
/-- `exactSphereHeatCond1` solves the unit-sphere surface heat equation with diffusivity `α = 1`
and initial profile `sphereHarmonicZ`. -/
theorem solvesSurfaceHeat_exactSphereHeatCond1 :
    SolvesSurfaceHeat (𝓡 2) 1 sphereHarmonicZ exactSphereHeatCond1 ∧
      ∀ t θ φ : ℝ, exactSphereHeatCond1 t (sphereParam θ φ) = Real.exp (-2 * t) * Real.cos θ := by
  obtain ⟨hc, heig⟩ := laplaceBeltrami_sphereHarmonicZ
  have heq : (fun t p ↦ Real.exp (-(1 * 2) * t) * sphereHarmonicZ p) = exactSphereHeatCond1 := by
    ext t p; rw [exactSphereHeatCond1_apply]; ring_nf
  exact ⟨heq ▸ solvesSurfaceHeat_of_laplaceBeltrami_eigenfunction (𝓡 2) 1 hc heig,
    fun t θ φ ↦ by simp⟩

/-- Decaying degree-`6` spherical-harmonic heat mode on `S²` (`α = 1 / 42`). -/
def exactSphereHeatCond2 (t : ℝ) (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  Real.exp (-t) * sphericalHarmonicCond2 p
theorem exactSphereHeatCond2_def (t : ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    exactSphereHeatCond2 t p = Real.exp (-t) * sphericalHarmonicCond2 p := by rfl
@[simp] theorem exactSphereHeatCond2_apply (t : ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    exactSphereHeatCond2 t p = Real.exp (-t) * sphericalHarmonicCond2 p := by rfl
/-- `exactSphereHeatCond2` solves the unit-sphere surface heat equation with diffusivity
`α = 1 / 42` and initial profile `sphericalHarmonicCond2`. -/
theorem solvesSurfaceHeat_exactSphereHeatCond2 :
    SolvesSurfaceHeat (𝓡 2) (1 / 42) sphericalHarmonicCond2 exactSphereHeatCond2 := by
  obtain ⟨hc, heig⟩ := laplaceBeltrami_sphericalHarmonicCond2
  have heq : (fun t p ↦ Real.exp (-((1 / 42 : ℝ) * 42) * t) * sphericalHarmonicCond2 p) =
      exactSphereHeatCond2 := by ext t p; rw [exactSphereHeatCond2_apply]; ring_nf
  exact heq ▸ solvesSurfaceHeat_of_laplaceBeltrami_eigenfunction (𝓡 2) (1 / 42) hc heig

/-- Standing degree-`1` spherical-harmonic wave mode `u(t, p) = -cos (√2 t) * p_z` on `S²`. -/
def exactSphereWaveCond1 (t : ℝ) (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  -Real.cos (Real.sqrt 2 * t) * sphereHarmonicZ p
theorem exactSphereWaveCond1_def (t : ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    exactSphereWaveCond1 t p = -Real.cos (Real.sqrt 2 * t) * sphereHarmonicZ p := by rfl
@[simp] theorem exactSphereWaveCond1_apply (t : ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    exactSphereWaveCond1 t p = -Real.cos (Real.sqrt 2 * t) * sphereHarmonicZ p := by rfl
/-- `exactSphereWaveCond1` solves the unit-sphere surface wave equation with parameter `α = 1`,
initial displacement `-sphereHarmonicZ`, and zero initial velocity. -/
theorem solvesSurfaceWave_exactSphereWaveCond1 :
    SolvesSurfaceWave (𝓡 2) 1 (-sphereHarmonicZ) 0 exactSphereWaveCond1 ∧ ∀ t θ φ : ℝ,
      exactSphereWaveCond1 t (sphereParam θ φ) = -Real.cos (Real.sqrt 2 * t) * Real.cos θ := by
  obtain ⟨hc, heig⟩ := laplaceBeltrami_sphereHarmonicZ
  have hneg : ∀ p, TauCeti.Manifold.laplaceBeltrami (𝓡 2) (-sphereHarmonicZ) p =
      -2 * (-sphereHarmonicZ) p := fun p ↦ by
    rw [TauCeti.Manifold.laplaceBeltrami_neg (𝓡 2) hc p, heig p, Pi.neg_apply]; ring
  have heq : (fun t p ↦ Real.cos (Real.sqrt (1 * 2) * t) * (-sphereHarmonicZ) p) =
      exactSphereWaveCond1 := by
    ext t p; rw [exactSphereWaveCond1_apply, one_mul, Pi.neg_apply]; ring
  exact ⟨heq ▸ solvesSurfaceWave_of_laplaceBeltrami_eigenfunction (𝓡 2) hc.neg
    (by norm_num : (0 : ℝ) ≤ 1 * 2) hneg, fun t θ φ ↦ by simp⟩
/-- Temporal periodicity of `exactSphereWaveCond1` with period `2 * π / √2`. -/
theorem exactSphereWaveCond1_add_period (t : ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    exactSphereWaveCond1 (t + 2 * Real.pi / Real.sqrt 2) p = exactSphereWaveCond1 t p := by
  simpa only [one_mul, Pi.neg_apply, mul_neg, neg_mul, exactSphereWaveCond1_apply] using
    eigenfunctionWave_add_period (by norm_num : (0 : ℝ) < 1 * 2) (-sphereHarmonicZ) t p
/-- After one period `t = 2 * π / √2`, `exactSphereWaveCond1` recovers `-sphereHarmonicZ`. -/
theorem exactSphereWaveCond1_at_period (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    exactSphereWaveCond1 (2 * Real.pi / Real.sqrt 2) p = -sphereHarmonicZ p := by
  simpa only [zero_add, mul_zero, Real.cos_zero, neg_one_mul, exactSphereWaveCond1_apply] using
    exactSphereWaveCond1_add_period 0 p

/-- Standing degree-`6` spherical-harmonic wave mode on `S²`. -/
def exactSphereWaveCond2 (t : ℝ) (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  Real.cos (Real.sqrt 42 * t) * sphericalHarmonicCond2 p
theorem exactSphereWaveCond2_def (t : ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    exactSphereWaveCond2 t p = Real.cos (Real.sqrt 42 * t) * sphericalHarmonicCond2 p := by rfl
@[simp] theorem exactSphereWaveCond2_apply (t : ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    exactSphereWaveCond2 t p = Real.cos (Real.sqrt 42 * t) * sphericalHarmonicCond2 p := by rfl
/-- `exactSphereWaveCond2` solves the unit-sphere surface wave equation with parameter `α = 1`,
initial displacement `sphericalHarmonicCond2`, and zero initial velocity. -/
theorem solvesSurfaceWave_exactSphereWaveCond2 :
    SolvesSurfaceWave (𝓡 2) 1 sphericalHarmonicCond2 0 exactSphereWaveCond2 := by
  obtain ⟨hc, heig⟩ := laplaceBeltrami_sphericalHarmonicCond2
  have heq : (fun t p ↦ Real.cos (Real.sqrt (1 * 42) * t) * sphericalHarmonicCond2 p) =
      exactSphereWaveCond2 := by ext t p; rw [exactSphereWaveCond2_apply, one_mul]
  exact heq ▸ solvesSurfaceWave_of_laplaceBeltrami_eigenfunction (𝓡 2) hc
    (by norm_num : (0 : ℝ) ≤ 1 * 42) heig
/-- Temporal periodicity of `exactSphereWaveCond2` with period `2 * π / √42`. -/
theorem exactSphereWaveCond2_add_period (t : ℝ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    exactSphereWaveCond2 (t + 2 * Real.pi / Real.sqrt 42) p = exactSphereWaveCond2 t p := by
  simpa only [one_mul, exactSphereWaveCond2_apply] using
    eigenfunctionWave_add_period (by norm_num : (0 : ℝ) < 1 * 42) sphericalHarmonicCond2 t p
/-- At `t = 2 * π / √42`, `exactSphereWaveCond2` recovers `sphericalHarmonicCond2`. -/
theorem exactSphereWaveCond2_at_period (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    exactSphereWaveCond2 (2 * Real.pi / Real.sqrt 42) p = sphericalHarmonicCond2 p := by
  simpa only [zero_add, mul_zero, Real.cos_zero, one_mul, exactSphereWaveCond2_apply] using
    exactSphereWaveCond2_add_period 0 p

end SphericalHarmonicsAndBenchmarks

/-! ### Discrete narrow-band closest-point re-extension and `L_∞` closest-point error -/

section DiscreteDefs

variable (xmin ymin zmin dx : ℝ) (c : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))

/-- Closest-point re-extension `u^n_{i,j,k} = I_n(c(x_{i,j,k}))` onto `extBand` (`0` outside). -/
def discreteBandReextend (extBand : Finset (ℤ × ℤ × ℤ))
    (I_n : EuclideanSpace ℝ (Fin 3) → ℝ) (idx : ℤ × ℤ × ℤ) : ℝ :=
  if idx ∈ extBand then I_n (c (gridPoint xmin ymin zmin dx idx)) else 0
theorem discreteBandReextend_def (extBand : Finset (ℤ × ℤ × ℤ))
    (I_n : EuclideanSpace ℝ (Fin 3) → ℝ) (idx : ℤ × ℤ × ℤ) :
    discreteBandReextend xmin ymin zmin dx c extBand I_n idx =
      if idx ∈ extBand then I_n (c (gridPoint xmin ymin zmin dx idx)) else 0 := by rfl

/-- Discrete `L_∞` closest-point error over a nonempty discrete narrow band `band`. -/
def discreteClosestPointSupError (band : Finset (ℤ × ℤ × ℤ)) (hband : band.Nonempty)
    (uExact uNum : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  band.sup' hband fun idx ↦
    |uExact (c (gridPoint xmin ymin zmin dx idx)) - uNum (c (gridPoint xmin ymin zmin dx idx))|
theorem discreteClosestPointSupError_def (band : Finset (ℤ × ℤ × ℤ)) (hband : band.Nonempty)
    (uExact uNum : EuclideanSpace ℝ (Fin 3) → ℝ) :
    discreteClosestPointSupError xmin ymin zmin dx c band hband uExact uNum =
      band.sup' hband fun idx ↦ |uExact (c (gridPoint xmin ymin zmin dx idx)) -
        uNum (c (gridPoint xmin ymin zmin dx idx))| := by rfl

end DiscreteDefs

section SupErrorProps

variable {xmin ymin zmin dx : ℝ} {c : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

@[simp] theorem discreteBandReextend_of_mem {extBand : Finset (ℤ × ℤ × ℤ)}
    {I_n : EuclideanSpace ℝ (Fin 3) → ℝ} {idx : ℤ × ℤ × ℤ} (h : idx ∈ extBand) :
    discreteBandReextend xmin ymin zmin dx c extBand I_n idx =
      I_n (c (gridPoint xmin ymin zmin dx idx)) := by simp [discreteBandReextend_def, h]
@[simp] theorem discreteBandReextend_of_notMem {extBand : Finset (ℤ × ℤ × ℤ)}
    {I_n : EuclideanSpace ℝ (Fin 3) → ℝ} {idx : ℤ × ℤ × ℤ} (h : idx ∉ extBand) :
    discreteBandReextend xmin ymin zmin dx c extBand I_n idx = 0 := by
  simp [discreteBandReextend_def, h]

variable {band : Finset (ℤ × ℤ × ℤ)} (hband : band.Nonempty)

/-- Pointwise closest-point error at any `idx ∈ band` is bounded by
`discreteClosestPointSupError`. -/
theorem abs_sub_le_discreteClosestPointSupError
    (uExact uNum : EuclideanSpace ℝ (Fin 3) → ℝ) {idx : ℤ × ℤ × ℤ} (hidx : idx ∈ band) :
    |uExact (c (gridPoint xmin ymin zmin dx idx)) -
      uNum (c (gridPoint xmin ymin zmin dx idx))| ≤
      discreteClosestPointSupError xmin ymin zmin dx c band hband uExact uNum :=
  Finset.le_sup' (fun q ↦ |uExact (c (gridPoint xmin ymin zmin dx q)) -
    uNum (c (gridPoint xmin ymin zmin dx q))|) hidx
/-- `discreteClosestPointSupError` is at most `B` iff every pointwise closest-point error on
`band` is at most `B`. -/
theorem discreteClosestPointSupError_le_iff (uExact uNum : EuclideanSpace ℝ (Fin 3) → ℝ) (B : ℝ) :
    discreteClosestPointSupError xmin ymin zmin dx c band hband uExact uNum ≤ B ↔
      ∀ idx ∈ band, |uExact (c (gridPoint xmin ymin zmin dx idx)) -
        uNum (c (gridPoint xmin ymin zmin dx idx))| ≤ B := Finset.sup'_le_iff hband _
/-- `discreteClosestPointSupError` over a nonempty discrete band is nonnegative. -/
theorem discreteClosestPointSupError_nonneg (uExact uNum : EuclideanSpace ℝ (Fin 3) → ℝ) :
    0 ≤ discreteClosestPointSupError xmin ymin zmin dx c band hband uExact uNum :=
  let ⟨_, hidx⟩ := hband
  (abs_nonneg _).trans (abs_sub_le_discreteClosestPointSupError hband uExact uNum hidx)
/-- `discreteClosestPointSupError` between a function and itself is zero. -/
@[simp] theorem discreteClosestPointSupError_self (u : EuclideanSpace ℝ (Fin 3) → ℝ) :
    discreteClosestPointSupError xmin ymin zmin dx c band hband u u = 0 := by
  simp [discreteClosestPointSupError_def]
/-- Symmetry of `discreteClosestPointSupError` in its two function arguments. -/
theorem discreteClosestPointSupError_comm (uExact uNum : EuclideanSpace ℝ (Fin 3) → ℝ) :
    discreteClosestPointSupError xmin ymin zmin dx c band hband uExact uNum =
      discreteClosestPointSupError xmin ymin zmin dx c band hband uNum uExact :=
  Finset.sup'_congr hband rfl fun _ _ ↦ abs_sub_comm _ _
/-- Triangle inequality for `discreteClosestPointSupError` over a nonempty discrete band. -/
theorem discreteClosestPointSupError_triangle (u₁ u₂ u₃ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    discreteClosestPointSupError xmin ymin zmin dx c band hband u₁ u₃ ≤
      discreteClosestPointSupError xmin ymin zmin dx c band hband u₁ u₂ +
        discreteClosestPointSupError xmin ymin zmin dx c band hband u₂ u₃ :=
  (discreteClosestPointSupError_le_iff hband u₁ u₃ _).mpr fun idx hidx ↦
    (abs_sub_le _ (u₂ (c (gridPoint xmin ymin zmin dx idx))) _).trans
      (add_le_add (abs_sub_le_discreteClosestPointSupError hband u₁ u₂ hidx)
        (abs_sub_le_discreteClosestPointSupError hband u₂ u₃ hidx))
/-- `discreteClosestPointSupError` vanishes iff the two functions agree at the closest point of
every grid node in `band`. -/
theorem discreteClosestPointSupError_eq_zero_iff (uExact uNum : EuclideanSpace ℝ (Fin 3) → ℝ) :
    discreteClosestPointSupError xmin ymin zmin dx c band hband uExact uNum = 0 ↔
      ∀ idx ∈ band, uExact (c (gridPoint xmin ymin zmin dx idx)) =
        uNum (c (gridPoint xmin ymin zmin dx idx)) :=
  ⟨fun h0 idx hidx ↦ sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    (h0 ▸ abs_sub_le_discreteClosestPointSupError hband uExact uNum hidx) (abs_nonneg _))),
    fun hall ↦ le_antisymm ((discreteClosestPointSupError_le_iff hband uExact uNum 0).mpr
      fun idx hidx ↦ by rw [hall idx hidx, sub_self, abs_zero])
      (discreteClosestPointSupError_nonneg hband uExact uNum)⟩

end SupErrorProps

/-- On `[-1, 1]³` with `2 N + 1` nodes per axis (`N ≥ 1`) and `dx = 1 / N`, the discrete narrow
band around `Metric.sphere 0 1` is nonempty for every `0 ≤ lam`. -/
theorem nonempty_discreteBand_sphere (p₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 ≤ lam) :
    (discreteBand (-1) (-1) (-1) (1 / (N : ℝ)) (sphereClosestPoint p₀) lam
      (cartesianGrid (2 * N) (2 * N) (2 * N))).Nonempty := by
  refine ⟨(2 * (N : ℤ), (N : ℤ), (N : ℤ)),
    mem_discreteBand.mpr ⟨by simp [mem_cartesianGrid]; omega, ?_⟩⟩
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hgp : gridPoint (-1) (-1) (-1) (1 / (N : ℝ)) (2 * (N : ℤ), (N : ℤ), (N : ℤ)) =
      (sphereParam (Real.pi / 2) 0 : EuclideanSpace ℝ (Fin 3)) := by
    ext i; fin_cases i <;>
      simp [gridPoint_def, coe_sphereParam, Geometry.Sphere.colatUnitRadial_def, hN0]
    field_simp [hN0]; ring
  rw [hgp, sphereClosestPoint_eq_self_of_mem p₀ (sphereParam (Real.pi / 2) 0).2, sub_self,
    norm_zero]; exact hlam

end Papers.arxiv_2409_03139
