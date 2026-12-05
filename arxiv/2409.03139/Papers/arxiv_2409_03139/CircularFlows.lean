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

public import Papers.arxiv_2409_03139.CurvatureFlows
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Evolving Latitude Circles on `S²`: Circular Surface MCF, Shrinking Circles, and Surface HMCF

Analytical theory of latitude circles evolving by intrinsic Surface MCF and Surface HMCF on
`(S², 𝓡 2)`, verified under standard Lean axioms.

## Main declarations

- `latitudeCircle`, `injOn_latitudeCircle`, `latitudeOutwardNormal`,
  `outwardGeodesicCurvature_latitudeCircle`, `solvesSurfaceMCF_equator`,
  `solvesSurfaceHMCF_equator`: simple closed latitude circles on `S²`, outward normal `e_θ`,
  geodesic curvature `cos θ / sin θ`, and stationary equator solutions.
- `circularSurfaceMCF_velocity_iff`, `hasDerivAt_sin_of_circularSurfaceMCF`, `circularMCFRadius`,
  `circularMCFExtinctionTime`, `hasDerivAt_circularMCFRadius`,
  `tendsto_circularMCFRadius_extinctionTime`, `eq_circularMCFRadius_of_hasDerivAt`,
  `solvesSurfaceMCF_shrinkingLatitudeCircle`, `averageHorizontalRadius`: circular Surface MCF
  ODE, shrinking radius, extinction limit, uniqueness, shrinking-circle `SolvesSurfaceMCF`, and
  sample-point average radius.
- `acceleration_latitudeCircle_comp`, `circularSurfaceHMCF_accel_iff`,
  `circularHMCFIntrinsicEnergy`, `deriv_deriv_sin_of_circularSurfaceHMCF`,
  `deriv_deriv_sin_of_circularSurfaceHMCF_in_radius`, `deriv_deriv_sin_eq_testODE_iff`,
  `explicitCircularHMCFTrajectory`, `circularSurfaceHMCF_counterexample_nonzero_vel`,
  `not_circularSurfaceHMCF_and_scalarTestODE_on_Ioo`, `SolvesScalarCircularHMCFTestODE`,
  `scalarCircularHMCFTestEnergy`: intrinsic circular Surface HMCF vs. scalar test ODE.

## Source correspondence

All declarations correspond to `arXiv:2409.03139v1` (`main.tex`):
- Circular Surface MCF and average radius `\label{mcf_surf_de}`, `\label{平均半径}`
  (`main.tex:2363-2408`).
- Circular Surface HMCF and scalar test ODE `\label{hmcf_surf_de}` (`main.tex:2410-2447`).

## Formalization Notes

- In `\label{hmcf_surf_de}` (`arXiv:2409.03139v1`, `main.tex:2416-2422`), `d²r/dt² = (r² - 1)/r`
  omits `-r (dθ/dt)² = -(r / (1 - r²)) (dr/dt)²` (`deriv_deriv_sin_of_circularSurfaceHMCF`,
  `deriv_deriv_sin_of_circularSurfaceHMCF_in_radius`, `deriv_deriv_sin_eq_testODE_iff`,
  `circularSurfaceHMCF_counterexample_nonzero_vel`,
  `not_circularSurfaceHMCF_and_scalarTestODE_on_Ioo`).
-/

public section
noncomputable section

namespace Papers.arxiv_2409_03139

open Bundle CovariantDerivative Filter Metric Set
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝕊²" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### Latitude circles on `S²` and circular surface MCF -/

section LatitudeCirclesAndMCF

private lemma inner_toLp_eq_dotProduct (u v : Fin 3 → ℝ) :
    ⟪(WithLp.toLp 2 u : ℝ³), WithLp.toLp 2 v⟫_ℝ = u ⬝ᵥ v := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]; exact dotProduct_comm v u

private lemma norm_toLp_eq_sqrt_dotProduct (u : Fin 3 → ℝ) :
    ‖(WithLp.toLp 2 u : ℝ³)‖ = Real.sqrt (u ⬝ᵥ u) := by
  rw [norm_eq_sqrt_real_inner, inner_toLp_eq_dotProduct]

private lemma hasDerivAt_toLp {u : ℝ → Fin 3 → ℝ} {u' : Fin 3 → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) :
    HasDerivAt (fun r ↦ (WithLp.toLp 2 (u r) : ℝ³)) (WithLp.toLp 2 u') t :=
  (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm :
    (Fin 3 → ℝ) →L[ℝ] ℝ³).hasFDerivAt.comp_hasDerivAt t hu)

private lemma mem_sphere_toLp_colatUnitRadial (θ φ : ℝ) :
    (WithLp.toLp 2 (Geometry.Sphere.colatUnitRadial θ φ) : ℝ³) ∈ 𝕊² := by
  rw [mem_sphere_zero_iff_norm, norm_toLp_eq_sqrt_dotProduct,
    Geometry.Sphere.colatUnitRadial_dot_self, Real.sqrt_one]

private lemma sin_pos_and_cos_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    0 < Real.sin x ∧ 0 < Real.cos x :=
  ⟨Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans (by linarith [Real.pi_pos])),
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩⟩

/-- Latitude circle on `S² ⊆ ℝ³` at colatitude `θ` and azimuth `φ`. -/
def latitudeCircle (θ φ : ℝ) : 𝕊² :=
  ⟨WithLp.toLp 2 (Geometry.Sphere.colatUnitRadial θ φ), mem_sphere_toLp_colatUnitRadial θ φ⟩

/-- Ambient coordinate formula for `latitudeCircle`. -/
theorem latitudeCircle_def (θ φ : ℝ) :
    (latitudeCircle θ φ : ℝ³) = WithLp.toLp 2 (Geometry.Sphere.colatUnitRadial θ φ) := by rfl

/-- Coercion of `latitudeCircle θ φ` to ambient Euclidean `ℝ³`. -/
@[simp] theorem coe_latitudeCircle (θ φ : ℝ) :
    (latitudeCircle θ φ : ℝ³) = WithLp.toLp 2 (Geometry.Sphere.colatUnitRadial θ φ) := by rfl

/-- Every latitude circle `latitudeCircle θ` is `2π`-periodic in `φ`. -/
theorem periodic_latitudeCircle (θ : ℝ) : Function.Periodic (latitudeCircle θ) (2 * Real.pi) := by
  intro φ; ext i; fin_cases i <;>
    simp [coe_latitudeCircle, Geometry.Sphere.colatUnitRadial_def, Real.cos_add_two_pi,
      Real.sin_add_two_pi]

/-- When `sin θ ≠ 0`, `latitudeCircle θ` is injective on `[0, 2π)` (a simple closed curve). -/
theorem injOn_latitudeCircle {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    Set.InjOn (latitudeCircle θ) (Set.Ico 0 (2 * Real.pi)) := by
  intro φ₁ hφ₁ φ₂ hφ₂ heq
  have h0 := congrArg (fun p : 𝕊² ↦ (p : ℝ³) 0) heq
  have h1 := congrArg (fun p : 𝕊² ↦ (p : ℝ³) 1) heq
  simp only [coe_latitudeCircle, WithLp.ofLp_toLp, Geometry.Sphere.colatUnitRadial_def,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hcos : Real.cos φ₁ = Real.cos φ₂ := mul_left_cancel₀ hsin h0
  have hsinφ : Real.sin φ₁ = Real.sin φ₂ := mul_left_cancel₀ hsin h1
  have hexp : Complex.exp ((φ₁ : ℂ) * Complex.I) = Complex.exp ((φ₂ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsinφ]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him : φ₁ = φ₂ + (n : ℝ) * (2 * Real.pi) := by
    simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im hn
  have hn0 : n = 0 := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [Real.pi_pos, hφ₁.1, hφ₂.2]
    · have hge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith [Real.pi_pos, hφ₁.2, hφ₂.1]
  simpa [hn0] using him

/-- Each latitude circle `φ ↦ latitudeCircle θ φ` is smooth (`C^k` for all `k : ℕ∞ω`). -/
theorem contMDiff_latitudeCircle {k : ℕ∞ω} (θ : ℝ) :
    ContMDiff 𝓘(ℝ) (𝓡 2) k (latitudeCircle θ) := by
  have heq : (fun φ ↦ (WithLp.toLp 2 (Geometry.Sphere.colatUnitRadial θ φ) : ℝ³)) =
      fun φ ↦ Real.cos φ • (WithLp.toLp 2 ![Real.sin θ, 0, 0] : ℝ³) +
        Real.sin φ • (WithLp.toLp 2 ![0, Real.sin θ, 0] : ℝ³) +
        (WithLp.toLp 2 ![0, 0, Real.cos θ] : ℝ³) := by
    ext φ i; fin_cases i <;> simp [Geometry.Sphere.colatUnitRadial_def, mul_comm]
  have hamb : ContDiff ℝ k (fun φ ↦ (WithLp.toLp 2 (Geometry.Sphere.colatUnitRadial θ φ) : ℝ³)) :=
    heq ▸ ((Real.contDiff_cos.smul contDiff_const).add
      (Real.contDiff_sin.smul contDiff_const)).add contDiff_const
  exact hamb.contMDiff.codRestrict_sphere (mem_sphere_toLp_colatUnitRadial θ)

/-- Each meridian `θ ↦ latitudeCircle θ φ` is smooth (`C^k` for all `k : ℕ∞ω`). -/
theorem contMDiff_latitudeCircle_meridian {k : ℕ∞ω} (φ : ℝ) :
    ContMDiff 𝓘(ℝ) (𝓡 2) k (fun θ ↦ latitudeCircle θ φ) := by
  have heq : (fun θ ↦ latitudeCircle θ φ) = meridianCurve φ := by
    ext θ i; rw [coe_latitudeCircle, coe_meridianCurve]
  exact heq ▸ contMDiff_meridianCurve φ

/-- The horizontal cylindrical radius `√(x² + y²)` of `latitudeCircle θ φ` is `|sin θ|`. -/
theorem horizontalRadius_latitudeCircle (θ φ : ℝ) :
    Real.sqrt ((latitudeCircle θ φ : ℝ³) 0 ^ 2 + (latitudeCircle θ φ : ℝ³) 1 ^ 2) =
      |Real.sin θ| := by
  have hsq : (latitudeCircle θ φ : ℝ³) 0 ^ 2 + (latitudeCircle θ φ : ℝ³) 1 ^ 2 =
      Real.sin θ ^ 2 := by
    simp only [coe_latitudeCircle, WithLp.ofLp_toLp, Geometry.Sphere.colatUnitRadial_def,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination Real.sin θ ^ 2 * Real.cos_sq_add_sin_sq φ
  rw [hsq, Real.sqrt_sq_eq_abs]

/-- Ambient pushforward of `curveVelocity (𝓡 2) (latitudeCircle θ) φ` is `sin θ • e_φ(φ)`. -/
theorem mvfderiv_curveVelocity_latitudeCircle (θ φ : ℝ) :
    mvfderiv (𝓡 2) ((↑) : 𝕊² → ℝ³) (latitudeCircle θ φ)
        (TauCeti.Manifold.curveVelocity (𝓡 2) (latitudeCircle θ) φ) =
      Real.sin θ • WithLp.toLp 2 (Geometry.Sphere.colatUnitPhi φ) := by
  have hγ := (contMDiff_latitudeCircle (k := 1) θ).mdifferentiable one_ne_zero φ
  have hd : HasDerivAt (fun φ' ↦ (latitudeCircle θ φ' : ℝ³))
      (Real.sin θ • WithLp.toLp 2 (Geometry.Sphere.colatUnitPhi φ)) φ := by
    have h0 := hasDerivAt_toLp (Geometry.Sphere.hasDerivAt_colatUnitRadial_phi θ φ)
    rwa [WithLp.toLp_smul] at h0
  exact (TauCeti.Manifold.hasDerivAt_comp_curve
    ((contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero)
    (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ)).unique hd

/-- Round-metric speed of `latitudeCircle θ`: `‖∂_φ latitudeCircle θ φ‖ = |sin θ|`. -/
theorem norm_curveVelocity_latitudeCircle (θ φ : ℝ) :
    ‖TauCeti.Manifold.curveVelocity (𝓡 2) (latitudeCircle θ) φ‖ = |Real.sin θ| := by
  rw [TauCeti.norm_tangentSpace_sphere, mvfderiv_curveVelocity_latitudeCircle, norm_smul,
    Real.norm_eq_abs, norm_toLp_eq_sqrt_dotProduct, Geometry.Sphere.colatUnitPhi_dot_self,
    Real.sqrt_one, mul_one]

/-- When `sin θ ≠ 0`, `latitudeCircle θ` has nonzero azimuthal velocity everywhere. -/
theorem curveVelocity_latitudeCircle_ne_zero {θ : ℝ} (hsin : Real.sin θ ≠ 0) (φ : ℝ) :
    TauCeti.Manifold.curveVelocity (𝓡 2) (latitudeCircle θ) φ ≠ 0 := by
  rwa [← norm_ne_zero_iff, norm_curveVelocity_latitudeCircle, abs_ne_zero]

/-- Outward unit normal tangent vector `e_θ(θ, φ)` along `latitudeCircle θ` on `(S², 𝓡 2)`. -/
def latitudeOutwardNormal (θ φ : ℝ) : TangentSpace (𝓡 2) (latitudeCircle θ φ) :=
  (TauCeti.sphereTangentEquiv (latitudeCircle θ φ)).symm
    ⟨WithLp.toLp 2 (Geometry.Sphere.colatUnitTheta θ φ),
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        (by rw [coe_latitudeCircle, inner_toLp_eq_dotProduct,
          Geometry.Sphere.colatUnitRadial_dot_colatUnitTheta])⟩

/-- Defining formula for `latitudeOutwardNormal`. -/
theorem latitudeOutwardNormal_def (θ φ : ℝ) :
    latitudeOutwardNormal θ φ = (TauCeti.sphereTangentEquiv (latitudeCircle θ φ)).symm
      ⟨WithLp.toLp 2 (Geometry.Sphere.colatUnitTheta θ φ),
        Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
          (by rw [coe_latitudeCircle, PiLp.inner_apply]
              simpa [dotProduct] using
                Geometry.Sphere.colatUnitTheta_dot_colatUnitRadial θ φ)⟩ := by rfl

/-- Ambient pushforward of `latitudeOutwardNormal θ φ` is `e_θ(θ, φ)`. -/
theorem mvfderiv_latitudeOutwardNormal (θ φ : ℝ) :
    mvfderiv (𝓡 2) ((↑) : 𝕊² → ℝ³) (latitudeCircle θ φ) (latitudeOutwardNormal θ φ) =
      WithLp.toLp 2 (Geometry.Sphere.colatUnitTheta θ φ) := by
  rw [mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply,
    latitudeOutwardNormal_def, LinearIsometryEquiv.apply_symm_apply]

/-- `latitudeOutwardNormal θ φ` has unit Riemannian norm on `(S², 𝓡 2)`. -/
theorem norm_latitudeOutwardNormal (θ φ : ℝ) : ‖latitudeOutwardNormal θ φ‖ = 1 := by
  rw [TauCeti.norm_tangentSpace_sphere, mvfderiv_latitudeOutwardNormal,
    norm_toLp_eq_sqrt_dotProduct, Geometry.Sphere.colatUnitTheta_dot_self, Real.sqrt_one]

/-- `latitudeOutwardNormal θ φ` is everywhere nonzero. -/
theorem latitudeOutwardNormal_ne_zero (θ φ : ℝ) : latitudeOutwardNormal θ φ ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_latitudeOutwardNormal]; exact one_ne_zero

/-- `latitudeOutwardNormal θ` is a unit normal field along `latitudeCircle θ`. -/
theorem isUnitNormalField_latitudeOutwardNormal (θ : ℝ) :
    IsUnitNormalField (𝓡 2) (latitudeCircle θ) (latitudeOutwardNormal θ) := by
  rw [isUnitNormalField_def]; intro φ; refine ⟨norm_latitudeOutwardNormal θ φ, ?_⟩
  rw [TauCeti.inner_tangentSpace_sphere, mvfderiv_latitudeOutwardNormal,
    mvfderiv_curveVelocity_latitudeCircle, real_inner_smul_right, inner_toLp_eq_dotProduct,
    Geometry.Sphere.colatUnitTheta_dot_colatUnitPhi, mul_zero]

/-- The meridian `s ↦ latitudeCircle s φ` has velocity `latitudeOutwardNormal θ φ` at `s = θ`. -/
theorem curveVelocity_latitudeCircle_meridian (θ φ : ℝ) :
    TauCeti.Manifold.curveVelocity (𝓡 2) (fun s ↦ latitudeCircle s φ) θ =
      latitudeOutwardNormal θ φ := by
  apply injective_mvfderiv_subtypeVal_sphere (latitudeCircle θ φ)
  have hγ := (contMDiff_latitudeCircle_meridian (k := 1) φ).mdifferentiable one_ne_zero θ
  have hd := hasDerivAt_toLp (Geometry.Sphere.hasDerivAt_colatUnitRadial_theta θ φ)
  rw [(TauCeti.Manifold.hasDerivAt_comp_curve
    ((contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero)
    (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ)).unique hd, mvfderiv_latitudeOutwardNormal]

/-- Velocity of `t ↦ latitudeCircle (θ t) φ` equals `θ' • latitudeOutwardNormal (θ t) φ`. -/
theorem curveVelocity_latitudeCircle_comp {θ : ℝ → ℝ} {θ' t : ℝ} (hθ : HasDerivAt θ θ' t)
    (φ : ℝ) :
    TauCeti.Manifold.curveVelocity (𝓡 2) (fun r ↦ latitudeCircle (θ r) φ) t =
      θ' • latitudeOutwardNormal (θ t) φ := by
  have hm := (contMDiff_latitudeCircle_meridian (k := 1) φ).mdifferentiable one_ne_zero (θ t)
  simpa only [Function.comp_def, curveVelocity_latitudeCircle_meridian] using
    TauCeti.Manifold.curveVelocity_comp (γ := fun s ↦ latitudeCircle s φ) hθ hm

private lemma hasDerivAt_toLp_colatUnitPhi (θ φ : ℝ) :
    HasDerivAt (fun r ↦ (WithLp.toLp 2 (Geometry.Sphere.colatUnitPhi r) : ℝ³))
      (-(Real.sin θ • (WithLp.toLp 2 (Geometry.Sphere.colatUnitRadial θ φ) : ℝ³) +
        Real.cos θ • (WithLp.toLp 2 (Geometry.Sphere.colatUnitTheta θ φ) : ℝ³))) φ := by
  have heq : (fun r ↦ (WithLp.toLp 2 (Geometry.Sphere.colatUnitPhi r) : ℝ³)) =
      fun r ↦ (-Real.sin r) • (WithLp.toLp 2 ![1, 0, 0] : ℝ³) +
        Real.cos r • (WithLp.toLp 2 ![0, 1, 0] : ℝ³) := by
    ext r i; rw [Geometry.Sphere.colatUnitPhi_def]; fin_cases i <;> simp
  rw [heq]
  refine (((Real.hasDerivAt_sin φ).neg.smul_const _).add
    ((Real.hasDerivAt_cos φ).smul_const _)).congr_deriv ?_
  ext i; fin_cases i
  · simp [Geometry.Sphere.colatUnitRadial_def, Geometry.Sphere.colatUnitTheta_def]
    linear_combination Real.cos φ * Real.sin_sq_add_cos_sq θ
  · simp [Geometry.Sphere.colatUnitRadial_def, Geometry.Sphere.colatUnitTheta_def]
    linear_combination Real.sin φ * Real.sin_sq_add_cos_sq θ
  · simp [Geometry.Sphere.colatUnitRadial_def, Geometry.Sphere.colatUnitTheta_def]; ring

/-- Covariant acceleration of `latitudeCircle θ` is `-(sin θ * cos θ) • latitudeOutwardNormal`. -/
theorem acceleration_latitudeCircle (θ φ : ℝ) :
    acceleration (leviCivitaConnection (𝓡 2) 𝕊²) (latitudeCircle θ) φ =
      -(Real.sin θ * Real.cos θ) • latitudeOutwardNormal θ φ := by
  refine acceleration_sphere_eq_of_hasDerivAt (c := -(Real.sin θ ^ 2))
    (contMDiff_latitudeCircle (k := 2) θ).contMDiffAt ?_
  have hvel : (fun r ↦ mvfderiv (𝓡 2) ((↑) : 𝕊² → ℝ³) (latitudeCircle θ r)
        (TauCeti.Manifold.curveVelocity (𝓡 2) (latitudeCircle θ) r)) =
      fun r ↦ Real.sin θ • (WithLp.toLp 2 (Geometry.Sphere.colatUnitPhi r) : ℝ³) :=
    funext fun r ↦ mvfderiv_curveVelocity_latitudeCircle θ r
  rw [hvel, map_smul, mvfderiv_latitudeOutwardNormal]
  refine ((hasDerivAt_toLp_colatUnitPhi θ φ).const_smul (Real.sin θ)).congr_deriv ?_
  ext i; simp only [coe_latitudeCircle, WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_neg,
    Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]; ring

/-- Outward geodesic curvature of `latitudeCircle θ` (`sin θ ≠ 0`) is `cos θ / sin θ`. -/
theorem outwardGeodesicCurvature_latitudeCircle {θ : ℝ} (hsin : Real.sin θ ≠ 0) (φ : ℝ) :
    outwardGeodesicCurvature (𝓡 2) (latitudeCircle θ) (latitudeOutwardNormal θ) φ =
      Real.cos θ / Real.sin θ := by
  rw [outwardGeodesicCurvature_def, TauCeti.Manifold.geodesicCurvature_def,
    acceleration_latitudeCircle, norm_curveVelocity_latitudeCircle, sq_abs, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_latitudeOutwardNormal, one_pow, mul_one]; field_simp [hsin]

/-- The geodesic equator `latitudeCircle (π / 2)` has zero outward geodesic curvature. -/
@[simp] theorem outwardGeodesicCurvature_equator (φ : ℝ) :
    outwardGeodesicCurvature (𝓡 2) (latitudeCircle (Real.pi / 2))
      (latitudeOutwardNormal (Real.pi / 2)) φ = 0 := by
  rw [outwardGeodesicCurvature_latitudeCircle (by simp) φ, Real.cos_pi_div_two, zero_div]

/-- The stationary equator `latitudeCircle (π / 2)` solves `SolvesSurfaceMCF` on `[0, T)`. -/
theorem solvesSurfaceMCF_equator {T : ℝ} (hT : 0 < T) :
    SolvesSurfaceMCF (𝓡 2) T (2 * Real.pi) (latitudeCircle (Real.pi / 2))
      (fun _ φ ↦ latitudeCircle (Real.pi / 2) φ)
      (fun _ φ ↦ latitudeOutwardNormal (Real.pi / 2) φ) := by
  rw [solvesSurfaceMCF_def]
  exact ⟨hT, Real.two_pi_pos, fun _ _ φ ↦ periodic_latitudeCircle (Real.pi / 2) φ,
    fun _ _ ↦ injOn_latitudeCircle (by simp), fun _ _ ↦ contMDiff_latitudeCircle (Real.pi / 2),
    fun _ _ φ ↦ curveVelocity_latitudeCircle_ne_zero (by simp) φ,
    fun _ _ ↦ isUnitNormalField_latitudeOutwardNormal (Real.pi / 2), fun _ ↦ rfl,
    fun _ _ _ ↦ ⟨mdifferentiableAt_const, by simp⟩⟩

/-- The stationary equator `latitudeCircle (π / 2)` solves `SolvesSurfaceHMCF` on `[0, T)` with
zero initial normal speed. -/
theorem solvesSurfaceHMCF_equator {T : ℝ} (hT : 0 < T) :
    SolvesSurfaceHMCF (𝓡 2) T (2 * Real.pi) (latitudeCircle (Real.pi / 2)) 0
      (fun _ φ ↦ latitudeCircle (Real.pi / 2) φ)
      (fun _ φ ↦ latitudeOutwardNormal (Real.pi / 2) φ) := by
  rw [solvesSurfaceHMCF_def]
  exact ⟨hT, Real.two_pi_pos, fun _ _ φ ↦ periodic_latitudeCircle (Real.pi / 2) φ,
    fun _ _ ↦ injOn_latitudeCircle (by simp), fun _ _ ↦ contMDiff_latitudeCircle (Real.pi / 2),
    fun _ _ φ ↦ curveVelocity_latitudeCircle_ne_zero (by simp) φ,
    fun _ _ ↦ isUnitNormalField_latitudeOutwardNormal (Real.pi / 2), fun _ ↦ rfl,
    fun _ ↦ ⟨mdifferentiableAt_const, by simp⟩, fun _ _ _ ↦ ⟨contMDiffAt_const, by simp⟩⟩

/-- Pointwise equivalence between the intrinsic Surface MCF velocity law on `(S², 𝓡 2)` for
`t ↦ latitudeCircle (θ t)` (`sin (θ t) ≠ 0`) and `HasDerivAt θ (-(cos (θ t) / sin (θ t))) t`. -/
theorem circularSurfaceMCF_velocity_iff {θ : ℝ → ℝ} {t : ℝ} (hθ : DifferentiableAt ℝ θ t)
    (hsin : Real.sin (θ t) ≠ 0) (φ : ℝ) :
    TauCeti.Manifold.curveVelocity (𝓡 2) (fun r ↦ latitudeCircle (θ r) φ) t =
        -outwardGeodesicCurvature (𝓡 2) (latitudeCircle (θ t))
          (latitudeOutwardNormal (θ t)) φ • latitudeOutwardNormal (θ t) φ ↔
      HasDerivAt θ (-(Real.cos (θ t) / Real.sin (θ t))) t := by
  rw [curveVelocity_latitudeCircle_comp hθ.hasDerivAt φ,
    outwardGeodesicCurvature_latitudeCircle hsin φ,
    (smul_left_injective ℝ (latitudeOutwardNormal_ne_zero (θ t) φ)).eq_iff]
  exact ⟨fun h ↦ h ▸ hθ.hasDerivAt, HasDerivAt.deriv⟩

/-- Under `dθ/dt = -(cos θ / sin θ)` (`sin (θ t) ≠ 0`), `r = sin ∘ θ` satisfies
`dr/dt = (r(t)² - 1) / r(t)`. -/
theorem hasDerivAt_sin_of_circularSurfaceMCF {θ : ℝ → ℝ} {t : ℝ} (hsin : Real.sin (θ t) ≠ 0)
    (hθ : HasDerivAt θ (-(Real.cos (θ t) / Real.sin (θ t))) t) :
    let r := fun s ↦ Real.sin (θ s); HasDerivAt r ((r t ^ 2 - 1) / r t) t := by
  dsimp only; refine hθ.sin.congr_deriv ?_
  field_simp [hsin]; linear_combination -(Real.sin_sq_add_cos_sq (θ t))

/-- Closed-form horizontal radius `r(t) = √(1 - (1 - r₀²) exp(2 t))` for circular Surface MCF. -/
def circularMCFRadius (r₀ t : ℝ) : ℝ := Real.sqrt (1 - (1 - r₀ ^ 2) * Real.exp (2 * t))

/-- Defining formula for `circularMCFRadius`. -/
theorem circularMCFRadius_def (r₀ t : ℝ) :
    circularMCFRadius r₀ t = Real.sqrt (1 - (1 - r₀ ^ 2) * Real.exp (2 * t)) := by rfl

/-- Finite extinction time `T*(r₀) = log(1 / (1 - r₀²)) / 2` for circular Surface MCF on `S²`. -/
def circularMCFExtinctionTime (r₀ : ℝ) : ℝ := Real.log (1 / (1 - r₀ ^ 2)) / 2

/-- Defining formula for `circularMCFExtinctionTime`. -/
theorem circularMCFExtinctionTime_def (r₀ : ℝ) :
    circularMCFExtinctionTime r₀ = Real.log (1 / (1 - r₀ ^ 2)) / 2 := by rfl

/-- Initial value `circularMCFRadius r₀ 0 = r₀` for `r₀ ≥ 0`. -/
@[simp] theorem circularMCFRadius_zero {r₀ : ℝ} (hr₀ : 0 ≤ r₀) : circularMCFRadius r₀ 0 = r₀ := by
  rw [circularMCFRadius_def, mul_zero, Real.exp_zero, mul_one, sub_sub_cancel, Real.sqrt_sq hr₀]

/-- Stationary equatorial radius `circularMCFRadius 1 t = 1`. -/
@[simp] theorem circularMCFRadius_one (t : ℝ) : circularMCFRadius 1 t = 1 := by
  simp [circularMCFRadius_def]

/-- For `r₀ ∈ (0, 1)`, `circularMCFExtinctionTime r₀` is strictly positive. -/
theorem circularMCFExtinctionTime_pos {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) :
    0 < circularMCFExtinctionTime r₀ := by
  rcases hr₀ with ⟨hr₀0, hr₀1⟩; have h1 : 0 < 1 - r₀ ^ 2 := by nlinarith
  rw [circularMCFExtinctionTime_def]
  exact div_pos (Real.log_pos ((one_lt_div h1).mpr (by nlinarith))) two_pos

private lemma radicand_pos_of_lt_extinctionTime {r₀ t : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1)
    (ht : t < circularMCFExtinctionTime r₀) : 0 < 1 - (1 - r₀ ^ 2) * Real.exp (2 * t) := by
  rcases hr₀ with ⟨hr₀0, hr₀1⟩; have h1 : 0 < 1 - r₀ ^ 2 := by nlinarith
  have hexp : Real.exp (2 * t) < 1 / (1 - r₀ ^ 2) := by
    rw [← Real.exp_log (div_pos one_pos h1)]
    exact Real.exp_lt_exp.mpr (by rw [circularMCFExtinctionTime_def] at ht; linarith)
  linarith [(lt_div_iff₀' h1).mp hexp]

/-- If `r₀ ∈ (0, 1)` and `t < circularMCFExtinctionTime r₀`, `circularMCFRadius r₀ t ∈ (0, 1)`. -/
theorem circularMCFRadius_mem_Ioo {r₀ t : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1)
    (ht : t < circularMCFExtinctionTime r₀) : circularMCFRadius r₀ t ∈ Ioo (0 : ℝ) 1 := by
  rcases hr₀ with ⟨hr₀0, hr₀1⟩
  have hpos := radicand_pos_of_lt_extinctionTime ⟨hr₀0, hr₀1⟩ ht
  have h1 : 0 < 1 - r₀ ^ 2 := by nlinarith
  have hlt1 := sub_lt_self (1 : ℝ) (mul_pos h1 (Real.exp_pos (2 * t)))
  rw [circularMCFRadius_def]
  exact ⟨Real.sqrt_pos.mpr hpos, (Real.sqrt_lt' one_pos).mpr (by simpa using hlt1)⟩

/-- If `t < circularMCFExtinctionTime r₀`, `circularMCFRadius r₀` solves `dr/dt = (r² - 1)/r`. -/
theorem hasDerivAt_circularMCFRadius {r₀ t : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1)
    (ht : t < circularMCFExtinctionTime r₀) :
    HasDerivAt (circularMCFRadius r₀)
      ((circularMCFRadius r₀ t ^ 2 - 1) / circularMCFRadius r₀ t) t := by
  have hrad := radicand_pos_of_lt_extinctionTime hr₀ ht
  have hinner := (((hasDerivAt_id' t).const_mul 2).exp.const_mul (1 - r₀ ^ 2)).const_sub 1
  have hsq : circularMCFRadius r₀ t ^ 2 = 1 - (1 - r₀ ^ 2) * Real.exp (2 * t) :=
    Real.sq_sqrt hrad.le
  have hrpos : circularMCFRadius r₀ t ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
  refine (hinner.sqrt hrad.ne').congr_deriv ?_
  change _ / (2 * circularMCFRadius r₀ t) = _; rw [hsq]; field_simp [hrpos]; ring

/-- As `t` approaches `circularMCFExtinctionTime r₀` from below, `circularMCFRadius r₀ t → 0`. -/
theorem tendsto_circularMCFRadius_extinctionTime {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (circularMCFRadius r₀) (𝓝[<] (circularMCFExtinctionTime r₀)) (𝓝 0) := by
  rcases hr₀ with ⟨hr₀0, hr₀1⟩; have h1 : 0 < 1 - r₀ ^ 2 := by nlinarith
  have hcont : Continuous (circularMCFRadius r₀) := by
    rw [funext (circularMCFRadius_def r₀)]; fun_prop
  have hval : circularMCFRadius r₀ (circularMCFExtinctionTime r₀) = 0 := by
    rw [circularMCFRadius_def, circularMCFExtinctionTime_def,
      show 2 * (Real.log (1 / (1 - r₀ ^ 2)) / 2) = Real.log (1 / (1 - r₀ ^ 2)) by ring,
      Real.exp_log (div_pos one_pos h1), mul_one_div_cancel h1.ne', sub_self, Real.sqrt_zero]
  exact tendsto_nhdsWithin_of_tendsto_nhds (hval ▸ hcont.continuousAt.tendsto)

/-- Uniqueness for `dr/dt = (r² - 1) / r`, `r(0) = r₀`: every positive continuous solution on
`[0, T)` equals `circularMCFRadius r₀`. -/
theorem eq_circularMCFRadius_of_hasDerivAt {r₀ T : ℝ} {r : ℝ → ℝ}
    (hr_cont : ContinuousOn r (Ico 0 T)) (hr0 : r 0 = r₀) (hr_pos : ∀ t ∈ Ico 0 T, 0 < r t)
    (hr_ode : ∀ t ∈ Ioo 0 T, HasDerivAt r ((r t ^ 2 - 1) / r t) t) :
    ∀ t ∈ Ico 0 T, r t = circularMCFRadius r₀ t := by
  intro t ⟨ht0, htT⟩; rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rw [hr0, circularMCFRadius_zero (hr0 ▸ (hr_pos 0 ⟨le_rfl, htT⟩).le)]
  · let g : ℝ → ℝ := fun s ↦ (1 - r s ^ 2) * Real.exp (-2 * s)
    have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt htT⟩
    have hg_cont : ContinuousOn g (Icc 0 t) :=
      (continuousOn_const.sub ((hr_cont.mono hsub).pow 2)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hg_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt g 0 s := fun s hs ↦ by
      have hsIoo : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans htT⟩
      have hrs0 : r s ≠ 0 := (hr_pos s ⟨hs.1.le, hsIoo.2⟩).ne'
      exact ((((hr_ode s hsIoo).fun_pow 2).const_sub 1).mul
        (((hasDerivAt_id' s).const_mul (-2)).exp)).congr_deriv (by field_simp [hrs0]; ring)
    obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) ht_pos hg_cont hg_deriv
    have hge : g t = g 0 := sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right
      (sub_ne_zero.mpr ht_pos.ne'))
    have hrel : 1 - r t ^ 2 = (1 - r₀ ^ 2) * Real.exp (2 * t) := by
      calc 1 - r t ^ 2 = g t * Real.exp (2 * t) := by
            simp only [g, mul_assoc, ← Real.exp_add]; simp
        _ = (1 - r₀ ^ 2) * Real.exp (2 * t) := by rw [hge]; simp [g, hr0]
    rw [circularMCFRadius_def, ← show r t ^ 2 = 1 - (1 - r₀ ^ 2) * Real.exp (2 * t) by linarith,
      Real.sqrt_sq (hr_pos t ⟨ht0, htT⟩).le]

/-- Non-stationary shrinking circle theorem on `(S², 𝓡 2)`: for `r₀ ∈ (0, 1)`,
`latitudeCircle (arcsin (circularMCFRadius r₀ t))` solves `SolvesSurfaceMCF` on
`[0, circularMCFExtinctionTime r₀)`. -/
theorem solvesSurfaceMCF_shrinkingLatitudeCircle {r₀ : ℝ} (hr₀ : r₀ ∈ Set.Ioo (0 : ℝ) 1) :
    let θ := fun t ↦ Real.arcsin (circularMCFRadius r₀ t)
    SolvesSurfaceMCF (𝓡 2) (circularMCFExtinctionTime r₀) (2 * Real.pi)
      (latitudeCircle (Real.arcsin r₀)) (fun t φ ↦ latitudeCircle (θ t) φ)
      (fun t φ ↦ latitudeOutwardNormal (θ t) φ) := by
  intro θ; rw [solvesSurfaceMCF_def]
  have hsin_ne : ∀ t ∈ Set.Ico 0 (circularMCFExtinctionTime r₀), Real.sin (θ t) ≠ 0 := by
    intro t ht; have hrt := circularMCFRadius_mem_Ioo hr₀ ht.2
    rw [Real.sin_arcsin (by linarith [hrt.1]) hrt.2.le]; exact hrt.1.ne'
  refine ⟨circularMCFExtinctionTime_pos hr₀, Real.two_pi_pos,
    fun t _ φ ↦ periodic_latitudeCircle (θ t) φ, fun t ht ↦ injOn_latitudeCircle (hsin_ne t ht),
    fun t _ ↦ contMDiff_latitudeCircle (θ t),
    fun t ht φ ↦ curveVelocity_latitudeCircle_ne_zero (hsin_ne t ht) φ,
    fun t _ ↦ isUnitNormalField_latitudeOutwardNormal (θ t),
    fun _ ↦ by simp [θ, circularMCFRadius_zero hr₀.1.le], ?_⟩
  intro t ht φ; have hrt := circularMCFRadius_mem_Ioo hr₀ ht.2
  have hsin_eq : Real.sin (θ t) = circularMCFRadius r₀ t :=
    Real.sin_arcsin (by linarith [hrt.1]) hrt.2.le
  have hcos_eq : Real.cos (θ t) = Real.sqrt (1 - circularMCFRadius r₀ t ^ 2) := Real.cos_arcsin _
  have hcos_pos : 0 < Real.cos (θ t) :=
    hcos_eq ▸ Real.sqrt_pos.mpr (by nlinarith [hrt.1, hrt.2])
  have hθ_deriv : HasDerivAt θ (-(Real.cos (θ t) / Real.sin (θ t))) t := by
    refine ((Real.hasDerivAt_arcsin (by linarith [hrt.1]) hrt.2.ne).comp t
      (hasDerivAt_circularMCFRadius hr₀ ht.2)).congr_deriv ?_
    rw [← hcos_eq, ← hsin_eq,
      show Real.sin (θ t) ^ 2 - 1 = -(Real.cos (θ t) ^ 2) by
        linear_combination Real.sin_sq_add_cos_sq (θ t)]
    field_simp [hcos_pos.ne', hsin_eq ▸ hrt.1.ne']
  have hm := (contMDiff_latitudeCircle_meridian (k := 1) φ).mdifferentiable one_ne_zero (θ t)
  exact ⟨hm.comp t hθ_deriv.hasFDerivAt.hasMFDerivAt.mdifferentiableAt,
    (circularSurfaceMCF_velocity_iff hθ_deriv.differentiableAt (hsin_eq ▸ hrt.1.ne') φ).mpr
      hθ_deriv⟩

/-- Sample-point average horizontal radius `(∑ i, √(x_i² + y_i²)) / M` of `M` points in `ℝ³`. -/
def averageHorizontalRadius {M : ℕ} (pts : Fin M → ℝ³) : ℝ :=
  (∑ i : Fin M, Real.sqrt (pts i 0 ^ 2 + pts i 1 ^ 2)) / M

/-- Defining formula for `averageHorizontalRadius`. -/
theorem averageHorizontalRadius_def {M : ℕ} (pts : Fin M → ℝ³) :
    averageHorizontalRadius pts =
      (∑ i : Fin M, Real.sqrt (pts i 0 ^ 2 + pts i 1 ^ 2)) / M := by rfl

/-- `averageHorizontalRadius pts` is always nonnegative. -/
theorem averageHorizontalRadius_nonneg {M : ℕ} (pts : Fin M → ℝ³) :
    0 ≤ averageHorizontalRadius pts := by
  rw [averageHorizontalRadius_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) (Nat.cast_nonneg M)

/-- When `M ≥ 1`, `0 ≤ sin θ`, and every sample point lies on `latitudeCircle θ`,
`averageHorizontalRadius pts = sin θ`. -/
theorem averageHorizontalRadius_eq_sin_of_mem_latitudeCircle {M : ℕ} (hM : 1 ≤ M) {θ : ℝ}
    (hsin : 0 ≤ Real.sin θ) {pts : Fin M → ℝ³}
    (hpts : ∀ i, ∃ φ, pts i = (latitudeCircle θ φ : ℝ³)) :
    averageHorizontalRadius pts = Real.sin θ := by
  have hterm : ∀ i : Fin M, Real.sqrt (pts i 0 ^ 2 + pts i 1 ^ 2) = Real.sin θ := fun i ↦ by
    obtain ⟨φ, hφ⟩ := hpts i; rw [hφ, horizontalRadius_latitudeCircle, abs_of_nonneg hsin]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hM)
  simp [averageHorizontalRadius_def, hterm, hM0]

end LatitudeCirclesAndMCF

/-! ### Circular surface HMCF on `S²` vs. the scalar radial test ODE -/

section CircularSurfaceHMCF

private lemma eventually_diff_and_hasDerivAt_deriv {g : ℝ → ℝ} {t : ℝ} (hg : ContDiffAt ℝ 2 g t) :
    (∀ᶠ r in 𝓝 t, DifferentiableAt ℝ g r) ∧ HasDerivAt (deriv g) (deriv (deriv g) t) t := by
  have hev : ∀ᶠ r in 𝓝 t, DifferentiableAt ℝ g r := by
    filter_upwards [hg.eventually (by simp)] with r hr; exact hr.differentiableAt two_ne_zero
  have hfderiv := (hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have happ := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp t hfderiv
  exact ⟨hev, happ.hasDerivAt⟩

/-- Intrinsic covariant time acceleration of `t ↦ latitudeCircle (θ t) φ` on `(S², 𝓡 2)`:
`D_t (∂_t (latitudeCircle (θ t) φ)) = θ''(t) • latitudeOutwardNormal (θ t) φ`. -/
theorem acceleration_latitudeCircle_comp {θ : ℝ → ℝ} {t : ℝ} (hθ : ContDiffAt ℝ 2 θ t) (φ : ℝ) :
    acceleration (leviCivitaConnection (𝓡 2) 𝕊²) (fun r ↦ latitudeCircle (θ r) φ) t =
      deriv (deriv θ) t • latitudeOutwardNormal (θ t) φ := by
  set σ : ℝ → 𝕊² := fun r ↦ latitudeCircle (θ r) φ
  have hσ : ContMDiffAt 𝓘(ℝ) (𝓡 2) 2 σ t :=
    (contMDiff_latitudeCircle_meridian (k := 2) φ).contMDiffAt.comp t hθ.contMDiffAt
  obtain ⟨hev, hd2⟩ := eventually_diff_and_hasDerivAt_deriv hθ
  refine acceleration_sphere_eq_of_hasDerivAt (γ := σ) (c := -(deriv θ t ^ 2)) hσ ?_
  have hvel_ev : (fun r ↦ mvfderiv (𝓡 2) ((↑) : 𝕊² → ℝ³) (σ r)
        (TauCeti.Manifold.curveVelocity (𝓡 2) σ r)) =ᶠ[𝓝 t]
      (deriv θ • fun r ↦ (WithLp.toLp 2 (Geometry.Sphere.colatUnitTheta (θ r) φ) : ℝ³)) := by
    filter_upwards [hev] with r hr
    change mvfderiv (𝓡 2) _ (σ r) (TauCeti.Manifold.curveVelocity (𝓡 2) σ r) =
      deriv θ r • WithLp.toLp 2 (Geometry.Sphere.colatUnitTheta (θ r) φ)
    rw [show TauCeti.Manifold.curveVelocity (𝓡 2) σ r =
        deriv θ r • latitudeOutwardNormal (θ r) φ from
        curveVelocity_latitudeCircle_comp hr.hasDerivAt φ,
      map_smul, mvfderiv_latitudeOutwardNormal]
  have hd_theta : HasDerivAt
      (fun r ↦ (WithLp.toLp 2 (Geometry.Sphere.colatUnitTheta (θ r) φ) : ℝ³))
      (deriv θ t • (-(WithLp.toLp 2 (Geometry.Sphere.colatUnitRadial (θ t) φ) : ℝ³))) t := by
    have hbase := hasDerivAt_toLp (Geometry.Sphere.hasDerivAt_colatUnitTheta_theta (θ t) φ)
    rw [WithLp.toLp_neg] at hbase; exact hbase.scomp t hev.self_of_nhds.hasDerivAt
  rw [map_smul, mvfderiv_latitudeOutwardNormal (θ t) φ]
  refine ((hd2.smul hd_theta).congr_of_eventuallyEq hvel_ev).congr_deriv ?_
  simp only [σ, coe_latitudeCircle, smul_neg, smul_smul, ← sq, neg_smul]; exact add_comm _ _

/-- Pointwise equivalence between the intrinsic Surface HMCF acceleration law on `(S², 𝓡 2)` for
`t ↦ latitudeCircle (θ t)` (`sin (θ t) ≠ 0`) and `d²θ/dt² = -(cos (θ t) / sin (θ t))`. -/
theorem circularSurfaceHMCF_accel_iff {θ : ℝ → ℝ} {t : ℝ} (hθ : ContDiffAt ℝ 2 θ t)
    (hsin : Real.sin (θ t) ≠ 0) (φ : ℝ) :
    acceleration (leviCivitaConnection (𝓡 2) 𝕊²) (fun r ↦ latitudeCircle (θ r) φ) t =
        -outwardGeodesicCurvature (𝓡 2) (latitudeCircle (θ t))
          (latitudeOutwardNormal (θ t)) φ • latitudeOutwardNormal (θ t) φ ↔
      deriv (deriv θ) t = -(Real.cos (θ t) / Real.sin (θ t)) := by
  rw [acceleration_latitudeCircle_comp hθ φ, outwardGeodesicCurvature_latitudeCircle hsin φ,
    (smul_left_injective ℝ (latitudeOutwardNormal_ne_zero (θ t) φ)).eq_iff]

/-- Conserved intrinsic energy `(dθ/dt)² / 2 + log(sin θ)` for circular Surface HMCF on `S²`. -/
def circularHMCFIntrinsicEnergy (θ dθ : ℝ) : ℝ := dθ ^ 2 / 2 + Real.log (Real.sin θ)

/-- Defining formula for `circularHMCFIntrinsicEnergy`. -/
theorem circularHMCFIntrinsicEnergy_def (θ dθ : ℝ) :
    circularHMCFIntrinsicEnergy θ dθ = dθ ^ 2 / 2 + Real.log (Real.sin θ) := by rfl

/-- `circularHMCFIntrinsicEnergy (θ s) (deriv θ s)` has zero derivative along solutions of
`d²θ/dt² = -(cos θ / sin θ)` (`sin (θ t) ≠ 0`). -/
theorem hasDerivAt_circularHMCFIntrinsicEnergy {θ : ℝ → ℝ} {t : ℝ} (hsin : Real.sin (θ t) ≠ 0)
    (hθ : HasDerivAt θ (deriv θ t) t)
    (hθ2 : HasDerivAt (deriv θ) (-(Real.cos (θ t) / Real.sin (θ t))) t) :
    HasDerivAt (fun s ↦ circularHMCFIntrinsicEnergy (θ s) (deriv θ s)) 0 t := by
  refine (((hθ2.fun_pow 2).div_const 2).add (hθ.sin.log hsin)).congr_deriv ?_
  field_simp [hsin]; ring

/-- Second derivative of `r = sin ∘ θ` under `d²θ/dt² = -(cos θ / sin θ)`:
`d²r/dt² = (r(t)² - 1) / r(t) - r(t) * (dθ/dt)²`. -/
theorem deriv_deriv_sin_of_circularSurfaceHMCF {θ : ℝ → ℝ} {t : ℝ} (hθ : ContDiffAt ℝ 2 θ t)
    (hsin : Real.sin (θ t) ≠ 0) (hacc : deriv (deriv θ) t = -(Real.cos (θ t) / Real.sin (θ t))) :
    let r := fun s ↦ Real.sin (θ s)
    deriv (deriv r) t = (r t ^ 2 - 1) / r t - r t * deriv θ t ^ 2 := by
  dsimp only; obtain ⟨hev, hd2⟩ := eventually_diff_and_hasDerivAt_deriv hθ
  have hdr_ev : deriv (fun s ↦ Real.sin (θ s)) =ᶠ[𝓝 t] fun s ↦ Real.cos (θ s) * deriv θ s := by
    filter_upwards [hev] with s hs; exact hs.hasDerivAt.sin.deriv
  rw [hdr_ev.deriv_eq, (hev.self_of_nhds.hasDerivAt.cos.fun_mul hd2).deriv, hacc]
  field_simp [hsin]; linear_combination -(Real.sin_sq_add_cos_sq (θ t))

/-- Radial form of the circular Surface HMCF horizontal-radius equation on `θ(t) ∈ (0, π / 2)`:
`d²r/dt² = (r(t)² - 1) / r(t) - (r(t) / (1 - r(t)²)) * (dr/dt)²`. -/
theorem deriv_deriv_sin_of_circularSurfaceHMCF_in_radius {θ : ℝ → ℝ} {t : ℝ}
    (hθ : ContDiffAt ℝ 2 θ t) (hθIoo : θ t ∈ Ioo 0 (Real.pi / 2))
    (hacc : deriv (deriv θ) t = -(Real.cos (θ t) / Real.sin (θ t))) :
    let r := fun s ↦ Real.sin (θ s)
    deriv (deriv r) t = (r t ^ 2 - 1) / r t - (r t / (1 - r t ^ 2)) * deriv r t ^ 2 := by
  dsimp only; obtain ⟨hsin_pos, hcos_pos⟩ := sin_pos_and_cos_pos_of_mem_Ioo hθIoo
  obtain ⟨hev, _⟩ := eventually_diff_and_hasDerivAt_deriv hθ
  have hdr : deriv (fun s ↦ Real.sin (θ s)) t = Real.cos (θ t) * deriv θ t :=
    hev.self_of_nhds.hasDerivAt.sin.deriv
  have h1mr2 : 1 - Real.sin (θ t) ^ 2 = Real.cos (θ t) ^ 2 := by
    linear_combination -(Real.sin_sq_add_cos_sq (θ t))
  rw [deriv_deriv_sin_of_circularSurfaceHMCF hθ hsin_pos.ne' hacc, hdr, h1mr2]
  field_simp [hsin_pos.ne', pow_ne_zero 2 hcos_pos.ne']

/-- Under `d²θ/dt² = -(cos θ / sin θ)` (`sin (θ t) ≠ 0`), `r = sin ∘ θ` satisfies
`d²r/dt² = (r(t)² - 1) / r(t)` at time `t` iff `deriv θ t = 0`. -/
theorem deriv_deriv_sin_eq_testODE_iff {θ : ℝ → ℝ} {t : ℝ} (hθ : ContDiffAt ℝ 2 θ t)
    (hsin : Real.sin (θ t) ≠ 0) (hacc : deriv (deriv θ) t = -(Real.cos (θ t) / Real.sin (θ t))) :
    let r := fun s ↦ Real.sin (θ s); deriv (deriv r) t = (r t ^ 2 - 1) / r t ↔ deriv θ t = 0 := by
  dsimp only; rw [deriv_deriv_sin_of_circularSurfaceHMCF hθ hsin hacc, sub_eq_self, mul_eq_zero,
    or_iff_right hsin, sq_eq_zero_iff]

/-- Quadratic colatitude trajectory `θ₀ + ω₀ t - (cos θ₀ / (2 sin θ₀)) t²` realizing the exact
intrinsic Surface HMCF acceleration at `t = 0`. -/
def explicitCircularHMCFTrajectory (θ₀ ω₀ t : ℝ) : ℝ :=
  θ₀ + ω₀ * t - (Real.cos θ₀ / (2 * Real.sin θ₀)) * t ^ 2

/-- Defining formula for `explicitCircularHMCFTrajectory`. -/
theorem explicitCircularHMCFTrajectory_def (θ₀ ω₀ t : ℝ) :
    explicitCircularHMCFTrajectory θ₀ ω₀ t =
      θ₀ + ω₀ * t - (Real.cos θ₀ / (2 * Real.sin θ₀)) * t ^ 2 := by rfl

/-- Counterexample on `(S², 𝓡 2)` at `t = 0` for `θ₀ ∈ (0, π / 2)` and `ω₀ ≠ 0`:
`latitudeCircle (explicitCircularHMCFTrajectory θ₀ ω₀ t)` satisfies intrinsic Surface HMCF at
`t = 0`, while `r = sin ∘ θ` has `d²r/dt² (0) < (r(0)² - 1) / r(0)` (`≠`). -/
theorem circularSurfaceHMCF_counterexample_nonzero_vel {θ₀ ω₀ : ℝ}
    (hθ₀ : θ₀ ∈ Ioo 0 (Real.pi / 2)) (hω₀ : ω₀ ≠ 0) :
    let θ := explicitCircularHMCFTrajectory θ₀ ω₀
    let r := fun t ↦ Real.sin (θ t)
    (∀ φ, acceleration (leviCivitaConnection (𝓡 2) 𝕊²) (fun t ↦ latitudeCircle (θ t) φ) 0 =
      -outwardGeodesicCurvature (𝓡 2) (latitudeCircle (θ 0))
        (latitudeOutwardNormal (θ 0)) φ • latitudeOutwardNormal (θ 0) φ) ∧
      0 < r 0 ∧ deriv r 0 ≠ 0 ∧
      deriv (deriv r) 0 < (r 0 ^ 2 - 1) / r 0 ∧ deriv (deriv r) 0 ≠ (r 0 ^ 2 - 1) / r 0 := by
  intro θ r; have hθ0_eq : θ 0 = θ₀ := by simp [θ, explicitCircularHMCFTrajectory_def]
  obtain ⟨hsin0, hcos0⟩ := sin_pos_and_cos_pos_of_mem_Ioo hθ₀
  have hθ_cd : ContDiff ℝ 2 θ := by
    rw [show θ = _ from funext (explicitCircularHMCFTrajectory_def θ₀ ω₀)]; fun_prop
  have hd1_all : ∀ t, HasDerivAt θ (ω₀ - (Real.cos θ₀ / Real.sin θ₀) * t) t := fun t ↦ by
    refine ((((hasDerivAt_id' t).const_mul ω₀).const_add θ₀).sub
      (((hasDerivAt_id' t).fun_pow 2).const_mul _)).congr_deriv (by field_simp [hsin0.ne']; ring)
  have hd1_fun : deriv θ = fun t ↦ ω₀ - (Real.cos θ₀ / Real.sin θ₀) * t :=
    funext fun t ↦ (hd1_all t).deriv
  have hd2_0 : deriv (deriv θ) 0 = -(Real.cos (θ 0) / Real.sin (θ 0)) := by
    rw [hd1_fun, hθ0_eq]
    exact (((hasDerivAt_id' (0 : ℝ)).const_mul (Real.cos θ₀ / Real.sin θ₀)).const_sub ω₀
      |>.congr_deriv (by ring)).deriv
  have hhmcf := fun φ ↦
    (circularSurfaceHMCF_accel_iff hθ_cd.contDiffAt (hθ0_eq ▸ hsin0.ne') φ).mpr hd2_0
  have hdr0 : deriv r 0 = Real.cos θ₀ * ω₀ := by
    simpa only [r, hθ0_eq, sub_zero, mul_zero] using (hd1_all 0).sin.deriv
  have hdr2 : deriv (deriv r) 0 = (r 0 ^ 2 - 1) / r 0 - r 0 * ω₀ ^ 2 := by
    have h := deriv_deriv_sin_of_circularSurfaceHMCF hθ_cd.contDiffAt (hθ0_eq ▸ hsin0.ne') hd2_0
    simpa only [r, show deriv θ 0 = ω₀ by simp [hd1_fun]] using h
  have hr0_pos : 0 < r 0 := by simpa only [r, hθ0_eq] using hsin0
  have hstrict : deriv (deriv r) 0 < (r 0 ^ 2 - 1) / r 0 := by
    linarith [hdr2, mul_pos hr0_pos (sq_pos_of_ne_zero hω₀)]
  exact ⟨hhmcf, hr0_pos, hdr0 ▸ mul_ne_zero hcos0.ne' hω₀, hstrict, hstrict.ne⟩

/-- Open-interval impossibility theorem on `(S², 𝓡 2)`: on `(0, δ)` (`δ > 0`), no `C²` trajectory
`θ(t) ∈ (0, π / 2)` satisfies both intrinsic Surface HMCF and `d²r/dt² = (r² - 1) / r` for
`r = sin ∘ θ`, even from rest. -/
theorem not_circularSurfaceHMCF_and_scalarTestODE_on_Ioo {δ : ℝ} (hδ : 0 < δ) {θ : ℝ → ℝ}
    (hθ_reg : ∀ t ∈ Ioo 0 δ, ContDiffAt ℝ 2 θ t)
    (hθ_Ioo : ∀ t ∈ Ioo 0 δ, θ t ∈ Ioo 0 (Real.pi / 2))
    (hhmcf : ∀ t ∈ Ioo 0 δ, ∀ φ,
      acceleration (leviCivitaConnection (𝓡 2) 𝕊²) (fun r ↦ latitudeCircle (θ r) φ) t =
        -outwardGeodesicCurvature (𝓡 2) (latitudeCircle (θ t))
          (latitudeOutwardNormal (θ t)) φ • latitudeOutwardNormal (θ t) φ)
    (hode : ∀ t ∈ Ioo 0 δ,
      deriv (deriv (fun s ↦ Real.sin (θ s))) t =
        (Real.sin (θ t) ^ 2 - 1) / Real.sin (θ t)) : False := by
  have hθ_acc : ∀ t ∈ Ioo 0 δ, deriv (deriv θ) t = -(Real.cos (θ t) / Real.sin (θ t)) :=
    fun t ht ↦ (circularSurfaceHMCF_accel_iff (hθ_reg t ht)
      (sin_pos_and_cos_pos_of_mem_Ioo (hθ_Ioo t ht)).1.ne' 0).mp (hhmcf t ht 0)
  have hdθ_zero : ∀ t ∈ Ioo 0 δ, deriv θ t = 0 := fun t ht ↦
    (deriv_deriv_sin_eq_testODE_iff (hθ_reg t ht)
      (sin_pos_and_cos_pos_of_mem_Ioo (hθ_Ioo t ht)).1.ne' (hθ_acc t ht)).mp (hode t ht)
  have ht₀ : δ / 2 ∈ Ioo 0 δ := ⟨by linarith, by linarith⟩
  have hev : deriv θ =ᶠ[𝓝 (δ / 2)] fun _ ↦ (0 : ℝ) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht₀) hdθ_zero
  have hd2_zero : deriv (deriv θ) (δ / 2) = 0 := by rw [hev.deriv_eq, deriv_const]
  obtain ⟨hsin0, hcos0⟩ := sin_pos_and_cos_pos_of_mem_Ioo (hθ_Ioo (δ / 2) ht₀)
  have hneg : deriv (deriv θ) (δ / 2) < 0 := by
    rw [hθ_acc (δ / 2) ht₀]; exact neg_lt_zero.mpr (div_pos hcos0 hsin0)
  linarith

/-- Classical solution predicate for `d²r/dt² = (r² - 1) / r` (`t > 0`), `r(0) = r₀`,
`dr/dt (0) = V₀`. -/
def SolvesScalarCircularHMCFTestODE (r₀ V₀ : ℝ) (r : ℝ → ℝ) : Prop :=
  r 0 = r₀ ∧ HasDerivAt r V₀ 0 ∧ ∀ t > 0, 0 < r t ∧ HasDerivAt (deriv r) ((r t ^ 2 - 1) / r t) t

/-- Defining formula for `SolvesScalarCircularHMCFTestODE`. -/
theorem solvesScalarCircularHMCFTestODE_def (r₀ V₀ : ℝ) (r : ℝ → ℝ) :
    SolvesScalarCircularHMCFTestODE r₀ V₀ r ↔
      r 0 = r₀ ∧ HasDerivAt r V₀ 0 ∧
        ∀ t > 0, 0 < r t ∧ HasDerivAt (deriv r) ((r t ^ 2 - 1) / r t) t := by rfl

/-- The constant unit radius `r(t) = 1` solves `SolvesScalarCircularHMCFTestODE 1 0`. -/
theorem solvesScalarCircularHMCFTestODE_one :
    SolvesScalarCircularHMCFTestODE 1 0 (fun _ ↦ 1) := by
  rw [solvesScalarCircularHMCFTestODE_def]
  refine ⟨rfl, hasDerivAt_const 0 1, fun t _ ↦ ⟨one_pos, ?_⟩⟩
  norm_num; simpa only [deriv_const'] using hasDerivAt_const t (0 : ℝ)

/-- Conserved mechanical energy `(dr/dt)² / 2 - r² / 2 + log r` of `d²r/dt² = (r² - 1) / r`. -/
def scalarCircularHMCFTestEnergy (r dr : ℝ) : ℝ := dr ^ 2 / 2 - r ^ 2 / 2 + Real.log r

/-- Defining formula for `scalarCircularHMCFTestEnergy`. -/
theorem scalarCircularHMCFTestEnergy_def (r dr : ℝ) :
    scalarCircularHMCFTestEnergy r dr = dr ^ 2 / 2 - r ^ 2 / 2 + Real.log r := by rfl

/-- `scalarCircularHMCFTestEnergy (r s) (deriv r s)` has zero derivative along positive solutions
of `d²r/dt² = (r² - 1) / r`. -/
theorem hasDerivAt_scalarCircularHMCFTestEnergy {r : ℝ → ℝ} {t : ℝ} (hrpos : 0 < r t)
    (hr1 : HasDerivAt r (deriv r t) t)
    (hr2 : HasDerivAt (deriv r) ((r t ^ 2 - 1) / r t) t) :
    HasDerivAt (fun s ↦ scalarCircularHMCFTestEnergy (r s) (deriv r s)) 0 t := by
  refine ((((hr2.fun_pow 2).div_const 2).sub ((hr1.fun_pow 2).div_const 2)).add
    (hr1.log hrpos.ne')).congr_deriv ?_
  field_simp [hrpos.ne']; ring

end CircularSurfaceHMCF

end Papers.arxiv_2409_03139
