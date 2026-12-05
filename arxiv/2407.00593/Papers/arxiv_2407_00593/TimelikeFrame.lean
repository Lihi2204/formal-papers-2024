module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bowen Zhao, Shing-Tung Yau, Lars Andersson,
   "A proposal of quasi-local mass for 2-surfaces of timelike mean curvature", arXiv:2407.00593
   (v1), https://arxiv.org/abs/2407.00593. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2407.00593/README.md.
-/

public import Papers.arxiv_2407_00593.CanonicalGauge
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Topology

/-!
# Spacelike-$T$ Canonical Frame, Connection Form, and Hamiltonian Extremization

This module formalizes the canonical normal frame, generalized mean curvature pairing, normal
connection transformation, and Hamiltonian extremization for 2-surfaces with timelike mean curvature
vector, following Section 3.1 of Zhao, Yau, and Andersson (`arXiv:2407.00593v1`).

## Main declarations

All public declarations live in `namespace Papers.«arxiv-2407.00593»`:

* `timelikeCanonicalV`, `timelikeCanonicalU`: the boosted Lorentzian normal frame
  `v = cosh θ · e_J - sinh θ · e_H`, `u = -sinh θ · e_J + cosh θ · e_H`, with Lorentzian
  orthonormality (`timelikeCanonicalV_inner_self`, `timelikeCanonicalU_inner_self`,
  `timelikeCanonicalV_inner_u`), inverse frame identities, and mean-curvature inner products.
* `spacelikeGaugeVector`, `timelikeGaugeAngle`, `timelike_canonical_gauge_iff`: the unit
  spacelike gauge vector `T = √(1 - B(N, N)) · v + N` and equivalence between the canonical gauge
  `B(T, H) = -Δτ` and `θ = arsinh(Δτ / (|H| √(1 - B(N, N))))`.
* `generalizedMeanCurvatureVector`, `timelikeReferenceGaugeVector`,
  `neg_inner_generalizedMeanCurvatureVector_spacelikeGaugeVector`,
  `neg_inner_generalizedMeanCurvatureVector_timelikeReferenceGaugeVector`: generalized mean
  curvature vector `Ξ = k u + K_vec - (tr K) v` and algebraic pairings `-B(Ξ, T)` and `-B(Ξ₀, T₀)`.
* `normalConnectionOneForm`, `normalConnectionOneForm_timelikeCanonicalV`,
  `integral_neg_sqrt_inner_u_H_add_normalConnectionOneForm`: transformation law
  `α_v(Y) = α_J(Y) + ⟪∇θ, Y⟫` under a metric-compatible normal connection and its integrated form.
* `timelikeHamiltonianIntegrand`, `strictConcaveOn_timelikeHamiltonianIntegrand`,
  `timelikeHamiltonianIntegrand_lt_maximizer`,
  `maximizer_angle_neg_mgradient_eq_timelikeGaugeAngle`: strict concavity and unique global
  maximization of `-√(1 - |N|²) cosh θ |H| - θ (∇ · N)`, recovering `timelikeGaugeAngle` when
  `N = -∇τ`.

## Source correspondence

Corresponds to `Main.tex` (`arXiv:2407.00593v1`), Section 3.1
(lines 198–241): canonical frame (`\eqref{eq:change_basis}`), canonical gauge angle
(`\eqref{eq:angle_timelike}`), generalized mean curvature pairing, and Hamiltonian extremization.

-/

@[expose] public section

open Bundle FiberBundle Manifold MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace Papers.arxiv_2407_00593

/-! ### Section 1: Spacelike-$T$ Canonical Frame and Gauge Angle for Timelike $H$ -/
section CanonicalFrame

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The spacelike unit normal `v = cosh θ · e_J - sinh θ · e_H` in the canonical frame for a
surface with timelike mean curvature vector. -/
def timelikeCanonicalV (eJ eH : V) (θ : ℝ) : V :=
  Real.cosh θ • eJ - Real.sinh θ • eH

/-- Definitional unfolding of `timelikeCanonicalV`. -/
theorem timelikeCanonicalV_def (eJ eH : V) (θ : ℝ) :
    timelikeCanonicalV eJ eH θ = Real.cosh θ • eJ - Real.sinh θ • eH :=
  rfl

/-- At boost angle `0`, `timelikeCanonicalV` reduces to `e_J`. -/
@[simp]
theorem timelikeCanonicalV_zero (eJ eH : V) :
    timelikeCanonicalV eJ eH 0 = eJ := by
  simp [timelikeCanonicalV_def]

/-- The future-pointing timelike unit normal `u = -sinh θ · e_J + cosh θ · e_H` in the canonical
frame for a surface with timelike mean curvature vector. -/
def timelikeCanonicalU (eJ eH : V) (θ : ℝ) : V :=
  -Real.sinh θ • eJ + Real.cosh θ • eH

/-- Definitional unfolding of `timelikeCanonicalU`. -/
theorem timelikeCanonicalU_def (eJ eH : V) (θ : ℝ) :
    timelikeCanonicalU eJ eH θ = -Real.sinh θ • eJ + Real.cosh θ • eH :=
  rfl

/-- At boost angle `0`, `timelikeCanonicalU` reduces to `e_H`. -/
@[simp]
theorem timelikeCanonicalU_zero (eJ eH : V) :
    timelikeCanonicalU eJ eH 0 = eH := by
  simp [timelikeCanonicalU_def]

/-- The canonical normal vector `v` is unit spacelike (`B v v = 1`). -/
theorem timelikeCanonicalV_inner_self (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hB : ∀ x y, B x y = B y x) {eJ eH : V}
    (hJ : B eJ eJ = 1) (hH : B eH eH = -1) (hJH : B eJ eH = 0) (θ : ℝ) :
    B (timelikeCanonicalV eJ eH θ) (timelikeCanonicalV eJ eH θ) = 1 := by
  have hHJ : B eH eJ = 0 := (hB eH eJ).trans hJH
  simp only [timelikeCanonicalV_def, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hJ, hH, hJH, hHJ]
  have hch := Real.cosh_sq_sub_sinh_sq θ
  linarith [show Real.cosh θ * (Real.cosh θ * 1 - Real.sinh θ * 0) -
      Real.sinh θ * (Real.cosh θ * 0 - Real.sinh θ * (-1)) =
    Real.cosh θ ^ 2 - Real.sinh θ ^ 2 by ring]

/-- The canonical normal vector `u` is unit timelike (`B u u = -1`). -/
theorem timelikeCanonicalU_inner_self (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hB : ∀ x y, B x y = B y x) {eJ eH : V}
    (hJ : B eJ eJ = 1) (hH : B eH eH = -1) (hJH : B eJ eH = 0) (θ : ℝ) :
    B (timelikeCanonicalU eJ eH θ) (timelikeCanonicalU eJ eH θ) = -1 := by
  have hHJ : B eH eJ = 0 := (hB eH eJ).trans hJH
  simp only [timelikeCanonicalU_def, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hJ, hH, hJH, hHJ]
  have hch := Real.cosh_sq_sub_sinh_sq θ
  linarith [show -(Real.sinh θ * (-(Real.sinh θ * 1) + Real.cosh θ * 0)) +
      Real.cosh θ * (-(Real.sinh θ * 0) + Real.cosh θ * (-1)) =
    -(Real.cosh θ ^ 2 - Real.sinh θ ^ 2) by ring]

/-- The canonical normal vectors `v` and `u` are orthogonal (`B v u = 0`). -/
theorem timelikeCanonicalV_inner_u (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hB : ∀ x y, B x y = B y x) {eJ eH : V}
    (hJ : B eJ eJ = 1) (hH : B eH eH = -1) (hJH : B eJ eH = 0) (θ : ℝ) :
    B (timelikeCanonicalV eJ eH θ) (timelikeCanonicalU eJ eH θ) = 0 := by
  have hHJ : B eH eJ = 0 := (hB eH eJ).trans hJH
  simp only [timelikeCanonicalV_def, timelikeCanonicalU_def, map_sub, map_add, map_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hJ, hH, hJH, hHJ]
  ring

/-- Inverse frame identity recovering `e_J = cosh θ · v + sinh θ · u`. -/
theorem cosh_smul_timelikeCanonicalV_add_sinh_smul_u (eJ eH : V) (θ : ℝ) :
    Real.cosh θ • timelikeCanonicalV eJ eH θ +
      Real.sinh θ • timelikeCanonicalU eJ eH θ = eJ := by
  have hch := Real.cosh_sq_sub_sinh_sq θ
  calc Real.cosh θ • (Real.cosh θ • eJ - Real.sinh θ • eH) +
        Real.sinh θ • (-Real.sinh θ • eJ + Real.cosh θ • eH)
      = (Real.cosh θ ^ 2 - Real.sinh θ ^ 2) • eJ +
          (-Real.cosh θ * Real.sinh θ + Real.sinh θ * Real.cosh θ) • eH := by module
    _ = (1 : ℝ) • eJ + (0 : ℝ) • eH := by
          have h0 : -Real.cosh θ * Real.sinh θ + Real.sinh θ * Real.cosh θ = 0 := by ring
          rw [hch, h0]
    _ = eJ := by simp

/-- Inverse frame identity recovering `e_H = sinh θ · v + cosh θ · u`. -/
theorem sinh_smul_timelikeCanonicalV_add_cosh_smul_u (eJ eH : V) (θ : ℝ) :
    Real.sinh θ • timelikeCanonicalV eJ eH θ +
      Real.cosh θ • timelikeCanonicalU eJ eH θ = eH := by
  have hch := Real.cosh_sq_sub_sinh_sq θ
  calc Real.sinh θ • (Real.cosh θ • eJ - Real.sinh θ • eH) +
        Real.cosh θ • (-Real.sinh θ • eJ + Real.cosh θ • eH)
      = (Real.sinh θ * Real.cosh θ - Real.cosh θ * Real.sinh θ) • eJ +
          (Real.cosh θ ^ 2 - Real.sinh θ ^ 2) • eH := by module
    _ = (0 : ℝ) • eJ + (1 : ℝ) • eH := by
          have h0 : Real.sinh θ * Real.cosh θ - Real.cosh θ * Real.sinh θ = 0 := by ring
          rw [hch, h0]
    _ = eH := by simp

/-- Inner product of `u` with the timelike mean curvature vector `H = -|H| e_H`. -/
theorem timelikeCanonicalU_inner_meanCurvature (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    {eJ eH : V} (hH : B eH eH = -1) (hJH : B eJ eH = 0) (θ absH : ℝ) :
    B (timelikeCanonicalU eJ eH θ) (-absH • eH) = absH * Real.cosh θ := by
  simp only [timelikeCanonicalU_def, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hH, hJH]
  ring

/-- Inner product of `v` with the timelike mean curvature vector `H = -|H| e_H`. -/
theorem timelikeCanonicalV_inner_meanCurvature (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    {eJ eH : V} (hH : B eH eH = -1) (hJH : B eJ eH = 0) (θ absH : ℝ) :
    B (timelikeCanonicalV eJ eH θ) (-absH • eH) = -absH * Real.sinh θ := by
  simp only [timelikeCanonicalV_def, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hH, hJH]
  ring

/-- The spacelike unit gauge vector `T = √(1 - B(N, N)) · v + N` in the normal-plus-tangent
decomposition along a tangent vector `N`. -/
def spacelikeGaugeVector (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v vecN : V) : V :=
  Real.sqrt (1 - B vecN vecN) • v + vecN

/-- Definitional unfolding of `spacelikeGaugeVector`. -/
theorem spacelikeGaugeVector_def (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v vecN : V) :
    spacelikeGaugeVector B v vecN = Real.sqrt (1 - B vecN vecN) • v + vecN :=
  rfl

/-- When `v` is unit spacelike, `N` is orthogonal to `v`, and `B(N, N) ≤ 1`, the gauge vector
`T = √(1 - B(N, N)) · v + N` is unit spacelike (`B T T = 1`). -/
theorem spacelikeGaugeVector_inner_self (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hB : ∀ x y, B x y = B y x) {v vecN : V}
    (hv : B v v = 1) (hvN : B v vecN = 0) (hN : B vecN vecN ≤ 1) :
    B (spacelikeGaugeVector B v vecN) (spacelikeGaugeVector B v vecN) = 1 := by
  have hNv : B vecN v = 0 := (hB vecN v).trans hvN
  have hsq : Real.sqrt (1 - B vecN vecN) * Real.sqrt (1 - B vecN vecN) = 1 - B vecN vecN :=
    Real.mul_self_sqrt (sub_nonneg.mpr hN)
  simp only [spacelikeGaugeVector_def, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hv, hvN, hNv]
  linarith [show Real.sqrt (1 - B vecN vecN) * (Real.sqrt (1 - B vecN vecN) * 1 + 0) +
      (Real.sqrt (1 - B vecN vecN) * 0 + B vecN vecN) =
    Real.sqrt (1 - B vecN vecN) * Real.sqrt (1 - B vecN vecN) + B vecN vecN by ring]

/-- The gauge vector `T` is orthogonal to `u` (`B u T = 0`). -/
theorem spacelikeGaugeVector_inner_u (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hB : ∀ x y, B x y = B y x) {u v vecN : V}
    (hvu : B v u = 0) (huN : B u vecN = 0) :
    B u (spacelikeGaugeVector B v vecN) = 0 := by
  have huv : B u v = 0 := (hB u v).trans hvu
  simp only [spacelikeGaugeVector_def, map_add, map_smul, smul_eq_mul, huv, huN]
  ring

/-- The inner product of `v` with the gauge vector `T` is `√(1 - B(N, N))`. -/
theorem spacelikeGaugeVector_inner_v (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    {v vecN : V} (hv : B v v = 1) (hvN : B v vecN = 0) :
    B v (spacelikeGaugeVector B v vecN) = Real.sqrt (1 - B vecN vecN) := by
  simp only [spacelikeGaugeVector_def, map_add, map_smul, smul_eq_mul, hv, hvN]
  ring

/-- The hyperbolic boost angle `θ = arsinh(Δτ / (|H| √(1 - |∇τ|²)))` determined by the canonical
gauge condition `B(T, H) = -Δτ` when the mean curvature vector `H` is timelike. -/
def timelikeGaugeAngle (absH gradNormSq lapTau : ℝ) : ℝ :=
  Real.arsinh (lapTau / (absH * Real.sqrt (1 - gradNormSq)))

/-- Definitional unfolding of `timelikeGaugeAngle`. -/
theorem timelikeGaugeAngle_def (absH gradNormSq lapTau : ℝ) :
    timelikeGaugeAngle absH gradNormSq lapTau =
      Real.arsinh (lapTau / (absH * Real.sqrt (1 - gradNormSq))) :=
  rfl

/-- At `lapTau = 0`, the canonical gauge angle vanishes. -/
@[simp]
theorem timelikeGaugeAngle_zero (absH gradNormSq : ℝ) :
    timelikeGaugeAngle absH gradNormSq 0 = 0 := by
  simp [timelikeGaugeAngle_def]

/-- **Canonical gauge equivalence for timelike mean curvature.** When `H = -absH · e_H` with
`0 < absH` and `B(N, N) < 1`, the canonical gauge condition `B(T, H) = -Δτ` is equivalent to
`sinh θ = Δτ / (absH · √(1 - B(N, N)))`, and hence to `θ = timelikeGaugeAngle absH (B N N) Δτ`. -/
theorem timelike_canonical_gauge_iff (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hB : ∀ x y, B x y = B y x) {eJ eH vecN : V} {θ absH lapTau : ℝ}
    (hH : B eH eH = -1) (hJH : B eJ eH = 0) (heHN : B eH vecN = 0)
    (habsH : 0 < absH) (hN : B vecN vecN < 1) :
    (B (spacelikeGaugeVector B (timelikeCanonicalV eJ eH θ) vecN) (-absH • eH) = -lapTau ↔
      Real.sinh θ = lapTau / (absH * Real.sqrt (1 - B vecN vecN))) ∧
    (Real.sinh θ = lapTau / (absH * Real.sqrt (1 - B vecN vecN)) ↔
      θ = timelikeGaugeAngle absH (B vecN vecN) lapTau) := by
  have hNeH : B vecN eH = 0 := (hB vecN eH).trans heHN
  have hsqrt_pos : 0 < Real.sqrt (1 - B vecN vecN) := Real.sqrt_pos.mpr (sub_pos.mpr hN)
  have hc_pos : 0 < absH * Real.sqrt (1 - B vecN vecN) := mul_pos habsH hsqrt_pos
  have hvH : B (timelikeCanonicalV eJ eH θ) (-absH • eH) = -absH * Real.sinh θ :=
    timelikeCanonicalV_inner_meanCurvature B hH hJH θ absH
  have hinner :
      B (spacelikeGaugeVector B (timelikeCanonicalV eJ eH θ) vecN) (-absH • eH) =
        -(Real.sinh θ * (absH * Real.sqrt (1 - B vecN vecN))) := by
    calc B (spacelikeGaugeVector B (timelikeCanonicalV eJ eH θ) vecN) (-absH • eH)
        = Real.sqrt (1 - B vecN vecN) * B (timelikeCanonicalV eJ eH θ) (-absH • eH) +
            B vecN (-absH • eH) := by
            rw [spacelikeGaugeVector_def, map_add, LinearMap.add_apply, B.map_smul,
              LinearMap.smul_apply, smul_eq_mul]
      _ = -(Real.sinh θ * (absH * Real.sqrt (1 - B vecN vecN))) := by
            rw [hvH, (B vecN).map_smul, smul_eq_mul, hNeH]; ring
  refine ⟨?_, ?_⟩
  · rw [hinner, neg_inj, eq_div_iff hc_pos.ne']
  · rw [timelikeGaugeAngle_def]
    exact ⟨fun h ↦ by rw [← h, Real.arsinh_sinh], fun h ↦ by rw [h, Real.sinh_arsinh]⟩

end CanonicalFrame

/-!
### Section 2: Generalized Mean Curvature Vector, Connection Form, and Hamiltonian Extremization
-/

section GeneralizedMeanCurvature

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The generalized mean curvature vector `Ξ = k u + K_vec - (tr K) v` associated with a normal
frame `{v, u}`, mean curvature components `k`, `tr K`, and normal-connection vector `K_vec`. -/
def generalizedMeanCurvatureVector (u v KVec : V) (k trK : ℝ) : V :=
  k • u + KVec - trK • v

/-- Definitional unfolding of `generalizedMeanCurvatureVector`. -/
theorem generalizedMeanCurvatureVector_def (u v KVec : V) (k trK : ℝ) :
    generalizedMeanCurvatureVector u v KVec k trK = k • u + KVec - trK • v :=
  rfl

/-- The future-pointing timelike unit reference vector `T₀ = √(1 + B(∇τ, ∇τ)) · u₀ - ∇τ` in
Minkowski space. -/
def timelikeReferenceGaugeVector (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u₀ gradTau : V) : V :=
  Real.sqrt (1 + B gradTau gradTau) • u₀ - gradTau

/-- Definitional unfolding of `timelikeReferenceGaugeVector`. -/
theorem timelikeReferenceGaugeVector_def (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u₀ gradTau : V) :
    timelikeReferenceGaugeVector B u₀ gradTau =
      Real.sqrt (1 + B gradTau gradTau) • u₀ - gradTau :=
  rfl

/-- **Algebraic pairing for the physical generalized mean curvature vector:** for
`Ξ = k u - α_v^♯ - (tr K) v` with `k = -B(H, v)` and `tr K = -B(H, u)`, pairing `-Ξ` against the
spacelike gauge vector `T = √(1 - B(N, N)) · v + N` gives `-√(1 - B(N, N)) · B(u, H) + B(α_v^♯, N)`.
-/
theorem neg_inner_generalizedMeanCurvatureVector_spacelikeGaugeVector
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ x y, B x y = B y x)
    {u v H αSharp vecN : V}
    (hv : B v v = 1) (huv : B u v = 0)
    (huN : B u vecN = 0) (hvN : B v vecN = 0) (hvα : B v αSharp = 0) :
    -B (generalizedMeanCurvatureVector u v (-αSharp) (-B H v) (-B H u))
        (spacelikeGaugeVector B v vecN) =
      -Real.sqrt (1 - B vecN vecN) * B u H + B αSharp vecN := by
  have hαv : B αSharp v = 0 := (hB αSharp v).trans hvα
  have hHu : B H u = B u H := hB H u
  simp only [generalizedMeanCurvatureVector_def, spacelikeGaugeVector_def,
    map_sub, map_add, map_smul, map_neg, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul,
    hv, huv, huN, hvN, hαv, hHu]
  ring

/-- **Algebraic pairing for the reference generalized mean curvature vector:** for
`Ξ₀ = k₀ u₀ - α_{v₀}^♯ - (tr K₀) v₀` with `k₀ = -B(H₀, v₀)` and `tr K₀ = -B(H₀, u₀)`, pairing
`-Ξ₀` against `T₀ = √(1 + B(∇τ, ∇τ)) · u₀ - ∇τ` gives
`-√(1 + B(∇τ, ∇τ)) · B(v₀, H₀) + B(α_{v₀}^♯, -∇τ)`. -/
theorem neg_inner_generalizedMeanCurvatureVector_timelikeReferenceGaugeVector
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ x y, B x y = B y x)
    {u₀ v₀ H₀ α₀Sharp gradTau : V}
    (hu₀ : B u₀ u₀ = -1) (huv₀ : B u₀ v₀ = 0)
    (hu₀g : B u₀ gradTau = 0) (hv₀g : B v₀ gradTau = 0) (hu₀α : B u₀ α₀Sharp = 0) :
    -B (generalizedMeanCurvatureVector u₀ v₀ (-α₀Sharp) (-B H₀ v₀) (-B H₀ u₀))
        (timelikeReferenceGaugeVector B u₀ gradTau) =
      -Real.sqrt (1 + B gradTau gradTau) * B v₀ H₀ + B α₀Sharp (-gradTau) := by
  have hv₀u₀ : B v₀ u₀ = 0 := (hB v₀ u₀).trans huv₀
  have hαu₀ : B α₀Sharp u₀ = 0 := (hB α₀Sharp u₀).trans hu₀α
  have hHv₀ : B H₀ v₀ = B v₀ H₀ := hB H₀ v₀
  simp only [generalizedMeanCurvatureVector_def, timelikeReferenceGaugeVector_def,
    map_sub, map_add, map_smul, map_neg, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul,
    hu₀, hv₀u₀, hu₀g, hv₀g, hαu₀, hHv₀]
  ring

end GeneralizedMeanCurvature

section ConnectionForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V]

omit [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
private lemma metric_compat_unit_self_tl {cov : CovariantDerivative I F V}
    {B : ∀ x : M, V x →ₗ[ℝ] V x →ₗ[ℝ] ℝ}
    (hB_symm : ∀ x u w, B x u w = B x w u)
    (hcov_metric : ∀ (σ τ : ∀ x : M, V x) (x : M), MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      ∀ Y : TangentSpace I x,
        mvfderiv I (fun y ↦ B y (σ y) (τ y)) x Y =
          B x (cov σ x Y) (τ x) + B x (σ x) (cov τ x Y))
    {σ : ∀ x : M, V x} (hσ : MDiff (T% σ)) {c : ℝ} (hc : ∀ y, B y (σ y) (σ y) = c)
    (x : M) (Y : TangentSpace I x) :
    B x (cov σ x Y) (σ x) = 0 := by
  have hd := hcov_metric σ σ x (hσ x) (hσ x) Y
  have hconst : (fun y ↦ B y (σ y) (σ y)) = fun _ ↦ c := funext hc
  rw [hconst, mvfderiv_const, zero_apply, hB_symm x (σ x) (cov σ x Y)] at hd
  linarith

omit [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
private lemma metric_compat_ortho_tl {cov : CovariantDerivative I F V}
    {B : ∀ x : M, V x →ₗ[ℝ] V x →ₗ[ℝ] ℝ}
    (hB_symm : ∀ x u w, B x u w = B x w u)
    (hcov_metric : ∀ (σ τ : ∀ x : M, V x) (x : M), MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      ∀ Y : TangentSpace I x,
        mvfderiv I (fun y ↦ B y (σ y) (τ y)) x Y =
          B x (cov σ x Y) (τ x) + B x (σ x) (cov τ x Y))
    {σ τ : ∀ x : M, V x} (hσ : MDiff (T% σ)) (hτ : MDiff (T% τ))
    (hortho : ∀ y, B y (σ y) (τ y) = 0) (x : M) (Y : TangentSpace I x) :
    B x (cov τ x Y) (σ x) = -B x (cov σ x Y) (τ x) := by
  have hd := hcov_metric σ τ x (hσ x) (hτ x) Y
  have hconst : (fun y ↦ B y (σ y) (τ y)) = fun _ ↦ (0 : ℝ) := funext hortho
  rw [hconst, mvfderiv_const, zero_apply, hB_symm x (σ x) (cov τ x Y)] at hd
  linarith

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- **Connection 1-form transformation under a hyperbolic normal boost.** If `{e_J, e_H}` is a
differentiable Lorentzian normal frame (`B(e_J, e_J) = 1`, `B(e_H, e_H) = -1`, `B(e_J, e_H) = 0`)
for a metric-compatible connection `cov`, and `v = cosh θ · e_J - sinh θ · e_H`,
`u = -sinh θ · e_J + cosh θ · e_H`, then `α_v(Y) = α_J(Y) + ⟪∇θ, Y⟫`. -/
theorem normalConnectionOneForm_timelikeCanonicalV [VectorBundle ℝ F V]
    (cov : CovariantDerivative I F V)
    (B : ∀ x : M, V x →ₗ[ℝ] V x →ₗ[ℝ] ℝ)
    (hB_symm : ∀ x u w, B x u w = B x w u)
    (hB_cont : ∀ x u, Continuous (fun w ↦ B x u w))
    (hcov_metric : ∀ (σ τ : ∀ x : M, V x) (x : M), MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      ∀ Y : TangentSpace I x,
        mvfderiv I (fun y ↦ B y (σ y) (τ y)) x Y =
          B x (cov σ x Y) (τ x) + B x (σ x) (cov τ x Y))
    {eJ eH : ∀ x : M, V x} (heJ : MDiff (T% eJ)) (heH : MDiff (T% eH))
    (hJ : ∀ x, B x (eJ x) (eJ x) = 1) (hH : ∀ x, B x (eH x) (eH x) = -1)
    (hJH : ∀ x, B x (eJ x) (eH x) = 0)
    {θ : M → ℝ} (hθ : MDiff θ) (x : M) (Y : TangentSpace I x) :
    normalConnectionOneForm I cov B hB_symm hB_cont
        (fun y ↦ timelikeCanonicalV (eJ y) (eH y) (θ y))
        (fun y ↦ timelikeCanonicalU (eJ y) (eH y) (θ y)) x Y =
      normalConnectionOneForm I cov B hB_symm hB_cont eJ eH x Y +
        inner ℝ (TauCeti.Manifold.mgradient I θ x) Y := by
  have hcosh_md : MDiff (fun y ↦ Real.cosh (θ y)) :=
    ((Real.contDiff_cosh (n := 1)).contMDiff.mdifferentiable one_ne_zero).comp hθ
  have hsinh_md : MDiff (fun y ↦ Real.sinh (θ y)) :=
    ((Real.contDiff_sinh (n := 1)).contMDiff.mdifferentiable one_ne_zero).comp hθ
  have h1_md : MDiff (T% ((fun y ↦ Real.cosh (θ y)) • eJ)) :=
    mdifferentiable_smul_section hcosh_md heJ
  have h2_md : MDiff (T% ((fun y ↦ Real.sinh (θ y)) • eH)) :=
    mdifferentiable_smul_section hsinh_md heH
  have hv_eq : (fun y ↦ timelikeCanonicalV (eJ y) (eH y) (θ y)) =
      (fun y ↦ Real.cosh (θ y)) • eJ - (fun y ↦ Real.sinh (θ y)) • eH := rfl
  have hcov_v : cov (fun y ↦ timelikeCanonicalV (eJ y) (eH y) (θ y)) x Y =
      (Real.cosh (θ x) • cov eJ x Y + d% (fun y ↦ Real.cosh (θ y)) x Y • eJ x) -
        (Real.sinh (θ x) • cov eH x Y + d% (fun y ↦ Real.sinh (θ y)) x Y • eH x) := by
    rw [hv_eq, cov.isCovariantDerivativeOnUniv.sub (h1_md x) (h2_md x)]
    simp only [sub_apply,
      cov.covariantDerivative_smul_section_apply (hcosh_md x) (heJ x) Y,
      cov.covariantDerivative_smul_section_apply (hsinh_md x) (heH x) Y]
  have hd_cosh : d% (fun y ↦ Real.cosh (θ y)) x Y = Real.sinh (θ x) * mvfderiv I θ x Y := by
    change mvfderiv I (Real.cosh ∘ θ) x Y = _
    rw [TauCeti.mvfderiv_scalar_comp (hθ x) (Real.hasDerivAt_cosh (θ x)).differentiableAt,
      (Real.hasDerivAt_cosh (θ x)).deriv, smul_apply, smul_eq_mul]
  have hd_sinh : d% (fun y ↦ Real.sinh (θ y)) x Y = Real.cosh (θ x) * mvfderiv I θ x Y := by
    change mvfderiv I (Real.sinh ∘ θ) x Y = _
    rw [TauCeti.mvfderiv_scalar_comp (hθ x) (Real.hasDerivAt_sinh (θ x)).differentiableAt,
      (Real.hasDerivAt_sinh (θ x)).deriv, smul_apply, smul_eq_mul]
  have heJ_self : B x (cov eJ x Y) (eJ x) = 0 :=
    metric_compat_unit_self_tl hB_symm hcov_metric heJ hJ x Y
  have heH_self : B x (cov eH x Y) (eH x) = 0 :=
    metric_compat_unit_self_tl hB_symm hcov_metric heH hH x Y
  have heH_eJ : B x (cov eH x Y) (eJ x) = -B x (cov eJ x Y) (eH x) :=
    metric_compat_ortho_tl hB_symm hcov_metric heJ heH hJH x Y
  have hHJ : B x (eH x) (eJ x) = 0 := (hB_symm x (eH x) (eJ x)).trans (hJH x)
  have hch := Real.cosh_sq_sub_sinh_sq (θ x)
  rw [normalConnectionOneForm_apply, hcov_v, hd_cosh, hd_sinh,
    timelikeCanonicalU_def, TauCeti.Manifold.inner_mgradient]
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul,
    hJ x, hH x, hJH x, hHJ, heJ_self, heH_self, heH_eJ]
  calc _ = (Real.cosh (θ x) ^ 2 - Real.sinh (θ x) ^ 2) *
          (B x (cov eJ x Y) (eH x) + mvfderiv I θ x Y) := by ring
    _ = B x (cov eJ x Y) (eH x) + mvfderiv I θ x Y := by rw [hch, one_mul]

end ConnectionForm

section IntegratedConnectionForm

/-- **Integrated connection-form transformation on a closed Riemannian manifold.** Integrating by
parts via `TauCeti.Manifold.integral_mul_divergence`, the physical integrand
`-√(1 - |N|²) B(u, H) + α_v(N)` integrates to
`-√(1 - |N|²) cosh θ · |H| - θ (∇ · N) + α_J(N)`. -/
theorem integral_neg_sqrt_inner_u_H_add_normalConnectionOneForm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless] [CompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    (cov : CovariantDerivative I F V)
    (B : ∀ x : M, V x →ₗ[ℝ] V x →ₗ[ℝ] ℝ)
    (hB_symm : ∀ x u w, B x u w = B x w u)
    (hB_cont : ∀ x u, Continuous (fun w ↦ B x u w))
    (hcov_metric : ∀ (σ τ : ∀ x : M, V x) (x : M), MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      ∀ Y : TangentSpace I x,
        mvfderiv I (fun y ↦ B y (σ y) (τ y)) x Y =
          B x (cov σ x Y) (τ x) + B x (σ x) (cov τ x Y))
    {eJ eH : ∀ x : M, V x} (heJ : MDiff (T% eJ)) (heH : MDiff (T% eH))
    (hJ : ∀ x, B x (eJ x) (eJ x) = 1) (hH : ∀ x, B x (eH x) (eH x) = -1)
    (hJH : ∀ x, B x (eJ x) (eH x) = 0)
    {absH θ : M → ℝ} (habsH : Continuous absH) (hθ : ContMDiff I 𝓘(ℝ) 1 θ)
    {vecN : ∀ x : M, TangentSpace I x} (hvecN : ContMDiff I I.tangent 1 (T% vecN))
    (hαJ_cont : Continuous (fun x ↦
      normalConnectionOneForm I cov B hB_symm hB_cont eJ eH x (vecN x))) :
    ∫ x, (-Real.sqrt (1 - ‖vecN x‖ ^ 2) *
          B x (timelikeCanonicalU (eJ x) (eH x) (θ x)) (-absH x • eH x) +
        normalConnectionOneForm I cov B hB_symm hB_cont
          (fun y ↦ timelikeCanonicalV (eJ y) (eH y) (θ y))
          (fun y ↦ timelikeCanonicalU (eJ y) (eH y) (θ y)) x (vecN x))
      ∂TauCeti.riemannianVolume I M =
    ∫ x, (-Real.sqrt (1 - ‖vecN x‖ ^ 2) * Real.cosh (θ x) * absH x -
        θ x * TauCeti.Manifold.divergence I vecN x +
        normalConnectionOneForm I cov B hB_symm hB_cont eJ eH x (vecN x))
      ∂TauCeti.riemannianVolume I M := by
  let _ : IsManifold I (1 + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  let μ := TauCeti.riemannianVolume I M
  have hθ_md : MDiff θ := hθ.mdifferentiable one_ne_zero
  have hvecN_cont : Continuous (fun x ↦ (⟨x, vecN x⟩ : TangentBundle I M)) := hvecN.continuous
  have hnorm_cont : Continuous (fun x ↦ ‖vecN x‖ ^ 2) :=
    (Continuous.norm_bundle (B := M) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id)
      hvecN_cont).pow 2
  have hterm1_cont : Continuous (fun x ↦
      -Real.sqrt (1 - ‖vecN x‖ ^ 2) * Real.cosh (θ x) * absH x) :=
    (((continuous_const.sub hnorm_cont).sqrt.neg).mul (Real.continuous_cosh.comp hθ.continuous)).mul
      habsH
  have hdiv_cont : Continuous (fun x ↦ θ x * TauCeti.Manifold.divergence I vecN x) :=
    hθ.continuous.mul (TauCeti.Manifold.contMDiff_divergence (I := I) (n := 0) (m := 2) (k := 1)
      (by norm_num) (by norm_num) (hvecN.of_le (by norm_num))).continuous
  have hibp := TauCeti.Manifold.integral_mul_divergence (I := I) hθ
    (HasCompactSupport.of_compactSpace θ) hvecN
  have hpt : (fun x ↦ -Real.sqrt (1 - ‖vecN x‖ ^ 2) *
        B x (timelikeCanonicalU (eJ x) (eH x) (θ x)) (-absH x • eH x) +
      normalConnectionOneForm I cov B hB_symm hB_cont
        (fun y ↦ timelikeCanonicalV (eJ y) (eH y) (θ y))
        (fun y ↦ timelikeCanonicalU (eJ y) (eH y) (θ y)) x (vecN x)) =
      fun x ↦ (-Real.sqrt (1 - ‖vecN x‖ ^ 2) * Real.cosh (θ x) * absH x +
        normalConnectionOneForm I cov B hB_symm hB_cont eJ eH x (vecN x)) +
        mvfderiv I θ x (vecN x) := by
    funext x
    have huH : B x (timelikeCanonicalU (eJ x) (eH x) (θ x)) (-absH x • eH x) =
        absH x * Real.cosh (θ x) :=
      timelikeCanonicalU_inner_meanCurvature (B x) (hH x) (hJH x) (θ x) (absH x)
    rw [huH, normalConnectionOneForm_timelikeCanonicalV cov B hB_symm hB_cont hcov_metric
      heJ heH hJ hH hJH hθ_md x (vecN x), TauCeti.Manifold.inner_mgradient (vecN x)]
    ring
  have hrhs_eq : (fun x ↦ -Real.sqrt (1 - ‖vecN x‖ ^ 2) * Real.cosh (θ x) * absH x -
        θ x * TauCeti.Manifold.divergence I vecN x +
        normalConnectionOneForm I cov B hB_symm hB_cont eJ eH x (vecN x)) =
      fun x ↦ (-Real.sqrt (1 - ‖vecN x‖ ^ 2) * Real.cosh (θ x) * absH x +
        normalConnectionOneForm I cov B hB_symm hB_cont eJ eH x (vecN x)) -
        θ x * TauCeti.Manifold.divergence I vecN x := by
    funext x; ring
  have hint1 : Integrable (fun x ↦
      -Real.sqrt (1 - ‖vecN x‖ ^ 2) * Real.cosh (θ x) * absH x +
        normalConnectionOneForm I cov B hB_symm hB_cont eJ eH x (vecN x)) μ :=
    (hterm1_cont.add hαJ_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_div : Integrable (fun x ↦ θ x * TauCeti.Manifold.divergence I vecN x) μ :=
    hdiv_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmvf_cont : Continuous (fun x ↦ mvfderiv I θ x (vecN x)) := by
    let _ : IsManifold I ((0 : ℕ∞ω) + 1) M := IsManifold.of_le (n := 2) (by decide)
    let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := 1) (by decide)
    have hgrad_cont : Continuous (fun x ↦
        (⟨x, TauCeti.Manifold.mgradient I θ x⟩ : TangentBundle I M)) :=
      (TauCeti.Manifold.contMDiff_mgradient (n := 0) (hθ.of_le (by norm_num))).continuous
    simpa only [← TauCeti.Manifold.inner_mgradient] using
      Continuous.inner_bundle (B := M) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id)
        hgrad_cont hvecN_cont
  have hint_mvf : Integrable (fun x ↦ mvfderiv I θ x (vecN x)) μ :=
    hmvf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hpt, hrhs_eq, integral_add hint1 hint_mvf, integral_sub hint1 hint_div, hibp, sub_neg_eq_add]

end IntegratedConnectionForm

section HamiltonianExtremization

/-- The pointwise timelike Hamiltonian integrand
`θ ↦ -√(1 - |N|²) cosh θ |H| - θ (∇ · N)` as a function of the hyperbolic boost angle `θ`. -/
def timelikeHamiltonianIntegrand (absH gradNormSq divN θ : ℝ) : ℝ :=
  -Real.sqrt (1 - gradNormSq) * Real.cosh θ * absH - θ * divN

/-- Definitional unfolding of `timelikeHamiltonianIntegrand`. -/
theorem timelikeHamiltonianIntegrand_def (absH gradNormSq divN θ : ℝ) :
    timelikeHamiltonianIntegrand absH gradNormSq divN θ =
      -Real.sqrt (1 - gradNormSq) * Real.cosh θ * absH - θ * divN :=
  rfl

/-- First derivative of `timelikeHamiltonianIntegrand` with respect to `θ`. -/
theorem hasDerivAt_timelikeHamiltonianIntegrand (absH gradNormSq divN θ : ℝ) :
    HasDerivAt (timelikeHamiltonianIntegrand absH gradNormSq divN)
      (-Real.sqrt (1 - gradNormSq) * Real.sinh θ * absH - divN) θ := by
  have h1 : HasDerivAt (fun t ↦ -Real.sqrt (1 - gradNormSq) * Real.cosh t * absH)
      (-Real.sqrt (1 - gradNormSq) * Real.sinh θ * absH) θ := by
    simpa [mul_assoc] using
      ((Real.hasDerivAt_cosh θ).const_mul (-Real.sqrt (1 - gradNormSq))).mul_const absH
  have h2 : HasDerivAt (fun t ↦ t * divN) divN θ := by
    simpa using (hasDerivAt_id θ).mul_const divN
  exact h1.sub h2

/-- Second derivative of `timelikeHamiltonianIntegrand` with respect to `θ`. -/
theorem hasDerivAt_deriv_timelikeHamiltonianIntegrand (absH gradNormSq divN θ : ℝ) :
    HasDerivAt (fun t ↦ -Real.sqrt (1 - gradNormSq) * Real.sinh t * absH - divN)
      (-Real.sqrt (1 - gradNormSq) * Real.cosh θ * absH) θ := by
  have h1 : HasDerivAt (fun t ↦ -Real.sqrt (1 - gradNormSq) * Real.sinh t * absH)
      (-Real.sqrt (1 - gradNormSq) * Real.cosh θ * absH) θ := by
    simpa [mul_assoc] using
      ((Real.hasDerivAt_sinh θ).const_mul (-Real.sqrt (1 - gradNormSq))).mul_const absH
  exact h1.sub_const divN

/-- The second derivative of `timelikeHamiltonianIntegrand` is strictly negative when `0 < absH`
and `gradNormSq < 1`. -/
theorem second_deriv_timelikeHamiltonianIntegrand_neg {absH gradNormSq : ℝ}
    (habsH : 0 < absH) (hgrad : gradNormSq < 1) (θ : ℝ) :
    -Real.sqrt (1 - gradNormSq) * Real.cosh θ * absH < 0 := by
  have hsqrt : 0 < Real.sqrt (1 - gradNormSq) := Real.sqrt_pos.mpr (sub_pos.mpr hgrad)
  have hcosh : 0 < Real.cosh θ := Real.cosh_pos θ
  nlinarith [mul_pos (mul_pos hsqrt hcosh) habsH]

/-- **Strict concavity of the timelike Hamiltonian integrand.** For `0 < absH` and
`gradNormSq < 1`, `θ ↦ -√(1 - |N|²) cosh θ |H| - θ (∇ · N)` is strictly concave on `ℝ`. -/
theorem strictConcaveOn_timelikeHamiltonianIntegrand {absH gradNormSq : ℝ}
    (habsH : 0 < absH) (hgrad : gradNormSq < 1) (divN : ℝ) :
    StrictConcaveOn ℝ Set.univ (timelikeHamiltonianIntegrand absH gradNormSq divN) := by
  have hcont : Continuous (timelikeHamiltonianIntegrand absH gradNormSq divN) :=
    ((continuous_const.mul Real.continuous_cosh).mul continuous_const).sub
      (continuous_id.mul continuous_const)
  have hd1 : deriv (timelikeHamiltonianIntegrand absH gradNormSq divN) =
      fun t ↦ -Real.sqrt (1 - gradNormSq) * Real.sinh t * absH - divN :=
    funext fun t ↦ (hasDerivAt_timelikeHamiltonianIntegrand absH gradNormSq divN t).deriv
  have hanti : StrictAnti (deriv (timelikeHamiltonianIntegrand absH gradNormSq divN)) := by
    rw [hd1]
    refine strictAnti_of_deriv_neg fun t ↦ ?_
    rw [(hasDerivAt_deriv_timelikeHamiltonianIntegrand absH gradNormSq divN t).deriv]
    exact second_deriv_timelikeHamiltonianIntegrand_neg habsH hgrad t
  exact StrictAnti.strictConcaveOn_univ_of_deriv hcont hanti

/-- **Unique global maximizer of the timelike Hamiltonian integrand.** For `0 < absH` and
`gradNormSq < 1`, `timelikeHamiltonianIntegrand absH gradNormSq divN` attains its strict global
maximum on `ℝ` at `θ* = arsinh(-divN / (absH * √(1 - gradNormSq)))`. -/
theorem timelikeHamiltonianIntegrand_lt_maximizer {absH gradNormSq divN θ : ℝ}
    (habsH : 0 < absH) (hgrad : gradNormSq < 1)
    (hθ : θ ≠ Real.arsinh (-divN / (absH * Real.sqrt (1 - gradNormSq)))) :
    timelikeHamiltonianIntegrand absH gradNormSq divN θ <
      timelikeHamiltonianIntegrand absH gradNormSq divN
        (Real.arsinh (-divN / (absH * Real.sqrt (1 - gradNormSq)))) := by
  let f := timelikeHamiltonianIntegrand absH gradNormSq divN
  let θMax := Real.arsinh (-divN / (absH * Real.sqrt (1 - gradNormSq)))
  have hsqrt : 0 < Real.sqrt (1 - gradNormSq) := Real.sqrt_pos.mpr (sub_pos.mpr hgrad)
  have hc : 0 < absH * Real.sqrt (1 - gradNormSq) := mul_pos habsH hsqrt
  have hsinh_max : Real.sinh θMax = -divN / (absH * Real.sqrt (1 - gradNormSq)) :=
    Real.sinh_arsinh _
  have hd : ∀ t, deriv f t = -Real.sqrt (1 - gradNormSq) * Real.sinh t * absH - divN :=
    fun t ↦ (hasDerivAt_timelikeHamiltonianIntegrand absH gradNormSq divN t).deriv
  have hd_eq : ∀ t, deriv f t =
      (absH * Real.sqrt (1 - gradNormSq)) * (Real.sinh θMax - Real.sinh t) := by
    intro t
    rw [hd t, hsinh_max]
    have hne : absH * Real.sqrt (1 - gradNormSq) ≠ 0 := hc.ne'
    field_simp [hne]
    ring
  have hcont : ContinuousOn f (Set.Iic θMax) :=
    (((continuous_const.mul Real.continuous_cosh).mul continuous_const).sub
      (continuous_id.mul continuous_const)).continuousOn
  have hcont2 : ContinuousOn f (Set.Ici θMax) :=
    (((continuous_const.mul Real.continuous_cosh).mul continuous_const).sub
      (continuous_id.mul continuous_const)).continuousOn
  rcases lt_or_gt_of_ne hθ with hlt | hgt
  · have hmono : StrictMonoOn f (Set.Iic θMax) := by
      refine strictMonoOn_of_deriv_pos (convex_Iic θMax) hcont fun t ht ↦ ?_
      rw [interior_Iic, Set.mem_Iio] at ht
      rw [hd_eq t]
      exact mul_pos hc (sub_pos.mpr (Real.sinh_strictMono ht))
    exact hmono (Set.mem_Iic.mpr hlt.le) (Set.mem_Iic.mpr le_rfl) hlt
  · have hanti : StrictAntiOn f (Set.Ici θMax) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici θMax) hcont2 fun t ht ↦ ?_
      rw [interior_Ici, Set.mem_Ioi] at ht
      rw [hd_eq t]
      exact mul_neg_of_pos_of_neg hc (sub_neg.mpr (Real.sinh_strictMono ht))
    exact hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hgt.le) hgt

/-- Weak global upper bound at the Hamiltonian maximizer. -/
theorem timelikeHamiltonianIntegrand_le_maximizer {absH gradNormSq : ℝ}
    (habsH : 0 < absH) (hgrad : gradNormSq < 1) (divN θ : ℝ) :
    timelikeHamiltonianIntegrand absH gradNormSq divN θ ≤
      timelikeHamiltonianIntegrand absH gradNormSq divN
        (Real.arsinh (-divN / (absH * Real.sqrt (1 - gradNormSq)))) := by
  by_cases hθ : θ = Real.arsinh (-divN / (absH * Real.sqrt (1 - gradNormSq)))
  · rw [hθ]
  · exact (timelikeHamiltonianIntegrand_lt_maximizer habsH hgrad hθ).le

/-- Uniqueness characterization of the Hamiltonian maximizer. -/
theorem timelikeHamiltonianIntegrand_eq_maximizer_iff {absH gradNormSq : ℝ}
    (habsH : 0 < absH) (hgrad : gradNormSq < 1) (divN θ : ℝ) :
    timelikeHamiltonianIntegrand absH gradNormSq divN θ =
        timelikeHamiltonianIntegrand absH gradNormSq divN
          (Real.arsinh (-divN / (absH * Real.sqrt (1 - gradNormSq)))) ↔
      θ = Real.arsinh (-divN / (absH * Real.sqrt (1 - gradNormSq))) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  by_contra hne
  exact (timelikeHamiltonianIntegrand_lt_maximizer habsH hgrad hne).ne h

section ManifoldSpecialization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The divergence of `-∇τ` is `-Δτ`. -/
theorem divergence_neg_mgradient (τ : M → ℝ) (hτ : ContMDiff I 𝓘(ℝ) 2 τ) (x : M) :
    TauCeti.Manifold.divergence I (fun y ↦ -TauCeti.Manifold.mgradient I τ y) x =
      -TauCeti.Manifold.laplaceBeltrami I τ x := by
  have heq : (fun y ↦ -TauCeti.Manifold.mgradient I τ y) =
      (-1 : ℝ) • TauCeti.Manifold.mgradient I τ := by
    funext y
    simp
  rw [heq, TauCeti.Manifold.divergence_smul I (-1 : ℝ) (TauCeti.Manifold.mgradient I τ) x
    (TauCeti.Manifold.mdifferentiable_mgradient (I := I) hτ x),
    ← TauCeti.Manifold.laplaceBeltrami_def]
  ring

/-- When `N = -∇τ`, the Hamiltonian maximizer angle
`arsinh(-div N / (|H| √(1 - |N|²)))` equals `timelikeGaugeAngle |H| |∇τ|² (Δτ)`. -/
theorem maximizer_angle_neg_mgradient_eq_timelikeGaugeAngle
    (absH τ : M → ℝ) (hτ : ContMDiff I 𝓘(ℝ) 2 τ) (x : M) :
    Real.arsinh (-TauCeti.Manifold.divergence I (fun y ↦ -TauCeti.Manifold.mgradient I τ y) x /
        (absH x * Real.sqrt (1 - ‖-TauCeti.Manifold.mgradient I τ x‖ ^ 2))) =
      timelikeGaugeAngle (absH x) (‖TauCeti.Manifold.mgradient I τ x‖ ^ 2)
        (TauCeti.Manifold.laplaceBeltrami I τ x) := by
  rw [divergence_neg_mgradient τ hτ x, neg_neg, norm_neg, timelikeGaugeAngle_def]

end ManifoldSpecialization

end HamiltonianExtremization

end Papers.arxiv_2407_00593
end
