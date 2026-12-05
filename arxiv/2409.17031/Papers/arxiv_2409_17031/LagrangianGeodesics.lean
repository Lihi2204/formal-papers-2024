module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Fathi, J. R. Villanueva, Thiago R.
   P. Caramês, Alejandro Morales-Díaz, "Null geodesics around a black hole with weakly coupled
   global monopole charge", arXiv:2409.17031 (v1), https://arxiv.org/abs/2409.17031v1, DOI:
   https://doi.org/10.1016/j.aop.2024.169863. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17031.Defs
public import PaperLib.Geometry.Lorentzian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.GeodesicFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Lorentzian Spacetime Metric and Lagrangian Geodesics

Canonical `(3, 1)` Lorentzian metric carrier, future-directed time orientation, lightlike vector
characterization, kinetic Lagrangian formalism (`TauCeti.kineticLagrangian`), Euler–Lagrange
geodesic equivalence (`TauCeti.eulerLagrange_kineticLagrangian_iff`), conservation laws for
energy and angular momentum (`TauCeti.energy_eq_of_eulerLagrange`), equatorial plane invariance,
and equatorial radial/angular geodesic ODE reductions for the static spherically symmetric black
hole with weakly coupled global monopole charge.

## Main declarations

- `exteriorChartDomain`: coordinate chart domain `{x | r₀ < x 1 ∧ 0 < x 2 ∧ x 2 < Real.pi}`.
- `MonopoleBHParams.monopoleMetricBilin`, `MonopoleBHParams.monopoleLorentzMetric`: coordinate
  bilinear form and smooth nondegenerate Lorentzian metric on `exteriorChartDomain r₀`.
- `isLorentzianMetric_monopoleLorentzMetric`, `monopoleTimeOrientation`,
  `isLightlikeVector_monopole_iff`: Lorentzian signature `(3, 1)`, global time orientation `∂_t`,
  and null tangent vector characterization.
- `kineticLagrangian_monopoleMetricBilin_apply`, `conjMomentumT`, `conjMomentumPhi`: kinetic
  Lagrangian and generalized conjugate momenta `Π_t`, `Π_φ`.
- `IsGeodesicCurve`, `isGeodesicCurve_iff_christoffel`, `conjMomentumT_const_of_geodesic`,
  `conjMomentumPhi_const_of_geodesic`, `kineticLagrangian_const_of_geodesic`,
  `equatorial_theta_eulerLagrange_satisfied`: Euler–Lagrange geodesic curves and conserved
  quantities.
- `radial_affine_ode_sq`, `radial_coordTime_ode_sq`, `radial_angular_ode_sq`,
  `null_radial_angular_ode_sq_poly`: equatorial geodesic ODE reductions.
- `typicalMonopoleParams_signature_eq`, `typicalMonopoleParams_exists_lightlike_at`:
  non-degenerate instantiation check on `typicalMonopoleParams`.

## Source correspondence

Formalized from `arXiv:2409.17031v1` (`Article_main.tex`, `sec:overview` Eq. (255),
`sec:dynamics` Eqs. (346)–(375), and `subsec:angular` Eq. (444)).

## Formalization Notes

None (see `Defs.lean` for the corrected cubic coefficient in `orbitalPolyFour`).
-/

public section

namespace Papers.arxiv_2409_17031

open Bundle Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

/-! ### 1. Canonical Lorentzian Metric Carrier -/

/-- Exterior coordinate chart domain `{x | r₀ < x 1 ∧ 0 < x 2 ∧ x 2 < Real.pi}` in `(t, r, θ, φ)`
coordinates `(x 0, x 1, x 2, x 3)`. -/
def exteriorChartDomain (r₀ : ℝ) : TopologicalSpace.Opens (Fin 4 → ℝ) where
  carrier := {x | r₀ < x 1 ∧ 0 < x 2 ∧ x 2 < Real.pi}
  is_open' :=
    (isOpen_Ioi.preimage (continuous_apply 1)).inter
      ((isOpen_Ioi.preimage (continuous_apply 2)).inter
        (isOpen_Iio.preimage (continuous_apply 2)))

theorem exteriorChartDomain_def (r₀ : ℝ) :
    (exteriorChartDomain r₀ : Set (Fin 4 → ℝ)) =
      {x | r₀ < x 1 ∧ 0 < x 2 ∧ x 2 < Real.pi} := by rfl

@[simp]
theorem mem_exteriorChartDomain_iff (r₀ : ℝ) (x : Fin 4 → ℝ) :
    x ∈ exteriorChartDomain r₀ ↔ r₀ < x 1 ∧ 0 < x 2 ∧ x 2 < Real.pi := by rfl

namespace MonopoleBHParams

/-- Coordinate bilinear form `ds² = -B(r) dt² + A(r) dr² + r² dθ² + r² sin²θ dφ²` at a point
`x = (t, r, θ, φ) : Fin 4 → ℝ`. -/
def monopoleMetricBilin (p : MonopoleBHParams) (x : Fin 4 → ℝ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
  let pr : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ := fun i ↦ ContinuousLinearMap.proj (R := ℝ) i
  (-p.lapseB (x 1)) • (pr 0).smulRight (pr 0) +
    p.metricA (x 1) • (pr 1).smulRight (pr 1) +
    (x 1 ^ 2) • (pr 2).smulRight (pr 2) +
    (x 1 ^ 2 * Real.sin (x 2) ^ 2) • (pr 3).smulRight (pr 3)

theorem monopoleMetricBilin_def (p : MonopoleBHParams) :
    p.monopoleMetricBilin = fun x ↦
      let pr : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ := fun i ↦ ContinuousLinearMap.proj (R := ℝ) i
      (-p.lapseB (x 1)) • (pr 0).smulRight (pr 0) +
        p.metricA (x 1) • (pr 1).smulRight (pr 1) +
        (x 1 ^ 2) • (pr 2).smulRight (pr 2) +
        (x 1 ^ 2 * Real.sin (x 2) ^ 2) • (pr 3).smulRight (pr 3) := by rfl

@[simp]
theorem monopoleMetricBilin_apply (p : MonopoleBHParams) (x v w : Fin 4 → ℝ) :
    p.monopoleMetricBilin x v w =
      -p.lapseB (x 1) * (v 0 * w 0) + p.metricA (x 1) * (v 1 * w 1) +
        x 1 ^ 2 * (v 2 * w 2) + x 1 ^ 2 * Real.sin (x 2) ^ 2 * (v 3 * w 3) := by
  simp only [monopoleMetricBilin_def, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

/-- Symmetry of `monopoleMetricBilin` at every point. -/
theorem monopoleMetricBilin_symm (p : MonopoleBHParams) (x : Fin 4 → ℝ) :
    (p.monopoleMetricBilin x).toBilinForm.IsSymm := by
  constructor
  intro v w
  simp only [ContinuousLinearMap.toBilinForm_apply, monopoleMetricBilin_apply]
  ring

private lemma metricA_pos_of_invMetricA_pos {p : MonopoleBHParams} {r : ℝ}
    (hA : 0 < p.invMetricA r) : 0 < p.metricA r := by
  rw [p.metricA_apply]
  exact inv_pos.mpr hA

/-- Nondegeneracy of `monopoleMetricBilin` on `exteriorChartDomain r₀` when `A(r)⁻¹ > 0` and
`B(r) > 0`. -/
theorem monopoleMetricBilin_nondegenerate (p : MonopoleBHParams) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {x : Fin 4 → ℝ} (hx : x ∈ exteriorChartDomain r₀)
    (hpos : 0 < p.invMetricA (x 1) ∧ 0 < p.lapseB (x 1)) :
    (p.monopoleMetricBilin x).toBilinForm.Nondegenerate := by
  have hr : 0 < x 1 := hr₀.trans hx.1
  have hsin : 0 < Real.sin (x 2) := Real.sin_pos_of_pos_of_lt_pi hx.2.1 hx.2.2
  have hA : p.metricA (x 1) ≠ 0 := (metricA_pos_of_invMetricA_pos hpos.1).ne'
  have hB : p.lapseB (x 1) ≠ 0 := hpos.2.ne'
  have hcoord : ∀ v : Fin 4 → ℝ, (∀ w, p.monopoleMetricBilin x v w = 0) → v = 0 := by
    intro v hv
    have hv0 : v 0 = 0 := by
      have h := hv (Pi.single 0 1)
      simp only [monopoleMetricBilin_apply, Pi.single_apply] at h
      have hmul : -p.lapseB (x 1) * v 0 = 0 := by simpa using h
      exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hB)
    have hv1 : v 1 = 0 := by
      have h := hv (Pi.single 1 1)
      simp only [monopoleMetricBilin_apply, Pi.single_apply] at h
      have hmul : p.metricA (x 1) * v 1 = 0 := by simpa using h
      exact (mul_eq_zero.mp hmul).resolve_left hA
    have hv2 : v 2 = 0 := by
      have h := hv (Pi.single 2 1)
      simp only [monopoleMetricBilin_apply, Pi.single_apply] at h
      have hmul : x 1 ^ 2 * v 2 = 0 := by simpa using h
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hr.ne')
    have hv3 : v 3 = 0 := by
      have h := hv (Pi.single 3 1)
      simp only [monopoleMetricBilin_apply, Pi.single_apply] at h
      have hmul : x 1 ^ 2 * Real.sin (x 2) ^ 2 * v 3 = 0 := by simpa using h
      exact (mul_eq_zero.mp hmul).resolve_left
        (mul_ne_zero (pow_ne_zero 2 hr.ne') (pow_ne_zero 2 hsin.ne'))
    ext i
    fin_cases i <;> assumption
  refine ⟨fun v hv ↦ hcoord v fun w ↦ hv w, fun v hv ↦ hcoord v fun w ↦ ?_⟩
  have hvw := hv w
  rw [ContinuousLinearMap.toBilinForm_apply] at hvw
  rw [← ContinuousLinearMap.toBilinForm_apply, (p.monopoleMetricBilin_symm x).eq,
    ContinuousLinearMap.toBilinForm_apply]
  exact hvw

private lemma contDiffAt_rationalCubic {c0 c1 c2 c3 r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : ℝ ↦ c0 - c1 / x + c2 / x ^ 2 - c3 / x ^ 3) r :=
  (((contDiffAt_const.sub (contDiffAt_const.div contDiffAt_id hr)).add
    (contDiffAt_const.div (contDiffAt_id.pow 2) (pow_ne_zero 2 hr))).sub
    (contDiffAt_const.div (contDiffAt_id.pow 3) (pow_ne_zero 3 hr)))

private lemma contDiffAt_invMetricA {p : MonopoleBHParams} {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ ∞ p.invMetricA r := by
  have hfn : p.invMetricA =
      fun x : ℝ ↦ p.delta - p.schwarzschildRadius / x + 14 * p.coupling * p.deficit / x ^ 2 -
        18 * p.coupling * p.deficit * p.mass / x ^ 3 := funext p.invMetricA_apply
  rw [hfn]
  exact contDiffAt_rationalCubic hr

private lemma contDiffAt_lapseB {p : MonopoleBHParams} {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ ∞ p.lapseB r := by
  have hfn : p.lapseB =
      fun x : ℝ ↦ p.delta - p.schwarzschildRadius / x + 20 * p.coupling * p.deficit / x ^ 2 -
        30 * p.coupling * p.deficit * p.mass / x ^ 3 := funext p.lapseB_apply
  rw [hfn]
  exact contDiffAt_rationalCubic hr

private lemma contDiffAt_metricA {p : MonopoleBHParams} {r : ℝ} (hr : r ≠ 0)
    (hA : p.invMetricA r ≠ 0) : ContDiffAt ℝ ∞ p.metricA r := by
  have hfn : p.metricA = fun x : ℝ ↦ (p.invMetricA x)⁻¹ := funext p.metricA_apply
  rw [hfn]
  exact (contDiffAt_invMetricA hr).inv hA

/-- Smoothness of `monopoleMetricBilin` at any point in `exteriorChartDomain r₀` where `A(r)⁻¹`
is nonzero. -/
theorem contDiffAt_monopoleMetricBilin (p : MonopoleBHParams) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {x : Fin 4 → ℝ} (hx : x ∈ exteriorChartDomain r₀) (hA : p.invMetricA (x 1) ≠ 0) :
    ContDiffAt ℝ ∞ p.monopoleMetricBilin x := by
  have hr : x 1 ≠ 0 := (hr₀.trans hx.1).ne'
  have hp1 : ContDiffAt ℝ ∞ (fun y : Fin 4 → ℝ ↦ y 1) x :=
    (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) (1 : Fin 4)).contDiffAt
  have hp2 : ContDiffAt ℝ ∞ (fun y : Fin 4 → ℝ ↦ y 2) x :=
    (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) (2 : Fin 4)).contDiffAt
  have hB_sm : ContDiffAt ℝ ∞ (fun y : Fin 4 → ℝ ↦ -p.lapseB (y 1)) x :=
    ((contDiffAt_lapseB hr).comp x hp1).neg
  have hA_sm : ContDiffAt ℝ ∞ (fun y : Fin 4 → ℝ ↦ p.metricA (y 1)) x :=
    (contDiffAt_metricA hr hA).comp x hp1
  have hr2_sm : ContDiffAt ℝ ∞ (fun y : Fin 4 → ℝ ↦ y 1 ^ 2) x := hp1.pow 2
  have hs2_sm : ContDiffAt ℝ ∞ (fun y : Fin 4 → ℝ ↦ y 1 ^ 2 * Real.sin (y 2) ^ 2) x :=
    hr2_sm.mul (((Real.contDiff_sin.contDiffAt).comp x hp2).pow 2)
  have hfn : p.monopoleMetricBilin = fun y ↦
      let pr : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ := fun i ↦ ContinuousLinearMap.proj (R := ℝ) i
      (-p.lapseB (y 1)) • (pr 0).smulRight (pr 0) +
        p.metricA (y 1) • (pr 1).smulRight (pr 1) +
        (y 1 ^ 2) • (pr 2).smulRight (pr 2) +
        (y 1 ^ 2 * Real.sin (y 2) ^ 2) • (pr 3).smulRight (pr 3) :=
    p.monopoleMetricBilin_def
  rw [hfn]
  exact (((hB_sm.smul contDiffAt_const).add (hA_sm.smul contDiffAt_const)).add
    (hr2_sm.smul contDiffAt_const)).add (hs2_sm.smul contDiffAt_const)

/-- Differentiability of `monopoleMetricBilin` at any point in `exteriorChartDomain r₀` where
`A(r)⁻¹` is nonzero. -/
theorem differentiableAt_monopoleMetricBilin (p : MonopoleBHParams) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {x : Fin 4 → ℝ} (hx : x ∈ exteriorChartDomain r₀) (hA : p.invMetricA (x 1) ≠ 0) :
    DifferentiableAt ℝ p.monopoleMetricBilin x :=
  (p.contDiffAt_monopoleMetricBilin hr₀ hx hA).differentiableAt (by simp)

private def ambientMetricBilin (p : MonopoleBHParams) (x : Fin 4 → ℝ) :
    TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x →L[ℝ] ℝ :=
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
  e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
    (p.monopoleMetricBilin x)

private lemma ambientMetricBilin_apply (p : MonopoleBHParams) (x : Fin 4 → ℝ)
    (v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    ambientMetricBilin p x v w =
      p.monopoleMetricBilin x
        (NormedSpace.fromTangentSpace x v) (NormedSpace.fromTangentSpace x w) := rfl

/-- The canonical smooth nondegenerate Lorentzian metric on `exteriorChartDomain r₀` associated to
the static spherically symmetric global monopole black hole spacetime. -/
def monopoleLorentzMetric (p : MonopoleBHParams) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hpos : ∀ r, r₀ < r → 0 < p.invMetricA r ∧ 0 < p.lapseB r) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := exteriorChartDomain r₀) where
  toContMDiffSection :=
    { toFun := TauCeti.Manifold.restrictOpenTangentSpaceBilinear
        (I := 𝓘(ℝ, Fin 4 → ℝ)) (ambientMetricBilin p) (exteriorChartDomain r₀)
      contMDiff_toFun := fun x₀ ↦ by
        refine TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear ?_
        rw [contMDiffAt_section_iff]
        have hcd : ContMDiffAt 𝓘(ℝ, Fin 4 → ℝ)
            (𝓘(ℝ, (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ)) ∞
            p.monopoleMetricBilin (x₀ : Fin 4 → ℝ) :=
          contMDiffAt_iff_contDiffAt.mpr
            (p.contDiffAt_monopoleMetricBilin hr₀ x₀.2 (hpos (x₀.1 1) x₀.2.1).1.ne')
        refine hcd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
        refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
        change ((trivializationAt ((Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ)
          (fun y ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y →L[ℝ]
            TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y →L[ℝ] ℝ) (x₀ : Fin 4 → ℝ))
          ⟨x, ambientMetricBilin p x⟩).2 v w = p.monopoleMetricBilin x v w
        simp only [hom_trivializationAt_apply]
        rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
        simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
          LinearMap.id_apply]
        rw [ambientMetricBilin_apply]
        have hsymm (u : Fin 4 → ℝ) :
            NormedSpace.fromTangentSpace x ((trivializationAt (Fin 4 → ℝ)
              (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) (x₀ : Fin 4 → ℝ)).symm x u) = u := by
          have h := (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ))
            (x₀ : Fin 4 → ℝ)).symm_apply_apply_mk
            (by simp : x ∈ (trivializationAt (Fin 4 → ℝ)
              (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) (x₀ : Fin 4 → ℝ)).baseSet)
            ((NormedSpace.fromTangentSpace x).symm u)
          rw [trivializationAt_model_space_apply] at h
          have h' := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) x) h
          rw [ContinuousLinearEquiv.apply_symm_apply] at h'
          exact h'
        rw [hsymm v, hsymm w] }
  symm x := by
    have key :
        (TauCeti.Manifold.restrictOpenTangentSpaceBilinear (I := 𝓘(ℝ, Fin 4 → ℝ))
          (ambientMetricBilin p) (exteriorChartDomain r₀) x).toBilinForm.IsSymm := by
      constructor
      intro v w
      simp only [ContinuousLinearMap.toBilinForm_apply,
        TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply, ambientMetricBilin_apply]
      exact (p.monopoleMetricBilin_symm x.1).eq _ _
    exact key
  nondegenerate x := by
    have key :
        (TauCeti.Manifold.restrictOpenTangentSpaceBilinear (I := 𝓘(ℝ, Fin 4 → ℝ))
          (ambientMetricBilin p) (exteriorChartDomain r₀) x).toBilinForm.Nondegenerate := by
      have hnd := p.monopoleMetricBilin_nondegenerate hr₀ x.2 (hpos (x.1 1) x.2.1)
      let e := (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).trans
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1)
      convert hnd.congr e.symm.toLinearEquiv using 1
      ext v w
      simp only [ContinuousLinearMap.toBilinForm_apply,
        TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply, ambientMetricBilin_apply,
        LinearMap.BilinForm.congr_apply, ContinuousLinearEquiv.toLinearEquiv_symm,
        LinearEquiv.symm_symm, ContinuousLinearEquiv.coe_toLinearEquiv, e,
        ContinuousLinearEquiv.trans_apply]
    exact key

@[simp]
theorem monopoleLorentzMetric_apply (p : MonopoleBHParams) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hpos : ∀ r, r₀ < r → 0 < p.invMetricA r ∧ 0 < p.lapseB r)
    (x : exteriorChartDomain r₀) (v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    p.monopoleLorentzMetric r₀ hr₀ hpos x v w =
      -p.lapseB (x.1 1) *
          (NormedSpace.fromTangentSpace x.1
            (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x v) 0 *
          NormedSpace.fromTangentSpace x.1
            (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x w) 0) +
        p.metricA (x.1 1) *
          (NormedSpace.fromTangentSpace x.1
            (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x v) 1 *
          NormedSpace.fromTangentSpace x.1
            (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x w) 1) +
        x.1 1 ^ 2 *
          (NormedSpace.fromTangentSpace x.1
            (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x v) 2 *
          NormedSpace.fromTangentSpace x.1
            (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x w) 2) +
        x.1 1 ^ 2 * Real.sin (x.1 2) ^ 2 *
          (NormedSpace.fromTangentSpace x.1
            (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x v) 3 *
          NormedSpace.fromTangentSpace x.1
            (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x w) 3) := by
  change TauCeti.Manifold.restrictOpenTangentSpaceBilinear (I := 𝓘(ℝ, Fin 4 → ℝ))
    (ambientMetricBilin p) (exteriorChartDomain r₀) x v w = _
  rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply, ambientMetricBilin_apply,
    p.monopoleMetricBilin_apply]

end MonopoleBHParams

/-- The exterior metric `p.monopoleLorentzMetric r₀ hr₀ hpos` is a Lorentzian metric of signature
`(3, 1)` on `exteriorChartDomain r₀`. -/
theorem isLorentzianMetric_monopoleLorentzMetric (p : MonopoleBHParams) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hpos : ∀ r, r₀ < r → 0 < p.invMetricA r ∧ 0 < p.lapseB r) :
    TauCeti.Manifold.IsLorentzianMetric 3 (p.monopoleLorentzMetric r₀ hr₀ hpos) := by
  rw [TauCeti.Manifold.isLorentzianMetric_iff]
  intro x
  have hB : 0 < p.lapseB (x.1 1) := (hpos (x.1 1) x.2.1).2
  have hA : 0 < p.metricA (x.1 1) := by
    rw [p.metricA_apply]
    exact inv_pos.mpr (hpos (x.1 1) x.2.1).1
  have hr : 0 < x.1 1 := hr₀.trans x.2.1
  have hsin : 0 < Real.sin (x.1 2) := Real.sin_pos_of_pos_of_lt_pi x.2.2.1 x.2.2.2
  have hr2 : 0 < x.1 1 ^ 2 := sq_pos_of_pos hr
  have hs2 : 0 < x.1 1 ^ 2 * Real.sin (x.1 2) ^ 2 := mul_pos hr2 (sq_pos_of_pos hsin)
  let sB := Real.sqrt (p.lapseB (x.1 1))
  let sA := Real.sqrt (p.metricA (x.1 1))
  let sr := Real.sqrt (x.1 1 ^ 2)
  let ss := Real.sqrt (x.1 1 ^ 2 * Real.sin (x.1 2) ^ 2)
  have hsB : 0 < sB := Real.sqrt_pos.mpr hB
  have hsA : 0 < sA := Real.sqrt_pos.mpr hA
  have hsr : 0 < sr := Real.sqrt_pos.mpr hr2
  have hss : 0 < ss := Real.sqrt_pos.mpr hs2
  let coord : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x ≃L[ℝ] (Fin 4 → ℝ) :=
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).trans
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1)
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  let Q₀ : QuadraticForm ℝ (ℝ × ℝ × ℝ × ℝ) := Qsq.prod (Qsq.prod (Qsq.prod (-Qsq)))
  let lin : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x ≃ₗ[ℝ] ℝ × ℝ × ℝ × ℝ :=
    { toFun := fun v ↦
        (sA * coord v 1, sr * coord v 2, ss * coord v 3, sB * coord v 0)
      invFun := fun u ↦
        coord.symm ![u.2.2.2 / sB, u.1 / sA, u.2.1 / sr, u.2.2.1 / ss]
      map_add' := fun v w ↦ by
        ext <;> simp [map_add, mul_add]
      map_smul' := fun c v ↦ by
        ext <;> simp [map_smul, mul_left_comm]
      left_inv := fun v ↦ by
        apply coord.injective
        rw [coord.apply_symm_apply]
        ext i
        fin_cases i <;> simp [hsB.ne', hsA.ne', hsr.ne', hss.ne']
      right_inv := fun u ↦ by
        rcases u with ⟨u1, u2, u3, u0⟩
        simp only [coord.apply_symm_apply]
        refine Prod.ext (mul_div_cancel₀ _ hsA.ne') (Prod.ext (mul_div_cancel₀ _ hsr.ne')
          (Prod.ext (mul_div_cancel₀ _ hss.ne') (mul_div_cancel₀ _ hsB.ne'))) }
  let e : ((p.monopoleLorentzMetric r₀ hr₀ hpos x).toBilinForm.toQuadraticMap).IsometryEquiv
      Q₀ :=
    { toLinearEquiv := lin
      map_app' := fun v ↦ by
        change (sA * coord v 1) * (sA * coord v 1) +
            ((sr * coord v 2) * (sr * coord v 2) +
              ((ss * coord v 3) * (ss * coord v 3) +
                -((sB * coord v 0) * (sB * coord v 0)))) =
          p.monopoleLorentzMetric r₀ hr₀ hpos x v v
        rw [MonopoleBHParams.monopoleLorentzMetric_apply]
        have hc (i : Fin 4) :
            NormedSpace.fromTangentSpace x.1
              (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x v) i =
              coord v i := rfl
        rw [hc 0, hc 1, hc 2, hc 3]
        have hsqB : sB * sB = p.lapseB (x.1 1) := Real.mul_self_sqrt hB.le
        have hsqA : sA * sA = p.metricA (x.1 1) := Real.mul_self_sqrt hA.le
        have hsqr : sr * sr = x.1 1 ^ 2 := Real.mul_self_sqrt hr2.le
        have hsqs : ss * ss = x.1 1 ^ 2 * Real.sin (x.1 2) ^ 2 := Real.mul_self_sqrt hs2.le
        calc
          (sA * coord v 1) * (sA * coord v 1) + ((sr * coord v 2) * (sr * coord v 2) +
              ((ss * coord v 3) * (ss * coord v 3) + -((sB * coord v 0) * (sB * coord v 0))))
            = -(sB * sB) * (coord v 0 * coord v 0) + (sA * sA) * (coord v 1 * coord v 1) +
                (sr * sr) * (coord v 2 * coord v 2) + (ss * ss) * (coord v 3 * coord v 3) := by
                ring
          _ = _ := by rw [hsqB, hsqA, hsqr, hsqs] }
  have hpd : Qsq.PosDef := fun r hr0 ↦ by change (0 : ℝ) < r * r; exact mul_self_pos.mpr hr0
  have hneg1 : sigNeg Qsq = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd).1
  have hpos1 : sigPos Qsq = 1 := by
    have hnd : Qsq.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd).2
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq hnd
    rw [hneg1, Module.finrank_self] at hsum
    omega
  refine Prod.ext ?_ ?_
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_fst,
      QuadraticMap.Equivalent.sigPos_eq ⟨e⟩, QuadraticForm.sigPos_prod, QuadraticForm.sigPos_prod,
      QuadraticForm.sigPos_prod, sigPos_neg, hpos1, hneg1]
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_snd,
      QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩, QuadraticForm.sigNeg_prod, QuadraticForm.sigNeg_prod,
      QuadraticForm.sigNeg_prod, sigNeg_neg, hpos1, hneg1]

private def monopoleTimeField (r₀ : ℝ) :
    Cₛ^∞⟮𝓘(ℝ, Fin 4 → ℝ); Fin 4 → ℝ,
      fun x : exteriorChartDomain r₀ ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x⟯ :=
  let dtVec : Fin 4 → ℝ := fun i ↦ if i = 0 then 1 else 0
  { toFun := fun x : exteriorChartDomain r₀ ↦
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).symm
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1).symm dtVec)
    contMDiff_toFun := fun x₀ ↦ by
      rw [contMDiffAt_section_iff]
      refine (contMDiffAt_const (c := dtVec)).congr_of_eventuallyEq ?_
      have hbase : ∀ᶠ y in 𝓝 x₀,
          y ∈ (trivializationAt (Fin 4 → ℝ)
            (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) : exteriorChartDomain r₀ → Type _) x₀).baseSet :=
        (trivializationAt (Fin 4 → ℝ)
          (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) : exteriorChartDomain r₀ → Type _)
          x₀).open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x₀)
      filter_upwards [hbase,
        TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
          (I := 𝓘(ℝ, Fin 4 → ℝ)) (U := exteriorChartDomain r₀) x₀] with y hy hsymm
      let T := trivializationAt (Fin 4 → ℝ)
        (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) : exteriorChartDomain r₀ → Type _) x₀
      let v := (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) y).symm
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y.1).symm dtVec)
      have h1 : T.symmL ℝ y (T ⟨y, v⟩).2 = v := by
        rw [T.symmL_apply hy]
        exact T.symm_apply_apply_mk hy v
      have h2 := hsymm (T ⟨y, v⟩).2
      rw [h1, TangentBundle.symmL_model_space] at h2
      have h3 : dtVec = (T ⟨y, v⟩).2 := by
        have h3' := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) y.1) h2
        dsimp only [v] at h3'
        rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at h3'
        exact h3'
      exact h3.symm }

private lemma coord_monopoleTimeField (r₀ : ℝ) (x : exteriorChartDomain r₀) :
    NormedSpace.fromTangentSpace x.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x
        (monopoleTimeField r₀ x)) = fun i ↦ if i = 0 then 1 else 0 := by
  change NormedSpace.fromTangentSpace x.1
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x
      ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).symm
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1).symm
          (fun i ↦ if i = 0 then 1 else 0)))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- Future time orientation `∂_t = fun i ↦ if i = 0 then 1 else 0` for the exterior black hole
spacetime. -/
def monopoleTimeOrientation (p : MonopoleBHParams) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hpos : ∀ r, r₀ < r → 0 < p.invMetricA r ∧ 0 < p.lapseB r) :
    TauCeti.Manifold.TimeOrientation (p.monopoleLorentzMetric r₀ hr₀ hpos) where
  timeField := monopoleTimeField r₀
  timelike x := by
    rw [MonopoleBHParams.monopoleLorentzMetric_apply]
    have hB : 0 < p.lapseB (x.1 1) := (hpos (x.1 1) x.2.1).2
    rw [coord_monopoleTimeField]
    simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false]
    linarith

/-- Coordinate evaluation of `monopoleTimeOrientation` as
`∂_t = fun i ↦ if i = 0 then 1 else 0`. -/
theorem monopoleTimeOrientation_apply (p : MonopoleBHParams) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hpos : ∀ r, r₀ < r → 0 < p.invMetricA r ∧ 0 < p.lapseB r)
    (x : exteriorChartDomain r₀) :
    NormedSpace.fromTangentSpace x.1
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x
        (monopoleTimeOrientation p r₀ hr₀ hpos x)) =
      fun i ↦ if i = 0 then 1 else 0 :=
  coord_monopoleTimeField r₀ x

/-- Characterization of lightlike (null) tangent vectors for `monopoleLorentzMetric`. -/
theorem isLightlikeVector_monopole_iff (p : MonopoleBHParams) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hpos : ∀ r, r₀ < r → 0 < p.invMetricA r ∧ 0 < p.lapseB r)
    (x : exteriorChartDomain r₀) (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    TauCeti.Manifold.IsLightlikeVector (p.monopoleLorentzMetric r₀ hr₀ hpos) x v ↔
      -p.lapseB (x.1 1) *
          NormedSpace.fromTangentSpace x.1
            (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x v) 0 ^ 2 +
        p.metricA (x.1 1) *
          NormedSpace.fromTangentSpace x.1
            (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x v) 1 ^ 2 +
        x.1 1 ^ 2 *
          NormedSpace.fromTangentSpace x.1
            (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x v) 2 ^ 2 +
        x.1 1 ^ 2 * Real.sin (x.1 2) ^ 2 *
          NormedSpace.fromTangentSpace x.1
            (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x v) 3 ^ 2 = 0 ∧
        v ≠ 0 := by
  rw [TauCeti.Manifold.isLightlikeVector_iff, MonopoleBHParams.monopoleLorentzMetric_apply]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩ <;> linarith [h1]

/-! ### 2. Kinetic Lagrangian Formalism and Geodesic Equations -/

/-- Explicit coordinate formula for the kinetic Lagrangian `L(x, v) = (1 / 2) g_x(v, v)`. -/
@[simp]
theorem kineticLagrangian_monopoleMetricBilin_apply (p : MonopoleBHParams) (x v : Fin 4 → ℝ) :
    TauCeti.kineticLagrangian p.monopoleMetricBilin (x, v) =
      (1 / 2) * (-p.lapseB (x 1) * v 0 ^ 2 + p.metricA (x 1) * v 1 ^ 2 +
        x 1 ^ 2 * v 2 ^ 2 + x 1 ^ 2 * Real.sin (x 2) ^ 2 * v 3 ^ 2) := by
  rw [TauCeti.kineticLagrangian_apply, MonopoleBHParams.monopoleMetricBilin_apply]
  ring

/-- Generalized conjugate momentum `Π_t = ∂L/∂ṫ = -B(r) ṫ`. -/
def conjMomentumT (p : MonopoleBHParams) (x v : Fin 4 → ℝ) : ℝ := -p.lapseB (x 1) * v 0

theorem conjMomentumT_def :
    conjMomentumT = fun p x v ↦ -p.lapseB (x 1) * v 0 := by rfl

@[simp]
theorem conjMomentumT_apply (p : MonopoleBHParams) (x v : Fin 4 → ℝ) :
    conjMomentumT p x v = -p.lapseB (x 1) * v 0 := by rfl

/-- Generalized conjugate momentum `Π_φ = ∂L/∂φ̇ = r² sin²θ φ̇`. -/
def conjMomentumPhi (x v : Fin 4 → ℝ) : ℝ := x 1 ^ 2 * Real.sin (x 2) ^ 2 * v 3

theorem conjMomentumPhi_def :
    conjMomentumPhi = fun x v ↦ x 1 ^ 2 * Real.sin (x 2) ^ 2 * v 3 := by rfl

@[simp]
theorem conjMomentumPhi_apply (x v : Fin 4 → ℝ) :
    conjMomentumPhi x v = x 1 ^ 2 * Real.sin (x 2) ^ 2 * v 3 := by rfl

/-- The velocity differential of the kinetic Lagrangian is the metric covector `g_x(v, ·)`. -/
theorem fderiv_kineticLagrangian_snd_monopole (p : MonopoleBHParams) (x v : Fin 4 → ℝ) :
    fderiv ℝ (fun u ↦ TauCeti.kineticLagrangian p.monopoleMetricBilin (x, u)) v =
      p.monopoleMetricBilin x v :=
  TauCeti.fderiv_kineticLagrangian_snd (p.monopoleMetricBilin_symm x) v

/-- Evaluating `∂L/∂v` along `∂_t` recovers `conjMomentumT` (`Π_t = ∂L/∂ṫ`). -/
theorem conjMomentumT_eq_fderiv_kineticLagrangian (p : MonopoleBHParams) (x v : Fin 4 → ℝ) :
    fderiv ℝ (fun u ↦ TauCeti.kineticLagrangian p.monopoleMetricBilin (x, u)) v
        (fun i ↦ if i = 0 then 1 else 0) = conjMomentumT p x v := by
  rw [fderiv_kineticLagrangian_snd_monopole, MonopoleBHParams.monopoleMetricBilin_apply,
    conjMomentumT_apply]
  simp only [Fin.isValue]
  norm_num

/-- Evaluating `∂L/∂v` along `∂_φ` recovers `conjMomentumPhi` (`Π_φ = ∂L/∂φ̇`). -/
theorem conjMomentumPhi_eq_fderiv_kineticLagrangian (p : MonopoleBHParams) (x v : Fin 4 → ℝ) :
    fderiv ℝ (fun u ↦ TauCeti.kineticLagrangian p.monopoleMetricBilin (x, u)) v
        (fun i ↦ if i = 3 then 1 else 0) = conjMomentumPhi x v := by
  rw [fderiv_kineticLagrangian_snd_monopole, MonopoleBHParams.monopoleMetricBilin_apply,
    conjMomentumPhi_apply]
  simp only [Fin.isValue]
  norm_num

/-- A curve `q : ℝ → Fin 4 → ℝ` with velocity `v` and acceleration `a` in `exteriorChartDomain r₀`
is a geodesic curve if it satisfies the Euler–Lagrange equations for the kinetic Lagrangian of
`p.monopoleMetricBilin` at every affine parameter `τ`. -/
def IsGeodesicCurve (p : MonopoleBHParams) (r₀ : ℝ) (q v a : ℝ → Fin 4 → ℝ) : Prop :=
  ∀ τ : ℝ, q τ ∈ exteriorChartDomain r₀ ∧
    HasDerivAt q (v τ) τ ∧ HasDerivAt v (a τ) τ ∧
    HasDerivAt
      (fun s ↦ fderiv ℝ (fun u ↦ TauCeti.kineticLagrangian p.monopoleMetricBilin (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ TauCeti.kineticLagrangian p.monopoleMetricBilin (y, v τ)) (q τ)) τ

theorem isGeodesicCurve_def (p : MonopoleBHParams) (r₀ : ℝ) (q v a : ℝ → Fin 4 → ℝ) :
    IsGeodesicCurve p r₀ q v a ↔
      ∀ τ : ℝ, q τ ∈ exteriorChartDomain r₀ ∧
        HasDerivAt q (v τ) τ ∧ HasDerivAt v (a τ) τ ∧
        HasDerivAt
          (fun s ↦ fderiv ℝ (fun u ↦
            TauCeti.kineticLagrangian p.monopoleMetricBilin (q s, u)) (v s))
          (fderiv ℝ (fun y ↦ TauCeti.kineticLagrangian p.monopoleMetricBilin (y, v τ)) (q τ))
          τ := by rfl

theorem isGeodesicCurve_iff (p : MonopoleBHParams) (r₀ : ℝ) (q v a : ℝ → Fin 4 → ℝ) :
    IsGeodesicCurve p r₀ q v a ↔
      ∀ τ : ℝ, q τ ∈ exteriorChartDomain r₀ ∧
        HasDerivAt q (v τ) τ ∧ HasDerivAt v (a τ) τ ∧
        HasDerivAt
          (fun s ↦ fderiv ℝ (fun u ↦
            TauCeti.kineticLagrangian p.monopoleMetricBilin (q s, u)) (v s))
          (fderiv ℝ (fun y ↦ TauCeti.kineticLagrangian p.monopoleMetricBilin (y, v τ)) (q τ))
          τ := by rfl

theorem IsGeodesicCurve.mem_domain {p : MonopoleBHParams} {r₀ : ℝ} {q v a : ℝ → Fin 4 → ℝ}
    (hgeod : IsGeodesicCurve p r₀ q v a) (τ : ℝ) : q τ ∈ exteriorChartDomain r₀ :=
  (isGeodesicCurve_iff p r₀ q v a |>.mp hgeod τ).1

theorem IsGeodesicCurve.hasDerivAt_q {p : MonopoleBHParams} {r₀ : ℝ} {q v a : ℝ → Fin 4 → ℝ}
    (hgeod : IsGeodesicCurve p r₀ q v a) (τ : ℝ) : HasDerivAt q (v τ) τ :=
  (isGeodesicCurve_iff p r₀ q v a |>.mp hgeod τ).2.1

theorem IsGeodesicCurve.hasDerivAt_v {p : MonopoleBHParams} {r₀ : ℝ} {q v a : ℝ → Fin 4 → ℝ}
    (hgeod : IsGeodesicCurve p r₀ q v a) (τ : ℝ) : HasDerivAt v (a τ) τ :=
  (isGeodesicCurve_iff p r₀ q v a |>.mp hgeod τ).2.2.1

theorem IsGeodesicCurve.eulerLagrange {p : MonopoleBHParams} {r₀ : ℝ} {q v a : ℝ → Fin 4 → ℝ}
    (hgeod : IsGeodesicCurve p r₀ q v a) (τ : ℝ) :
    HasDerivAt
      (fun s ↦ fderiv ℝ (fun u ↦ TauCeti.kineticLagrangian p.monopoleMetricBilin (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ TauCeti.kineticLagrangian p.monopoleMetricBilin (y, v τ)) (q τ)) τ :=
  (isGeodesicCurve_iff p r₀ q v a |>.mp hgeod τ).2.2.2

/-- Equivalence of `IsGeodesicCurve` with the Christoffel geodesic equation `a = -Γ(v, v)` via
`TauCeti.eulerLagrange_kineticLagrangian_iff`. -/
theorem isGeodesicCurve_iff_christoffel (p : MonopoleBHParams) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hpos : ∀ r, r₀ < r → 0 < p.invMetricA r ∧ 0 < p.lapseB r) (q v a : ℝ → Fin 4 → ℝ) :
    IsGeodesicCurve p r₀ q v a ↔
      ∀ τ : ℝ, q τ ∈ exteriorChartDomain r₀ ∧ HasDerivAt q (v τ) τ ∧ HasDerivAt v (a τ) τ ∧
        a τ =
          -TauCeti.Manifold.christoffelSecondKind p.monopoleMetricBilin (q τ) (v τ) (v τ) := by
  rw [isGeodesicCurve_iff]
  refine forall_congr' fun τ ↦ and_congr_right fun hqmem ↦ and_congr_right fun hq ↦
    and_congr_right fun hv ↦ ?_
  have hsymm : ∀ᶠ y in 𝓝 (q τ), (p.monopoleMetricBilin y).toBilinForm.IsSymm :=
    Filter.Eventually.of_forall fun y ↦ p.monopoleMetricBilin_symm y
  have hnd := p.monopoleMetricBilin_nondegenerate hr₀ hqmem (hpos (q τ 1) hqmem.1)
  have hg := p.differentiableAt_monopoleMetricBilin hr₀ hqmem (hpos (q τ 1) hqmem.1).1.ne'
  exact TauCeti.eulerLagrange_kineticLagrangian_iff hsymm hnd hg hq hv

private lemma fderiv_kineticLagrangian_fst_cyclic (p : MonopoleBHParams) (x v w : Fin 4 → ℝ)
    (hw1 : w 1 = 0) (hw2 : w 2 = 0) :
    fderiv ℝ (fun y ↦ TauCeti.kineticLagrangian p.monopoleMetricBilin (y, v)) x w = 0 := by
  set F : (Fin 4 → ℝ) → ℝ := fun y ↦ TauCeti.kineticLagrangian p.monopoleMetricBilin (y, v)
  by_cases hdiff : DifferentiableAt ℝ F x
  · let γ : ℝ → Fin 4 → ℝ := fun s ↦ x + s • w
    have hγ0 : γ 0 = x := by simp [γ]
    have hγ : HasDerivAt γ w 0 := by
      have h := (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const w)
      simpa [γ] using h
    have h1 : HasDerivAt (F ∘ γ) (fderiv ℝ F x w) 0 := by
      rw [← hγ0] at hdiff ⊢
      exact hdiff.hasFDerivAt.comp_hasDerivAt 0 hγ
    have hconst : F ∘ γ = fun _ ↦ F x := by
      ext s
      simp only [Function.comp_apply, F, kineticLagrangian_monopoleMetricBilin_apply, γ,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw1, hw2, mul_zero, add_zero]
    have h2 : HasDerivAt (F ∘ γ) 0 0 := by
      rw [hconst]
      exact hasDerivAt_const 0 (F x)
    exact h1.unique h2
  · rw [fderiv_zero_of_not_differentiableAt hdiff]
    rfl

/-- Conservation of energy-momentum `Π_t = -B(r) ṫ = -E` along any geodesic curve. -/
theorem conjMomentumT_const_of_geodesic (p : MonopoleBHParams) {r₀ : ℝ} {q v a : ℝ → Fin 4 → ℝ}
    (hgeod : IsGeodesicCurve p r₀ q v a) :
    ∃ E : ℝ, ∀ τ : ℝ, p.lapseB (q τ 1) * v τ 0 = E := by
  let e0 : Fin 4 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hderiv : ∀ τ : ℝ, HasDerivAt (fun s ↦ -p.lapseB (q s 1) * v s 0) 0 τ := by
    intro τ
    have hEL := hgeod.eulerLagrange τ
    have hcomp := hEL.clm_apply (hasDerivAt_const τ e0)
    have hfn : (fun s ↦ fderiv ℝ (fun u ↦ TauCeti.kineticLagrangian p.monopoleMetricBilin
        (q s, u)) (v s) e0) = fun s ↦ -p.lapseB (q s 1) * v s 0 := by
      ext s
      exact conjMomentumT_eq_fderiv_kineticLagrangian p (q s) (v s)
    have hrhs : fderiv ℝ (fun y ↦ TauCeti.kineticLagrangian p.monopoleMetricBilin (y, v τ))
        (q τ) e0 = 0 := fderiv_kineticLagrangian_fst_cyclic p (q τ) (v τ) e0 rfl rfl
    rw [hfn] at hcomp
    refine hcomp.congr_deriv ?_
    rw [hrhs, map_zero, add_zero]
  refine ⟨p.lapseB (q 0 1) * v 0 0, fun τ ↦ ?_⟩
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) τ 0
  linarith

/-- Conservation of angular momentum `Π_φ = r² sin²θ φ̇ = L` along any geodesic curve. -/
theorem conjMomentumPhi_const_of_geodesic (p : MonopoleBHParams) {r₀ : ℝ} {q v a : ℝ → Fin 4 → ℝ}
    (hgeod : IsGeodesicCurve p r₀ q v a) :
    ∃ L : ℝ, ∀ τ : ℝ, q τ 1 ^ 2 * Real.sin (q τ 2) ^ 2 * v τ 3 = L := by
  let e3 : Fin 4 → ℝ := fun i ↦ if i = 3 then 1 else 0
  have hderiv : ∀ τ : ℝ,
      HasDerivAt (fun s ↦ q s 1 ^ 2 * Real.sin (q s 2) ^ 2 * v s 3) 0 τ := by
    intro τ
    have hEL := hgeod.eulerLagrange τ
    have hcomp := hEL.clm_apply (hasDerivAt_const τ e3)
    have hfn : (fun s ↦ fderiv ℝ (fun u ↦ TauCeti.kineticLagrangian p.monopoleMetricBilin
        (q s, u)) (v s) e3) = fun s ↦ q s 1 ^ 2 * Real.sin (q s 2) ^ 2 * v s 3 := by
      ext s
      exact conjMomentumPhi_eq_fderiv_kineticLagrangian p (q s) (v s)
    have hrhs : fderiv ℝ (fun y ↦ TauCeti.kineticLagrangian p.monopoleMetricBilin (y, v τ))
        (q τ) e3 = 0 := fderiv_kineticLagrangian_fst_cyclic p (q τ) (v τ) e3 rfl rfl
    rw [hfn] at hcomp
    refine hcomp.congr_deriv ?_
    rw [hrhs, map_zero, add_zero]
  refine ⟨q 0 1 ^ 2 * Real.sin (q 0 2) ^ 2 * v 0 3, fun τ ↦ ?_⟩
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) τ 0

/-- Conservation of the kinetic Lagrangian `L(q, v) = -ε / 2` along any geodesic curve via
`TauCeti.energy_eq_of_eulerLagrange`. -/
theorem kineticLagrangian_const_of_geodesic (p : MonopoleBHParams) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hpos : ∀ r, r₀ < r → 0 < p.invMetricA r ∧ 0 < p.lapseB r) {q v a : ℝ → Fin 4 → ℝ}
    (hgeod : IsGeodesicCurve p r₀ q v a) :
    ∃ ε : ℝ, ∀ τ : ℝ, TauCeti.kineticLagrangian p.monopoleMetricBilin (q τ, v τ) = -ε / 2 := by
  have hL : ∀ t : ℝ, DifferentiableAt ℝ (TauCeti.kineticLagrangian p.monopoleMetricBilin)
      (q t, v t) := fun t ↦
    (p.differentiableAt_monopoleMetricBilin hr₀ (hgeod.mem_domain t)
      (hpos (q t 1) (hgeod.mem_domain t).1).1.ne').kineticLagrangian
  have heq : ∀ s t : ℝ,
      TauCeti.kineticLagrangian p.monopoleMetricBilin (q s, v s) =
        TauCeti.kineticLagrangian p.monopoleMetricBilin (q t, v t) := by
    intro s t
    have hE := TauCeti.energy_eq_of_eulerLagrange hgeod.hasDerivAt_q
      hgeod.eulerLagrange hL (fun k ↦ (hgeod.hasDerivAt_v k).differentiableAt) s t
    have h2 (k : ℝ) :
        fderiv ℝ (fun u ↦ TauCeti.kineticLagrangian p.monopoleMetricBilin (q k, u)) (v k) (v k) -
          TauCeti.kineticLagrangian p.monopoleMetricBilin (q k, v k) =
          TauCeti.kineticLagrangian p.monopoleMetricBilin (q k, v k) := by
      rw [fderiv_kineticLagrangian_snd_monopole, TauCeti.kineticLagrangian_apply]
      ring
    rwa [h2 s, h2 t] at hE
  refine ⟨-2 * TauCeti.kineticLagrangian p.monopoleMetricBilin (q 0, v 0), fun τ ↦ ?_⟩
  rw [heq τ 0]
  ring

/-- Along a geodesic curve with nonvanishing tangent velocity, `ε = 0` characterizes lightlike
(null) geodesics. -/
theorem kineticLagrangian_eq_zero_iff_isLightlike (p : MonopoleBHParams) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hpos : ∀ r, r₀ < r → 0 < p.invMetricA r ∧ 0 < p.lapseB r) {q v a : ℝ → Fin 4 → ℝ}
    (hgeod : IsGeodesicCurve p r₀ q v a) {ε : ℝ}
    (hε : ∀ τ : ℝ, TauCeti.kineticLagrangian p.monopoleMetricBilin (q τ, v τ) = -ε / 2)
    (τ : ℝ) (hv : v τ ≠ 0) :
    ε = 0 ↔
      TauCeti.Manifold.IsLightlikeVector (p.monopoleLorentzMetric r₀ hr₀ hpos)
        ⟨q τ, hgeod.mem_domain τ⟩
        ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ))
          ⟨q τ, hgeod.mem_domain τ⟩).symm
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (q τ)).symm (v τ))) := by
  rw [isLightlikeVector_monopole_iff]
  have hlag := hε τ
  rw [kineticLagrangian_monopoleMetricBilin_apply] at hlag
  have hcoord :
      NormedSpace.fromTangentSpace (q τ)
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ))
          ⟨q τ, hgeod.mem_domain τ⟩
          ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ))
            ⟨q τ, hgeod.mem_domain τ⟩).symm
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (q τ)).symm (v τ)))) = v τ := by
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [hcoord]
  have hne : ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ))
      ⟨q τ, hgeod.mem_domain τ⟩).symm
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (q τ)).symm (v τ))) ≠ 0 := by
    intro h0
    apply hv
    rw [← hcoord, h0, map_zero, map_zero]
  constructor
  · intro h0
    refine ⟨?_, hne⟩
    rw [h0] at hlag
    linarith [hlag]
  · rintro ⟨hnull, _⟩
    linarith [hlag, hnull]

private lemma fderiv_kineticLagrangian_fst_equatorial_e2 (p : MonopoleBHParams) (x v : Fin 4 → ℝ)
    (hθ : x 2 = Real.pi / 2) :
    fderiv ℝ (fun y ↦ TauCeti.kineticLagrangian p.monopoleMetricBilin (y, v)) x
        (fun i ↦ if i = 2 then 1 else 0) = 0 := by
  let e2 : Fin 4 → ℝ := fun i ↦ if i = 2 then 1 else 0
  set F : (Fin 4 → ℝ) → ℝ := fun y ↦ TauCeti.kineticLagrangian p.monopoleMetricBilin (y, v)
  by_cases hdiff : DifferentiableAt ℝ F x
  · let γ : ℝ → Fin 4 → ℝ := fun s ↦ x + s • e2
    have hγ0 : γ 0 = x := by simp [γ]
    have hγ : HasDerivAt γ e2 0 := by
      have h := (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const e2)
      simpa [γ] using h
    have h1 : HasDerivAt (F ∘ γ) (fderiv ℝ F x e2) 0 := by
      rw [← hγ0] at hdiff ⊢
      exact hdiff.hasFDerivAt.comp_hasDerivAt 0 hγ
    have harg : HasDerivAt (fun s : ℝ ↦ x 2 + s) (0 + 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (x 2)).fun_add (hasDerivAt_id (0 : ℝ))
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (x 2 + s)) (Real.cos (x 2 + 0) * (0 + 1)) 0 :=
      (Real.hasDerivAt_sin (x 2 + 0)).comp 0 harg
    have hsin2 : HasDerivAt (fun s : ℝ ↦ Real.sin (x 2 + s) ^ 2)
        ((2 : ℕ) * Real.sin (x 2 + 0) ^ (2 - 1) * (Real.cos (x 2 + 0) * (0 + 1))) 0 :=
      hsin.pow 2
    have hfn : F ∘ γ = fun s : ℝ ↦
        (1 / 2) * (-p.lapseB (x 1) * v 0 ^ 2 + p.metricA (x 1) * v 1 ^ 2 + x 1 ^ 2 * v 2 ^ 2) +
          ((1 / 2) * (x 1 ^ 2 * v 3 ^ 2)) * Real.sin (x 2 + s) ^ 2 := by
      ext s
      simp only [Function.comp_apply, F, kineticLagrangian_monopoleMetricBilin_apply, γ,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, e2, Fin.isValue]
      norm_num
      ring
    have h2 : HasDerivAt (F ∘ γ) 0 0 := by
      rw [hfn]
      have hd := (hasDerivAt_const (0 : ℝ) ((1 / 2) * (-p.lapseB (x 1) * v 0 ^ 2 +
        p.metricA (x 1) * v 1 ^ 2 + x 1 ^ 2 * v 2 ^ 2))).fun_add
        ((hasDerivAt_const (0 : ℝ) ((1 / 2) * (x 1 ^ 2 * v 3 ^ 2))).fun_mul hsin2)
      refine hd.congr_deriv ?_
      simp [hθ, Real.cos_pi_div_two]
    exact h1.unique h2
  · rw [fderiv_zero_of_not_differentiableAt hdiff]
    rfl

/-- Invariance of the equatorial plane `θ = π/2`: whenever `q τ 2 = π/2`, `v τ 2 = 0`, and
`a τ 2 = 0`, the `θ`-component of the Euler–Lagrange equation holds identically. -/
theorem equatorial_theta_eulerLagrange_satisfied (p : MonopoleBHParams) {q v a : ℝ → Fin 4 → ℝ}
    {τ : ℝ} (hq : HasDerivAt q (v τ) τ) (hv : HasDerivAt v (a τ) τ)
    (hθ : q τ 2 = Real.pi / 2) (hθ' : v τ 2 = 0) (hθ'' : a τ 2 = 0) :
    HasDerivAt
      (fun s ↦ fderiv ℝ (fun u ↦ TauCeti.kineticLagrangian p.monopoleMetricBilin (q s, u))
        (v s) (fun i ↦ if i = 2 then 1 else 0))
      (fderiv ℝ (fun y ↦ TauCeti.kineticLagrangian p.monopoleMetricBilin (y, v τ)) (q τ)
        (fun i ↦ if i = 2 then 1 else 0)) τ := by
  have hfn : (fun s ↦ fderiv ℝ (fun u ↦ TauCeti.kineticLagrangian p.monopoleMetricBilin (q s, u))
      (v s) (fun i ↦ if i = 2 then 1 else 0)) = fun s ↦ q s 1 ^ 2 * v s 2 := by
    ext s
    rw [fderiv_kineticLagrangian_snd_monopole, MonopoleBHParams.monopoleMetricBilin_apply]
    simp only [Fin.isValue]
    norm_num
  rw [hfn, fderiv_kineticLagrangian_fst_equatorial_e2 p (q τ) (v τ) hθ]
  have hq1 : HasDerivAt (fun s ↦ q s 1) (v τ 1) τ := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4)).hasFDerivAt.comp_hasDerivAt τ hq
  have hv2 : HasDerivAt (fun s ↦ v s 2) (a τ 2) τ := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4)).hasFDerivAt.comp_hasDerivAt τ hv
  have hprod := (hq1.pow 2).fun_mul hv2
  refine hprod.congr_deriv ?_
  simp [hθ', hθ'']

/-! ### 3. Equatorial Geodesic ODE Reduction -/

/-- Radial affine-parameter ODE `A(r) B(r) ṙ² = E² - V(r)` on the equatorial plane
`θ = π/2`. -/
theorem radial_affine_ode_sq (p : MonopoleBHParams) {r t_dot r_dot phi_dot ε E L : ℝ}
    (hr : r ≠ 0)
    (hlag : -p.lapseB r * t_dot ^ 2 + p.metricA r * r_dot ^ 2 + r ^ 2 * phi_dot ^ 2 = -ε)
    (ht : p.lapseB r * t_dot = E) (hphi : r ^ 2 * phi_dot = L) :
    p.metricA r * p.lapseB r * r_dot ^ 2 = E ^ 2 - p.effectivePotential ε L r := by
  rw [p.effectivePotential_apply]
  have h1 : p.lapseB r * (-p.lapseB r * t_dot ^ 2 + p.metricA r * r_dot ^ 2 +
      r ^ 2 * phi_dot ^ 2) = p.lapseB r * (-ε) := congrArg (p.lapseB r * ·) hlag
  have h2 : p.lapseB r ^ 2 * t_dot ^ 2 = E ^ 2 := by
    calc
      p.lapseB r ^ 2 * t_dot ^ 2 = (p.lapseB r * t_dot) ^ 2 := by ring
      _ = E ^ 2 := by rw [ht]
  have h3 : r ^ 2 * phi_dot ^ 2 = L ^ 2 / r ^ 2 := by
    calc
      r ^ 2 * phi_dot ^ 2 = (r ^ 2 * phi_dot) ^ 2 / r ^ 2 := by field_simp
      _ = L ^ 2 / r ^ 2 := by rw [hphi]
  rw [h3] at h1
  calc
    p.metricA r * p.lapseB r * r_dot ^ 2
      = p.lapseB r * (-p.lapseB r * t_dot ^ 2 + p.metricA r * r_dot ^ 2 + L ^ 2 / r ^ 2) +
          p.lapseB r ^ 2 * t_dot ^ 2 - p.lapseB r * (L ^ 2 / r ^ 2) := by ring
    _ = p.lapseB r * (-ε) + E ^ 2 - p.lapseB r * (L ^ 2 / r ^ 2) := by rw [h1, h2]
    _ = E ^ 2 - p.lapseB r * (ε + L ^ 2 / r ^ 2) := by ring

/-- Coordinate-time radial ODE `(dr/dt)² = (B(r)/A(r)) (1 - V(r)/E²)` for `E ≠ 0`. -/
theorem radial_coordTime_ode_sq (p : MonopoleBHParams) {r t_dot r_dot phi_dot ε E L : ℝ}
    (hr : r ≠ 0) (hA : p.metricA r ≠ 0) (hB : p.lapseB r ≠ 0) (hE : E ≠ 0)
    (hlag : -p.lapseB r * t_dot ^ 2 + p.metricA r * r_dot ^ 2 + r ^ 2 * phi_dot ^ 2 = -ε)
    (ht : p.lapseB r * t_dot = E) (hphi : r ^ 2 * phi_dot = L) :
    (r_dot / t_dot) ^ 2 =
      (p.lapseB r / p.metricA r) * (1 - p.effectivePotential ε L r / E ^ 2) := by
  have haff := radial_affine_ode_sq p hr hlag ht hphi
  have htdot : t_dot = E / p.lapseB r := eq_div_of_mul_eq hB (by linarith [ht])
  have htdot_ne : t_dot ≠ 0 := by rw [htdot]; exact div_ne_zero hE hB
  rw [htdot]
  calc
    (r_dot / (E / p.lapseB r)) ^ 2
      = (p.metricA r * p.lapseB r * r_dot ^ 2) * p.lapseB r / (p.metricA r * E ^ 2) := by
          field_simp
    _ = (E ^ 2 - p.effectivePotential ε L r) * p.lapseB r / (p.metricA r * E ^ 2) := by rw [haff]
    _ = (p.lapseB r / p.metricA r) * (1 - p.effectivePotential ε L r / E ^ 2) := by field_simp

/-- Angular equatorial ODE `(dr/dφ)² = r⁴ / (b² A(r) B(r)) (1 - V(r)/E²)` for
`b = L / E` with `E ≠ 0` and `L ≠ 0`. -/
theorem radial_angular_ode_sq (p : MonopoleBHParams) {r t_dot r_dot phi_dot ε E L b : ℝ}
    (hr : r ≠ 0) (hA : p.metricA r ≠ 0) (hB : p.lapseB r ≠ 0) (hE : E ≠ 0) (hL : L ≠ 0)
    (hb : b = L / E)
    (hlag : -p.lapseB r * t_dot ^ 2 + p.metricA r * r_dot ^ 2 + r ^ 2 * phi_dot ^ 2 = -ε)
    (ht : p.lapseB r * t_dot = E) (hphi : r ^ 2 * phi_dot = L) :
    (r_dot / phi_dot) ^ 2 =
      r ^ 4 / (b ^ 2 * p.metricA r * p.lapseB r) * (1 - p.effectivePotential ε L r / E ^ 2) := by
  have haff := radial_affine_ode_sq p hr hlag ht hphi
  have hphidot : phi_dot = L / r ^ 2 := eq_div_of_mul_eq (pow_ne_zero 2 hr) (by linarith [hphi])
  have hb_ne : b ≠ 0 := by rw [hb]; exact div_ne_zero hL hE
  rw [hphidot, hb]
  calc
    (r_dot / (L / r ^ 2)) ^ 2
      = r ^ 4 * (p.metricA r * p.lapseB r * r_dot ^ 2) / (p.metricA r * p.lapseB r * L ^ 2) := by
          field_simp
    _ = r ^ 4 * (E ^ 2 - p.effectivePotential ε L r) / (p.metricA r * p.lapseB r * L ^ 2) := by
          rw [haff]
    _ = r ^ 4 / ((L / E) ^ 2 * p.metricA r * p.lapseB r) *
          (1 - p.effectivePotential ε L r / E ^ 2) := by
          field_simp

/-- Polynomial ratio reduction for equatorial angular null geodesics,
`(dr/dφ)² = P_8(r) / P_4(r)`, when `ε = 0` and `b = L / E`. -/
theorem null_radial_angular_ode_sq_poly (p : MonopoleBHParams) {r t_dot r_dot phi_dot E L b : ℝ}
    (hr : r ≠ 0) (hinvA : p.invMetricA r ≠ 0) (hB : p.lapseB r ≠ 0) (hE : E ≠ 0) (hL : L ≠ 0)
    (hb : b = L / E)
    (hlag : -p.lapseB r * t_dot ^ 2 + p.metricA r * r_dot ^ 2 + r ^ 2 * phi_dot ^ 2 = 0)
    (ht : p.lapseB r * t_dot = E) (hphi : r ^ 2 * phi_dot = L) :
    (r_dot / phi_dot) ^ 2 = (p.orbitalPolyEight b).eval r / (p.orbitalPolyFour b).eval r := by
  have hA : p.metricA r ≠ 0 := by rw [p.metricA_apply]; exact inv_ne_zero hinvA
  have hlag0 : -p.lapseB r * t_dot ^ 2 + p.metricA r * r_dot ^ 2 + r ^ 2 * phi_dot ^ 2 = -0 := by
    simpa using hlag
  have hang := radial_angular_ode_sq p hr hA hB hE hL hb hlag0 ht hphi
  have hb_ne : b ≠ 0 := by rw [hb]; exact div_ne_zero hL hE
  rw [hang, p.orbitalPoly_ratio_eq hb_ne hr hinvA hB, p.effectivePotential_zero_eq L r, hb]
  field_simp

/-- Equatorial geodesic-curve specialization of `radial_affine_ode_sq`. -/
theorem equatorial_radial_affine_ode_sq_of_geodesic (p : MonopoleBHParams) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {q v a : ℝ → Fin 4 → ℝ} (hgeod : IsGeodesicCurve p r₀ q v a)
    (heq_v : ∀ τ, v τ 2 = 0) {ε E L : ℝ}
    (hε : ∀ τ, TauCeti.kineticLagrangian p.monopoleMetricBilin (q τ, v τ) = -ε / 2)
    (hE : ∀ τ, p.lapseB (q τ 1) * v τ 0 = E)
    (hL : ∀ τ, q τ 1 ^ 2 * Real.sin (q τ 2) ^ 2 * v τ 3 = L) (hθ : ∀ τ, q τ 2 = Real.pi / 2)
    (τ : ℝ) :
    p.metricA (q τ 1) * p.lapseB (q τ 1) * v τ 1 ^ 2 =
      E ^ 2 - p.effectivePotential ε L (q τ 1) := by
  have hr : q τ 1 ≠ 0 := (hr₀.trans (hgeod.mem_domain τ).1).ne'
  have hlag := hε τ
  rw [kineticLagrangian_monopoleMetricBilin_apply, heq_v τ, hθ τ, Real.sin_pi_div_two] at hlag
  have hLτ := hL τ
  rw [hθ τ, Real.sin_pi_div_two] at hLτ
  refine radial_affine_ode_sq p hr ?_ (hE τ) (by simpa using hLτ)
  linarith [hlag]

/-- Equatorial geodesic-curve specialization of `null_radial_angular_ode_sq_poly`. -/
theorem equatorial_null_radial_angular_ode_sq_poly_of_geodesic (p : MonopoleBHParams) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hpos : ∀ r, r₀ < r → 0 < p.invMetricA r ∧ 0 < p.lapseB r)
    {q v a : ℝ → Fin 4 → ℝ} (hgeod : IsGeodesicCurve p r₀ q v a)
    (heq_v : ∀ τ, v τ 2 = 0) (hθ : ∀ τ, q τ 2 = Real.pi / 2)
    (hnull : ∀ τ, TauCeti.kineticLagrangian p.monopoleMetricBilin (q τ, v τ) = 0)
    {E L b : ℝ} (hE_ne : E ≠ 0) (hL_ne : L ≠ 0) (hb : b = L / E)
    (hE : ∀ τ, p.lapseB (q τ 1) * v τ 0 = E)
    (hL : ∀ τ, q τ 1 ^ 2 * Real.sin (q τ 2) ^ 2 * v τ 3 = L) (τ : ℝ) :
    (v τ 1 / v τ 3) ^ 2 =
      (p.orbitalPolyEight b).eval (q τ 1) / (p.orbitalPolyFour b).eval (q τ 1) := by
  have hr : q τ 1 ≠ 0 := (hr₀.trans (hgeod.mem_domain τ).1).ne'
  have hinvA : p.invMetricA (q τ 1) ≠ 0 := (hpos (q τ 1) (hgeod.mem_domain τ).1).1.ne'
  have hB : p.lapseB (q τ 1) ≠ 0 := (hpos (q τ 1) (hgeod.mem_domain τ).1).2.ne'
  have hlag := hnull τ
  rw [kineticLagrangian_monopoleMetricBilin_apply, heq_v τ, hθ τ, Real.sin_pi_div_two] at hlag
  have hLτ := hL τ
  rw [hθ τ, Real.sin_pi_div_two] at hLτ
  refine null_radial_angular_ode_sq_poly p hr hinvA hB hE_ne hL_ne hb ?_ (hE τ)
    (by simpa using hLτ)
  linarith [hlag]

/-! ### 4. Concrete Non-Degenerate Instantiation (`typicalMonopoleParams`) -/

/-- Positivity of `invMetricA` and `lapseB` on `(4, ∞)` for `typicalMonopoleParams`. -/
theorem typicalMonopoleParams_exterior_pos :
    ∀ r : ℝ, 4 < r →
      0 < typicalMonopoleParams.invMetricA r ∧ 0 < typicalMonopoleParams.lapseB r := by
  intro r hr
  have hr0 : 0 < r := by linarith
  simp only [MonopoleBHParams.invMetricA_apply, MonopoleBHParams.lapseB_apply,
    MonopoleBHParams.delta_apply, MonopoleBHParams.schwarzschildRadius_apply,
    typicalMonopoleParams_mass, typicalMonopoleParams_deficit, typicalMonopoleParams_coupling]
  constructor
  · have h : 0 < (35 * r ^ 3 - 100 * r ^ 2 + 42 * r - 54 : ℝ) := by nlinarith
    have heq : 1 - 3 / 10 - 2 * 1 / r + 14 * (1 / 5) * (3 / 10) / r ^ 2 -
        18 * (1 / 5) * (3 / 10) * 1 / r ^ 3 =
        (35 * r ^ 3 - 100 * r ^ 2 + 42 * r - 54) / (50 * r ^ 3) := by
      field_simp; ring
    rw [heq]
    exact div_pos h (by positivity)
  · have h : 0 < (7 * r ^ 3 - 20 * r ^ 2 + 12 * r - 18 : ℝ) := by nlinarith
    have heq : 1 - 3 / 10 - 2 * 1 / r + 20 * (1 / 5) * (3 / 10) / r ^ 2 -
        30 * (1 / 5) * (3 / 10) * 1 / r ^ 3 =
        (7 * r ^ 3 - 20 * r ^ 2 + 12 * r - 18) / (10 * r ^ 3) := by
      field_simp; ring
    rw [heq]
    exact div_pos h (by positivity)

/-- Concrete Lorentzian signature `(3, 1)` verification on `typicalMonopoleParams`. -/
theorem typicalMonopoleParams_signature_eq (x : exteriorChartDomain 4) :
    (typicalMonopoleParams.monopoleLorentzMetric 4 (by norm_num)
      typicalMonopoleParams_exterior_pos).signature x = (3, 1) :=
  (TauCeti.Manifold.isLorentzianMetric_iff 3 _).mp
    (isLorentzianMetric_monopoleLorentzMetric typicalMonopoleParams 4 (by norm_num)
      typicalMonopoleParams_exterior_pos) x

/-- Existence of a lightlike tangent vector at `(t, r, θ, φ) = (0, 10, π/2, 0)` on the canonical
monopole black hole spacetime `typicalMonopoleParams`. -/
theorem typicalMonopoleParams_exists_lightlike_at :
    let x₀ : exteriorChartDomain 4 :=
      ⟨![0, 10, Real.pi / 2, 0], by
        refine ⟨by norm_num, ?_, ?_⟩
        · change 0 < Real.pi / 2; positivity
        · change Real.pi / 2 < Real.pi; linarith [Real.pi_pos]⟩
    ∃ v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x₀,
      TauCeti.Manifold.IsLightlikeVector
        (typicalMonopoleParams.monopoleLorentzMetric 4 (by norm_num)
          typicalMonopoleParams_exterior_pos) x₀ v := by
  intro x₀
  have hpos := typicalMonopoleParams_exterior_pos (10 : ℝ) (by norm_num)
  let vr : ℝ := Real.sqrt (typicalMonopoleParams.lapseB 10 * typicalMonopoleParams.invMetricA 10)
  let v₀ : Fin 4 → ℝ := ![1, vr, 0, 0]
  let v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x₀ :=
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x₀).symm
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x₀.1).symm v₀)
  refine ⟨v, ?_⟩
  rw [isLightlikeVector_monopole_iff]
  have hcoord :
      NormedSpace.fromTangentSpace x₀.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x₀ v) = v₀ := by
    dsimp only [v]
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [hcoord]
  refine ⟨?_, ?_⟩
  · have hx1 : x₀.1 1 = 10 := rfl
    have hx2 : x₀.1 2 = Real.pi / 2 := rfl
    have hv0 : v₀ 0 = 1 := rfl
    have hv1 : v₀ 1 = vr := rfl
    have hv2 : v₀ 2 = 0 := rfl
    have hv3 : v₀ 3 = 0 := rfl
    have hvr2 : vr ^ 2 = typicalMonopoleParams.lapseB 10 * typicalMonopoleParams.invMetricA 10 :=
      Real.sq_sqrt (mul_pos hpos.2 hpos.1).le
    rw [hx1, hx2, hv0, hv1, hv2, hv3, hvr2, typicalMonopoleParams.metricA_apply]
    have hinvA : typicalMonopoleParams.invMetricA 10 ≠ 0 := hpos.1.ne'
    field_simp
    ring
  · intro hv
    have h0 := congrFun (hcoord.symm.trans (by rw [hv, map_zero, map_zero])) 0
    have hv0 : v₀ 0 = 1 := rfl
    rw [hv0] at h0
    norm_num at h0

end

end Papers.arxiv_2409_17031
