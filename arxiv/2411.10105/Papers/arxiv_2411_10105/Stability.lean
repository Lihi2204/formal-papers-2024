module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somnath Roy, Mattia Coccolo, Miguel A. F.
   Sanjuán, "Parametric Autoresonance with Time-Delayed Control", arXiv:2411.10105 (v1),
   https://arxiv.org/abs/2411.10105v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.RouthHurwitz
public import Papers.arxiv_2411_10105.SlowFlow

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Slow-Flow Linear Stability, Routh–Hurwitz Criterion, and Critical Delay Thresholds

This module formalizes the linear stability analysis and critical time-delay thresholds in
Section II.B (`Stability and the critical delay strength`) and Eq. of
`arXiv:2411.10105v1`:

1. **Linearized Jacobian matrix (`\label{eq14}`, Eq. 15)**: `slowFlowJacobian` on
   `Matrix (Fin 2) (Fin 2) ℝ` and its Fréchet derivative certificate `hasFDerivAt_slowFlowVec` for
   the planar slow-flow vector field `slowFlowVec`.
2. **Characteristic polynomial, trace, and determinant (`\label{eq16}`, Eq. 17)**: exact
   evaluations of `charpoly`, `trace`, and `det`, plus their simplification at a nontrivial
   quasi-steady fixed point (`tr(J) = -Γ + g sin β`, `det(J) = (3/8) Λ h Â² cos(2 ψhat)`).
3. **Routh–Hurwitz and local asymptotic stability**: characterization of Hurwitz stability
   (`tr(J) < 0 ∧ 0 < det(J)`) via `Matrix.isHurwitzStable_fin_two_iff` and local asymptotic
   stability of the slow-flow equilibrium via
   `ODE.isLocallyAsymptoticallyStable_finTwo_of_hasFDerivAt_hurwitz`, together with an explicit
   non-degenerate fixed-point witness (`errata_trace_pos_not_hurwitz`) refuting the characteristic
   equation sign in Eq. and the sign-flipped condition
   `tr(J) > 0 ∧ det(J) > 0` stated in the source text.
4. **Critical delay strength `k_th` and critical delay time `βbar_th`**: exact threshold
characterizations `k_th = γ ω / sin(ω βbar)` and
   `βbar_th = (1 / ω) arcsin(γ ω / k)`, strict anti-monotonicity of `βbar_th` in `k`, and rational
   enclosures for the paper's benchmark parameters (`βbar = 0.1` and `βbar = 0.3`).

## Main declarations

* `slowFlowVec`, `slowFlowJacobian`, `hasFDerivAt_slowFlowVec`.
* `slowFlowJacobian_trace`, `slowFlowJacobian_det`, `slowFlowJacobian_charpoly_eval`.
* `IsQuasiSteadyFixedPoint.jacobian_trace_eq`,
  `IsQuasiSteadyFixedPoint.jacobian_trace_physical_eq`,
  `IsQuasiSteadyFixedPoint.jacobian_det_eq`,
  `IsQuasiSteadyFixedPoint.isHurwitzStable_jacobian_iff`,
  `IsQuasiSteadyFixedPoint.isLocallyAsymptoticallyStable`, `errata_trace_pos_not_hurwitz`.
* `criticalDelayStrength`, `IsQuasiSteadyFixedPoint.jacobian_trace_eq_zero_iff`,
  `IsQuasiSteadyFixedPoint.jacobian_trace_pos_iff`,
  `IsQuasiSteadyFixedPoint.jacobian_trace_neg_iff`.
* `criticalDelayTime`, `criticalDelayTime_eq_iff_criticalDelayStrength_eq`,
  `criticalDelayTime_strictAntiOn`, `benchmark_criticalDelayStrength_beta_01`,
  `benchmark_criticalDelayStrength_beta_03`.

## Source correspondence

- `SANJUAN_main_R1.tex`, Section II.B & Section III:
  - Eqs.,, Eq. 17: `slowFlowJacobian`, `hasFDerivAt_slowFlowVec`,
    `slowFlowJacobian_trace`, `slowFlowJacobian_det`, `slowFlowJacobian_charpoly_eval`.
  - Stability criterion (line 202): `IsQuasiSteadyFixedPoint.isHurwitzStable_jacobian_iff`,
    `IsQuasiSteadyFixedPoint.isLocallyAsymptoticallyStable`, `errata_trace_pos_not_hurwitz`.
  - Eq. & line 207 benchmarks: `criticalDelayStrength`,
    `IsQuasiSteadyFixedPoint.jacobian_trace_eq_zero_iff`,
    `benchmark_criticalDelayStrength_beta_01`, `benchmark_criticalDelayStrength_beta_03`.
  - Eq. & line 285 monotonicity: `criticalDelayTime`,
    `criticalDelayTime_eq_iff_criticalDelayStrength_eq`, `criticalDelayTime_strictAntiOn`.

## Formalization Notes

- Eq. writes the characteristic equation with `+ tr(J) s` instead of `- tr(J) s`,
  leading line 202 to state `tr(J) > 0` and `det(J) > 0` as the condition for asymptotic stability;
  the true Routh–Hurwitz criterion is `tr(J) < 0` and `det(J) > 0`
  (`IsQuasiSteadyFixedPoint.isHurwitzStable_jacobian_iff` and `errata_trace_pos_not_hurwitz`).
-/

@[expose] public section

namespace Papers.arxiv_2411_10105

open Filter Matrix Polynomial Set Topology

/-! ### 1. Linearized Jacobian Matrix & Characteristic Polynomial -/

section JacobianAndCharpoly

/-- Planar slow-flow vector field `(A, ψ) ↦ (F₁(A, ψ), F₂(A, ψ))` on `Fin 2 → ℝ`. -/
noncomputable def slowFlowVec (Λ Γ h g β ζ σ τ₀ : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![slowFlowF1 Γ h g β (u 0) (u 1), slowFlowF2 Λ h g β ζ σ τ₀ (u 0) (u 1)]

theorem slowFlowVec_def (Λ Γ h g β ζ σ τ₀ : ℝ) (u : Fin 2 → ℝ) :
    slowFlowVec Λ Γ h g β ζ σ τ₀ u =
      ![slowFlowF1 Γ h g β (u 0) (u 1), slowFlowF2 Λ h g β ζ σ τ₀ (u 0) (u 1)] := rfl

@[simp, grind =]
theorem slowFlowVec_zero (Λ Γ h g β ζ σ τ₀ : ℝ) (u : Fin 2 → ℝ) :
    slowFlowVec Λ Γ h g β ζ σ τ₀ u 0 = slowFlowF1 Γ h g β (u 0) (u 1) := rfl

@[simp, grind =]
theorem slowFlowVec_one (Λ Γ h g β ζ σ τ₀ : ℝ) (u : Fin 2 → ℝ) :
    slowFlowVec Λ Γ h g β ζ σ τ₀ u 1 = slowFlowF2 Λ h g β ζ σ τ₀ (u 0) (u 1) := rfl

/-- Linearized `2 × 2` Jacobian matrix `J` of the slow-flow vector field at `(Â, ψhat)`:
`[[-Γ/2 + (h/4) sin(2 ψhat) + (g/2) sin β,  (h Â / 2) cos(2 ψhat)],`
` [-(3 Λ Â / 4),                           -(h/2) sin(2 ψhat)]]`. -/
noncomputable def slowFlowJacobian (Λ Γ h g β Ahat ψhat : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -Γ / 2 + h / 4 * Real.sin (2 * ψhat) + g / 2 * Real.sin β
    | 0, 1 => h * Ahat / 2 * Real.cos (2 * ψhat)
    | 1, 0 => -3 * Λ * Ahat / 4
    | 1, 1 => -h / 2 * Real.sin (2 * ψhat)

theorem slowFlowJacobian_def (Λ Γ h g β Ahat ψhat : ℝ) :
    slowFlowJacobian Λ Γ h g β Ahat ψhat =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => -Γ / 2 + h / 4 * Real.sin (2 * ψhat) + g / 2 * Real.sin β
        | 0, 1 => h * Ahat / 2 * Real.cos (2 * ψhat)
        | 1, 0 => -3 * Λ * Ahat / 4
        | 1, 1 => -h / 2 * Real.sin (2 * ψhat) := rfl

@[simp, grind =]
theorem slowFlowJacobian_zero_zero (Λ Γ h g β Ahat ψhat : ℝ) :
    slowFlowJacobian Λ Γ h g β Ahat ψhat 0 0 =
      -Γ / 2 + h / 4 * Real.sin (2 * ψhat) + g / 2 * Real.sin β := rfl

@[simp, grind =]
theorem slowFlowJacobian_zero_one (Λ Γ h g β Ahat ψhat : ℝ) :
    slowFlowJacobian Λ Γ h g β Ahat ψhat 0 1 = h * Ahat / 2 * Real.cos (2 * ψhat) := rfl

@[simp, grind =]
theorem slowFlowJacobian_one_zero (Λ Γ h g β Ahat ψhat : ℝ) :
    slowFlowJacobian Λ Γ h g β Ahat ψhat 1 0 = -3 * Λ * Ahat / 4 := rfl

@[simp, grind =]
theorem slowFlowJacobian_one_one (Λ Γ h g β Ahat ψhat : ℝ) :
    slowFlowJacobian Λ Γ h g β Ahat ψhat 1 1 = -h / 2 * Real.sin (2 * ψhat) := rfl

/-- Fréchet differentiability of `slowFlowVec` at `![Â, ψhat]` with derivative given by
`slowFlowJacobian Λ Γ h g β Â ψhat`. -/
theorem hasFDerivAt_slowFlowVec (Λ Γ h g β ζ σ τ₀ Ahat ψhat : ℝ) :
    HasFDerivAt (slowFlowVec Λ Γ h g β ζ σ τ₀)
      (slowFlowJacobian Λ Γ h g β Ahat ψhat).mulVecLin.toContinuousLinearMap ![Ahat, ψhat] := by
  have hpi :
      HasFDerivAt (fun u : Fin 2 → ℝ ↦
          fun i : Fin 2 ↦ slowFlowVec Λ Γ h g β ζ σ τ₀ u i)
        (ContinuousLinearMap.pi fun i : Fin 2 ↦
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i |>.comp
            ((slowFlowJacobian Λ Γ h g β Ahat ψhat).mulVecLin.toContinuousLinearMap))
        ![Ahat, ψhat] := by
    rw [hasFDerivAt_pi]
    intro i
    let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
    let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
    have hp0 : HasFDerivAt (fun u : Fin 2 → ℝ ↦ u 0) p0 ![Ahat, ψhat] :=
      p0.hasFDerivAt
    have hp1 : HasFDerivAt (fun u : Fin 2 → ℝ ↦ u 1) p1 ![Ahat, ψhat] :=
      p1.hasFDerivAt
    fin_cases i
    · have h2u1 : HasFDerivAt (fun u : Fin 2 → ℝ ↦ 2 * u 1) ((2 : ℝ) • p1) ![Ahat, ψhat] :=
        hp1.const_mul 2
      have hsin : HasFDerivAt (fun u : Fin 2 → ℝ ↦ Real.sin (2 * u 1))
          (Real.cos (2 * ψhat) • ((2 : ℝ) • p1)) ![Ahat, ψhat] := by
        have hcomp :
            HasFDerivAt (Real.sin ∘ fun u : Fin 2 → ℝ ↦ 2 * u 1)
              (Real.cos (2 * ψhat) • ((2 : ℝ) • p1)) ![Ahat, ψhat] :=
          (Real.hasDerivAt_sin (2 * ψhat)).comp_hasFDerivAt ![Ahat, ψhat] h2u1
        exact hcomp
      have h1 : HasFDerivAt (fun u : Fin 2 → ℝ ↦ -Γ * u 0 / 2)
          ((-Γ / 2) • p0) ![Ahat, ψhat] := by
        have hm := hp0.const_mul (-Γ / 2)
        convert hm using 1
        ext u
        ring
      have h2 : HasFDerivAt (fun u : Fin 2 → ℝ ↦ h * u 0 / 4 * Real.sin (2 * u 1))
          ((h * Ahat / 4) • (Real.cos (2 * ψhat) • ((2 : ℝ) • p1)) +
            Real.sin (2 * ψhat) • ((h / 4) • p0)) ![Ahat, ψhat] := by
        have h0' : HasFDerivAt (fun u : Fin 2 → ℝ ↦ h * u 0 / 4)
            ((h / 4) • p0) ![Ahat, ψhat] := by
          have hm := hp0.const_mul (h / 4)
          convert hm using 1
          ext u
          ring
        convert h0'.mul hsin using 1
        simp [Matrix.cons_val_zero, Matrix.cons_val_one]
      have h3 : HasFDerivAt (fun u : Fin 2 → ℝ ↦ g * u 0 / 2 * Real.sin β)
          ((g / 2 * Real.sin β) • p0) ![Ahat, ψhat] := by
        have hm := hp0.const_mul (g / 2 * Real.sin β)
        convert hm using 1
        ext u
        ring
      convert (h1.add h2).add h3 using 1
      · ext u
        rfl
      · ext v
        change ((slowFlowJacobian Λ Γ h g β Ahat ψhat).mulVecLin v) 0 = _
        simp only [mulVecLin_apply, mulVec, dotProduct, Fin.sum_univ_two,
          slowFlowJacobian_zero_zero, slowFlowJacobian_zero_one, FunLike.coe_smul,
          Pi.smul_apply, add_apply, smul_eq_mul, ContinuousLinearMap.proj_apply, p0, p1]
        ring
    · have h2u1 : HasFDerivAt (fun u : Fin 2 → ℝ ↦ 2 * u 1) ((2 : ℝ) • p1) ![Ahat, ψhat] :=
        hp1.const_mul 2
      have hcos : HasFDerivAt (fun u : Fin 2 → ℝ ↦ Real.cos (2 * u 1))
          ((-Real.sin (2 * ψhat)) • ((2 : ℝ) • p1)) ![Ahat, ψhat] := by
        have hcomp :
            HasFDerivAt (Real.cos ∘ fun u : Fin 2 → ℝ ↦ 2 * u 1)
              ((-Real.sin (2 * ψhat)) • ((2 : ℝ) • p1)) ![Ahat, ψhat] :=
          (Real.hasDerivAt_cos (2 * ψhat)).comp_hasFDerivAt ![Ahat, ψhat] h2u1
        exact hcomp
      have hsq : HasFDerivAt (fun u : Fin 2 → ℝ ↦ u 0 ^ 2)
          ((2 * Ahat) • p0) ![Ahat, ψhat] := by
        convert hp0.pow 2 using 2
        simp
      have h1 : HasFDerivAt (fun u : Fin 2 → ℝ ↦ ζ * τ₀ - 3 * Λ * u 0 ^ 2 / 8 - σ / 2)
          ((-3 * Λ / 8) • ((2 * Ahat) • p0)) ![Ahat, ψhat] := by
        have h1a := (hsq.const_mul (-3 * Λ / 8)).add_const (ζ * τ₀ - σ / 2)
        convert h1a using 1
        ext u
        ring
      have h2 : HasFDerivAt (fun u : Fin 2 → ℝ ↦ h / 4 * Real.cos (2 * u 1))
          ((h / 4) • ((-Real.sin (2 * ψhat)) • ((2 : ℝ) • p1))) ![Ahat, ψhat] :=
        hcos.const_mul (h / 4)
      convert (h1.add h2).add_const (g / 2 * Real.cos β) using 1
      · ext u
        rfl
      · ext v
        change ((slowFlowJacobian Λ Γ h g β Ahat ψhat).mulVecLin v) 1 = _
        simp only [mulVecLin_apply, mulVec, dotProduct, Fin.sum_univ_two,
          slowFlowJacobian_one_zero, slowFlowJacobian_one_one, FunLike.coe_smul,
          Pi.smul_apply, add_apply, smul_eq_mul, ContinuousLinearMap.proj_apply, p0, p1]
        ring
  convert hpi using 1
  ext v i
  simp

/-- Explicit trace formula for `slowFlowJacobian`:
`tr(J) = -Γ / 2 - (h / 4) sin(2 ψhat) + (g / 2) sin β`. -/
theorem slowFlowJacobian_trace (Λ Γ h g β Ahat ψhat : ℝ) :
    (slowFlowJacobian Λ Γ h g β Ahat ψhat).trace =
      -Γ / 2 - h / 4 * Real.sin (2 * ψhat) + g / 2 * Real.sin β := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two,
    slowFlowJacobian_zero_zero, slowFlowJacobian_one_one]
  ring

/-- Explicit determinant formula for `slowFlowJacobian`:
`det(J) = (h / 2) sin(2 ψhat) (Γ / 2 - (h / 4) sin(2 ψhat) - (g / 2) sin β) +`
`(3 / 8) Λ h Â² cos(2 ψhat)`. -/
theorem slowFlowJacobian_det (Λ Γ h g β Ahat ψhat : ℝ) :
    (slowFlowJacobian Λ Γ h g β Ahat ψhat).det =
      h / 2 * Real.sin (2 * ψhat) *
        (Γ / 2 - h / 4 * Real.sin (2 * ψhat) - g / 2 * Real.sin β) +
      3 / 8 * Λ * h * Ahat ^ 2 * Real.cos (2 * ψhat) := by
  rw [Matrix.det_fin_two]
  simp only [slowFlowJacobian_zero_zero, slowFlowJacobian_zero_one,
    slowFlowJacobian_one_zero, slowFlowJacobian_one_one]
  ring

/-- Characteristic polynomial evaluation of `slowFlowJacobian`:
`charpoly(J).eval s = s ^ 2 - tr(J) * s + det(J)`. -/
theorem slowFlowJacobian_charpoly_eval (Λ Γ h g β Ahat ψhat s : ℝ) :
    (slowFlowJacobian Λ Γ h g β Ahat ψhat).charpoly.eval s =
      s ^ 2 - (slowFlowJacobian Λ Γ h g β Ahat ψhat).trace * s +
        (slowFlowJacobian Λ Γ h g β Ahat ψhat).det := by
  rw [Matrix.charpoly_fin_two]
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]

end JacobianAndCharpoly

/-! ### 2. Fixed-Point Simplification and Routh–Hurwitz Stability -/

section FixedPointStability

/-- At any nontrivial (`Â ≠ 0`) quasi-steady fixed point, the Jacobian trace simplifies to
`tr(J) = -Γ + g sin β`. -/
theorem IsQuasiSteadyFixedPoint.jacobian_trace_eq
    {Λ Γ h g β ζ σ τ₀ Ahat ψhat : ℝ}
    (hfp : IsQuasiSteadyFixedPoint Λ Γ h g β ζ σ τ₀ Ahat ψhat) (hA : Ahat ≠ 0) :
    (slowFlowJacobian Λ Γ h g β Ahat ψhat).trace = -Γ + g * Real.sin β := by
  have hsin := hfp.quarter_h_mul_sin_eq hA
  rw [slowFlowJacobian_trace]
  linarith

/-- In physical parameters (`Γ = γ / ω`, `g = k / ω²`, `β = ω βbar`, `ω ≠ 0`), the Jacobian
trace at a nontrivial quasi-steady fixed point is `(k sin(ω βbar) - ω γ) / ω²`. -/
theorem IsQuasiSteadyFixedPoint.jacobian_trace_physical_eq
    {γ ω α h k βbar μ σ τ₀ Ahat ψhat : ℝ} (hω : ω ≠ 0) (hA : Ahat ≠ 0)
    (hfp : IsQuasiSteadyFixedPoint (α / ω ^ 2) (γ / ω) h (k / ω ^ 2) (ω * βbar)
      (μ / ω ^ 2) σ τ₀ Ahat ψhat) :
    (slowFlowJacobian (α / ω ^ 2) (γ / ω) h (k / ω ^ 2) (ω * βbar) Ahat ψhat).trace =
      (k * Real.sin (ω * βbar) - ω * γ) / ω ^ 2 := by
  have hω2 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  rw [hfp.jacobian_trace_eq hA]
  field_simp [hω, hω2]
  ring

/-- At any nontrivial (`Â ≠ 0`) quasi-steady fixed point, the first bracket of `det(J)` vanishes,
simplifying the determinant to `det(J) = (3 / 8) Λ h Â² cos(2 ψhat)`. -/
theorem IsQuasiSteadyFixedPoint.jacobian_det_eq
    {Λ Γ h g β ζ σ τ₀ Ahat ψhat : ℝ}
    (hfp : IsQuasiSteadyFixedPoint Λ Γ h g β ζ σ τ₀ Ahat ψhat) (hA : Ahat ≠ 0) :
    (slowFlowJacobian Λ Γ h g β Ahat ψhat).det =
      3 / 8 * Λ * h * Ahat ^ 2 * Real.cos (2 * ψhat) := by
  have hsin := hfp.quarter_h_mul_sin_eq hA
  rw [slowFlowJacobian_det]
  have hzero : Γ / 2 - h / 4 * Real.sin (2 * ψhat) - g / 2 * Real.sin β = 0 := by linarith
  rw [hzero]
  ring

/-- Routh–Hurwitz criterion at a nontrivial quasi-steady fixed point: `slowFlowJacobian` is
Hurwitz stable (all eigenvalues have strictly negative real part) if and only if
`tr(J) = -Γ + g sin β < 0` and `det(J) = (3 / 8) Λ h Â² cos(2 ψhat) > 0`. -/
theorem IsQuasiSteadyFixedPoint.isHurwitzStable_jacobian_iff
    {Λ Γ h g β ζ σ τ₀ Ahat ψhat : ℝ}
    (hfp : IsQuasiSteadyFixedPoint Λ Γ h g β ζ σ τ₀ Ahat ψhat) (hA : Ahat ≠ 0) :
    (slowFlowJacobian Λ Γ h g β Ahat ψhat).IsHurwitzStable ↔
      -Γ + g * Real.sin β < 0 ∧ 0 < 3 / 8 * Λ * h * Ahat ^ 2 * Real.cos (2 * ψhat) := by
  rw [Matrix.isHurwitzStable_fin_two_iff, hfp.jacobian_trace_eq hA, hfp.jacobian_det_eq hA]

/-- Local asymptotic stability of a quasi-steady fixed point: if `Â ≠ 0`, `-Γ + g sin β < 0`, and
`0 < (3 / 8) Λ h Â² cos(2 ψhat)`, then `![Â, ψhat]` is a locally asymptotically stable
equilibrium of `slowFlowVec Λ Γ h g β ζ σ τ₀`. -/
theorem IsQuasiSteadyFixedPoint.isLocallyAsymptoticallyStable
    {Λ Γ h g β ζ σ τ₀ Ahat ψhat : ℝ}
    (hfp : IsQuasiSteadyFixedPoint Λ Γ h g β ζ σ τ₀ Ahat ψhat) (hA : Ahat ≠ 0)
    (htr : -Γ + g * Real.sin β < 0)
    (hdet : 0 < 3 / 8 * Λ * h * Ahat ^ 2 * Real.cos (2 * ψhat)) :
    ODE.IsLocallyAsymptoticallyStable (slowFlowVec Λ Γ h g β ζ σ τ₀) ![Ahat, ψhat] := by
  have hf0 : slowFlowVec Λ Γ h g β ζ σ τ₀ ![Ahat, ψhat] = 0 := by
    ext i
    fin_cases i
    · simpa [slowFlowVec_zero] using hfp.1
    · simpa [slowFlowVec_one] using hfp.2
  refine ODE.isLocallyAsymptoticallyStable_finTwo_of_hasFDerivAt_hurwitz
    hf0 (hasFDerivAt_slowFlowVec Λ Γ h g β ζ σ τ₀ Ahat ψhat) ?_ ?_
  · rwa [hfp.jacobian_trace_eq hA]
  · rwa [hfp.jacobian_det_eq hA]

/-- Non-degenerate counterexample refuting both the reversed characteristic-polynomial trace sign
`s ^ 2 + tr(J) * s + det(J)` and the stability criterion `tr(J) > 0 ∧ det(J) > 0`: at the
nontrivial quasi-steady fixed point `(Â, ψhat) = (1, -π / 12)` with strictly positive parameters
`Λ = 1, Γ = 1, h = 1 / 5, g = 21 / 10, β = π / 6, ζ = 1, τ₀ = 1, σ = 5 / 4 + 11 * √3 / 10`,
the Jacobian has `tr(J) = 1 / 20 > 0`, `det(J) = 3 * √3 / 80 > 0`,
`charpoly(J).eval 1 ≠ 1 ^ 2 + J.trace * 1 + J.det`, and `¬ J.IsHurwitzStable`. -/
theorem errata_trace_pos_not_hurwitz :
    let σ : ℝ := 5 / 4 + 11 * Real.sqrt 3 / 10
    let J := slowFlowJacobian 1 1 (1 / 5) (21 / 10) (Real.pi / 6) 1 (-(Real.pi / 12))
    IsQuasiSteadyFixedPoint 1 1 (1 / 5) (21 / 10) (Real.pi / 6) 1 σ 1 1 (-(Real.pi / 12)) ∧
      0 < J.trace ∧ 0 < J.det ∧
      J.charpoly.eval 1 ≠ 1 ^ 2 + J.trace * 1 + J.det ∧
      ¬ J.IsHurwitzStable := by
  dsimp only
  have h2psi : 2 * -(Real.pi / 12) = -(Real.pi / 6) := by ring
  have hsin2 : Real.sin (2 * -(Real.pi / 12)) = -(1 / 2) := by
    rw [h2psi, Real.sin_neg, Real.sin_pi_div_six]
  have hcos2 : Real.cos (2 * -(Real.pi / 12)) = Real.sqrt 3 / 2 := by
    rw [h2psi, Real.cos_neg, Real.cos_pi_div_six]
  have hfp : IsQuasiSteadyFixedPoint 1 1 (1 / 5) (21 / 10) (Real.pi / 6) 1
      (5 / 4 + 11 * Real.sqrt 3 / 10) 1 1 (-(Real.pi / 12)) := by
    rw [isQuasiSteadyFixedPoint_iff, slowFlowF1_def, slowFlowF2_def]
    rw [hsin2, hcos2, Real.sin_pi_div_six, Real.cos_pi_div_six]
    constructor <;> ring
  have htr :
      (slowFlowJacobian 1 1 (1 / 5) (21 / 10) (Real.pi / 6) 1 (-(Real.pi / 12))).trace =
        1 / 20 := by
    rw [hfp.jacobian_trace_eq one_ne_zero, Real.sin_pi_div_six]
    norm_num
  refine ⟨hfp, ?_, ?_, ?_, ?_⟩
  · rw [htr]
    norm_num
  · rw [hfp.jacobian_det_eq one_ne_zero, hcos2]
    positivity
  · rw [slowFlowJacobian_charpoly_eval, htr]
    intro heq
    linarith
  · rw [hfp.isHurwitzStable_jacobian_iff one_ne_zero, Real.sin_pi_div_six]
    norm_num

end FixedPointStability

/-! ### 3. Critical Delay Strength `k_th` and Critical Delay Time `βbar_th` -/

section CriticalDelayThresholds

/-- Critical delay strength threshold `k_th = γ * ω / sin(ω * βbar)`. -/
noncomputable def criticalDelayStrength (γ ω βbar : ℝ) : ℝ :=
  γ * ω / Real.sin (ω * βbar)

theorem criticalDelayStrength_def (γ ω βbar : ℝ) :
    criticalDelayStrength γ ω βbar = γ * ω / Real.sin (ω * βbar) := rfl

/-- Critical delay time threshold `βbar_th = (1 / ω) * arcsin(γ * ω / k)`. -/
noncomputable def criticalDelayTime (γ ω k : ℝ) : ℝ :=
  (1 / ω) * Real.arcsin (γ * ω / k)

theorem criticalDelayTime_def (γ ω k : ℝ) :
    criticalDelayTime γ ω k = (1 / ω) * Real.arcsin (γ * ω / k) := rfl

/-- Critical delay strength theorem: at a nontrivial quasi-steady fixed point (`Â ≠ 0`,
`ω ≠ 0`, `sin(ω βbar) ≠ 0`), the Jacobian trace vanishes if and only if
`k = criticalDelayStrength γ ω βbar`. -/
theorem IsQuasiSteadyFixedPoint.jacobian_trace_eq_zero_iff
    {γ ω α h k βbar μ σ τ₀ Ahat ψhat : ℝ}
    (hω : ω ≠ 0) (hsin : Real.sin (ω * βbar) ≠ 0) (hA : Ahat ≠ 0)
    (hfp : IsQuasiSteadyFixedPoint (α / ω ^ 2) (γ / ω) h (k / ω ^ 2) (ω * βbar)
      (μ / ω ^ 2) σ τ₀ Ahat ψhat) :
    (slowFlowJacobian (α / ω ^ 2) (γ / ω) h (k / ω ^ 2) (ω * βbar) Ahat ψhat).trace = 0 ↔
      k = criticalDelayStrength γ ω βbar := by
  have hω2 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  rw [hfp.jacobian_trace_physical_eq hω hA, div_eq_zero_iff, or_iff_left hω2, sub_eq_zero]
  unfold criticalDelayStrength
  rw [mul_comm ω γ]
  exact (eq_div_iff hsin).symm

/-- Above the critical delay strength (`k > k_th`, when `sin(ω βbar) > 0`), the Jacobian trace is
strictly positive (`tr(J) > 0`), corresponding to the sustained autoresonant growth regime. -/
theorem IsQuasiSteadyFixedPoint.jacobian_trace_pos_iff
    {γ ω α h k βbar μ σ τ₀ Ahat ψhat : ℝ}
    (hω : ω ≠ 0) (hsin : 0 < Real.sin (ω * βbar)) (hA : Ahat ≠ 0)
    (hfp : IsQuasiSteadyFixedPoint (α / ω ^ 2) (γ / ω) h (k / ω ^ 2) (ω * βbar)
      (μ / ω ^ 2) σ τ₀ Ahat ψhat) :
    0 < (slowFlowJacobian (α / ω ^ 2) (γ / ω) h (k / ω ^ 2) (ω * βbar) Ahat ψhat).trace ↔
      criticalDelayStrength γ ω βbar < k := by
  have hω2 : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
  rw [hfp.jacobian_trace_physical_eq hω hA, div_pos_iff_of_pos_right hω2, sub_pos]
  unfold criticalDelayStrength
  rw [mul_comm ω γ]
  exact (div_lt_iff₀ hsin).symm

/-- Below the critical delay strength (`k < k_th`, when `sin(ω βbar) > 0`), the Jacobian trace is
strictly negative (`tr(J) < 0`). -/
theorem IsQuasiSteadyFixedPoint.jacobian_trace_neg_iff
    {γ ω α h k βbar μ σ τ₀ Ahat ψhat : ℝ}
    (hω : ω ≠ 0) (hsin : 0 < Real.sin (ω * βbar)) (hA : Ahat ≠ 0)
    (hfp : IsQuasiSteadyFixedPoint (α / ω ^ 2) (γ / ω) h (k / ω ^ 2) (ω * βbar)
      (μ / ω ^ 2) σ τ₀ Ahat ψhat) :
    (slowFlowJacobian (α / ω ^ 2) (γ / ω) h (k / ω ^ 2) (ω * βbar) Ahat ψhat).trace < 0 ↔
      k < criticalDelayStrength γ ω βbar := by
  have hω2 : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
  rw [hfp.jacobian_trace_physical_eq hω hA]
  have hdiv : (k * Real.sin (ω * βbar) - ω * γ) / ω ^ 2 < 0 ↔
      k * Real.sin (ω * βbar) - ω * γ < 0 := by
    constructor
    · intro hlt
      by_contra hge
      rw [not_lt] at hge
      exact not_lt.mpr (div_nonneg hge hω2.le) hlt
    · intro hlt
      exact div_neg_of_neg_of_pos hlt hω2
  rw [hdiv, sub_neg]
  unfold criticalDelayStrength
  rw [mul_comm ω γ]
  exact (lt_div_iff₀ hsin).symm

/-- Critical delay time inversion: for `0 < ω`, `γ ≠ 0`, `k ≠ 0`, `|γ * ω / k| ≤ 1`,
`sin(ω βbar) ≠ 0`, and principal-branch phase `ω βbar ∈ [-π / 2, π / 2]`,
`βbar = criticalDelayTime γ ω k` holds if and only if `k = criticalDelayStrength γ ω βbar`. -/
theorem criticalDelayTime_eq_iff_criticalDelayStrength_eq
    {γ ω k βbar : ℝ} (hγ : γ ≠ 0) (hω : 0 < ω) (hk : k ≠ 0) (hsin : Real.sin (ω * βbar) ≠ 0)
    (hrange : -1 ≤ γ * ω / k ∧ γ * ω / k ≤ 1)
    (hlo : -(Real.pi / 2) ≤ ω * βbar) (hhi : ω * βbar ≤ Real.pi / 2) :
    βbar = criticalDelayTime γ ω k ↔ k = criticalDelayStrength γ ω βbar := by
  unfold criticalDelayTime criticalDelayStrength
  constructor
  · intro hβ
    have hmul : ω * βbar = Real.arcsin (γ * ω / k) := by
      calc
        ω * βbar = ω * ((1 / ω) * Real.arcsin (γ * ω / k)) := by rw [hβ]
        _ = Real.arcsin (γ * ω / k) := by field_simp [hω.ne']
    have hsin_eq : Real.sin (ω * βbar) = γ * ω / k := by
      rw [hmul, Real.sin_arcsin hrange.1 hrange.2]
    rw [hsin_eq]
    field_simp [hγ, hω.ne', hk, hsin]
  · intro hk_eq
    have hratio : γ * ω / k = Real.sin (ω * βbar) := by
      rw [hk_eq]
      field_simp [hγ, hω.ne', hsin]
    rw [hratio, Real.arcsin_sin hlo hhi]
    field_simp [hω.ne']

/-- Inverse monotonicity of critical delay time: for `0 < γ` and `0 < ω`,
`k ↦ criticalDelayTime γ ω k` is strictly decreasing on `[γ * ω, ∞)`. -/
theorem criticalDelayTime_strictAntiOn {γ ω : ℝ} (hγ : 0 < γ) (hω : 0 < ω) :
    StrictAntiOn (criticalDelayTime γ ω) (Ici (γ * ω)) := by
  intro k₁ hk₁ k₂ hk₂ hlt
  have hγω : 0 < γ * ω := mul_pos hγ hω
  have hk₁_pos : 0 < k₁ := lt_of_lt_of_le hγω hk₁
  have hk₂_pos : 0 < k₂ := lt_trans hk₁_pos hlt
  have hdiv : γ * ω / k₂ < γ * ω / k₁ := div_lt_div_of_pos_left hγω hk₁_pos hlt
  have hge : -1 ≤ γ * ω / k₂ := by
    have hpos : 0 < γ * ω / k₂ := div_pos hγω hk₂_pos
    linarith
  have hle : γ * ω / k₁ ≤ 1 := (div_le_one hk₁_pos).mpr hk₁
  have harc : Real.arcsin (γ * ω / k₂) < Real.arcsin (γ * ω / k₁) :=
    Real.arcsin_lt_arcsin hge hdiv hle
  unfold criticalDelayTime
  exact mul_lt_mul_of_pos_left harc (one_div_pos.mpr hω)

/-- Benchmark verification: for `γ = 0.002`, `ω = 0.5`, and `βbar = 0.1`,
`k_th = 0.001 / sin(0.05)` satisfies `0.02 < k_th < 0.02001`. -/
theorem benchmark_criticalDelayStrength_beta_01 :
    (0.02 : ℝ) < criticalDelayStrength 0.002 0.5 0.1 ∧
      criticalDelayStrength 0.002 0.5 0.1 < 0.02001 := by
  unfold criticalDelayStrength
  have harg : (0.5 : ℝ) * 0.1 = 0.05 := by norm_num
  rw [harg]
  have hnum : (0.002 : ℝ) * 0.5 = 0.001 := by norm_num
  rw [hnum]
  have hsin_pos : 0 < Real.sin 0.05 :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hsin_lt : Real.sin 0.05 < 0.05 := Real.sin_lt (by norm_num)
  have hsin_gt : (0.05 : ℝ) - 0.05 ^ 3 / 6 < Real.sin 0.05 :=
    Real.sin_gt_sub_cube (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hsin_pos]
    linarith
  · rw [div_lt_iff₀ hsin_pos]
    linarith

/-- Benchmark verification: for `γ = 0.002`, `ω = 0.5`, and `βbar = 0.3`,
`k_th = 0.001 / sin(0.15)` satisfies `0.00666 < k_th < 0.0067`. -/
theorem benchmark_criticalDelayStrength_beta_03 :
    (0.00666 : ℝ) < criticalDelayStrength 0.002 0.5 0.3 ∧
      criticalDelayStrength 0.002 0.5 0.3 < 0.0067 := by
  unfold criticalDelayStrength
  have harg : (0.5 : ℝ) * 0.3 = 0.15 := by norm_num
  rw [harg]
  have hnum : (0.002 : ℝ) * 0.5 = 0.001 := by norm_num
  rw [hnum]
  have hsin_pos : 0 < Real.sin 0.15 :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hsin_lt : Real.sin 0.15 < 0.15 := Real.sin_lt (by norm_num)
  have hsin_gt : (0.15 : ℝ) - 0.15 ^ 3 / 6 < Real.sin 0.15 :=
    Real.sin_gt_sub_cube (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hsin_pos]
    linarith
  · rw [div_lt_iff₀ hsin_pos]
    linarith

end CriticalDelayThresholds

end Papers.arxiv_2411_10105
