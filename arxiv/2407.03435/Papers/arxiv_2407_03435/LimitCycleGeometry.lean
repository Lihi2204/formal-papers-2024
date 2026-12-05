module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ríos-Monje, C. A. Plata, D.
   Guéry-Odelin, A. Prados, "Optimal synchronisation to a limit cycle", arXiv:2407.03435,
   https://arxiv.org/abs/2407.03435v2, DOI: https://doi.org/10.1063/5.0227287. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03435.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Limit-Cycle Geometry, Small-Damping Slow Flow, and Liénard Witness

Geometric and dynamical properties of autonomous Liénard limit cycles for `arXiv:2407.03435`:

1. **Small-damping van der Pol slow-flow and energetic analysis**:
   amplitude envelope `slowFlowAmp`, relaxation bound `Real.exp (-4) < 0.02`, repaired initial
   phase `repairedInitPhi`, and circular-orbit dissipative work selection at `A = 2`.
2. **General `ODE.IsLienard` limit-cycle geometry**: orbit compactness, amplitude attainment,
   `limitCycleMinAmp γ < 0 < limitCycleMaxAmp γ`, symmetric bounds `xmin = -xmax`, dissipative
   separation `b < a < max xmax (-xmin)` (and `b < a < xmax` for symmetric cycles), exact
   zero-velocity characterization `γ t 1 = 0 ↔ γ t 0 = xmax ∨ γ t 0 = xmin`, and upper/lower
   branches `A_f, A'_f`.
3. **Explicit polynomial `ODE.IsLienard` symmetric limit-cycle witness**: `μ = 1`,
   `h = ODE.vanDerPolDamping`, `witnessPotential x = x^2/2 - x^4/16 + x^6/96`, and an explicit
   algebraic limit cycle with `limitCycleMaxAmp witnessOrbit = 2` proving joint satisfiability
   of `ODE.IsLienard`, `HasUniquePositiveRoot`, and `IsSymmLienardLimitCycle`.

## Main declarations

* `Papers.arxiv_2407_03435.slowFlowAmp`, `repairedInitPhi`, `circOrbit`,
  `nonConservativeWork_circOrbit`.
* `Papers.arxiv_2407_03435.isCompact_range_of_isLienardLimitCycle`,
  `limitCycleMaxAmp_pos`, `limitCycleMinAmp_neg`, `limitCycleMinAmp_eq_neg_maxAmp`.
* `Papers.arxiv_2407_03435.dampingZero_gt_root`, `lienardDampingZero_lt_max_abs`,
  `root_lt_limitCycleMaxAmp_of_symm`.
* `Papers.arxiv_2407_03435.vel_eq_zero_iff_extremal`, `vel_eq_zero_iff_symm_extremal`,
  `exists_upper_branch_of_mem_Icc`, `exists_lower_branch_of_mem_Icc`.
* `Papers.arxiv_2407_03435.witnessPotential`, `isLienard_witness`, `witnessTimeMap`,
  `witnessHalfPeriod`, `witnessTheta`, `witnessOrbit`, `isSymmLienardLimitCycle_witness`,
  `limitCycleMaxAmp_witness`, `witness_joint_satisfiability`.

## Source correspondence

* `RPGyP24-Chaos-v2.tex` (`arXiv:2407.03435`):
  - Section 2 (`\label{sec:model-basic-eqs}`, lines 216–248): `\eqref{eq:vdP-x(t)-small-mu}`,
    `\eqref{eq:xlc-max-0}`, relaxation time estimate `e^{-4} \simeq 0.02`, circular orbit argument.
  - Section 3.3 (`\label{sec:transvers-cond-var-endpoint}`, lines 387–395): `\ref{item1}` (`T1`).
  - Section 3.4 (line 463): upper and lower limit-cycle branches (`A_f, A'_f`, Fig. 4).
  - Section 4.1 (`\label{sec:lienard-eq}`, lines 500–515, 590–599): `\ref{item1-lienard}` (`MT1`).

## Formalization Notes

* Line 229 of `RPGyP24-Chaos-v2.tex` prints `\phi_0 = \arctan(x_{20} / x_{10})` alongside
  `x_2(t) \sim -r_0 \sin(t + \phi_0)`, which gives `-x_{20}` at `t = 0` for `x_{10} > 0`.
  `repairedInitPhi x₁₀ x₂₀ := -Real.arctan (x₂₀ / x₁₀)` repairs the sign on `x₁₀ > 0`.
-/

public section

namespace Papers.arxiv_2407_03435

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Small-Damping Van der Pol Multiple-Scale & Energetic Analysis -/

section SmallDamping

/-- Multiple-scale amplitude envelope `r(t) = 2 / √(1 - ((r₀² - 4)/r₀²) e^{-μ t})` from
`\eqref{eq:vdP-x(t)-small-mu}`. -/
noncomputable def slowFlowAmp (r₀ μ t : ℝ) : ℝ :=
  2 / Real.sqrt (1 - ((r₀ ^ 2 - 4) / r₀ ^ 2) * Real.exp (-μ * t))

theorem slowFlowAmp_def (r₀ μ t : ℝ) :
    slowFlowAmp r₀ μ t = 2 / Real.sqrt (1 - ((r₀ ^ 2 - 4) / r₀ ^ 2) * Real.exp (-μ * t)) := by
  unfold slowFlowAmp; rfl

@[simp, grind =]
theorem slowFlowAmp_apply (r₀ μ t : ℝ) :
    slowFlowAmp r₀ μ t = 2 / Real.sqrt (1 - ((r₀ ^ 2 - 4) / r₀ ^ 2) * Real.exp (-μ * t)) := by
  unfold slowFlowAmp; rfl

/-- Positivity of the radicand in `slowFlowAmp` for `r₀ > 0`, `μ ≥ 0`, `t ≥ 0`. -/
theorem slowFlowAmp_radicand_pos {r₀ μ t : ℝ} (hr₀ : 0 < r₀) (hμ : 0 ≤ μ) (ht : 0 ≤ t) :
    0 < 1 - ((r₀ ^ 2 - 4) / r₀ ^ 2) * Real.exp (-μ * t) := by
  have he_le : Real.exp (-μ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hsplit : 1 - ((r₀ ^ 2 - 4) / r₀ ^ 2) * Real.exp (-μ * t) =
      (1 - Real.exp (-μ * t)) + (4 / r₀ ^ 2) * Real.exp (-μ * t) := by
    field_simp [hr₀.ne']; ring
  rw [hsplit]
  have h1 : 0 ≤ 1 - Real.exp (-μ * t) := sub_nonneg.mpr he_le
  have h2 : 0 < (4 / r₀ ^ 2) * Real.exp (-μ * t) := by positivity
  linarith

/-- Positivity of `slowFlowAmp r₀ μ t` for `r₀ > 0`, `μ ≥ 0`, `t ≥ 0`. -/
theorem slowFlowAmp_pos {r₀ μ t : ℝ} (hr₀ : 0 < r₀) (hμ : 0 ≤ μ) (ht : 0 ≤ t) :
    0 < slowFlowAmp r₀ μ t := by
  rw [slowFlowAmp_apply]
  exact div_pos two_pos (Real.sqrt_pos.mpr (slowFlowAmp_radicand_pos hr₀ hμ ht))

/-- Initial value `slowFlowAmp r₀ μ 0 = r₀` for `r₀ > 0`. -/
theorem slowFlowAmp_zero {r₀ : ℝ} (hr₀ : 0 < r₀) (μ : ℝ) : slowFlowAmp r₀ μ 0 = r₀ := by
  rw [slowFlowAmp_apply]
  have hrad : 1 - ((r₀ ^ 2 - 4) / r₀ ^ 2) * Real.exp (-μ * 0) = (2 / r₀) ^ 2 := by
    rw [mul_zero, Real.exp_zero, mul_one]; field_simp [hr₀.ne']; ring
  rw [hrad, Real.sqrt_sq (by positivity)]
  field_simp [hr₀.ne']

/-- Slow-flow ODE `r'(t) = (μ / 2) r(t) (1 - r(t)² / 4)` satisfied by `slowFlowAmp`. -/
theorem hasDerivAt_slowFlowAmp {r₀ μ t : ℝ} (hr₀ : 0 < r₀) (hμ : 0 ≤ μ) (ht : 0 ≤ t) :
    HasDerivAt (slowFlowAmp r₀ μ)
      ((μ / 2) * slowFlowAmp r₀ μ t * (1 - slowFlowAmp r₀ μ t ^ 2 / 4)) t := by
  let c : ℝ := (r₀ ^ 2 - 4) / r₀ ^ 2
  let u : ℝ → ℝ := fun s ↦ 1 - c * Real.exp (-μ * s)
  have hu_pos : 0 < u t := slowFlowAmp_radicand_pos hr₀ hμ ht
  have hexp_d : HasDerivAt (fun s ↦ Real.exp (-μ * s)) (-μ * Real.exp (-μ * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-μ)).exp
  have hu_d : HasDerivAt u (μ * c * Real.exp (-μ * t)) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub (hexp_d.const_mul c)).congr_deriv (by ring)
  have hsq_d : HasDerivAt (fun s ↦ Real.sqrt (u s))
      ((μ * c * Real.exp (-μ * t)) / (2 * Real.sqrt (u t))) t := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hu_d.sqrt hu_pos.ne'
  have hsqrt_pos : 0 < Real.sqrt (u t) := Real.sqrt_pos.mpr hu_pos
  have hdiv_d : HasDerivAt (fun s ↦ 2 / Real.sqrt (u s))
      (-2 * ((μ * c * Real.exp (-μ * t)) / (2 * Real.sqrt (u t))) / Real.sqrt (u t) ^ 2) t :=
    ((hasDerivAt_const t (2 : ℝ)).div hsq_d hsqrt_pos.ne').congr_deriv (by ring)
  have heq : slowFlowAmp r₀ μ = fun s ↦ 2 / Real.sqrt (u s) := funext (slowFlowAmp_apply r₀ μ)
  rw [heq]
  refine hdiv_d.congr_deriv ?_
  have hsq : Real.sqrt (u t) ^ 2 = u t := Real.sq_sqrt hu_pos.le
  have hcu : c * Real.exp (-(μ * t)) = 1 - u t := by dsimp [u]; rw [neg_mul]; ring
  have hcu' : μ * c * Real.exp (-(μ * t)) = μ * (1 - u t) := by rw [mul_assoc, hcu]
  change _ = μ / 2 * (2 / Real.sqrt (u t)) * (1 - (2 / Real.sqrt (u t)) ^ 2 / 4)
  field_simp [hsqrt_pos.ne', hu_pos.ne']
  rw [hsq, hcu']
  ring

/-- Asymptotic convergence `slowFlowAmp r₀ μ t → 2` as `t → ∞` (`\eqref{eq:xlc-max-0}`). -/
theorem tendsto_slowFlowAmp {r₀ μ : ℝ} (_hr₀ : 0 < r₀) (hμ : 0 < μ) :
    Tendsto (slowFlowAmp r₀ μ) atTop (𝓝 2) := by
  have heq : slowFlowAmp r₀ μ =
      fun t ↦ 2 / Real.sqrt (1 - ((r₀ ^ 2 - 4) / r₀ ^ 2) * Real.exp (-μ * t)) :=
    funext (slowFlowAmp_apply r₀ μ)
  rw [heq]
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-μ * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ))
  have hrad : Tendsto (fun t : ℝ ↦ 1 - ((r₀ ^ 2 - 4) / r₀ ^ 2) * Real.exp (-μ * t))
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hexp)
  have hsqrt : Tendsto (fun t : ℝ ↦ Real.sqrt (1 - ((r₀ ^ 2 - 4) / r₀ ^ 2) * Real.exp (-μ * t)))
      atTop (𝓝 1) := by
    simpa [Real.sqrt_one] using hrad.sqrt
  simpa only [Pi.div_def, div_one] using
    (tendsto_const_nhds (x := (2 : ℝ))).div hsqrt one_ne_zero

/-- Relaxation-time exponential estimate `e⁻⁴ < 0.02` at `t_R = 4 μ⁻¹` (Section 2). -/
theorem exp_neg_four_lt : Real.exp (-4) < 0.02 := by
  have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he4 : (50 : ℝ) < Real.exp 4 := by
    have hpow : (2.7 : ℝ) ^ 4 < Real.exp 1 ^ 4 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    have hexp4 : Real.exp 1 ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [show (50 : ℝ) < (2.7 : ℝ) ^ 4 by norm_num, hexp4]
  rw [Real.exp_neg]
  have hinv : (Real.exp 4)⁻¹ < (50 : ℝ)⁻¹ := inv_strictAnti₀ (by positivity) he4
  linarith [show (50 : ℝ)⁻¹ = (0.02 : ℝ) by norm_num]

/-- Repaired initial phase `φ₀ = -arctan(x₂₀ / x₁₀)` for `x₁₀ > 0` (Section 2, line 229). -/
noncomputable def repairedInitPhi (x₁₀ x₂₀ : ℝ) : ℝ :=
  -Real.arctan (x₂₀ / x₁₀)

theorem repairedInitPhi_def (x₁₀ x₂₀ : ℝ) :
    repairedInitPhi x₁₀ x₂₀ = -Real.arctan (x₂₀ / x₁₀) := by
  unfold repairedInitPhi; rfl

@[simp, grind =]
theorem repairedInitPhi_apply (x₁₀ x₂₀ : ℝ) :
    repairedInitPhi x₁₀ x₂₀ = -Real.arctan (x₂₀ / x₁₀) := by
  unfold repairedInitPhi; rfl

private lemma sqrt_one_add_div_sq {x₁₀ : ℝ} (hx₁₀ : 0 < x₁₀) (x₂₀ : ℝ) :
    Real.sqrt (1 + (x₂₀ / x₁₀) ^ 2) = Real.sqrt (x₁₀ ^ 2 + x₂₀ ^ 2) / x₁₀ := by
  have hrad : 1 + (x₂₀ / x₁₀) ^ 2 = (x₁₀ ^ 2 + x₂₀ ^ 2) / x₁₀ ^ 2 := by field_simp [hx₁₀.ne']
  rw [hrad, Real.sqrt_div (by positivity), Real.sqrt_sq hx₁₀.le]

/-- Initial position `r₀ cos φ₀ = x₁₀` for `x₁₀ > 0` under `repairedInitPhi`. -/
theorem cos_repairedInitPhi {x₁₀ : ℝ} (hx₁₀ : 0 < x₁₀) (x₂₀ : ℝ) :
    Real.sqrt (x₁₀ ^ 2 + x₂₀ ^ 2) * Real.cos (repairedInitPhi x₁₀ x₂₀) = x₁₀ := by
  rw [repairedInitPhi_apply, Real.cos_neg, Real.cos_arctan, sqrt_one_add_div_sq hx₁₀]
  have hr_pos : 0 < Real.sqrt (x₁₀ ^ 2 + x₂₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp [hr_pos.ne', hx₁₀.ne']

/-- Initial velocity `-r₀ sin φ₀ = x₂₀` for `x₁₀ > 0` under `repairedInitPhi`. -/
theorem neg_sin_repairedInitPhi {x₁₀ : ℝ} (hx₁₀ : 0 < x₁₀) (x₂₀ : ℝ) :
    -Real.sqrt (x₁₀ ^ 2 + x₂₀ ^ 2) * Real.sin (repairedInitPhi x₁₀ x₂₀) = x₂₀ := by
  rw [repairedInitPhi_apply, Real.sin_neg, Real.sin_arctan, sqrt_one_add_div_sq hx₁₀]
  have hr_pos : 0 < Real.sqrt (x₁₀ ^ 2 + x₂₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp [hr_pos.ne', hx₁₀.ne']

/-- Circular harmonic-oscillator trajectory `(A cos t, -A sin t)` of amplitude `A`. -/
noncomputable def circOrbit (A t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ODE.vec2 (A * Real.cos t) (-A * Real.sin t)

theorem circOrbit_def (A t : ℝ) :
    circOrbit A t = ODE.vec2 (A * Real.cos t) (-A * Real.sin t) := by
  unfold circOrbit; rfl

@[simp]
theorem circOrbit_zero_coord (A t : ℝ) : circOrbit A t 0 = A * Real.cos t := by
  rw [circOrbit_def, ODE.vec2_zero]

@[simp]
theorem circOrbit_one_coord (A t : ℝ) : circOrbit A t 1 = -A * Real.sin t := by
  rw [circOrbit_def, ODE.vec2_one]

/-- Exact non-conservative work over one period `2π` along `circOrbit A`:
`W_nc = μ π A² (A² / 4 - 1)`. -/
theorem nonConservativeWork_circOrbit (μ A : ℝ) :
    nonConservativeWork μ ODE.vanDerPolDamping (2 * Real.pi) (circOrbit A) =
      μ * Real.pi * A ^ 2 * (A ^ 2 / 4 - 1) := by
  rw [nonConservativeWork_apply]
  have hsin2 : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin t ^ 2 = Real.pi := by
    have hF : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun s ↦ s / 2 - Real.sin s * Real.cos s / 2) (Real.sin t ^ 2) t := fun t _ ↦ by
      have h1 := (hasDerivAt_id t).div_const 2
      have h2 := ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)).div_const 2
      refine (h1.sub h2).congr_deriv ?_
      linarith [Real.sin_sq_add_cos_sq t]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((Real.continuous_sin.pow 2).intervalIntegrable _ _)
    simp only [Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero] at hftc
    linarith
  have hsc2 : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t ^ 2 * Real.sin t ^ 2 = Real.pi / 4 := by
    have hG : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun s ↦ s / 8 - Real.sin (4 * s) / 32)
          (Real.cos t ^ 2 * Real.sin t ^ 2) t := fun t _ ↦ by
      have h1 := (hasDerivAt_id t).div_const 8
      have hlin : HasDerivAt (fun s : ℝ ↦ 4 * s) 4 t := by
        simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
      have h2 : HasDerivAt (fun s ↦ Real.sin (4 * s) / 32) (Real.cos (4 * t) * 4 / 32) t := by
        simpa [Function.comp_def] using hlin.sin.div_const 32
      refine (h1.sub h2).congr_deriv ?_
      have hcos4 : Real.cos (4 * t) = 1 - 2 * Real.sin (2 * t) ^ 2 := by
        have hid := Real.sin_sq_add_cos_sq (2 * t)
        have hc := Real.cos_two_mul (2 * t)
        rw [show (4 : ℝ) * t = 2 * (2 * t) by ring, hc]
        linarith
      rw [hcos4, Real.sin_two_mul t]
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG
      (((Real.continuous_cos.pow 2).mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _)
    have hsin8 : Real.sin (4 * (2 * Real.pi)) = 0 := by
      rw [show (4 : ℝ) * (2 * Real.pi) = ((8 : ℕ) : ℝ) * Real.pi by ring]
      exact Real.sin_nat_mul_pi 8
    simp only [hsin8, mul_zero, Real.sin_zero] at hftc
    linarith
  have heq : (fun t ↦ ODE.vanDerPolDamping (circOrbit A t 0) * circOrbit A t 1 ^ 2) =
      fun t ↦ A ^ 4 * (Real.cos t ^ 2 * Real.sin t ^ 2) - A ^ 2 * Real.sin t ^ 2 := by
    funext t
    simp only [ODE.vanDerPolDamping_apply, circOrbit_zero_coord, circOrbit_one_coord]
    ring
  have hi1 : IntervalIntegrable (fun t ↦ A ^ 4 * (Real.cos t ^ 2 * Real.sin t ^ 2))
      volume 0 (2 * Real.pi) :=
    (((Real.continuous_cos.pow 2).mul (Real.continuous_sin.pow 2)).const_mul _).intervalIntegrable
      _ _
  have hi2 : IntervalIntegrable (fun t ↦ A ^ 2 * Real.sin t ^ 2) volume 0 (2 * Real.pi) :=
    ((Real.continuous_sin.pow 2).const_mul _).intervalIntegrable _ _
  rw [heq, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hsc2, hsin2]
  ring

/-- Energetic circular-orbit selection: for `μ > 0` and `A > 0`, `W_nc = 0 ↔ A = 2` (line 234). -/
theorem nonConservativeWork_circOrbit_eq_zero_iff {μ A : ℝ} (hμ : 0 < μ) (hA : 0 < A) :
    nonConservativeWork μ ODE.vanDerPolDamping (2 * Real.pi) (circOrbit A) = 0 ↔ A = 2 := by
  rw [nonConservativeWork_circOrbit]
  have hfac : μ * Real.pi * A ^ 2 ≠ 0 := by positivity [Real.pi_pos]
  constructor
  · intro h0
    have hquad : A ^ 2 / 4 - 1 = 0 := (mul_eq_zero.mp h0).resolve_left hfac
    nlinarith
  · rintro rfl; norm_num

end SmallDamping

/-! ### 2. General `IsLienard` Limit-Cycle Geometry -/

section GeneralGeometry

/-- Any `IsLienardLimitCycle` trajectory is everywhere differentiable and solves
`ODE.classicalLienardField`. -/
theorem IsLienardLimitCycle.hasDerivAt {μ : ℝ} {h V : ℝ → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hγ : IsLienardLimitCycle μ h V γ T) (t : ℝ) :
    HasDerivAt γ (ODE.classicalLienardField μ h V (γ t)) t :=
  (isLienardLimitCycle_iff.mp hγ).2.2.2 t

/-- Any `IsLienardLimitCycle` trajectory is continuous on `ℝ`. -/
theorem IsLienardLimitCycle.continuous {μ : ℝ} {h V : ℝ → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hγ : IsLienardLimitCycle μ h V γ T) : Continuous γ :=
  continuous_iff_continuousAt.mpr fun t ↦ (hγ.hasDerivAt t).continuousAt

private lemma periodic_exists_mem_Icc {α : Type*} {f : ℝ → α} {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic f T) (a t : ℝ) : ∃ s ∈ Icc a (a + T), f t = f s := by
  let n : ℤ := ⌊(t - a) / T⌋
  refine ⟨t - n • T, ⟨?_, ?_⟩, (hper.sub_zsmul_eq n).symm⟩
  · have h1 := Int.floor_le ((t - a) / T)
    rw [le_div_iff₀ hT] at h1; rw [zsmul_eq_mul]; linarith
  · have h2 := Int.lt_floor_add_one ((t - a) / T)
    rw [div_lt_iff₀ hT] at h2; rw [zsmul_eq_mul]; linarith

/-- Compactness of the phase-plane trace `Set.range γ` of a limit cycle. -/
theorem isCompact_range_of_isLienardLimitCycle {μ : ℝ} {h V : ℝ → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hγ : IsLienardLimitCycle μ h V γ T) : IsCompact (Set.range γ) := by
  rcases isLienardLimitCycle_iff.mp hγ with ⟨hT, hper, -, -⟩
  have himg : Set.range γ = γ '' Icc 0 T := by
    ext p; simp only [Set.mem_range, Set.mem_image]
    refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨s, _, hs⟩ ↦ ⟨s, hs⟩⟩
    obtain ⟨s, hs_mem, hts⟩ := periodic_exists_mem_Icc hT hper 0 t
    exact ⟨s, by simpa using hs_mem, hts ▸ ht⟩
  rw [himg]; exact isCompact_Icc.image hγ.continuous

private lemma range_coord0_eq_image {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic γ T) (a : ℝ) :
    Set.range (fun t ↦ γ t 0) = (fun t ↦ γ t 0) '' Icc a (a + T) := by
  ext x; simp only [Set.mem_range, Set.mem_image]
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨s, _, hs⟩ ↦ ⟨s, hs⟩⟩
  obtain ⟨s, hs_mem, hts⟩ := periodic_exists_mem_Icc hT hper a t
  exact ⟨s, hs_mem, by rw [← hts, ht]⟩

/-- Every point on a limit cycle satisfies `γ t 0 ≤ limitCycleMaxAmp γ`. -/
theorem le_limitCycleMaxAmp {μ : ℝ} {h V : ℝ → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hγ : IsLienardLimitCycle μ h V γ T) (t : ℝ) : γ t 0 ≤ limitCycleMaxAmp γ := by
  rcases isLienardLimitCycle_iff.mp hγ with ⟨hT, hper, -, -⟩
  have hcont : Continuous fun s ↦ γ s 0 := (ODE.continuous_iff_coord.mp hγ.continuous).1
  have hbdd : BddAbove (Set.range fun s ↦ γ s 0) := by
    rw [range_coord0_eq_image hT hper 0]; exact (isCompact_Icc.image hcont).bddAbove
  rw [limitCycleMaxAmp_def]; exact le_csSup hbdd ⟨t, rfl⟩

/-- Every point on a limit cycle satisfies `limitCycleMinAmp γ ≤ γ t 0`. -/
theorem limitCycleMinAmp_le {μ : ℝ} {h V : ℝ → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hγ : IsLienardLimitCycle μ h V γ T) (t : ℝ) : limitCycleMinAmp γ ≤ γ t 0 := by
  rcases isLienardLimitCycle_iff.mp hγ with ⟨hT, hper, -, -⟩
  have hcont : Continuous fun s ↦ γ s 0 := (ODE.continuous_iff_coord.mp hγ.continuous).1
  have hbdd : BddBelow (Set.range fun s ↦ γ s 0) := by
    rw [range_coord0_eq_image hT hper 0]; exact (isCompact_Icc.image hcont).bddBelow
  rw [limitCycleMinAmp_def]; exact csInf_le hbdd ⟨t, rfl⟩

/-- Attainment of `limitCycleMaxAmp γ` along the periodic orbit `γ`. -/
theorem exists_eq_limitCycleMaxAmp {μ : ℝ} {h V : ℝ → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hγ : IsLienardLimitCycle μ h V γ T) : ∃ t, γ t 0 = limitCycleMaxAmp γ := by
  rcases isLienardLimitCycle_iff.mp hγ with ⟨hT, hper, -, -⟩
  have hcont : Continuous fun t ↦ γ t 0 := (ODE.continuous_iff_coord.mp hγ.continuous).1
  obtain ⟨t, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨(0 : ℝ), left_mem_Icc.mpr hT.le⟩ hcont.continuousOn
  refine ⟨t, le_antisymm (le_limitCycleMaxAmp hγ t) ?_⟩
  rw [limitCycleMaxAmp_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨s, rfl⟩
  obtain ⟨u, hu_mem, hsu⟩ := periodic_exists_mem_Icc hT hper 0 s
  have h1 : γ s 0 = γ u 0 := by rw [hsu]
  change γ s 0 ≤ γ t 0
  rw [h1]
  exact ht_max (by simpa using hu_mem)

/-- Attainment of `limitCycleMinAmp γ` along the periodic orbit `γ`. -/
theorem exists_eq_limitCycleMinAmp {μ : ℝ} {h V : ℝ → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hγ : IsLienardLimitCycle μ h V γ T) : ∃ t, γ t 0 = limitCycleMinAmp γ := by
  rcases isLienardLimitCycle_iff.mp hγ with ⟨hT, hper, -, -⟩
  have hcont : Continuous fun t ↦ γ t 0 := (ODE.continuous_iff_coord.mp hγ.continuous).1
  obtain ⟨t, _, ht_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨(0 : ℝ), left_mem_Icc.mpr hT.le⟩ hcont.continuousOn
  refine ⟨t, le_antisymm ?_ (limitCycleMinAmp_le hγ t)⟩
  rw [limitCycleMinAmp_def]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨s, rfl⟩
  obtain ⟨u, hu_mem, hsu⟩ := periodic_exists_mem_Icc hT hper 0 s
  have h1 : γ s 0 = γ u 0 := by rw [hsu]
  change γ t 0 ≤ γ s 0
  rw [h1]
  exact ht_min (by simpa using hu_mem)

private lemma coord_hasDerivAt {μ : ℝ} {h V : ℝ → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hγ : IsLienardLimitCycle μ h V γ T) (t : ℝ) :
    HasDerivAt (fun s ↦ γ s 0) (γ t 1) t ∧
      HasDerivAt (fun s ↦ γ s 1) (-μ * h (γ t 0) * γ t 1 - deriv V (γ t 0)) t := by
  have hd := hγ.hasDerivAt t
  have hfield : ODE.classicalLienardField μ h V (γ t) =
      ODE.vec2 (γ t 1) (-μ * h (γ t 0) * γ t 1 - deriv V (γ t 0)) := by
    rw [ODE.vec2_ext_iff]; simp
  rw [hfield] at hd
  exact ODE.hasDerivAt_iff_coord.mp hd

private lemma eqOn_of_eq_solution {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h₁ : ∀ t, HasDerivAt γ₁ (ODE.classicalLienardField μ h V (γ₁ t)) t)
    (h₂ : ∀ t, HasDerivAt γ₂ (ODE.classicalLienardField μ h V (γ₂ t)) t)
    {t₀ : ℝ} (ht₀ : γ₁ t₀ = γ₂ t₀) : ∀ t, γ₁ t = γ₂ t := by
  let _ := hL
  intro t
  rcases le_total t₀ t with hle | hle
  · exact ODE.eqOn_of_hasDerivWithinAt_lienardField_left μ h V hle
      (fun s _ ↦ (h₁ s).hasDerivWithinAt) (fun s _ ↦ (h₂ s).hasDerivWithinAt) ht₀
      ⟨hle, le_rfl⟩
  · exact ODE.eqOn_of_hasDerivWithinAt_lienardField_right μ h V hle
      (fun s _ ↦ (h₁ s).hasDerivWithinAt) (fun s _ ↦ (h₂ s).hasDerivWithinAt) ht₀
      ⟨le_rfl, hle⟩

/-- A nonconstant `IsLienardLimitCycle` never passes through the equilibrium `(0, 0)`. -/
theorem IsLienardLimitCycle.ne_zero {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hγ : IsLienardLimitCycle μ h V γ T) (t : ℝ) : γ t ≠ 0 := by
  let _ := hL
  intro h0
  have hzero_sol : ∀ s, HasDerivAt (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
      (ODE.classicalLienardField μ h V 0) s := fun s ↦
    (hasDerivAt_const s (0 : EuclideanSpace ℝ (Fin 2))).congr_deriv
      ((ODE.lienardField_eq_zero_iff μ h V).mpr rfl).symm
  have hall : ∀ s, γ s = 0 := eqOn_of_eq_solution hL hγ.hasDerivAt hzero_sol h0
  rcases (isLienardLimitCycle_iff.mp hγ).2.2.1 with ⟨t₁, t₂, hne⟩
  exact hne (by rw [hall t₁, hall t₂])

private lemma hasDerivAt_zero_sign_neg {f : ℝ → ℝ} {f' t₀ : ℝ} (hf : HasDerivAt f f' t₀)
    (hf0 : f t₀ = 0) (hf' : f' < 0) :
    ∃ δ > 0, (∀ t ∈ Ioo (t₀ - δ) t₀, 0 < f t) ∧ (∀ t ∈ Ioo t₀ (t₀ + δ), f t < 0) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hf.tendsto_slope (Iio_mem_nhds hf'))
  refine ⟨δ, hδ, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hq := hball ⟨Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]), ht.2.ne⟩
    change slope f t₀ t < 0 at hq
    rw [slope_def_field, hf0, sub_zero, div_lt_iff_of_neg (by linarith [ht.2]), zero_mul] at hq
    exact hq
  · have hq := hball ⟨Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]), ht.1.ne'⟩
    change slope f t₀ t < 0 at hq
    rw [slope_def_field, hf0, sub_zero, div_lt_iff₀ (by linarith [ht.1]), zero_mul] at hq
    exact hq

private lemma vel_zero_local_sign_pos {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ} (hγ : IsLienardLimitCycle μ h V γ T) {t₀ : ℝ}
    (hv : γ t₀ 1 = 0) (hx : 0 < γ t₀ 0) :
    ∃ δ > 0, (∀ t ∈ Ioo (t₀ - δ) t₀, 0 < γ t 1) ∧ (∀ t ∈ Ioo t₀ (t₀ + δ), γ t 1 < 0) :=
  hasDerivAt_zero_sign_neg
    (by have h2 := (coord_hasDerivAt hγ t₀).2; rwa [hv, mul_zero, zero_sub] at h2)
    hv (neg_lt_zero.mpr (hL.deriv_V_pos (γ t₀ 0) hx))

private lemma vel_zero_local_sign_neg {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ} (hγ : IsLienardLimitCycle μ h V γ T) {t₀ : ℝ}
    (hv : γ t₀ 1 = 0) (hx : γ t₀ 0 < 0) :
    ∃ δ > 0, (∀ t ∈ Ioo (t₀ - δ) t₀, γ t 1 < 0) ∧ (∀ t ∈ Ioo t₀ (t₀ + δ), 0 < γ t 1) := by
  let _ := hL
  have hd := (coord_hasDerivAt hγ t₀).2
  rw [hv, mul_zero, zero_sub] at hd
  obtain ⟨δ, hδ, h1, h2⟩ := hasDerivAt_zero_sign_neg hd.neg (by simp [hv])
    (neg_lt_zero.mpr (neg_pos.mpr (ODE.deriv_V_neg_of_neg μ h V hx)))
  exact ⟨δ, hδ, fun t ht ↦ neg_pos.mp (h1 t ht), fun t ht ↦ neg_lt_zero.mp (h2 t ht)⟩

/-- Strictly positive rightmost amplitude `0 < limitCycleMaxAmp γ`. -/
theorem limitCycleMaxAmp_pos {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hγ : IsLienardLimitCycle μ h V γ T) : 0 < limitCycleMaxAmp γ := by
  obtain ⟨t, ht⟩ := exists_eq_limitCycleMaxAmp hγ
  have hmax : IsLocalMax (fun s ↦ γ s 0) t :=
    Filter.Eventually.of_forall fun s ↦ by simpa [ht] using le_limitCycleMaxAmp hγ s
  have hv : γ t 1 = 0 := hmax.hasDerivAt_eq_zero (coord_hasDerivAt hγ t).1
  have hne : γ t 0 ≠ 0 := fun h0 ↦ hγ.ne_zero hL t (ODE.vec2_ext_iff.mpr ⟨h0, hv⟩)
  rw [← ht]
  refine lt_of_le_of_ne (not_lt.mp fun hlt ↦ ?_) hne.symm
  obtain ⟨δ, hδ, -, hpos⟩ := vel_zero_local_sign_neg hL hγ hv hlt
  have hmono : StrictMonoOn (fun s ↦ γ s 0) (Icc t (t + δ / 2)) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc t (t + δ / 2))
      (ODE.continuous_iff_coord.mp hγ.continuous).1.continuousOn
      (fun s _ ↦ (coord_hasDerivAt hγ s).1.hasDerivWithinAt)
      fun s hs ↦ hpos s ⟨by rw [interior_Icc] at hs; exact hs.1,
        by rw [interior_Icc] at hs; linarith [hs.2]⟩
  linarith [hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith),
    le_limitCycleMaxAmp hγ (t + δ / 2)]

/-- Strictly negative leftmost position `limitCycleMinAmp γ < 0`. -/
theorem limitCycleMinAmp_neg {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hγ : IsLienardLimitCycle μ h V γ T) : limitCycleMinAmp γ < 0 := by
  obtain ⟨t, ht⟩ := exists_eq_limitCycleMinAmp hγ
  have hmin : IsLocalMin (fun s ↦ γ s 0) t :=
    Filter.Eventually.of_forall fun s ↦ by simpa [ht] using limitCycleMinAmp_le hγ s
  have hv : γ t 1 = 0 := hmin.hasDerivAt_eq_zero (coord_hasDerivAt hγ t).1
  have hne : γ t 0 ≠ 0 := fun h0 ↦ hγ.ne_zero hL t (ODE.vec2_ext_iff.mpr ⟨h0, hv⟩)
  rw [← ht]
  refine lt_of_le_of_ne (not_lt.mp fun hgt ↦ ?_) hne
  obtain ⟨δ, hδ, -, hneg⟩ := vel_zero_local_sign_pos hL hγ hv hgt
  have hanti : StrictAntiOn (fun s ↦ γ s 0) (Icc t (t + δ / 2)) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc t (t + δ / 2))
      (ODE.continuous_iff_coord.mp hγ.continuous).1.continuousOn
      (fun s _ ↦ (coord_hasDerivAt hγ s).1.hasDerivWithinAt)
      fun s hs ↦ hneg s ⟨by rw [interior_Icc] at hs; exact hs.1,
        by rw [interior_Icc] at hs; linarith [hs.2]⟩
  linarith [hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith),
    limitCycleMinAmp_le hγ (t + δ / 2)]

/-- Point-reflection symmetry gives `limitCycleMinAmp γ = -limitCycleMaxAmp γ`. -/
theorem limitCycleMinAmp_eq_neg_maxAmp {μ : ℝ} {h V : ℝ → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hγ : IsSymmLienardLimitCycle μ h V γ T) :
    limitCycleMinAmp γ = -limitCycleMaxAmp γ := by
  rcases isSymmLienardLimitCycle_iff.mp hγ with ⟨hγ_lc, hsymm⟩
  obtain ⟨t_max, ht_max⟩ := exists_eq_limitCycleMaxAmp hγ_lc
  obtain ⟨t_min, ht_min⟩ := exists_eq_limitCycleMinAmp hγ_lc
  obtain ⟨s_min, hs_min⟩ := hsymm (γ t_max) ⟨t_max, rfl⟩
  obtain ⟨s_max, hs_max⟩ := hsymm (γ t_min) ⟨t_min, rfl⟩
  have h1 : limitCycleMinAmp γ ≤ -limitCycleMaxAmp γ := by
    have h0 : γ s_min 0 = -γ t_max 0 := by rw [hs_min, PiLp.neg_apply]
    linarith [limitCycleMinAmp_le hγ_lc s_min]
  have h2 : -limitCycleMaxAmp γ ≤ limitCycleMinAmp γ := by
    have h0 : γ s_max 0 = -γ t_min 0 := by rw [hs_max, PiLp.neg_apply]
    linarith [le_limitCycleMaxAmp hγ_lc s_max]
  exact le_antisymm h1 h2

/-- Symmetric amplitude bounds `-limitCycleMaxAmp γ ≤ γ t 0 ≤ limitCycleMaxAmp γ`. -/
theorem abs_coord_le_limitCycleMaxAmp {μ : ℝ} {h V : ℝ → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hγ : IsSymmLienardLimitCycle μ h V γ T) (t : ℝ) :
    -limitCycleMaxAmp γ ≤ γ t 0 ∧ γ t 0 ≤ limitCycleMaxAmp γ := by
  have hlc := (isSymmLienardLimitCycle_iff.mp hγ).1
  refine ⟨?_, le_limitCycleMaxAmp hlc t⟩
  rw [← limitCycleMinAmp_eq_neg_maxAmp hγ]
  exact limitCycleMinAmp_le hlc t

/-- The damping primitive zero `a` strictly exceeds the damping root `b` (`b < a`). -/
theorem dampingZero_gt_root {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V) {b : ℝ}
    (hb : HasUniquePositiveRoot h b) : b < @ODE.lienardDampingZero μ h V hL := by
  let _ := hL
  set a := ODE.lienardDampingZero μ h V
  have ha : 0 < a := ODE.lienardDampingZero_pos μ h V
  have hprim_cont : Continuous (ODE.lienardDampingPrim h) :=
    (ODE.contDiff_lienardDampingPrim hL.contDiff_h).continuous
  by_contra hle; rw [not_lt] at hle
  have hneg_half : ODE.lienardDampingPrim h (a / 2) < ODE.lienardDampingPrim h 0 := by
    have hanti := strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 (a / 2))
      hprim_cont.continuousOn
      (fun x _ ↦ (ODE.hasDerivAt_lienardDampingPrim hL.contDiff_h.continuous x).hasDerivWithinAt)
      fun x hx ↦ by
        rw [interior_Icc] at hx
        exact (hasUniquePositiveRoot_iff.mp hb).2.2.1 x ⟨hx.1.le, by linarith [hx.2]⟩
    exact hanti ⟨le_rfl, (half_pos ha).le⟩ ⟨(half_pos ha).le, le_rfl⟩ (half_pos ha)
  have hle_a : ODE.lienardDampingPrim h a ≤ ODE.lienardDampingPrim h (a / 2) := by
    have hanti2 := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (a / 2) a)
      hprim_cont.continuousOn
      (fun x _ ↦ (ODE.hasDerivAt_lienardDampingPrim hL.contDiff_h.continuous x).hasDerivWithinAt)
      fun x hx ↦ by
        rw [interior_Icc] at hx
        exact ((hasUniquePositiveRoot_iff.mp hb).2.2.1 x
          ⟨by linarith [hx.1, ha], hx.2.trans_le hle⟩).le
    exact hanti2 ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  linarith [ODE.lienardDampingPrim_dampingZero μ h V, ODE.lienardDampingPrim_zero h]

/-- Any `ODE.IsLienard` limit cycle must reach `|x₁| > a = ODE.lienardDampingZero μ h V`. -/
theorem lienardDampingZero_lt_max_abs {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hγ : IsLienardLimitCycle μ h V γ T) :
    @ODE.lienardDampingZero μ h V hL < max (limitCycleMaxAmp γ) (-limitCycleMinAmp γ) := by
  let _ := hL
  set a := ODE.lienardDampingZero μ h V
  have hM_pos : 0 < limitCycleMaxAmp γ := limitCycleMaxAmp_pos hL hγ
  by_contra hle; rw [not_lt] at hle
  have hbd : ∀ t, |γ t 0| ≤ a := fun t ↦ abs_le.mpr
    ⟨by linarith [limitCycleMinAmp_le hγ t,
          le_max_right (limitCycleMaxAmp γ) (-limitCycleMinAmp γ)],
     by linarith [le_limitCycleMaxAmp hγ t,
          le_max_left (limitCycleMaxAmp γ) (-limitCycleMinAmp γ)]⟩
  let z : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ ODE.toLienardPlane μ h (γ t)
  let E : ℝ → ℝ := fun t ↦ ODE.classicalLienardEnergy V (z t)
  have hE_d : ∀ t, HasDerivAt E (-μ * deriv V (γ t 0) * ODE.lienardDampingPrim h (γ t 0)) t :=
    fun t ↦ by
      have hz_d :=
        (ODE.hasDerivAt_toLienardPlane_iff hL.contDiff_h.continuous).mpr (hγ.hasDerivAt t)
      simpa only [E, z, ODE.toLienardPlane_zero_coord] using
        ODE.hasDerivAt_classicalLienardEnergy_along_plane μ h V hz_d
  have hE_nonneg : ∀ t, 0 ≤ -μ * deriv V (γ t 0) * ODE.lienardDampingPrim h (γ t 0) := fun t ↦ by
    set x := γ t 0
    have hxa : |x| ≤ a := hbd t
    rcases lt_trichotomy x 0 with hlt | heq | hgt
    · have hnx : 0 < -x ∧ -x ≤ a := ⟨neg_pos.mpr hlt, by rwa [abs_of_neg hlt] at hxa⟩
      have hprim_nn : 0 ≤ ODE.lienardDampingPrim h x := by
        have hodd := ODE.odd_lienardDampingPrim_of_even hL.even_h x
        have hnx_le : ODE.lienardDampingPrim h (-x) ≤ 0 := (eq_or_lt_of_le hnx.2).elim
          (fun he ↦ by rw [he, ODE.lienardDampingPrim_dampingZero])
          (fun hl ↦ (ODE.lienardDampingPrim_neg_of_mem_Ioo μ h V ⟨hnx.1, hl⟩).le)
        linarith
      rw [mul_assoc]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hL.mu_pos.le)
        (mul_nonpos_of_nonpos_of_nonneg (ODE.deriv_V_neg_of_neg μ h V hlt).le hprim_nn)
    · rw [heq, ODE.deriv_V_zero μ h V]; simp
    · have hxa_le : x ≤ a := by rwa [abs_of_pos hgt] at hxa
      have hprim_np : ODE.lienardDampingPrim h x ≤ 0 := (eq_or_lt_of_le hxa_le).elim
        (fun he ↦ by rw [he, ODE.lienardDampingPrim_dampingZero])
        (fun hl ↦ (ODE.lienardDampingPrim_neg_of_mem_Ioo μ h V ⟨hgt, hl⟩).le)
      rw [mul_assoc]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hL.mu_pos.le)
        (mul_nonpos_of_nonneg_of_nonpos (hL.deriv_V_pos x hgt).le hprim_np)
  have hE_mono : Monotone E :=
    monotone_of_deriv_nonneg (fun t ↦ (hE_d t).differentiableAt) fun t ↦ by
      rw [(hE_d t).deriv]; exact hE_nonneg t
  rcases isLienardLimitCycle_iff.mp hγ with ⟨hT, hper, -, -⟩
  have hE_const : ∀ t, E t = E 0 := fun t ↦ by
    obtain ⟨s, hs, hts⟩ := periodic_exists_mem_Icc hT hper 0 t
    have hEs : E t = E s := by simp [E, z, hts]
    have hET : E T = E 0 := by
      dsimp [E, z]
      rw [show γ T = γ 0 by simpa using hper 0]
    linarith [hE_mono hs.1, hE_mono (by simpa using hs.2)]
  obtain ⟨t_max, ht_max⟩ := exists_eq_limitCycleMaxAmp hγ
  obtain ⟨t_min, ht_min⟩ := exists_eq_limitCycleMinAmp hγ
  have hcont0 : Continuous fun t ↦ γ t 0 := (ODE.continuous_iff_coord.mp hγ.continuous).1
  have hm_mid : limitCycleMaxAmp γ / 2 ∈ Icc (γ t_min 0) (γ t_max 0) := by
    rw [ht_min, ht_max]
    exact ⟨(limitCycleMinAmp_neg hL hγ).le.trans (half_pos hM_pos).le, (half_lt_self hM_pos).le⟩
  have hivt : ∃ t, γ t 0 = limitCycleMaxAmp γ / 2 := by
    rcases le_total t_min t_max with hle_t | hle_t
    · obtain ⟨t, -, ht⟩ := intermediate_value_Icc hle_t hcont0.continuousOn hm_mid
      exact ⟨t, ht⟩
    · obtain ⟨t, -, ht⟩ := intermediate_value_Icc' hle_t hcont0.continuousOn hm_mid
      exact ⟨t, ht⟩
  obtain ⟨t, ht⟩ := hivt
  have hd0 : HasDerivAt E 0 t :=
    (hasDerivAt_const t (E 0)).congr_of_eventuallyEq (Eventually.of_forall hE_const)
  have hval := (hE_d t).unique hd0
  have hlt_a : γ t 0 < a := by
    rw [ht]; exact (half_lt_self hM_pos).trans_le ((le_max_left _ _).trans hle)
  have hgt_0 : 0 < -μ * deriv V (γ t 0) * ODE.lienardDampingPrim h (γ t 0) := by
    have hpos_v : 0 < deriv V (γ t 0) := hL.deriv_V_pos _ (by rw [ht]; exact half_pos hM_pos)
    have hneg_p : ODE.lienardDampingPrim h (γ t 0) < 0 :=
      ODE.lienardDampingPrim_neg_of_mem_Ioo μ h V ⟨by rw [ht]; exact half_pos hM_pos, hlt_a⟩
    rw [mul_assoc]
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hL.mu_pos) (mul_neg_of_pos_of_neg hpos_v hneg_p)
  exact hgt_0.ne' hval

/-- For a symmetric `ODE.IsLienard` limit cycle, `a < limitCycleMaxAmp γ`. -/
theorem lienardDampingZero_lt_limitCycleMaxAmp_of_symm {μ : ℝ} {h V : ℝ → ℝ}
    (hL : ODE.IsLienard μ h V) {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hγ : IsSymmLienardLimitCycle μ h V γ T) :
    @ODE.lienardDampingZero μ h V hL < limitCycleMaxAmp γ := by
  have hlt := lienardDampingZero_lt_max_abs hL (isSymmLienardLimitCycle_iff.mp hγ).1
  rwa [limitCycleMinAmp_eq_neg_maxAmp hγ, neg_neg, max_self] at hlt

/-- For a symmetric `ODE.IsLienard` limit cycle with unique damping root `b`,
`b < limitCycleMaxAmp γ` and `0 < h (limitCycleMaxAmp γ)`. -/
theorem root_lt_limitCycleMaxAmp_of_symm {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {b : ℝ} (hb : HasUniquePositiveRoot h b) {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hγ : IsSymmLienardLimitCycle μ h V γ T) :
    b < limitCycleMaxAmp γ ∧ 0 < h (limitCycleMaxAmp γ) := by
  have hbm : b < limitCycleMaxAmp γ :=
    (dampingZero_gt_root hL hb).trans (lienardDampingZero_lt_limitCycleMaxAmp_of_symm hL hγ)
  exact ⟨hbm, (hasUniquePositiveRoot_iff.mp hb).2.2.2 _ hbm⟩

private lemma exists_monotone_graph_extension {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hmono : StrictMonoOn f (Icc a b)) (hg : Continuous g) :
    ∃ w : ℝ → ℝ, Continuous w ∧ (∀ s ∈ Icc a b, w (f s) = g s) ∧
      (∀ x ∈ Icc (f a) (f b), ∃ s ∈ Icc a b, f s = x ∧ g s = w x) := by
  let toFun : Icc a b → Icc (f a) (f b) := fun x ↦
    ⟨f x.1, hmono.monotoneOn (left_mem_Icc.mpr hab) x.2 x.2.1,
      hmono.monotoneOn x.2 (right_mem_Icc.mpr hab) x.2.2⟩
  have hbij : Function.Bijective toFun := by
    refine ⟨fun x y hxy ↦ Subtype.ext (hmono.injOn x.2 y.2 (congrArg Subtype.val hxy)), ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab hf hy
    exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩
  let e : Icc a b ≃o Icc (f a) (f b) :=
    { toEquiv := Equiv.ofBijective toFun hbij
      map_rel_iff' := fun {x y} ↦ hmono.le_iff_le x.2 y.2 }
  have hfa : f a ≤ f b := hmono.monotoneOn (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  let w : ℝ → ℝ := fun x ↦ g (e.symm (projIcc (f a) (f b) hfa x)).1
  refine ⟨w, hg.comp (continuous_subtype_val.comp (e.symm.continuous.comp continuous_projIcc)),
    fun s hs ↦ ?_, fun x hx ↦ ?_⟩
  · have he : e ⟨s, hs⟩ = projIcc (f a) (f b) hfa (f s) := Subtype.ext <|
      show f s = (projIcc (f a) (f b) hfa (f s) : ℝ) by
        rw [projIcc_of_mem hfa
          ⟨hmono.monotoneOn (left_mem_Icc.mpr hab) hs hs.1,
           hmono.monotoneOn hs (right_mem_Icc.mpr hab) hs.2⟩]
    have hs_eq : (e.symm (projIcc (f a) (f b) hfa (f s))).1 = s := by
      rw [← he, e.symm_apply_apply]
    simp only [w, hs_eq]
  · let s := e.symm (projIcc (f a) (f b) hfa x)
    refine ⟨s.1, s.2, ?_, rfl⟩
    have happ := congrArg Subtype.val (e.apply_symm_apply (projIcc (f a) (f b) hfa x))
    change f s.1 = (projIcc (f a) (f b) hfa x : ℝ) at happ
    rwa [projIcc_of_mem hfa hx] at happ

private lemma exists_antitone_graph_extension {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hanti : StrictAntiOn f (Icc a b)) (hg : Continuous g) :
    ∃ w : ℝ → ℝ, Continuous w ∧ (∀ s ∈ Icc a b, w (f s) = g s) ∧
      (∀ x ∈ Icc (f b) (f a), ∃ s ∈ Icc a b, f s = x ∧ g s = w x) := by
  obtain ⟨w', hw'_c, hw'_eq, hw'_val⟩ := exists_monotone_graph_extension hab hf.neg
    (fun _ hx _ hy hxy ↦ neg_lt_neg (hanti hx hy hxy)) hg
  refine ⟨fun x ↦ w' (-x), hw'_c.comp continuous_neg, fun s hs ↦ hw'_eq s hs, fun x hx ↦ ?_⟩
  obtain ⟨s, hs, hfs, hgs⟩ := hw'_val (-x) ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
  have hfs' : -f s = -x := hfs
  exact ⟨s, hs, by linarith, hgs⟩

private lemma exists_first_vel_zero {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (ha_lt : a < b) (hb_per : γ b 1 = 0) (hcont1 : Continuous fun t ↦ γ t 1)
    {δ : ℝ} (hδ : 0 < δ) (hsgn : ∀ t ∈ Ioo a (a + δ), γ t 1 < 0) :
    ∃ t₂ ∈ Ioc a b, γ t₂ 1 = 0 ∧ ∀ t ∈ Ioo a t₂, γ t 1 < 0 := by
  let ε := min (δ / 2) ((b - a) / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (half_pos (sub_pos.mpr ha_lt))
  have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  let S : Set ℝ := Icc (a + ε) b ∩ {t | γ t 1 = 0}
  have hle : a + ε ≤ b := by
    have hmin : ε ≤ (b - a) / 2 := min_le_right _ _
    linarith [ha_lt]
  have hS_ne : S.Nonempty := ⟨b, ⟨hle, le_rfl⟩, hb_per⟩
  let t₂ := sInf S
  have ht₂_mem : t₂ ∈ S := (isClosed_Icc.inter (isClosed_eq hcont1 continuous_const)).csInf_mem
    hS_ne ⟨a + ε, fun _ h ↦ h.1.1⟩
  refine ⟨t₂, ⟨by linarith [ht₂_mem.1.1], ht₂_mem.1.2⟩, ht₂_mem.2, fun t ht ↦ ?_⟩
  rcases lt_or_ge t (a + ε) with hlt | hge
  · exact hsgn t ⟨ht.1, by linarith [hlt, hε_lt_δ]⟩
  · have hne : γ t 1 ≠ 0 := fun h0 ↦
      (not_le_of_gt ht.2) (csInf_le ⟨a + ε, fun _ h ↦ h.1.1⟩
        ⟨⟨hge, ht.2.le.trans ht₂_mem.1.2⟩, h0⟩)
    refine lt_of_le_of_ne (not_lt.mp fun hgt ↦ ?_) hne
    have hae : γ (a + ε) 1 < 0 := hsgn (a + ε) ⟨by linarith, by linarith⟩
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hge hcont1.continuousOn ⟨hae.le, hgt.le⟩
    exact (not_le_of_gt (hr.2.trans_lt ht.2))
      (csInf_le ⟨a + ε, fun _ h ↦ h.1.1⟩
        ⟨⟨hr.1, (hr.2.trans ht.2.le).trans ht₂_mem.1.2⟩, hr0⟩)

private lemma hasDerivAt_shift_sub {μ : ℝ} {h V : ℝ → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hγ : IsLienardLimitCycle μ h V γ T) (c r : ℝ) :
    HasDerivAt (fun x ↦ γ (x - c)) (ODE.classicalLienardField μ h V (γ (r - c))) r := by
  rw [← ODE.vec2_eta (ODE.classicalLienardField μ h V (γ (r - c))), ODE.hasDerivAt_iff_coord]
  have hd := coord_hasDerivAt hγ (r - c)
  have hsub : HasDerivAt (fun x : ℝ ↦ x - c) 1 r := (hasDerivAt_id' r).sub_const c
  refine ⟨?_, ?_⟩
  · simpa only [Function.comp_def, ODE.lienardField_zero_coord, mul_one] using hd.1.comp r hsub
  · simpa only [Function.comp_def, ODE.lienardField_one_coord, mul_one] using hd.2.comp r hsub

private lemma hasDerivAt_shift_add {μ : ℝ} {h V : ℝ → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hγ : IsLienardLimitCycle μ h V γ T) (c r : ℝ) :
    HasDerivAt (fun x ↦ γ (x + c)) (ODE.classicalLienardField μ h V (γ (r + c))) r := by
  rw [← ODE.vec2_eta (ODE.classicalLienardField μ h V (γ (r + c))), ODE.hasDerivAt_iff_coord]
  have hd := coord_hasDerivAt hγ (r + c)
  have hadd : HasDerivAt (fun x : ℝ ↦ x + c) 1 r := (hasDerivAt_id' r).add_const c
  refine ⟨?_, ?_⟩
  · simpa only [Function.comp_def, ODE.lienardField_zero_coord, mul_one] using hd.1.comp r hadd
  · simpa only [Function.comp_def, ODE.lienardField_one_coord, mul_one] using hd.2.comp r hadd

/-- Canonical half-cycle decomposition of any `ODE.IsLienard` limit cycle `γ` into a monotone
decreasing lower branch `(t₁, t₂)` (`x₂ < 0`) and monotone increasing upper branch `(t₂, t₃)`
(`x₂ > 0`) with minimal period `t₃ - t₁`. -/
theorem exists_half_cycle_decomposition {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ} (hγ : IsLienardLimitCycle μ h V γ T) :
    ∃ t₁ t₂ t₃ : ℝ, t₁ < t₂ ∧ t₂ < t₃ ∧
      γ t₁ 0 = limitCycleMaxAmp γ ∧ γ t₂ 0 = limitCycleMinAmp γ ∧ γ t₃ 0 = limitCycleMaxAmp γ ∧
      γ t₁ 1 = 0 ∧ γ t₂ 1 = 0 ∧ γ t₃ 1 = 0 ∧
      (∀ t ∈ Ioo t₁ t₂, γ t 1 < 0) ∧ (∀ t ∈ Ioo t₂ t₃, 0 < γ t 1) ∧
      Function.Periodic γ (t₃ - t₁) := by
  obtain ⟨t₁, ht₁_max⟩ := exists_eq_limitCycleMaxAmp hγ
  set M := limitCycleMaxAmp γ
  have hM_pos : 0 < M := limitCycleMaxAmp_pos hL hγ
  have hmax : IsLocalMax (fun s ↦ γ s 0) t₁ :=
    Filter.Eventually.of_forall fun s ↦ by simpa [ht₁_max] using le_limitCycleMaxAmp hγ s
  have hv₁ : γ t₁ 1 = 0 := hmax.hasDerivAt_eq_zero (coord_hasDerivAt hγ t₁).1
  rcases isLienardLimitCycle_iff.mp hγ with ⟨hT, hper, -, -⟩
  have hcont0 : Continuous fun s ↦ γ s 0 := (ODE.continuous_iff_coord.mp hγ.continuous).1
  have hcont1 : Continuous fun s ↦ γ s 1 := (ODE.continuous_iff_coord.mp hγ.continuous).2
  obtain ⟨δ₁, hδ₁_pos, -, hneg₁⟩ :=
    vel_zero_local_sign_pos hL hγ hv₁ (by rw [ht₁_max]; exact hM_pos)
  obtain ⟨t₂, ht₂_Ioc, hv₂, hneg_Ioo⟩ := exists_first_vel_zero (by linarith : t₁ < t₁ + T)
    (by simpa [hper t₁] using hv₁) hcont1 hδ₁_pos hneg₁
  have ht₁_lt_t₂ : t₁ < t₂ := ht₂_Ioc.1
  have ht₂_lt_T : t₂ < t₁ + T := lt_of_le_of_ne ht₂_Ioc.2 fun heq ↦ by
    have hanti := strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc t₁ (t₁ + T)) hcont0.continuousOn
      (fun s _ ↦ (coord_hasDerivAt hγ s).1.hasDerivWithinAt)
      fun s hs ↦ hneg_Ioo s (by rw [interior_Icc] at hs; exact ⟨hs.1, by linarith [hs.2, heq]⟩)
    have hlt_per := hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    have hper0 : γ (t₁ + T) 0 = γ t₁ 0 := by rw [hper t₁]
    linarith
  have hm_neg : γ t₂ 0 < 0 := by
    refine lt_of_le_of_ne (not_lt.mp fun hpos ↦ ?_)
      (fun h0 ↦ hγ.ne_zero hL t₂ (ODE.vec2_ext_iff.mpr ⟨h0, hv₂⟩))
    obtain ⟨δ, _, hpos_l, -⟩ := vel_zero_local_sign_pos hL hγ hv₂ hpos
    let s := max ((t₁ + t₂) / 2) (t₂ - δ / 2)
    have hs_1 : s ∈ Ioo t₁ t₂ :=
      ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith) (by linarith)⟩
    have hs_2 : s ∈ Ioo (t₂ - δ) t₂ :=
      ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), max_lt (by linarith) (by linarith)⟩
    linarith [hneg_Ioo s hs_1, hpos_l s hs_2]
  set m := γ t₂ 0
  obtain ⟨δ₂, hδ₂_pos, -, hpos₂⟩ := vel_zero_local_sign_neg hL hγ hv₂ hm_neg
  have hneg_vel_shift : ∀ t ∈ Ioo t₂ (t₂ + δ₂), (-γ t) 1 < 0 := fun t ht ↦ by
    simpa [PiLp.neg_apply] using hpos₂ t ht
  have hcont_neg1 : Continuous fun t ↦ (-γ t) 1 := hcont1.neg
  obtain ⟨t₃, ht₃_Ioc, hv₃_neg, hpos_Ioo'⟩ := exists_first_vel_zero ht₂_lt_T
    (by simp [hper t₁, hv₁]) hcont_neg1 hδ₂_pos hneg_vel_shift
  have ht₂_lt_t₃ : t₂ < t₃ := ht₃_Ioc.1
  have hv₃ : γ t₃ 1 = 0 := by simpa [PiLp.neg_apply] using hv₃_neg
  have hpos_Ioo : ∀ t ∈ Ioo t₂ t₃, 0 < γ t 1 := fun t ht ↦ by
    simpa [PiLp.neg_apply] using hpos_Ioo' t ht
  have hM'_pos : 0 < γ t₃ 0 := by
    refine lt_of_le_of_ne (not_lt.mp fun hneg ↦ ?_)
      (fun h0 ↦ hγ.ne_zero hL t₃
        (ODE.vec2_ext_iff.mpr ⟨by simpa using h0.symm, by simpa using hv₃⟩))
    obtain ⟨δ, _, hneg_l, -⟩ := vel_zero_local_sign_neg hL hγ hv₃ hneg
    let s := max ((t₂ + t₃) / 2) (t₃ - δ / 2)
    have hs_1 : s ∈ Ioo t₂ t₃ :=
      ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith) (by linarith)⟩
    have hs_2 : s ∈ Ioo (t₃ - δ) t₃ :=
      ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), max_lt (by linarith) (by linarith)⟩
    linarith [hpos_Ioo s hs_1, hneg_l s hs_2]
  set M' := γ t₃ 0
  have hM'_eq : M' = M := by
    refine le_antisymm (by simpa [M'] using le_limitCycleMaxAmp hγ t₃) (not_lt.mp fun hlt_M ↦ ?_)
    have ht₃_lt_T : t₃ < t₁ + T := lt_of_le_of_ne ht₃_Ioc.2 fun heq ↦ by
      have hper0 : γ t₃ 0 = M := by rw [heq, hper t₁, ht₁_max]
      linarith
    obtain ⟨wLo, hwLo_c, hwLo_eq, hwLo_val⟩ := exists_antitone_graph_extension ht₁_lt_t₂.le
      hcont0.continuousOn (strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc t₁ t₂)
        hcont0.continuousOn (fun s _ ↦ (coord_hasDerivAt hγ s).1.hasDerivWithinAt)
        fun s hs ↦ hneg_Ioo s (by rwa [interior_Icc] at hs)) hcont1
    obtain ⟨wHi, hwHi_c, hwHi_eq, hwHi_val⟩ := exists_monotone_graph_extension ht₂_lt_t₃.le
      hcont0.continuousOn (strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc t₂ t₃)
        hcont0.continuousOn (fun s _ ↦ (coord_hasDerivAt hγ s).1.hasDerivWithinAt)
        fun s hs ↦ hpos_Ioo s (by rwa [interior_Icc] at hs)) hcont1
    have hwLo_at_M' : wLo M' < 0 := by
      obtain ⟨s, hs, hs0, hs1⟩ := hwLo_val M' ⟨hm_neg.le.trans hM'_pos.le, by linarith⟩
      rw [← hs1]
      exact hneg_Ioo s ⟨lt_of_le_of_ne hs.1 (fun h1 ↦ by linarith [h1 ▸ ht₁_max]),
        lt_of_le_of_ne hs.2 (fun h2 ↦ by linarith [show γ s 0 = m from h2 ▸ rfl])⟩
    obtain ⟨δ₃, hδ₃_pos, -, hneg₃⟩ := vel_zero_local_sign_pos hL hγ hv₃ hM'_pos
    have hnhds : ∀ᶠ t in 𝓝 t₃, m < γ t 0 ∧ wLo (γ t 0) < γ t 1 := by
      have h1 := (hcont0.continuousAt (x := t₃)).eventually (Ioi_mem_nhds (hm_neg.trans hM'_pos))
      have ht₃_val : 0 < ((fun s ↦ γ s 1) - wLo ∘ fun s ↦ γ s 0) t₃ := by
        change 0 < γ t₃ 1 - wLo (γ t₃ 0)
        rw [hv₃, zero_sub]; exact neg_pos.mpr hwLo_at_M'
      have h2 := ((hcont1.sub (hwLo_c.comp hcont0)).continuousAt (x := t₃)).eventually
        (Ioi_mem_nhds ht₃_val)
      filter_upwards [h1, h2] with t ht1 ht2
      change 0 < γ t 1 - wLo (γ t 0) at ht2
      exact ⟨ht1, by linarith⟩
    obtain ⟨η, hη_pos, hη_ball⟩ := Metric.mem_nhds_iff.mp hnhds
    let ε₃ := min (min (δ₃ / 2) (η / 2)) ((t₁ + T - t₃) / 2)
    have hε₃_pos : 0 < ε₃ := lt_min (lt_min (half_pos hδ₃_pos) (half_pos hη_pos))
      (half_pos (sub_pos.mpr ht₃_lt_T))
    have hε₃_lt_δ : ε₃ < δ₃ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt
      (half_lt_self hδ₃_pos)
    have hε₃_lt_η : ε₃ < η := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt
      (half_lt_self hη_pos)
    let O : Set ℝ := {t | m < γ t 0 ∧ γ t 0 < M' ∧ wLo (γ t 0) < γ t 1 ∧ γ t 1 < wHi (γ t 0)}
    have hO_open : IsOpen O := (isOpen_lt continuous_const hcont0).inter
      ((isOpen_lt hcont0 continuous_const).inter
        ((isOpen_lt (hwLo_c.comp hcont0) hcont1).inter (isOpen_lt hcont1 (hwHi_c.comp hcont0))))
    have hIoc_O : ∀ t ∈ Ioc t₃ (t₃ + ε₃), t ∈ O := fun t ht ↦ by
      have hneg_t : γ t 1 < 0 := hneg₃ t ⟨ht.1, by linarith [ht.2, hε₃_lt_δ]⟩
      have hanti_3 := strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc t₃ (t₃ + ε₃))
        hcont0.continuousOn (fun s _ ↦ (coord_hasDerivAt hγ s).1.hasDerivWithinAt)
        fun s hs ↦ hneg₃ s (by rw [interior_Icc] at hs; exact ⟨hs.1, by linarith [hs.2, hε₃_lt_δ]⟩)
      have hlt_M' : γ t 0 < M' := hanti_3 ⟨le_rfl, by linarith [hε₃_pos]⟩ ⟨ht.1.le, ht.2⟩ ht.1
      have hdist : dist t t₃ < η := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2, hε₃_lt_η]
      have hb : t ∈ {x | m < γ x 0 ∧ wLo (γ x 0) < γ x 1} :=
        hη_ball (Metric.mem_ball.mpr hdist)
      obtain ⟨s, hs, hs0, hs1⟩ := hwHi_val (γ t 0) ⟨hb.1.le, hlt_M'.le⟩
      have hwHi_pos : 0 < wHi (γ t 0) := by
        rw [← hs1]
        exact hpos_Ioo s
          ⟨lt_of_le_of_ne hs.1
             (fun h2 ↦ by linarith [hb.1, hs0, show γ s 0 = m from h2 ▸ rfl]),
           lt_of_le_of_ne hs.2
             (fun h3 ↦ by linarith [hlt_M', hs0, show γ s 0 = M' from h3 ▸ rfl])⟩
      exact ⟨hb.1, hlt_M', hb.2, hneg_t.trans hwHi_pos⟩
    let t₄ := t₃ + ε₃
    let B : Set ℝ := Icc t₄ (t₁ + T) ∩ Oᶜ
    have ht4_le : t₄ ≤ t₁ + T := by
      have hmin : ε₃ ≤ (t₁ + T - t₃) / 2 := min_le_right _ _
      dsimp [t₄]; linarith [ht₃_lt_T]
    have hB_ne : B.Nonempty := ⟨t₁ + T, ⟨ht4_le, le_rfl⟩,
      fun hO ↦ by linarith [hO.2.1, show γ (t₁ + T) 0 = M by rw [hper t₁, ht₁_max]]⟩
    let tstar := sInf B
    have htstar_mem : tstar ∈ B :=
      (isClosed_Icc.inter hO_open.isClosed_compl).csInf_mem hB_ne ⟨t₄, fun _ h ↦ h.1.1⟩
    have ht₃_lt_tstar : t₃ < tstar := by
      have ht4_O : t₄ ∈ O := hIoc_O t₄ ⟨by dsimp [t₄]; linarith, le_rfl⟩
      have hne4 : t₄ ≠ tstar := fun h ↦ htstar_mem.2 (h ▸ ht4_O)
      exact lt_of_lt_of_le (by dsimp [t₄]; linarith) (lt_of_le_of_ne htstar_mem.1.1 hne4).le
    have hIoo_O : ∀ t ∈ Ioo t₃ tstar, t ∈ O := fun t ht ↦ (le_or_gt t t₄).elim
      (fun hle ↦ hIoc_O t ⟨ht.1, hle⟩) fun hgt ↦ by_contra fun hnO ↦
        (not_le_of_gt ht.2) (csInf_le ⟨t₄, fun _ h ↦ h.1.1⟩
          ⟨⟨hgt.le, ht.2.le.trans htstar_mem.1.2⟩, hnO⟩)
    have hlim0 : Tendsto (fun t ↦ γ t 0) (𝓝[<] tstar) (𝓝 (γ tstar 0)) :=
      hcont0.continuousWithinAt
    have hlim1 : Tendsto (fun t ↦ γ t 1 - wLo (γ t 0)) (𝓝[<] tstar)
        (𝓝 (γ tstar 1 - wLo (γ tstar 0))) :=
      (hcont1.sub (hwLo_c.comp hcont0)).continuousWithinAt
    have hlim2 : Tendsto (fun t ↦ wHi (γ t 0) - γ t 1) (𝓝[<] tstar)
        (𝓝 (wHi (γ tstar 0) - γ tstar 1)) :=
      ((hwHi_c.comp hcont0).sub hcont1).continuousWithinAt
    have hcl : γ tstar 0 ∈ Icc m M' ∧ wLo (γ tstar 0) ≤ γ tstar 1 ∧ γ tstar 1 ≤ wHi (γ tstar 0) :=
      ⟨⟨ge_of_tendsto hlim0
          (by filter_upwards [Ioo_mem_nhdsLT ht₃_lt_tstar] with t ht; exact (hIoo_O t ht).1.le),
        le_of_tendsto hlim0
          (by filter_upwards [Ioo_mem_nhdsLT ht₃_lt_tstar] with t ht; exact (hIoo_O t ht).2.1.le)⟩,
       by
        have h := ge_of_tendsto hlim1
          (by filter_upwards [Ioo_mem_nhdsLT ht₃_lt_tstar] with t ht
              exact sub_nonneg.mpr (hIoo_O t ht).2.2.1.le)
        linarith,
       by
        have h := ge_of_tendsto hlim2
          (by filter_upwards [Ioo_mem_nhdsLT ht₃_lt_tstar] with t ht
              exact sub_nonneg.mpr (hIoo_O t ht).2.2.2.le)
        linarith⟩
    have hexists_s : ∃ s ∈ Ioc t₁ t₃, γ tstar = γ s := by
      by_cases hqm : γ tstar 0 = m
      · have hw_m : wLo m = 0 ∧ wHi m = 0 :=
          ⟨(hwLo_eq t₂ ⟨ht₁_lt_t₂.le, le_rfl⟩).trans hv₂,
           (hwHi_eq t₂ ⟨le_rfl, ht₂_lt_t₃.le⟩).trans hv₂⟩
        exact ⟨t₂, ⟨ht₁_lt_t₂, ht₂_lt_t₃.le⟩, ODE.vec2_ext_iff.mpr
          ⟨hqm, by linarith [hcl.2.1, hcl.2.2, hqm ▸ hw_m.1, hqm ▸ hw_m.2, hv₂]⟩⟩
      · by_cases hqM' : γ tstar 0 = M'
        · have hv_nn : 0 ≤ γ tstar 1 := by
            have htend : Tendsto (slope (fun t ↦ γ t 0) tstar) (𝓝[<] tstar) (𝓝 (γ tstar 1)) :=
              ((coord_hasDerivAt hγ tstar).1.tendsto_slope).mono_left
                (nhdsWithin_mono tstar fun _ hx ↦ ne_of_lt hx)
            refine ge_of_tendsto htend ?_
            filter_upwards [Ioo_mem_nhdsLT ht₃_lt_tstar] with t ht
            rw [slope_def_field]
            exact div_nonneg_of_nonpos (by linarith [(hIoo_O t ht).2.1, hqM']) (by linarith [ht.2])
          have hw_M' : wHi M' = 0 := (hwHi_eq t₃ ⟨ht₂_lt_t₃.le, le_rfl⟩).trans hv₃
          exact ⟨t₃, ⟨ht₁_lt_t₂.trans ht₂_lt_t₃, le_rfl⟩, ODE.vec2_ext_iff.mpr
            ⟨hqM', by linarith [hcl.2.2, hqM' ▸ hw_M', hv_nn, hv₃]⟩⟩
        · have hm_lt : m < γ tstar 0 := lt_of_le_of_ne hcl.1.1 (Ne.symm hqm)
          have hM'_lt : γ tstar 0 < M' := lt_of_le_of_ne hcl.1.2 hqM'
          rcases eq_or_lt_of_le hcl.2.1 with h_eq | h_lt
          · obtain ⟨s, hs, hs0, hs1⟩ :=
              hwLo_val (γ tstar 0) ⟨hcl.1.1, by linarith [hcl.1.2, hlt_M, ht₁_max]⟩
            exact ⟨s, ⟨lt_of_le_of_ne hs.1 (fun h1 ↦ by linarith [h1 ▸ ht₁_max]),
              hs.2.trans ht₂_lt_t₃.le⟩, ODE.vec2_ext_iff.mpr ⟨hs0.symm, by rw [← h_eq, hs1]⟩⟩
          · have h_eq : γ tstar 1 = wHi (γ tstar 0) := le_antisymm hcl.2.2
              (not_lt.mp fun hlt ↦ htstar_mem.2 ⟨hm_lt, hM'_lt, h_lt, hlt⟩)
            obtain ⟨s, hs, hs0, hs1⟩ := hwHi_val (γ tstar 0) hcl.1
            exact ⟨s, ⟨ht₁_lt_t₂.trans (lt_of_le_of_ne hs.1
              (fun h2 ↦ by linarith [hm_lt, hs0, show γ s 0 = m from h2 ▸ rfl])), hs.2⟩,
              ODE.vec2_ext_iff.mpr ⟨hs0.symm, by rw [h_eq, hs1]⟩⟩
    obtain ⟨s, hs_Ioc, hs_eq⟩ := hexists_s
    have hshift : ∀ r, γ r = γ (r - (tstar - s)) := eqOn_of_eq_solution hL hγ.hasDerivAt
      (hasDerivAt_shift_sub hγ (tstar - s)) (by rw [sub_sub_cancel, hs_eq])
    rcases le_or_gt s t₂ with hs_le | hs_gt
    · let δ := min ((s - t₁) / 2) ((tstar - t₃) / 2)
      have hδ_pos : 0 < δ :=
        lt_min (half_pos (sub_pos.mpr hs_Ioc.1)) (half_pos (sub_pos.mpr ht₃_lt_tstar))
      have hδ_le1 : δ ≤ (s - t₁) / 2 := min_le_left _ _
      have hδ_le2 : δ ≤ (tstar - t₃) / 2 := min_le_right _ _
      have hr_O := hIoo_O (tstar - δ) ⟨by linarith, by linarith⟩
      have hsd : s - δ ∈ Ioo t₁ t₂ := ⟨by linarith, by linarith⟩
      have hγ_eq : γ (tstar - δ) = γ (s - δ) := by
        simpa [show tstar - δ - (tstar - s) = s - δ by ring] using hshift (tstar - δ)
      have hw := hwLo_eq (s - δ) (Ioo_subset_Icc_self hsd)
      rw [← hγ_eq] at hw; linarith [hr_O.2.2.1]
    · let δ := min ((s - t₂) / 2) ((tstar - t₃) / 2)
      have hδ_pos : 0 < δ :=
        lt_min (half_pos (sub_pos.mpr hs_gt)) (half_pos (sub_pos.mpr ht₃_lt_tstar))
      have hδ_le1 : δ ≤ (s - t₂) / 2 := min_le_left _ _
      have hδ_le2 : δ ≤ (tstar - t₃) / 2 := min_le_right _ _
      have hr_O := hIoo_O (tstar - δ) ⟨by linarith, by linarith⟩
      have hsd : s - δ ∈ Ioo t₂ t₃ := ⟨by linarith, by linarith [hs_Ioc.2]⟩
      have hγ_eq : γ (tstar - δ) = γ (s - δ) := by
        simpa [show tstar - δ - (tstar - s) = s - δ by ring] using hshift (tstar - δ)
      have hw := hwHi_eq (s - δ) (Ioo_subset_Icc_self hsd)
      rw [← hγ_eq] at hw; linarith [hr_O.2.2.2]
  have hper₀ : Function.Periodic γ (t₃ - t₁) := fun t ↦ eqOn_of_eq_solution hL
    (hasDerivAt_shift_add hγ (t₃ - t₁)) hγ.hasDerivAt (t₀ := t₁) (by
      rw [show t₁ + (t₃ - t₁) = t₃ by ring]
      exact ODE.vec2_ext_iff.mpr ⟨hM'_eq.trans ht₁_max.symm, hv₃.trans hv₁.symm⟩) t
  have hm_eq : m = limitCycleMinAmp γ := by
    refine le_antisymm (not_lt.mp fun hgt ↦ ?_) (limitCycleMinAmp_le hγ t₂)
    obtain ⟨t_min, ht_min⟩ := exists_eq_limitCycleMinAmp hγ
    obtain ⟨s, hs, hts⟩ := periodic_exists_mem_Icc (sub_pos.mpr (ht₁_lt_t₂.trans ht₂_lt_t₃))
      hper₀ t₁ t_min
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₁ t₂) hcont0.continuousOn
      (fun r _ ↦ (coord_hasDerivAt hγ r).1.hasDerivWithinAt)
      fun r hr ↦ (hneg_Ioo r (by rwa [interior_Icc] at hr)).le
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₂ t₃) hcont0.continuousOn
      (fun r _ ↦ (coord_hasDerivAt hγ r).1.hasDerivWithinAt)
      fun r hr ↦ (hpos_Ioo r (by rwa [interior_Icc] at hr)).le
    have hs_ge : m ≤ γ s 0 := (le_total s t₂).elim
      (fun hle ↦ hanti ⟨hs.1, hle⟩ ⟨ht₁_lt_t₂.le, le_rfl⟩ hle)
      (fun hge ↦ hmono ⟨le_rfl, ht₂_lt_t₃.le⟩ ⟨hge, by linarith [hs.2]⟩ hge)
    have h0_eq : γ s 0 = limitCycleMinAmp γ := by rw [← hts, ht_min]
    linarith
  exact ⟨t₁, t₂, t₃, ht₁_lt_t₂, ht₂_lt_t₃, ht₁_max, hm_eq, hM'_eq, hv₁, hv₂, hv₃,
    hneg_Ioo, hpos_Ioo, hper₀⟩

/-- Zero-velocity characterization (`T1`, `MT1`): along any `ODE.IsLienard` limit cycle `γ`,
`γ t 1 = 0 ↔ γ t 0 = limitCycleMaxAmp γ ∨ γ t 0 = limitCycleMinAmp γ`. -/
theorem vel_eq_zero_iff_extremal {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hγ : IsLienardLimitCycle μ h V γ T) (t : ℝ) :
    γ t 1 = 0 ↔ γ t 0 = limitCycleMaxAmp γ ∨ γ t 0 = limitCycleMinAmp γ := by
  constructor
  · intro hv
    obtain ⟨t₁, t₂, t₃, ht₁₂, ht₂₃, ht₁_max, ht₂_min, ht₃_max, -, -, -, hneg, hpos, hper₀⟩ :=
      exists_half_cycle_decomposition hL hγ
    obtain ⟨s, hs, hts⟩ := periodic_exists_mem_Icc (sub_pos.mpr (ht₁₂.trans ht₂₃)) hper₀ t₁ t
    have hvs : γ s 1 = 0 := by rw [← hts, hv]
    have hx_eq : γ t 0 = γ s 0 := by rw [hts]
    rw [hx_eq]
    rcases eq_or_lt_of_le hs.1 with rfl | h1s
    · exact Or.inl ht₁_max
    · rcases lt_trichotomy s t₂ with hs2 | rfl | h2s
      · exact absurd hvs (hneg s ⟨h1s, hs2⟩).ne
      · exact Or.inr ht₂_min
      · rcases eq_or_lt_of_le (by linarith [hs.2] : s ≤ t₃) with rfl | hs3
        · exact Or.inl ht₃_max
        · exact absurd hvs (hpos s ⟨h2s, hs3⟩).ne'
  · rintro (hmax | hmin)
    · have hmax_loc : IsLocalMax (fun s ↦ γ s 0) t :=
        Filter.Eventually.of_forall fun s ↦ by simpa [hmax] using le_limitCycleMaxAmp hγ s
      exact hmax_loc.hasDerivAt_eq_zero (coord_hasDerivAt hγ t).1
    · have hmin_loc : IsLocalMin (fun s ↦ γ s 0) t :=
        Filter.Eventually.of_forall fun s ↦ by simpa [hmin] using limitCycleMinAmp_le hγ s
      exact hmin_loc.hasDerivAt_eq_zero (coord_hasDerivAt hγ t).1

/-- Zero-velocity characterization for a symmetric `ODE.IsLienard` limit cycle:
`γ t 1 = 0 ↔ γ t 0 = limitCycleMaxAmp γ ∨ γ t 0 = -limitCycleMaxAmp γ`. -/
theorem vel_eq_zero_iff_symm_extremal {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hγ : IsSymmLienardLimitCycle μ h V γ T) (t : ℝ) :
    γ t 1 = 0 ↔ γ t 0 = limitCycleMaxAmp γ ∨ γ t 0 = -limitCycleMaxAmp γ := by
  rw [vel_eq_zero_iff_extremal hL (isSymmLienardLimitCycle_iff.mp hγ).1 t,
    limitCycleMinAmp_eq_neg_maxAmp hγ]

/-- Existence on the upper branch (`x₂ ≥ 0`, Fig. 4 `A_f`) at any position
`x₁ ∈ [xmin, xmax]`. -/
theorem exists_upper_branch_of_mem_Icc {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hγ : IsLienardLimitCycle μ h V γ T) {x₁ : ℝ}
    (hx₁ : x₁ ∈ Icc (limitCycleMinAmp γ) (limitCycleMaxAmp γ)) :
    ∃ t : ℝ, γ t 0 = x₁ ∧ 0 ≤ γ t 1 := by
  obtain ⟨_, t₂, t₃, _, ht₂₃, _, ht₂_min, ht₃_max, _, hv₂, hv₃, _, hpos, _⟩ :=
    exists_half_cycle_decomposition hL hγ
  have hcont0 : Continuous fun s ↦ γ s 0 := (ODE.continuous_iff_coord.mp hγ.continuous).1
  obtain ⟨t, ht_mem, ht0⟩ := intermediate_value_Icc ht₂₃.le hcont0.continuousOn
    (by rwa [ht₂_min, ht₃_max] : x₁ ∈ Icc (γ t₂ 0) (γ t₃ 0))
  refine ⟨t, ht0, ?_⟩
  rcases eq_or_lt_of_le ht_mem.1 with rfl | h1
  · exact hv₂.ge
  · rcases eq_or_lt_of_le ht_mem.2 with rfl | h2
    · exact hv₃.ge
    · exact (hpos t ⟨h1, h2⟩).le

/-- Existence on the lower branch (`x₂ ≤ 0`, Fig. 4 `A'_f`) at any position
`x₁ ∈ [xmin, xmax]`. -/
theorem exists_lower_branch_of_mem_Icc {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hγ : IsLienardLimitCycle μ h V γ T) {x₁ : ℝ}
    (hx₁ : x₁ ∈ Icc (limitCycleMinAmp γ) (limitCycleMaxAmp γ)) :
    ∃ t : ℝ, γ t 0 = x₁ ∧ γ t 1 ≤ 0 := by
  obtain ⟨t₁, t₂, _, ht₁₂, _, ht₁_max, ht₂_min, _, hv₁, hv₂, _, hneg, _, _⟩ :=
    exists_half_cycle_decomposition hL hγ
  have hcont0 : Continuous fun s ↦ γ s 0 := (ODE.continuous_iff_coord.mp hγ.continuous).1
  obtain ⟨t, ht_mem, ht0⟩ := intermediate_value_Icc' ht₁₂.le hcont0.continuousOn
    (by rwa [ht₂_min, ht₁_max] : x₁ ∈ Icc (γ t₂ 0) (γ t₁ 0))
  refine ⟨t, ht0, ?_⟩
  rcases eq_or_lt_of_le ht_mem.1 with rfl | h1
  · exact hv₁.le
  · rcases eq_or_lt_of_le ht_mem.2 with rfl | h2
    · exact hv₂.le
    · exact (hneg t ⟨h1, h2⟩).le

/-- Strict upper-branch point (`x₂ > 0`) for interior positions `x₁ ∈ (xmin, xmax)`. -/
theorem exists_upper_branch_of_mem_Ioo {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hγ : IsLienardLimitCycle μ h V γ T) {x₁ : ℝ}
    (hx₁ : x₁ ∈ Ioo (limitCycleMinAmp γ) (limitCycleMaxAmp γ)) :
    ∃ t : ℝ, γ t 0 = x₁ ∧ 0 < γ t 1 := by
  obtain ⟨t, ht0, ht1⟩ := exists_upper_branch_of_mem_Icc hL hγ (Ioo_subset_Icc_self hx₁)
  refine ⟨t, ht0, lt_of_le_of_ne ht1 fun h0 ↦ ?_⟩
  rcases (vel_eq_zero_iff_extremal hL hγ t).mp h0.symm with hmax | hmin
  · linarith [hx₁.2, ht0, hmax]
  · linarith [hx₁.1, ht0, hmin]

/-- Strict lower-branch point (`x₂ < 0`) for interior positions `x₁ ∈ (xmin, xmax)`. -/
theorem exists_lower_branch_of_mem_Ioo {μ : ℝ} {h V : ℝ → ℝ} (hL : ODE.IsLienard μ h V)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hγ : IsLienardLimitCycle μ h V γ T) {x₁ : ℝ}
    (hx₁ : x₁ ∈ Ioo (limitCycleMinAmp γ) (limitCycleMaxAmp γ)) :
    ∃ t : ℝ, γ t 0 = x₁ ∧ γ t 1 < 0 := by
  obtain ⟨t, ht0, ht1⟩ := exists_lower_branch_of_mem_Icc hL hγ (Ioo_subset_Icc_self hx₁)
  refine ⟨t, ht0, lt_of_le_of_ne ht1 fun h0 ↦ ?_⟩
  rcases (vel_eq_zero_iff_extremal hL hγ t).mp h0 with hmax | hmin
  · linarith [hx₁.2, ht0, hmax]
  · linarith [hx₁.1, ht0, hmin]

end GeneralGeometry

/-! ### 3. Explicit Polynomial `IsLienard` Symmetric Limit-Cycle Witness -/

section PolynomialWitness

/-- Confining sextic potential `V(x) = x²/2 - x⁴/16 + x⁶/96` admitting an exact algebraic
limit cycle under van der Pol damping `h(x) = x² - 1` and `μ = 1`. -/
noncomputable def witnessPotential (x : ℝ) : ℝ :=
  x ^ 2 / 2 - x ^ 4 / 16 + x ^ 6 / 96

theorem witnessPotential_def (x : ℝ) :
    witnessPotential x = x ^ 2 / 2 - x ^ 4 / 16 + x ^ 6 / 96 := by
  unfold witnessPotential; rfl

@[simp, grind =]
theorem witnessPotential_apply (x : ℝ) :
    witnessPotential x = x ^ 2 / 2 - x ^ 4 / 16 + x ^ 6 / 96 := by
  unfold witnessPotential; rfl

/-- Derivative formula `V'(x) = x (1 - x²/4 + x⁴/16)` for `witnessPotential`. -/
theorem deriv_witnessPotential (x : ℝ) :
    deriv witnessPotential x = x * (1 - x ^ 2 / 4 + x ^ 4 / 16) := by
  have hd : HasDerivAt witnessPotential (x * (1 - x ^ 2 / 4 + x ^ 4 / 16)) x := by
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) x x :=
      ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
    have h4 : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 16) (x ^ 3 / 4) x :=
      ((hasDerivAt_pow 4 x).div_const 16).congr_deriv (by ring)
    have h6 : HasDerivAt (fun s : ℝ ↦ s ^ 6 / 96) (x ^ 5 / 16) x :=
      ((hasDerivAt_pow 6 x).div_const 96).congr_deriv (by ring)
    have heq : witnessPotential = fun s : ℝ ↦ s ^ 2 / 2 - s ^ 4 / 16 + s ^ 6 / 96 :=
      funext witnessPotential_apply
    rw [heq]
    exact ((h2.sub h4).add h6).congr_deriv (by ring)
  exact hd.deriv

/-- Verification that `(1, ODE.vanDerPolDamping, witnessPotential)` satisfies `ODE.IsLienard`. -/
theorem isLienard_witness : ODE.IsLienard 1 ODE.vanDerPolDamping witnessPotential where
  mu_pos := zero_lt_one
  contDiff_h := (ODE.isLienard_vanDerPol zero_lt_one).contDiff_h
  even_h := (ODE.isLienard_vanDerPol zero_lt_one).even_h
  contDiff_V := by
    have heq : witnessPotential = fun x : ℝ ↦ x ^ 2 / 2 - x ^ 4 / 16 + x ^ 6 / 96 :=
      funext witnessPotential_apply
    rw [heq]
    exact (((contDiff_id.pow 2).div_const 2).sub ((contDiff_id.pow 4).div_const 16)).add
      ((contDiff_id.pow 6).div_const 96)
  even_V := fun x ↦ by simp only [witnessPotential_apply]; ring
  deriv_V_pos := fun x hx ↦ by
    rw [deriv_witnessPotential]
    exact mul_pos hx (by nlinarith [sq_nonneg (x ^ 2 / 4 - 1 / 2)])
  tendsto_V_atTop := by
    have hbound : ∀ x : ℝ, (39 / 96 : ℝ) * x ^ 2 ≤ witnessPotential x := fun x ↦ by
      rw [witnessPotential_apply]; nlinarith [sq_nonneg (x * (x ^ 2 - 3))]
    exact tendsto_atTop_mono hbound
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by norm_num))
  exists_damping_zero := (ODE.isLienard_vanDerPol zero_lt_one).exists_damping_zero
  tendsto_dampingPrim_atTop := (ODE.isLienard_vanDerPol zero_lt_one).tendsto_dampingPrim_atTop

/-- Angle-to-time map `t(θ) = ∫₀^θ (1 + sin u cos u)⁻¹ du`. -/
noncomputable def witnessTimeMap (θ : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..θ, (1 + Real.sin u * Real.cos u)⁻¹

theorem witnessTimeMap_def (θ : ℝ) :
    witnessTimeMap θ = ∫ u in (0 : ℝ)..θ, (1 + Real.sin u * Real.cos u)⁻¹ := by
  unfold witnessTimeMap; rfl

private lemma witnessTimeMap_integrand_bounds (u : ℝ) :
    (1 / 2 : ℝ) ≤ 1 + Real.sin u * Real.cos u ∧ 1 + Real.sin u * Real.cos u ≤ 3 / 2 := by
  have h1 : 0 ≤ (Real.sin u + Real.cos u) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (Real.sin u - Real.cos u) ^ 2 := sq_nonneg _
  have hid := Real.sin_sq_add_cos_sq u
  constructor <;> nlinarith

private lemma continuous_witnessTimeMap_integrand :
    Continuous (fun u : ℝ ↦ (1 + Real.sin u * Real.cos u)⁻¹) :=
  (continuous_const.add (Real.continuous_sin.mul Real.continuous_cos)).inv₀ fun u h ↦ by
    change 1 + Real.sin u * Real.cos u = 0 at h
    linarith [(witnessTimeMap_integrand_bounds u).1]

/-- Derivative of `witnessTimeMap` at `θ` is `(1 + sin θ cos θ)⁻¹`. -/
theorem hasDerivAt_witnessTimeMap (θ : ℝ) :
    HasDerivAt witnessTimeMap ((1 + Real.sin θ * Real.cos θ)⁻¹) θ := by
  have heq : witnessTimeMap = fun φ ↦ ∫ u in (0 : ℝ)..φ, (1 + Real.sin u * Real.cos u)⁻¹ :=
    funext witnessTimeMap_def
  rw [heq]
  exact intervalIntegral.integral_hasDerivAt_right
    (continuous_witnessTimeMap_integrand.intervalIntegrable 0 θ)
    (continuous_witnessTimeMap_integrand.stronglyMeasurableAtFilter volume (𝓝 θ))
    continuous_witnessTimeMap_integrand.continuousAt

/-- `witnessTimeMap` is strictly increasing on `ℝ`. -/
theorem strictMono_witnessTimeMap : StrictMono witnessTimeMap :=
  strictMono_of_deriv_pos fun θ ↦ by
    rw [(hasDerivAt_witnessTimeMap θ).deriv]
    exact inv_pos.mpr (by linarith [(witnessTimeMap_integrand_bounds θ).1])

/-- Half-period shift identity `witnessTimeMap (θ + π) = witnessTimeMap θ + witnessTimeMap π`. -/
theorem witnessTimeMap_add_pi (θ : ℝ) :
    witnessTimeMap (θ + Real.pi) = witnessTimeMap θ + witnessTimeMap Real.pi := by
  let g : ℝ → ℝ := fun φ ↦ witnessTimeMap (φ + Real.pi) - witnessTimeMap φ
  have hg_d : ∀ φ : ℝ, HasDerivAt g 0 φ := fun φ ↦ by
    have h1 : HasDerivAt (fun u ↦ witnessTimeMap (u + Real.pi))
        ((1 + Real.sin (φ + Real.pi) * Real.cos (φ + Real.pi))⁻¹) φ := by
      simpa [Function.comp_def] using
        (hasDerivAt_witnessTimeMap (φ + Real.pi)).scomp φ ((hasDerivAt_id φ).add_const Real.pi)
    refine (h1.sub (hasDerivAt_witnessTimeMap φ)).congr_deriv ?_
    rw [Real.sin_add_pi, Real.cos_add_pi]; ring
  have hg_const := is_const_of_deriv_eq_zero
    (fun φ ↦ (hg_d φ).differentiableAt) (fun φ ↦ (hg_d φ).deriv) θ 0
  have hg0 : witnessTimeMap (0 + Real.pi) - witnessTimeMap 0 = witnessTimeMap Real.pi := by
    rw [zero_add, witnessTimeMap_def 0, intervalIntegral.integral_same, sub_zero]
  change witnessTimeMap (θ + Real.pi) - witnessTimeMap θ =
    witnessTimeMap (0 + Real.pi) - witnessTimeMap 0 at hg_const
  linarith

/-- Half-period `T_half = witnessTimeMap π > 0` of the algebraic limit-cycle witness. -/
noncomputable def witnessHalfPeriod : ℝ :=
  witnessTimeMap Real.pi

theorem witnessHalfPeriod_def : witnessHalfPeriod = witnessTimeMap Real.pi := by
  unfold witnessHalfPeriod; rfl

/-- Positivity of `witnessHalfPeriod`. -/
theorem witnessHalfPeriod_pos : 0 < witnessHalfPeriod := by
  rw [witnessHalfPeriod_def]
  have h0 : witnessTimeMap 0 = 0 := by rw [witnessTimeMap_def, intervalIntegral.integral_same]
  rw [← h0]
  exact strictMono_witnessTimeMap Real.pi_pos

private lemma witnessTimeMap_surjective : Function.Surjective witnessTimeMap := by
  let g : ℝ → ℝ := fun θ ↦ witnessTimeMap θ - (2 / 3 : ℝ) * θ
  have hg_mono : Monotone g := by
    refine monotone_of_deriv_nonneg (fun θ ↦ ((hasDerivAt_witnessTimeMap θ).sub
      ((hasDerivAt_id θ).const_mul (2 / 3))).differentiableAt) fun θ ↦ ?_
    have hd := ((hasDerivAt_witnessTimeMap θ).sub ((hasDerivAt_id θ).const_mul (2 / 3))).deriv
    change deriv g θ = (1 + Real.sin θ * Real.cos θ)⁻¹ - (2 / 3) * 1 at hd
    rw [hd]
    have hinv : (2 / 3 : ℝ) ≤ (1 + Real.sin θ * Real.cos θ)⁻¹ := by
      rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by linarith [(witnessTimeMap_integrand_bounds θ).1])
        (witnessTimeMap_integrand_bounds θ).2
    linarith
  have hg0 : g 0 = 0 := by simp [g, witnessTimeMap_def, intervalIntegral.integral_same]
  have ht_top : Tendsto witnessTimeMap atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_ge_atTop 0 |>.mono fun θ hθ ↦ by
      have := hg0 ▸ hg_mono hθ
      change 0 ≤ witnessTimeMap θ - (2 / 3) * θ at this; dsimp only [id_eq]; linarith)
      (tendsto_id.const_mul_atTop (show (0 : ℝ) < 2 / 3 by norm_num))
  have ht_bot : Tendsto witnessTimeMap atBot atBot :=
    tendsto_atBot_mono' atBot (eventually_le_atBot 0 |>.mono fun θ hθ ↦ by
      have := hg0 ▸ hg_mono hθ
      change witnessTimeMap θ - (2 / 3) * θ ≤ 0 at this; dsimp only [id_eq]; linarith)
      (tendsto_id.const_mul_atBot (show (0 : ℝ) < 2 / 3 by norm_num))
  intro t
  obtain ⟨a, ha⟩ := (tendsto_atBot.mp ht_bot t).exists
  obtain ⟨b, hb⟩ := (tendsto_atTop.mp ht_top t).exists
  have hab : a ≤ b := not_lt.mp fun hlt ↦ by linarith [strictMono_witnessTimeMap hlt]
  have hcont : Continuous witnessTimeMap :=
    continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_witnessTimeMap θ).continuousAt
  obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨ha, hb⟩
  exact ⟨θ, hθ⟩

private noncomputable def witnessTimeMapOrderIso : ℝ ≃o ℝ where
  toEquiv := Equiv.ofBijective witnessTimeMap
    ⟨strictMono_witnessTimeMap.injective, witnessTimeMap_surjective⟩
  map_rel_iff' := strictMono_witnessTimeMap.le_iff_le

/-- Angle parameterization `θ(t)` solving `θ'(t) = 1 + sin(θ(t)) cos(θ(t))`, inverse to
`witnessTimeMap`. -/
noncomputable def witnessTheta (t : ℝ) : ℝ :=
  witnessTimeMapOrderIso.symm t

@[simp]
theorem witnessTimeMap_witnessTheta (t : ℝ) : witnessTimeMap (witnessTheta t) = t := by
  change witnessTimeMap (witnessTimeMapOrderIso.symm t) = t
  exact witnessTimeMapOrderIso.apply_symm_apply t

@[simp]
theorem witnessTheta_witnessTimeMap (θ : ℝ) : witnessTheta (witnessTimeMap θ) = θ := by
  change witnessTimeMapOrderIso.symm (witnessTimeMap θ) = θ
  exact witnessTimeMapOrderIso.symm_apply_apply θ

/-- Continuity of `witnessTheta`. -/
theorem continuous_witnessTheta : Continuous witnessTheta :=
  witnessTimeMapOrderIso.symm.continuous

/-- Exact differential equation `θ'(t) = 1 + sin(θ(t)) cos(θ(t))` for `witnessTheta`. -/
theorem hasDerivAt_witnessTheta (t : ℝ) :
    HasDerivAt witnessTheta (1 + Real.sin (witnessTheta t) * Real.cos (witnessTheta t)) t := by
  have hne : (1 + Real.sin (witnessTheta t) * Real.cos (witnessTheta t))⁻¹ ≠ 0 :=
    inv_ne_zero (by linarith [(witnessTimeMap_integrand_bounds (witnessTheta t)).1])
  have hinv := HasDerivAt.of_local_left_inverse continuous_witnessTheta.continuousAt
    (hasDerivAt_witnessTimeMap (witnessTheta t)) hne
    (Eventually.of_forall witnessTimeMap_witnessTheta)
  simpa only [inv_inv] using hinv

/-- Half-period shift `witnessTheta (t + witnessHalfPeriod) = witnessTheta t + π`. -/
theorem witnessTheta_add_halfPeriod (t : ℝ) :
    witnessTheta (t + witnessHalfPeriod) = witnessTheta t + Real.pi := by
  apply strictMono_witnessTimeMap.injective
  rw [witnessTimeMap_witnessTheta, witnessTimeMap_add_pi, witnessTimeMap_witnessTheta,
    witnessHalfPeriod_def]

/-- Exact algebraic symmetric limit-cycle orbit
`γ(t) = (2 sin θ(t), 2 cos θ(t) + 2 sin θ(t) cos² θ(t))` for `(1, x² - 1, witnessPotential)`. -/
noncomputable def witnessOrbit (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ODE.vec2 (2 * Real.sin (witnessTheta t))
    (2 * Real.cos (witnessTheta t) + 2 * Real.sin (witnessTheta t) * Real.cos (witnessTheta t) ^ 2)

theorem witnessOrbit_def (t : ℝ) :
    witnessOrbit t = ODE.vec2 (2 * Real.sin (witnessTheta t))
      (2 * Real.cos (witnessTheta t) +
        2 * Real.sin (witnessTheta t) * Real.cos (witnessTheta t) ^ 2) := by
  unfold witnessOrbit; rfl

@[simp]
theorem witnessOrbit_zero_coord (t : ℝ) :
    witnessOrbit t 0 = 2 * Real.sin (witnessTheta t) := by
  rw [witnessOrbit_def, ODE.vec2_zero]

@[simp]
theorem witnessOrbit_one_coord (t : ℝ) :
    witnessOrbit t 1 =
      2 * Real.cos (witnessTheta t) +
        2 * Real.sin (witnessTheta t) * Real.cos (witnessTheta t) ^ 2 := by
  rw [witnessOrbit_def, ODE.vec2_one]

/-- The explicit orbit `witnessOrbit` is a symmetric `ODE.IsLienard` limit cycle of period
`2 * witnessHalfPeriod` under `μ = 1`, `h = ODE.vanDerPolDamping`, and `V = witnessPotential`. -/
theorem isSymmLienardLimitCycle_witness :
    IsSymmLienardLimitCycle 1 ODE.vanDerPolDamping witnessPotential witnessOrbit
      (2 * witnessHalfPeriod) := by
  rw [isSymmLienardLimitCycle_iff, isLienardLimitCycle_iff]
  have hhalf : ∀ t, witnessOrbit (t + witnessHalfPeriod) = -witnessOrbit t := fun t ↦ by
    rw [ODE.vec2_ext_iff]
    simp only [witnessOrbit_zero_coord, witnessOrbit_one_coord, PiLp.neg_apply,
      witnessTheta_add_halfPeriod, Real.sin_add_pi, Real.cos_add_pi]
    constructor <;> ring
  refine ⟨⟨by linarith [witnessHalfPeriod_pos], ?_, ?_, ?_⟩, ?_⟩
  · intro t
    rw [show t + 2 * witnessHalfPeriod = (t + witnessHalfPeriod) + witnessHalfPeriod by ring,
      hhalf, hhalf, neg_neg]
  · refine ⟨0, witnessTimeMap (Real.pi / 2), fun heq ↦ ?_⟩
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
    have hth0 : witnessTheta 0 = 0 := by
      have hz : witnessTimeMap 0 = 0 := by
        rw [witnessTimeMap_def, intervalIntegral.integral_same]
      conv_lhs => rw [← hz]
      exact witnessTheta_witnessTimeMap 0
    simp only [witnessOrbit_zero_coord, hth0, witnessTheta_witnessTimeMap, Real.sin_zero,
      Real.sin_pi_div_two] at h0
    norm_num at h0
  · intro t
    have hθ := hasDerivAt_witnessTheta t
    have hs : HasDerivAt (fun r ↦ Real.sin (witnessTheta r))
        (Real.cos (witnessTheta t) * (1 + Real.sin (witnessTheta t) * Real.cos (witnessTheta t)))
        t := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_sin (witnessTheta t)).comp t hθ
    have hc : HasDerivAt (fun r ↦ Real.cos (witnessTheta r))
        (-Real.sin (witnessTheta t) * (1 + Real.sin (witnessTheta t) * Real.cos (witnessTheta t)))
        t := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_cos (witnessTheta t)).comp t hθ
    have hd0 : HasDerivAt (fun r ↦ witnessOrbit r 0) (witnessOrbit t 1) t := by
      have heq0 : (fun r ↦ witnessOrbit r 0) = fun r ↦ 2 * Real.sin (witnessTheta r) :=
        funext witnessOrbit_zero_coord
      rw [heq0, witnessOrbit_one_coord]
      exact (hs.const_mul 2).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun r ↦ witnessOrbit r 1)
        (-1 * ODE.vanDerPolDamping (witnessOrbit t 0) * witnessOrbit t 1 -
          deriv witnessPotential (witnessOrbit t 0)) t := by
      have heq1 : (fun r ↦ witnessOrbit r 1) = fun r ↦
          2 * Real.cos (witnessTheta r) +
            2 * Real.sin (witnessTheta r) * Real.cos (witnessTheta r) ^ 2 :=
        funext witnessOrbit_one_coord
      rw [heq1]
      have hc2 : HasDerivAt (fun r ↦ Real.cos (witnessTheta r) ^ 2)
          (2 * Real.cos (witnessTheta t) *
            (-Real.sin (witnessTheta t) *
              (1 + Real.sin (witnessTheta t) * Real.cos (witnessTheta t)))) t := by
        refine (((hasDerivAt_pow 2 (Real.cos (witnessTheta t))).comp t hc).congr_deriv ?_)
        norm_num
      have hterm2 := (hs.const_mul 2).mul hc2
      refine ((hc.const_mul 2).add hterm2).congr_deriv ?_
      rw [witnessOrbit_zero_coord, witnessOrbit_one_coord, ODE.vanDerPolDamping_apply,
        deriv_witnessPotential]
      have hcs2 : Real.cos (witnessTheta t) ^ 2 = 1 - Real.sin (witnessTheta t) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (witnessTheta t)]
      have hcs4 : Real.cos (witnessTheta t) ^ 4 = (1 - Real.sin (witnessTheta t) ^ 2) ^ 2 := by
        rw [show Real.cos (witnessTheta t) ^ 4 = (Real.cos (witnessTheta t) ^ 2) ^ 2 by ring,
          hcs2]
      ring_nf
      rw [show Real.cos (witnessTheta t) ^ 3 =
        Real.cos (witnessTheta t) * Real.cos (witnessTheta t) ^ 2 by ring, hcs4, hcs2]
      ring
    have hfield :
        ODE.classicalLienardField 1 ODE.vanDerPolDamping witnessPotential (witnessOrbit t) =
          ODE.vec2 (witnessOrbit t 1) (-1 * ODE.vanDerPolDamping (witnessOrbit t 0) *
            witnessOrbit t 1 - deriv witnessPotential (witnessOrbit t 0)) := by
      rw [ODE.vec2_ext_iff]; simp
    rw [hfield]
    exact ODE.hasDerivAt_iff_coord.mpr ⟨hd0, hd1⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨t + witnessHalfPeriod, hhalf t⟩

/-- Exact maximum amplitude `limitCycleMaxAmp witnessOrbit = 2`. -/
theorem limitCycleMaxAmp_witness : limitCycleMaxAmp witnessOrbit = 2 := by
  have hlc := (isSymmLienardLimitCycle_iff.mp isSymmLienardLimitCycle_witness).1
  refine le_antisymm ?_ ?_
  · rw [limitCycleMaxAmp_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    change witnessOrbit t 0 ≤ 2
    rw [witnessOrbit_zero_coord]
    linarith [Real.sin_le_one (witnessTheta t)]
  · have hle := le_limitCycleMaxAmp hlc (witnessTimeMap (Real.pi / 2))
    simpa [witnessOrbit_zero_coord, Real.sin_pi_div_two] using hle

/-- Joint satisfiability of `ODE.IsLienard`, `HasUniquePositiveRoot`, and
`IsSymmLienardLimitCycle` on the explicit polynomial witness under standard Lean axioms. -/
theorem witness_joint_satisfiability :
    ODE.IsLienard 1 ODE.vanDerPolDamping witnessPotential ∧
      HasUniquePositiveRoot ODE.vanDerPolDamping 1 ∧
      IsSymmLienardLimitCycle 1 ODE.vanDerPolDamping witnessPotential witnessOrbit
        (2 * witnessHalfPeriod) ∧
      limitCycleMaxAmp witnessOrbit = 2 :=
  ⟨isLienard_witness, hasUniquePositiveRoot_vanDerPol, isSymmLienardLimitCycle_witness,
    limitCycleMaxAmp_witness⟩

end PolynomialWitness

end Papers.arxiv_2407_03435
