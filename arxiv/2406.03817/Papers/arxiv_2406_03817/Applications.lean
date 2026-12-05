module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziluo Zhang, Shurui Yuan, Shigeyuki Komura,
   "Field Theory of Active Brownian Particles with Dry Friction", arXiv:2406.03817 (v1),
   https://arxiv.org/abs/2406.03817, DOI: https://doi.org/10.1088/1367-2630/ad748e. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03817.Model
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Physical Parameter Scaling and Euler–Maruyama Discretization

Formalizes the Stokes–Einstein–Sutherland physical parameter equivalence and radius scaling from
Section 6 (`sec:discussion`, `main.tex:1191-1241`) and the Euler–Maruyama numerical scheme,
ensemble MSD diffusion estimator, zero-noise relaxation, and discrete-time free-diffusion limits
from Appendix B (`app:Numerical`, `main.tex:1340-1356`) of Ziluo Zhang, Shurui Yuan, and Shigeyuki
Komura, *Field Theory of Active Brownian Particles with Dry Friction* (`arXiv:2406.03817v1`).

## Main declarations

- `dimensionlessFriction2D` and `stokesEinsteinBeta2D`: the 2D dimensionless dry-friction
  parameter $\beta^{(2)}$ and its physical Stokes–Einstein–Sutherland representation.
- `stokesEinstein_beta2D_eq` and `stokesEinstein_beta2D_strictAnti_radius`: exact identity
  $\beta^{(2)} = \mathrm{e}^{-1/4}\frac{F}{6\pi\eta a}\sqrt{\frac{2m}{\pi k_{\mathrm{B}} T}}$
  and strict radius monotonicity when $F = c m$ (`main.tex:1222-1227`).
- `eulerMaruyamaStep`, `eulerMaruyamaTraj`, and `msdDiffusionEstimator`: single-step and
  $M$-step Euler–Maruyama updates (`main.tex:1345-1347`) and the $N$-particle ensemble MSD
  diffusion estimator (`main.tex:1353`).
- `eulerMaruyamaTraj_zeroNoise_norm_sub_selfPropulsion` and
  `tendsto_eulerMaruyamaTraj_zeroNoise_vel`: exact geometric relaxation toward $\mathbf{w}_\theta$
  with contraction factor $|1 - \gamma\Delta t| < 1$ when $0 < \gamma\Delta t < 2$.
- `freeVelocitySecondMoment`, `tendsto_freeVelocitySecondMoment`, `freeDiffusionMsd`, and
  `tendsto_freeDiffusionMsd_div`: exact discrete-time free-diffusion velocity second-moment
  recurrence and exact asymptotic MSD estimator limit $D$ as $M \to \infty$.

## Source correspondence

- `eq:2d_dimensionless_para` (`main.tex:990`): `dimensionlessFriction2D`
- Equation 55 (`main.tex:1222`): `stokesEinsteinBeta2D`, `stokesEinstein_beta2D_intermediate_eq`,
  `stokesEinstein_beta2D_eq`
- Colloidal radius scaling (`main.tex:1224-1227`): `stokesEinstein_beta2D_strictAnti_radius`
- Equations 63a–c (`main.tex:1345-1347`): `eulerMaruyamaStep`, `eulerMaruyamaTraj`
- Equation 64 (`main.tex:1353`): `msdDiffusionEstimator`

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2406_03817

open Filter Topology Finset

/-! ### Stokes–Einstein–Sutherland physical parameter identity -/

/-- Two-dimensional dimensionless dry-friction parameter
$\beta^{(2)} = \mathrm{e}^{-1/4}\sqrt{2/\pi}\,\mu / (\Omega \gamma)$. -/
noncomputable def dimensionlessFriction2D (μ Ω γ : ℝ) : ℝ :=
  Real.exp (-(1 / 4 : ℝ)) * (Real.sqrt (2 / Real.pi) * (μ / (Ω * γ)))

theorem dimensionlessFriction2D_def (μ Ω γ : ℝ) :
    dimensionlessFriction2D μ Ω γ =
      Real.exp (-(1 / 4 : ℝ)) * (Real.sqrt (2 / Real.pi) * (μ / (Ω * γ))) := by
  simp [dimensionlessFriction2D]

@[simp]
theorem dimensionlessFriction2D_zero_friction (Ω γ : ℝ) :
    dimensionlessFriction2D 0 Ω γ = 0 := by
  simp [dimensionlessFriction2D]

/-- Stokes–Einstein–Sutherland physical expression for $\beta^{(2)}$ in terms of dry friction
force $F$, fluid viscosity $\eta$, particle radius $a$, mass $m$, Boltzmann constant
$k_{\mathrm{B}}$, and temperature $T$. -/
noncomputable def stokesEinsteinBeta2D (F η a m kB T : ℝ) : ℝ :=
  Real.exp (-(1 / 4 : ℝ)) * (F / (6 * Real.pi * η * a)) *
    Real.sqrt ((2 * m) / (Real.pi * kB * T))

theorem stokesEinsteinBeta2D_def (F η a m kB T : ℝ) :
    stokesEinsteinBeta2D F η a m kB T =
      Real.exp (-(1 / 4 : ℝ)) * (F / (6 * Real.pi * η * a)) *
        Real.sqrt ((2 * m) / (Real.pi * kB * T)) := by
  simp [stokesEinsteinBeta2D]

@[simp]
theorem stokesEinsteinBeta2D_zero_force (η a m kB T : ℝ) :
    stokesEinsteinBeta2D 0 η a m kB T = 0 := by
  simp [stokesEinsteinBeta2D]

/-- Intermediate physical form in Eq. 55 (`main.tex:1222`): substituting $\Gamma = m\gamma$,
$F = m\mu$, and $\Omega^2 = D\gamma$ rewrites $\beta^{(2)}$ in terms of $F$, $m$, $D$, and
$\Gamma$. -/
theorem stokesEinstein_beta2D_intermediate_eq {m η a kB T Ω Γ γ F μ D : ℝ}
    (hm : 0 < m) (hη : 0 < η) (ha : 0 < a) (hkB : 0 < kB) (hT : 0 < T) (hΩ : 0 < Ω)
    (hΓ : Γ = m * γ) (hF : F = m * μ) (hStokes : Γ = 6 * Real.pi * η * a)
    (hEin : D = kB * T / Γ) (hΩsq : Ω ^ 2 = D * γ) :
    Real.exp (-(1 / 4 : ℝ)) * (Real.sqrt (2 / Real.pi) * (μ / (Ω * γ))) =
      Real.exp (-(1 / 4 : ℝ)) * F * Real.sqrt ((2 * m) / (Real.pi * D * Γ ^ 3)) := by
  have hΓpos : 0 < Γ := by
    rw [hStokes]
    positivity
  have hγpos : 0 < γ := by
    have : 0 < m * γ := hΓ ▸ hΓpos
    exact pos_of_mul_pos_right this hm.le
  have hDpos : 0 < D := by
    rw [hEin]
    positivity
  have hΩeq : Ω = Real.sqrt (D * γ) := by
    rw [← hΩsq, Real.sqrt_sq hΩ.le]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt :
      Real.sqrt (2 / Real.pi) / (Ω * Γ) = Real.sqrt ((2 * m) / (Real.pi * D * Γ ^ 3)) := by
    rw [hΩeq, ← Real.sqrt_sq hΓpos.le, ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_div (by positivity)]
    congr 1
    rw [hΓ]
    have hgm : Real.sqrt (γ ^ 2 * m ^ 2) = γ * m := by
      rw [← mul_pow, Real.sqrt_sq (by positivity)]
    field_simp [hm.ne', hγpos.ne', hDpos.ne', hpi.ne']
    rw [hgm]
    ring
  calc
    Real.exp (-(1 / 4 : ℝ)) * (Real.sqrt (2 / Real.pi) * (μ / (Ω * γ)))
        = Real.exp (-(1 / 4 : ℝ)) * (m * μ) * (Real.sqrt (2 / Real.pi) / (Ω * (m * γ))) := by
            field_simp [hm.ne', hγpos.ne', hΩ.ne']
    _ = Real.exp (-(1 / 4 : ℝ)) * F * (Real.sqrt (2 / Real.pi) / (Ω * Γ)) := by
          rw [← hF, ← hΓ]
    _ = Real.exp (-(1 / 4 : ℝ)) * F * Real.sqrt ((2 * m) / (Real.pi * D * Γ ^ 3)) := by
          rw [hsqrt]

/-- Stokes–Einstein–Sutherland physical parameter identity (Eq. 55, `main.tex:1222`):
under $\Gamma = m\gamma$, $F = m\mu$, $\Gamma = 6\pi\eta a$, $D = k_{\mathrm{B}}T/\Gamma$,
and $\Omega^2 = D\gamma$, the dimensionless parameter $\beta^{(2)}$ equals
$\mathrm{e}^{-1/4} \frac{F}{6\pi\eta a} \sqrt{\frac{2m}{\pi k_{\mathrm{B}} T}}$. -/
theorem stokesEinstein_beta2D_eq {m η a kB T Ω Γ γ F μ D : ℝ}
    (hm : 0 < m) (hη : 0 < η) (ha : 0 < a) (hkB : 0 < kB) (hT : 0 < T) (hΩ : 0 < Ω)
    (hΓ : Γ = m * γ) (hF : F = m * μ) (hStokes : Γ = 6 * Real.pi * η * a)
    (hEin : D = kB * T / Γ) (hΩsq : Ω ^ 2 = D * γ) :
    Real.exp (-(1 / 4 : ℝ)) * (Real.sqrt (2 / Real.pi) * (μ / (Ω * γ))) =
      Real.exp (-(1 / 4 : ℝ)) * (F / (6 * Real.pi * η * a)) *
        Real.sqrt ((2 * m) / (Real.pi * kB * T)) := by
  have hΓpos : 0 < Γ := by
    rw [hStokes]
    positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [stokesEinstein_beta2D_intermediate_eq hm hη ha hkB hT hΩ hΓ hF hStokes hEin hΩsq]
  have hrad :
      Real.sqrt ((2 * m) / (Real.pi * D * Γ ^ 3)) =
        (1 / Γ) * Real.sqrt ((2 * m) / (Real.pi * kB * T)) := by
    have hinv : 0 ≤ 1 / Γ := by positivity
    rw [← Real.sqrt_sq hinv, ← Real.sqrt_mul (sq_nonneg (1 / Γ))]
    congr 1
    rw [hEin]
    field_simp [hΓpos.ne', hpi.ne', hkB.ne', hT.ne']
  rw [hrad, hStokes]
  ring

/-- For fixed particle mass $m > 0$ and gravitational dry friction $F = c m$ ($c > 0$), the
Stokes–Einstein–Sutherland parameter $\beta^{(2)}$ is strictly decreasing in the particle
radius $a > 0$ (`main.tex:1224-1227`). -/
theorem stokesEinstein_beta2D_strictAnti_radius {m η kB T c F a₁ a₂ : ℝ}
    (hm : 0 < m) (hη : 0 < η) (hkB : 0 < kB) (hT : 0 < T) (hc : 0 < c)
    (hF : F = c * m) (ha₁ : 0 < a₁) (ha₁₂ : a₁ < a₂) :
    Real.exp (-(1 / 4 : ℝ)) * (F / (6 * Real.pi * η * a₂)) *
      Real.sqrt ((2 * m) / (Real.pi * kB * T)) <
    Real.exp (-(1 / 4 : ℝ)) * (F / (6 * Real.pi * η * a₁)) *
      Real.sqrt ((2 * m) / (Real.pi * kB * T)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha₂ : 0 < a₂ := ha₁.trans ha₁₂
  have hFpos : 0 < F := by
    rw [hF]
    positivity
  have hden1 : 0 < 6 * Real.pi * η * a₁ := by positivity
  have hden2 : 6 * Real.pi * η * a₁ < 6 * Real.pi * η * a₂ := by
    nlinarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 6) hpi) hη]
  have hfrac : F / (6 * Real.pi * η * a₂) < F / (6 * Real.pi * η * a₁) :=
    div_lt_div_of_pos_left hFpos hden1 hden2
  have hexp : 0 < Real.exp (-(1 / 4 : ℝ)) := Real.exp_pos _
  have hsqrt : 0 < Real.sqrt ((2 * m) / (Real.pi * kB * T)) :=
    Real.sqrt_pos.mpr (by positivity)
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hfrac hexp) hsqrt

/-! ### Euler–Maruyama discrete-time scheme and ensemble MSD estimator -/

/-- Single discrete Euler–Maruyama step (Eqs. 63a–c, `main.tex:1345-1347`) on state
$(\mathbf{v}, \theta, \mathbf{x}) \in \mathbb{R}^2 \times \mathbb{R} \times \mathbb{R}^2$
driven by noise increment $(\boldsymbol{\xi}, \zeta)$ over time step $\Delta t$. -/
noncomputable def eulerMaruyamaStep (D γ μ w Dr Δt : ℝ)
    (noise : EuclideanSpace ℝ (Fin 2) × ℝ)
    (state : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) :=
  (state.1 - (γ * Δt) • state.1 - (μ * Δt) • regularizedDir state.1 +
      (γ * Δt) • selfPropulsionVec w state.2.1 +
      Real.sqrt (2 * D * γ ^ 2 * Δt) • noise.1,
    state.2.1 + Real.sqrt (2 * Dr * Δt) * noise.2,
    state.2.2 + Δt • state.1)

theorem eulerMaruyamaStep_def (D γ μ w Dr Δt : ℝ)
    (noise : EuclideanSpace ℝ (Fin 2) × ℝ)
    (state : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2)) :
    eulerMaruyamaStep D γ μ w Dr Δt noise state =
      (state.1 - (γ * Δt) • state.1 - (μ * Δt) • regularizedDir state.1 +
          (γ * Δt) • selfPropulsionVec w state.2.1 +
          Real.sqrt (2 * D * γ ^ 2 * Δt) • noise.1,
        state.2.1 + Real.sqrt (2 * Dr * Δt) * noise.2,
        state.2.2 + Δt • state.1) := by
  simp [eulerMaruyamaStep]

@[simp]
theorem eulerMaruyamaStep_vel (D γ μ w Dr Δt : ℝ)
    (noise : EuclideanSpace ℝ (Fin 2) × ℝ)
    (state : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2)) :
    (eulerMaruyamaStep D γ μ w Dr Δt noise state).1 =
      state.1 - (γ * Δt) • state.1 - (μ * Δt) • regularizedDir state.1 +
        (γ * Δt) • selfPropulsionVec w state.2.1 +
        Real.sqrt (2 * D * γ ^ 2 * Δt) • noise.1 := by
  simp [eulerMaruyamaStep]

@[simp]
theorem eulerMaruyamaStep_angle (D γ μ w Dr Δt : ℝ)
    (noise : EuclideanSpace ℝ (Fin 2) × ℝ)
    (state : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2)) :
    (eulerMaruyamaStep D γ μ w Dr Δt noise state).2.1 =
      state.2.1 + Real.sqrt (2 * Dr * Δt) * noise.2 := by
  simp [eulerMaruyamaStep]

@[simp]
theorem eulerMaruyamaStep_pos (D γ μ w Dr Δt : ℝ)
    (noise : EuclideanSpace ℝ (Fin 2) × ℝ)
    (state : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2)) :
    (eulerMaruyamaStep D γ μ w Dr Δt noise state).2.2 =
      state.2.2 + Δt • state.1 := by
  simp [eulerMaruyamaStep]

/-- Multi-step Euler–Maruyama trajectory iterated over $M$ steps from initial state
`state₀` driven by noise sequence `noises : ℕ → EuclideanSpace ℝ (Fin 2) × ℝ`. -/
noncomputable def eulerMaruyamaTraj (D γ μ w Dr Δt : ℝ)
    (noises : ℕ → EuclideanSpace ℝ (Fin 2) × ℝ)
    (state₀ : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2)) :
    ℕ → EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2)
  | 0 => state₀
  | M + 1 =>
      eulerMaruyamaStep D γ μ w Dr Δt (noises M)
        (eulerMaruyamaTraj D γ μ w Dr Δt noises state₀ M)

@[simp]
theorem eulerMaruyamaTraj_zero (D γ μ w Dr Δt : ℝ)
    (noises : ℕ → EuclideanSpace ℝ (Fin 2) × ℝ)
    (state₀ : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2)) :
    eulerMaruyamaTraj D γ μ w Dr Δt noises state₀ 0 = state₀ := by
  simp [eulerMaruyamaTraj]

@[simp]
theorem eulerMaruyamaTraj_succ (D γ μ w Dr Δt : ℝ)
    (noises : ℕ → EuclideanSpace ℝ (Fin 2) × ℝ)
    (state₀ : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2)) (M : ℕ) :
    eulerMaruyamaTraj D γ μ w Dr Δt noises state₀ (M + 1) =
      eulerMaruyamaStep D γ μ w Dr Δt (noises M)
        (eulerMaruyamaTraj D γ μ w Dr Δt noises state₀ M) := by
  simp [eulerMaruyamaTraj]

/-- $N$-particle ensemble mean-squared displacement diffusion estimator (Eq. 64,
`main.tex:1353`):
$D_{\mathrm{eff}}^{(2)} = \frac{1}{4 N M \Delta t} \sum_{i=1}^N
\|\mathbf{x}_M^{(i)} - \mathbf{x}_0^{(i)}\|^2$. -/
noncomputable def msdDiffusionEstimator (N M : ℕ) (Δt : ℝ)
    (x0 xM : Fin N → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / (4 * (N : ℝ) * (M : ℝ) * Δt)) * ∑ i : Fin N, ‖xM i - x0 i‖ ^ 2

theorem msdDiffusionEstimator_def (N M : ℕ) (Δt : ℝ)
    (x0 xM : Fin N → EuclideanSpace ℝ (Fin 2)) :
    msdDiffusionEstimator N M Δt x0 xM =
      (1 / (4 * (N : ℝ) * (M : ℝ) * Δt)) * ∑ i : Fin N, ‖xM i - x0 i‖ ^ 2 := by
  simp [msdDiffusionEstimator]

@[simp]
theorem msdDiffusionEstimator_self (N M : ℕ) (Δt : ℝ)
    (x0 : Fin N → EuclideanSpace ℝ (Fin 2)) :
    msdDiffusionEstimator N M Δt x0 x0 = 0 := by
  simp [msdDiffusionEstimator]

theorem msdDiffusionEstimator_nonneg (N M : ℕ) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (x0 xM : Fin N → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ msdDiffusionEstimator N M Δt x0 xM := by
  rw [msdDiffusionEstimator]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)

theorem msdDiffusionEstimator_eq_div_totalTime (N M : ℕ) {Δt T : ℝ}
    (hT : T = (M : ℝ) * Δt) (x0 xM : Fin N → EuclideanSpace ℝ (Fin 2)) :
    msdDiffusionEstimator N M Δt x0 xM =
      (1 / (4 * (N : ℝ) * T)) * ∑ i : Fin N, ‖xM i - x0 i‖ ^ 2 := by
  rw [msdDiffusionEstimator, hT]
  ring

/-! ### Zero-noise relaxation and discrete-time free-diffusion limits -/

/-- Under zero noise and zero dry friction (`D = 0`, `Dr = 0`, `μ = 0`), a single Euler–Maruyama
step leaves the orientation angle unchanged. -/
theorem eulerMaruyamaStep_zeroNoise_angle (γ w Δt : ℝ)
    (noise : EuclideanSpace ℝ (Fin 2) × ℝ)
    (state : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2)) :
    (eulerMaruyamaStep 0 γ 0 w 0 Δt noise state).2.1 = state.2.1 := by
  simp

/-- Under zero noise and zero dry friction (`D = 0`, `Dr = 0`, `μ = 0`), a single Euler–Maruyama
step contracts the velocity deviation from $\mathbf{w}_\theta$ by $1 - \gamma\Delta t$. -/
theorem eulerMaruyamaStep_zeroNoise_vel_sub_selfPropulsion (γ w Δt : ℝ)
    (noise : EuclideanSpace ℝ (Fin 2) × ℝ)
    (state : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2)) :
    (eulerMaruyamaStep 0 γ 0 w 0 Δt noise state).1 - selfPropulsionVec w state.2.1 =
      (1 - γ * Δt) • (state.1 - selfPropulsionVec w state.2.1) := by
  simp only [eulerMaruyamaStep_vel, zero_mul, mul_zero, zero_smul, sub_zero, Real.sqrt_zero,
    add_zero]
  module

/-- Norm contraction of the velocity deviation from $\mathbf{w}_\theta$ in a single zero-noise,
zero-dry-friction Euler–Maruyama step. -/
theorem eulerMaruyamaStep_zeroNoise_norm_sub_selfPropulsion (γ w Δt : ℝ)
    (noise : EuclideanSpace ℝ (Fin 2) × ℝ)
    (state : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2)) :
    ‖(eulerMaruyamaStep 0 γ 0 w 0 Δt noise state).1 - selfPropulsionVec w state.2.1‖ =
      |1 - γ * Δt| * ‖state.1 - selfPropulsionVec w state.2.1‖ := by
  rw [eulerMaruyamaStep_zeroNoise_vel_sub_selfPropulsion, norm_smul, Real.norm_eq_abs]

/-- Stability condition $|1 - \gamma\Delta t| < 1$ for $0 < \gamma\Delta t < 2$. -/
theorem abs_one_sub_mul_lt_one {γ Δt : ℝ} (hpos : 0 < γ * Δt) (hlt : γ * Δt < 2) :
    |1 - γ * Δt| < 1 := by
  rw [abs_lt]
  constructor <;> linarith

/-- Over $M$ zero-noise, zero-dry-friction steps, the orientation angle remains fixed at
$\theta_0$ and the velocity deviation from $\mathbf{w}_{\theta_0}$ scales by
$(1 - \gamma\Delta t)^M$. -/
theorem eulerMaruyamaTraj_zeroNoise_angle_and_vel (γ w Δt : ℝ)
    (noises : ℕ → EuclideanSpace ℝ (Fin 2) × ℝ)
    (v₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (M : ℕ) :
    (eulerMaruyamaTraj 0 γ 0 w 0 Δt noises (v₀, θ₀, x₀) M).2.1 = θ₀ ∧
      (eulerMaruyamaTraj 0 γ 0 w 0 Δt noises (v₀, θ₀, x₀) M).1 - selfPropulsionVec w θ₀ =
        (1 - γ * Δt) ^ M • (v₀ - selfPropulsionVec w θ₀) := by
  induction M with
  | zero =>
    simp
  | succ M ih =>
    rcases ih with ⟨hθ, hv⟩
    refine ⟨?_, ?_⟩
    · simp [hθ]
    · have hstep :=
        eulerMaruyamaStep_zeroNoise_vel_sub_selfPropulsion γ w Δt (noises M)
          (eulerMaruyamaTraj 0 γ 0 w 0 Δt noises (v₀, θ₀, x₀) M)
      rw [hθ] at hstep
      simp only [eulerMaruyamaTraj_succ]
      rw [hstep, hv, smul_smul, pow_succ']

/-- Exact geometric decay of the velocity distance to $\mathbf{w}_{\theta_0}$ along an
$M$-step zero-noise, zero-dry-friction trajectory. -/
theorem eulerMaruyamaTraj_zeroNoise_norm_sub_selfPropulsion (γ w Δt : ℝ)
    (noises : ℕ → EuclideanSpace ℝ (Fin 2) × ℝ)
    (v₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (M : ℕ) :
    ‖(eulerMaruyamaTraj 0 γ 0 w 0 Δt noises (v₀, θ₀, x₀) M).1 - selfPropulsionVec w θ₀‖ =
      |1 - γ * Δt| ^ M * ‖v₀ - selfPropulsionVec w θ₀‖ := by
  rw [(eulerMaruyamaTraj_zeroNoise_angle_and_vel γ w Δt noises v₀ θ₀ x₀ M).2,
    norm_smul, Real.norm_eq_abs, abs_pow]

/-- Asymptotic convergence of the zero-noise, zero-dry-friction trajectory velocity to
$\mathbf{w}_{\theta_0}$ as $M \to \infty$ whenever $0 < \gamma\Delta t < 2$. -/
theorem tendsto_eulerMaruyamaTraj_zeroNoise_vel {γ Δt : ℝ}
    (hpos : 0 < γ * Δt) (hlt : γ * Δt < 2) (w : ℝ)
    (noises : ℕ → EuclideanSpace ℝ (Fin 2) × ℝ)
    (v₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    Tendsto
      (fun M : ℕ =>
        ‖(eulerMaruyamaTraj 0 γ 0 w 0 Δt noises (v₀, θ₀, x₀) M).1 -
          selfPropulsionVec w θ₀‖)
      atTop (𝓝 0) := by
  simp_rw [eulerMaruyamaTraj_zeroNoise_norm_sub_selfPropulsion]
  have hlim :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _)
      (abs_one_sub_mul_lt_one hpos hlt)).mul_const ‖v₀ - selfPropulsionVec w θ₀‖
  simpa using hlim

/-- Single-step free-diffusion (`w = 0`, `μ = 0`) velocity update:
$\mathbf{v}_{i+1} = (1 - \gamma\Delta t)\mathbf{v}_i +
\sqrt{2 D \gamma^2 \Delta t}\,\boldsymbol{\xi}_i$. -/
theorem eulerMaruyamaStep_free_vel (D γ Dr Δt : ℝ)
    (noise : EuclideanSpace ℝ (Fin 2) × ℝ)
    (state : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2)) :
    (eulerMaruyamaStep D γ 0 0 Dr Δt noise state).1 =
      (1 - γ * Δt) • state.1 + Real.sqrt (2 * D * γ ^ 2 * Δt) • noise.1 := by
  have hself : selfPropulsionVec 0 state.2.1 = 0 := by
    ext i
    fin_cases i <;> simp
  simp only [eulerMaruyamaStep_vel, zero_mul, zero_smul, sub_zero, hself, smul_zero, add_zero]
  module

/-- Pathwise squared-norm expansion of a single free-diffusion velocity step (`w = 0`, `μ = 0`)
for $D \ge 0$ and $\Delta t \ge 0$. -/
theorem norm_sq_eulerMaruyamaStep_free_vel {D Δt : ℝ} (hD : 0 ≤ D) (hΔt : 0 ≤ Δt)
    (γ Dr : ℝ) (noise : EuclideanSpace ℝ (Fin 2) × ℝ)
    (state : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2)) :
    ‖(eulerMaruyamaStep D γ 0 0 Dr Δt noise state).1‖ ^ 2 =
      (1 - γ * Δt) ^ 2 * ‖state.1‖ ^ 2 +
        2 * (1 - γ * Δt) * Real.sqrt (2 * D * γ ^ 2 * Δt) * @inner ℝ _ _ state.1 noise.1 +
        (2 * D * γ ^ 2 * Δt) * ‖noise.1‖ ^ 2 := by
  rw [eulerMaruyamaStep_free_vel, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right]
  have hsq : Real.sqrt (2 * D * γ ^ 2 * Δt) ^ 2 = 2 * D * γ ^ 2 * Δt :=
    Real.sq_sqrt (by positivity)
  rw [mul_pow, mul_pow, sq_abs, sq_abs, hsq]
  ring

/-- Exact closed-form $M$-step velocity of a free diffusive trajectory (`w = 0`, `μ = 0`). -/
theorem eulerMaruyamaTraj_free_vel (D γ Dr Δt : ℝ)
    (noises : ℕ → EuclideanSpace ℝ (Fin 2) × ℝ)
    (v₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (M : ℕ) :
    (eulerMaruyamaTraj D γ 0 0 Dr Δt noises (v₀, θ₀, x₀) M).1 =
      (1 - γ * Δt) ^ M • v₀ +
        Real.sqrt (2 * D * γ ^ 2 * Δt) •
          ∑ j ∈ range M, (1 - γ * Δt) ^ (M - 1 - j) • (noises j).1 := by
  induction M with
  | zero =>
    simp
  | succ M ih =>
    simp only [eulerMaruyamaTraj_succ]
    rw [eulerMaruyamaStep_free_vel, ih, smul_add, smul_smul, ← pow_succ',
      Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_smul,
      smul_add, smul_comm (1 - γ * Δt), Finset.smul_sum]
    have hsum :
        ∑ x ∈ range M,
            (1 - γ * Δt) • (1 - γ * Δt) ^ (M - 1 - x) • (noises x).1 =
          ∑ x ∈ range M, (1 - γ * Δt) ^ (M - x) • (noises x).1 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxM : x < M := Finset.mem_range.mp hx
      have hexp : M - x = (M - 1 - x) + 1 := by omega
      rw [smul_smul, hexp, pow_succ']
    rw [hsum]
    module

/-- Exact closed-form $M$-step displacement $\mathbf{x}_M - \mathbf{x}_0$ of a free diffusive
trajectory (`w = 0`, `μ = 0`) for $\gamma \ne 0$. -/
theorem eulerMaruyamaTraj_free_disp (D : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (Dr Δt : ℝ)
    (noises : ℕ → EuclideanSpace ℝ (Fin 2) × ℝ)
    (v₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (M : ℕ) :
    (eulerMaruyamaTraj D γ 0 0 Dr Δt noises (v₀, θ₀, x₀) M).2.2 - x₀ =
      (Δt * ∑ k ∈ range M, (1 - γ * Δt) ^ k) • v₀ +
        (Real.sqrt (2 * D * γ ^ 2 * Δt) / γ) •
          ∑ j ∈ range M, (1 - (1 - γ * Δt) ^ (M - 1 - j)) • (noises j).1 := by
  induction M with
  | zero =>
    simp
  | succ M ih =>
    simp only [eulerMaruyamaTraj_succ, eulerMaruyamaStep_pos]
    have hstep :
        (eulerMaruyamaTraj D γ 0 0 Dr Δt noises (v₀, θ₀, x₀) M).2.2 +
            Δt • (eulerMaruyamaTraj D γ 0 0 Dr Δt noises (v₀, θ₀, x₀) M).1 - x₀ =
          ((eulerMaruyamaTraj D γ 0 0 Dr Δt noises (v₀, θ₀, x₀) M).2.2 - x₀) +
            Δt • (eulerMaruyamaTraj D γ 0 0 Dr Δt noises (v₀, θ₀, x₀) M).1 := by
      abel
    rw [hstep, ih, eulerMaruyamaTraj_free_vel, Finset.sum_range_succ, Finset.sum_range_succ,
      Nat.add_sub_cancel, Nat.sub_self, pow_zero, sub_self, zero_smul, add_zero,
      smul_add, smul_smul]
    have hcoeff :
        (Δt * (∑ k ∈ range M, (1 - γ * Δt) ^ k + (1 - γ * Δt) ^ M)) • v₀ =
          (Δt * ∑ k ∈ range M, (1 - γ * Δt) ^ k) • v₀ + (Δt * (1 - γ * Δt) ^ M) • v₀ := by
      rw [mul_add, add_smul]
    have hnoise :
        (Real.sqrt (2 * D * γ ^ 2 * Δt) / γ) •
            ∑ j ∈ range M, (1 - (1 - γ * Δt) ^ (M - j)) • (noises j).1 =
          (Real.sqrt (2 * D * γ ^ 2 * Δt) / γ) •
              ∑ j ∈ range M, (1 - (1 - γ * Δt) ^ (M - 1 - j)) • (noises j).1 +
            ∑ j ∈ range M,
              Δt • Real.sqrt (2 * D * γ ^ 2 * Δt) •
                (1 - γ * Δt) ^ (M - 1 - j) • (noises j).1 := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjM : j < M := Finset.mem_range.mp hj
      have hexp : M - j = (M - 1 - j) + 1 := by omega
      rw [smul_smul, smul_smul, smul_smul, smul_smul, ← add_smul, hexp, pow_succ]
      congr 1
      field_simp [hγ]
      ring
    rw [hcoeff, hnoise]
    simp_rw [Finset.smul_sum]
    abel

/-- Ensemble velocity second-moment recurrence $V_{k+1} = (1 - \gamma\Delta t)^2 V_k +
4 D \gamma^2 \Delta t$ for 2D free diffusion (`w = 0`, `μ = 0`) driven by independent
zero-mean, unit-variance isotropic Gaussian noise ($\mathbb{E}[\|\boldsymbol{\xi}_k\|^2] = 2$). -/
def freeVelocitySecondMoment (D γ Δt V₀ : ℝ) : ℕ → ℝ
  | 0 => V₀
  | k + 1 => (1 - γ * Δt) ^ 2 * freeVelocitySecondMoment D γ Δt V₀ k + 4 * D * γ ^ 2 * Δt

@[simp]
theorem freeVelocitySecondMoment_zero (D γ Δt V₀ : ℝ) :
    freeVelocitySecondMoment D γ Δt V₀ 0 = V₀ := by
  simp [freeVelocitySecondMoment]

@[simp]
theorem freeVelocitySecondMoment_succ (D γ Δt V₀ : ℝ) (k : ℕ) :
    freeVelocitySecondMoment D γ Δt V₀ (k + 1) =
      (1 - γ * Δt) ^ 2 * freeVelocitySecondMoment D γ Δt V₀ k + 4 * D * γ ^ 2 * Δt := by
  simp [freeVelocitySecondMoment]

/-- Closed-form solution to the discrete-time free-diffusion velocity second-moment recurrence. -/
theorem freeVelocitySecondMoment_closed_form (D γ Δt V₀ : ℝ) (k : ℕ) :
    freeVelocitySecondMoment D γ Δt V₀ k =
      (1 - γ * Δt) ^ (2 * k) * V₀ +
        4 * D * γ ^ 2 * Δt * ∑ j ∈ range k, (1 - γ * Δt) ^ (2 * j) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [freeVelocitySecondMoment_succ, ih, Finset.sum_range_succ', Nat.mul_add, mul_one,
      pow_add, mul_zero, pow_zero]
    have hshift :
        ∑ x ∈ range k, (1 - γ * Δt) ^ (2 * (x + 1)) =
          (1 - γ * Δt) ^ 2 * ∑ x ∈ range k, (1 - γ * Δt) ^ (2 * x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Nat.mul_add, mul_one, pow_add]
      ring
    rw [hshift]
    ring

/-- Stationary limit of the discrete-time free-diffusion velocity second moment as $k \to \infty$
for $0 < \gamma\Delta t < 2$, approaching $2 D \gamma$ as $\Delta t \to 0^+$. -/
theorem tendsto_freeVelocitySecondMoment {γ Δt : ℝ}
    (hpos : 0 < γ * Δt) (hlt : γ * Δt < 2) (D V₀ : ℝ) :
    Tendsto (freeVelocitySecondMoment D γ Δt V₀) atTop
      (𝓝 ((2 * D * γ) / (1 - γ * Δt / 2))) := by
  set r : ℝ := 1 - γ * Δt
  have hr_abs : |r| < 1 := abs_one_sub_mul_lt_one hpos hlt
  have hr2_nonneg : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_lt : r ^ 2 < 1 := by
    have : |r| ^ 2 < 1 ^ 2 := sq_lt_sq.mpr (by simpa using hr_abs)
    simpa [sq_abs] using this
  have hformula :
      freeVelocitySecondMoment D γ Δt V₀ = fun k : ℕ =>
        (r ^ 2) ^ k * V₀ + 4 * D * γ ^ 2 * Δt * ((1 - (r ^ 2) ^ k) / (1 - r ^ 2)) := by
    ext k
    rw [freeVelocitySecondMoment_closed_form, pow_mul]
    have hgeom : ∑ j ∈ range k, (r ^ 2) ^ j = (1 - (r ^ 2) ^ k) / (1 - r ^ 2) := by
      rw [geom_sum_eq hr2_lt.ne k, ← neg_div_neg_eq, neg_sub, neg_sub]
    have hpow : ∑ j ∈ range k, r ^ (2 * j) = ∑ j ∈ range k, (r ^ 2) ^ j :=
      Finset.sum_congr rfl fun j _ => pow_mul r 2 j
    rw [hpow, hgeom]
  rw [hformula]
  have hpow0 : Tendsto (fun k : ℕ => (r ^ 2) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr2_nonneg hr2_lt
  have hlim :
      Tendsto
        (fun k : ℕ =>
          (r ^ 2) ^ k * V₀ + 4 * D * γ ^ 2 * Δt * ((1 - (r ^ 2) ^ k) / (1 - r ^ 2)))
        atTop (𝓝 (0 * V₀ + 4 * D * γ ^ 2 * Δt * ((1 - 0) / (1 - r ^ 2)))) :=
    (hpow0.mul_const V₀).add
      (((tendsto_const_nhds.sub hpow0).div_const (1 - r ^ 2)).const_mul _)
  convert hlim using 2
  have hden : 1 - r ^ 2 = 2 * γ * Δt * (1 - γ * Δt / 2) := by
    dsimp [r]
    ring
  have hhalf : 1 - γ * Δt / 2 ≠ 0 := by linarith
  have hΔt0 : Δt ≠ 0 := right_ne_zero_of_mul hpos.ne'
  rw [hden]
  field_simp [hpos.ne', hhalf, hΔt0]
  ring

/-- Exact discrete-time 2D free-diffusion ensemble mean-squared displacement
$\mathbb{E}[\|\mathbf{x}_M - \mathbf{x}_0\|^2]$ after $M$ Euler–Maruyama steps (`w = 0`,
`μ = 0`) with initial velocity second moment $V_0 = \mathbb{E}[\|\mathbf{v}_0\|^2]$. -/
def freeDiffusionMsd (D γ Δt V₀ : ℝ) (M : ℕ) : ℝ :=
  (Δt * ∑ k ∈ range M, (1 - γ * Δt) ^ k) ^ 2 * V₀ +
    4 * D * Δt * ∑ j ∈ range M, (1 - (1 - γ * Δt) ^ (M - 1 - j)) ^ 2

theorem freeDiffusionMsd_def (D γ Δt V₀ : ℝ) (M : ℕ) :
    freeDiffusionMsd D γ Δt V₀ M =
      (Δt * ∑ k ∈ range M, (1 - γ * Δt) ^ k) ^ 2 * V₀ +
        4 * D * Δt * ∑ j ∈ range M, (1 - (1 - γ * Δt) ^ (M - 1 - j)) ^ 2 := by
  simp [freeDiffusionMsd]

private lemma sum_one_sub_pow_sq (r : ℝ) (M : ℕ) :
    ∑ j ∈ range M, (1 - r ^ (M - 1 - j)) ^ 2 =
      (M : ℝ) - 2 * ∑ m ∈ range M, r ^ m + ∑ m ∈ range M, (r ^ 2) ^ m := by
  have hrev :
      ∑ j ∈ range M, (1 - r ^ (M - 1 - j)) ^ 2 = ∑ m ∈ range M, (1 - r ^ m) ^ 2 := by
    rw [← Finset.sum_range_reflect (fun m => (1 - r ^ m) ^ 2) M]
  rw [hrev]
  have hexp :
      ∑ m ∈ range M, (1 - r ^ m) ^ 2 =
        ∑ m ∈ range M, ((1 : ℝ) - 2 * r ^ m + (r ^ 2) ^ m) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← pow_mul]
    ring
  rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum]

/-- Exact asymptotic MSD limit: for every $\gamma > 0$ and $\Delta t > 0$ with
$\gamma \Delta t < 2$ and every initial velocity second moment $V_0$, the discrete-time MSD
diffusion estimator $\mathrm{MSD}(M) / (4 M \Delta t)$ converges to $D$ as $M \to \infty$
with zero discretization bias. -/
theorem tendsto_freeDiffusionMsd_div {γ Δt : ℝ}
    (hγ : 0 < γ) (hΔt : 0 < Δt) (hlt : γ * Δt < 2) (D V₀ : ℝ) :
    Tendsto (fun M : ℕ => freeDiffusionMsd D γ Δt V₀ M / (4 * (M : ℝ) * Δt))
      atTop (𝓝 D) := by
  set r : ℝ := 1 - γ * Δt
  have hpos : 0 < γ * Δt := mul_pos hγ hΔt
  have hr_abs : |r| < 1 := abs_one_sub_mul_lt_one hpos hlt
  have hr2_nonneg : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_lt : r ^ 2 < 1 := by
    have : |r| ^ 2 < 1 ^ 2 := sq_lt_sq.mpr (by simpa using hr_abs)
    simpa [sq_abs] using this
  have h1mr : 1 - r = γ * Δt := by dsimp [r]; ring
  have h1mr_ne : 1 - r ≠ 0 := by rw [h1mr]; exact hpos.ne'
  have h1mr2_ne : 1 - r ^ 2 ≠ 0 := by linarith
  have hrew :
      ∀ᶠ M : ℕ in atTop,
        freeDiffusionMsd D γ Δt V₀ M / (4 * (M : ℝ) * Δt) =
          (Δt * ((1 - r ^ M) / (1 - r)) ^ 2 * V₀) / (4 * (M : ℝ)) +
            D * (1 - 2 * (((1 - r ^ M) / (1 - r)) / (M : ℝ)) +
              ((1 - (r ^ 2) ^ M) / (1 - r ^ 2)) / (M : ℝ)) := by
    filter_upwards [eventually_gt_atTop 0] with M hM
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hg1 : ∑ k ∈ range M, r ^ k = (1 - r ^ M) / (1 - r) := by
      rw [geom_sum_eq (ne_of_lt (abs_lt.mp hr_abs).2) M, ← neg_div_neg_eq, neg_sub, neg_sub]
    have hg2 : ∑ m ∈ range M, (r ^ 2) ^ m = (1 - (r ^ 2) ^ M) / (1 - r ^ 2) := by
      rw [geom_sum_eq hr2_lt.ne M, ← neg_div_neg_eq, neg_sub, neg_sub]
    rw [freeDiffusionMsd, sum_one_sub_pow_sq, hg1, hg2]
    field_simp [hΔt.ne', hM0]
  rw [tendsto_congr' hrew]
  have hp1 : Tendsto (fun M : ℕ => r ^ M) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr_abs
  have hp2 : Tendsto (fun M : ℕ => (r ^ 2) ^ M) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr2_nonneg hr2_lt
  have hq1 : Tendsto (fun M : ℕ => (1 - r ^ M) / (1 - r)) atTop (𝓝 ((1 - 0) / (1 - r))) :=
    (tendsto_const_nhds.sub hp1).div_const (1 - r)
  have hq2 :
      Tendsto (fun M : ℕ => (1 - (r ^ 2) ^ M) / (1 - r ^ 2)) atTop
        (𝓝 ((1 - 0) / (1 - r ^ 2))) :=
    (tendsto_const_nhds.sub hp2).div_const (1 - r ^ 2)
  have hinvM : Tendsto (fun M : ℕ => (1 : ℝ) / (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have ht1 :
      Tendsto (fun M : ℕ => (Δt * ((1 - r ^ M) / (1 - r)) ^ 2 * V₀) / (4 * (M : ℝ)))
        atTop (𝓝 0) := by
    have hnum :
        Tendsto (fun M : ℕ => (Δt * ((1 - r ^ M) / (1 - r)) ^ 2 * V₀) / 4)
          atTop (𝓝 ((Δt * ((1 - 0) / (1 - r)) ^ 2 * V₀) / 4)) :=
      (((hq1.pow 2).const_mul Δt).mul_const V₀).div_const 4
    have hprod := hnum.mul hinvM
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hprod
  have ht2 :
      Tendsto (fun M : ℕ => ((1 - r ^ M) / (1 - r)) / (M : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hq1.mul hinvM
  have ht3 :
      Tendsto (fun M : ℕ => ((1 - (r ^ 2) ^ M) / (1 - r ^ 2)) / (M : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hq2.mul hinvM
  have hmain :=
    ht1.add (((tendsto_const_nhds (x := (1 : ℝ))).sub (ht2.const_mul 2)).add ht3 |>.const_mul D)
  simpa using hmain

end Papers.arxiv_2406_03817

end
