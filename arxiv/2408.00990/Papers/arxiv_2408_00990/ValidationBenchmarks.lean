module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Shahabi, Reza Ghiassi, "A Numerical
   Technique for Coupling the Momentum and the Continuity Equations for Semi-Implicit 3D Ocean
   Models", arXiv:2408.00990 (v1), https://arxiv.org/abs/2408.00990v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00990.GoverningEquations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analytical Validation Benchmarks: Standing Wave and Wind-Driven Circulatory Flow

This module formalizes the two analytical hydrodynamics validation benchmarks used to verify mass
and momentum conservation of the semi-implicit three-dimensional free-surface ocean solver under
standard Lean axioms:

1. **Uni-nodal standing wave in a closed rectangular basin**: wave numbers, shallow-water and
   finite-depth Airy dispersion frequencies (including the strict dispersive frequency bound
   $\sqrt{g k \tanh(k h)} < k \sqrt{g h}$), the verbatim printed velocity fields together with a
   concrete discrepancy witness on the $500 \times 500 \times 10\,\mathrm{m}$ test basin, the
   repaired three-dimensional finite-depth Airy linear standing wave, and the depth-uniform
   linearized inviscid hydrostatic primitive equation (HPE) standing wave.
2. **Steady wind-driven circulatory flow in a closed rectangular basin**: constant barotropic
   free-surface slope and quadratic vertical velocity distribution under constant vertical eddy
   viscosity and linearized bed friction, proof that the closed-basin pair solves the coupled
   boundary-value problem and embeds directly into the three-dimensional governing equations and
   boundary conditions, global uniqueness of both the free-surface slope and the velocity field,
   and circulatory flow-reversal verification on the $2500 \times 2500 \times 40\,\mathrm{m}$
   benchmark parameters.

## Main declarations

- `Papers.arxiv_2408_00990.basinWaveNum`, `Papers.arxiv_2408_00990.totalWaveNum`,
  `Papers.arxiv_2408_00990.shallowWaterFreq`, `Papers.arxiv_2408_00990.airyWaveFreq`,
  `Papers.arxiv_2408_00990.airyWaveFreq_lt_shallowWaterFreq`:
  fundamental rectangular-basin wave numbers and linear dispersion frequencies.
- `Papers.arxiv_2408_00990.standingWaveEta`,
  `Papers.arxiv_2408_00990.standingWaveUPrinted`,
  `Papers.arxiv_2408_00990.standingWaveVPrinted`,
  `Papers.arxiv_2408_00990.standingWaveWPrinted`,
  `Papers.arxiv_2408_00990.standingWavePrinted_discrepancy_witness`:
  standing-wave free-surface elevation, verbatim printed velocity formulas, and concrete witness on
  the test basin showing wall-impermeability, interior 3D continuity, and upward-coordinate bottom
  kinematic discrepancies.
- `Papers.arxiv_2408_00990.standingWaveU`, `Papers.arxiv_2408_00990.standingWaveV`,
  `Papers.arxiv_2408_00990.standingWaveW`,
  `Papers.arxiv_2408_00990.isContinuity3DAt_standingWave`,
  `Papers.arxiv_2408_00990.standingWave_closed_wall_and_bottom_bc`,
  `Papers.arxiv_2408_00990.standingWave_linearized_surface_momentum`,
  `Papers.arxiv_2408_00990.standingWave_linearized_surface_kinematic_airy`,
  `Papers.arxiv_2408_00990.standingWave_airy_benchmark_solution`:
  repaired 3D irrotational Airy linear standing wave satisfying global 3D continuity, all four
  lateral impermeable-wall conditions, flat-bottom impermeability, linearized free-surface
  horizontal momentum balance, and exact linearized free-surface kinematics under Airy dispersion.
- `Papers.arxiv_2408_00990.hpeStandingWaveU`, `Papers.arxiv_2408_00990.hpeStandingWaveV`,
  `Papers.arxiv_2408_00990.hpeStandingWaveW`,
  `Papers.arxiv_2408_00990.hpeStandingWave_benchmark_solution`:
  exact linearized inviscid hydrostatic (HPE) standing wave satisfying global 3D continuity, closed
  basin boundary conditions, depth-independent horizontal momentum at all depths, linearized
  free-surface kinematics, and linearized depth-integrated continuity under shallow-water
  dispersion $\sigma = k \sqrt{g h}$.
- `Papers.arxiv_2408_00990.windDrivenSlope`, `Papers.arxiv_2408_00990.windDrivenVelocity`,
  `Papers.arxiv_2408_00990.windDrivenClosedBasinVel`,
  `Papers.arxiv_2408_00990.windDrivenClosedBasinVel_solves_bvp`,
  `Papers.arxiv_2408_00990.windDrivenU3D_solves_governing_equations`,
  `Papers.arxiv_2408_00990.eq_windDrivenClosedBasinVel_and_slope_of_solves_bvp`,
  `Papers.arxiv_2408_00990.windDrivenClosedBasinVel_circulatory_reversal`,
  `Papers.arxiv_2408_00990.windDrivenPaperBenchmark_check`:
  existence, 3D PDE/BC embedding, global uniqueness, vertical velocity reversal, and concrete
  benchmark verification for the closed-basin wind-driven circulatory flow.

## Source correspondence

- `arXiv:2408.00990v1`, Section 4.1 ("Standing Wave in a Rectangular Basin", lines 501–529 of
  `source.tex`):
  - Equation (35) (free-surface standing wave $\xi$): `standingWaveEta`,
    `standingWaveEta_zero_time`, `standingWaveEta_periodic_time`, `standingWaveEta_wall_neumann`.
  - Equations (36)–(37) (verbatim printed velocity components and repaired Airy / hydrostatic
    counterparts): `standingWaveUPrinted`, `standingWaveVPrinted`, `standingWaveWPrinted`,
    `standingWavePrinted_discrepancy_witness`, `standingWaveU`, `standingWaveV`, `standingWaveW`,
    `standingWave_airy_benchmark_solution`, `hpeStandingWaveU`, `hpeStandingWaveV`,
    `hpeStandingWaveW`, `hpeStandingWave_benchmark_solution`.
  - Inline dispersion definitions (line 514): `basinWaveNum`, `totalWaveNum`, `shallowWaterFreq`,
    `airyWaveFreq`, `airyWaveFreq_lt_shallowWaterFreq`.
- `arXiv:2408.00990v1`, Section 4.2 ("Wind-Driven Circulatory Flow", lines 530–550 of `source.tex`;
  Equation (38) writes $\partial \xi / \partial \tilde{x}$ for the constant free-surface slope
  $\partial \xi / \partial x$ of Equation (39)):
  - Equation (38) (vertical velocity distribution): `windDrivenVelocity`,
    `windDrivenClosedBasinVel`, `eq_windDrivenVelocity_of_ode_surf_flux`.
  - Equation (39) (closed-basin barotropic surface slope): `windDrivenSlope`,
    `windDrivenVelocity_bottomBC_iff_slope_eq`, `windDrivenClosedBasinVel_solves_bvp`,
    `windDrivenClosedBasinVel_solves_bvp_of_nonneg`, `windDrivenU3D_solves_governing_equations`,
    `eq_windDrivenClosedBasinVel_and_slope_of_solves_bvp`.
  - Benchmark parameters (lines 544–545): `windDrivenClosedBasinVel_circulatory_reversal`,
    `windDrivenPaperBenchmark_check`.

## Formalization Notes

- In `arXiv:2408.00990v1`, Section 4.1, Equations (36)–(37) (lines 507–514 of `source.tex`), three
  typographical/coordinate discrepancies appear in the printed analytical velocity formulas relative
  to the governing equations of Section 2:
  1. In Equation (36), the $y$-velocity component repeats the $x$-velocity spatial factor
     $k_y \sin(k_x x) \cos(k_y y)$ rather than $k_y \cos(k_x x) \sin(k_y y)$, yielding nonzero
     normal velocity across the closed lateral walls $y = 0$ and $y = L_y$ and nonzero 3D
     divergence inside the basin.
  2. Equations (36)–(37) write the vertical argument as $h + (-z)$ with a positive prefactor on
     $w$, whereas Section 2 (Equations (4) and (6)) measures $z$ upward from the still-water level
     with the impermeable flat bed at $z = -h$ (where distance above the bed is $h + z$) and with
     $\partial_t \xi = -A \omega \cos(k_x x) \cos(k_y y) \sin(\omega t)$ requiring a minus sign on
     $w$.
  3. Line 514 pairs the finite-depth hyperbolic velocity structure of Equations (36)–(37) with the
     shallow-water angular frequency $\sigma = k \sqrt{g h}$; exact satisfaction of the linearized
     free-surface kinematic relation $\partial_t \xi = w|_{z=0}$ holds either for the repaired
     hyperbolic Airy mode (`standingWaveU`, `standingWaveV`, `standingWaveW`) under Airy dispersion
     $\sigma = \sqrt{g k \tanh(k h)}$ (`airyWaveFreq`) or for the depth-uniform linearized
     hydrostatic HPE mode (`hpeStandingWaveU`, `hpeStandingWaveV`, `hpeStandingWaveW`) under
     shallow-water dispersion $\sigma = k \sqrt{g h}$ (`shallowWaterFreq`).
  Theorem `standingWavePrinted_discrepancy_witness` certifies these discrepancies on the Section 4.1
  test parameters ($A = 0.1\,\mathrm{m}$, $L_x = L_y = 500\,\mathrm{m}$, $h = 10\,\mathrm{m}$,
  $g = 9.81\,\mathrm{m/s^2}$), and both repaired analytical waves are proved in full.
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_2408_00990

/-! ### Wave Numbers and Linear Dispersion Frequencies -/

section WaveDispersion

/-- Fundamental uni-nodal wave number $\pi / L$ on a basin interval $[0, L]$. -/
noncomputable def basinWaveNum (L : ℝ) : ℝ := Real.pi / L

/-- Total horizontal wave number magnitude $\sqrt{k_x^2 + k_y^2}$. -/
noncomputable def totalWaveNum (kx ky : ℝ) : ℝ := √(kx ^ 2 + ky ^ 2)

/-- Linear shallow-water (hydrostatic long-wave) angular frequency $k \sqrt{g h}$. -/
noncomputable def shallowWaterFreq (k g h : ℝ) : ℝ := k * √(g * h)

/-- Exact finite-depth Airy linear gravity-wave angular frequency $\sqrt{g k \tanh(k h)}$. -/
noncomputable def airyWaveFreq (k g h : ℝ) : ℝ := √(g * k * Real.tanh (k * h))

theorem basinWaveNum_def (L : ℝ) : basinWaveNum L = Real.pi / L := by rfl
@[simp, grind =] theorem basinWaveNum_apply (L : ℝ) : basinWaveNum L = Real.pi / L := by rfl

theorem totalWaveNum_def (kx ky : ℝ) : totalWaveNum kx ky = √(kx ^ 2 + ky ^ 2) := by rfl
@[simp, grind =] theorem totalWaveNum_apply (kx ky : ℝ) :
    totalWaveNum kx ky = √(kx ^ 2 + ky ^ 2) := by rfl

theorem shallowWaterFreq_def (k g h : ℝ) : shallowWaterFreq k g h = k * √(g * h) := by rfl
@[simp, grind =] theorem shallowWaterFreq_apply (k g h : ℝ) :
    shallowWaterFreq k g h = k * √(g * h) := by rfl

theorem airyWaveFreq_def (k g h : ℝ) : airyWaveFreq k g h = √(g * k * Real.tanh (k * h)) := by rfl
@[simp, grind =] theorem airyWaveFreq_apply (k g h : ℝ) :
    airyWaveFreq k g h = √(g * k * Real.tanh (k * h)) := by rfl

/-- Strict positivity of `basinWaveNum L` for positive basin length $0 < L$. -/
theorem basinWaveNum_pos {L : ℝ} (hL : 0 < L) : 0 < basinWaveNum L := div_pos Real.pi_pos hL

/-- Exact half-wavelength identity $(\pi / L) L = \pi$ for nonzero basin length $L \ne 0$. -/
theorem basinWaveNum_mul_cancel {L : ℝ} (hL : L ≠ 0) : basinWaveNum L * L = Real.pi :=
  div_mul_cancel₀ Real.pi hL

/-- Nonnegativity of `totalWaveNum kx ky` for all $k_x, k_y \in \mathbb{R}$. -/
theorem totalWaveNum_nonneg (kx ky : ℝ) : 0 ≤ totalWaveNum kx ky := Real.sqrt_nonneg _

/-- Exact Pythagorean identity $\mathrm{totalWaveNum}(k_x, k_y)^2 = k_x^2 + k_y^2$. -/
theorem totalWaveNum_sq (kx ky : ℝ) : totalWaveNum kx ky ^ 2 = kx ^ 2 + ky ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Strict positivity of `totalWaveNum kx ky` whenever $(k_x, k_y) \ne (0, 0)$. -/
theorem totalWaveNum_pos_of_ne_zero {kx ky : ℝ} (hk : kx ≠ 0 ∨ ky ≠ 0) :
    0 < totalWaveNum kx ky := by
  rw [totalWaveNum_apply]
  apply Real.sqrt_pos.mpr
  rcases hk with hkx | hky <;> positivity

/-- Strict positivity of the fundamental rectangular-basin total wave number. -/
theorem totalWaveNum_basin_pos {Lx Ly : ℝ} (hLx : 0 < Lx) (_hLy : 0 < Ly) :
    0 < totalWaveNum (basinWaveNum Lx) (basinWaveNum Ly) :=
  totalWaveNum_pos_of_ne_zero (Or.inl (basinWaveNum_pos hLx).ne')

/-- Strict positivity of the shallow-water angular frequency $k \sqrt{g h}$. -/
theorem shallowWaterFreq_pos {k g h : ℝ} (hk : 0 < k) (hg : 0 < g) (hh : 0 < h) :
    0 < shallowWaterFreq k g h :=
  mul_pos hk (Real.sqrt_pos.mpr (mul_pos hg hh))

/-- Squared shallow-water dispersion relation $\sigma^2 = g h k^2$ for $0 \le g$ and $0 \le h$. -/
theorem shallowWaterFreq_sq {k g h : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) :
    shallowWaterFreq k g h ^ 2 = g * h * k ^ 2 := by
  rw [shallowWaterFreq_apply, mul_pow, Real.sq_sqrt (mul_nonneg hg hh)]; ring

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

private lemma tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp [Real.tanh_eq_sinh_div_cosh]
  · exact (tanh_pos_of_pos hpos).le

private lemma tanh_lt_self_of_pos {x : ℝ} (hx : 0 < x) : Real.tanh x < x := by
  let f : ℝ → ℝ := fun s ↦ s * Real.cosh s - Real.sinh s
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (s * Real.sinh s) s := fun s ↦ by
    have h1 : HasDerivAt (fun s' : ℝ ↦ s' * Real.cosh s')
        (1 * Real.cosh s + s * Real.sinh s) s :=
      (hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)
    exact (h1.sub (Real.hasDerivAt_sinh s)).congr_deriv (by ring)
  have hmono : StrictMonoOn f (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ fun s hs ↦ ?_
    · exact (Differentiable.continuous fun s ↦ (hf_deriv s).differentiableAt).continuousOn
    · rw [interior_Ici] at hs
      rw [(hf_deriv s).deriv]
      exact mul_pos hs (Real.sinh_pos_iff.mpr hs)
  have hf0 : f 0 = 0 := by simp [f]
  have hfx : 0 < f x := by
    have hlt := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hx.le hx
    rwa [hf0] at hlt
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (Real.cosh_pos x)]
  exact sub_pos.mp hfx

/-- Strict positivity of the finite-depth Airy angular frequency $\sqrt{g k \tanh(k h)}$. -/
theorem airyWaveFreq_pos {k g h : ℝ} (hk : 0 < k) (hg : 0 < g) (hh : 0 < h) :
    0 < airyWaveFreq k g h := by
  rw [airyWaveFreq_apply]
  exact Real.sqrt_pos.mpr (mul_pos (mul_pos hg hk) (tanh_pos_of_pos (mul_pos hk hh)))

/-- Squared Airy dispersion relation $\sigma^2 = g k \tanh(k h)$ for nonnegative parameters. -/
theorem airyWaveFreq_sq {k g h : ℝ} (hk : 0 ≤ k) (hg : 0 ≤ g) (hh : 0 ≤ h) :
    airyWaveFreq k g h ^ 2 = g * k * Real.tanh (k * h) :=
  Real.sq_sqrt (mul_nonneg (mul_nonneg hg hk) (tanh_nonneg_of_nonneg (mul_nonneg hk hh)))

/-- Finite-depth dispersive frequency bound: for $0 < k$, $0 < g$, and $0 < h$, the exact Airy
angular frequency $\sqrt{g k \tanh(k h)}$ is strictly smaller than the shallow-water hydrostatic
frequency $k \sqrt{g h}$. -/
theorem airyWaveFreq_lt_shallowWaterFreq {k g h : ℝ} (hk : 0 < k) (hg : 0 < g) (hh : 0 < h) :
    airyWaveFreq k g h < shallowWaterFreq k g h := by
  have htanh : Real.tanh (k * h) < k * h := tanh_lt_self_of_pos (mul_pos hk hh)
  have hsq_lt : airyWaveFreq k g h ^ 2 < shallowWaterFreq k g h ^ 2 := by
    rw [airyWaveFreq_sq hk.le hg.le hh.le, shallowWaterFreq_sq hg.le hh.le]
    calc g * k * Real.tanh (k * h)
        < g * k * (k * h) := mul_lt_mul_of_pos_left htanh (mul_pos hg hk)
      _ = g * h * k ^ 2 := by ring
  nlinarith [airyWaveFreq_pos hk hg hh, shallowWaterFreq_pos hk hg hh]

end WaveDispersion

/-! ### Standing-Wave Free-Surface Elevation and Printed Velocity Discrepancy Witness -/

section StandingWavePrintedDiscrepancy

/-- Linear standing-wave free-surface elevation
$\xi(x, y, t) = A \cos(k_x x) \cos(k_y y) \cos(\omega t)$. -/
noncomputable def standingWaveEta (A kx ky omega : ℝ) (x y t : ℝ) : ℝ :=
  A * Real.cos (kx * x) * Real.cos (ky * y) * Real.cos (omega * t)

/-- Verbatim printed $x$-velocity field
$u_{\mathrm{printed}}(x, y, z, t) = A \frac{g}{\sigma} \frac{\cosh(k(h + (-z)))}{\cosh(k h)}
\sin(\sigma t) (k_x \sin(k_x x) \cos(k_y y))$. -/
noncomputable def standingWaveUPrinted (A g sigma kx ky k h : ℝ) (x y z t : ℝ) : ℝ :=
  A * (g / sigma) * (Real.cosh (k * (h + -z)) / Real.cosh (k * h)) * Real.sin (sigma * t) *
    (kx * Real.sin (kx * x) * Real.cos (ky * y))

/-- Verbatim printed $y$-velocity field
$v_{\mathrm{printed}}(x, y, z, t) = A \frac{g}{\sigma} \frac{\cosh(k(h + (-z)))}{\cosh(k h)}
\sin(\sigma t) (k_y \sin(k_x x) \cos(k_y y))$, retaining the printed spatial factor
$\sin(k_x x) \cos(k_y y)$. -/
noncomputable def standingWaveVPrinted (A g sigma kx ky k h : ℝ) (x y z t : ℝ) : ℝ :=
  A * (g / sigma) * (Real.cosh (k * (h + -z)) / Real.cosh (k * h)) * Real.sin (sigma * t) *
    (ky * Real.sin (kx * x) * Real.cos (ky * y))

/-- Verbatim printed vertical velocity field
$w_{\mathrm{printed}}(x, y, z, t) = A \frac{g k}{\sigma} \frac{\sinh(k(h + (-z)))}{\cosh(k h)}
\cos(k_x x) \cos(k_y y) \sin(\sigma t)$. -/
noncomputable def standingWaveWPrinted (A g sigma kx ky k h : ℝ) (x y z t : ℝ) : ℝ :=
  A * (g * k / sigma) * (Real.sinh (k * (h + -z)) / Real.cosh (k * h)) *
    Real.cos (kx * x) * Real.cos (ky * y) * Real.sin (sigma * t)

theorem standingWaveEta_def (A kx ky omega x y t : ℝ) :
    standingWaveEta A kx ky omega x y t =
      A * Real.cos (kx * x) * Real.cos (ky * y) * Real.cos (omega * t) := by rfl
@[simp, grind =] theorem standingWaveEta_apply (A kx ky omega x y t : ℝ) :
    standingWaveEta A kx ky omega x y t =
      A * Real.cos (kx * x) * Real.cos (ky * y) * Real.cos (omega * t) := by rfl

theorem standingWaveUPrinted_def (A g sigma kx ky k h x y z t : ℝ) :
    standingWaveUPrinted A g sigma kx ky k h x y z t =
      A * (g / sigma) * (Real.cosh (k * (h + -z)) / Real.cosh (k * h)) * Real.sin (sigma * t) *
        (kx * Real.sin (kx * x) * Real.cos (ky * y)) := by rfl
@[simp, grind =] theorem standingWaveUPrinted_apply (A g sigma kx ky k h x y z t : ℝ) :
    standingWaveUPrinted A g sigma kx ky k h x y z t =
      A * (g / sigma) * (Real.cosh (k * (h + -z)) / Real.cosh (k * h)) * Real.sin (sigma * t) *
        (kx * Real.sin (kx * x) * Real.cos (ky * y)) := by rfl

theorem standingWaveVPrinted_def (A g sigma kx ky k h x y z t : ℝ) :
    standingWaveVPrinted A g sigma kx ky k h x y z t =
      A * (g / sigma) * (Real.cosh (k * (h + -z)) / Real.cosh (k * h)) * Real.sin (sigma * t) *
        (ky * Real.sin (kx * x) * Real.cos (ky * y)) := by rfl
@[simp, grind =] theorem standingWaveVPrinted_apply (A g sigma kx ky k h x y z t : ℝ) :
    standingWaveVPrinted A g sigma kx ky k h x y z t =
      A * (g / sigma) * (Real.cosh (k * (h + -z)) / Real.cosh (k * h)) * Real.sin (sigma * t) *
        (ky * Real.sin (kx * x) * Real.cos (ky * y)) := by rfl

theorem standingWaveWPrinted_def (A g sigma kx ky k h x y z t : ℝ) :
    standingWaveWPrinted A g sigma kx ky k h x y z t =
      A * (g * k / sigma) * (Real.sinh (k * (h + -z)) / Real.cosh (k * h)) *
        Real.cos (kx * x) * Real.cos (ky * y) * Real.sin (sigma * t) := by rfl
@[simp, grind =] theorem standingWaveWPrinted_apply (A g sigma kx ky k h x y z t : ℝ) :
    standingWaveWPrinted A g sigma kx ky k h x y z t =
      A * (g * k / sigma) * (Real.sinh (k * (h + -z)) / Real.cosh (k * h)) *
        Real.cos (kx * x) * Real.cos (ky * y) * Real.sin (sigma * t) := by rfl

/-- Initial free-surface standing-wave shape at $t = 0$. -/
theorem standingWaveEta_zero_time (A kx ky omega x y : ℝ) :
    standingWaveEta A kx ky omega x y 0 = A * Real.cos (kx * x) * Real.cos (ky * y) := by
  simp [standingWaveEta]

/-- Exact temporal periodicity of `standingWaveEta` with period $T = 2 \pi / \omega$ for
$\omega \ne 0$. -/
theorem standingWaveEta_periodic_time {omega : ℝ} (homega : omega ≠ 0) (A kx ky x y t : ℝ) :
    standingWaveEta A kx ky omega x y (t + 2 * Real.pi / omega) =
      standingWaveEta A kx ky omega x y t := by
  simp only [standingWaveEta_apply]
  have harg : omega * (t + 2 * Real.pi / omega) = omega * t + 2 * Real.pi := by
    rw [mul_add, mul_div_cancel₀ _ homega]
  rw [harg, Real.cos_add_two_pi]

private lemma hasDerivAt_mul_linear (c s : ℝ) : HasDerivAt (fun s' : ℝ ↦ c * s') c s :=
  ((hasDerivAt_id s).const_mul c).congr_deriv (mul_one c)

private lemma hasDerivAt_cos_linear (c s : ℝ) :
    HasDerivAt (fun s' : ℝ ↦ Real.cos (c * s')) (-c * Real.sin (c * s)) s :=
  ((hasDerivAt_mul_linear c s).cos).congr_deriv (by ring)

private lemma hasDerivAt_sin_linear (c s : ℝ) :
    HasDerivAt (fun s' : ℝ ↦ Real.sin (c * s')) (c * Real.cos (c * s)) s :=
  ((hasDerivAt_mul_linear c s).sin).congr_deriv (by ring)

/-- Closed-form $x$-derivative of `standingWaveEta`. -/
@[simp] theorem surfPartialX_standingWaveEta (A kx ky omega x y t : ℝ) :
    surfPartialX (standingWaveEta A kx ky omega) x y t =
      -A * kx * Real.sin (kx * x) * Real.cos (ky * y) * Real.cos (omega * t) :=
  surfPartialX_eq_of_hasDerivAt <|
    ((((hasDerivAt_cos_linear kx x).const_mul A).mul_const
      (Real.cos (ky * y))).mul_const (Real.cos (omega * t))).congr_deriv (by ring)

/-- Closed-form $y$-derivative of `standingWaveEta`. -/
@[simp] theorem surfPartialY_standingWaveEta (A kx ky omega x y t : ℝ) :
    surfPartialY (standingWaveEta A kx ky omega) x y t =
      -A * ky * Real.cos (kx * x) * Real.sin (ky * y) * Real.cos (omega * t) :=
  surfPartialY_eq_of_hasDerivAt <|
    (((hasDerivAt_cos_linear ky y).const_mul
      (A * Real.cos (kx * x))).mul_const (Real.cos (omega * t))).congr_deriv (by ring)

/-- Closed-form time derivative of `standingWaveEta`. -/
@[simp] theorem surfPartialT_standingWaveEta (A kx ky omega x y t : ℝ) :
    surfPartialT (standingWaveEta A kx ky omega) x y t =
      -A * omega * Real.cos (kx * x) * Real.cos (ky * y) * Real.sin (omega * t) :=
  surfPartialT_eq_of_hasDerivAt <|
    ((hasDerivAt_cos_linear omega t).const_mul
      (A * Real.cos (kx * x) * Real.cos (ky * y))).congr_deriv (by ring)

/-- Homogeneous Neumann free-surface slope condition along all four walls of $[0, L_x] \times
[0, L_y]$ for `standingWaveEta`. -/
theorem standingWaveEta_wall_neumann {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (A omega x y t : ℝ) :
    let xi := standingWaveEta A (basinWaveNum Lx) (basinWaveNum Ly) omega
    surfPartialX xi 0 y t = 0 ∧ surfPartialX xi Lx y t = 0 ∧
      surfPartialY xi x 0 t = 0 ∧ surfPartialY xi x Ly t = 0 :=
  ⟨by simp, by simp [div_mul_cancel₀ _ hLx.ne'], by simp, by simp [div_mul_cancel₀ _ hLy.ne']⟩

private lemma partialX_standingWaveUPrinted (A g sigma kx ky k h x y z t : ℝ) :
    partialX (standingWaveUPrinted A g sigma kx ky k h) x y z t =
      A * (g / sigma) * (Real.cosh (k * (h + -z)) / Real.cosh (k * h)) * Real.sin (sigma * t) *
        (kx ^ 2 * Real.cos (kx * x) * Real.cos (ky * y)) :=
  partialX_eq_of_hasDerivAt <|
    ((((hasDerivAt_sin_linear kx x).const_mul kx).mul_const (Real.cos (ky * y))).const_mul
      (A * (g / sigma) * (Real.cosh (k * (h + -z)) / Real.cosh (k * h)) *
        Real.sin (sigma * t))).congr_deriv (by ring)

private lemma partialY_standingWaveVPrinted (A g sigma kx ky k h x y z t : ℝ) :
    partialY (standingWaveVPrinted A g sigma kx ky k h) x y z t =
      -A * (g / sigma) * (Real.cosh (k * (h + -z)) / Real.cosh (k * h)) * Real.sin (sigma * t) *
        (ky ^ 2 * Real.sin (kx * x) * Real.sin (ky * y)) :=
  partialY_eq_of_hasDerivAt <|
    (((hasDerivAt_cos_linear ky y).const_mul (ky * Real.sin (kx * x))).const_mul
      (A * (g / sigma) * (Real.cosh (k * (h + -z)) / Real.cosh (k * h)) *
        Real.sin (sigma * t))).congr_deriv (by ring)

private lemma partialZ_standingWaveWPrinted (A g sigma kx ky k h x y z t : ℝ) :
    partialZ (standingWaveWPrinted A g sigma kx ky k h) x y z t =
      -A * (g * k ^ 2 / sigma) * (Real.cosh (k * (h + -z)) / Real.cosh (k * h)) *
        Real.cos (kx * x) * Real.cos (ky * y) * Real.sin (sigma * t) := by
  refine partialZ_eq_of_hasDerivAt ?_
  have harg : HasDerivAt (fun z' : ℝ ↦ k * (h + -z')) (-k) z :=
    (((hasDerivAt_id z).neg.const_add h).const_mul k).congr_deriv (by ring)
  have hsh : HasDerivAt (fun z' : ℝ ↦ Real.sinh (k * (h + -z')) / Real.cosh (k * h))
      (-k * Real.cosh (k * (h + -z)) / Real.cosh (k * h)) z :=
    ((harg.sinh).div_const (Real.cosh (k * h))).congr_deriv (by ring)
  exact ((((hsh.const_mul (A * (g * k / sigma))).mul_const
    (Real.cos (kx * x))).mul_const (Real.cos (ky * y))).mul_const
    (Real.sin (sigma * t))).congr_deriv (by ring)

/-- **Concrete Discrepancy Witness for the Verbatim Printed Standing-Wave Velocity Formulas**:
instantiated on the test parameters $A = 1/10$, $L_x = L_y = 500$, $h = 10$, $g = 981/100$,
$k_x = k_y = \pi / 500$, $k = \sqrt{k_x^2 + k_y^2}$, and $\sigma = k \sqrt{g h}$ at quarter-period
$t_* = \pi / (2 \sigma)$, the verbatim printed velocity triple
`(standingWaveUPrinted, standingWaveVPrinted, standingWaveWPrinted)`:
1. has nonzero normal velocity across the closed wall $y = 0$ at $(x, y, z) = (250, 0, 0)$,
2. violates three-dimensional incompressible continuity `IsContinuity3DAt` at the strict interior
   basin point $(x, y, z) = (125, 125, -5) \in (0, 500) \times (0, 500) \times (-10, 0)$, and
3. has nonzero vertical velocity at the flat bed $z = -10$ under the upward vertical coordinate. -/
theorem standingWavePrinted_discrepancy_witness :
    let A : ℝ := 1 / 10
    let g : ℝ := 981 / 100
    let h : ℝ := 10
    let kx : ℝ := basinWaveNum 500
    let ky : ℝ := basinWaveNum 500
    let k : ℝ := totalWaveNum kx ky
    let sigma : ℝ := shallowWaterFreq k g h
    let tStar : ℝ := Real.pi / (2 * sigma)
    standingWaveVPrinted A g sigma kx ky k h 250 0 0 tStar ≠ 0 ∧
      ¬ IsContinuity3DAt
        (standingWaveUPrinted A g sigma kx ky k h)
        (standingWaveVPrinted A g sigma kx ky k h)
        (standingWaveWPrinted A g sigma kx ky k h) 125 125 (-5) tStar ∧
      standingWaveWPrinted A g sigma kx ky k h 0 0 (-10) tStar ≠ 0 := by
  intro A g h kx ky k sigma tStar
  have hA : 0 < A := by positivity
  have hg : 0 < g := by positivity
  have hh : 0 < h := by positivity
  have hkx_pos : 0 < kx := basinWaveNum_pos (by norm_num)
  have hk_pos : 0 < k := totalWaveNum_basin_pos (by norm_num) (by norm_num)
  have hsigma_pos : 0 < sigma := shallowWaterFreq_pos hk_pos hg hh
  have hsigma_ne : sigma ≠ 0 := hsigma_pos.ne'
  have hsin_t : Real.sin (sigma * tStar) = 1 := by
    have harg : sigma * tStar = Real.pi / 2 := by dsimp [tStar]; field_simp [hsigma_ne]
    rw [harg, Real.sin_pi_div_two]
  have hcosh_kh_ne : Real.cosh (k * h) ≠ 0 := (Real.cosh_pos (k * h)).ne'
  refine ⟨?_, ?_, ?_⟩
  · simp only [standingWaveVPrinted_apply]
    have harg_x : kx * 250 = Real.pi / 2 := by change Real.pi / 500 * 250 = Real.pi / 2; ring
    have harg_y : ky * 0 = 0 := mul_zero ky
    have hz : h + -(0 : ℝ) = h := by ring
    rw [hz, div_self hcosh_kh_ne, hsin_t, harg_x, Real.sin_pi_div_two, harg_y, Real.cos_zero]
    have hky_pos : 0 < ky := hkx_pos
    have hval_pos : 0 < A * (g / sigma) * 1 * 1 * (ky * 1 * 1) := by positivity
    exact hval_pos.ne'
  · rw [isContinuity3DAt_iff, partialX_standingWaveUPrinted, partialY_standingWaveVPrinted,
      partialZ_standingWaveWPrinted]
    have hkx_eq_ky : ky = kx := rfl
    have harg125 : kx * 125 = Real.pi / 4 := by change Real.pi / 500 * 125 = Real.pi / 4; ring
    have hsin_eq_cos : Real.sin (Real.pi / 4) = Real.cos (Real.pi / 4) := by
      rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hcos_pos : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
    rw [hkx_eq_ky, harg125, hsin_t, hsin_eq_cos]
    have hsum_xy :
        A * (g / sigma) * (Real.cosh (k * (h + -(-5))) / Real.cosh (k * h)) * 1 *
            (kx ^ 2 * Real.cos (Real.pi / 4) * Real.cos (Real.pi / 4)) +
          -A * (g / sigma) * (Real.cosh (k * (h + -(-5))) / Real.cosh (k * h)) * 1 *
            (kx ^ 2 * Real.cos (Real.pi / 4) * Real.cos (Real.pi / 4)) = 0 := by ring
    rw [hsum_xy, zero_add]
    have hcosh15 : 0 < Real.cosh (k * (h + -(-5))) := Real.cosh_pos _
    have hcosh10 : 0 < Real.cosh (k * h) := Real.cosh_pos _
    have hterm_pos :
        0 < A * (g * k ^ 2 / sigma) * (Real.cosh (k * (h + -(-5))) / Real.cosh (k * h)) *
          Real.cos (Real.pi / 4) * Real.cos (Real.pi / 4) * 1 := by positivity
    linarith
  · simp only [standingWaveWPrinted_apply]
    have hz : h + -(-10 : ℝ) = 20 := by dsimp [h]; norm_num
    rw [hz, mul_zero, Real.cos_zero, hsin_t]
    have hsinh_pos : 0 < Real.sinh (k * 20) := Real.sinh_pos_iff.mpr (by positivity)
    have hcosh_pos : 0 < Real.cosh (k * h) := Real.cosh_pos _
    have hval_pos :
        0 < A * (g * k / sigma) * (Real.sinh (k * 20) / Real.cosh (k * h)) * 1 * 1 * 1 := by
      positivity
    exact hval_pos.ne'

end StandingWavePrintedDiscrepancy

/-! ### Repaired 3D Finite-Depth Airy Linear Standing Wave -/

section RepairedAiryStandingWave

/-- Repaired 3D Airy linear standing-wave $x$-velocity component in upward vertical coordinate
$z \in [-h, 0]$:
$u(x, y, z, t) = A \frac{g}{\sigma} \frac{\cosh(k(h + z))}{\cosh(k h)} \sin(\sigma t)
(k_x \sin(k_x x) \cos(k_y y))$. -/
noncomputable def standingWaveU (A g sigma kx ky k h : ℝ) (x y z t : ℝ) : ℝ :=
  A * (g / sigma) * (Real.cosh (k * (h + z)) / Real.cosh (k * h)) * Real.sin (sigma * t) *
    (kx * Real.sin (kx * x) * Real.cos (ky * y))

/-- Repaired 3D Airy linear standing-wave $y$-velocity component in upward vertical coordinate
$z \in [-h, 0]$:
$v(x, y, z, t) = A \frac{g}{\sigma} \frac{\cosh(k(h + z))}{\cosh(k h)} \sin(\sigma t)
(k_y \cos(k_x x) \sin(k_y y))$. -/
noncomputable def standingWaveV (A g sigma kx ky k h : ℝ) (x y z t : ℝ) : ℝ :=
  A * (g / sigma) * (Real.cosh (k * (h + z)) / Real.cosh (k * h)) * Real.sin (sigma * t) *
    (ky * Real.cos (kx * x) * Real.sin (ky * y))

/-- Repaired 3D Airy linear standing-wave vertical velocity component in upward vertical coordinate
$z \in [-h, 0]$:
$w(x, y, z, t) = -A \frac{g k}{\sigma} \frac{\sinh(k(h + z))}{\cosh(k h)}
\cos(k_x x) \cos(k_y y) \sin(\sigma t)$. -/
noncomputable def standingWaveW (A g sigma kx ky k h : ℝ) (x y z t : ℝ) : ℝ :=
  -A * (g * k / sigma) * (Real.sinh (k * (h + z)) / Real.cosh (k * h)) *
    Real.cos (kx * x) * Real.cos (ky * y) * Real.sin (sigma * t)

theorem standingWaveU_def (A g sigma kx ky k h x y z t : ℝ) :
    standingWaveU A g sigma kx ky k h x y z t =
      A * (g / sigma) * (Real.cosh (k * (h + z)) / Real.cosh (k * h)) * Real.sin (sigma * t) *
        (kx * Real.sin (kx * x) * Real.cos (ky * y)) := by rfl
@[simp, grind =] theorem standingWaveU_apply (A g sigma kx ky k h x y z t : ℝ) :
    standingWaveU A g sigma kx ky k h x y z t =
      A * (g / sigma) * (Real.cosh (k * (h + z)) / Real.cosh (k * h)) * Real.sin (sigma * t) *
        (kx * Real.sin (kx * x) * Real.cos (ky * y)) := by rfl

theorem standingWaveV_def (A g sigma kx ky k h x y z t : ℝ) :
    standingWaveV A g sigma kx ky k h x y z t =
      A * (g / sigma) * (Real.cosh (k * (h + z)) / Real.cosh (k * h)) * Real.sin (sigma * t) *
        (ky * Real.cos (kx * x) * Real.sin (ky * y)) := by rfl
@[simp, grind =] theorem standingWaveV_apply (A g sigma kx ky k h x y z t : ℝ) :
    standingWaveV A g sigma kx ky k h x y z t =
      A * (g / sigma) * (Real.cosh (k * (h + z)) / Real.cosh (k * h)) * Real.sin (sigma * t) *
        (ky * Real.cos (kx * x) * Real.sin (ky * y)) := by rfl

theorem standingWaveW_def (A g sigma kx ky k h x y z t : ℝ) :
    standingWaveW A g sigma kx ky k h x y z t =
      -A * (g * k / sigma) * (Real.sinh (k * (h + z)) / Real.cosh (k * h)) *
        Real.cos (kx * x) * Real.cos (ky * y) * Real.sin (sigma * t) := by rfl
@[simp, grind =] theorem standingWaveW_apply (A g sigma kx ky k h x y z t : ℝ) :
    standingWaveW A g sigma kx ky k h x y z t =
      -A * (g * k / sigma) * (Real.sinh (k * (h + z)) / Real.cosh (k * h)) *
        Real.cos (kx * x) * Real.cos (ky * y) * Real.sin (sigma * t) := by rfl

/-- Closed-form $x$-derivative of `standingWaveU`. -/
@[simp] theorem partialX_standingWaveU (A g sigma kx ky k h x y z t : ℝ) :
    partialX (standingWaveU A g sigma kx ky k h) x y z t =
      A * (g / sigma) * (Real.cosh (k * (h + z)) / Real.cosh (k * h)) * Real.sin (sigma * t) *
        (kx ^ 2 * Real.cos (kx * x) * Real.cos (ky * y)) :=
  partialX_eq_of_hasDerivAt <|
    ((((hasDerivAt_sin_linear kx x).const_mul kx).mul_const (Real.cos (ky * y))).const_mul
      (A * (g / sigma) * (Real.cosh (k * (h + z)) / Real.cosh (k * h)) *
        Real.sin (sigma * t))).congr_deriv (by ring)

/-- Closed-form $y$-derivative of `standingWaveV`. -/
@[simp] theorem partialY_standingWaveV (A g sigma kx ky k h x y z t : ℝ) :
    partialY (standingWaveV A g sigma kx ky k h) x y z t =
      A * (g / sigma) * (Real.cosh (k * (h + z)) / Real.cosh (k * h)) * Real.sin (sigma * t) *
        (ky ^ 2 * Real.cos (kx * x) * Real.cos (ky * y)) :=
  partialY_eq_of_hasDerivAt <|
    (((hasDerivAt_sin_linear ky y).const_mul (ky * Real.cos (kx * x))).const_mul
      (A * (g / sigma) * (Real.cosh (k * (h + z)) / Real.cosh (k * h)) *
        Real.sin (sigma * t))).congr_deriv (by ring)

/-- Closed-form $z$-derivative of `standingWaveW`. -/
@[simp] theorem partialZ_standingWaveW (A g sigma kx ky k h x y z t : ℝ) :
    partialZ (standingWaveW A g sigma kx ky k h) x y z t =
      -A * (g * k ^ 2 / sigma) * (Real.cosh (k * (h + z)) / Real.cosh (k * h)) *
        Real.cos (kx * x) * Real.cos (ky * y) * Real.sin (sigma * t) := by
  refine partialZ_eq_of_hasDerivAt ?_
  have harg : HasDerivAt (fun z' : ℝ ↦ k * (h + z')) k z :=
    (((hasDerivAt_id z).const_add h).const_mul k).congr_deriv (by ring)
  have hsh : HasDerivAt (fun z' : ℝ ↦ Real.sinh (k * (h + z')) / Real.cosh (k * h))
      (k * Real.cosh (k * (h + z)) / Real.cosh (k * h)) z :=
    ((harg.sinh).div_const (Real.cosh (k * h))).congr_deriv (by ring)
  exact ((((hsh.const_mul (-A * (g * k / sigma))).mul_const
    (Real.cos (kx * x))).mul_const (Real.cos (ky * y))).mul_const
    (Real.sin (sigma * t))).congr_deriv (by ring)

/-- Closed-form time derivative of `standingWaveU`. -/
@[simp] theorem partialT_standingWaveU (A g sigma kx ky k h x y z t : ℝ) :
    partialT (standingWaveU A g sigma kx ky k h) x y z t =
      A * (g / sigma) * (Real.cosh (k * (h + z)) / Real.cosh (k * h)) *
        (sigma * Real.cos (sigma * t)) * (kx * Real.sin (kx * x) * Real.cos (ky * y)) :=
  partialT_eq_of_hasDerivAt <|
    (((hasDerivAt_sin_linear sigma t).const_mul
      (A * (g / sigma) * (Real.cosh (k * (h + z)) / Real.cosh (k * h)))).mul_const
      (kx * Real.sin (kx * x) * Real.cos (ky * y))).congr_deriv (by ring)

/-- Closed-form time derivative of `standingWaveV`. -/
@[simp] theorem partialT_standingWaveV (A g sigma kx ky k h x y z t : ℝ) :
    partialT (standingWaveV A g sigma kx ky k h) x y z t =
      A * (g / sigma) * (Real.cosh (k * (h + z)) / Real.cosh (k * h)) *
        (sigma * Real.cos (sigma * t)) * (ky * Real.cos (kx * x) * Real.sin (ky * y)) :=
  partialT_eq_of_hasDerivAt <|
    (((hasDerivAt_sin_linear sigma t).const_mul
      (A * (g / sigma) * (Real.cosh (k * (h + z)) / Real.cosh (k * h)))).mul_const
      (ky * Real.cos (kx * x) * Real.sin (ky * y))).congr_deriv (by ring)

/-- Exact 3D irrotationality (zero vorticity $\nabla \times \mathbf{u} = \mathbf{0}$) of the
repaired Airy standing-wave velocity field throughout $\mathbb{R}^4$. -/
theorem standingWave_irrotational (A g sigma kx ky k h x y z t : ℝ) :
    let u := standingWaveU A g sigma kx ky k h
    let v := standingWaveV A g sigma kx ky k h
    let w := standingWaveW A g sigma kx ky k h
    partialY u x y z t = partialX v x y z t ∧
      partialZ u x y z t = partialX w x y z t ∧
      partialZ v x y z t = partialY w x y z t := by
  have huy : partialY (standingWaveU A g sigma kx ky k h) x y z t =
      -A * (g / sigma) * (Real.cosh (k * (h + z)) / Real.cosh (k * h)) * Real.sin (sigma * t) *
        (kx * ky * Real.sin (kx * x) * Real.sin (ky * y)) :=
    partialY_eq_of_hasDerivAt <|
      (((hasDerivAt_cos_linear ky y).const_mul (kx * Real.sin (kx * x))).const_mul
        (A * (g / sigma) * (Real.cosh (k * (h + z)) / Real.cosh (k * h)) *
          Real.sin (sigma * t))).congr_deriv (by ring)
  have hvx : partialX (standingWaveV A g sigma kx ky k h) x y z t =
      -A * (g / sigma) * (Real.cosh (k * (h + z)) / Real.cosh (k * h)) * Real.sin (sigma * t) *
        (kx * ky * Real.sin (kx * x) * Real.sin (ky * y)) :=
    partialX_eq_of_hasDerivAt <|
      ((((hasDerivAt_cos_linear kx x).const_mul ky).mul_const (Real.sin (ky * y))).const_mul
        (A * (g / sigma) * (Real.cosh (k * (h + z)) / Real.cosh (k * h)) *
          Real.sin (sigma * t))).congr_deriv (by ring)
  have harg : HasDerivAt (fun z' : ℝ ↦ k * (h + z')) k z :=
    (((hasDerivAt_id z).const_add h).const_mul k).congr_deriv (by ring)
  have hch : HasDerivAt (fun z' : ℝ ↦ Real.cosh (k * (h + z')) / Real.cosh (k * h))
      (k * Real.sinh (k * (h + z)) / Real.cosh (k * h)) z :=
    ((harg.cosh).div_const (Real.cosh (k * h))).congr_deriv (by ring)
  have huz : partialZ (standingWaveU A g sigma kx ky k h) x y z t =
      A * (g * k / sigma) * (Real.sinh (k * (h + z)) / Real.cosh (k * h)) *
        (kx * Real.sin (kx * x)) * Real.cos (ky * y) * Real.sin (sigma * t) :=
    partialZ_eq_of_hasDerivAt <|
      (((hch.const_mul (A * (g / sigma))).mul_const (Real.sin (sigma * t))).mul_const
        (kx * Real.sin (kx * x) * Real.cos (ky * y))).congr_deriv (by ring)
  have hwx : partialX (standingWaveW A g sigma kx ky k h) x y z t =
      A * (g * k / sigma) * (Real.sinh (k * (h + z)) / Real.cosh (k * h)) *
        (kx * Real.sin (kx * x)) * Real.cos (ky * y) * Real.sin (sigma * t) :=
    partialX_eq_of_hasDerivAt <|
      ((((hasDerivAt_cos_linear kx x).const_mul
        (-A * (g * k / sigma) * (Real.sinh (k * (h + z)) / Real.cosh (k * h)))).mul_const
        (Real.cos (ky * y))).mul_const (Real.sin (sigma * t))).congr_deriv (by ring)
  have hvz : partialZ (standingWaveV A g sigma kx ky k h) x y z t =
      A * (g * k / sigma) * (Real.sinh (k * (h + z)) / Real.cosh (k * h)) *
        Real.cos (kx * x) * (ky * Real.sin (ky * y)) * Real.sin (sigma * t) :=
    partialZ_eq_of_hasDerivAt <|
      (((hch.const_mul (A * (g / sigma))).mul_const (Real.sin (sigma * t))).mul_const
        (ky * Real.cos (kx * x) * Real.sin (ky * y))).congr_deriv (by ring)
  have hwy : partialY (standingWaveW A g sigma kx ky k h) x y z t =
      A * (g * k / sigma) * (Real.sinh (k * (h + z)) / Real.cosh (k * h)) *
        Real.cos (kx * x) * (ky * Real.sin (ky * y)) * Real.sin (sigma * t) :=
    partialY_eq_of_hasDerivAt <|
      (((hasDerivAt_cos_linear ky y).const_mul
        (-A * (g * k / sigma) * (Real.sinh (k * (h + z)) / Real.cosh (k * h)) *
          Real.cos (kx * x))).mul_const (Real.sin (sigma * t))).congr_deriv (by ring)
  exact ⟨huy.trans hvx.symm, huz.trans hwx.symm, hvz.trans hwy.symm⟩

/-- **Global 3D Continuity of the Repaired Airy Standing Wave**: for all parameters and all
$(x, y, z, t) \in \mathbb{R}^4$, `(standingWaveU, standingWaveV, standingWaveW)` satisfies
`IsContinuity3DAt` whenever $k = \mathrm{totalWaveNum}(k_x, k_y)$. -/
theorem isContinuity3DAt_standingWave (A g sigma kx ky h x y z t : ℝ) :
    let k := totalWaveNum kx ky
    IsContinuity3DAt
      (standingWaveU A g sigma kx ky k h)
      (standingWaveV A g sigma kx ky k h)
      (standingWaveW A g sigma kx ky k h) x y z t := by
  intro k
  rw [isContinuity3DAt_iff, partialX_standingWaveU, partialY_standingWaveV, partialZ_standingWaveW]
  have hk2 : k ^ 2 = kx ^ 2 + ky ^ 2 := totalWaveNum_sq kx ky
  linear_combination
    A * (g / sigma) * (Real.cosh (k * (h + z)) / Real.cosh (k * h)) *
      Real.cos (kx * x) * Real.cos (ky * y) * Real.sin (sigma * t) * hk2.symm

/-- **Closed-Basin Impermeable Wall and Flat-Bottom Boundary Conditions** for the repaired Airy
standing wave on $[0, L_x] \times [0, L_y] \times [-h, 0]$. -/
theorem standingWave_closed_wall_and_bottom_bc {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (A g sigma k h x y z t : ℝ) :
    let kx := basinWaveNum Lx
    let ky := basinWaveNum Ly
    let u := standingWaveU A g sigma kx ky k h
    let v := standingWaveV A g sigma kx ky k h
    let w := standingWaveW A g sigma kx ky k h
    u 0 y z t = 0 ∧ u Lx y z t = 0 ∧
      v x 0 z t = 0 ∧ v x Ly z t = 0 ∧
      w x y (-h) t = 0 ∧
      IsBottomKinematicBCAt (fun _ _ ↦ h) u v w x y t := by
  intro kx ky u v w
  have hw_bed : w x y (-h) t = 0 := by simp [w]
  refine ⟨by simp [u], by simp [u, kx, div_mul_cancel₀ _ hLx.ne'],
    by simp [v], by simp [v, ky, div_mul_cancel₀ _ hLy.ne'], hw_bed, ?_⟩
  rw [isBottomKinematicBCAt_iff_of_flat (depthPartialX_of_indep (fun _ ↦ h) x y)
    (depthPartialY_of_indep (fun _ ↦ h) x y)]
  exact hw_bed

/-- **Linearized Free-Surface Horizontal Momentum Balance** at $z = 0$ for the repaired Airy
standing wave whenever $\sigma \ne 0$. -/
theorem standingWave_linearized_surface_momentum {sigma : ℝ} (hsigma : sigma ≠ 0)
    (A g kx ky k h x y t : ℝ) :
    let xi := standingWaveEta A kx ky sigma
    let u := standingWaveU A g sigma kx ky k h
    let v := standingWaveV A g sigma kx ky k h
    partialT u x y 0 t = -g * surfPartialX xi x y t ∧
      partialT v x y 0 t = -g * surfPartialY xi x y t := by
  intro xi u v
  have hch_ne : Real.cosh (k * h) ≠ 0 := (Real.cosh_pos (k * h)).ne'
  refine ⟨?_, ?_⟩
  · rw [partialT_standingWaveU, surfPartialX_standingWaveEta, add_zero, div_self hch_ne]
    field_simp [hsigma]
  · rw [partialT_standingWaveV, surfPartialY_standingWaveEta, add_zero, div_self hch_ne]
    field_simp [hsigma]

/-- **Exact Linearized Free-Surface Kinematic Boundary Condition** at $z = 0$ for the repaired Airy
standing wave under the Airy dispersion relation $\sigma = \mathrm{airyWaveFreq}(k, g, h)$. -/
theorem standingWave_linearized_surface_kinematic_airy {k g h : ℝ}
    (hk : 0 < k) (hg : 0 < g) (hh : 0 < h) (A kx ky x y t : ℝ) :
    let sigma := airyWaveFreq k g h
    surfPartialT (standingWaveEta A kx ky sigma) x y t =
      standingWaveW A g sigma kx ky k h x y 0 t := by
  intro sigma
  have hsigma_ne : sigma ≠ 0 := (airyWaveFreq_pos hk hg hh).ne'
  have hsigma_sq : sigma ^ 2 = g * k * (Real.sinh (k * h) / Real.cosh (k * h)) := by
    rw [airyWaveFreq_sq hk.le hg.le hh.le, Real.tanh_eq_sinh_div_cosh]
  have hcoeff : (g * k / sigma) * (Real.sinh (k * h) / Real.cosh (k * h)) = sigma := by
    apply mul_right_cancel₀ hsigma_ne
    calc (g * k / sigma) * (Real.sinh (k * h) / Real.cosh (k * h)) * sigma
        = (g * k / sigma * sigma) * (Real.sinh (k * h) / Real.cosh (k * h)) := by ring
      _ = g * k * (Real.sinh (k * h) / Real.cosh (k * h)) := by rw [div_mul_cancel₀ _ hsigma_ne]
      _ = sigma * sigma := by rw [← hsigma_sq, sq]
  rw [surfPartialT_standingWaveEta, standingWaveW_apply, add_zero]
  linear_combination
    A * Real.cos (kx * x) * Real.cos (ky * y) * Real.sin (sigma * t) * hcoeff

/-- **Complete Repaired 3D Airy Standing-Wave Benchmark Theorem**: for any positive basin dimensions
$0 < L_x$, $0 < L_y$, positive depth $0 < h$, and positive gravity $0 < g$, with
$k_x = \pi / L_x$, $k_y = \pi / L_y$, $k = \sqrt{k_x^2 + k_y^2}$, and
$\sigma = \sqrt{g k \tanh(k h)}$, the Airy standing wave satisfies global 3D continuity, all four
lateral closed-wall impermeability conditions, flat-bottom kinematic impermeability, linearized
free-surface horizontal momentum balance, and the exact linearized free-surface kinematic boundary
condition. -/
theorem standingWave_airy_benchmark_solution {Lx Ly h g : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hh : 0 < h) (hg : 0 < g) (A x y z t : ℝ) :
    let kx := basinWaveNum Lx
    let ky := basinWaveNum Ly
    let k := totalWaveNum kx ky
    let sigma := airyWaveFreq k g h
    let xi := standingWaveEta A kx ky sigma
    let u := standingWaveU A g sigma kx ky k h
    let v := standingWaveV A g sigma kx ky k h
    let w := standingWaveW A g sigma kx ky k h
    IsContinuity3DAt u v w x y z t ∧
      (u 0 y z t = 0 ∧ u Lx y z t = 0 ∧ v x 0 z t = 0 ∧ v x Ly z t = 0) ∧
      IsBottomKinematicBCAt (fun _ _ ↦ h) u v w x y t ∧
      (partialT u x y 0 t = -g * surfPartialX xi x y t ∧
        partialT v x y 0 t = -g * surfPartialY xi x y t) ∧
      surfPartialT xi x y t = w x y 0 t := by
  intro kx ky k sigma xi u v w
  have hk : 0 < k := totalWaveNum_basin_pos hLx hLy
  have hsigma : 0 < sigma := airyWaveFreq_pos hk hg hh
  rcases standingWave_closed_wall_and_bottom_bc hLx hLy A g sigma k h x y z t with
    ⟨hu0, huL, hv0, hvL, _, hbot⟩
  exact ⟨isContinuity3DAt_standingWave A g sigma kx ky h x y z t,
    ⟨hu0, huL, hv0, hvL⟩, hbot,
    standingWave_linearized_surface_momentum hsigma.ne' A g kx ky k h x y t,
    standingWave_linearized_surface_kinematic_airy hk hg hh A kx ky x y t⟩

end RepairedAiryStandingWave

/-! ### Exact Linearized Inviscid Hydrostatic (HPE) Standing Wave -/

section HydrostaticStandingWave

/-- Depth-uniform linearized hydrostatic standing-wave $x$-velocity component:
$u_{\mathrm{HPE}}(x, y, z, t) = A \frac{g}{\sigma} \sin(\sigma t)
(k_x \sin(k_x x) \cos(k_y y))$. -/
noncomputable def hpeStandingWaveU (A g sigma kx ky : ℝ) (x y _z t : ℝ) : ℝ :=
  A * (g / sigma) * Real.sin (sigma * t) * (kx * Real.sin (kx * x) * Real.cos (ky * y))

/-- Depth-uniform linearized hydrostatic standing-wave $y$-velocity component:
$v_{\mathrm{HPE}}(x, y, z, t) = A \frac{g}{\sigma} \sin(\sigma t)
(k_y \cos(k_x x) \sin(k_y y))$. -/
noncomputable def hpeStandingWaveV (A g sigma kx ky : ℝ) (x y _z t : ℝ) : ℝ :=
  A * (g / sigma) * Real.sin (sigma * t) * (ky * Real.cos (kx * x) * Real.sin (ky * y))

/-- Linear-in-depth hydrostatic standing-wave vertical velocity component:
$w_{\mathrm{HPE}}(x, y, z, t) = -A \sigma \frac{h + z}{h} \cos(k_x x) \cos(k_y y)
\sin(\sigma t)$. -/
noncomputable def hpeStandingWaveW (A sigma kx ky h : ℝ) (x y z t : ℝ) : ℝ :=
  -A * sigma * ((h + z) / h) * Real.cos (kx * x) * Real.cos (ky * y) * Real.sin (sigma * t)

theorem hpeStandingWaveU_def (A g sigma kx ky x y z t : ℝ) :
    hpeStandingWaveU A g sigma kx ky x y z t =
      A * (g / sigma) * Real.sin (sigma * t) * (kx * Real.sin (kx * x) * Real.cos (ky * y)) := by
  rfl
@[simp, grind =] theorem hpeStandingWaveU_apply (A g sigma kx ky x y z t : ℝ) :
    hpeStandingWaveU A g sigma kx ky x y z t =
      A * (g / sigma) * Real.sin (sigma * t) * (kx * Real.sin (kx * x) * Real.cos (ky * y)) := by
  rfl

theorem hpeStandingWaveV_def (A g sigma kx ky x y z t : ℝ) :
    hpeStandingWaveV A g sigma kx ky x y z t =
      A * (g / sigma) * Real.sin (sigma * t) * (ky * Real.cos (kx * x) * Real.sin (ky * y)) := by
  rfl
@[simp, grind =] theorem hpeStandingWaveV_apply (A g sigma kx ky x y z t : ℝ) :
    hpeStandingWaveV A g sigma kx ky x y z t =
      A * (g / sigma) * Real.sin (sigma * t) * (ky * Real.cos (kx * x) * Real.sin (ky * y)) := by
  rfl

theorem hpeStandingWaveW_def (A sigma kx ky h x y z t : ℝ) :
    hpeStandingWaveW A sigma kx ky h x y z t =
      -A * sigma * ((h + z) / h) * Real.cos (kx * x) * Real.cos (ky * y) *
        Real.sin (sigma * t) := by rfl
@[simp, grind =] theorem hpeStandingWaveW_apply (A sigma kx ky h x y z t : ℝ) :
    hpeStandingWaveW A sigma kx ky h x y z t =
      -A * sigma * ((h + z) / h) * Real.cos (kx * x) * Real.cos (ky * y) *
        Real.sin (sigma * t) := by rfl

@[simp] theorem partialX_hpeStandingWaveU (A g sigma kx ky x y z t : ℝ) :
    partialX (hpeStandingWaveU A g sigma kx ky) x y z t =
      A * (g / sigma) * Real.sin (sigma * t) *
        (kx ^ 2 * Real.cos (kx * x) * Real.cos (ky * y)) :=
  partialX_eq_of_hasDerivAt <|
    ((((hasDerivAt_sin_linear kx x).const_mul kx).mul_const
      (Real.cos (ky * y))).const_mul (A * (g / sigma) * Real.sin (sigma * t))).congr_deriv
      (by ring)

@[simp] theorem partialY_hpeStandingWaveV (A g sigma kx ky x y z t : ℝ) :
    partialY (hpeStandingWaveV A g sigma kx ky) x y z t =
      A * (g / sigma) * Real.sin (sigma * t) *
        (ky ^ 2 * Real.cos (kx * x) * Real.cos (ky * y)) :=
  partialY_eq_of_hasDerivAt <|
    (((hasDerivAt_sin_linear ky y).const_mul (ky * Real.cos (kx * x))).const_mul
      (A * (g / sigma) * Real.sin (sigma * t))).congr_deriv (by ring)

@[simp] theorem partialZ_hpeStandingWaveW (A sigma kx ky h x y z t : ℝ) :
    partialZ (hpeStandingWaveW A sigma kx ky h) x y z t =
      -A * (sigma / h) * Real.cos (kx * x) * Real.cos (ky * y) * Real.sin (sigma * t) := by
  refine partialZ_eq_of_hasDerivAt ?_
  have hlin : HasDerivAt (fun z' : ℝ ↦ (h + z') / h) (1 / h) z :=
    (((hasDerivAt_id z).const_add h).div_const h).congr_deriv (by ring)
  exact ((((hlin.const_mul (-A * sigma)).mul_const (Real.cos (kx * x))).mul_const
    (Real.cos (ky * y))).mul_const (Real.sin (sigma * t))).congr_deriv (by ring)

@[simp] theorem partialT_hpeStandingWaveU (A g sigma kx ky x y z t : ℝ) :
    partialT (hpeStandingWaveU A g sigma kx ky) x y z t =
      A * (g / sigma) * (sigma * Real.cos (sigma * t)) *
        (kx * Real.sin (kx * x) * Real.cos (ky * y)) :=
  partialT_eq_of_hasDerivAt <|
    (((hasDerivAt_sin_linear sigma t).const_mul (A * (g / sigma))).mul_const
      (kx * Real.sin (kx * x) * Real.cos (ky * y))).congr_deriv (by ring)

@[simp] theorem partialT_hpeStandingWaveV (A g sigma kx ky x y z t : ℝ) :
    partialT (hpeStandingWaveV A g sigma kx ky) x y z t =
      A * (g / sigma) * (sigma * Real.cos (sigma * t)) *
        (ky * Real.cos (kx * x) * Real.sin (ky * y)) :=
  partialT_eq_of_hasDerivAt <|
    (((hasDerivAt_sin_linear sigma t).const_mul (A * (g / sigma))).mul_const
      (ky * Real.cos (kx * x) * Real.sin (ky * y))).congr_deriv (by ring)

/-- **Global 3D Continuity of the Linearized Hydrostatic Standing Wave** under shallow-water
dispersion $\sigma = k \sqrt{g h}$. -/
theorem isContinuity3DAt_hpeStandingWave {Lx Ly h g : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hh : 0 < h) (hg : 0 < g) (A x y z t : ℝ) :
    let kx := basinWaveNum Lx
    let ky := basinWaveNum Ly
    let k := totalWaveNum kx ky
    let sigma := shallowWaterFreq k g h
    IsContinuity3DAt
      (hpeStandingWaveU A g sigma kx ky)
      (hpeStandingWaveV A g sigma kx ky)
      (hpeStandingWaveW A sigma kx ky h) x y z t := by
  intro kx ky k sigma
  have hk : 0 < k := totalWaveNum_basin_pos hLx hLy
  have hsigma_ne : sigma ≠ 0 := (shallowWaterFreq_pos hk hg hh).ne'
  have hh_ne : h ≠ 0 := hh.ne'
  have hdisp : sigma ^ 2 = g * h * (kx ^ 2 + ky ^ 2) := by
    rw [shallowWaterFreq_sq hg.le hh.le, totalWaveNum_sq]
  rw [isContinuity3DAt_iff, partialX_hpeStandingWaveU, partialY_hpeStandingWaveV,
    partialZ_hpeStandingWaveW]
  have hcoeff : g / sigma * (kx ^ 2 + ky ^ 2) - sigma / h = 0 := by
    field_simp [hsigma_ne, hh_ne]; linarith [hdisp]
  linear_combination
    A * Real.cos (kx * x) * Real.cos (ky * y) * Real.sin (sigma * t) * hcoeff

/-- **Complete Linearized Inviscid Hydrostatic (HPE) Standing-Wave Benchmark Theorem**: for any
$0 < L_x$, $0 < L_y$, $0 < h$, and $0 < g$, with $k_x = \pi / L_x$, $k_y = \pi / L_y$,
$k = \sqrt{k_x^2 + k_y^2}$, and $\sigma = k \sqrt{g h}$, the hydrostatic standing wave
`(hpeStandingWaveU, hpeStandingWaveV, hpeStandingWaveW)` satisfies:
1. global 3D continuity `IsContinuity3DAt` throughout $\mathbb{R}^4$,
2. all four lateral closed-wall no-normal-flow conditions and flat-bottom `IsBottomKinematicBCAt`,
3. linearized inviscid HPE horizontal momentum balance at **all** depths $z \in \mathbb{R}$, and
4. the linearized free-surface kinematic condition $\partial_t \xi = w|_{z=0}$ together with exact
   linearized depth-integrated continuity over $[-h, 0]$. -/
theorem hpeStandingWave_benchmark_solution {Lx Ly h g : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hh : 0 < h) (hg : 0 < g) (A x y z t : ℝ) :
    let kx := basinWaveNum Lx
    let ky := basinWaveNum Ly
    let k := totalWaveNum kx ky
    let sigma := shallowWaterFreq k g h
    let xi := standingWaveEta A kx ky sigma
    let u := hpeStandingWaveU A g sigma kx ky
    let v := hpeStandingWaveV A g sigma kx ky
    let w := hpeStandingWaveW A sigma kx ky h
    IsContinuity3DAt u v w x y z t ∧
      (u 0 y z t = 0 ∧ u Lx y z t = 0 ∧ v x 0 z t = 0 ∧ v x Ly z t = 0 ∧
        IsBottomKinematicBCAt (fun _ _ ↦ h) u v w x y t) ∧
      (partialT u x y z t = -g * surfPartialX xi x y t ∧
        partialT v x y z t = -g * surfPartialY xi x y t) ∧
      surfPartialT xi x y t = w x y 0 t ∧
      surfPartialT xi x y t +
          surfPartialX (depthIntegratedU (fun _ _ ↦ h) (fun _ _ _ ↦ 0) u) x y t +
          surfPartialY (depthIntegratedV (fun _ _ ↦ h) (fun _ _ _ ↦ 0) v) x y t = 0 := by
  intro kx ky k sigma xi u v w
  have hk : 0 < k := totalWaveNum_basin_pos hLx hLy
  have hsigma_ne : sigma ≠ 0 := (shallowWaterFreq_pos hk hg hh).ne'
  have hh_ne : h ≠ 0 := hh.ne'
  have hdisp : sigma ^ 2 = g * h * (kx ^ 2 + ky ^ 2) := by
    rw [shallowWaterFreq_sq hg.le hh.le, totalWaveNum_sq]
  refine ⟨isContinuity3DAt_hpeStandingWave hLx hLy hh hg A x y z t, ?_, ?_, ?_, ?_⟩
  · refine ⟨by simp [u], by simp [u, kx, div_mul_cancel₀ _ hLx.ne'],
      by simp [v], by simp [v, ky, div_mul_cancel₀ _ hLy.ne'], ?_⟩
    rw [isBottomKinematicBCAt_iff_of_flat (depthPartialX_of_indep (fun _ ↦ h) x y)
      (depthPartialY_of_indep (fun _ ↦ h) x y)]
    simp [w]
  · refine ⟨?_, ?_⟩
    · rw [partialT_hpeStandingWaveU, surfPartialX_standingWaveEta]; field_simp [hsigma_ne]
    · rw [partialT_hpeStandingWaveV, surfPartialY_standingWaveEta]; field_simp [hsigma_ne]
  · change surfPartialT (standingWaveEta A kx ky sigma) x y t =
      hpeStandingWaveW A sigma kx ky h x y 0 t
    rw [surfPartialT_standingWaveEta, hpeStandingWaveW_apply, add_zero, div_self hh_ne, mul_one]
  · have hU_eq : depthIntegratedU (fun _ _ ↦ h) (fun _ _ _ ↦ 0) u =
        fun x' y' t' ↦ h * (A * (g / sigma) * Real.sin (sigma * t') *
          (kx * Real.sin (kx * x') * Real.cos (ky * y'))) := by
      ext x' y' t'
      have hu_lam : u = fun x'' y'' _ t'' ↦ A * (g / sigma) * Real.sin (sigma * t'') *
          (kx * Real.sin (kx * x'') * Real.cos (ky * y'')) := rfl
      rw [hu_lam]; simp
    have hV_eq : depthIntegratedV (fun _ _ ↦ h) (fun _ _ _ ↦ 0) v =
        fun x' y' t' ↦ h * (A * (g / sigma) * Real.sin (sigma * t') *
          (ky * Real.cos (kx * x') * Real.sin (ky * y'))) := by
      ext x' y' t'
      have hv_lam : v = fun x'' y'' _ t'' ↦ A * (g / sigma) * Real.sin (sigma * t'') *
          (ky * Real.cos (kx * x'') * Real.sin (ky * y'')) := rfl
      rw [hv_lam]; simp
    have hUx : surfPartialX (depthIntegratedU (fun _ _ ↦ h) (fun _ _ _ ↦ 0) u) x y t =
        h * A * (g / sigma) * Real.sin (sigma * t) *
          (kx ^ 2 * Real.cos (kx * x) * Real.cos (ky * y)) := by
      rw [hU_eq]
      exact surfPartialX_eq_of_hasDerivAt <|
        (((((hasDerivAt_sin_linear kx x).const_mul kx).mul_const
          (Real.cos (ky * y))).const_mul (A * (g / sigma) * Real.sin (sigma * t))).const_mul
          h).congr_deriv (by ring)
    have hVy : surfPartialY (depthIntegratedV (fun _ _ ↦ h) (fun _ _ _ ↦ 0) v) x y t =
        h * A * (g / sigma) * Real.sin (sigma * t) *
          (ky ^ 2 * Real.cos (kx * x) * Real.cos (ky * y)) := by
      rw [hV_eq]
      exact surfPartialY_eq_of_hasDerivAt <|
        ((((hasDerivAt_sin_linear ky y).const_mul (ky * Real.cos (kx * x))).const_mul
          (A * (g / sigma) * Real.sin (sigma * t))).const_mul h).congr_deriv (by ring)
    rw [surfPartialT_standingWaveEta, hUx, hVy]
    have hcoeff : -sigma + h * (g / sigma) * (kx ^ 2 + ky ^ 2) = 0 := by
      field_simp [hsigma_ne]; linarith [hdisp]
    linear_combination
      A * Real.cos (kx * x) * Real.cos (ky * y) * Real.sin (sigma * t) * hcoeff

end HydrostaticStandingWave

/-! ### Steady Wind-Driven Circulatory Flow in a Closed Basin -/

section WindDrivenCirculatoryFlow

/-- Closed-basin steady wind-driven free-surface slope
$\frac{\partial \xi}{\partial x} = \frac{3}{2} \frac{\tau_w}{\rho g H}
\frac{2 \nu_z + k_{\mathrm{fric}} H}{3 \nu_z + k_{\mathrm{fric}} H}$. -/
noncomputable def windDrivenSlope (tauW rho g H nuZ kFric : ℝ) : ℝ :=
  (3 / 2) * (tauW / (rho * g * H)) * ((2 * nuZ + kFric * H) / (3 * nuZ + kFric * H))

/-- Steady vertical velocity distribution for constant vertical eddy viscosity $\nu_z$, surface
wind stress $\tau_w$, fluid density $\rho$, water depth $H$, and barotropic slope $s$:
$u(z) = \frac{1}{6 \nu_z} g s (3 z^2 - H^2) + \frac{\tau_w}{2 \rho \nu_z} (H + 2 z)$. -/
noncomputable def windDrivenVelocity (g nuZ rho H tauW slope : ℝ) (z : ℝ) : ℝ :=
  (1 / (6 * nuZ)) * g * slope * (3 * z ^ 2 - H ^ 2) + (tauW / (2 * rho * nuZ)) * (H + 2 * z)

/-- Coupled closed-basin steady wind-driven velocity distribution substituting
`slope := windDrivenSlope tauW rho g H nuZ kFric` into `windDrivenVelocity`. -/
noncomputable def windDrivenClosedBasinVel (tauW rho g H nuZ kFric : ℝ) (z : ℝ) : ℝ :=
  windDrivenVelocity g nuZ rho H tauW (windDrivenSlope tauW rho g H nuZ kFric) z

/-- Three-dimensional space-time embedding $(x, y, z, t) \mapsto u(z)$ of
`windDrivenClosedBasinVel`. -/
noncomputable def windDrivenU3D (tauW rho g H nuZ kFric : ℝ) (_x _y z _t : ℝ) : ℝ :=
  windDrivenClosedBasinVel tauW rho g H nuZ kFric z

/-- Steady barotropic free-surface elevation field $\xi(x, y, t) = s x$ associated with
`windDrivenSlope`. -/
noncomputable def windDrivenEta (tauW rho g H nuZ kFric : ℝ) (x _y _t : ℝ) : ℝ :=
  windDrivenSlope tauW rho g H nuZ kFric * x

theorem windDrivenSlope_def (tauW rho g H nuZ kFric : ℝ) :
    windDrivenSlope tauW rho g H nuZ kFric =
      (3 / 2) * (tauW / (rho * g * H)) * ((2 * nuZ + kFric * H) / (3 * nuZ + kFric * H)) := by rfl
@[simp, grind =] theorem windDrivenSlope_apply (tauW rho g H nuZ kFric : ℝ) :
    windDrivenSlope tauW rho g H nuZ kFric =
      (3 / 2) * (tauW / (rho * g * H)) * ((2 * nuZ + kFric * H) / (3 * nuZ + kFric * H)) := by rfl

theorem windDrivenVelocity_def (g nuZ rho H tauW slope z : ℝ) :
    windDrivenVelocity g nuZ rho H tauW slope z =
      (1 / (6 * nuZ)) * g * slope * (3 * z ^ 2 - H ^ 2) +
        (tauW / (2 * rho * nuZ)) * (H + 2 * z) := by rfl
@[simp, grind =] theorem windDrivenVelocity_apply (g nuZ rho H tauW slope z : ℝ) :
    windDrivenVelocity g nuZ rho H tauW slope z =
      (1 / (6 * nuZ)) * g * slope * (3 * z ^ 2 - H ^ 2) +
        (tauW / (2 * rho * nuZ)) * (H + 2 * z) := by rfl

theorem windDrivenClosedBasinVel_def (tauW rho g H nuZ kFric z : ℝ) :
    windDrivenClosedBasinVel tauW rho g H nuZ kFric z =
      windDrivenVelocity g nuZ rho H tauW (windDrivenSlope tauW rho g H nuZ kFric) z := by rfl
@[simp, grind =] theorem windDrivenClosedBasinVel_apply (tauW rho g H nuZ kFric z : ℝ) :
    windDrivenClosedBasinVel tauW rho g H nuZ kFric z =
      windDrivenVelocity g nuZ rho H tauW (windDrivenSlope tauW rho g H nuZ kFric) z := by rfl

theorem windDrivenU3D_def (tauW rho g H nuZ kFric x y z t : ℝ) :
    windDrivenU3D tauW rho g H nuZ kFric x y z t =
      windDrivenClosedBasinVel tauW rho g H nuZ kFric z := by rfl
@[simp, grind =] theorem windDrivenU3D_apply (tauW rho g H nuZ kFric x y z t : ℝ) :
    windDrivenU3D tauW rho g H nuZ kFric x y z t =
      windDrivenClosedBasinVel tauW rho g H nuZ kFric z := by rfl

theorem windDrivenEta_def (tauW rho g H nuZ kFric x y t : ℝ) :
    windDrivenEta tauW rho g H nuZ kFric x y t =
      windDrivenSlope tauW rho g H nuZ kFric * x := by rfl
@[simp, grind =] theorem windDrivenEta_apply (tauW rho g H nuZ kFric x y t : ℝ) :
    windDrivenEta tauW rho g H nuZ kFric x y t =
      windDrivenSlope tauW rho g H nuZ kFric * x := by rfl

/-- Exact `HasDerivAt` certificate for `windDrivenVelocity`. -/
theorem hasDerivAt_windDrivenVelocity (g nuZ rho H tauW slope z : ℝ) :
    HasDerivAt (windDrivenVelocity g nuZ rho H tauW slope)
      (g * slope / nuZ * z + tauW / (rho * nuZ)) z := by
  have h1 : HasDerivAt (fun z' : ℝ ↦ 3 * z' ^ 2 - H ^ 2) (6 * z) z :=
    (((hasDerivAt_pow 2 z).const_mul 3).sub_const (H ^ 2)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun z' : ℝ ↦ H + 2 * z') 2 z :=
    (((hasDerivAt_id z).const_mul 2).const_add H).congr_deriv (by ring)
  exact ((h1.const_mul ((1 / (6 * nuZ)) * g * slope)).add
    (h2.const_mul (tauW / (2 * rho * nuZ)))).congr_deriv (by ring)

/-- First vertical derivative of `windDrivenVelocity`:
$u'(z) = \frac{g s}{\nu_z} z + \frac{\tau_w}{\rho \nu_z}$. -/
@[simp] theorem deriv_windDrivenVelocity (g nuZ rho H tauW slope z : ℝ) :
    deriv (windDrivenVelocity g nuZ rho H tauW slope) z =
      g * slope / nuZ * z + tauW / (rho * nuZ) :=
  (hasDerivAt_windDrivenVelocity g nuZ rho H tauW slope z).deriv

/-- Second vertical derivative of `windDrivenVelocity`: $u''(z) = \frac{g s}{\nu_z}$. -/
@[simp] theorem deriv_deriv_windDrivenVelocity (g nuZ rho H tauW slope z : ℝ) :
    deriv (deriv (windDrivenVelocity g nuZ rho H tauW slope)) z = g * slope / nuZ := by
  have heq : deriv (windDrivenVelocity g nuZ rho H tauW slope) =
      fun z' ↦ g * slope / nuZ * z' + tauW / (rho * nuZ) := by
    ext z'; exact deriv_windDrivenVelocity g nuZ rho H tauW slope z'
  rw [heq]
  exact (((hasDerivAt_id z).const_mul (g * slope / nuZ)).add_const
    (tauW / (rho * nuZ))).congr_deriv (by ring) |>.deriv

/-- Viscous-barotropic ODE $\nu_z u''(z) = g s$ for `windDrivenVelocity` when $\nu_z \ne 0$. -/
theorem windDrivenVelocity_ode {nuZ : ℝ} (hnuZ : nuZ ≠ 0) (g rho H tauW slope z : ℝ) :
    nuZ * deriv (deriv (windDrivenVelocity g nuZ rho H tauW slope)) z = g * slope := by
  rw [deriv_deriv_windDrivenVelocity, mul_div_cancel₀ _ hnuZ]

/-- Surface wind-stress boundary condition $\nu_z u'(0) = \tau_w / \rho$ for `windDrivenVelocity`
when $\nu_z \ne 0$. -/
theorem windDrivenVelocity_surfaceBC {nuZ : ℝ} (hnuZ : nuZ ≠ 0) (g rho H tauW slope : ℝ) :
    nuZ * deriv (windDrivenVelocity g nuZ rho H tauW slope) 0 = tauW / rho := by
  rw [deriv_windDrivenVelocity, mul_zero, zero_add]; field_simp [hnuZ]

/-- Zero depth-integrated volume flux $\int_{-H}^0 u(z)\,\mathrm{d}z = 0$ for `windDrivenVelocity`
for **every** barotropic slope $s \in \mathbb{R}$. -/
theorem integral_windDrivenVelocity_eq_zero (g nuZ rho H tauW slope : ℝ) :
    (∫ z in -H..0, windDrivenVelocity g nuZ rho H tauW slope z) = 0 := by
  let F : ℝ → ℝ := fun z ↦
    (1 / (6 * nuZ)) * g * slope * (z ^ 3 - H ^ 2 * z) +
      (tauW / (2 * rho * nuZ)) * (H * z + z ^ 2)
  have hF_deriv : ∀ z ∈ uIcc (-H) 0,
      HasDerivAt F (windDrivenVelocity g nuZ rho H tauW slope z) z := fun z _ ↦ by
    have h1 : HasDerivAt (fun z' : ℝ ↦ z' ^ 3 - H ^ 2 * z') (3 * z ^ 2 - H ^ 2) z :=
      ((hasDerivAt_pow 3 z).sub ((hasDerivAt_id z).const_mul (H ^ 2))).congr_deriv (by ring)
    have h2 : HasDerivAt (fun z' : ℝ ↦ H * z' + z' ^ 2) (H + 2 * z) z :=
      (((hasDerivAt_id z).const_mul H).add (hasDerivAt_pow 2 z)).congr_deriv (by ring)
    exact ((h1.const_mul ((1 / (6 * nuZ)) * g * slope)).add
      (h2.const_mul (tauW / (2 * rho * nuZ)))).congr_deriv rfl
  have hcont : Continuous (windDrivenVelocity g nuZ rho H tauW slope) :=
    Differentiable.continuous fun z ↦
      (hasDerivAt_windDrivenVelocity g nuZ rho H tauW slope z).differentiableAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hcont.intervalIntegrable (-H) 0)]
  dsimp [F]; ring

/-- Exact equivalence between the linearized bottom-friction boundary condition
$\nu_z u'(-H) = k_{\mathrm{fric}} u(-H)$ on `windDrivenVelocity` and the closed-basin slope formula
`slope = windDrivenSlope tauW rho g H nuZ kFric`. -/
theorem windDrivenVelocity_bottomBC_iff_slope_eq {tauW rho g H nuZ kFric slope : ℝ}
    (hH : 0 < H) (hnuZ : 0 < nuZ) (hrho : 0 < rho) (hg : 0 < g)
    (hdenom : 3 * nuZ + kFric * H ≠ 0) :
    nuZ * deriv (windDrivenVelocity g nuZ rho H tauW slope) (-H) =
        kFric * windDrivenVelocity g nuZ rho H tauW slope (-H) ↔
      slope = windDrivenSlope tauW rho g H nuZ kFric := by
  have hH_ne : H ≠ 0 := hH.ne'
  have hnuZ_ne : nuZ ≠ 0 := hnuZ.ne'
  have hrho_ne : rho ≠ 0 := hrho.ne'
  have hg_ne : g ≠ 0 := hg.ne'
  rw [deriv_windDrivenVelocity, windDrivenVelocity_apply, windDrivenSlope_apply]
  set D := 3 * nuZ + kFric * H with hD_def
  have hD_ne : D ≠ 0 := hdenom
  constructor
  · intro hbc
    have hscaled : (nuZ * (g * slope / nuZ * -H + tauW / (rho * nuZ))) * (6 * rho * nuZ) =
        (kFric * (1 / (6 * nuZ) * g * slope * (3 * (-H) ^ 2 - H ^ 2) +
          tauW / (2 * rho * nuZ) * (H + 2 * -H))) * (6 * rho * nuZ) :=
      congrArg (fun q ↦ q * (6 * rho * nuZ)) hbc
    have hsimp :
        (nuZ * (g * slope / nuZ * -H + tauW / (rho * nuZ))) * (6 * rho * nuZ) -
          (kFric * (1 / (6 * nuZ) * g * slope * (3 * (-H) ^ 2 - H ^ 2) +
            tauW / (2 * rho * nuZ) * (H + 2 * -H))) * (6 * rho * nuZ) =
          3 * tauW * (2 * nuZ + kFric * H) - slope * (2 * rho * g * H * D) := by
      rw [hD_def]; field_simp [hnuZ_ne, hrho_ne]; ring
    have hlin : slope * (2 * rho * g * H * D) = 3 * tauW * (2 * nuZ + kFric * H) := by linarith
    have hprod_ne : 2 * rho * g * H * D ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hrho_ne) hg_ne) hH_ne) hD_ne
    apply mul_right_cancel₀ hprod_ne
    rw [hlin]
    field_simp [hrho_ne, hg_ne, hH_ne, hD_ne]
  · intro hslope
    rw [hslope]
    field_simp [hrho_ne, hg_ne, hH_ne, hnuZ_ne, hD_ne]
    rw [hD_def]; ring

/-- **Exact Closed-Basin Wind-Driven Boundary-Value Problem Solution**: whenever $0 < H$,
$0 < \nu_z$, $0 < \rho$, $0 < g$, and $3 \nu_z + k_{\mathrm{fric}} H \ne 0$, the coupled
closed-basin velocity distribution `u := windDrivenClosedBasinVel tauW rho g H nuZ kFric` and
barotropic slope `s := windDrivenSlope tauW rho g H nuZ kFric` satisfy:
1. the steady viscous-barotropic ODE $\nu_z u''(z) = g s$ for all $z \in \mathbb{R}$,
2. the surface wind-stress boundary condition $\nu_z u'(0) = \tau_w / \rho$,
3. the linearized bottom-friction boundary condition $\nu_z u'(-H) = k_{\mathrm{fric}} u(-H)$, and
4. closed-basin zero depth-integrated volume flux $\int_{-H}^0 u(z)\,\mathrm{d}z = 0$. -/
theorem windDrivenClosedBasinVel_solves_bvp {tauW rho g H nuZ kFric : ℝ}
    (hH : 0 < H) (hnuZ : 0 < nuZ) (hrho : 0 < rho) (hg : 0 < g)
    (hdenom : 3 * nuZ + kFric * H ≠ 0) :
    let u := windDrivenClosedBasinVel tauW rho g H nuZ kFric
    let s := windDrivenSlope tauW rho g H nuZ kFric
    (∀ z : ℝ, nuZ * deriv (deriv u) z = g * s) ∧
      nuZ * deriv u 0 = tauW / rho ∧
      nuZ * deriv u (-H) = kFric * u (-H) ∧
      (∫ z in -H..0, u z) = 0 := by
  have hnuZ_ne : nuZ ≠ 0 := hnuZ.ne'
  refine ⟨fun z ↦ windDrivenVelocity_ode hnuZ_ne g rho H tauW _ z,
    windDrivenVelocity_surfaceBC hnuZ_ne g rho H tauW _,
    (windDrivenVelocity_bottomBC_iff_slope_eq hH hnuZ hrho hg hdenom).mpr rfl,
    integral_windDrivenVelocity_eq_zero g nuZ rho H tauW _⟩

/-- Nonnegative-friction specialization of `windDrivenClosedBasinVel_solves_bvp`: when
$0 \le k_{\mathrm{fric}}$, $0 < \nu_z$, and $0 < H$, the denominator $3 \nu_z + k_{\mathrm{fric}} H$
is strictly positive automatically. -/
theorem windDrivenClosedBasinVel_solves_bvp_of_nonneg {tauW rho g H nuZ kFric : ℝ}
    (hH : 0 < H) (hnuZ : 0 < nuZ) (hrho : 0 < rho) (hg : 0 < g) (hkFric : 0 ≤ kFric) :
    let u := windDrivenClosedBasinVel tauW rho g H nuZ kFric
    let s := windDrivenSlope tauW rho g H nuZ kFric
    (∀ z : ℝ, nuZ * deriv (deriv u) z = g * s) ∧
      nuZ * deriv u 0 = tauW / rho ∧
      nuZ * deriv u (-H) = kFric * u (-H) ∧
      (∫ z in -H..0, u z) = 0 :=
  windDrivenClosedBasinVel_solves_bvp hH hnuZ hrho hg (by positivity)

/-- **3D Governing-Equation and Boundary-Condition Embedding** for the closed-basin wind-driven
circulatory flow: embedding `u := windDrivenClosedBasinVel tauW rho g H nuZ kFric` into 3D
space-time as `U3D := windDrivenU3D tauW rho g H nuZ kFric`, `V3D := 0`, `W3D := 0`, with
free-surface slope field `xi := windDrivenEta tauW rho g H nuZ kFric`, satisfies `IsXMomentumAt`,
`IsYMomentumAt`, `IsContinuity3DAt`, `IsBottomKinematicBCAt`, linearized `IsSurfaceDynamicBCAt`,
`IsBottomDynamicBCAt`, and linearized `IsDepthIntegratedContinuityAt` throughout $\mathbb{R}^4$. -/
theorem windDrivenU3D_solves_governing_equations {tauW rho g H nuZ kFric : ℝ}
    (hH : 0 < H) (hnuZ : 0 < nuZ) (hrho : 0 < rho) (hg : 0 < g)
    (hdenom : 3 * nuZ + kFric * H ≠ 0) (nuH x y z t : ℝ) :
    let u := windDrivenClosedBasinVel tauW rho g H nuZ kFric
    let U3D := windDrivenU3D tauW rho g H nuZ kFric
    let zero3D : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ _ _ _ ↦ 0
    let xi := windDrivenEta tauW rho g H nuZ kFric
    IsXMomentumAt g nuH 0 (fun _ _ _ _ ↦ nuZ) U3D zero3D zero3D xi x y z t ∧
      IsYMomentumAt g nuH 0 (fun _ _ _ _ ↦ nuZ) U3D zero3D zero3D xi x y z t ∧
      IsContinuity3DAt U3D zero3D zero3D x y z t ∧
      IsBottomKinematicBCAt (fun _ _ ↦ H) U3D zero3D zero3D x y t ∧
      IsSurfaceDynamicBCAt nuZ (fun _ _ _ ↦ 0) (fun _ _ _ ↦ tauW / rho) (fun _ _ _ ↦ 0)
        U3D zero3D x y t ∧
      IsBottomDynamicBCAt nuZ (fun _ _ ↦ H) (fun _ _ _ ↦ kFric * u (-H)) (fun _ _ _ ↦ 0)
        U3D zero3D x y t ∧
      IsDepthIntegratedContinuityAt (fun _ _ ↦ H) (fun _ _ _ ↦ 0) U3D zero3D x y t := by
  intro u U3D zero3D xi
  let s := windDrivenSlope tauW rho g H nuZ kFric
  rcases windDrivenClosedBasinVel_solves_bvp (tauW := tauW) hH hnuZ hrho hg hdenom with
    ⟨hode, hsurf, hbot, hflux⟩
  have hpx_U : ∀ a b c d, partialX U3D a b c d = 0 := fun a b c d ↦
    partialX_of_indep (fun _ z' _ ↦ u z') a b c d
  have hpy_U : ∀ a b c d, partialY U3D a b c d = 0 := fun a b c d ↦
    partialY_of_indep (fun _ z' _ ↦ u z') a b c d
  have hpt_U : ∀ a b c d, partialT U3D a b c d = 0 := fun a b c d ↦
    partialT_of_indep (fun _ _ z' ↦ u z') a b c d
  have hpxx_U : partialX (partialX U3D) x y z t = 0 := by
    have heq : partialX U3D = zero3D := by ext a b c d; exact hpx_U a b c d
    rw [heq]; exact partialX_of_indep (fun _ _ _ ↦ (0 : ℝ)) x y z t
  have hpyy_U : partialY (partialY U3D) x y z t = 0 := by
    have heq : partialY U3D = zero3D := by ext a b c d; exact hpy_U a b c d
    rw [heq]; exact partialY_of_indep (fun _ _ _ ↦ (0 : ℝ)) x y z t
  have hpxx_0 : partialX (partialX zero3D) x y z t = 0 := by
    have heq : partialX zero3D = zero3D := by
      ext a b c d; exact partialX_of_indep (fun _ _ _ ↦ (0 : ℝ)) a b c d
    rw [heq]; exact partialX_of_indep (fun _ _ _ ↦ (0 : ℝ)) x y z t
  have hpyy_0 : partialY (partialY zero3D) x y z t = 0 := by
    have heq : partialY zero3D = zero3D := by
      ext a b c d; exact partialY_of_indep (fun _ _ _ ↦ (0 : ℝ)) a b c d
    rw [heq]; exact partialY_of_indep (fun _ _ _ ↦ (0 : ℝ)) x y z t
  have hpz_U : ∀ a b c d, partialZ U3D a b c d = deriv u c := fun a b c d ↦
    partialZ_eq_of_hasDerivAt
      (hasDerivAt_windDrivenVelocity g nuZ rho H tauW s c).differentiableAt.hasDerivAt
  have hpzz_U : partialZ (partialZ U3D) x y z t = deriv (deriv u) z := by
    have heq : partialZ U3D = fun _ _ z' _ ↦ deriv u z' := by ext a b c d; exact hpz_U a b c d
    rw [heq]
    have hdu_diff : DifferentiableAt ℝ (deriv u) z := by
      have hd_eq : deriv u = fun z' ↦ g * s / nuZ * z' + tauW / (rho * nuZ) := by
        ext z'; exact deriv_windDrivenVelocity g nuZ rho H tauW s z'
      rw [hd_eq]
      exact (((hasDerivAt_id z).const_mul (g * s / nuZ)).add_const _).differentiableAt
    exact partialZ_eq_of_hasDerivAt hdu_diff.hasDerivAt
  have hspx_xi : surfPartialX xi x y t = s := by
    have heq : xi = fun x' _ _ ↦ s * x' + 0 := by ext x' _ _; simp [xi, s]
    rw [heq, surfPartialX_affine]
  have hspy_xi : surfPartialY xi x y t = 0 :=
    surfPartialY_of_indep (fun x' _ ↦ s * x') x y t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isXMomentumAt_iff, hpt_U, hpx_U, hpy_U, hpxx_U, hpyy_U, vertDiffusion_const, hpzz_U,
      hspx_xi, hode z]
    simp [zero3D, s]
  · rw [isYMomentumAt_iff, hpxx_0, hpyy_0, hspy_xi, vertDiffusion_of_indep_z]
    simp [zero3D]
  · rw [isContinuity3DAt_iff, hpx_U]; simp [zero3D]
  · rw [isBottomKinematicBCAt_iff_of_flat (depthPartialX_of_indep (fun _ ↦ H) x y)
      (depthPartialY_of_indep (fun _ ↦ H) x y)]
  · rw [isSurfaceDynamicBCAt_iff, hpz_U]; exact ⟨hsurf, by simp [zero3D]⟩
  · rw [isBottomDynamicBCAt_iff, hpz_U]; exact ⟨hbot, by simp [zero3D]⟩
  · rw [isDepthIntegratedContinuityAt_iff]
    have hU_int : depthIntegratedU (fun _ _ ↦ H) (fun _ _ _ ↦ 0) U3D = fun _ _ _ ↦ 0 := by
      ext a b c; rw [depthIntegratedU_def]; exact hflux
    have hV_int : depthIntegratedV (fun _ _ ↦ H) (fun _ _ _ ↦ 0) zero3D = fun _ _ _ ↦ 0 := by
      ext a b c; simp [zero3D]
    rw [hU_int, hV_int]; simp

/-- Uniqueness of `windDrivenVelocity` for a prescribed barotropic slope $s$: if $0 < H$,
$0 < \nu_z$, and a twice-differentiable function $u : \mathbb{R} \to \mathbb{R}$ satisfies
$\nu_z u'' = g s$, $\nu_z u'(0) = \tau_w / \rho$, and $\int_{-H}^0 u(z)\,\mathrm{d}z = 0$, then
$u = \mathrm{windDrivenVelocity}(g, \nu_z, \rho, H, \tau_w, s)$ everywhere on $\mathbb{R}$. -/
theorem eq_windDrivenVelocity_of_ode_surf_flux {g nuZ rho H tauW s : ℝ} {u : ℝ → ℝ}
    (hH : 0 < H) (hnuZ : 0 < nuZ)
    (hu_diff : Differentiable ℝ u) (hdu_diff : Differentiable ℝ (deriv u))
    (hode : ∀ z : ℝ, nuZ * deriv (deriv u) z = g * s)
    (hsurf : nuZ * deriv u 0 = tauW / rho)
    (hflux : (∫ z in -H..0, u z) = 0) :
    ∀ z : ℝ, u z = windDrivenVelocity g nuZ rho H tauW s z := by
  have hnuZ_ne : nuZ ≠ 0 := hnuZ.ne'
  let v : ℝ → ℝ := windDrivenVelocity g nuZ rho H tauW s
  let d : ℝ → ℝ := fun z ↦ u z - v z
  have hv_diff : Differentiable ℝ v := fun z ↦
    (hasDerivAt_windDrivenVelocity g nuZ rho H tauW s z).differentiableAt
  have hdv_diff : Differentiable ℝ (deriv v) := by
    have heq : deriv v = fun z ↦ g * s / nuZ * z + tauW / (rho * nuZ) := by
      ext z; exact deriv_windDrivenVelocity g nuZ rho H tauW s z
    rw [heq]
    exact fun z ↦ (((hasDerivAt_id z).const_mul (g * s / nuZ)).add_const _).differentiableAt
  have hd_diff : Differentiable ℝ d := hu_diff.sub hv_diff
  have hdd_eq : deriv d = fun z ↦ deriv u z - deriv v z := by
    ext z; exact ((hu_diff z).hasDerivAt.sub (hv_diff z).hasDerivAt).deriv
  have hdd_diff : Differentiable ℝ (deriv d) := by
    rw [hdd_eq]; exact hdu_diff.sub hdv_diff
  have hdd_deriv_zero : ∀ z : ℝ, deriv (deriv d) z = 0 := fun z ↦ by
    have hsub : deriv (deriv d) z = deriv (deriv u) z - deriv (deriv v) z := by
      rw [hdd_eq]; exact ((hdu_diff z).hasDerivAt.sub (hdv_diff z).hasDerivAt).deriv
    have hu_zz : deriv (deriv u) z = g * s / nuZ := by
      apply mul_left_cancel₀ hnuZ_ne
      rw [hode z, mul_div_cancel₀ _ hnuZ_ne]
    rw [hsub, hu_zz, deriv_deriv_windDrivenVelocity, sub_self]
  have hdd_const : ∀ z : ℝ, deriv d z = deriv d 0 := fun z ↦
    is_const_of_deriv_eq_zero hdd_diff hdd_deriv_zero z 0
  have hdd0 : deriv d 0 = 0 := by
    rw [hdd_eq]; dsimp only
    apply mul_left_cancel₀ hnuZ_ne
    rw [mul_sub, hsurf, windDrivenVelocity_surfaceBC hnuZ_ne, sub_self, mul_zero]
  have hd_const : ∀ z : ℝ, d z = d 0 := fun z ↦
    is_const_of_deriv_eq_zero hd_diff (fun z' ↦ (hdd_const z').trans hdd0) z 0
  have hint_d : (∫ z in -H..0, d z) = 0 := by
    have hu_int : IntervalIntegrable u volume (-H) 0 := hu_diff.continuous.intervalIntegrable _ _
    have hv_int : IntervalIntegrable v volume (-H) 0 := hv_diff.continuous.intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hu_int hv_int, hflux,
      integral_windDrivenVelocity_eq_zero, sub_zero]
  have hint_const : (∫ z in -H..0, d z) = H * d 0 := by
    have heq : (∫ z in -H..0, d z) = ∫ _ in -H..0, d 0 :=
      intervalIntegral.integral_congr fun z _ ↦ hd_const z
    rw [heq, intervalIntegral.integral_const, smul_eq_mul, zero_sub, neg_neg]
  have hd0 : d 0 = 0 := (mul_eq_zero.mp (hint_const.symm.trans hint_d)).resolve_left hH.ne'
  exact fun z ↦ sub_eq_zero.mp ((hd_const z).trans hd0)

/-- **Global Uniqueness of the Closed-Basin Wind-Driven Velocity and Free-Surface Slope**: if
$0 < H$, $0 < \nu_z$, $0 < \rho$, $0 < g$, $3 \nu_z + k_{\mathrm{fric}} H \ne 0$,
$s \in \mathbb{R}$, and $u : \mathbb{R} \to \mathbb{R}$ is differentiable with differentiable
`deriv u` satisfying:
- $\forall z \in \mathbb{R},\; \nu_z u''(z) = g s$,
- $\nu_z u'(0) = \tau_w / \rho$,
- $\nu_z u'(-H) = k_{\mathrm{fric}} u(-H)$, and
- $\int_{-H}^0 u(z)\,\mathrm{d}z = 0$,
then `s = windDrivenSlope tauW rho g H nuZ kFric` and
`∀ z : ℝ, u z = windDrivenClosedBasinVel tauW rho g H nuZ kFric z`. -/
theorem eq_windDrivenClosedBasinVel_and_slope_of_solves_bvp
    {tauW rho g H nuZ kFric s : ℝ} {u : ℝ → ℝ}
    (hH : 0 < H) (hnuZ : 0 < nuZ) (hrho : 0 < rho) (hg : 0 < g)
    (hdenom : 3 * nuZ + kFric * H ≠ 0)
    (hu_diff : Differentiable ℝ u) (hdu_diff : Differentiable ℝ (deriv u))
    (hode : ∀ z : ℝ, nuZ * deriv (deriv u) z = g * s)
    (hsurf : nuZ * deriv u 0 = tauW / rho)
    (hbot : nuZ * deriv u (-H) = kFric * u (-H))
    (hflux : (∫ z in -H..0, u z) = 0) :
    s = windDrivenSlope tauW rho g H nuZ kFric ∧
      ∀ z : ℝ, u z = windDrivenClosedBasinVel tauW rho g H nuZ kFric z := by
  have hu_eq_v : u = windDrivenVelocity g nuZ rho H tauW s := by
    ext z; exact eq_windDrivenVelocity_of_ode_surf_flux hH hnuZ hu_diff hdu_diff hode hsurf hflux z
  rw [hu_eq_v] at hbot
  have hs_eq : s = windDrivenSlope tauW rho g H nuZ kFric :=
    (windDrivenVelocity_bottomBC_iff_slope_eq hH hnuZ hrho hg hdenom).mp hbot
  refine ⟨hs_eq, fun z ↦ ?_⟩
  rw [hu_eq_v, hs_eq, windDrivenClosedBasinVel_apply]

/-- Closed-form free-surface velocity $u(0) = \frac{\tau_w H (4 \nu_z + k_{\mathrm{fric}} H)}
{4 \rho \nu_z (3 \nu_z + k_{\mathrm{fric}} H)}$ for `windDrivenClosedBasinVel`. -/
theorem windDrivenClosedBasinVel_surface_eq {tauW rho g H nuZ kFric : ℝ}
    (hH : 0 < H) (hnuZ : 0 < nuZ) (hrho : 0 < rho) (hg : 0 < g)
    (hdenom : 3 * nuZ + kFric * H ≠ 0) :
    windDrivenClosedBasinVel tauW rho g H nuZ kFric 0 =
      tauW * H * (4 * nuZ + kFric * H) / (4 * rho * nuZ * (3 * nuZ + kFric * H)) := by
  have hH_ne : H ≠ 0 := hH.ne'
  have hnuZ_ne : nuZ ≠ 0 := hnuZ.ne'
  have hrho_ne : rho ≠ 0 := hrho.ne'
  have hg_ne : g ≠ 0 := hg.ne'
  rw [windDrivenClosedBasinVel_apply, windDrivenVelocity_apply, windDrivenSlope_apply]
  set D := 3 * nuZ + kFric * H with hD_def
  have hD_ne : D ≠ 0 := hdenom
  field_simp [hH_ne, hnuZ_ne, hrho_ne, hg_ne, hD_ne]
  rw [hD_def]; ring

/-- Closed-form near-bed velocity $u(-H) = -\frac{\tau_w H}{2 \rho (3 \nu_z + k_{\mathrm{fric}} H)}$
for `windDrivenClosedBasinVel`. -/
theorem windDrivenClosedBasinVel_bottom_eq {tauW rho g H nuZ kFric : ℝ}
    (hH : 0 < H) (hnuZ : 0 < nuZ) (hrho : 0 < rho) (hg : 0 < g)
    (hdenom : 3 * nuZ + kFric * H ≠ 0) :
    windDrivenClosedBasinVel tauW rho g H nuZ kFric (-H) =
      -(tauW * H / (2 * rho * (3 * nuZ + kFric * H))) := by
  have hH_ne : H ≠ 0 := hH.ne'
  have hnuZ_ne : nuZ ≠ 0 := hnuZ.ne'
  have hrho_ne : rho ≠ 0 := hrho.ne'
  have hg_ne : g ≠ 0 := hg.ne'
  rw [windDrivenClosedBasinVel_apply, windDrivenVelocity_apply, windDrivenSlope_apply]
  set D := 3 * nuZ + kFric * H with hD_def
  have hD_ne : D ≠ 0 := hdenom
  field_simp [hH_ne, hnuZ_ne, hrho_ne, hg_ne, hD_ne]
  rw [hD_def]; ring

/-- **General Circulatory Flow-Reversal Theorem**: for any positive wind stress $0 < \tau_w$,
$0 < \rho$, $0 < g$, $0 < H$, $0 < \nu_z$, and nonnegative bed friction $0 \le k_{\mathrm{fric}}$,
the closed-basin wind-driven flow exhibits a strictly positive downwind surface setup slope,
strictly positive downwind surface current $u(0) > 0$, strictly negative upwind bottom return
current $u(-H) < 0$, and an interior flow-reversal depth $z_0 \in (-H, 0)$ with $u(z_0) = 0$. -/
theorem windDrivenClosedBasinVel_circulatory_reversal {tauW rho g H nuZ kFric : ℝ}
    (htauW : 0 < tauW) (hrho : 0 < rho) (hg : 0 < g) (hH : 0 < H) (hnuZ : 0 < nuZ)
    (hkFric : 0 ≤ kFric) :
    let u := windDrivenClosedBasinVel tauW rho g H nuZ kFric
    0 < windDrivenSlope tauW rho g H nuZ kFric ∧
      0 < u 0 ∧
      u (-H) < 0 ∧
      ∃ z₀ ∈ Ioo (-H) 0, u z₀ = 0 := by
  intro u
  have hdenom_pos : 0 < 3 * nuZ + kFric * H := by positivity
  have hslope_pos : 0 < windDrivenSlope tauW rho g H nuZ kFric := by
    rw [windDrivenSlope_apply]; positivity
  have hu0_pos : 0 < u 0 := by
    change 0 < windDrivenClosedBasinVel tauW rho g H nuZ kFric 0
    rw [windDrivenClosedBasinVel_surface_eq hH hnuZ hrho hg hdenom_pos.ne']
    positivity
  have hub_neg : u (-H) < 0 := by
    change windDrivenClosedBasinVel tauW rho g H nuZ kFric (-H) < 0
    rw [windDrivenClosedBasinVel_bottom_eq hH hnuZ hrho hg hdenom_pos.ne']
    have hpos : 0 < tauW * H / (2 * rho * (3 * nuZ + kFric * H)) := by positivity
    linarith
  have hu_cont : ContinuousOn u (Icc (-H) 0) :=
    (Differentiable.continuous fun z ↦
      (hasDerivAt_windDrivenVelocity g nuZ rho H tauW _ z).differentiableAt).continuousOn
  have hmem : (0 : ℝ) ∈ u '' Icc (-H) 0 :=
    intermediate_value_Icc (by linarith) hu_cont ⟨hub_neg.le, hu0_pos.le⟩
  rcases hmem with ⟨z₀, hz₀_Icc, hz₀_eq⟩
  have hz₀_gt : -H < z₀ := lt_of_le_of_ne hz₀_Icc.1 fun h ↦ by rw [← h] at hz₀_eq; linarith
  have hz₀_lt : z₀ < 0 := lt_of_le_of_ne hz₀_Icc.2 fun h ↦ by rw [h] at hz₀_eq; linarith
  exact ⟨hslope_pos, hu0_pos, hub_neg, z₀, ⟨hz₀_gt, hz₀_lt⟩, hz₀_eq⟩

/-- **Concrete Benchmark Verification on the Test Parameters**
($\tau_w = 1/10\,\mathrm{N/m^2}$, $\rho = 1000\,\mathrm{kg/m^3}$, $g = 981/100\,\mathrm{m/s^2}$,
$H = 40\,\mathrm{m}$, $\nu_z = 3/100\,\mathrm{m^2/s}$, $k_{\mathrm{fric}} = 5/1000\,\mathrm{m/s}$):
computes the exact rational barotropic slope, surface downwind velocity, and near-bed upwind return
velocity, confirming circulatory velocity reversal across the $40\,\mathrm{m}$ water column. -/
theorem windDrivenPaperBenchmark_check :
    let tauW : ℝ := 1 / 10
    let rho : ℝ := 1000
    let g : ℝ := 981 / 100
    let H : ℝ := 40
    let nuZ : ℝ := 3 / 100
    let kFric : ℝ := 5 / 1000
    windDrivenSlope tauW rho g H nuZ kFric = 13 / 37932000 ∧
      0 < windDrivenSlope tauW rho g H nuZ kFric ∧
      windDrivenClosedBasinVel tauW rho g H nuZ kFric 0 = 16 / 435 ∧
      0 < windDrivenClosedBasinVel tauW rho g H nuZ kFric 0 ∧
      windDrivenClosedBasinVel tauW rho g H nuZ kFric (-40) = -1 / 145 ∧
      windDrivenClosedBasinVel tauW rho g H nuZ kFric (-40) < 0 := by
  simp only [windDrivenClosedBasinVel_apply, windDrivenVelocity_apply, windDrivenSlope_apply]
  norm_num

end WindDrivenCirculatoryFlow

end Papers.arxiv_2408_00990
