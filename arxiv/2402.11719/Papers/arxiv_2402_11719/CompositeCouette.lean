module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bodhinanda Chandra, Ryota Hashimoto, Ken
   Kamrin, Kenichi Soga, "Mixed material point method formulation, stabilization, and validation
   for a unified analysis of free-surface and seepage flow", arXiv:2402.11719 (v1),
   https://arxiv.org/abs/2402.11719, DOI: https://doi.org/10.1016/j.jcp.2024.113457. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2402_11719.ContinuumBalance

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Steady Brinkman–Forchheimer Couette Flow in a Composite Free-Fluid/Porous Channel

Steady laminar Couette shear flow in a two-dimensional parallel-plate composite channel from
Section 3.2 and Appendix C.5 of Bodhinanda Chandra, Ryota Hashimoto, Ken Kamrin, and Kenichi Soga,
*Mixed material point method formulation, stabilization, and validation for a unified analysis of
free-surface and seepage flow* (`arXiv:2402.11719v1`), formalized under standard Lean axioms. Two
horizontal plates separated by total height $H > 0$ enclose a clear-fluid gap
$-\delta \le y \le 0$ above a bottom plate moving horizontally at speed $v_{\mathrm{bottom}} > 0$
and a rigid saturated porous layer $0 \le y \le L$ ($\delta + L = H$) of porosity $\theta$ and
intrinsic permeability $k$ attached to a stationary top plate.

## Main declarations

* `normalizedPerm`, `darcyNumberH`, `reynoldsDelta`, `reynoldsH`, `viscosityRatioSqrt`,
  `forchheimerParamF`, `couetteParamA`, `couetteParamB`, `couetteParamD`: dimensional and
  nondimensional Couette groups and Kuznetsov integration constant.
* `porousGoverningEq_iff_nondimensional`, `freeFluidGoverningEq_iff_nondimensional`: exact scaling
  equivalences between the dimensional steady Brinkman–Forchheimer / Stokes equations (using
  `linearDragCoeff` and `nonlinearDragCoeff`) and their normalized ODEs.
* `couetteShearField`, `partialDerivX2D`, `partialDerivY2D`, `hasFDerivAt_couetteShearField`,
  `differentiableAt_couetteShearField`, `fderivDivergence_couetteShearField`,
  `continuityResidual_couetteShearField_const`, `couetteRmsError`, `couetteInftyError`: planar
  Couette velocity field on `EuclideanSpace ℝ (Fin 2)` with vanishing horizontal derivative,
  canonical `MeasureTheory.fderivDivergence`, and constant-porosity `continuityResidual`, together
  with nodal root-mean-square and infinity velocity error norms.
* `couetteInterfaceResidual`, `couetteInterfaceVel`, `couetteInterfaceVel_spec`,
  `couetteInterfaceVel_unique`, `couetteInterfaceVel_strictAnti_B_zero`: unique solvability on
  $[0, \infty)$, strict interior bounds $0 < \tilde{v}_{i,x} < 1$, and Darcy-number comparative
  statics for the transcendental interface velocity equation.
* `printedCouetteStressJumpBC`, `repairedCouetteStressJumpBC`,
  `section32Case1_not_printedCouetteStressJumpBC`: printed versus first-derivative
  Ochoa-Tapia–Whitaker tangential stress jump conditions and benchmark refutation of the printed
  second-derivative form.
* `couetteFreeVel`, `paperCouettePorousVel`, `repairedCouettePorousVel`,
  `section32Case1_paperCouettePorousVel_counterexample`, `repairedKuznetsovSolution_spec`,
  `deriv_repairedCouettePorousVel_zero_eq_deriv_couetteFreeVel_iff`: printed and repaired
  Kuznetsov velocity profiles, benchmark refutation of the inverted prefactor, complete
  verification of boundary/interface/ODE/far-field laws for the repaired profile, and exact
  characterization of the interfacial slope kink across viscosity ratios.

## Source correspondence

* `article.tex` (`arXiv:2402.11719v1`), Section 3.2
  (`\label{subsec:couette_flow_composite}`, lines 1136–1240): benchmark composite channel
  parameters, viscosity-jump slope kink discussion, and nodal error metrics.
* `article.tex` (`arXiv:2402.11719v1`), Appendix C.5
  (`\label{app:couette}`, lines 1795–1845): governing equations
  `\label{eq:ff_governing_equations_couette}` and `\label{eq:pm_governing_equations_couette}`,
  boundary and interface conditions `\label{eq:bc_couette_analytical}` and
  `\label{eq:bc_couette_analytical_a}`–`\label{eq:bc_couette_analytical_e}`, nondimensional
  parameters `\label{eq:couette_dimensional}` and `\label{eq:couette_nondimensional}`,
  transcendental interface equation, and Kuznetsov analytical profile.

-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2402_11719

/-! ### 1. Nondimensional Parameters and Dimensional-to-Nondimensional Scaling Bridge -/

section ParametersAndScaling

/-- Intrinsic permeability normalized by porosity squared, $\tilde{k} = k / \theta^2$. -/
def normalizedPerm (k θ : ℝ) : ℝ := k / θ ^ 2

theorem normalizedPerm_def (k θ : ℝ) : normalizedPerm k θ = k / θ ^ 2 := by rfl
@[simp, grind =] theorem normalizedPerm_zero_left (θ : ℝ) : normalizedPerm 0 θ = 0 := by
  simp [normalizedPerm]
@[simp, grind =] theorem normalizedPerm_zero_right (k : ℝ) : normalizedPerm k 0 = 0 := by
  simp [normalizedPerm]
@[simp, grind =] theorem normalizedPerm_one_right (k : ℝ) : normalizedPerm k 1 = k := by
  simp [normalizedPerm]

/-- Normalized permeability is strictly positive for $k > 0$ and $\theta \ne 0$. -/
theorem normalizedPerm_pos {k θ : ℝ} (hk : 0 < k) (hθ : θ ≠ 0) : 0 < normalizedPerm k θ := by
  exact div_pos hk (sq_pos_of_ne_zero hθ)

/-- Channel-height Darcy number $\mathrm{Da}_H = \tilde{k} / H^2$. -/
def darcyNumberH (k_tilde H : ℝ) : ℝ := k_tilde / H ^ 2

theorem darcyNumberH_def (k_tilde H : ℝ) : darcyNumberH k_tilde H = k_tilde / H ^ 2 := by rfl
@[simp, grind =] theorem darcyNumberH_zero_left (H : ℝ) : darcyNumberH 0 H = 0 := by
  simp [darcyNumberH]
@[simp, grind =] theorem darcyNumberH_zero_right (k_tilde : ℝ) : darcyNumberH k_tilde 0 = 0 := by
  simp [darcyNumberH]
@[simp, grind =] theorem darcyNumberH_one_right (k_tilde : ℝ) :
    darcyNumberH k_tilde 1 = k_tilde := by simp [darcyNumberH]

/-- Channel-height Darcy number is strictly positive for $\tilde{k} > 0$ and $H \ne 0$. -/
theorem darcyNumberH_pos {k_tilde H : ℝ} (hk : 0 < k_tilde) (hH : H ≠ 0) :
    0 < darcyNumberH k_tilde H := by
  exact div_pos hk (sq_pos_of_ne_zero hH)

/-- Clear-fluid gap Reynolds number $\mathrm{Re} = \rho v_{\mathrm{bottom}} \delta / \mu$. -/
def reynoldsDelta (ρ v_bot δ μ : ℝ) : ℝ := ρ * v_bot * δ / μ

theorem reynoldsDelta_def (ρ v_bot δ μ : ℝ) :
    reynoldsDelta ρ v_bot δ μ = ρ * v_bot * δ / μ := by rfl
@[simp, grind =] theorem reynoldsDelta_zero_vel (ρ δ μ : ℝ) : reynoldsDelta ρ 0 δ μ = 0 := by
  simp [reynoldsDelta]
@[simp, grind =] theorem reynoldsDelta_zero_gap (ρ v_bot μ : ℝ) :
    reynoldsDelta ρ v_bot 0 μ = 0 := by simp [reynoldsDelta]
@[simp, grind =] theorem reynoldsDelta_zero_visc (ρ v_bot δ : ℝ) :
    reynoldsDelta ρ v_bot δ 0 = 0 := by simp [reynoldsDelta]

/-- Channel-height Reynolds number $\mathrm{Re}_H = \rho v_{\mathrm{bottom}} H / \mu$. -/
def reynoldsH (ρ v_bot H μ : ℝ) : ℝ := ρ * v_bot * H / μ

theorem reynoldsH_def (ρ v_bot H μ : ℝ) : reynoldsH ρ v_bot H μ = ρ * v_bot * H / μ := by rfl
@[simp, grind =] theorem reynoldsH_zero_vel (ρ H μ : ℝ) : reynoldsH ρ 0 H μ = 0 := by
  simp [reynoldsH]
@[simp, grind =] theorem reynoldsH_zero_height (ρ v_bot μ : ℝ) : reynoldsH ρ v_bot 0 μ = 0 := by
  simp [reynoldsH]
@[simp, grind =] theorem reynoldsH_zero_visc (ρ v_bot H : ℝ) : reynoldsH ρ v_bot H 0 = 0 := by
  simp [reynoldsH]

/-- Exact conversion $\mathrm{Re}_H = \mathrm{Re} \cdot (H / \delta)$ for $\delta \ne 0$. -/
theorem reynoldsH_eq_reynoldsDelta_mul (ρ v_bot δ H μ : ℝ) (hδ : δ ≠ 0) :
    reynoldsH ρ v_bot H μ = reynoldsDelta ρ v_bot δ μ * (H / δ) := by
  rw [reynoldsH, reynoldsDelta]; field_simp

/-- Square-root effective-to-fluid viscosity ratio $\gamma_e = (\mu_e / \mu)^{1/2}$. -/
def viscosityRatioSqrt (μ_e μ : ℝ) : ℝ := Real.sqrt (μ_e / μ)

theorem viscosityRatioSqrt_def (μ_e μ : ℝ) :
    viscosityRatioSqrt μ_e μ = Real.sqrt (μ_e / μ) := by rfl
@[simp, grind =] theorem viscosityRatioSqrt_zero_left (μ : ℝ) : viscosityRatioSqrt 0 μ = 0 := by
  simp [viscosityRatioSqrt]
@[simp, grind =] theorem viscosityRatioSqrt_self {μ : ℝ} (hμ : 0 < μ) :
    viscosityRatioSqrt μ μ = 1 := by
  rw [viscosityRatioSqrt, div_self hμ.ne', Real.sqrt_one]

/-- Squared viscosity ratio parameter recovers $\mu_e / \mu$ for $\mu_e \ge 0$ and $\mu \ge 0$. -/
theorem viscosityRatioSqrt_sq {μ_e μ : ℝ} (hμe : 0 ≤ μ_e) (hμ : 0 ≤ μ) :
    viscosityRatioSqrt μ_e μ ^ 2 = μ_e / μ := by
  exact Real.sq_sqrt (div_nonneg hμe hμ)

/-- Viscosity ratio parameter $\gamma_e$ is strictly positive for $\mu_e > 0$ and $\mu > 0$. -/
theorem viscosityRatioSqrt_pos {μ_e μ : ℝ} (hμe : 0 < μ_e) (hμ : 0 < μ) :
    0 < viscosityRatioSqrt μ_e μ := by
  exact Real.sqrt_pos.mpr (div_pos hμe hμ)

/-- When $\mu_e = 4 \mu$ with $\mu > 0$, the viscosity ratio parameter equals $\gamma_e = 2$. -/
theorem viscosityRatioSqrt_four_mul {μ : ℝ} (hμ : 0 < μ) :
    viscosityRatioSqrt (4 * μ) μ = 2 := by
  rw [viscosityRatioSqrt, mul_div_cancel_right₀ 4 hμ.ne',
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]

/-- Dimensionless Forchheimer drag parameter $F = B \sqrt{\theta} / \sqrt{A}$. -/
def forchheimerParamF (A B θ : ℝ) : ℝ := B * Real.sqrt θ / Real.sqrt A

theorem forchheimerParamF_def (A B θ : ℝ) :
    forchheimerParamF A B θ = B * Real.sqrt θ / Real.sqrt A := by rfl
@[simp, grind =] theorem forchheimerParamF_zero_B (A θ : ℝ) : forchheimerParamF A 0 θ = 0 := by
  simp [forchheimerParamF]
@[simp, grind =] theorem forchheimerParamF_zero_theta (A B : ℝ) :
    forchheimerParamF A B 0 = 0 := by simp [forchheimerParamF]

/-- Nondimensional quadratic porous drag coefficient
$A' = \mathrm{Re}_H F / \sqrt{\mathrm{Da}_H}$. -/
def couetteParamA (Re_H F Da_H : ℝ) : ℝ := Re_H * F / Real.sqrt Da_H

theorem couetteParamA_def (Re_H F Da_H : ℝ) :
    couetteParamA Re_H F Da_H = Re_H * F / Real.sqrt Da_H := by rfl
@[simp, grind =] theorem couetteParamA_zero_left (F Da_H : ℝ) : couetteParamA 0 F Da_H = 0 := by
  simp [couetteParamA]
@[simp, grind =] theorem couetteParamA_zero_mid (Re_H Da_H : ℝ) :
    couetteParamA Re_H 0 Da_H = 0 := by simp [couetteParamA]

/-- Nondimensional linear porous drag coefficient $B' = 1 / \mathrm{Da}_H$. -/
def couetteParamB (Da_H : ℝ) : ℝ := 1 / Da_H

theorem couetteParamB_def (Da_H : ℝ) : couetteParamB Da_H = 1 / Da_H := by rfl
@[simp, grind =] theorem couetteParamB_zero : couetteParamB 0 = 0 := by simp [couetteParamB]
@[simp, grind =] theorem couetteParamB_one : couetteParamB 1 = 1 := by simp [couetteParamB]

/-- Linear porous drag coefficient $B'$ is strictly positive when $\mathrm{Da}_H > 0$. -/
theorem couetteParamB_pos {Da_H : ℝ} (hDa : 0 < Da_H) : 0 < couetteParamB Da_H := by
  exact one_div_pos.mpr hDa

/-- Kuznetsov integration constant
$D' = \frac{1 + (1 + \frac{2}{3}(A'/B')\tilde{v}_{i,x})^{1/2}}
{1 - (1 + \frac{2}{3}(A'/B')\tilde{v}_{i,x})^{1/2}}$. -/
def couetteParamD (A' B' v_i : ℝ) : ℝ :=
  (1 + Real.sqrt (1 + (2 / 3) * (A' / B') * v_i)) /
    (1 - Real.sqrt (1 + (2 / 3) * (A' / B') * v_i))

theorem couetteParamD_def (A' B' v_i : ℝ) :
    couetteParamD A' B' v_i =
      (1 + Real.sqrt (1 + (2 / 3) * (A' / B') * v_i)) /
        (1 - Real.sqrt (1 + (2 / 3) * (A' / B') * v_i)) := by rfl

private lemma deriv_scale_vel (v_bot H : ℝ) (v_tilde : ℝ → ℝ) (y : ℝ) :
    deriv (fun z : ℝ ↦ v_bot * v_tilde (z / H)) y = (v_bot / H) * deriv v_tilde (y / H) := by
  have hfun : (fun z : ℝ ↦ v_bot * v_tilde (z / H)) = fun z : ℝ ↦ v_bot * v_tilde (H⁻¹ * z) := by
    ext z; rw [div_eq_inv_mul]
  rw [hfun, deriv_const_mul_field, deriv_comp_mul_left H⁻¹ v_tilde y, smul_eq_mul]
  simp only [← div_eq_inv_mul]
  ring

private lemma iteratedDeriv_two_scale_vel (v_bot H : ℝ) (v_tilde : ℝ → ℝ) (y : ℝ) :
    deriv^[2] (fun z : ℝ ↦ v_bot * v_tilde (z / H)) y =
      (v_bot / H ^ 2) * deriv^[2] v_tilde (y / H) := by
  change deriv (deriv (fun z : ℝ ↦ v_bot * v_tilde (z / H))) y =
    (v_bot / H ^ 2) * deriv (deriv v_tilde) (y / H)
  have h1 : deriv (fun z : ℝ ↦ v_bot * v_tilde (z / H)) =
      fun z : ℝ ↦ (v_bot / H) * deriv v_tilde (z / H) :=
    funext (deriv_scale_vel v_bot H v_tilde)
  rw [h1, deriv_scale_vel (v_bot / H) H (deriv v_tilde) y]
  ring

/-- Dimensional-to-nondimensional scaling equivalence for the clear-fluid Couette governing
equation $\mu \partial_y^2 v_{ff,x} = 0$ under
$v_{ff,x}(y) = v_{\mathrm{bottom}} \tilde{v}(y/H)$. -/
theorem freeFluidGoverningEq_iff_nondimensional
    {H v_bot μ y : ℝ} {v_tilde : ℝ → ℝ} (hH : 0 < H) (hv : 0 < v_bot) (hμ : 0 < μ) :
    μ * deriv^[2] (fun z : ℝ ↦ v_bot * v_tilde (z / H)) y = 0 ↔
      deriv^[2] v_tilde (y / H) = 0 := by
  rw [iteratedDeriv_two_scale_vel]
  have hfac : μ * (v_bot / H ^ 2) ≠ 0 := by positivity
  exact ⟨fun h ↦ (mul_eq_zero.mp (by linear_combination h)).resolve_left hfac,
    fun h ↦ by rw [h, mul_zero, mul_zero]⟩

/-- Exact dimensional-to-nondimensional scaling bridge for the steady Brinkman–Forchheimer
governing equation in the porous layer: for $v_{fp}(y) = v_{\mathrm{bottom}} \tilde{v}(y / H)$
with $\tilde{v}(y / H) \ge 0$, `linearDragCoeff θ μ ρ k`, and `nonlinearDragCoeff A B θ k`, the
dimensional balance
$\mu_e v_{fp}''(y) - \rho \theta (\widetilde{A} + \widetilde{B} |v_{fp}(y)|) v_{fp}(y) = 0$ is
equivalent to $\gamma_e^2 \tilde{v}''(y / H) = B' \tilde{v}(y / H) + A' \tilde{v}(y / H)^2$. -/
theorem porousGoverningEq_iff_nondimensional
    {H v_bot μ μ_e θ k A B ρ y : ℝ} {v_tilde : ℝ → ℝ}
    (hH : 0 < H) (hv : 0 < v_bot) (hμ : 0 < μ) (hμe : 0 ≤ μ_e)
    (hθ : 0 < θ) (hk : 0 < k) (hA : 0 < A) (hρ : 0 < ρ) (hv_nonneg : 0 ≤ v_tilde (y / H)) :
    let k_tilde := normalizedPerm k θ
    let Da_H := darcyNumberH k_tilde H
    let Re_H := reynoldsH ρ v_bot H μ
    let γ_e := viscosityRatioSqrt μ_e μ
    let F := forchheimerParamF A B θ
    let A' := couetteParamA Re_H F Da_H
    let B' := couetteParamB Da_H
    let A_tilde := linearDragCoeff θ μ ρ k
    let B_tilde := nonlinearDragCoeff A B θ k
    let v_fp : ℝ → ℝ := fun z ↦ v_bot * v_tilde (z / H)
    μ_e * deriv^[2] v_fp y - ρ * θ * (A_tilde + B_tilde * |v_fp y|) * v_fp y = 0 ↔
      γ_e ^ 2 * deriv^[2] v_tilde (y / H) =
        B' * v_tilde (y / H) + A' * v_tilde (y / H) ^ 2 := by
  intro k_tilde Da_H Re_H γ_e F A' B' A_tilde B_tilde v_fp
  have habs : |v_fp y| = v_bot * v_tilde (y / H) := abs_of_nonneg (mul_nonneg hv.le hv_nonneg)
  have hγ_sq : γ_e ^ 2 = μ_e / μ := viscosityRatioSqrt_sq hμe hμ.le
  have hDa : Da_H = k / (θ * H) ^ 2 := by
    dsimp [Da_H, k_tilde, darcyNumberH, normalizedPerm]; ring
  have hsqrtDa : Real.sqrt Da_H = Real.sqrt k / (θ * H) := by
    rw [hDa, Real.sqrt_div hk.le, Real.sqrt_sq (by positivity)]
  have hsqrtAk : Real.sqrt (A * k) = Real.sqrt A * Real.sqrt k := Real.sqrt_mul hA.le k
  have hsqrtk_ne : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
  have hsqrtA_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  have hB' : B' = θ ^ 2 * H ^ 2 / k := by dsimp [B', couetteParamB]; rw [hDa]; field_simp
  have hA' : A' = ρ * v_bot * H ^ 2 * θ * B * Real.sqrt θ / (μ * Real.sqrt A * Real.sqrt k) := by
    dsimp [A', couetteParamA, Re_H, reynoldsH, F, forchheimerParamF]; rw [hsqrtDa]; field_simp
  rw [iteratedDeriv_two_scale_vel, habs]
  have hscale_pos : 0 < μ * v_bot / H ^ 2 := by positivity
  have key :
      μ_e * ((v_bot / H ^ 2) * deriv^[2] v_tilde (y / H)) -
          ρ * θ * (A_tilde + B_tilde * (v_bot * v_tilde (y / H))) * (v_bot * v_tilde (y / H)) =
        (μ * v_bot / H ^ 2) *
          (γ_e ^ 2 * deriv^[2] v_tilde (y / H) -
            (B' * v_tilde (y / H) + A' * v_tilde (y / H) ^ 2)) := by
    rw [hγ_sq, hB', hA']; dsimp [A_tilde, B_tilde]
    rw [linearDragCoeff_apply, nonlinearDragCoeff_apply, hsqrtAk]; field_simp
  rw [key, mul_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hscale_pos.ne', fun h ↦ Or.inr h⟩

end ParametersAndScaling

/-! ### 2. Planar Couette Shear Field and Nodal Velocity Error Metrics -/

section PlanarShearAndErrors

/-- Two-dimensional unidirectional horizontal Couette shear field
$(x, y) \mapsto (v_x(y), 0)$ on `EuclideanSpace ℝ (Fin 2)`. -/
def couetteShearField (v_x : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![v_x (x 1), 0]

theorem couetteShearField_def (v_x : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    couetteShearField v_x x = WithLp.toLp 2 ![v_x (x 1), 0] := by rfl
@[simp, grind =] theorem couetteShearField_apply_zero (v_x : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : couetteShearField v_x x 0 = v_x (x 1) := by rfl
@[simp, grind =] theorem couetteShearField_apply_one (v_x : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : couetteShearField v_x x 1 = 0 := by rfl

/-- Directional partial derivative $\partial_x \varphi(x)$ along the horizontal basis vector in
`EuclideanSpace ℝ (Fin 2)`. -/
def partialDerivX2D (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  deriv (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0

theorem partialDerivX2D_def (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    partialDerivX2D φ x =
      deriv (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0 := by rfl

/-- Directional partial derivative $\partial_y \varphi(x)$ along the vertical basis vector in
`EuclideanSpace ℝ (Fin 2)`. -/
def partialDerivY2D (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  deriv (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 0

theorem partialDerivY2D_def (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    partialDerivY2D φ x =
      deriv (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 0 := by rfl

/-- Every horizontal slice of `couetteShearField v_x` is constant and genuinely differentiable
with horizontal derivative $0$. -/
theorem hasDerivAt_couetteShearField_x (v_x : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt
      (fun s : ℝ ↦ couetteShearField v_x (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0)
      0 0 := by
  have hconst :
      (fun s : ℝ ↦ couetteShearField v_x (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0) =
        fun _ : ℝ ↦ v_x (x 1) := by ext s; simp [couetteShearField]
  rw [hconst]
  exact hasDerivAt_const 0 (v_x (x 1))

/-- Fully developed Couette condition $\partial_x u_x = 0$ for any vertical profile `v_x`. -/
theorem partialDerivX2D_couetteShearField_zero (v_x : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    partialDerivX2D (fun z ↦ couetteShearField v_x z 0) x = 0 := by
  exact (hasDerivAt_couetteShearField_x v_x x).deriv

/-- Every vertical slice of the vertical component of `couetteShearField v_x` is identically zero
and genuinely differentiable with derivative $0$. -/
theorem hasDerivAt_couetteShearField_y_one (v_x : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt
      (fun s : ℝ ↦ couetteShearField v_x (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1)
      0 0 := by
  exact hasDerivAt_const 0 0

/-- Vanishing vertical derivative $\partial_y u_y = 0$ of the vertical velocity component. -/
theorem partialDerivY2D_couetteShearField_one (v_x : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    partialDerivY2D (fun z ↦ couetteShearField v_x z 1) x = 0 := by
  exact (hasDerivAt_couetteShearField_y_one v_x x).deriv

/-- Vertical shear rate $\partial_y u_x(x) = v_x'(x_1)$ of `couetteShearField v_x`. -/
theorem partialDerivY2D_couetteShearField_zero (v_x : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    partialDerivY2D (fun z ↦ couetteShearField v_x z 0) x = deriv v_x (x 1) := by
  rw [partialDerivY2D]
  have hslice :
      (fun s : ℝ ↦ couetteShearField v_x (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0) =
        fun s : ℝ ↦ v_x (x 1 + s) := by ext s; simp [couetteShearField]
  rw [hslice]
  simp only [deriv, fderiv_comp_add_left, add_zero]

/-- Exact Fréchet derivative of `couetteShearField v_x` at `x` whenever the vertical velocity
profile `v_x` is differentiable at `x 1`. -/
theorem hasFDerivAt_couetteShearField {v_x : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hv : DifferentiableAt ℝ v_x (x 1)) :
    HasFDerivAt (couetteShearField v_x)
      ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
        (WithLp.toLp 2 ![deriv v_x (x 1), 0])) x := by
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hv1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ v_x (y 1))
      (deriv v_x (x 1) • p₁) x :=
    hv.hasDerivAt.comp_hasFDerivAt x p₁.hasFDerivAt
  have hsmul := hv1.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      v_x (y 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = couetteShearField v_x := by
    ext y i
    fin_cases i <;> simp [couetteShearField]
  have hclm : (deriv v_x (x 1) • p₁).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      p₁.smulRight (WithLp.toLp 2 ![deriv v_x (x 1), 0]) := by
    ext w i
    fin_cases i <;> simp [p₁, mul_comm]
  rwa [hfun, hclm] at hsmul

/-- Fréchet differentiability of `couetteShearField v_x` at `x` whenever `v_x` is differentiable
at `x 1`. -/
theorem differentiableAt_couetteShearField {v_x : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hv : DifferentiableAt ℝ v_x (x 1)) :
    DifferentiableAt ℝ (couetteShearField v_x) x := by
  exact (hasFDerivAt_couetteShearField hv).differentiableAt

/-- Every planar Couette shear field `(x, y) ↦ (v_x(y), 0)` with `v_x` differentiable at `x 1` has
vanishing divergence `MeasureTheory.fderivDivergence (couetteShearField v_x) x = 0`. -/
theorem fderivDivergence_couetteShearField {v_x : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hv : DifferentiableAt ℝ v_x (x 1)) :
    MeasureTheory.fderivDivergence (couetteShearField v_x) x = 0 := by
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hf0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ couetteShearField v_x y 0)
      (deriv v_x (x 1) • p₁) x :=
    hv.hasDerivAt.comp_hasFDerivAt x p₁.hasFDerivAt
  have hf1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ couetteShearField v_x y 1)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
    hasFDerivAt_const (0 : ℝ) x
  rw [MeasureTheory.fderivDivergence_apply, Fin.sum_univ_two, hf0.fderiv, hf1.fderiv]
  simp [p₁]

/-- Under spatially uniform porosity `θ ≡ θ₀`, any planar Couette shear field with `v_x`
differentiable at `x 1` satisfies the porous continuity equation
`continuityResidual (fun _ ↦ θ₀) (couetteShearField v_x) x = 0`. -/
theorem continuityResidual_couetteShearField_const {v_x : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (θ₀ : ℝ) (hv : DifferentiableAt ℝ v_x (x 1)) :
    continuityResidual (fun _ ↦ θ₀) (couetteShearField v_x) x = 0 := by
  rw [continuityResidual_eq_add (differentiableAt_const θ₀)
    (differentiableAt_couetteShearField hv), fderivDivergence_couetteShearField hv,
    gradient_fun_const, mul_zero, inner_zero_right, add_zero]

/-- Nodal root-mean-square normalized velocity error
$e_v^{\mathrm{RMS}} = \sqrt{\frac{1}{N_n} \sum_{I \in s}
\left(\frac{v_I - v_a(\mathbf{x}_I)}{v_{\mathrm{bottom}}}\right)^2}$. -/
def couetteRmsError {ι : Type*} (s : Finset ι) (v_num : ι → ℝ)
    (v_a : EuclideanSpace ℝ (Fin 2) → ℝ) (x : ι → EuclideanSpace ℝ (Fin 2)) (v_bot : ℝ) : ℝ :=
  Real.sqrt ((1 / (s.card : ℝ)) * ∑ I ∈ s, ((v_num I - v_a (x I)) / v_bot) ^ 2)

theorem couetteRmsError_def {ι : Type*} (s : Finset ι) (v_num : ι → ℝ)
    (v_a : EuclideanSpace ℝ (Fin 2) → ℝ) (x : ι → EuclideanSpace ℝ (Fin 2)) (v_bot : ℝ) :
    couetteRmsError s v_num v_a x v_bot =
      Real.sqrt ((1 / (s.card : ℝ)) * ∑ I ∈ s, ((v_num I - v_a (x I)) / v_bot) ^ 2) := by rfl

/-- Nodal infinity normalized velocity error
$e_v^{\infty} = \max_{I \in s}
\left|\frac{v_I - v_a(\mathbf{x}_I)}{v_{\mathrm{bottom}}}\right|$. -/
def couetteInftyError {ι : Type*} (s : Finset ι) (v_num : ι → ℝ)
    (v_a : EuclideanSpace ℝ (Fin 2) → ℝ) (x : ι → EuclideanSpace ℝ (Fin 2)) (v_bot : ℝ) : ℝ :=
  s.fold max 0 (fun I ↦ |(v_num I - v_a (x I)) / v_bot|)

theorem couetteInftyError_def {ι : Type*} (s : Finset ι) (v_num : ι → ℝ)
    (v_a : EuclideanSpace ℝ (Fin 2) → ℝ) (x : ι → EuclideanSpace ℝ (Fin 2)) (v_bot : ℝ) :
    couetteInftyError s v_num v_a x v_bot =
      s.fold max 0 (fun I ↦ |(v_num I - v_a (x I)) / v_bot|) := by rfl

@[simp, grind =] theorem couetteRmsError_empty {ι : Type*} (v_num : ι → ℝ)
    (v_a : EuclideanSpace ℝ (Fin 2) → ℝ) (x : ι → EuclideanSpace ℝ (Fin 2)) (v_bot : ℝ) :
    couetteRmsError ∅ v_num v_a x v_bot = 0 := by simp [couetteRmsError]

@[simp, grind =] theorem couetteInftyError_empty {ι : Type*} (v_num : ι → ℝ)
    (v_a : EuclideanSpace ℝ (Fin 2) → ℝ) (x : ι → EuclideanSpace ℝ (Fin 2)) (v_bot : ℝ) :
    couetteInftyError ∅ v_num v_a x v_bot = 0 := by simp [couetteInftyError]

@[simp, grind =] theorem couetteRmsError_self {ι : Type*} (s : Finset ι)
    (v_a : EuclideanSpace ℝ (Fin 2) → ℝ) (x : ι → EuclideanSpace ℝ (Fin 2)) (v_bot : ℝ) :
    couetteRmsError s (fun I ↦ v_a (x I)) v_a x v_bot = 0 := by simp [couetteRmsError]

@[simp, grind =] theorem couetteInftyError_self {ι : Type*} (s : Finset ι)
    (v_a : EuclideanSpace ℝ (Fin 2) → ℝ) (x : ι → EuclideanSpace ℝ (Fin 2)) (v_bot : ℝ) :
    couetteInftyError s (fun I ↦ v_a (x I)) v_a x v_bot = 0 := by
  induction s using Finset.cons_induction with
  | empty => simp [couetteInftyError]
  | cons a t hnotmem ih =>
    rw [couetteInftyError, Finset.fold_cons hnotmem, ← couetteInftyError_def, ih]
    simp

/-- On any nonempty node set `s`, `couetteInftyError` agrees with `Finset.sup'`. -/
theorem couetteInftyError_eq_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (v_num : ι → ℝ)
    (v_a : EuclideanSpace ℝ (Fin 2) → ℝ) (x : ι → EuclideanSpace ℝ (Fin 2)) (v_bot : ℝ) :
    couetteInftyError s v_num v_a x v_bot =
      s.sup' hs (fun I ↦ |(v_num I - v_a (x I)) / v_bot|) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp [couetteInftyError, abs_nonneg]
  | cons a t hnotmem ht ih =>
    rw [couetteInftyError, Finset.fold_cons hnotmem, ← couetteInftyError_def, ih,
      Finset.sup'_cons ht]

/-- Nodal RMS error vanishes on a nonempty node set if and only if nodal values match the
analytical profile at every compute node (for $v_{\mathrm{bottom}} \ne 0$). -/
theorem couetteRmsError_eq_zero_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {v_num : ι → ℝ} {v_a : EuclideanSpace ℝ (Fin 2) → ℝ} {x : ι → EuclideanSpace ℝ (Fin 2)}
    {v_bot : ℝ} (hv : v_bot ≠ 0) :
    couetteRmsError s v_num v_a x v_bot = 0 ↔ ∀ I ∈ s, v_num I = v_a (x I) := by
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hsum_nonneg : 0 ≤ ∑ I ∈ s, ((v_num I - v_a (x I)) / v_bot) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [couetteRmsError, Real.sqrt_eq_zero (mul_nonneg (by positivity) hsum_nonneg),
    mul_eq_zero, one_div, inv_eq_zero, or_iff_right hcard.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine forall₂_congr fun I _ ↦ ?_
  rw [sq_eq_zero_iff, div_eq_zero_iff, or_iff_left hv, sub_eq_zero]

/-- Nodal infinity error vanishes on a nonempty node set if and only if nodal values match the
analytical profile at every compute node (for $v_{\mathrm{bottom}} \ne 0$). -/
theorem couetteInftyError_eq_zero_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {v_num : ι → ℝ} {v_a : EuclideanSpace ℝ (Fin 2) → ℝ} {x : ι → EuclideanSpace ℝ (Fin 2)}
    {v_bot : ℝ} (hv : v_bot ≠ 0) :
    couetteInftyError s v_num v_a x v_bot = 0 ↔ ∀ I ∈ s, v_num I = v_a (x I) := by
  rw [couetteInftyError_eq_sup' hs]
  refine ⟨fun h I hI ↦ ?_,
    fun h ↦ le_antisymm (Finset.sup'_le hs _ fun I hI ↦ by simp [h I hI]) ?_⟩
  · have hle : |(v_num I - v_a (x I)) / v_bot| ≤ 0 :=
      h ▸ Finset.le_sup' (fun J ↦ |(v_num J - v_a (x J)) / v_bot|) hI
    have heq : |(v_num I - v_a (x I)) / v_bot| = 0 := le_antisymm hle (abs_nonneg _)
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp (abs_eq_zero.mp heq)).resolve_right hv)
  · obtain ⟨I₀, hI₀⟩ := hs
    exact le_trans (by positivity) (Finset.le_sup' (fun J ↦ |(v_num J - v_a (x J)) / v_bot|) hI₀)

/-- Sharp upper bound $e_v^{\mathrm{RMS}} \le e_v^{\infty}$ on any nonempty node set. -/
theorem couetteRmsError_le_couetteInftyError {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (v_num : ι → ℝ) (v_a : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (v_bot : ℝ) :
    couetteRmsError s v_num v_a x v_bot ≤ couetteInftyError s v_num v_a x v_bot := by
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  rw [couetteRmsError, couetteInftyError_eq_sup' hs]
  set M := s.sup' hs (fun I ↦ |(v_num I - v_a (x I)) / v_bot|)
  obtain ⟨I₀, hI₀⟩ := hs
  have hM_nonneg : 0 ≤ M :=
    le_trans (abs_nonneg _) (Finset.le_sup' (fun I ↦ |(v_num I - v_a (x I)) / v_bot|) hI₀)
  have hsum : ∑ I ∈ s, ((v_num I - v_a (x I)) / v_bot) ^ 2 ≤ s.card * M ^ 2 := by
    calc ∑ I ∈ s, ((v_num I - v_a (x I)) / v_bot) ^ 2
        ≤ ∑ _I ∈ s, M ^ 2 := Finset.sum_le_sum fun I hI ↦ by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (Finset.le_sup' (fun J ↦ |(v_num J - v_a (x J)) / v_bot|) hI) 2
      _ = s.card * M ^ 2 := by simp
  have hcancel : (1 / (s.card : ℝ)) * (s.card * M ^ 2) = M ^ 2 := by field_simp
  calc Real.sqrt ((1 / (s.card : ℝ)) * ∑ I ∈ s, ((v_num I - v_a (x I)) / v_bot) ^ 2)
      ≤ Real.sqrt ((1 / (s.card : ℝ)) * (s.card * M ^ 2)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = M := by rw [hcancel, Real.sqrt_sq hM_nonneg]

end PlanarShearAndErrors

/-! ### 3. Unique Solvability and Comparative Statics of the Interface Velocity Equation -/

section InterfaceVelocity

/-- Residual of the transcendental interface velocity equation
$-\gamma_e \tilde{v}_{i,x} (\frac{2}{3} A' \tilde{v}_{i,x} + B')^{1/2}
+ (1 - \tilde{v}_{i,x})\frac{H}{\delta} - \beta' \sqrt{B'} \tilde{v}_{i,x} = 0$. -/
def couetteInterfaceResidual (H δ γ_e A' B' β' v_i : ℝ) : ℝ :=
  -γ_e * v_i * Real.sqrt ((2 / 3) * A' * v_i + B') + (1 - v_i) * (H / δ) -
    β' * Real.sqrt B' * v_i

theorem couetteInterfaceResidual_def (H δ γ_e A' B' β' v_i : ℝ) :
    couetteInterfaceResidual H δ γ_e A' B' β' v_i =
      -γ_e * v_i * Real.sqrt ((2 / 3) * A' * v_i + B') + (1 - v_i) * (H / δ) -
        β' * Real.sqrt B' * v_i := by rfl

@[simp, grind =] theorem couetteInterfaceResidual_zero (H δ γ_e A' B' β' : ℝ) :
    couetteInterfaceResidual H δ γ_e A' B' β' 0 = H / δ := by simp [couetteInterfaceResidual]

/-- Value of `couetteInterfaceResidual` at normalized velocity $\tilde{v}_{i,x} = 1$. -/
theorem couetteInterfaceResidual_one (H δ γ_e A' B' β' : ℝ) :
    couetteInterfaceResidual H δ γ_e A' B' β' 1 =
      -γ_e * Real.sqrt ((2 / 3) * A' + B') - β' * Real.sqrt B' := by
  rw [couetteInterfaceResidual]; ring_nf

/-- Continuity of `couetteInterfaceResidual` with respect to the interface velocity `v_i`. -/
theorem continuous_couetteInterfaceResidual (H δ γ_e A' B' β' : ℝ) :
    Continuous (couetteInterfaceResidual H δ γ_e A' B' β') := by
  unfold couetteInterfaceResidual; fun_prop

/-- `couetteInterfaceResidual` is strictly decreasing on $[0, \infty)$ for all physical parameter
regimes $H > 0$, $\delta > 0$, $\gamma_e > 0$, $A' \ge 0$, $B' > 0$, $\beta' \ge 0$. -/
theorem strictAntiOn_couetteInterfaceResidual
    {H δ γ_e A' B' β' : ℝ}
    (hH : 0 < H) (hδ : 0 < δ) (hγ : 0 < γ_e) (hA' : 0 ≤ A') (hB' : 0 < B') (hβ' : 0 ≤ β') :
    StrictAntiOn (couetteInterfaceResidual H δ γ_e A' B' β') (Set.Ici 0) := by
  intro u hu v hv huv
  rw [Set.mem_Ici] at hu hv
  rw [couetteInterfaceResidual, couetteInterfaceResidual]
  have hsqrt_le : Real.sqrt ((2 / 3) * A' * u + B') ≤ Real.sqrt ((2 / 3) * A' * v + B') :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hsqrt_pos : 0 < Real.sqrt ((2 / 3) * A' * v + B') := Real.sqrt_pos.mpr (by nlinarith)
  have hprod_lt :
      u * Real.sqrt ((2 / 3) * A' * u + B') < v * Real.sqrt ((2 / 3) * A' * v + B') :=
    calc u * Real.sqrt ((2 / 3) * A' * u + B')
        ≤ u * Real.sqrt ((2 / 3) * A' * v + B') := mul_le_mul_of_nonneg_left hsqrt_le hu
      _ < v * Real.sqrt ((2 / 3) * A' * v + B') := mul_lt_mul_of_pos_right huv hsqrt_pos
  have h1 : -γ_e * v * Real.sqrt ((2 / 3) * A' * v + B') <
      -γ_e * u * Real.sqrt ((2 / 3) * A' * u + B') := by nlinarith
  have h2 : (1 - v) * (H / δ) < (1 - u) * (H / δ) :=
    mul_lt_mul_of_pos_right (by linarith) (div_pos hH hδ)
  have h3 : β' * Real.sqrt B' * u ≤ β' * Real.sqrt B' * v :=
    mul_le_mul_of_nonneg_left huv.le (mul_nonneg hβ' (Real.sqrt_nonneg B'))
  linarith

/-- Unique solvability of the transcendental interface velocity equation on $[0, \infty)$:
there exists a unique nonnegative root $\tilde{v}_{i,x} \ge 0$. -/
theorem existsUnique_couetteInterfaceResidual_eq_zero
    {H δ γ_e A' B' β' : ℝ}
    (hH : 0 < H) (hδ : 0 < δ) (hγ : 0 < γ_e) (hA' : 0 ≤ A') (hB' : 0 < B') (hβ' : 0 ≤ β') :
    ∃! v_i : ℝ, 0 ≤ v_i ∧ couetteInterfaceResidual H δ γ_e A' B' β' v_i = 0 := by
  have hf0 : 0 < couetteInterfaceResidual H δ γ_e A' B' β' 0 := by
    rw [couetteInterfaceResidual_zero]; exact div_pos hH hδ
  have hf1 : couetteInterfaceResidual H δ γ_e A' B' β' 1 < 0 := by
    rw [couetteInterfaceResidual_one]
    have hsqrt1 : 0 < Real.sqrt ((2 / 3) * A' + B') := Real.sqrt_pos.mpr (by linarith)
    have hβterm : 0 ≤ β' * Real.sqrt B' := mul_nonneg hβ' (Real.sqrt_nonneg B')
    nlinarith
  obtain ⟨v_i, hv_Icc, hv_eq⟩ := intermediate_value_Icc' zero_le_one
    (continuous_couetteInterfaceResidual H δ γ_e A' B' β').continuousOn ⟨hf1.le, hf0.le⟩
  have hanti := strictAntiOn_couetteInterfaceResidual hH hδ hγ hA' hB' hβ'
  exact ⟨v_i, ⟨hv_Icc.1, hv_eq⟩,
    fun w ⟨hw_nonneg, hw_eq⟩ ↦ hanti.injOn hw_nonneg hv_Icc.1 (hw_eq.trans hv_eq.symm)⟩

/-- Unique dimensionless horizontal interface velocity $\tilde{v}_{i,x} \in (0, 1)$ solving
`couetteInterfaceResidual H δ γ_e A' B' β' v_i = 0`, defaulting to `0` outside the physical
parameter domain. -/
def couetteInterfaceVel (H δ γ_e A' B' β' : ℝ) : ℝ :=
  if h : 0 < H ∧ 0 < δ ∧ 0 < γ_e ∧ 0 ≤ A' ∧ 0 < B' ∧ 0 ≤ β' then
    (existsUnique_couetteInterfaceResidual_eq_zero h.1 h.2.1 h.2.2.1 h.2.2.2.1
      h.2.2.2.2.1 h.2.2.2.2.2).exists.choose
  else 0

theorem couetteInterfaceVel_def (H δ γ_e A' B' β' : ℝ) :
    couetteInterfaceVel H δ γ_e A' B' β' =
      if h : 0 < H ∧ 0 < δ ∧ 0 < γ_e ∧ 0 ≤ A' ∧ 0 < B' ∧ 0 ≤ β' then
        (existsUnique_couetteInterfaceResidual_eq_zero h.1 h.2.1 h.2.2.1 h.2.2.2.1
          h.2.2.2.2.1 h.2.2.2.2.2).exists.choose
      else 0 := by rfl

/-- Complete specification of `couetteInterfaceVel`: strict interior bounds
$0 < \tilde{v}_{i,x} < 1$ and exact satisfaction of the transcendental interface equation. -/
theorem couetteInterfaceVel_spec
    {H δ γ_e A' B' β' : ℝ}
    (hH : 0 < H) (hδ : 0 < δ) (hγ : 0 < γ_e) (hA' : 0 ≤ A') (hB' : 0 < B') (hβ' : 0 ≤ β') :
    0 < couetteInterfaceVel H δ γ_e A' B' β' ∧
      couetteInterfaceVel H δ γ_e A' B' β' < 1 ∧
      couetteInterfaceResidual H δ γ_e A' B' β' (couetteInterfaceVel H δ γ_e A' B' β') = 0 := by
  have hchoose :
      0 ≤ couetteInterfaceVel H δ γ_e A' B' β' ∧
        couetteInterfaceResidual H δ γ_e A' B' β' (couetteInterfaceVel H δ γ_e A' B' β') = 0 := by
    rw [couetteInterfaceVel,
      dite_eq_left_of_eq_true (eq_true ⟨hH, hδ, hγ, hA', hB', hβ'⟩)]
    exact (existsUnique_couetteInterfaceResidual_eq_zero hH hδ hγ hA' hB' hβ').exists.choose_spec
  have hanti := strictAntiOn_couetteInterfaceResidual hH hδ hγ hA' hB' hβ'
  have hpos : 0 < couetteInterfaceVel H δ γ_e A' B' β' := by
    rcases eq_or_lt_of_le hchoose.1 with hzero | hpos
    · exfalso
      have hf0 : 0 < couetteInterfaceResidual H δ γ_e A' B' β' 0 := by
        rw [couetteInterfaceResidual_zero]; exact div_pos hH hδ
      rw [hzero] at hf0; linarith [hchoose.2]
    · exact hpos
  have hlt1 : couetteInterfaceVel H δ γ_e A' B' β' < 1 := by
    by_contra! hge1
    have hf1 : couetteInterfaceResidual H δ γ_e A' B' β' 1 < 0 := by
      rw [couetteInterfaceResidual_one]
      have hsqrt1 : 0 < Real.sqrt ((2 / 3) * A' + B') := Real.sqrt_pos.mpr (by linarith)
      have hβterm : 0 ≤ β' * Real.sqrt B' := mul_nonneg hβ' (Real.sqrt_nonneg B')
      nlinarith
    rcases eq_or_lt_of_le hge1 with heq1 | hgt1
    · rw [heq1] at hf1; linarith [hchoose.2]
    · linarith [hanti (show (1 : ℝ) ∈ Set.Ici 0 by norm_num) hchoose.1 hgt1, hchoose.2]
  exact ⟨hpos, hlt1, hchoose.2⟩

/-- Uniqueness of `couetteInterfaceVel` among all nonnegative roots of
`couetteInterfaceResidual`. -/
theorem couetteInterfaceVel_unique
    {H δ γ_e A' B' β' v_i : ℝ}
    (hH : 0 < H) (hδ : 0 < δ) (hγ : 0 < γ_e) (hA' : 0 ≤ A') (hB' : 0 < B') (hβ' : 0 ≤ β')
    (hv_nonneg : 0 ≤ v_i) (hv_eq : couetteInterfaceResidual H δ γ_e A' B' β' v_i = 0) :
    v_i = couetteInterfaceVel H δ γ_e A' B' β' := by
  have hspec := couetteInterfaceVel_spec hH hδ hγ hA' hB' hβ'
  exact (strictAntiOn_couetteInterfaceResidual hH hδ hγ hA' hB' hβ').injOn
    hv_nonneg hspec.1.le (hv_eq.trans hspec.2.2.symm)

/-- Comparative statics with respect to the inverse Darcy parameter $B' = 1/\mathrm{Da}_H$:
increasing $B'$ ($0 < B_1 < B_2$, corresponding to smaller Darcy number) strictly decreases the
dimensionless interface velocity for every $\beta' \ge 0$. -/
theorem couetteInterfaceVel_strictAnti_B
    {H δ γ_e A' B₁ B₂ β' : ℝ}
    (hH : 0 < H) (hδ : 0 < δ) (hγ : 0 < γ_e) (hA' : 0 ≤ A') (hβ' : 0 ≤ β')
    (hB₁ : 0 < B₁) (hB₁₂ : B₁ < B₂) :
    couetteInterfaceVel H δ γ_e A' B₂ β' < couetteInterfaceVel H δ γ_e A' B₁ β' := by
  have hB₂ : 0 < B₂ := hB₁.trans hB₁₂
  set v₁ := couetteInterfaceVel H δ γ_e A' B₁ β'
  set v₂ := couetteInterfaceVel H δ γ_e A' B₂ β'
  obtain ⟨hv₁_pos, _, hv₁_eq⟩ := couetteInterfaceVel_spec hH hδ hγ hA' hB₁ hβ'
  obtain ⟨hv₂_pos, _, hv₂_eq⟩ := couetteInterfaceVel_spec hH hδ hγ hA' hB₂ hβ'
  change couetteInterfaceResidual H δ γ_e A' B₁ β' v₁ = 0 at hv₁_eq
  change couetteInterfaceResidual H δ γ_e A' B₂ β' v₂ = 0 at hv₂_eq
  have hsqrt_lt :
      Real.sqrt ((2 / 3) * A' * v₂ + B₁) < Real.sqrt ((2 / 3) * A' * v₂ + B₂) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hsqrtB_le : β' * Real.sqrt B₁ * v₂ ≤ β' * Real.sqrt B₂ * v₂ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB₁₂.le) hβ') hv₂_pos.le
  have hres_pos : 0 < couetteInterfaceResidual H δ γ_e A' B₁ β' v₂ := by
    have hmul_lt :
        γ_e * v₂ * Real.sqrt ((2 / 3) * A' * v₂ + B₁) <
          γ_e * v₂ * Real.sqrt ((2 / 3) * A' * v₂ + B₂) :=
      mul_lt_mul_of_pos_left hsqrt_lt (mul_pos hγ hv₂_pos)
    rw [couetteInterfaceResidual] at hv₂_eq ⊢
    linarith
  have hanti := strictAntiOn_couetteInterfaceResidual hH hδ hγ hA' hB₁ hβ'
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at hv₁_eq; linarith
  · linarith [hanti hv₁_pos.le hv₂_pos.le hlt]

/-- Comparative statics at stress equilibrium ($\beta' = 0$): for $0 < B_1 < B_2$ (larger versus
smaller Darcy number $\mathrm{Da}_H = 1/B'$), the dimensionless interface velocity satisfies
`couetteInterfaceVel H δ γ_e A' B₂ 0 < couetteInterfaceVel H δ γ_e A' B₁ 0`. -/
theorem couetteInterfaceVel_strictAnti_B_zero
    {H δ γ_e A' B₁ B₂ : ℝ}
    (hH : 0 < H) (hδ : 0 < δ) (hγ : 0 < γ_e) (hA' : 0 ≤ A') (hB₁ : 0 < B₁) (hB₁₂ : B₁ < B₂) :
    couetteInterfaceVel H δ γ_e A' B₂ 0 < couetteInterfaceVel H δ γ_e A' B₁ 0 := by
  exact couetteInterfaceVel_strictAnti_B hH hδ hγ hA' le_rfl hB₁ hB₁₂

end InterfaceVelocity

/-! ### 4. Tangential Stress Jump Discrepancy and Benchmark Refutation -/

section StressJumpDiscrepancy

/-- Second-derivative tangential stress jump expression at $y = 0$:
$\mu_e v_{fp}''(0) - \mu v_{ff}''(0) = \beta' (\mu / \sqrt{\tilde{k}}) v_{i,x}$. -/
def printedCouetteStressJumpBC
    (μ_e μ β' k_tilde v_ix : ℝ) (v_fp v_ff : ℝ → ℝ) : Prop :=
  μ_e * deriv^[2] v_fp 0 - μ * deriv^[2] v_ff 0 = β' * (μ / Real.sqrt k_tilde) * v_ix

theorem printedCouetteStressJumpBC_def (μ_e μ β' k_tilde v_ix : ℝ) (v_fp v_ff : ℝ → ℝ) :
    printedCouetteStressJumpBC μ_e μ β' k_tilde v_ix v_fp v_ff ↔
      μ_e * deriv^[2] v_fp 0 - μ * deriv^[2] v_ff 0 = β' * (μ / Real.sqrt k_tilde) * v_ix := by
  rfl

@[simp, grind =] theorem printedCouetteStressJumpBC_iff
    (μ_e μ β' k_tilde v_ix : ℝ) (v_fp v_ff : ℝ → ℝ) :
    printedCouetteStressJumpBC μ_e μ β' k_tilde v_ix v_fp v_ff ↔
      μ_e * deriv^[2] v_fp 0 - μ * deriv^[2] v_ff 0 = β' * (μ / Real.sqrt k_tilde) * v_ix := by
  rfl

/-- Repaired Ochoa-Tapia–Whitaker tangential stress jump condition at $y = 0$ with first-order
vertical shear-rate derivatives:
$\mu_e v_{fp}'(0) - \mu v_{ff}'(0) = \beta' (\mu / \sqrt{\tilde{k}}) v_{i,x}$. -/
def repairedCouetteStressJumpBC
    (μ_e μ β' k_tilde v_ix : ℝ) (v_fp v_ff : ℝ → ℝ) : Prop :=
  μ_e * deriv v_fp 0 - μ * deriv v_ff 0 = β' * (μ / Real.sqrt k_tilde) * v_ix

theorem repairedCouetteStressJumpBC_def (μ_e μ β' k_tilde v_ix : ℝ) (v_fp v_ff : ℝ → ℝ) :
    repairedCouetteStressJumpBC μ_e μ β' k_tilde v_ix v_fp v_ff ↔
      μ_e * deriv v_fp 0 - μ * deriv v_ff 0 = β' * (μ / Real.sqrt k_tilde) * v_ix := by rfl

@[simp, grind =] theorem repairedCouetteStressJumpBC_iff
    (μ_e μ β' k_tilde v_ix : ℝ) (v_fp v_ff : ℝ → ℝ) :
    repairedCouetteStressJumpBC μ_e μ β' k_tilde v_ix v_fp v_ff ↔
      μ_e * deriv v_fp 0 - μ * deriv v_ff 0 = β' * (μ / Real.sqrt k_tilde) * v_ix := by rfl

/-- General incompatibility at $\beta' = 0$: whenever $\rho > 0$, $\theta > 0$, $\tilde{A} > 0$,
and $\tilde{B} \ge 0$, no velocity pair `(v_ff, v_fp)` satisfying the governing ODEs at $y = 0$
with $v_{fp}(0) = v_{i,x} \ne 0$ can satisfy `printedCouetteStressJumpBC`. -/
theorem not_printedCouetteStressJumpBC_of_governingEqs
    {μ_e μ ρ θ A_tilde B_tilde k_tilde v_ix : ℝ} {v_fp v_ff : ℝ → ℝ}
    (hρ : 0 < ρ) (hθ : 0 < θ) (hAt : 0 < A_tilde) (hBt : 0 ≤ B_tilde) (hv_ne : v_ix ≠ 0)
    (hff : μ * deriv^[2] v_ff 0 = 0)
    (hfp : μ_e * deriv^[2] v_fp 0 - ρ * θ * (A_tilde + B_tilde * |v_fp 0|) * v_fp 0 = 0)
    (hic : v_fp 0 = v_ix) :
    ¬ printedCouetteStressJumpBC μ_e μ 0 k_tilde v_ix v_fp v_ff := by
  intro hbc
  rw [printedCouetteStressJumpBC_iff, zero_mul, zero_mul] at hbc
  have hfp2 : μ_e * deriv^[2] v_fp 0 = 0 := by linarith
  rw [hfp2, hic, zero_sub, neg_eq_zero] at hfp
  have hdrag_pos : 0 < ρ * θ * (A_tilde + B_tilde * |v_ix|) := by
    have : 0 ≤ B_tilde * |v_ix| := mul_nonneg hBt (abs_nonneg v_ix)
    positivity
  exact hv_ne ((mul_eq_zero.mp hfp).resolve_left hdrag_pos.ne')

/-- Benchmark counterexample on the composite channel parameters $H = 10^{-3}$,
$\delta = 10^{-4}$, $L = 9 \times 10^{-4}$, $\rho = 1000$, $\mu = \mu_e = 10^{-3}$,
$\theta = 1/2$, $k = 2.5 \times 10^{-9}$, $A = 150$, $B = 7/4$, $v_{\mathrm{bottom}} = 10^{-2}$,
$\beta' = 0$: all geometric and dimensionless standing assumptions hold ($\delta > 0$, $L > 0$,
$\delta + L = H$, $\mathrm{Da}_H = 1/100 < 1$, $\mathrm{Re} = 1$, $v_{i,x} > 0$), and no velocity
pair `(v_ff, v_fp)` satisfying the clear-fluid and Brinkman–Forchheimer ODEs at $y = 0$ with
$v_{fp}(0) = v_{i,x} \ne 0$ (in particular $v_{i,x} = v_{\mathrm{bottom}} \tilde{v}_{i,x} > 0$)
satisfies `printedCouetteStressJumpBC`. -/
theorem section32Case1_not_printedCouetteStressJumpBC :
    let H : ℝ := 1 / 1000; let δ : ℝ := 1 / 10000; let L : ℝ := 9 / 10000
    let ρ : ℝ := 1000; let μ : ℝ := 1 / 1000; let μ_e : ℝ := 1 / 1000
    let θ : ℝ := 1 / 2; let k : ℝ := 25 / 10 ^ 10
    let A : ℝ := 150; let B : ℝ := 7 / 4; let v_bot : ℝ := 1 / 100
    let k_tilde := normalizedPerm k θ; let Da_H := darcyNumberH k_tilde H
    let Re := reynoldsDelta ρ v_bot δ μ; let Re_H := reynoldsH ρ v_bot H μ
    let γ_e := viscosityRatioSqrt μ_e μ; let F := forchheimerParamF A B θ
    let A' := couetteParamA Re_H F Da_H; let B' := couetteParamB Da_H
    let A_tilde := linearDragCoeff θ μ ρ k; let B_tilde := nonlinearDragCoeff A B θ k
    let v_ix_bench := v_bot * couetteInterfaceVel H δ γ_e A' B' 0
    0 < δ ∧ 0 < L ∧ δ + L = H ∧
      Da_H = 1 / 100 ∧ Da_H < 1 ∧ Re = 1 ∧ 0 < v_ix_bench ∧
      (∀ (v_ff v_fp : ℝ → ℝ) (v_ix : ℝ),
        μ * deriv^[2] v_ff 0 = 0 →
        μ_e * deriv^[2] v_fp 0 - ρ * θ * (A_tilde + B_tilde * |v_fp 0|) * v_fp 0 = 0 →
        v_fp 0 = v_ix → v_ix ≠ 0 →
        ¬ printedCouetteStressJumpBC μ_e μ 0 k_tilde v_ix v_fp v_ff) ∧
      (∀ v_ff v_fp : ℝ → ℝ,
        μ * deriv^[2] v_ff 0 = 0 →
        μ_e * deriv^[2] v_fp 0 - ρ * θ * (A_tilde + B_tilde * |v_fp 0|) * v_fp 0 = 0 →
        v_fp 0 = v_ix_bench →
        ¬ printedCouetteStressJumpBC μ_e μ 0 k_tilde v_ix_bench v_fp v_ff) := by
  intro H δ L ρ μ μ_e θ k A B v_bot k_tilde Da_H Re Re_H γ_e F A' B' A_tilde B_tilde v_ix_bench
  have hDa : Da_H = 1 / 100 := by
    dsimp [Da_H, k_tilde, H, θ, k, darcyNumberH, normalizedPerm]; norm_num
  have hRe : Re = 1 := by dsimp [Re, ρ, v_bot, δ, μ, reynoldsDelta]; norm_num
  have hγ : 0 < γ_e := viscosityRatioSqrt_pos (by positivity) (by positivity)
  have hA'_nonneg : 0 ≤ A' := by
    dsimp [A', Re_H, F, couetteParamA, reynoldsH, forchheimerParamF, ρ, v_bot, H, μ, A, B, θ]
    positivity
  have hB'_pos : 0 < B' := by dsimp [B', couetteParamB]; rw [hDa]; norm_num
  have hv_pos : 0 < v_ix_bench :=
    mul_pos (by positivity)
      (couetteInterfaceVel_spec (by positivity) (by positivity) hγ hA'_nonneg hB'_pos le_rfl).1
  have hgen :
      ∀ (v_ff v_fp : ℝ → ℝ) (v_ix : ℝ),
        μ * deriv^[2] v_ff 0 = 0 →
        μ_e * deriv^[2] v_fp 0 - ρ * θ * (A_tilde + B_tilde * |v_fp 0|) * v_fp 0 = 0 →
        v_fp 0 = v_ix → v_ix ≠ 0 →
        ¬ printedCouetteStressJumpBC μ_e μ 0 k_tilde v_ix v_fp v_ff :=
    fun _ _ _ hff hfp hic hv_ne ↦ not_printedCouetteStressJumpBC_of_governingEqs
      (by positivity) (by positivity)
      (by dsimp [A_tilde, θ, μ, ρ, k]; rw [linearDragCoeff_apply]; positivity)
      (by dsimp [B_tilde, B, θ, A, k]; rw [nonlinearDragCoeff_apply]; positivity)
      hv_ne hff hfp hic
  exact ⟨by norm_num, by norm_num, by norm_num, hDa, by linarith, hRe, hv_pos, hgen,
    fun v_ff v_fp hff hfp hic ↦ hgen v_ff v_fp v_ix_bench hff hfp hic hv_pos.ne'⟩

end StressJumpDiscrepancy

/-! ### 5. Kuznetsov Analytical Solution and Prefactor Inversion Discrepancy -/

section KuznetsovSolution

/-- Dimensionless horizontal velocity profile in the clear-fluid region
$-\delta/H \le \tilde{y} \le 0$:
$\tilde{v}_{ff,x}(\tilde{y}) = \tilde{v}_{i,x} - (1 - \tilde{v}_{i,x})(H / \delta)\tilde{y}$. -/
def couetteFreeVel (H δ v_i y_tilde : ℝ) : ℝ :=
  v_i - (1 - v_i) * (H / δ) * y_tilde

theorem couetteFreeVel_def (H δ v_i y_tilde : ℝ) :
    couetteFreeVel H δ v_i y_tilde = v_i - (1 - v_i) * (H / δ) * y_tilde := by rfl

@[simp, grind =] theorem couetteFreeVel_zero (H δ v_i : ℝ) : couetteFreeVel H δ v_i 0 = v_i := by
  simp [couetteFreeVel]

/-- Bottom-plate boundary condition $\tilde{v}_{ff,x}(-\delta/H) = 1$ for $H \ne 0$,
$\delta \ne 0$. -/
theorem couetteFreeVel_neg_div {H δ : ℝ} (hH : H ≠ 0) (hδ : δ ≠ 0) (v_i : ℝ) :
    couetteFreeVel H δ v_i (-δ / H) = 1 := by
  rw [couetteFreeVel]; field_simp; ring

/-- Exact derivative of the clear-fluid Couette profile `couetteFreeVel`. -/
theorem hasDerivAt_couetteFreeVel (H δ v_i y_tilde : ℝ) :
    HasDerivAt (couetteFreeVel H δ v_i) (-(1 - v_i) * (H / δ)) y_tilde := by
  unfold couetteFreeVel
  exact ((hasDerivAt_const y_tilde v_i).sub
    ((hasDerivAt_id y_tilde).const_mul ((1 - v_i) * (H / δ)))).congr_deriv (by ring)

@[simp, grind =] theorem deriv_couetteFreeVel (H δ v_i y_tilde : ℝ) :
    deriv (couetteFreeVel H δ v_i) y_tilde = -(1 - v_i) * (H / δ) := by
  exact (hasDerivAt_couetteFreeVel H δ v_i y_tilde).deriv

/-- Second derivative of `couetteFreeVel` vanishes identically everywhere. -/
@[simp, grind =] theorem iteratedDeriv_two_couetteFreeVel (H δ v_i y_tilde : ℝ) :
    deriv^[2] (couetteFreeVel H δ v_i) y_tilde = 0 := by
  change deriv (deriv (couetteFreeVel H δ v_i)) y_tilde = 0
  rw [show deriv (couetteFreeVel H δ v_i) = fun _ : ℝ ↦ -(1 - v_i) * (H / δ) from
    funext (deriv_couetteFreeVel H δ v_i), deriv_const]

/-- Dimensionless porous-layer velocity expression with inverted prefactor $\frac{3}{2}(A'/B')$:
$\frac{3}{2}\frac{A'}{B'}\left\{\left[\frac{D' \exp((\sqrt{B'}/\gamma_e)\tilde{y}) - 1}
{D' \exp((\sqrt{B'}/\gamma_e)\tilde{y}) + 1}\right]^2 - 1\right\}$. -/
def paperCouettePorousVel (γ_e A' B' v_i y_tilde : ℝ) : ℝ :=
  (3 / 2) * (A' / B') *
    (((couetteParamD A' B' v_i * Real.exp ((Real.sqrt B' / γ_e) * y_tilde) - 1) /
      (couetteParamD A' B' v_i * Real.exp ((Real.sqrt B' / γ_e) * y_tilde) + 1)) ^ 2 - 1)

theorem paperCouettePorousVel_def (γ_e A' B' v_i y_tilde : ℝ) :
    paperCouettePorousVel γ_e A' B' v_i y_tilde =
      (3 / 2) * (A' / B') *
        (((couetteParamD A' B' v_i * Real.exp ((Real.sqrt B' / γ_e) * y_tilde) - 1) /
          (couetteParamD A' B' v_i *
            Real.exp ((Real.sqrt B' / γ_e) * y_tilde) + 1)) ^ 2 - 1) := by
  rfl

/-- Repaired Kuznetsov dimensionless porous-layer velocity profile with prefactor
$\frac{3}{2}(B'/A')$:
$\frac{3}{2}\frac{B'}{A'}\left\{\left[\frac{D' \exp((\sqrt{B'}/\gamma_e)\tilde{y}) - 1}
{D' \exp((\sqrt{B'}/\gamma_e)\tilde{y}) + 1}\right]^2 - 1\right\}$. -/
def repairedCouettePorousVel (γ_e A' B' v_i y_tilde : ℝ) : ℝ :=
  (3 / 2) * (B' / A') *
    (((couetteParamD A' B' v_i * Real.exp ((Real.sqrt B' / γ_e) * y_tilde) - 1) /
      (couetteParamD A' B' v_i * Real.exp ((Real.sqrt B' / γ_e) * y_tilde) + 1)) ^ 2 - 1)

theorem repairedCouettePorousVel_def (γ_e A' B' v_i y_tilde : ℝ) :
    repairedCouettePorousVel γ_e A' B' v_i y_tilde =
      (3 / 2) * (B' / A') *
        (((couetteParamD A' B' v_i * Real.exp ((Real.sqrt B' / γ_e) * y_tilde) - 1) /
          (couetteParamD A' B' v_i *
            Real.exp ((Real.sqrt B' / γ_e) * y_tilde) + 1)) ^ 2 - 1) := by
  rfl

/-- Exact pointwise scaling relation between the printed and repaired porous velocity profiles:
`paperCouettePorousVel` equals `(A' / B') ^ 2 * repairedCouettePorousVel` whenever $A' \ne 0$ and
$B' \ne 0$. -/
theorem paperCouettePorousVel_eq_mul_repaired
    {A' B' : ℝ} (hA' : A' ≠ 0) (hB' : B' ≠ 0) (γ_e v_i y_tilde : ℝ) :
    paperCouettePorousVel γ_e A' B' v_i y_tilde =
      (A' / B') ^ 2 * repairedCouettePorousVel γ_e A' B' v_i y_tilde := by
  rw [paperCouettePorousVel, repairedCouettePorousVel]; field_simp

/-- For $A' > 0$, $B' > 0$, and $v_i > 0$, Kuznetsov's integration constant satisfies
$D' < -1$. -/
theorem couetteParamD_lt_neg_one
    {A' B' v_i : ℝ} (hA' : 0 < A') (hB' : 0 < B') (hv : 0 < v_i) :
    couetteParamD A' B' v_i < -1 := by
  rw [couetteParamD]
  set S := Real.sqrt (1 + (2 / 3) * (A' / B') * v_i)
  have hS_gt1 : 1 < S := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith [mul_pos (div_pos hA' hB') hv])
  rw [div_lt_iff_of_neg (sub_neg.mpr hS_gt1)]; linarith

/-- Pole-freeness of Kuznetsov's porous velocity profile on $[0, \infty)$: for $\gamma_e > 0$,
$A' > 0$, $B' > 0$, $v_i > 0$, and $\tilde{y} \ge 0$, the denominator
$D' \exp((\sqrt{B'}/\gamma_e)\tilde{y}) + 1$ is strictly negative. -/
theorem couetteParamD_mul_exp_add_one_neg
    {γ_e A' B' v_i y_tilde : ℝ}
    (hγ : 0 < γ_e) (hA' : 0 < A') (hB' : 0 < B') (hv : 0 < v_i) (hy : 0 ≤ y_tilde) :
    couetteParamD A' B' v_i * Real.exp ((Real.sqrt B' / γ_e) * y_tilde) + 1 < 0 := by
  have hD : couetteParamD A' B' v_i < -1 := couetteParamD_lt_neg_one hA' hB' hv
  have hexp : 1 ≤ Real.exp ((Real.sqrt B' / γ_e) * y_tilde) :=
    Real.one_le_exp (mul_nonneg (div_nonneg (Real.sqrt_nonneg B') hγ.le) hy)
  nlinarith

private lemma mobius_sq_sub_one {w : ℝ} (hw : w + 1 ≠ 0) :
    ((w - 1) / (w + 1)) ^ 2 - 1 = -4 * w / (w + 1) ^ 2 := by field_simp; ring

private lemma repairedCouettePorousVel_eq_rational
    {γ_e A' B' v_i y_tilde : ℝ}
    (hw : couetteParamD A' B' v_i * Real.exp ((Real.sqrt B' / γ_e) * y_tilde) + 1 ≠ 0) :
    repairedCouettePorousVel γ_e A' B' v_i y_tilde =
      -(6 * B' / A') *
        (couetteParamD A' B' v_i * Real.exp ((Real.sqrt B' / γ_e) * y_tilde)) /
        (couetteParamD A' B' v_i * Real.exp ((Real.sqrt B' / γ_e) * y_tilde) + 1) ^ 2 := by
  rw [repairedCouettePorousVel, mobius_sq_sub_one hw]; ring

/-- Interface boundary evaluation $\tilde{v}_{fp,x}(0) = \tilde{v}_{i,x}$ of the repaired
Kuznetsov porous velocity profile for $A' > 0$, $B' > 0$, and $v_i > 0$. -/
theorem repairedCouettePorousVel_zero
    {A' B' v_i : ℝ} (γ_e : ℝ) (hA' : 0 < A') (hB' : 0 < B') (hv : 0 < v_i) :
    repairedCouettePorousVel γ_e A' B' v_i 0 = v_i := by
  have hD_lt : couetteParamD A' B' v_i < -1 := couetteParamD_lt_neg_one hA' hB' hv
  have hD_add_ne : couetteParamD A' B' v_i + 1 ≠ 0 := by linarith
  rw [repairedCouettePorousVel]
  simp only [mul_zero, Real.exp_zero, mul_one]
  rw [mobius_sq_sub_one hD_add_ne]
  set S := Real.sqrt (1 + (2 / 3) * (A' / B') * v_i)
  have hrad_pos : 0 < 1 + (2 / 3) * (A' / B') * v_i := by positivity
  have hS_sq : S ^ 2 = 1 + (2 / 3) * (A' / B') * v_i := Real.sq_sqrt hrad_pos.le
  have hS_gt1 : 1 < S := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith [mul_pos (div_pos hA' hB') hv])
  have h1S_ne : 1 - S ≠ 0 := sub_ne_zero.mpr hS_gt1.ne
  have hD_simp :
      -4 * couetteParamD A' B' v_i / (couetteParamD A' B' v_i + 1) ^ 2 = S ^ 2 - 1 := by
    change -4 * ((1 + S) / (1 - S)) / ((1 + S) / (1 - S) + 1) ^ 2 = S ^ 2 - 1
    field_simp; ring
  rw [hD_simp, hS_sq]; field_simp; ring

/-- Interface evaluation of the printed porous velocity profile: for $A' > 0$, $B' > 0$, and
$v_i > 0$, `paperCouettePorousVel γ_e A' B' v_i 0 = (A' / B') ^ 2 * v_i`. -/
theorem paperCouettePorousVel_zero
    {A' B' v_i : ℝ} (γ_e : ℝ) (hA' : 0 < A') (hB' : 0 < B') (hv : 0 < v_i) :
    paperCouettePorousVel γ_e A' B' v_i 0 = (A' / B') ^ 2 * v_i := by
  rw [paperCouettePorousVel_eq_mul_repaired hA'.ne' hB'.ne',
    repairedCouettePorousVel_zero γ_e hA' hB' hv]

/-- Strict positivity of `repairedCouettePorousVel` on $[0, \infty)$ for $\gamma_e > 0$, $A' > 0$,
$B' > 0$, and $v_i > 0$. -/
theorem repairedCouettePorousVel_pos
    {γ_e A' B' v_i y_tilde : ℝ}
    (hγ : 0 < γ_e) (hA' : 0 < A') (hB' : 0 < B') (hv : 0 < v_i) (hy : 0 ≤ y_tilde) :
    0 < repairedCouettePorousVel γ_e A' B' v_i y_tilde := by
  have hneg := couetteParamD_mul_exp_add_one_neg hγ hA' hB' hv hy
  rw [repairedCouettePorousVel_eq_rational hneg.ne]
  have hw_neg : couetteParamD A' B' v_i * Real.exp ((Real.sqrt B' / γ_e) * y_tilde) < 0 := by
    linarith
  exact div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos (by positivity)) hw_neg)
    (sq_pos_of_ne_zero hneg.ne)

private lemma sqrt_porous_discriminant
    {γ_e A' B' v_i z : ℝ} (hA' : 0 < A') (hB' : 0 < B')
    (hz : couetteParamD A' B' v_i * Real.exp ((Real.sqrt B' / γ_e) * z) + 1 < 0) :
    Real.sqrt (B' + (2 / 3) * A' * repairedCouettePorousVel γ_e A' B' v_i z) =
      Real.sqrt B' *
        ((couetteParamD A' B' v_i * Real.exp ((Real.sqrt B' / γ_e) * z) - 1) /
          (couetteParamD A' B' v_i * Real.exp ((Real.sqrt B' / γ_e) * z) + 1)) := by
  set w := couetteParamD A' B' v_i * Real.exp ((Real.sqrt B' / γ_e) * z)
  have hfrac_pos : 0 < (w - 1) / (w + 1) := div_pos_of_neg_of_neg (by linarith) hz
  have hrad_eq :
      B' + (2 / 3) * A' * repairedCouettePorousVel γ_e A' B' v_i z =
        (Real.sqrt B' * ((w - 1) / (w + 1))) ^ 2 := by
    rw [repairedCouettePorousVel]
    change B' + (2 / 3) * A' * ((3 / 2) * (B' / A') * (((w - 1) / (w + 1)) ^ 2 - 1)) =
      (Real.sqrt B' * ((w - 1) / (w + 1))) ^ 2
    rw [mul_pow, Real.sq_sqrt hB'.le]; field_simp; ring
  rw [hrad_eq, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg B') hfrac_pos.le)]

private lemma hasDerivAt_repairedCouettePorousVel_of_pole_neg
    {γ_e A' B' v_i z : ℝ} (hγ : 0 < γ_e) (hA' : 0 < A') (hB' : 0 < B')
    (hz : couetteParamD A' B' v_i * Real.exp ((Real.sqrt B' / γ_e) * z) + 1 < 0) :
    HasDerivAt (repairedCouettePorousVel γ_e A' B' v_i)
      (-(repairedCouettePorousVel γ_e A' B' v_i z / γ_e) *
        Real.sqrt (B' + (2 / 3) * A' * repairedCouettePorousVel γ_e A' B' v_i z)) z := by
  set α := Real.sqrt B' / γ_e
  set D := couetteParamD A' B' v_i
  set w : ℝ → ℝ := fun t ↦ D * Real.exp (α * t)
  have hw_deriv : ∀ t, HasDerivAt w (D * (Real.exp (α * t) * α)) t := fun t ↦ by
    simpa [w] using (((hasDerivAt_id t).const_mul α).exp).const_mul D
  have hopen : IsOpen {t : ℝ | w t + 1 < 0} :=
    isOpen_lt ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).add continuous_const) continuous_const
  have heq : repairedCouettePorousVel γ_e A' B' v_i =ᶠ[nhds z]
      fun t ↦ -(6 * B' / A') * w t / (w t + 1) ^ 2 := by
    filter_upwards [hopen.mem_nhds hz] with t ht
    exact repairedCouettePorousVel_eq_rational (ne_of_lt ht)
  have hnum_d : HasDerivAt (fun t ↦ -(6 * B' / A') * w t)
      (-(6 * B' / A') * (D * (Real.exp (α * z) * α))) z :=
    (hw_deriv z).const_mul (-(6 * B' / A'))
  have hden_d : HasDerivAt (fun t ↦ (w t + 1) ^ 2)
      ((2 : ℕ) * (w z + 1) ^ (2 - 1) * (D * (Real.exp (α * z) * α))) z :=
    ((hw_deriv z).add_const 1).pow 2
  have hquot_d := hnum_d.div hden_d (pow_ne_zero 2 hz.ne)
  refine (hquot_d.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [sqrt_porous_discriminant hA' hB' hz, repairedCouettePorousVel_eq_rational hz.ne]
  change (-(6 * B' / A') * (D * (Real.exp (α * z) * α)) * (w z + 1) ^ 2 -
        -(6 * B' / A') * w z * ((2 : ℕ) * (w z + 1) ^ (2 - 1) * (D * (Real.exp (α * z) * α)))) /
      ((w z + 1) ^ 2) ^ 2 =
    -(-(6 * B' / A') * w z / (w z + 1) ^ 2 / γ_e) * (Real.sqrt B' * ((w z - 1) / (w z + 1)))
  have hwz_def : D * (Real.exp (α * z) * α) = w z * (Real.sqrt B' / γ_e) := by dsimp [w, α]; ring
  rw [hwz_def]
  have hw1_ne : w z + 1 ≠ 0 := hz.ne
  have hγ_ne : γ_e ≠ 0 := hγ.ne'
  have hA'_ne : A' ≠ 0 := hA'.ne'
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; field_simp; ring

/-- Exact first-order ODE satisfied by `repairedCouettePorousVel` on $[0, \infty)$:
$\tilde{v}_{fp,x}'(\tilde{y}) = -(\tilde{v}_{fp,x}(\tilde{y}) / \gamma_e)
\sqrt{B' + \frac{2}{3} A' \tilde{v}_{fp,x}(\tilde{y})}$. -/
theorem deriv_repairedCouettePorousVel
    {γ_e A' B' v_i y_tilde : ℝ}
    (hγ : 0 < γ_e) (hA' : 0 < A') (hB' : 0 < B') (hv : 0 < v_i) (hy : 0 ≤ y_tilde) :
    deriv (repairedCouettePorousVel γ_e A' B' v_i) y_tilde =
      -(repairedCouettePorousVel γ_e A' B' v_i y_tilde / γ_e) *
        Real.sqrt (B' + (2 / 3) * A' * repairedCouettePorousVel γ_e A' B' v_i y_tilde) := by
  exact (hasDerivAt_repairedCouettePorousVel_of_pole_neg hγ hA' hB'
    (couetteParamD_mul_exp_add_one_neg hγ hA' hB' hv hy)).deriv

/-- Strict monotonicity (decreasing profile) of `repairedCouettePorousVel` on $[0, \infty)$. -/
theorem strictAntiOn_repairedCouettePorousVel
    {γ_e A' B' v_i : ℝ} (hγ : 0 < γ_e) (hA' : 0 < A') (hB' : 0 < B') (hv : 0 < v_i) :
    StrictAntiOn (repairedCouettePorousVel γ_e A' B' v_i) (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · exact (hasDerivAt_repairedCouettePorousVel_of_pole_neg hγ hA' hB'
      (couetteParamD_mul_exp_add_one_neg hγ hA' hB' hv hz)).continuousAt.continuousWithinAt
  · rw [interior_Ici, Set.mem_Ioi] at hz
    rw [deriv_repairedCouettePorousVel hγ hA' hB' hv hz.le]
    have hvz : 0 < repairedCouettePorousVel γ_e A' B' v_i z :=
      repairedCouettePorousVel_pos hγ hA' hB' hv hz.le
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos hvz hγ))
      (Real.sqrt_pos.mpr (by positivity))

/-- Exact second-order Brinkman–Forchheimer ODE satisfied by `repairedCouettePorousVel` on
$[0, \infty)$:
$\gamma_e^2 \tilde{v}_{fp,x}''(\tilde{y}) = B' \tilde{v}_{fp,x}(\tilde{y})
+ A' \tilde{v}_{fp,x}(\tilde{y})^2$. -/
theorem repairedCouettePorousVel_ode
    {γ_e A' B' v_i y_tilde : ℝ}
    (hγ : 0 < γ_e) (hA' : 0 < A') (hB' : 0 < B') (hv : 0 < v_i) (hy : 0 ≤ y_tilde) :
    γ_e ^ 2 * deriv^[2] (repairedCouettePorousVel γ_e A' B' v_i) y_tilde =
      B' * repairedCouettePorousVel γ_e A' B' v_i y_tilde +
        A' * (repairedCouettePorousVel γ_e A' B' v_i y_tilde) ^ 2 := by
  set V := repairedCouettePorousVel γ_e A' B' v_i
  have hz : couetteParamD A' B' v_i * Real.exp ((Real.sqrt B' / γ_e) * y_tilde) + 1 < 0 :=
    couetteParamD_mul_exp_add_one_neg hγ hA' hB' hv hy
  have hopen : IsOpen
      {t : ℝ | couetteParamD A' B' v_i * Real.exp ((Real.sqrt B' / γ_e) * t) + 1 < 0} :=
    isOpen_lt ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).add continuous_const) continuous_const
  have hderiv_eq : deriv V =ᶠ[nhds y_tilde]
      fun t ↦ -(V t / γ_e) * Real.sqrt (B' + (2 / 3) * A' * V t) := by
    filter_upwards [hopen.mem_nhds hz] with t ht
    exact (hasDerivAt_repairedCouettePorousVel_of_pole_neg hγ hA' hB' ht).deriv
  set S := Real.sqrt (B' + (2 / 3) * A' * V y_tilde)
  set dV := -(V y_tilde / γ_e) * S
  have hV_d : HasDerivAt V dV y_tilde :=
    hasDerivAt_repairedCouettePorousVel_of_pole_neg hγ hA' hB' hz
  have hVy_pos : 0 < V y_tilde := repairedCouettePorousVel_pos hγ hA' hB' hv hy
  have hrad_pos : 0 < B' + (2 / 3) * A' * V y_tilde := by positivity
  have hsqrt_pos : 0 < S := Real.sqrt_pos.mpr hrad_pos
  have hfirst_d : HasDerivAt (fun t ↦ -(V t / γ_e)) (-(dV / γ_e)) y_tilde :=
    (hV_d.div_const γ_e).neg
  have hrad_d : HasDerivAt (fun t ↦ B' + (2 / 3) * A' * V t) ((2 / 3) * A' * dV) y_tilde := by
    simpa using (hV_d.const_mul ((2 / 3) * A')).const_add B'
  have hsqrt_d : HasDerivAt (fun t ↦ Real.sqrt (B' + (2 / 3) * A' * V t))
      (((2 / 3) * A' * dV) / (2 * S)) y_tilde :=
    hrad_d.sqrt hrad_pos.ne'
  have hrhs_d : HasDerivAt (fun t ↦ -(V t / γ_e) * Real.sqrt (B' + (2 / 3) * A' * V t))
      (-(dV / γ_e) * S + -(V y_tilde / γ_e) * (((2 / 3) * A' * dV) / (2 * S))) y_tilde :=
    hfirst_d.mul hsqrt_d
  have hprod_d := hrhs_d.congr_of_eventuallyEq hderiv_eq
  change γ_e ^ 2 * deriv (deriv V) y_tilde = B' * V y_tilde + A' * V y_tilde ^ 2
  rw [hprod_d.deriv]
  have hdV : dV = -(V y_tilde / γ_e) * S := rfl
  rw [hdV]
  have hsq : S ^ 2 = B' + (2 / 3) * A' * V y_tilde := Real.sq_sqrt hrad_pos.le
  have hγ_ne : γ_e ≠ 0 := hγ.ne'
  have hsqrt_ne : S ≠ 0 := hsqrt_pos.ne'
  field_simp
  linear_combination 3 * hsq

/-- Far-field velocity decay $\tilde{v}_{fp,x}(\tilde{y}) \to 0$ as $\tilde{y} \to \infty$. -/
theorem tendsto_repairedCouettePorousVel_atTop
    {γ_e A' B' v_i : ℝ} (hγ : 0 < γ_e) (hA' : 0 < A') (hB' : 0 < B') (hv : 0 < v_i) :
    Filter.Tendsto (repairedCouettePorousVel γ_e A' B' v_i) Filter.atTop (nhds 0) := by
  set α := Real.sqrt B' / γ_e
  set D := couetteParamD A' B' v_i
  have hα_pos : 0 < α := div_pos (Real.sqrt_pos.mpr hB') hγ
  have hD_lt : D < -1 := couetteParamD_lt_neg_one hA' hB' hv
  have hD_ne : D ≠ 0 := by linarith
  have hexp_neg : Filter.Tendsto (fun y : ℝ ↦ Real.exp (-α * y)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hα_pos))
  have hinv : Filter.Tendsto (fun y : ℝ ↦ D⁻¹ * Real.exp (-α * y)) Filter.atTop (nhds 0) := by
    simpa using hexp_neg.const_mul D⁻¹
  have hnum : Filter.Tendsto (fun y : ℝ ↦ 1 - D⁻¹ * Real.exp (-α * y)) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have hden : Filter.Tendsto (fun y : ℝ ↦ 1 + D⁻¹ * Real.exp (-α * y)) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
  have hfrac :
      Filter.Tendsto (fun y : ℝ ↦ (1 - D⁻¹ * Real.exp (-α * y)) / (1 + D⁻¹ * Real.exp (-α * y)))
        Filter.atTop (nhds 1) := by
    convert hnum.div hden one_ne_zero using 2
    norm_num
  have hsub :
      Filter.Tendsto
        (fun y : ℝ ↦ ((1 - D⁻¹ * Real.exp (-α * y)) / (1 + D⁻¹ * Real.exp (-α * y))) ^ 2 - 1)
        Filter.atTop (nhds 0) := by
    simpa using (hfrac.pow 2).sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hrhs :
      Filter.Tendsto
        (fun y : ℝ ↦ (3 / 2) * (B' / A') *
          (((1 - D⁻¹ * Real.exp (-α * y)) / (1 + D⁻¹ * Real.exp (-α * y))) ^ 2 - 1))
        Filter.atTop (nhds 0) := by
    simpa using hsub.const_mul ((3 / 2) * (B' / A'))
  refine hrhs.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with y _hy
  rw [repairedCouettePorousVel]
  congr 2
  have hexp_ne : Real.exp (α * y) ≠ 0 := Real.exp_ne_zero _
  have hexp_inv : Real.exp (-α * y) = (Real.exp (α * y))⁻¹ := by rw [neg_mul, Real.exp_neg]
  congr 1
  change (1 - D⁻¹ * Real.exp (-α * y)) / (1 + D⁻¹ * Real.exp (-α * y)) =
    (D * Real.exp (α * y) - 1) / (D * Real.exp (α * y) + 1)
  rw [hexp_inv]; field_simp

/-- Far-field velocity-gradient decay $\tilde{v}_{fp,x}'(\tilde{y}) \to 0$ as
$\tilde{y} \to \infty$. -/
theorem tendsto_deriv_repairedCouettePorousVel_atTop
    {γ_e A' B' v_i : ℝ} (hγ : 0 < γ_e) (hA' : 0 < A') (hB' : 0 < B') (hv : 0 < v_i) :
    Filter.Tendsto (deriv (repairedCouettePorousVel γ_e A' B' v_i)) Filter.atTop (nhds 0) := by
  have hV := tendsto_repairedCouettePorousVel_atTop hγ hA' hB' hv
  have h1 : Filter.Tendsto (fun y : ℝ ↦ -(repairedCouettePorousVel γ_e A' B' v_i y / γ_e))
      Filter.atTop (nhds 0) := by simpa using (hV.div_const γ_e).neg
  have hrad : Filter.Tendsto
      (fun y : ℝ ↦ B' + (2 / 3) * A' * repairedCouettePorousVel γ_e A' B' v_i y)
      Filter.atTop (nhds B') := by
    simpa using (tendsto_const_nhds (x := B')).add (hV.const_mul ((2 / 3) * A'))
  have h2 : Filter.Tendsto
      (fun y : ℝ ↦ Real.sqrt (B' + (2 / 3) * A' * repairedCouettePorousVel γ_e A' B' v_i y))
      Filter.atTop (nhds (Real.sqrt B')) :=
    (Real.continuous_sqrt.tendsto B').comp hrad
  have hrhs : Filter.Tendsto
      (fun y : ℝ ↦ -(repairedCouettePorousVel γ_e A' B' v_i y / γ_e) *
        Real.sqrt (B' + (2 / 3) * A' * repairedCouettePorousVel γ_e A' B' v_i y))
      Filter.atTop (nhds 0) := by simpa using Filter.Tendsto.mul h1 h2
  refine hrhs.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with y hy
  exact (deriv_repairedCouettePorousVel hγ hA' hB' hv hy).symm

/-- Whenever $(A'/B')^2 \ne 1$ with $\gamma_e > 0$, $A' > 0$, $B' > 0$, and $v_i > 0$, the printed
formula `paperCouettePorousVel` violates both interface continuity $\tilde{v}_{fp,x}(0) = v_i$ and
the Brinkman–Forchheimer ODE at $\tilde{y} = 0$. -/
theorem paperCouettePorousVel_discrepancy_of_sq_ne_one
    {γ_e A' B' v_i : ℝ} (hγ : 0 < γ_e) (hA' : 0 < A') (hB' : 0 < B') (hv : 0 < v_i)
    (hsq_ne : (A' / B') ^ 2 ≠ 1) :
    paperCouettePorousVel γ_e A' B' v_i 0 ≠ v_i ∧
      γ_e ^ 2 * deriv^[2] (paperCouettePorousVel γ_e A' B' v_i) 0 ≠
        B' * paperCouettePorousVel γ_e A' B' v_i 0 +
          A' * (paperCouettePorousVel γ_e A' B' v_i 0) ^ 2 := by
  set c := (A' / B') ^ 2
  have hc_pos : 0 < c := sq_pos_of_pos (div_pos hA' hB')
  have hp0 : paperCouettePorousVel γ_e A' B' v_i 0 = c * v_i :=
    paperCouettePorousVel_zero γ_e hA' hB' hv
  refine ⟨fun heq ↦
      hsq_ne (mul_right_cancel₀ hv.ne' ((hp0.symm.trans heq).trans (one_mul _).symm)),
    ?_⟩
  have hfun : paperCouettePorousVel γ_e A' B' v_i =
      fun y ↦ c * repairedCouettePorousVel γ_e A' B' v_i y :=
    funext (paperCouettePorousVel_eq_mul_repaired hA'.ne' hB'.ne' γ_e v_i)
  have hd2 : deriv^[2] (paperCouettePorousVel γ_e A' B' v_i) 0 =
      c * deriv^[2] (repairedCouettePorousVel γ_e A' B' v_i) 0 := by
    change deriv (deriv (paperCouettePorousVel γ_e A' B' v_i)) 0 =
      c * deriv (deriv (repairedCouettePorousVel γ_e A' B' v_i)) 0
    rw [hfun, deriv_const_mul_field', deriv_const_mul_field]
  have hode := repairedCouettePorousVel_ode hγ hA' hB' hv le_rfl
  rw [repairedCouettePorousVel_zero γ_e hA' hB' hv] at hode
  rw [hd2, hp0]
  have hlhs : γ_e ^ 2 * (c * deriv^[2] (repairedCouettePorousVel γ_e A' B' v_i) 0) =
      c * (B' * v_i + A' * v_i ^ 2) := by linear_combination c * hode
  rw [hlhs]
  intro heq
  have hfac : c * A' * v_i ^ 2 ≠ 0 := by positivity
  have h1c : 1 - c = 0 := mul_right_cancel₀ hfac (by linear_combination heq)
  exact hsq_ne (sub_eq_zero.mp h1c).symm

/-- Benchmark counterexample on the composite channel parameters $H = 10^{-3}$,
$\delta = 10^{-4}$, $\rho = 1000$, $\mu = \mu_e = 10^{-3}$, $\theta = 1/2$,
$k = 2.5 \times 10^{-9}$, $A = 150$, $B = 7/4$, $v_{\mathrm{bottom}} = 10^{-2}$, $\beta' = 0$:
$(A' / B')^2 = 49 / 4800 \ne 1$, and for $v_i = \mathrm{couetteInterfaceVel}\dots > 0$,
`paperCouettePorousVel` violates both interface velocity continuity and the Brinkman–Forchheimer
ODE at $\tilde{y} = 0$. -/
theorem section32Case1_paperCouettePorousVel_counterexample :
    let H : ℝ := 1 / 1000; let δ : ℝ := 1 / 10000
    let ρ : ℝ := 1000; let μ : ℝ := 1 / 1000; let μ_e : ℝ := 1 / 1000
    let θ : ℝ := 1 / 2; let k : ℝ := 25 / 10 ^ 10
    let A : ℝ := 150; let B : ℝ := 7 / 4; let v_bot : ℝ := 1 / 100
    let k_tilde := normalizedPerm k θ; let Da_H := darcyNumberH k_tilde H
    let Re_H := reynoldsH ρ v_bot H μ; let γ_e := viscosityRatioSqrt μ_e μ
    let F := forchheimerParamF A B θ
    let A' := couetteParamA Re_H F Da_H; let B' := couetteParamB Da_H
    let v_i := couetteInterfaceVel H δ γ_e A' B' 0
    0 < v_i ∧ (A' / B') ^ 2 = 49 / 4800 ∧ (A' / B') ^ 2 ≠ 1 ∧
      paperCouettePorousVel γ_e A' B' v_i 0 ≠ v_i ∧
      γ_e ^ 2 * deriv^[2] (paperCouettePorousVel γ_e A' B' v_i) 0 ≠
        B' * paperCouettePorousVel γ_e A' B' v_i 0 +
          A' * (paperCouettePorousVel γ_e A' B' v_i 0) ^ 2 := by
  intro H δ ρ μ μ_e θ k A B v_bot k_tilde Da_H Re_H γ_e F A' B' v_i
  have hDa : Da_H = 1 / 100 := by
    dsimp [Da_H, k_tilde, H, θ, k, darcyNumberH, normalizedPerm]; norm_num
  have hsqrtDa : Real.sqrt Da_H = 1 / 10 := by
    rw [hDa, show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hReH : Re_H = 10 := by dsimp [Re_H, ρ, v_bot, H, μ, reynoldsH]; norm_num
  have hB' : B' = 100 := by dsimp [B', couetteParamB]; rw [hDa]; norm_num
  have hAB : A' / B' = F := by dsimp [A', couetteParamA]; rw [hReH, hsqrtDa, hB']; ring
  have hF_sq : F ^ 2 = 49 / 4800 := by
    dsimp [F, forchheimerParamF, A, B, θ]
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  have hsq : (A' / B') ^ 2 = 49 / 4800 := by rw [hAB, hF_sq]
  have hsq_ne : (A' / B') ^ 2 ≠ 1 := by rw [hsq]; norm_num
  have hγ : 0 < γ_e := viscosityRatioSqrt_pos (by positivity) (by positivity)
  have hA'_pos : 0 < A' := by
    dsimp [A', couetteParamA]; rw [hReH, hsqrtDa]
    dsimp [F, forchheimerParamF, A, B, θ]; positivity
  have hB'_pos : 0 < B' := by rw [hB']; norm_num
  have hv_pos : 0 < v_i :=
    (couetteInterfaceVel_spec (by positivity) (by positivity) hγ hA'_pos.le hB'_pos le_rfl).1
  obtain ⟨hne1, hne2⟩ :=
    paperCouettePorousVel_discrepancy_of_sq_ne_one hγ hA'_pos hB'_pos hv_pos hsq_ne
  exact ⟨hv_pos, hsq, hsq_ne, hne1, hne2⟩

/-- Nondimensional tangential stress jump identity at $\tilde{y} = 0$ for the repaired Kuznetsov
solution with interface velocity `couetteInterfaceVel H δ γ_e A' B' β'`. -/
theorem repairedCouette_nondim_stressJump
    {H δ γ_e A' B' β' : ℝ}
    (hH : 0 < H) (hδ : 0 < δ) (hγ : 0 < γ_e) (hA' : 0 < A') (hB' : 0 < B') (hβ' : 0 ≤ β') :
    γ_e ^ 2 *
        deriv (repairedCouettePorousVel γ_e A' B' (couetteInterfaceVel H δ γ_e A' B' β')) 0 -
      deriv (couetteFreeVel H δ (couetteInterfaceVel H δ γ_e A' B' β')) 0 =
      β' * Real.sqrt B' * couetteInterfaceVel H δ γ_e A' B' β' := by
  set v_i := couetteInterfaceVel H δ γ_e A' B' β'
  obtain ⟨hv_pos, _, hv_res⟩ := couetteInterfaceVel_spec hH hδ hγ hA'.le hB' hβ'
  change couetteInterfaceResidual H δ γ_e A' B' β' v_i = 0 at hv_res
  rw [deriv_repairedCouettePorousVel hγ hA' hB' hv_pos le_rfl,
    repairedCouettePorousVel_zero γ_e hA' hB' hv_pos, deriv_couetteFreeVel]
  rw [couetteInterfaceResidual] at hv_res
  rw [show B' + (2 / 3) * A' * v_i = (2 / 3) * A' * v_i + B' from add_comm _ _]
  have hγ_ne : γ_e ≠ 0 := hγ.ne'
  have hsimp :
      γ_e ^ 2 * (-(v_i / γ_e) * Real.sqrt ((2 / 3) * A' * v_i + B')) -
          -(1 - v_i) * (H / δ) =
        -γ_e * v_i * Real.sqrt ((2 / 3) * A' * v_i + B') + (1 - v_i) * (H / δ) := by
    field_simp; ring
  rw [hsimp]; linarith

/-- Dimensional satisfaction of `repairedCouetteStressJumpBC` at $y = 0$ by the scaled repaired
Kuznetsov velocity pair $v_{ff}(y) = v_{\mathrm{bottom}} \tilde{v}_{ff,x}(y/H)$ and
$v_{fp}(y) = v_{\mathrm{bottom}} \tilde{v}_{fp,x}(y/H)$. -/
theorem repairedCouette_satisfies_repairedCouetteStressJumpBC
    {H δ μ_e μ β' k_tilde v_bot A' : ℝ}
    (hH : 0 < H) (hδ : 0 < δ) (hμe : 0 < μ_e) (hμ : 0 < μ)
    (hk : 0 < k_tilde) (hv_bot : 0 < v_bot) (hA' : 0 < A') (hβ' : 0 ≤ β') :
    let γ_e := viscosityRatioSqrt μ_e μ
    let B' := couetteParamB (darcyNumberH k_tilde H)
    let v_i := couetteInterfaceVel H δ γ_e A' B' β'
    repairedCouetteStressJumpBC μ_e μ β' k_tilde (v_bot * v_i)
      (fun y ↦ v_bot * repairedCouettePorousVel γ_e A' B' v_i (y / H))
      (fun y ↦ v_bot * couetteFreeVel H δ v_i (y / H)) := by
  intro γ_e B' v_i
  have hγ : 0 < γ_e := viscosityRatioSqrt_pos hμe hμ
  have hB' : 0 < B' := couetteParamB_pos (darcyNumberH_pos hk hH.ne')
  have hnondim :
      γ_e ^ 2 * deriv (repairedCouettePorousVel γ_e A' B' v_i) 0 -
        deriv (couetteFreeVel H δ v_i) 0 = β' * Real.sqrt B' * v_i :=
    repairedCouette_nondim_stressJump hH hδ hγ hA' hB' hβ'
  rw [repairedCouetteStressJumpBC_iff, deriv_scale_vel, deriv_scale_vel, zero_div]
  have hγ_sq : γ_e ^ 2 = μ_e / μ := viscosityRatioSqrt_sq hμe.le hμ.le
  have hsqrtB' : Real.sqrt B' = H / Real.sqrt k_tilde := by
    dsimp [B', couetteParamB, darcyNumberH]
    rw [one_div_div, Real.sqrt_div (sq_nonneg H), Real.sqrt_sq hH.le]
  have hlhs :
      μ_e * (v_bot / H * deriv (repairedCouettePorousVel γ_e A' B' v_i) 0) -
          μ * (v_bot / H * deriv (couetteFreeVel H δ v_i) 0) =
        (μ * v_bot / H) *
          (γ_e ^ 2 * deriv (repairedCouettePorousVel γ_e A' B' v_i) 0 -
            deriv (couetteFreeVel H δ v_i) 0) := by
    rw [hγ_sq]; have hμ_ne : μ ≠ 0 := hμ.ne'; field_simp
  rw [hlhs, hnondim, hsqrtB']
  have hH_ne : H ≠ 0 := hH.ne'
  have hsqrtk_ne : Real.sqrt k_tilde ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
  have hv_bot_ne : v_bot ≠ 0 := hv_bot.ne'
  field_simp

/-- Master analytical theorem for the repaired Kuznetsov steady composite Couette solution: for
all $H > 0$, $\delta > 0$, $\gamma_e > 0$, $A' > 0$, $B' > 0$, $\beta' \ge 0$, and
$v_i := \mathrm{couetteInterfaceVel}\ H\ \delta\ \gamma_e\ A'\ B'\ \beta'$, the solution is
strictly pole-free on $[0, \infty)$, satisfies the bottom-plate and interface compatibility
conditions, solves both the clear-fluid and nonlinear porous governing ODEs, decays together with
its gradient as $\tilde{y} \to \infty$, and satisfies the Ochoa-Tapia–Whitaker stress jump. -/
theorem repairedKuznetsovSolution_spec
    {H δ γ_e A' B' β' : ℝ}
    (hH : 0 < H) (hδ : 0 < δ) (hγ : 0 < γ_e) (hA' : 0 < A') (hB' : 0 < B') (hβ' : 0 ≤ β') :
    let v_i := couetteInterfaceVel H δ γ_e A' B' β'
    (couetteParamD A' B' v_i < -1 ∧
      ∀ y_tilde : ℝ, 0 ≤ y_tilde →
        couetteParamD A' B' v_i * Real.exp ((Real.sqrt B' / γ_e) * y_tilde) + 1 < 0) ∧
    (couetteFreeVel H δ v_i (-δ / H) = 1 ∧
      couetteFreeVel H δ v_i 0 = v_i ∧
      ∀ y_tilde : ℝ, deriv^[2] (couetteFreeVel H δ v_i) y_tilde = 0) ∧
    (repairedCouettePorousVel γ_e A' B' v_i 0 = v_i ∧
      (∀ y_tilde : ℝ, 0 ≤ y_tilde → 0 < repairedCouettePorousVel γ_e A' B' v_i y_tilde) ∧
      StrictAntiOn (repairedCouettePorousVel γ_e A' B' v_i) (Set.Ici 0)) ∧
    (∀ y_tilde : ℝ, 0 ≤ y_tilde →
      deriv (repairedCouettePorousVel γ_e A' B' v_i) y_tilde =
        -(repairedCouettePorousVel γ_e A' B' v_i y_tilde / γ_e) *
          Real.sqrt (B' + (2 / 3) * A' * repairedCouettePorousVel γ_e A' B' v_i y_tilde) ∧
      γ_e ^ 2 * deriv^[2] (repairedCouettePorousVel γ_e A' B' v_i) y_tilde =
        B' * repairedCouettePorousVel γ_e A' B' v_i y_tilde +
          A' * (repairedCouettePorousVel γ_e A' B' v_i y_tilde) ^ 2) ∧
    (Filter.Tendsto (repairedCouettePorousVel γ_e A' B' v_i) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (deriv (repairedCouettePorousVel γ_e A' B' v_i)) Filter.atTop (nhds 0)) ∧
    (γ_e ^ 2 * deriv (repairedCouettePorousVel γ_e A' B' v_i) 0 -
        deriv (couetteFreeVel H δ v_i) 0 =
      β' * Real.sqrt B' * v_i) := by
  intro v_i
  have hv : 0 < v_i := (couetteInterfaceVel_spec hH hδ hγ hA'.le hB' hβ').1
  exact ⟨⟨couetteParamD_lt_neg_one hA' hB' hv,
      fun _ hy ↦ couetteParamD_mul_exp_add_one_neg hγ hA' hB' hv hy⟩,
    ⟨couetteFreeVel_neg_div hH.ne' hδ.ne' v_i, couetteFreeVel_zero H δ v_i,
      iteratedDeriv_two_couetteFreeVel H δ v_i⟩,
    ⟨repairedCouettePorousVel_zero γ_e hA' hB' hv,
      fun _ hy ↦ repairedCouettePorousVel_pos hγ hA' hB' hv hy,
      strictAntiOn_repairedCouettePorousVel hγ hA' hB' hv⟩,
    fun _ hy ↦ ⟨deriv_repairedCouettePorousVel hγ hA' hB' hv hy,
      repairedCouettePorousVel_ode hγ hA' hB' hv hy⟩,
    ⟨tendsto_repairedCouettePorousVel_atTop hγ hA' hB' hv,
      tendsto_deriv_repairedCouettePorousVel_atTop hγ hA' hB' hv⟩,
    repairedCouette_nondim_stressJump hH hδ hγ hA' hB' hβ'⟩

/-- Interfacial slope-continuity versus viscosity-kink characterization at tangential stress
equilibrium ($\beta' = 0$): the porous and clear-fluid velocity gradients agree at $\tilde{y} = 0$
if and only if $\gamma_e = 1$ ($\mu_e = \mu$). -/
theorem deriv_repairedCouettePorousVel_zero_eq_deriv_couetteFreeVel_iff
    {H δ γ_e A' B' : ℝ}
    (hH : 0 < H) (hδ : 0 < δ) (hγ : 0 < γ_e) (hA' : 0 < A') (hB' : 0 < B') :
    deriv (repairedCouettePorousVel γ_e A' B' (couetteInterfaceVel H δ γ_e A' B' 0)) 0 =
      deriv (couetteFreeVel H δ (couetteInterfaceVel H δ γ_e A' B' 0)) 0 ↔ γ_e = 1 := by
  set v_i := couetteInterfaceVel H δ γ_e A' B' 0
  obtain ⟨hv_pos, hv_lt1, _⟩ := couetteInterfaceVel_spec hH hδ hγ hA'.le hB' le_rfl
  have hjump : γ_e ^ 2 * deriv (repairedCouettePorousVel γ_e A' B' v_i) 0 -
      deriv (couetteFreeVel H δ v_i) 0 = 0 * Real.sqrt B' * v_i :=
    repairedCouette_nondim_stressJump hH hδ hγ hA' hB' le_rfl
  rw [zero_mul, zero_mul, sub_eq_zero] at hjump
  have hdff_neg : deriv (couetteFreeVel H δ v_i) 0 < 0 := by
    rw [deriv_couetteFreeVel]
    have : 0 < (1 - v_i) * (H / δ) := mul_pos (by linarith) (div_pos hH hδ)
    linarith
  have hdfp_ne : deriv (repairedCouettePorousVel γ_e A' B' v_i) 0 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hjump; exact hdff_neg.ne hjump.symm
  rw [← hjump]
  refine ⟨fun heq ↦ ?_, fun h1 ↦ by rw [h1, one_pow, one_mul]⟩
  have hsq1 : γ_e ^ 2 = 1 := mul_right_cancel₀ hdfp_ne (by linear_combination heq.symm)
  nlinarith

/-- Exact 4:1 interfacial slope kink for viscosity ratio $\gamma_e = 2$ ($\mu_e = 4 \mu$,
$\beta' = 0$): the clear-fluid shear rate at $\tilde{y} = 0$ is four times the porous-side
gradient and strictly distinct from it. -/
theorem deriv_couetteFreeVel_zero_eq_four_mul_of_gamma_two
    {H δ A' B' : ℝ}
    (hH : 0 < H) (hδ : 0 < δ) (hA' : 0 < A') (hB' : 0 < B') :
    let v_i := couetteInterfaceVel H δ 2 A' B' 0
    deriv (couetteFreeVel H δ v_i) 0 =
        4 * deriv (repairedCouettePorousVel 2 A' B' v_i) 0 ∧
      deriv (repairedCouettePorousVel 2 A' B' v_i) 0 ≠
        deriv (couetteFreeVel H δ v_i) 0 := by
  intro v_i
  have hγ2 : (0 : ℝ) < 2 := by norm_num
  have hjump : (2 : ℝ) ^ 2 * deriv (repairedCouettePorousVel 2 A' B' v_i) 0 -
      deriv (couetteFreeVel H δ v_i) 0 = 0 * Real.sqrt B' * v_i :=
    repairedCouette_nondim_stressJump hH hδ hγ2 hA' hB' le_rfl
  refine ⟨by linear_combination -hjump, ?_⟩
  exact mt (deriv_repairedCouettePorousVel_zero_eq_deriv_couetteFreeVel_iff hH hδ hγ2 hA' hB').mp
    (by norm_num)

end KuznetsovSolution

end Papers.arxiv_2402_11719

end
