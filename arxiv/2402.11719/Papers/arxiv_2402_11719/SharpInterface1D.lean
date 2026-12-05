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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharp-Interface Coupled 1D Gravity-Driven Flows and Stiff Exfiltration Asymptotics

This module formalizes the 1D sharp-interface analytical derivations, coupled free-fluid and
multi-layer porous-media nonlinear ODEs, interface pressure formulas, mass-conserving terminal
height bounds, and stiff endpoint acceleration and jerk asymptotics from Bodhinanda Chandra, Ryota
Hashimoto, Ken Kamrin, and Kenichi Soga, *Mixed material point method formulation, stabilization,
and validation for a unified analysis of free-surface and seepage flow* (`arXiv:2402.11719v1`)
under standard Lean axioms.

## Main declarations

- **Sharp-Interface Jump Conditions & Error**: `sharpInterfaceNormalFlux`, `sharpInterfaceFlux1D`,
  `interfacePressureRelError`, `interfacePressureRelError_nonneg`,
  `interfacePressureRelError_eq_zero_iff`.
- **Case 6 — Two Porous Layers**: `case6ConnectedHeight`, `case6NonlinearODEResidual`,
  `case6InterfacePressure`, `case6_height_integral_connected`, `case6_ftc_kinematic_derivs`,
  `case6_coupled_momentum_iff`, `exists_case6_coupled_momentum_iff`.
- **Case 4 — Infiltration**: `case4ConnectedHeight`, `case4NonlinearODEResidual`,
  `case4InterfacePressure`, `case6NonlinearODEResidual_case4`, `case4_coupled_momentum_iff`,
  `exists_case4_coupled_momentum_iff`, `case4_initial_free_fall_iff`,
  `case4_benchmark_terminal_height`.
- **Case 5 — Exfiltration & Stiff Endpoint Asymptotics**: `case5ConnectedHeight`,
  `case5NonlinearODEResidual`, `case5InterfacePressure`, `case6NonlinearODEResidual_case5`,
  `case5_coupled_momentum_iff`, `exists_case5_coupled_momentum_iff`,
  `case5InterfacePressure_eq_zero_of_terminal_ode`, `case5_initial_accel_and_jerk`,
  `case5_terminal_accel_and_jerk`, `case5_endpoint_accel_and_jerk_limits`,
  `case5_stiff_accel_surge_and_jerk_sign_reversal`, `case5SeriesPoly`,
  `case5SeriesPoly_leading_coeffs_iff`, `case5_table5_benchmark_limits`,
  `case5_table5_series_benchmark`.

## Source correspondence

Corresponds to `article.tex` (`arXiv:2402.11719v1`):
- `\label{subsubsec:1d_case4}`, `\label{app:1d_case4_derivation}`
  (`\label{eq:ff_governing_equations}`, `\label{eq:pm_governing_equations}`,
  `\label{eq:velocity_across_jump}`, `\label{eq:velocity_across_jump_1d}`,
  `\label{eq:pressure_across_jump}`, `\label{eq:height_change}`,
  `\label{eq:height_change_connected}`, `\label{eq:kinematic_derivation_1d}`,
  `\label{eq:case4_nonlinear_ode}`): `sharpInterfaceNormalFlux`, `sharpInterfaceFlux1D`,
  `case4ConnectedHeight`, `case4NonlinearODEResidual`, `case4InterfacePressure`,
  `case6NonlinearODEResidual_case4`, `case4_coupled_momentum_iff`,
  `exists_case4_coupled_momentum_iff`, `case4_initial_free_fall_iff`,
  `case4_benchmark_terminal_height`.
- `\label{subsubsec:1d_case5}` (L1044), `\label{app:1d_case5_derivation}`
  (`\label{eq:pm_governing_equations_2}`, `\label{eq:ff_governing_equations_2}`,
  `\label{eq:height_change_2}`, `\label{eq:height_change_connected_2}`,
  `\label{eq:kinematic_derivation_1d_2}`, `\label{eq:case5_nonlinear_ode}`,
  `\label{rem:stiff_equation_case5}`, `\label{eq:hfp_polynomial}`,
  `\label{tab:case5_high_order_limits}`): `interfacePressureRelError`, `case5ConnectedHeight`,
  `case5NonlinearODEResidual`, `case5InterfacePressure`, `case6NonlinearODEResidual_case5`,
  `case5_coupled_momentum_iff`, `exists_case5_coupled_momentum_iff`,
  `case5_benchmark_terminal_height`, `case5InterfacePressure_eq_zero_of_terminal_ode`,
  `case5_initial_accel_and_jerk`, `case5_terminal_accel_and_jerk`,
  `case5_endpoint_accel_and_jerk_limits`, `case5_stiff_accel_surge_and_jerk_sign_reversal`,
  `case5SeriesPoly`, `case5SeriesPoly_leading_coeffs_iff`, `case5_table5_benchmark_limits`,
  `case5_table5_series_benchmark`.
- `\label{subsubsec:1d_case6}` (`\label{tab:3.1.6_cases}`), `\label{app:1d_case6_derivation}`
  (`\label{eq:pm1_governing_equations}`, `\label{eq:pm2_governing_equations}`,
  `\label{eq:velocity_across_jump_3}`, `\label{eq:pressure_across_jump_3}`,
  `\label{eq:velocity_across_jump_1d_3}`, `\label{eq:height_change_3}`,
  `\label{eq:height_change_connected_3}`, `\label{eq:kinematic_derivation_1d_3}`,
  `\label{eq:case6_nonlinear_ode}`): `case6ConnectedHeight`, `case6NonlinearODEResidual`,
  `case6InterfacePressure`, `case6_height_integral_connected`,
  `case6_height_integral_volume_invariant`, `case6_height_integral_terminal`,
  `case6_ftc_kinematic_derivs`, `case6_coupled_momentum_iff`, `exists_case6_coupled_momentum_iff`,
  `case6_table4_terminal_heights`.

-/

public section
noncomputable section
open scoped InnerProductSpace
namespace Papers.arxiv_2402_11719

/-! ### Sharp-Interface Jump Conditions and Relative Pressure Error -/

/-- Normal volume-flux continuity across a sharp permeable porous interface `Γ_i` in `ℝ^d`:
`θ₁ ⟪v₁, n_bar⟫_ℝ = θ₂ ⟪v₂, n_bar⟫_ℝ`. -/
def sharpInterfaceNormalFlux {d : ℕ} (θ₁ : ℝ) (v₁ : EuclideanSpace ℝ (Fin d))
    (θ₂ : ℝ) (v₂ n_bar : EuclideanSpace ℝ (Fin d)) : Prop :=
  θ₁ * ⟪v₁, n_bar⟫_ℝ = θ₂ * ⟪v₂, n_bar⟫_ℝ

/-- Explicit unfolding of `sharpInterfaceNormalFlux`. -/
lemma sharpInterfaceNormalFlux_def {d : ℕ} (θ₁ : ℝ) (v₁ : EuclideanSpace ℝ (Fin d))
    (θ₂ : ℝ) (v₂ n_bar : EuclideanSpace ℝ (Fin d)) :
    sharpInterfaceNormalFlux θ₁ v₁ θ₂ v₂ n_bar = (θ₁ * ⟪v₁, n_bar⟫_ℝ = θ₂ * ⟪v₂, n_bar⟫_ℝ) := by rfl
@[simp, grind =]
theorem sharpInterfaceNormalFlux_iff {d : ℕ} {θ₁ : ℝ} {v₁ : EuclideanSpace ℝ (Fin d)}
    {θ₂ : ℝ} {v₂ n_bar : EuclideanSpace ℝ (Fin d)} :
    sharpInterfaceNormalFlux θ₁ v₁ θ₂ v₂ n_bar ↔ θ₁ * ⟪v₁, n_bar⟫_ℝ = θ₂ * ⟪v₂, n_bar⟫_ℝ := by rfl

/-- Invariance of `sharpInterfaceNormalFlux` under reversing the unit normal orientation. -/
theorem sharpInterfaceNormalFlux_neg_normal {d : ℕ} {θ₁ : ℝ} {v₁ : EuclideanSpace ℝ (Fin d)}
    {θ₂ : ℝ} {v₂ n_bar : EuclideanSpace ℝ (Fin d)} :
    sharpInterfaceNormalFlux θ₁ v₁ θ₂ v₂ (-n_bar) ↔ sharpInterfaceNormalFlux θ₁ v₁ θ₂ v₂ n_bar := by
  simp only [sharpInterfaceNormalFlux_iff, inner_neg_right, mul_neg, neg_inj]

/-- Free-fluid to porous-medium specialization (`θ₁ = 1`, `θ₂ = θ`):
`⟪v_ff, n_bar⟫_ℝ = θ ⟪v_fp, n_bar⟫_ℝ`. -/
theorem sharpInterfaceNormalFlux_one_left {d : ℕ} {v_ff : EuclideanSpace ℝ (Fin d)} {θ : ℝ}
    {v_fp n_bar : EuclideanSpace ℝ (Fin d)} :
    sharpInterfaceNormalFlux 1 v_ff θ v_fp n_bar ↔ ⟪v_ff, n_bar⟫_ℝ = θ * ⟪v_fp, n_bar⟫_ℝ := by
  simp [sharpInterfaceNormalFlux_iff]

/-- One-dimensional sharp-interface Darcy flux compatibility `θ₁ v₁ = θ₂ v₂`. -/
def sharpInterfaceFlux1D (θ₁ v₁ θ₂ v₂ : ℝ) : Prop := θ₁ * v₁ = θ₂ * v₂
/-- Explicit unfolding of `sharpInterfaceFlux1D`. -/
lemma sharpInterfaceFlux1D_def (θ₁ v₁ θ₂ v₂ : ℝ) :
    sharpInterfaceFlux1D θ₁ v₁ θ₂ v₂ = (θ₁ * v₁ = θ₂ * v₂) := by rfl
@[simp, grind =]
theorem sharpInterfaceFlux1D_iff {θ₁ v₁ θ₂ v₂ : ℝ} :
    sharpInterfaceFlux1D θ₁ v₁ θ₂ v₂ ↔ θ₁ * v₁ = θ₂ * v₂ := by rfl

/-- Free-fluid (`θ₁ = 1`) to porous-medium (`θ₂ = θ`) specialization in 1D: `v_ff = θ v_fp`. -/
theorem sharpInterfaceFlux1D_one_left {v_ff θ v_fp : ℝ} :
    sharpInterfaceFlux1D 1 v_ff θ v_fp ↔ v_ff = θ * v_fp := by simp [sharpInterfaceFlux1D_iff]

/-- Along any standard basis normal `EuclideanSpace.single i 1`, the `d`-dimensional normal flux
condition reduces to one-dimensional flux compatibility on coordinate `i`. -/
theorem sharpInterfaceNormalFlux_single {d : ℕ} (i : Fin d) {θ₁ : ℝ}
    {v₁ : EuclideanSpace ℝ (Fin d)} {θ₂ : ℝ} {v₂ : EuclideanSpace ℝ (Fin d)} :
    sharpInterfaceNormalFlux θ₁ v₁ θ₂ v₂ (EuclideanSpace.single i 1) ↔
      sharpInterfaceFlux1D θ₁ (v₁ i) θ₂ (v₂ i) := by
  simp [sharpInterfaceNormalFlux_iff, sharpInterfaceFlux1D_iff, EuclideanSpace.inner_single_right]

/-- For nonzero downstream porosity `θ₂ ≠ 0`, `sharpInterfaceFlux1D θ₁ v₁ θ₂ v₂` expresses `v₂`
explicitly as `(θ₁ / θ₂) * v₁`. -/
theorem sharpInterfaceFlux1D_iff_eq_mul_div {θ₁ v₁ θ₂ v₂ : ℝ} (hθ₂ : θ₂ ≠ 0) :
    sharpInterfaceFlux1D θ₁ v₁ θ₂ v₂ ↔ v₂ = (θ₁ / θ₂) * v₁ := by
  rw [sharpInterfaceFlux1D_iff]
  exact ⟨fun h ↦ by field_simp; linarith, fun h ↦ by subst h; field_simp⟩

/-- Single-point normalized relative interface pressure error `|(p_i - p_ia) / p_ia|`. -/
def interfacePressureRelError (p_i p_ia : ℝ) : ℝ := |(p_i - p_ia) / p_ia|
/-- Explicit unfolding of `interfacePressureRelError`. -/
lemma interfacePressureRelError_def (p_i p_ia : ℝ) :
    interfacePressureRelError p_i p_ia = |(p_i - p_ia) / p_ia| := by rfl
@[simp, grind =]
theorem interfacePressureRelError_self (p_ia : ℝ) : interfacePressureRelError p_ia p_ia = 0 := by
  simp [interfacePressureRelError_def]
@[simp, grind =]
theorem interfacePressureRelError_zero_left {p_ia : ℝ} (hp : p_ia ≠ 0) :
    interfacePressureRelError 0 p_ia = 1 := by
  rw [interfacePressureRelError_def, zero_sub, neg_div, abs_neg, div_self hp, abs_one]

/-- The relative interface pressure error is everywhere nonnegative. -/
theorem interfacePressureRelError_nonneg (p_i p_ia : ℝ) :
    0 ≤ interfacePressureRelError p_i p_ia := by exact abs_nonneg _

/-- When `p_ia ≠ 0`, `interfacePressureRelError p_i p_ia = 0` holds if and only if `p_i = p_ia`. -/
theorem interfacePressureRelError_eq_zero_iff {p_i p_ia : ℝ} (hp : p_ia ≠ 0) :
    interfacePressureRelError p_i p_ia = 0 ↔ p_i = p_ia := by
  rw [interfacePressureRelError_def, abs_eq_zero, div_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_right hp, Or.inl⟩

/-! ### Case 6: Transient Flow Across Two Porous Layers -/

/-- Connected upper pore-fluid column height `h₁ = h₀ - (θ₂ / θ₁) h₂`. -/
def case6ConnectedHeight (h₀ θ₁ θ₂ h₂ : ℝ) : ℝ := h₀ - (θ₂ / θ₁) * h₂
/-- Explicit unfolding of `case6ConnectedHeight`. -/
lemma case6ConnectedHeight_def (h₀ θ₁ θ₂ h₂ : ℝ) :
    case6ConnectedHeight h₀ θ₁ θ₂ h₂ = h₀ - (θ₂ / θ₁) * h₂ := by rfl
@[simp, grind =]
theorem case6ConnectedHeight_zero (h₀ θ₁ θ₂ : ℝ) : case6ConnectedHeight h₀ θ₁ θ₂ 0 = h₀ := by
  simp [case6ConnectedHeight_def]
@[simp, grind =]
theorem case6ConnectedHeight_terminal {h₀ θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ≠ 0) (hθ₂ : θ₂ ≠ 0) :
    case6ConnectedHeight h₀ θ₁ θ₂ ((θ₁ / θ₂) * h₀) = 0 := by
  rw [case6ConnectedHeight_def]; field_simp; ring

/-- Equivalence between `h₁ = case6ConnectedHeight h₀ θ₁ θ₂ h₂` and `θ₁ h₁ + θ₂ h₂ = θ₁ h₀`. -/
theorem case6ConnectedHeight_volume_invariant {h₀ θ₁ θ₂ h₁ h₂ : ℝ} (hθ₁ : θ₁ ≠ 0) :
    h₁ = case6ConnectedHeight h₀ θ₁ θ₂ h₂ ↔ θ₁ * h₁ + θ₂ * h₂ = θ₁ * h₀ := by
  rw [case6ConnectedHeight_def]
  exact ⟨fun h ↦ by subst h; field_simp; ring, fun h ↦ by field_simp; linarith⟩

/-- Solving the connected height relation for `h₂` when `θ₁ ≠ 0` and `θ₂ ≠ 0`. -/
theorem case6ConnectedHeight_eq_iff_h2 {h₀ θ₁ θ₂ h₁ h₂ : ℝ} (hθ₁ : θ₁ ≠ 0) (hθ₂ : θ₂ ≠ 0) :
    h₁ = case6ConnectedHeight h₀ θ₁ θ₂ h₂ ↔ h₂ = (θ₁ / θ₂) * (h₀ - h₁) := by
  rw [case6ConnectedHeight_volume_invariant hθ₁]
  exact ⟨fun h ↦ by field_simp; linarith, fun h ↦ by subst h; field_simp; ring⟩

/-- Complete drainage `case6ConnectedHeight h₀ θ₁ θ₂ h₂ = 0` holds iff `h₂ = (θ₁ / θ₂) * h₀`. -/
theorem case6ConnectedHeight_eq_zero_iff {h₀ θ₁ θ₂ h₂ : ℝ} (hθ₁ : θ₁ ≠ 0) (hθ₂ : θ₂ ≠ 0) :
    case6ConnectedHeight h₀ θ₁ θ₂ h₂ = 0 ↔ h₂ = (θ₁ / θ₂) * h₀ := by
  simpa [eq_comm (a := (0 : ℝ))] using
    case6ConnectedHeight_eq_iff_h2 (h₀ := h₀) (h₁ := 0) (h₂ := h₂) hθ₁ hθ₂

/-- For `0 < θ₁` and `0 < θ₂`, `0 ≤ case6ConnectedHeight h₀ θ₁ θ₂ h₂` iff `h₂ ≤ (θ₁ / θ₂) * h₀`. -/
theorem case6ConnectedHeight_nonneg_iff {h₀ θ₁ θ₂ h₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    0 ≤ case6ConnectedHeight h₀ θ₁ θ₂ h₂ ↔ h₂ ≤ (θ₁ / θ₂) * h₀ := by
  rw [case6ConnectedHeight_def, sub_nonneg]
  constructor <;> intro h
  · have hmul := mul_le_mul_of_nonneg_left h (div_pos hθ₁ hθ₂).le
    linarith [show (θ₁ / θ₂) * ((θ₂ / θ₁) * h₂) = h₂ by field_simp]
  · have hmul := mul_le_mul_of_nonneg_left h (div_pos hθ₂ hθ₁).le
    linarith [show (θ₂ / θ₁) * ((θ₁ / θ₂) * h₀) = h₀ by field_simp]

/-- Integral mass-balance identity for two porous layers: if `v₁` and `v₂` are continuous on
`[0, t]` (`0 ≤ t`) and satisfy `θ₁ v₁(s) = θ₂ v₂(s)` on `[0, t]` with `θ₁ ≠ 0`, then
`h₁(t) = h₀ - ∫₀ᵗ v₁(s) ds` and `h₂(t) = ∫₀ᵗ v₂(s) ds` satisfy
`h₁(t) = case6ConnectedHeight h₀ θ₁ θ₂ (h₂(t))`. -/
theorem case6_height_integral_connected {h₀ θ₁ θ₂ t : ℝ} {v₁ v₂ : ℝ → ℝ}
    (ht : 0 ≤ t) (hθ₁ : θ₁ ≠ 0) (hv₁ : ContinuousOn v₁ (Set.Icc 0 t))
    (hv₂ : ContinuousOn v₂ (Set.Icc 0 t))
    (hflux : ∀ s ∈ Set.Icc 0 t, sharpInterfaceFlux1D θ₁ (v₁ s) θ₂ (v₂ s)) :
    h₀ - ∫ s in (0 : ℝ)..t, v₁ s =
      case6ConnectedHeight h₀ θ₁ θ₂ (∫ s in (0 : ℝ)..t, v₂ s) := by
  have hint₁ : IntervalIntegrable (fun s ↦ θ₁ * v₁ s) MeasureTheory.volume 0 t :=
    (continuousOn_const.mul hv₁).intervalIntegrable_of_Icc ht
  have hint₂ : IntervalIntegrable (fun s ↦ θ₂ * v₂ s) MeasureTheory.volume 0 t :=
    (continuousOn_const.mul hv₂).intervalIntegrable_of_Icc ht
  have hzero : ∫ s in (0 : ℝ)..t, (θ₁ * v₁ s - θ₂ * v₂ s) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (by
      rw [Set.uIcc_of_le ht]
      exact fun s hs ↦ sub_eq_zero.mpr (sharpInterfaceFlux1D_iff.mp (hflux s hs))),
      intervalIntegral.integral_zero]
  rw [intervalIntegral.integral_sub hint₁ hint₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, sub_eq_zero] at hzero
  rw [case6ConnectedHeight_def, (sharpInterfaceFlux1D_iff_eq_mul_div hθ₁).mp hzero.symm]

/-- Integral pore-volume invariant `θ₁ h₁(t) + θ₂ h₂(t) = θ₁ h₀` on `[0, t]`. -/
theorem case6_height_integral_volume_invariant {h₀ θ₁ θ₂ t : ℝ} {v₁ v₂ : ℝ → ℝ}
    (ht : 0 ≤ t) (hθ₁ : θ₁ ≠ 0) (hv₁ : ContinuousOn v₁ (Set.Icc 0 t))
    (hv₂ : ContinuousOn v₂ (Set.Icc 0 t))
    (hflux : ∀ s ∈ Set.Icc 0 t, sharpInterfaceFlux1D θ₁ (v₁ s) θ₂ (v₂ s)) :
    θ₁ * (h₀ - ∫ s in (0 : ℝ)..t, v₁ s) + θ₂ * (∫ s in (0 : ℝ)..t, v₂ s) = θ₁ * h₀ :=
  (case6ConnectedHeight_volume_invariant hθ₁).mp
    (case6_height_integral_connected ht hθ₁ hv₁ hv₂ hflux)

/-- Terminal drainage height for the integral height laws: when `h₀ - ∫₀ᵗ v₁(s) ds = 0` (`θ₁ ≠ 0`,
`θ₂ ≠ 0`), the lower column height equals `(θ₁ / θ₂) * h₀`. -/
theorem case6_height_integral_terminal {h₀ θ₁ θ₂ t : ℝ} {v₁ v₂ : ℝ → ℝ}
    (ht : 0 ≤ t) (hθ₁ : θ₁ ≠ 0) (hθ₂ : θ₂ ≠ 0)
    (hv₁ : ContinuousOn v₁ (Set.Icc 0 t)) (hv₂ : ContinuousOn v₂ (Set.Icc 0 t))
    (hflux : ∀ s ∈ Set.Icc 0 t, sharpInterfaceFlux1D θ₁ (v₁ s) θ₂ (v₂ s))
    (hterm : h₀ - ∫ s in (0 : ℝ)..t, v₁ s = 0) :
    ∫ s in (0 : ℝ)..t, v₂ s = (θ₁ / θ₂) * h₀ := by
  have hconn := case6_height_integral_connected (h₀ := h₀) ht hθ₁ hv₁ hv₂ hflux
  rw [hterm] at hconn
  exact (case6ConnectedHeight_eq_zero_iff hθ₁ hθ₂).mp hconn.symm

/-- Fundamental Theorem of Calculus kinematic derivation for two-layer gravity-driven flow:
defining `h₁(τ) = h₀ - ∫₀^τ v₁(s) ds` from continuous `v₁` with `θ₁ v₁ = θ₂ v₂` (`θ₂ ≠ 0`) gives
`v₁(t) = -h₁'(t)`, `a₁ = -h₁''(t)`, `v₂(t) = -(θ₁ / θ₂) h₁'(t)`, and `a₂ = -(θ₁ / θ₂) h₁''(t)`. -/
theorem case6_ftc_kinematic_derivs {h₀ θ₁ θ₂ t a₁ a₂ : ℝ} {v₁ v₂ : ℝ → ℝ}
    (hθ₂ : θ₂ ≠ 0) (hv₁_cont : Continuous v₁)
    (hflux : ∀ s : ℝ, sharpInterfaceFlux1D θ₁ (v₁ s) θ₂ (v₂ s))
    (ha₁ : HasDerivAt v₁ a₁ t) (ha₂ : HasDerivAt v₂ a₂ t) :
    let h₁ : ℝ → ℝ := fun τ ↦ h₀ - ∫ s in (0 : ℝ)..τ, v₁ s
    v₁ t = -deriv h₁ t ∧ a₁ = -deriv^[2] h₁ t ∧
      v₂ t = -(θ₁ / θ₂) * deriv h₁ t ∧ a₂ = -(θ₁ / θ₂) * deriv^[2] h₁ t := by
  dsimp only
  set h₁ : ℝ → ℝ := fun τ ↦ h₀ - ∫ s in (0 : ℝ)..τ, v₁ s
  have hdh₁_eq : deriv h₁ = fun τ ↦ -v₁ τ := funext fun τ ↦
    (((hasDerivAt_const τ h₀).fun_sub (intervalIntegral.integral_hasDerivAt_right
      (hv₁_cont.intervalIntegrable 0 τ) (hv₁_cont.stronglyMeasurableAtFilter _ _)
      hv₁_cont.continuousAt)).congr_deriv (by ring)).deriv
  have hv₁_eq : v₁ t = -deriv h₁ t := by rw [hdh₁_eq]; ring
  have hddh₁ : HasDerivAt (deriv h₁) (-a₁) t := by rw [hdh₁_eq]; exact ha₁.fun_neg
  have ha₁_eq : a₁ = -deriv^[2] h₁ t := by
    change a₁ = -deriv (deriv h₁) t; rw [hddh₁.deriv, neg_neg]
  have hflux_left : HasDerivAt (fun s ↦ θ₁ * v₁ s) (θ₁ * a₁) t := ha₁.const_mul θ₁
  rw [show (fun s ↦ θ₁ * v₁ s) = fun s ↦ θ₂ * v₂ s from
    funext fun s ↦ sharpInterfaceFlux1D_iff.mp (hflux s)] at hflux_left
  refine ⟨hv₁_eq, ha₁_eq,
    by rw [(sharpInterfaceFlux1D_iff_eq_mul_div hθ₂).mp (hflux t), hv₁_eq]; ring, ?_⟩
  rw [(sharpInterfaceFlux1D_iff_eq_mul_div hθ₂).mp (hflux_left.unique (ha₂.const_mul θ₂)),
    ha₁_eq]; ring

/-- Scalar nonlinear second-order ODE residual governing two-layer transient porous flow. -/
def case6NonlinearODEResidual (g h₀ θ₁ θ₂ A₁ B₁ A₂ B₂ h₁ dh₁ ddh₁ : ℝ) : ℝ :=
  h₁ * (g + ddh₁ + A₁ * dh₁ + B₁ * |dh₁| * dh₁) +
    (θ₁ / θ₂) * (h₀ - h₁) *
      (g + (θ₁ / θ₂) * ddh₁ + (θ₁ / θ₂) * A₂ * dh₁ + (θ₁ / θ₂) ^ 2 * B₂ * |dh₁| * dh₁)
/-- Explicit unfolding of `case6NonlinearODEResidual`. -/
lemma case6NonlinearODEResidual_def (g h₀ θ₁ θ₂ A₁ B₁ A₂ B₂ h₁ dh₁ ddh₁ : ℝ) :
    case6NonlinearODEResidual g h₀ θ₁ θ₂ A₁ B₁ A₂ B₂ h₁ dh₁ ddh₁ =
      h₁ * (g + ddh₁ + A₁ * dh₁ + B₁ * |dh₁| * dh₁) + (θ₁ / θ₂) * (h₀ - h₁) *
        (g + (θ₁ / θ₂) * ddh₁ + (θ₁ / θ₂) * A₂ * dh₁ + (θ₁ / θ₂) ^ 2 * B₂ * |dh₁| * dh₁) := by rfl
@[simp, grind =]
theorem case6NonlinearODEResidual_initial_rest (g h₀ θ₁ θ₂ A₁ B₁ A₂ B₂ ddh₁ : ℝ) :
    case6NonlinearODEResidual g h₀ θ₁ θ₂ A₁ B₁ A₂ B₂ h₀ 0 ddh₁ = h₀ * (g + ddh₁) := by
  simp [case6NonlinearODEResidual_def]

/-- Sharp-interface pore pressure in two-layer transient flow:
`p_i = ρ h₁ (g + h₁'' + A₁ h₁' + B₁ |h₁'| h₁')`. -/
def case6InterfacePressure (ρ g A₁ B₁ h₁ dh₁ ddh₁ : ℝ) : ℝ :=
  ρ * h₁ * (g + ddh₁ + A₁ * dh₁ + B₁ * |dh₁| * dh₁)
/-- Explicit unfolding of `case6InterfacePressure`. -/
lemma case6InterfacePressure_def (ρ g A₁ B₁ h₁ dh₁ ddh₁ : ℝ) :
    case6InterfacePressure ρ g A₁ B₁ h₁ dh₁ ddh₁ =
      ρ * h₁ * (g + ddh₁ + A₁ * dh₁ + B₁ * |dh₁| * dh₁) := by rfl
@[simp, grind =]
theorem case6InterfacePressure_zero_height (ρ g A₁ B₁ dh₁ ddh₁ : ℝ) :
    case6InterfacePressure ρ g A₁ B₁ 0 dh₁ ddh₁ = 0 := by simp [case6InterfacePressure_def]
@[simp, grind =]
theorem case6InterfacePressure_free_fall_rest (ρ g A₁ B₁ h₁ : ℝ) :
    case6InterfacePressure ρ g A₁ B₁ h₁ 0 (-g) = 0 := by simp [case6InterfacePressure_def]

/-- Exact equivalence between the coupled two-layer 1D Darcy-Forchheimer momentum equations with
shared interface pressure `p_i` and the scalar nonlinear ODE together with the explicit interface
pressure formula. -/
theorem case6_coupled_momentum_iff {g h₀ θ₁ θ₂ A₁ B₁ A₂ B₂ ρ h₁ dh₁ ddh₁ p_i : ℝ}
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hρ : 0 < ρ) (hh₁ : 0 < h₁) (hh₀ : h₁ < h₀) :
    (let v₁ := -dh₁; let a₁ := -ddh₁
     let v₂ := -(θ₁ / θ₂) * dh₁; let a₂ := -(θ₁ / θ₂) * ddh₁; let h₂ := (θ₁ / θ₂) * (h₀ - h₁)
     a₁ = g - A₁ * v₁ - B₁ * |v₁| * v₁ - p_i / (h₁ * ρ) ∧
       a₂ = g - A₂ * v₂ - B₂ * |v₂| * v₂ + p_i / (h₂ * ρ)) ↔
      case6NonlinearODEResidual g h₀ θ₁ θ₂ A₁ B₁ A₂ B₂ h₁ dh₁ ddh₁ = 0 ∧
        p_i = case6InterfacePressure ρ g A₁ B₁ h₁ dh₁ ddh₁ := by
  dsimp only
  have hh₁_ne : h₁ ≠ 0 := hh₁.ne'
  have hρ_ne : ρ ≠ 0 := hρ.ne'
  have hθ₁_ne : θ₁ ≠ 0 := hθ₁.ne'
  have hθ₂_ne : θ₂ ≠ 0 := hθ₂.ne'
  have hsub_ne : h₀ - h₁ ≠ 0 := (sub_pos.mpr hh₀).ne'
  have habs₂ : |-(θ₁ / θ₂) * dh₁| = (θ₁ / θ₂) * |dh₁| := by
    rw [neg_mul, abs_neg, abs_mul, abs_of_pos (div_pos hθ₁ hθ₂)]
  rw [abs_neg dh₁, habs₂, case6InterfacePressure_def]
  have heq₁ : -ddh₁ = g - A₁ * (-dh₁) - B₁ * |dh₁| * (-dh₁) - p_i / (h₁ * ρ) ↔
      p_i = ρ * h₁ * (g + ddh₁ + A₁ * dh₁ + B₁ * |dh₁| * dh₁) := by
    constructor <;> intro h <;> { field_simp at h ⊢; linarith }
  have heq₂ : -(θ₁ / θ₂) * ddh₁ =
      g - A₂ * (-(θ₁ / θ₂) * dh₁) - B₂ * ((θ₁ / θ₂) * |dh₁|) * (-(θ₁ / θ₂) * dh₁) +
        p_i / ((θ₁ / θ₂) * (h₀ - h₁) * ρ) ↔
      p_i = -ρ * ((θ₁ / θ₂) * (h₀ - h₁)) *
        (g + (θ₁ / θ₂) * ddh₁ + (θ₁ / θ₂) * A₂ * dh₁ + (θ₁ / θ₂) ^ 2 * B₂ * |dh₁| * dh₁) := by
    constructor <;> intro h <;> { field_simp at h ⊢; linarith }
  rw [heq₁, heq₂]
  constructor
  · rintro ⟨hp₁, hp₂⟩
    have hdiff : ρ * case6NonlinearODEResidual g h₀ θ₁ θ₂ A₁ B₁ A₂ B₂ h₁ dh₁ ddh₁ = 0 := by
      rw [case6NonlinearODEResidual_def]; linarith
    exact ⟨(mul_eq_zero.mp hdiff).resolve_left hρ_ne, hp₁⟩
  · rintro ⟨hres, hp₁⟩
    have hmul : ρ * case6NonlinearODEResidual g h₀ θ₁ θ₂ A₁ B₁ A₂ B₂ h₁ dh₁ ddh₁ = 0 := by
      rw [hres, mul_zero]
    rw [case6NonlinearODEResidual_def] at hmul
    exact ⟨hp₁, by linarith⟩

/-- Existential coupled-to-scalar reduction for two porous layers: for `0 < h₁ < h₀` and positive
porosities and density, there exists an interface pressure `p_i` satisfying both governing momentum
equations if and only if `case6NonlinearODEResidual` vanishes. -/
theorem exists_case6_coupled_momentum_iff {g h₀ θ₁ θ₂ A₁ B₁ A₂ B₂ ρ h₁ dh₁ ddh₁ : ℝ}
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hρ : 0 < ρ) (hh₁ : 0 < h₁) (hh₀ : h₁ < h₀) :
    (let v₁ := -dh₁; let a₁ := -ddh₁
     let v₂ := -(θ₁ / θ₂) * dh₁; let a₂ := -(θ₁ / θ₂) * ddh₁; let h₂ := (θ₁ / θ₂) * (h₀ - h₁)
     ∃ p_i : ℝ, a₁ = g - A₁ * v₁ - B₁ * |v₁| * v₁ - p_i / (h₁ * ρ) ∧
       a₂ = g - A₂ * v₂ - B₂ * |v₂| * v₂ + p_i / (h₂ * ρ)) ↔
      case6NonlinearODEResidual g h₀ θ₁ θ₂ A₁ B₁ A₂ B₂ h₁ dh₁ ddh₁ = 0 := by
  dsimp only
  exact ⟨fun ⟨_, hp⟩ ↦ ((case6_coupled_momentum_iff hθ₁ hθ₂ hρ hh₁ hh₀).mp hp).1,
    fun hres ↦ ⟨case6InterfacePressure ρ g A₁ B₁ h₁ dh₁ ddh₁,
      (case6_coupled_momentum_iff hθ₁ hθ₂ hρ hh₁ hh₀).mpr ⟨hres, rfl⟩⟩⟩

/-- At initial release from rest (`h₁ = h₀ > 0`, `dh₁ = 0`), the two-layer nonlinear ODE forces
initial downward free-fall acceleration `-ddh₁ = g`. -/
theorem case6_initial_release_iff {g h₀ θ₁ θ₂ A₁ B₁ A₂ B₂ ddh₁ : ℝ} (hh₀ : 0 < h₀) :
    case6NonlinearODEResidual g h₀ θ₁ θ₂ A₁ B₁ A₂ B₂ h₀ 0 ddh₁ = 0 ↔ ddh₁ = -g := by
  rw [case6NonlinearODEResidual_initial_rest, mul_eq_zero]
  exact ⟨fun h ↦ by linarith [h.resolve_left hh₀.ne'], fun h ↦ Or.inr (by linarith)⟩

/-- Terminal lower-layer height relations for Set 1 (`θ₁ = 1 / 2`, `θ₂ = 3 / 10`) and Set 2
(`θ₁ = 437 / 1000`, `θ₂ = 453 / 1000`) of the two-layer verification benchmark. -/
theorem case6_table4_terminal_heights (h₀ h₂ : ℝ) :
    (case6ConnectedHeight h₀ (1 / 2) (3 / 10) h₂ = 0 ↔ h₂ = (5 / 3) * h₀) ∧
      (case6ConnectedHeight h₀ (437 / 1000) (453 / 1000) h₂ = 0 ↔ h₂ = (437 / 453) * h₀) := by
  exact ⟨by rw [case6ConnectedHeight_eq_zero_iff (by norm_num) (by norm_num)]; norm_num,
    by rw [case6ConnectedHeight_eq_zero_iff (by norm_num) (by norm_num)]; norm_num⟩

/-! ### Case 4: Transient Infiltration into Porous Media -/

/-- Connected free-fluid column height `h_ff = h₀ - θ h_fp` during infiltration. -/
def case4ConnectedHeight (h₀ θ h_fp : ℝ) : ℝ := h₀ - θ * h_fp
/-- Explicit unfolding of `case4ConnectedHeight`. -/
lemma case4ConnectedHeight_def (h₀ θ h_fp : ℝ) :
    case4ConnectedHeight h₀ θ h_fp = h₀ - θ * h_fp := by rfl
@[simp, grind =]
theorem case4ConnectedHeight_zero (h₀ θ : ℝ) : case4ConnectedHeight h₀ θ 0 = h₀ := by
  simp [case4ConnectedHeight_def]
@[simp, grind =]
theorem case4ConnectedHeight_terminal {h₀ θ : ℝ} (hθ : θ ≠ 0) :
    case4ConnectedHeight h₀ θ (h₀ / θ) = 0 := by rw [case4ConnectedHeight_def]; field_simp; ring

/-- `case4ConnectedHeight` is the `θ₁ = 1, θ₂ = θ` specialization of `case6ConnectedHeight`. -/
theorem case6ConnectedHeight_one_left (h₀ θ h_fp : ℝ) :
    case6ConnectedHeight h₀ 1 θ h_fp = case4ConnectedHeight h₀ θ h_fp := by
  rw [case6ConnectedHeight_def, case4ConnectedHeight_def, div_one]

/-- Integral height compatibility for infiltration (`θ₁ = 1`, `θ₂ = θ`). -/
theorem case4_height_integral_connected {h₀ θ t : ℝ} {v_ff v_fp : ℝ → ℝ}
    (ht : 0 ≤ t) (hv_ff : ContinuousOn v_ff (Set.Icc 0 t))
    (hv_fp : ContinuousOn v_fp (Set.Icc 0 t))
    (hflux : ∀ s ∈ Set.Icc 0 t, sharpInterfaceFlux1D 1 (v_ff s) θ (v_fp s)) :
    h₀ - ∫ s in (0 : ℝ)..t, v_ff s =
      case4ConnectedHeight h₀ θ (∫ s in (0 : ℝ)..t, v_fp s) := by
  rw [← case6ConnectedHeight_one_left]
  exact case6_height_integral_connected ht one_ne_zero hv_ff hv_fp hflux

/-- Complete infiltration (`case4ConnectedHeight h₀ θ h_fp = 0`) occurs iff `h_fp = h₀ / θ`. -/
theorem case4ConnectedHeight_eq_zero_iff {h₀ θ h_fp : ℝ} (hθ : θ ≠ 0) :
    case4ConnectedHeight h₀ θ h_fp = 0 ↔ h_fp = h₀ / θ := by
  rw [← case6ConnectedHeight_one_left, case6ConnectedHeight_eq_zero_iff one_ne_zero hθ]; ring_nf

/-- Terminal pore-fluid height for `h₀ = 3 / 10` and `θ = 1 / 2`, evaluating to `3 / 5`. -/
theorem case4_benchmark_terminal_height (h_fp : ℝ) :
    case4ConnectedHeight (3 / 10) (1 / 2) h_fp = 0 ↔ h_fp = 3 / 5 := by
  rw [case4ConnectedHeight_eq_zero_iff (by norm_num)]; norm_num

/-- Scalar nonlinear second-order ODE residual governing transient free-fluid-to-porous
infiltration. -/
def case4NonlinearODEResidual (g h₀ θ A_tilde B_tilde h_ff dh_ff ddh_ff : ℝ) : ℝ :=
  h_ff * (g + ddh_ff) +
    ((h₀ - h_ff) / θ) * (g + ddh_ff / θ + (A_tilde + B_tilde * (|dh_ff| / θ)) * (dh_ff / θ))
/-- Explicit unfolding of `case4NonlinearODEResidual`. -/
lemma case4NonlinearODEResidual_def (g h₀ θ A_tilde B_tilde h_ff dh_ff ddh_ff : ℝ) :
    case4NonlinearODEResidual g h₀ θ A_tilde B_tilde h_ff dh_ff ddh_ff =
      h_ff * (g + ddh_ff) + ((h₀ - h_ff) / θ) *
        (g + ddh_ff / θ + (A_tilde + B_tilde * (|dh_ff| / θ)) * (dh_ff / θ)) := by rfl
@[simp, grind =]
theorem case4NonlinearODEResidual_initial_rest (g h₀ θ A_tilde B_tilde ddh_ff : ℝ) :
    case4NonlinearODEResidual g h₀ θ A_tilde B_tilde h₀ 0 ddh_ff = h₀ * (g + ddh_ff) := by
  simp [case4NonlinearODEResidual_def]

/-- Sharp-interface pressure during infiltration: `p_i = ρ h_ff (g + h_ff'')`. -/
def case4InterfacePressure (ρ g h_ff ddh_ff : ℝ) : ℝ := ρ * h_ff * (g + ddh_ff)
/-- Explicit unfolding of `case4InterfacePressure`. -/
lemma case4InterfacePressure_def (ρ g h_ff ddh_ff : ℝ) :
    case4InterfacePressure ρ g h_ff ddh_ff = ρ * h_ff * (g + ddh_ff) := by rfl
@[simp, grind =]
theorem case4InterfacePressure_zero_height (ρ g ddh_ff : ℝ) :
    case4InterfacePressure ρ g 0 ddh_ff = 0 := by simp [case4InterfacePressure_def]
@[simp, grind =]
theorem case4InterfacePressure_free_fall (ρ g h_ff : ℝ) :
    case4InterfacePressure ρ g h_ff (-g) = 0 := by simp [case4InterfacePressure_def]

/-- Exact specialization of `case6NonlinearODEResidual` at `θ₁ = 1, θ₂ = θ, A₁ = 0, B₁ = 0`. -/
theorem case6NonlinearODEResidual_case4 (g h₀ θ A_tilde B_tilde h_ff dh_ff ddh_ff : ℝ) :
    case6NonlinearODEResidual g h₀ 1 θ 0 0 A_tilde B_tilde h_ff dh_ff ddh_ff =
      case4NonlinearODEResidual g h₀ θ A_tilde B_tilde h_ff dh_ff ddh_ff := by
  rw [case6NonlinearODEResidual_def, case4NonlinearODEResidual_def]; ring

/-- Exact specialization of `case6InterfacePressure` at `A₁ = 0, B₁ = 0`. -/
theorem case6InterfacePressure_case4 (ρ g h_ff dh_ff ddh_ff : ℝ) :
    case6InterfacePressure ρ g 0 0 h_ff dh_ff ddh_ff = case4InterfacePressure ρ g h_ff ddh_ff := by
  rw [case6InterfacePressure_def, case4InterfacePressure_def]; ring

/-- Equivalence between the coupled infiltration momentum equations and
`case4NonlinearODEResidual = 0` together with `p_i = case4InterfacePressure`. -/
theorem case4_coupled_momentum_iff {g h₀ θ A_tilde B_tilde ρ h_ff dh_ff ddh_ff p_i : ℝ}
    (hθ : 0 < θ) (hρ : 0 < ρ) (hh_ff : 0 < h_ff) (hh₀ : h_ff < h₀) :
    (let a_ff := -ddh_ff; let v_fp := -dh_ff / θ
     let a_fp := -ddh_ff / θ; let h_fp := (h₀ - h_ff) / θ
     a_ff = g - p_i / (h_ff * ρ) ∧
       a_fp = g - A_tilde * v_fp - B_tilde * |v_fp| * v_fp + p_i / (h_fp * ρ)) ↔
      case4NonlinearODEResidual g h₀ θ A_tilde B_tilde h_ff dh_ff ddh_ff = 0 ∧
        p_i = case4InterfacePressure ρ g h_ff ddh_ff := by
  have h6 := case6_coupled_momentum_iff (g := g) (h₀ := h₀) (θ₁ := 1) (θ₂ := θ)
    (A₁ := 0) (B₁ := 0) (A₂ := A_tilde) (B₂ := B_tilde) (ρ := ρ)
    (h₁ := h_ff) (dh₁ := dh_ff) (ddh₁ := ddh_ff) (p_i := p_i) zero_lt_one hθ hρ hh_ff hh₀
  rw [case6NonlinearODEResidual_case4, case6InterfacePressure_case4] at h6
  convert h6 using 2; ring_nf

/-- Existential coupled-momentum reduction for transient free-fluid-to-porous infiltration. -/
theorem exists_case4_coupled_momentum_iff {g h₀ θ A_tilde B_tilde ρ h_ff dh_ff ddh_ff : ℝ}
    (hθ : 0 < θ) (hρ : 0 < ρ) (hh_ff : 0 < h_ff) (hh₀ : h_ff < h₀) :
    (let a_ff := -ddh_ff; let v_fp := -dh_ff / θ
     let a_fp := -ddh_ff / θ; let h_fp := (h₀ - h_ff) / θ
     ∃ p_i : ℝ, a_ff = g - p_i / (h_ff * ρ) ∧
       a_fp = g - A_tilde * v_fp - B_tilde * |v_fp| * v_fp + p_i / (h_fp * ρ)) ↔
      case4NonlinearODEResidual g h₀ θ A_tilde B_tilde h_ff dh_ff ddh_ff = 0 := by
  dsimp only
  exact ⟨fun ⟨_, hp⟩ ↦ ((case4_coupled_momentum_iff hθ hρ hh_ff hh₀).mp hp).1,
    fun hres ↦ ⟨case4InterfacePressure ρ g h_ff ddh_ff,
      (case4_coupled_momentum_iff hθ hρ hh_ff hh₀).mpr ⟨hres, rfl⟩⟩⟩

/-- At initial release (`h_ff = h₀ > 0`, `dh_ff = 0`), the infiltration ODE selects `ddh_ff = -g`
and vanishing interface pressure. -/
theorem case4_initial_free_fall_iff {g h₀ θ A_tilde B_tilde ρ ddh_ff : ℝ} (hh₀ : 0 < h₀) :
    (case4NonlinearODEResidual g h₀ θ A_tilde B_tilde h₀ 0 ddh_ff = 0 ↔ ddh_ff = -g) ∧
      case4InterfacePressure ρ g h₀ (-g) = 0 := by
  rw [← case6NonlinearODEResidual_case4]
  exact ⟨case6_initial_release_iff hh₀, case4InterfacePressure_free_fall ρ g h₀⟩

/-! ### Transient Exfiltration and Stiff Endpoint Asymptotics -/

/-- Connected pore-fluid column height `h_fp = h₀ - h_ff / θ` during exfiltration. -/
def case5ConnectedHeight (h₀ θ h_ff : ℝ) : ℝ := h₀ - h_ff / θ
/-- Explicit unfolding of `case5ConnectedHeight`. -/
lemma case5ConnectedHeight_def (h₀ θ h_ff : ℝ) :
    case5ConnectedHeight h₀ θ h_ff = h₀ - h_ff / θ := by rfl
@[simp, grind =]
theorem case5ConnectedHeight_zero (h₀ θ : ℝ) : case5ConnectedHeight h₀ θ 0 = h₀ := by
  simp [case5ConnectedHeight_def]
@[simp, grind =]
theorem case5ConnectedHeight_terminal {h₀ θ : ℝ} (hθ : θ ≠ 0) :
    case5ConnectedHeight h₀ θ (θ * h₀) = 0 := by rw [case5ConnectedHeight_def]; field_simp; ring

/-- `case5ConnectedHeight` is the `θ₁ = θ, θ₂ = 1` specialization of `case6ConnectedHeight`. -/
theorem case6ConnectedHeight_one_right (h₀ θ h_ff : ℝ) :
    case6ConnectedHeight h₀ θ 1 h_ff = case5ConnectedHeight h₀ θ h_ff := by
  rw [case6ConnectedHeight_def, case5ConnectedHeight_def]; ring

/-- Integral height compatibility for exfiltration (`θ₁ = θ`, `θ₂ = 1`). -/
theorem case5_height_integral_connected {h₀ θ t : ℝ} {v_fp v_ff : ℝ → ℝ}
    (ht : 0 ≤ t) (hθ : θ ≠ 0) (hv_fp : ContinuousOn v_fp (Set.Icc 0 t))
    (hv_ff : ContinuousOn v_ff (Set.Icc 0 t))
    (hflux : ∀ s ∈ Set.Icc 0 t, sharpInterfaceFlux1D θ (v_fp s) 1 (v_ff s)) :
    h₀ - ∫ s in (0 : ℝ)..t, v_fp s =
      case5ConnectedHeight h₀ θ (∫ s in (0 : ℝ)..t, v_ff s) := by
  rw [← case6ConnectedHeight_one_right]
  exact case6_height_integral_connected ht hθ hv_fp hv_ff hflux

/-- Complete exfiltration (`case5ConnectedHeight h₀ θ h_ff = 0`) occurs iff `h_ff = θ * h₀`. -/
theorem case5ConnectedHeight_eq_zero_iff {h₀ θ h_ff : ℝ} (hθ : θ ≠ 0) :
    case5ConnectedHeight h₀ θ h_ff = 0 ↔ h_ff = θ * h₀ := by
  rw [← case6ConnectedHeight_one_right, case6ConnectedHeight_eq_zero_iff hθ one_ne_zero]; ring_nf

/-- Terminal free-fluid height for `h₀ = 3 / 10` and `θ = 1 / 2`, evaluating to `3 / 20`. -/
theorem case5_benchmark_terminal_height (h_ff : ℝ) :
    case5ConnectedHeight (3 / 10) (1 / 2) h_ff = 0 ↔ h_ff = 3 / 20 := by
  rw [case5ConnectedHeight_eq_zero_iff (by norm_num)]; norm_num

/-- Scalar nonlinear second-order ODE residual governing transient porous-to-free-fluid
exfiltration. -/
def case5NonlinearODEResidual (g h₀ θ A_tilde B_tilde h_fp dh_fp ddh_fp : ℝ) : ℝ :=
  θ * (h₀ - h_fp) * (g + θ * ddh_fp) +
    h_fp * (g + ddh_fp + (A_tilde + B_tilde * |dh_fp|) * dh_fp)
/-- Explicit unfolding of `case5NonlinearODEResidual`. -/
lemma case5NonlinearODEResidual_def (g h₀ θ A_tilde B_tilde h_fp dh_fp ddh_fp : ℝ) :
    case5NonlinearODEResidual g h₀ θ A_tilde B_tilde h_fp dh_fp ddh_fp =
      θ * (h₀ - h_fp) * (g + θ * ddh_fp) +
        h_fp * (g + ddh_fp + (A_tilde + B_tilde * |dh_fp|) * dh_fp) := by rfl
@[simp, grind =]
theorem case5NonlinearODEResidual_initial_rest (g h₀ θ A_tilde B_tilde ddh_fp : ℝ) :
    case5NonlinearODEResidual g h₀ θ A_tilde B_tilde h₀ 0 ddh_fp = h₀ * (g + ddh_fp) := by
  simp [case5NonlinearODEResidual_def]
@[simp, grind =]
theorem case5NonlinearODEResidual_zero_height (g h₀ θ A_tilde B_tilde dh_fp ddh_fp : ℝ) :
    case5NonlinearODEResidual g h₀ θ A_tilde B_tilde 0 dh_fp ddh_fp =
      θ * h₀ * (g + θ * ddh_fp) := by simp [case5NonlinearODEResidual_def]

/-- Sharp-interface pressure during exfiltration: `p_i = -ρ θ (h₀ - h_fp) (g + θ h_fp'')`. -/
def case5InterfacePressure (ρ g θ h₀ h_fp ddh_fp : ℝ) : ℝ :=
  -ρ * θ * (h₀ - h_fp) * (g + θ * ddh_fp)
/-- Explicit unfolding of `case5InterfacePressure`. -/
lemma case5InterfacePressure_def (ρ g θ h₀ h_fp ddh_fp : ℝ) :
    case5InterfacePressure ρ g θ h₀ h_fp ddh_fp = -ρ * θ * (h₀ - h_fp) * (g + θ * ddh_fp) := by rfl
@[simp, grind =]
theorem case5InterfacePressure_initial (ρ g θ h₀ ddh_fp : ℝ) :
    case5InterfacePressure ρ g θ h₀ h₀ ddh_fp = 0 := by simp [case5InterfacePressure_def]
@[simp, grind =]
theorem case5InterfacePressure_terminal_accel {ρ g θ h₀ h_fp : ℝ} (hθ : θ ≠ 0) :
    case5InterfacePressure ρ g θ h₀ h_fp (-g / θ) = 0 := by
  rw [case5InterfacePressure_def]; field_simp; ring

/-- Exact specialization of `case6NonlinearODEResidual` at `θ₁ = θ, θ₂ = 1, A₂ = 0, B₂ = 0`. -/
theorem case6NonlinearODEResidual_case5 (g h₀ θ A_tilde B_tilde h_fp dh_fp ddh_fp : ℝ) :
    case6NonlinearODEResidual g h₀ θ 1 A_tilde B_tilde 0 0 h_fp dh_fp ddh_fp =
      case5NonlinearODEResidual g h₀ θ A_tilde B_tilde h_fp dh_fp ddh_fp := by
  rw [case6NonlinearODEResidual_def, case5NonlinearODEResidual_def]; ring

/-- Along `case5NonlinearODEResidual = 0`, `case6InterfacePressure = case5InterfacePressure`. -/
theorem case6InterfacePressure_eq_case5InterfacePressure_of_ode
    {ρ g h₀ θ A_tilde B_tilde h_fp dh_fp ddh_fp : ℝ}
    (hres : case5NonlinearODEResidual g h₀ θ A_tilde B_tilde h_fp dh_fp ddh_fp = 0) :
    case6InterfacePressure ρ g A_tilde B_tilde h_fp dh_fp ddh_fp =
      case5InterfacePressure ρ g θ h₀ h_fp ddh_fp := by
  have hmul : ρ * case5NonlinearODEResidual g h₀ θ A_tilde B_tilde h_fp dh_fp ddh_fp = 0 := by
    rw [hres, mul_zero]
  rw [case5NonlinearODEResidual_def] at hmul
  rw [case6InterfacePressure_def, case5InterfacePressure_def]; linarith

/-- Equivalence between the coupled exfiltration momentum equations and
`case5NonlinearODEResidual = 0` together with `p_i = case5InterfacePressure`. -/
theorem case5_coupled_momentum_iff {g h₀ θ A_tilde B_tilde ρ h_fp dh_fp ddh_fp p_i : ℝ}
    (hθ : 0 < θ) (hρ : 0 < ρ) (hh_fp : 0 < h_fp) (hh₀ : h_fp < h₀) :
    (let v_fp := -dh_fp; let a_fp := -ddh_fp
     let a_ff := -θ * ddh_fp; let h_ff := θ * (h₀ - h_fp)
     a_fp = g - A_tilde * v_fp - B_tilde * |v_fp| * v_fp - p_i / (h_fp * ρ) ∧
       a_ff = g + p_i / (h_ff * ρ)) ↔
      case5NonlinearODEResidual g h₀ θ A_tilde B_tilde h_fp dh_fp ddh_fp = 0 ∧
        p_i = case5InterfacePressure ρ g θ h₀ h_fp ddh_fp := by
  have h6 := case6_coupled_momentum_iff (g := g) (h₀ := h₀) (θ₁ := θ) (θ₂ := 1)
    (A₁ := A_tilde) (B₁ := B_tilde) (A₂ := 0) (B₂ := 0) (ρ := ρ)
    (h₁ := h_fp) (dh₁ := dh_fp) (ddh₁ := ddh_fp) (p_i := p_i) hθ zero_lt_one hρ hh_fp hh₀
  rw [case6NonlinearODEResidual_case5] at h6; dsimp only
  refine (Iff.trans ?_ h6).trans (and_congr_right fun hres ↦ by
    rw [case6InterfacePressure_eq_case5InterfacePressure_of_ode hres])
  simp [div_one]

/-- Existential coupled-momentum reduction for transient porous-to-free-fluid exfiltration. -/
theorem exists_case5_coupled_momentum_iff {g h₀ θ A_tilde B_tilde ρ h_fp dh_fp ddh_fp : ℝ}
    (hθ : 0 < θ) (hρ : 0 < ρ) (hh_fp : 0 < h_fp) (hh₀ : h_fp < h₀) :
    (let v_fp := -dh_fp; let a_fp := -ddh_fp
     let a_ff := -θ * ddh_fp; let h_ff := θ * (h₀ - h_fp)
     ∃ p_i : ℝ, a_fp = g - A_tilde * v_fp - B_tilde * |v_fp| * v_fp - p_i / (h_fp * ρ) ∧
       a_ff = g + p_i / (h_ff * ρ)) ↔
      case5NonlinearODEResidual g h₀ θ A_tilde B_tilde h_fp dh_fp ddh_fp = 0 := by
  dsimp only
  exact ⟨fun ⟨_, hp⟩ ↦ ((case5_coupled_momentum_iff hθ hρ hh_fp hh₀).mp hp).1,
    fun hres ↦ ⟨case5InterfacePressure ρ g θ h₀ h_fp ddh_fp,
      (case5_coupled_momentum_iff hθ hρ hh_fp hh₀).mpr ⟨hres, rfl⟩⟩⟩

/-- At complete drainage `h_fp = 0` (`0 < θ`, `0 < h₀`), `case5NonlinearODEResidual = 0` holds iff
`ddh_fp = -g / θ`. -/
theorem case5_terminal_ode_iff {g h₀ θ A_tilde B_tilde dh_fp ddh_fp : ℝ}
    (hh₀ : 0 < h₀) (hθ : 0 < θ) :
    case5NonlinearODEResidual g h₀ θ A_tilde B_tilde 0 dh_fp ddh_fp = 0 ↔ ddh_fp = -g / θ := by
  rw [case5NonlinearODEResidual_zero_height, mul_eq_zero, mul_eq_zero]
  have hθh₀ : ¬(θ = 0 ∨ h₀ = 0) := by push Not; exact ⟨hθ.ne', hh₀.ne'⟩
  exact ⟨fun h ↦ by have := h.resolve_left hθh₀; field_simp; linarith,
    fun h ↦ Or.inr (by subst h; field_simp; ring)⟩

/-- At `h_fp = 0` (`0 < θ`, `0 < h₀`), every solution of `case5NonlinearODEResidual = 0` has
vanishing interface pressure `case5InterfacePressure = 0`. -/
theorem case5InterfacePressure_eq_zero_of_terminal_ode
    {ρ g h₀ θ A_tilde B_tilde dh_fp ddh_fp : ℝ} (hh₀ : 0 < h₀) (hθ : 0 < θ)
    (hres : case5NonlinearODEResidual g h₀ θ A_tilde B_tilde 0 dh_fp ddh_fp = 0) :
    case5InterfacePressure ρ g θ h₀ 0 ddh_fp = 0 := by
  rw [(case5_terminal_ode_iff hh₀ hθ).mp hres, case5InterfacePressure_terminal_accel hθ.ne']

/-- Whenever `h_fp < h₀`, `0 < ρ`, `0 < θ`, and `-ddh_fp < g / θ`, `case5InterfacePressure < 0`. -/
theorem case5InterfacePressure_neg_of_subterminal_accel {ρ g θ h₀ h_fp ddh_fp : ℝ}
    (hρ : 0 < ρ) (hθ : 0 < θ) (hh₀ : h_fp < h₀) (hacc : -ddh_fp < g / θ) :
    case5InterfacePressure ρ g θ h₀ h_fp ddh_fp < 0 := by
  have hmul : (-ddh_fp) * θ < (g / θ) * θ := mul_lt_mul_of_pos_right hacc hθ
  rw [div_mul_cancel₀ g hθ.ne'] at hmul
  have hpos := mul_pos (mul_pos (mul_pos hρ hθ) (sub_pos.mpr hh₀))
    (by linarith : 0 < g + θ * ddh_fp)
  rw [case5InterfacePressure_def]; linarith

/-! ### Stiff Endpoint Limits of Acceleration and Jerk in Case 5 -/

private lemma hasDerivAt_abs_mul_self (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ |y| * y) (2 * |x|) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun y : ℝ ↦ |y| * y) =ᶠ[nhds x] fun y : ℝ ↦ -(y ^ 2) := by
      filter_upwards [Iio_mem_nhds hx] with y hy; rw [abs_of_neg hy]; ring
    exact hev.hasDerivAt_iff.mpr ((hasDerivAt_pow 2 x).fun_neg.congr_deriv (by
      rw [abs_of_neg hx]; ring))
  · have hleft : HasDerivWithinAt (fun y : ℝ ↦ |y| * y) 0 (Set.Iic 0) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).fun_neg.hasDerivWithinAt.congr
        (fun y hy ↦ by rw [abs_of_nonpos hy]; ring) (by simp) |>.congr_deriv (by ring)
    have hright : HasDerivWithinAt (fun y : ℝ ↦ |y| * y) 0 (Set.Ici 0) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).hasDerivWithinAt.congr
        (fun y hy ↦ by rw [abs_of_nonneg hy]; ring) (by simp) |>.congr_deriv (by ring)
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    simpa using hunion
  · have hev : (fun y : ℝ ↦ |y| * y) =ᶠ[nhds x] fun y : ℝ ↦ y ^ 2 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy; rw [abs_of_pos hy]; ring
    exact hev.hasDerivAt_iff.mpr ((hasDerivAt_pow 2 x).congr_deriv (by rw [abs_of_pos hx]; ring))

private lemma hasDerivAt_case5Residual_along {g h₀ θ A_tilde B_tilde t : ℝ} {h_fp : ℝ → ℝ}
    (hd0 : HasDerivAt h_fp (deriv h_fp t) t) (hd1 : HasDerivAt (deriv h_fp) (deriv^[2] h_fp t) t)
    (hd2 : HasDerivAt (deriv^[2] h_fp) (deriv^[3] h_fp t) t) :
    HasDerivAt
      (fun τ ↦ case5NonlinearODEResidual g h₀ θ A_tilde B_tilde
        (h_fp τ) (deriv h_fp τ) (deriv^[2] h_fp τ))
      ((-θ * deriv h_fp t) * (g + θ * deriv^[2] h_fp t) +
        θ * (h₀ - h_fp t) * (θ * deriv^[3] h_fp t) +
        (deriv h_fp t *
            (g + deriv^[2] h_fp t + (A_tilde + B_tilde * |deriv h_fp t|) * deriv h_fp t) +
          h_fp t * (deriv^[3] h_fp t + A_tilde * deriv^[2] h_fp t +
            B_tilde * (2 * |deriv h_fp t| * deriv^[2] h_fp t)))) t := by
  have h_sub : HasDerivAt (fun τ ↦ θ * (h₀ - h_fp τ)) (-θ * deriv h_fp t) t :=
    (((hasDerivAt_const t h₀).fun_sub hd0).const_mul θ).congr_deriv (by ring)
  have h_acc1 : HasDerivAt (fun τ ↦ g + θ * deriv^[2] h_fp τ) (θ * deriv^[3] h_fp t) t :=
    ((hasDerivAt_const t g).fun_add (hd2.const_mul θ)).congr_deriv (by ring)
  have h_quad : HasDerivAt (fun τ ↦ |deriv h_fp τ| * deriv h_fp τ)
      (2 * |deriv h_fp t| * deriv^[2] h_fp t) t :=
    (hasDerivAt_abs_mul_self (deriv h_fp t)).comp t hd1
  have h1 : HasDerivAt (fun τ ↦ g + deriv^[2] h_fp τ) (deriv^[3] h_fp t) t :=
    ((hasDerivAt_const t g).fun_add hd2).congr_deriv (by ring)
  have h_drag : HasDerivAt
      (fun τ ↦ g + deriv^[2] h_fp τ + A_tilde * deriv h_fp τ +
        B_tilde * (|deriv h_fp τ| * deriv h_fp τ))
      (deriv^[3] h_fp t + A_tilde * deriv^[2] h_fp t +
        B_tilde * (2 * |deriv h_fp t| * deriv^[2] h_fp t)) t :=
    (h1.fun_add (hd1.const_mul A_tilde)).fun_add (h_quad.const_mul B_tilde)
  have h_drag' : HasDerivAt
      (fun τ ↦ g + deriv^[2] h_fp τ + (A_tilde + B_tilde * |deriv h_fp τ|) * deriv h_fp τ)
      (deriv^[3] h_fp t + A_tilde * deriv^[2] h_fp t +
        B_tilde * (2 * |deriv h_fp t| * deriv^[2] h_fp t)) t :=
    h_drag.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
  exact ((h_sub.fun_mul h_acc1).fun_add (hd0.fun_mul h_drag')).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [case5NonlinearODEResidual_def])

private lemma contDiff_three_hasDerivAt_chain {h_fp : ℝ → ℝ} (h_smooth : ContDiff ℝ 3 h_fp)
    (t : ℝ) :
    HasDerivAt h_fp (deriv h_fp t) t ∧ HasDerivAt (deriv h_fp) (deriv^[2] h_fp t) t ∧
      HasDerivAt (deriv^[2] h_fp) (deriv^[3] h_fp t) t := by
  have h3 : ContDiff ℝ ((2 : ℕ) + 1) h_fp := h_smooth
  have h2 : ContDiff ℝ ((1 : ℕ) + 1) (deriv h_fp) := (contDiff_succ_iff_deriv.mp h3).2.2
  have h1 : ContDiff ℝ ((0 : ℕ) + 1) (deriv (deriv h_fp)) := (contDiff_succ_iff_deriv.mp h2).2.2
  have hd2_diff : Differentiable ℝ (deriv^[2] h_fp) := (contDiff_succ_iff_deriv.mp h1).1
  refine ⟨(contDiff_succ_iff_deriv.mp h3).1.differentiableAt.hasDerivAt,
    (contDiff_succ_iff_deriv.mp h2).1.differentiableAt.hasDerivAt, ?_⟩
  simpa only [Function.iterate_succ_apply'] using hd2_diff.differentiableAt.hasDerivAt

private lemma deriv_case5Residual_eq_zero_on_Icc {g h₀ θ A_tilde B_tilde t_star t : ℝ}
    {h_fp : ℝ → ℝ} (ht_star : 0 < t_star) (h_smooth : ContDiff ℝ 3 h_fp)
    (h_ode : ∀ s ∈ Set.Icc 0 t_star, case5NonlinearODEResidual g h₀ θ A_tilde B_tilde
      (h_fp s) (deriv h_fp s) (deriv^[2] h_fp s) = 0) (ht : t ∈ Set.Icc 0 t_star) :
    (-θ * deriv h_fp t) * (g + θ * deriv^[2] h_fp t) +
      θ * (h₀ - h_fp t) * (θ * deriv^[3] h_fp t) +
      (deriv h_fp t *
          (g + deriv^[2] h_fp t + (A_tilde + B_tilde * |deriv h_fp t|) * deriv h_fp t) +
        h_fp t * (deriv^[3] h_fp t + A_tilde * deriv^[2] h_fp t +
          B_tilde * (2 * |deriv h_fp t| * deriv^[2] h_fp t))) = 0 := by
  obtain ⟨hd0, hd1, hd2⟩ := contDiff_three_hasDerivAt_chain h_smooth t
  exact (uniqueDiffOn_Icc ht_star t ht).eq_deriv _
    (hasDerivAt_case5Residual_along hd0 hd1 hd2).hasDerivWithinAt
    ((hasDerivWithinAt_const t (Set.Icc 0 t_star) (0 : ℝ)).congr h_ode (h_ode t ht))

/-- Exact initial acceleration `-deriv^[2] h_fp 0 = g` and jerk `-deriv^[3] h_fp 0 = -A_tilde * g`
at `t = 0` for any `C^3` solution `h_fp` of `case5NonlinearODEResidual = 0` released from rest
(`h_fp 0 = h₀ > 0`, `deriv h_fp 0 = 0`). -/
theorem case5_initial_accel_and_jerk {g h₀ θ A_tilde B_tilde t_star : ℝ} {h_fp : ℝ → ℝ}
    (ht_star : 0 < t_star) (hh₀ : 0 < h₀) (h_smooth : ContDiff ℝ 3 h_fp)
    (h_ode : ∀ t ∈ Set.Icc 0 t_star, case5NonlinearODEResidual g h₀ θ A_tilde B_tilde
      (h_fp t) (deriv h_fp t) (deriv^[2] h_fp t) = 0)
    (hh_init : h_fp 0 = h₀) (hdh_init : deriv h_fp 0 = 0) :
    -(deriv^[2] h_fp 0) = g ∧ -(deriv^[3] h_fp 0) = -A_tilde * g := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 t_star := ⟨le_rfl, ht_star.le⟩
  have hres0 := h_ode 0 h0_mem
  rw [hh_init, hdh_init, case5NonlinearODEResidual_initial_rest] at hres0
  have hddh0 : deriv^[2] h_fp 0 = -g := by linarith [(mul_eq_zero.mp hres0).resolve_left hh₀.ne']
  have hdres0 := deriv_case5Residual_eq_zero_on_Icc ht_star h_smooth h_ode h0_mem
  rw [hh_init, hdh_init, hddh0] at hdres0
  simp only [abs_zero, mul_zero, add_zero, sub_self, zero_mul, zero_add] at hdres0
  exact ⟨by linarith, by linarith [(mul_eq_zero.mp hdres0).resolve_left hh₀.ne']⟩

/-- Exact terminal acceleration and jerk limits at `t = t_star` (`h_fp t_star = 0`,
`deriv h_fp t_star ≤ 0`) for any `C^3` solution `h_fp` of the porous exfiltration ODE. -/
theorem case5_terminal_accel_and_jerk {g h₀ θ A_tilde B_tilde t_star : ℝ} {h_fp : ℝ → ℝ}
    (ht_star : 0 < t_star) (hh₀ : 0 < h₀) (hθ : 0 < θ) (h_smooth : ContDiff ℝ 3 h_fp)
    (h_ode : ∀ t ∈ Set.Icc 0 t_star, case5NonlinearODEResidual g h₀ θ A_tilde B_tilde
      (h_fp t) (deriv h_fp t) (deriv^[2] h_fp t) = 0)
    (hh_term : h_fp t_star = 0) (hdh_term : deriv h_fp t_star ≤ 0) :
    let v_star := -deriv h_fp t_star;
    -(deriv^[2] h_fp t_star) = g / θ ∧
      -(deriv^[3] h_fp t_star) = (v_star / (θ ^ 2 * h₀)) *
        (((1 - θ) / θ) * g + A_tilde * v_star + B_tilde * v_star ^ 2) := by
  dsimp only
  set v_star := -deriv h_fp t_star
  have ht_mem : t_star ∈ Set.Icc 0 t_star := ⟨ht_star.le, le_rfl⟩
  have hres_term := h_ode t_star ht_mem; rw [hh_term] at hres_term
  have hddh_term := (case5_terminal_ode_iff hh₀ hθ).mp hres_term
  have hdres_term := deriv_case5Residual_eq_zero_on_Icc ht_star h_smooth h_ode ht_mem
  rw [hh_term, abs_of_nonpos hdh_term, show deriv h_fp t_star = -v_star by ring,
    hddh_term] at hdres_term
  have hθ_ne : θ ≠ 0 := hθ.ne'
  have hθ2h₀_ne : θ ^ 2 * h₀ ≠ 0 := (mul_pos (sq_pos_of_pos hθ) hh₀).ne'
  have hprod : -(deriv^[3] h_fp t_star) * (θ ^ 2 * h₀) =
      v_star * (((1 - θ) / θ) * g + A_tilde * v_star + B_tilde * v_star ^ 2) := by
    field_simp at hdres_term ⊢; linarith
  exact ⟨by rw [hddh_term]; ring,
    by rw [← mul_div_cancel_right₀ (-(deriv^[3] h_fp t_star)) hθ2h₀_ne, hprod]; ring⟩

/-- Unified endpoint acceleration and jerk theorem on `[0, t_star]` for any monotonically draining
`C^3` solution (`∀ t ∈ Set.Icc 0 t_star, deriv h_fp t ≤ 0`) of the porous exfiltration ODE. -/
theorem case5_endpoint_accel_and_jerk_limits {g h₀ θ A_tilde B_tilde t_star : ℝ} {h_fp : ℝ → ℝ}
    (ht_star : 0 < t_star) (hh₀ : 0 < h₀) (hθ : 0 < θ) (h_smooth : ContDiff ℝ 3 h_fp)
    (h_mono : ∀ t ∈ Set.Icc 0 t_star, deriv h_fp t ≤ 0)
    (h_ode : ∀ t ∈ Set.Icc 0 t_star, case5NonlinearODEResidual g h₀ θ A_tilde B_tilde
      (h_fp t) (deriv h_fp t) (deriv^[2] h_fp t) = 0)
    (hh_init : h_fp 0 = h₀) (hdh_init : deriv h_fp 0 = 0) (hh_term : h_fp t_star = 0) :
    let v_star := -deriv h_fp t_star;
    -(deriv^[2] h_fp 0) = g ∧ -(deriv^[3] h_fp 0) = -A_tilde * g ∧
      -(deriv^[2] h_fp t_star) = g / θ ∧
      -(deriv^[3] h_fp t_star) = (v_star / (θ ^ 2 * h₀)) *
        (((1 - θ) / θ) * g + A_tilde * v_star + B_tilde * v_star ^ 2) := by
  dsimp only
  obtain ⟨hacc0, hjerk0⟩ := case5_initial_accel_and_jerk ht_star hh₀ h_smooth h_ode hh_init hdh_init
  obtain ⟨hacct, hjerkt⟩ := case5_terminal_accel_and_jerk ht_star hh₀ hθ h_smooth h_ode hh_term
    (h_mono t_star ⟨ht_star.le, le_rfl⟩)
  exact ⟨hacc0, hjerk0, hacct, hjerkt⟩

/-- Stiff acceleration surge (`g < g / θ`) and jerk sign reversal (`-A_tilde * g < 0 < j_fp(t*)`)
for porous exfiltration when `0 < θ < 1`, `0 < g`, `0 < A_tilde`, `0 ≤ B_tilde`, and
`deriv h_fp t_star < 0`. -/
theorem case5_stiff_accel_surge_and_jerk_sign_reversal {g h₀ θ A_tilde B_tilde t_star : ℝ}
    {h_fp : ℝ → ℝ} (ht_star : 0 < t_star) (hh₀ : 0 < h₀) (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hg : 0 < g) (hA : 0 < A_tilde) (hB : 0 ≤ B_tilde) (h_smooth : ContDiff ℝ 3 h_fp)
    (h_ode : ∀ t ∈ Set.Icc 0 t_star, case5NonlinearODEResidual g h₀ θ A_tilde B_tilde
      (h_fp t) (deriv h_fp t) (deriv^[2] h_fp t) = 0)
    (hh_init : h_fp 0 = h₀) (hdh_init : deriv h_fp 0 = 0)
    (hh_term : h_fp t_star = 0) (hdh_term : deriv h_fp t_star < 0) :
    -(deriv^[2] h_fp 0) < -(deriv^[2] h_fp t_star) ∧
      -(deriv^[3] h_fp 0) < 0 ∧ 0 < -(deriv^[3] h_fp t_star) := by
  obtain ⟨hacc0, hjerk0⟩ := case5_initial_accel_and_jerk ht_star hh₀ h_smooth h_ode hh_init hdh_init
  obtain ⟨hacct, hjerkt⟩ := case5_terminal_accel_and_jerk ht_star hh₀ hθ h_smooth h_ode hh_term
    hdh_term.le
  refine ⟨by rw [hacc0, hacct]; exact (lt_div_iff₀ hθ).mpr (by nlinarith),
    by rw [hjerk0]; linarith [mul_pos hA hg], ?_⟩
  rw [hjerkt]
  have hv : 0 < -deriv h_fp t_star := neg_pos.mpr hdh_term
  exact mul_pos (div_pos hv (mul_pos (sq_pos_of_pos hθ) hh₀))
    (by linarith [mul_pos (div_pos (sub_pos.mpr hθ₁) hθ) hg, mul_nonneg hA.le hv.le,
      mul_nonneg hB (sq_nonneg (-deriv h_fp t_star))])

/-- Smooth trajectory witness `h_fp(t) = h₀ - (1 / 2) g t²` on `[0, √(2 h₀ / g)]` at
`θ = 1, A_tilde = 0, B_tilde = 0`. -/
theorem case5_free_fall_trajectory_witness {g h₀ : ℝ} (hg : 0 < g) (hh₀ : 0 < h₀) :
    let t_star := Real.sqrt (2 * h₀ / g)
    let h_fp : ℝ → ℝ := fun t ↦ h₀ - (1 / 2) * g * t ^ 2
    0 < t_star ∧ ContDiff ℝ 3 h_fp ∧ (∀ t ∈ Set.Icc 0 t_star, deriv h_fp t ≤ 0) ∧
      (∀ t ∈ Set.Icc 0 t_star,
        case5NonlinearODEResidual g h₀ 1 0 0 (h_fp t) (deriv h_fp t) (deriv^[2] h_fp t) = 0) ∧
      h_fp 0 = h₀ ∧ deriv h_fp 0 = 0 ∧ h_fp t_star = 0 := by
  dsimp only
  have harg_pos : 0 < 2 * h₀ / g := div_pos (by linarith) hg
  have hdh_eq : deriv (fun s : ℝ ↦ h₀ - (1 / 2) * g * s ^ 2) = fun t ↦ -g * t := funext fun t ↦
    (((hasDerivAt_const t h₀).fun_sub
      ((hasDerivAt_pow 2 t).const_mul ((1 / 2) * g))).congr_deriv (by ring)).deriv
  have hddh_eq : deriv^[2] (fun s : ℝ ↦ h₀ - (1 / 2) * g * s ^ 2) = fun _ ↦ -g := by
    ext t; change deriv (deriv (fun s : ℝ ↦ h₀ - (1 / 2) * g * s ^ 2)) t = -g
    rw [hdh_eq, ((hasDerivAt_id' t).const_mul (-g)).deriv]; ring
  refine ⟨Real.sqrt_pos.mpr harg_pos, by fun_prop,
    fun t ht ↦ by rw [hdh_eq]; nlinarith [ht.1],
    fun t _ ↦ by rw [hdh_eq, hddh_eq, case5NonlinearODEResidual_def]; ring,
    by ring, by rw [hdh_eq]; ring, ?_⟩
  rw [Real.sq_sqrt harg_pos.le]; field_simp; ring

/-! ### Polynomial Series Solution and Endpoint Benchmark Asymptotics -/

/-- Degree-`r` time-polynomial series ansatz `∑_{k = 0}^r c_k t^k` for `h_fp(t)`. -/
def case5SeriesPoly (r : ℕ) (c : ℕ → ℝ) (t : ℝ) : ℝ := ∑ k ∈ Finset.range (r + 1), c k * t ^ k
/-- Explicit unfolding of `case5SeriesPoly`. -/
lemma case5SeriesPoly_def (r : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    case5SeriesPoly r c t = ∑ k ∈ Finset.range (r + 1), c k * t ^ k := by rfl
@[simp, grind =]
theorem case5SeriesPoly_zero (r : ℕ) (c : ℕ → ℝ) : case5SeriesPoly r c 0 = c 0 := by
  rw [case5SeriesPoly_def, Finset.sum_range_succ']; simp

/-- Every polynomial ansatz `case5SeriesPoly r c` is smooth of arbitrary order `n`. -/
theorem contDiff_case5SeriesPoly (r : ℕ) (c : ℕ → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (case5SeriesPoly r c) := by
  rw [show case5SeriesPoly r c = fun t ↦ ∑ k ∈ Finset.range (r + 1), c k * t ^ k from
    funext (case5SeriesPoly_def r c)]; fun_prop

private lemma hasDerivAt_case5SeriesPoly (r : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (case5SeriesPoly r c)
      (∑ k ∈ Finset.range (r + 1), c k * ((k : ℝ) * t ^ (k - 1))) t := by
  rw [show case5SeriesPoly r c = fun s ↦ ∑ k ∈ Finset.range (r + 1), c k * s ^ k from
    funext (case5SeriesPoly_def r c)]
  exact HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_pow k t).const_mul (c k)

private lemma hasDerivAt_deriv_case5SeriesPoly (r : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (deriv (case5SeriesPoly r c))
      (∑ k ∈ Finset.range (r + 1), c k * ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * t ^ (k - 2)))) t := by
  rw [show deriv (case5SeriesPoly r c) =
    fun s ↦ ∑ k ∈ Finset.range (r + 1), c k * ((k : ℝ) * s ^ (k - 1)) from
      funext fun s ↦ (hasDerivAt_case5SeriesPoly r c s).deriv]
  exact (HasDerivAt.fun_sum fun k _ ↦ ((hasDerivAt_pow (k - 1) t).const_mul (k : ℝ)).const_mul
    (c k)).congr_deriv (by simp only [Nat.sub_sub])

private lemma hasDerivAt_deriv2_case5SeriesPoly (r : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (deriv^[2] (case5SeriesPoly r c))
      (∑ k ∈ Finset.range (r + 1),
        c k * ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * (((k - 2 : ℕ) : ℝ) * t ^ (k - 3))))) t := by
  rw [show deriv^[2] (case5SeriesPoly r c) =
    fun s ↦ ∑ k ∈ Finset.range (r + 1), c k * ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * s ^ (k - 2))) from
      funext fun s ↦ (hasDerivAt_deriv_case5SeriesPoly r c s).deriv]
  exact (HasDerivAt.fun_sum fun k _ ↦
    (((hasDerivAt_pow (k - 2) t).const_mul ((k - 1 : ℕ) : ℝ)).const_mul (k : ℝ)).const_mul
      (c k)).congr_deriv (by simp only [Nat.sub_sub])

private lemma deriv_case5SeriesPoly_zero {r : ℕ} (hr : 1 ≤ r) (c : ℕ → ℝ) :
    deriv (case5SeriesPoly r c) 0 = c 1 := by
  rw [(hasDerivAt_case5SeriesPoly r c 0).deriv, Finset.sum_eq_single 1]
  · simp
  · intro k _ hne; rcases eq_or_ne k 0 with rfl | hk0; · simp
    simp [zero_pow (by omega : k - 1 ≠ 0)]
  · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma iterated_deriv_two_case5SeriesPoly_zero {r : ℕ} (hr : 2 ≤ r) (c : ℕ → ℝ) :
    deriv^[2] (case5SeriesPoly r c) 0 = 2 * c 2 := by
  change deriv (deriv (case5SeriesPoly r c)) 0 = 2 * c 2
  rw [(hasDerivAt_deriv_case5SeriesPoly r c 0).deriv, Finset.sum_eq_single 2]
  · norm_num; ring
  · intro k _ hne; rcases eq_or_ne k 0 with rfl | hk0; · simp
    rcases eq_or_ne k 1 with rfl | hk1; · simp
    simp [zero_pow (by omega : k - 2 ≠ 0)]
  · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma iterated_deriv_three_case5SeriesPoly_zero {r : ℕ} (hr : 3 ≤ r) (c : ℕ → ℝ) :
    deriv^[3] (case5SeriesPoly r c) 0 = 6 * c 3 := by
  change deriv (deriv^[2] (case5SeriesPoly r c)) 0 = 6 * c 3
  rw [(hasDerivAt_deriv2_case5SeriesPoly r c 0).deriv, Finset.sum_eq_single 3]
  · norm_num; ring
  · intro k _ hne; rcases eq_or_ne k 0 with rfl | hk0; · simp
    rcases eq_or_ne k 1 with rfl | hk1; · simp
    rcases eq_or_ne k 2 with rfl | hk2; · simp
    simp [zero_pow (by omega : k - 3 ≠ 0)]
  · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot

/-- Leading Taylor coefficient theorem for `case5SeriesPoly r c` (`3 ≤ r`, `0 < h₀`, `c 0 = h₀`,
`c 1 = 0`): `case5NonlinearODEResidual` and its first time derivative vanish at `t = 0` if and
only if `2 * c 2 = -g` and `6 * c 3 = A_tilde * g`. -/
theorem case5SeriesPoly_leading_coeffs_iff {r : ℕ} {g h₀ θ A_tilde B_tilde : ℝ} {c : ℕ → ℝ}
    (hr : 3 ≤ r) (hh₀ : 0 < h₀) (hc0 : c 0 = h₀) (hc1 : c 1 = 0) :
    (let p := case5SeriesPoly r c
     let res := fun t ↦
       case5NonlinearODEResidual g h₀ θ A_tilde B_tilde (p t) (deriv p t) (deriv^[2] p t)
     res 0 = 0 ∧ deriv res 0 = 0) ↔ 2 * c 2 = -g ∧ 6 * c 3 = A_tilde * g := by
  dsimp only
  have hp0 : case5SeriesPoly r c 0 = h₀ := by simp [hc0]
  have hdp0 : deriv (case5SeriesPoly r c) 0 = 0 := by
    rw [deriv_case5SeriesPoly_zero (by omega) c, hc1]
  have hddp0 := iterated_deriv_two_case5SeriesPoly_zero (by omega : 2 ≤ r) c
  have hdddp0 := iterated_deriv_three_case5SeriesPoly_zero hr c
  obtain ⟨hd0, hd1, hd2⟩ := contDiff_three_hasDerivAt_chain (contDiff_case5SeriesPoly r c) 0
  have hd_res := (hasDerivAt_case5Residual_along
    (g := g) (h₀ := h₀) (θ := θ) (A_tilde := A_tilde) (B_tilde := B_tilde) hd0 hd1 hd2).deriv
  have hres0_eval : case5NonlinearODEResidual g h₀ θ A_tilde B_tilde
      (case5SeriesPoly r c 0) (deriv (case5SeriesPoly r c) 0)
      (deriv^[2] (case5SeriesPoly r c) 0) = h₀ * (g + 2 * c 2) := by
    rw [hp0, hdp0, hddp0, case5NonlinearODEResidual_initial_rest]
  have hdres0_eval : deriv (fun t ↦ case5NonlinearODEResidual g h₀ θ A_tilde B_tilde
      (case5SeriesPoly r c t) (deriv (case5SeriesPoly r c) t)
      (deriv^[2] (case5SeriesPoly r c) t)) 0 = h₀ * (6 * c 3 + A_tilde * (2 * c 2)) := by
    rw [hd_res, hp0, hdp0, hddp0, hdddp0]
    simp only [abs_zero, mul_zero, add_zero, sub_self, zero_mul, zero_add]
  rw [hres0_eval, hdres0_eval]
  constructor
  · rintro ⟨h1, h2⟩
    have hc2 : 2 * c 2 = -g := by linarith [(mul_eq_zero.mp h1).resolve_left hh₀.ne']
    have hsum : 6 * c 3 + A_tilde * (2 * c 2) = 0 := (mul_eq_zero.mp h2).resolve_left hh₀.ne'
    rw [hc2] at hsum; exact ⟨hc2, by linarith⟩
  · rintro ⟨hc2, hc3⟩; exact ⟨by rw [hc2]; ring, by rw [hc2, hc3]; ring⟩

/-- Exact rational verification of the porous exfiltration endpoint acceleration and jerk limits
for `h₀ = 3 / 10`, `θ = 1 / 2`, `K = 1 / 10`, `g = 981 / 100`, and `A_tilde = 981 / 20`. -/
theorem case5_table5_benchmark_limits {B_tilde t_star : ℝ} {h_fp : ℝ → ℝ}
    (ht_star : 0 < t_star) (h_smooth : ContDiff ℝ 3 h_fp)
    (h_mono : ∀ t ∈ Set.Icc 0 t_star, deriv h_fp t ≤ 0)
    (h_ode : ∀ t ∈ Set.Icc 0 t_star, case5NonlinearODEResidual (981 / 100) (3 / 10) (1 / 2)
      ((1 / 2) * (981 / 100) / (1 / 10)) B_tilde (h_fp t) (deriv h_fp t) (deriv^[2] h_fp t) = 0)
    (hh_init : h_fp 0 = 3 / 10) (hdh_init : deriv h_fp 0 = 0) (hh_term : h_fp t_star = 0) :
    let v_star := -deriv h_fp t_star
    (1 / 2 : ℝ) * (981 / 100) / (1 / 10) = 981 / 20 ∧ -(deriv^[2] h_fp 0) = 981 / 100 ∧
      -(deriv^[3] h_fp 0) = -962361 / 2000 ∧ -(deriv^[2] h_fp t_star) = 981 / 50 ∧
      -(deriv^[3] h_fp t_star) =
        (40 / 3) * v_star * (981 / 100 + (981 / 20) * v_star + B_tilde * v_star ^ 2) := by
  dsimp only
  obtain ⟨hacc0, hjerk0, hacct, hjerkt⟩ :=
    case5_endpoint_accel_and_jerk_limits (g := 981 / 100) (h₀ := 3 / 10) (θ := 1 / 2)
      (A_tilde := (1 / 2) * (981 / 100) / (1 / 10)) (B_tilde := B_tilde)
      ht_star (by norm_num) (by norm_num) h_smooth h_mono h_ode hh_init hdh_init hh_term
  exact ⟨by norm_num, hacc0, by rw [hjerk0]; norm_num, by rw [hacct]; norm_num,
    by rw [hjerkt]; ring⟩

/-- Explicit degree-`r` (`3 ≤ r`) polynomial series benchmark witness at `h₀ = 3 / 10`,
`θ = 1 / 2`, `K = 1 / 10`, `g = 981 / 100`, `A_tilde = 981 / 20`. -/
theorem case5_table5_series_benchmark {r : ℕ} {c : ℕ → ℝ} (hr : 3 ≤ r) (B_tilde : ℝ)
    (hc0 : c 0 = 3 / 10) (hc1 : c 1 = 0) (hc2 : c 2 = -981 / 200) (hc3 : c 3 = 320787 / 4000) :
    let p := case5SeriesPoly r c
    let res := fun t ↦ case5NonlinearODEResidual (981 / 100) (3 / 10) (1 / 2) (981 / 20) B_tilde
      (p t) (deriv p t) (deriv^[2] p t)
    res 0 = 0 ∧ deriv res 0 = 0 ∧ -(deriv^[2] p 0) = 981 / 100 ∧
      -(deriv^[3] p 0) = -962361 / 2000 := by
  dsimp only
  have hres := (case5SeriesPoly_leading_coeffs_iff (r := r) (g := 981 / 100) (h₀ := 3 / 10)
    (θ := 1 / 2) (A_tilde := 981 / 20) (B_tilde := B_tilde) hr (by norm_num) hc0 hc1).mpr
      (by rw [hc2, hc3]; norm_num)
  exact ⟨hres.1, hres.2,
    by rw [iterated_deriv_two_case5SeriesPoly_zero (by omega) c, hc2]; norm_num,
    by rw [iterated_deriv_three_case5SeriesPoly_zero hr c, hc3]; norm_num⟩

end Papers.arxiv_2402_11719
end
end
