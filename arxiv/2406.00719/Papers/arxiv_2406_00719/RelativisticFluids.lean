module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinrich Freistuhler, "Linear Degeneracy in
   a Class of Nonlinear Second-Order Hyperbolic Systems", arXiv:2406.00719 (v1),
   https://arxiv.org/abs/2406.00719. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00719.DissipativeFluids

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Relativistic Pure-Radiation Viscous Fluid Dynamics in $1+3$ Dimensions

Instantiates `FirstOrderDissipativeSystem 3 4` on $(1+3)$-dimensional Minkowski spacetime
($d = 3, n = 4$) for causal dissipative relativistic pure-radiation hydrodynamics, illustrating
Corollary 1 of Heinrich Freistühler, *Linear Degeneracy in a Class of Nonlinear Second-Order
Hyperbolic Systems* (`arXiv:2406.00719v1`).

On the open subsonic future timelike Godunov cone $\{\psi \in \mathbb{R}^4 : \psi^0 > 0,\;
|\boldsymbol{\psi}|^2 < \tfrac{1}{4}(\psi^0)^2\}$, $\theta = ((\psi^0)^2 - |\boldsymbol{\psi}|^2)
^{-1/2}$ defines the Minkowski four-velocity $u^\alpha = \theta \psi^\alpha$
($\eta_{\alpha\beta} u^\alpha u^\beta = -1$), energy density $\rho = \theta^4$, pressure
$p = \tfrac{1}{3}\rho$, and conformally traceless Euler tensor $T_0^{\alpha\beta} =
\tfrac{1}{3}\rho (4 u^\alpha u^\beta + \eta^{\alpha\beta})$. Coupling $T_0^{\alpha\beta}$ to
Lorentz-covariant acoustic ($c_s = 1/\sqrt{3}$), repeated shear ($c_{\mathrm{sh}} = 1/\sqrt{2}$,
$\nu = 2$), and luminal ($c = 1$) dissipation cones yields a pointwise semi-strictly definitely
hyperbolic system with multiplicity profile $\{1, 1, 2, 2, 1, 1\}$ whose boosted $\nu = 2$ shear
mode is $C^\infty$ smooth, state-dependent, and linearly degenerate.

## Main declarations

- `minkowskiEta`, `pureRadiationDomain`, `isOpen_pureRadiationDomain`, `godunovLorentzSq`,
  `radiationTemp`, `radiationEnergyDensity`, `radiationPressure`, `radiationFourVelocity`,
  `minkowski_norm_radiationFourVelocity`, `spatial_sq_radiationFourVelocity_lt`,
  `pureRadiationEulerTensor`, `isSymm_pureRadiationEulerTensor`,
  `trace_pureRadiationEulerTensor_eq_zero`.
- `radiationModeSpeedSq`, `relativisticPureRadiationFluid`,
  `isPointwiseSSDH_relativisticPureRadiationFluid`, `relativisticShearModeLam`,
  `relativisticShearModeSpace`, `isSmoothQuasiModeOn_relativisticShearMode`,
  `isLinearlyDegenerate_relativisticShearMode`, `relativisticShearModeLam_nonconstant`.

## Source correspondence

- `main.tex` (`arXiv:2406.00719v1`): Corollary 1
  (`main.tex:441-444`) instantiated on $(1+3)$-dimensional causal dissipative relativistic
  pure-radiation hydrodynamics (`[FT14, FT17, FT18, BDN18, BDN19, FS24]`).
-/

public section

namespace Papers.arxiv_2406_00719

open Matrix Polynomial
open scoped ContDiff

/-! ### Minkowski Metric, Godunov Cone, and Pure-Radiation Thermodynamics -/

/-- Minkowski metric $\eta = \mathrm{diag}(-1, 1, 1, 1)$ on $\mathbb{R}^{1+3}$. -/
def minkowskiEta : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-1, 1, 1, 1]

lemma minkowskiEta_def : minkowskiEta = Matrix.diagonal ![-1, 1, 1, 1] := by rfl

@[simp] lemma minkowskiEta_apply_eq (α : Fin 4) :
    minkowskiEta α α = (![-1, 1, 1, 1] : Fin 4 → ℝ) α := by simp [minkowskiEta]

lemma minkowskiEta_apply_ne {α β : Fin 4} (h : α ≠ β) : minkowskiEta α β = 0 := by
  simp [minkowskiEta, h]

/-- Open subsonic future timelike cone in Godunov state space $\mathbb{R}^4$:
$\psi^0 > 0$ and $(\psi^1)^2 + (\psi^2)^2 + (\psi^3)^2 < \tfrac{1}{4} (\psi^0)^2$. -/
def pureRadiationDomain : Set (Fin 4 → ℝ) :=
  {ψ | 0 < ψ 0 ∧ ψ 1 ^ 2 + ψ 2 ^ 2 + ψ 3 ^ 2 < (1 / 4 : ℝ) * ψ 0 ^ 2}

@[simp] lemma mem_pureRadiationDomain_iff {ψ : Fin 4 → ℝ} :
    ψ ∈ pureRadiationDomain ↔ 0 < ψ 0 ∧ ψ 1 ^ 2 + ψ 2 ^ 2 + ψ 3 ^ 2 < (1 / 4 : ℝ) * ψ 0 ^ 2 :=
  Iff.rfl

/-- Openness of the subsonic future timelike Godunov cone `pureRadiationDomain`. -/
lemma isOpen_pureRadiationDomain : IsOpen pureRadiationDomain :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt (((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2) |>.add
      ((continuous_apply 3).pow 2)) (continuous_const.mul ((continuous_apply 0).pow 2)))

/-- Positive Lorentz invariant $(\psi^0)^2 - ((\psi^1)^2 + (\psi^2)^2 + (\psi^3)^2)$ of $\psi$. -/
def godunovLorentzSq (ψ : Fin 4 → ℝ) : ℝ := ψ 0 ^ 2 - (ψ 1 ^ 2 + ψ 2 ^ 2 + ψ 3 ^ 2)

@[simp] lemma godunovLorentzSq_apply (ψ : Fin 4 → ℝ) :
    godunovLorentzSq ψ = ψ 0 ^ 2 - (ψ 1 ^ 2 + ψ 2 ^ 2 + ψ 3 ^ 2) := by rfl

/-- Strict positivity of `godunovLorentzSq` on `pureRadiationDomain`. -/
lemma godunovLorentzSq_pos {ψ : Fin 4 → ℝ} (hψ : ψ ∈ pureRadiationDomain) :
    0 < godunovLorentzSq ψ := by
  rcases hψ with ⟨h0, hsp⟩; have := sq_pos_of_pos h0; rw [godunovLorentzSq_apply]; linarith

/-- Temperature $\theta(\psi) = ((\psi^0)^2 - |\boldsymbol{\psi}|^2)^{-1/2}$ of the pure-radiation
fluid. -/
noncomputable def radiationTemp (ψ : Fin 4 → ℝ) : ℝ := (Real.sqrt (godunovLorentzSq ψ))⁻¹

@[simp] lemma radiationTemp_apply (ψ : Fin 4 → ℝ) :
    radiationTemp ψ = (Real.sqrt (godunovLorentzSq ψ))⁻¹ := by rfl

/-- Strict positivity of the fluid temperature `radiationTemp` on `pureRadiationDomain`. -/
lemma radiationTemp_pos {ψ : Fin 4 → ℝ} (hψ : ψ ∈ pureRadiationDomain) : 0 < radiationTemp ψ :=
  inv_pos.mpr (Real.sqrt_pos.mpr (godunovLorentzSq_pos hψ))

private lemma radiationTemp_sq_mul_godunovLorentzSq {ψ : Fin 4 → ℝ}
    (hψ : ψ ∈ pureRadiationDomain) : radiationTemp ψ ^ 2 * godunovLorentzSq ψ = 1 := by
  have hg := godunovLorentzSq_pos hψ
  rw [radiationTemp_apply, inv_pow, Real.sq_sqrt hg.le, inv_mul_cancel₀ hg.ne']

/-- Stefan-Boltzmann energy density $\rho(\psi) = \theta(\psi)^4$ of a pure-radiation fluid. -/
noncomputable def radiationEnergyDensity (ψ : Fin 4 → ℝ) : ℝ := radiationTemp ψ ^ 4
@[simp] lemma radiationEnergyDensity_apply (ψ : Fin 4 → ℝ) :
    radiationEnergyDensity ψ = radiationTemp ψ ^ 4 := by rfl

/-- Relativistic pure-radiation pressure $p(\psi) = \tfrac{1}{3} \rho(\psi)$. -/
noncomputable def radiationPressure (ψ : Fin 4 → ℝ) : ℝ := (1 / 3 : ℝ) * radiationEnergyDensity ψ
@[simp] lemma radiationPressure_apply (ψ : Fin 4 → ℝ) :
    radiationPressure ψ = (1 / 3 : ℝ) * radiationEnergyDensity ψ := by rfl

/-- Fluid four-velocity $u^\alpha(\psi) = \theta(\psi) \psi^\alpha$. -/
noncomputable def radiationFourVelocity (ψ : Fin 4 → ℝ) (α : Fin 4) : ℝ := radiationTemp ψ * ψ α
@[simp] lemma radiationFourVelocity_apply (ψ : Fin 4 → ℝ) (α : Fin 4) :
    radiationFourVelocity ψ α = radiationTemp ψ * ψ α := by rfl

/-- Minkowski unit-timelike normalization $\eta_{\alpha\beta} u^\alpha u^\beta = -1$ of
`radiationFourVelocity` on `pureRadiationDomain`. -/
theorem minkowski_norm_radiationFourVelocity {ψ : Fin 4 → ℝ} (hψ : ψ ∈ pureRadiationDomain) :
    -(radiationFourVelocity ψ 0) ^ 2 + (radiationFourVelocity ψ 1) ^ 2 +
      (radiationFourVelocity ψ 2) ^ 2 + (radiationFourVelocity ψ 3) ^ 2 = -1 := by
  have hnorm := radiationTemp_sq_mul_godunovLorentzSq hψ
  simp only [radiationFourVelocity_apply]; rw [godunovLorentzSq_apply] at hnorm
  linarith [show -(radiationTemp ψ * ψ 0) ^ 2 + (radiationTemp ψ * ψ 1) ^ 2 +
      (radiationTemp ψ * ψ 2) ^ 2 + (radiationTemp ψ * ψ 3) ^ 2 =
      -(radiationTemp ψ ^ 2 * (ψ 0 ^ 2 - (ψ 1 ^ 2 + ψ 2 ^ 2 + ψ 3 ^ 2))) by ring]

/-- Subsonic spatial velocity bound $(u^1)^2 + (u^2)^2 + (u^3)^2 < \tfrac{1}{3}$ on
`pureRadiationDomain`. -/
theorem spatial_sq_radiationFourVelocity_lt {ψ : Fin 4 → ℝ} (hψ : ψ ∈ pureRadiationDomain) :
    (radiationFourVelocity ψ 1) ^ 2 + (radiationFourVelocity ψ 2) ^ 2 +
      (radiationFourVelocity ψ 3) ^ 2 < 1 / 3 := by
  have hnorm := radiationTemp_sq_mul_godunovLorentzSq hψ
  have hθ2 : 0 < radiationTemp ψ ^ 2 := sq_pos_of_pos (radiationTemp_pos hψ)
  rcases hψ with ⟨h0, hsp⟩
  have hmul := mul_lt_mul_of_pos_left (show 3 * (ψ 1 ^ 2 + ψ 2 ^ 2 + ψ 3 ^ 2) <
      godunovLorentzSq ψ by have := sq_pos_of_pos h0; rw [godunovLorentzSq_apply]; linarith) hθ2
  rw [hnorm] at hmul; simp only [radiationFourVelocity_apply]
  linarith [show (radiationTemp ψ * ψ 1) ^ 2 + (radiationTemp ψ * ψ 2) ^ 2 +
      (radiationTemp ψ * ψ 3) ^ 2 = radiationTemp ψ ^ 2 * (ψ 1 ^ 2 + ψ 2 ^ 2 + ψ 3 ^ 2) by ring]

/-! ### Ideal Pure-Radiation Euler Stress-Energy Tensor -/

/-- Ideal pure-radiation Euler stress-energy tensor
$T_0^{\alpha\beta}(\psi) = \tfrac{1}{3}\rho(\psi)(4 u^\alpha u^\beta + \eta^{\alpha\beta})$. -/
noncomputable def pureRadiationEulerTensor (ψ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun α β ↦ (1 / 3 : ℝ) * radiationEnergyDensity ψ *
    (4 * radiationFourVelocity ψ α * radiationFourVelocity ψ β + minkowskiEta α β)

@[simp] lemma pureRadiationEulerTensor_apply (ψ : Fin 4 → ℝ) (α β : Fin 4) :
    pureRadiationEulerTensor ψ α β = (1 / 3 : ℝ) * radiationEnergyDensity ψ *
      (4 * radiationFourVelocity ψ α * radiationFourVelocity ψ β + minkowskiEta α β) := by rfl

/-- Relativistic enthalpy decomposition $T_0^{\alpha\beta} = (\rho + p) u^\alpha u^\beta +
p \eta^{\alpha\beta}$ with $p = \tfrac{1}{3}\rho$. -/
lemma pureRadiationEulerTensor_eq_enthalpy (ψ : Fin 4 → ℝ) (α β : Fin 4) :
    pureRadiationEulerTensor ψ α β =
      (radiationEnergyDensity ψ + radiationPressure ψ) *
        radiationFourVelocity ψ α * radiationFourVelocity ψ β +
      radiationPressure ψ * minkowskiEta α β := by
  simp only [pureRadiationEulerTensor_apply, radiationPressure_apply]; ring

/-- Symmetry $(T_0)^{\alpha\beta} = (T_0)^{\beta\alpha}$ of `pureRadiationEulerTensor`. -/
theorem isSymm_pureRadiationEulerTensor (ψ : Fin 4 → ℝ) : (pureRadiationEulerTensor ψ).IsSymm := by
  ext α β; simp only [Matrix.transpose_apply, pureRadiationEulerTensor_apply]
  by_cases h : α = β
  · subst h; rfl
  · rw [minkowskiEta_apply_ne (Ne.symm h), minkowskiEta_apply_ne h]; ring

/-- Conformal tracelessness $\eta_{\alpha\beta} T_0^{\alpha\beta}(\psi) = 0$ on
`pureRadiationDomain`. -/
theorem trace_pureRadiationEulerTensor_eq_zero {ψ : Fin 4 → ℝ} (hψ : ψ ∈ pureRadiationDomain) :
    ∑ α : Fin 4, ∑ β : Fin 4, minkowskiEta α β * pureRadiationEulerTensor ψ α β = 0 := by
  have hnorm := minkowski_norm_radiationFourVelocity hψ
  set u := radiationFourVelocity ψ
  simp only [minkowskiEta_def, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Fin.sum_univ_four, Fin.isValue, pureRadiationEulerTensor_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have halg : -1 * (1 / 3 * radiationEnergyDensity ψ * (4 * u 0 * u 0 + -1)) +
      1 * (1 / 3 * radiationEnergyDensity ψ * (4 * u 1 * u 1 + 1)) +
      1 * (1 / 3 * radiationEnergyDensity ψ * (4 * u 2 * u 2 + 1)) +
      1 * (1 / 3 * radiationEnergyDensity ψ * (4 * u 3 * u 3 + 1)) =
      (4 / 3 : ℝ) * radiationEnergyDensity ψ *
        ((-u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) + 1) := by ring
  rw [halg, hnorm]; ring

/-! ### Causal Dissipative Relativistic Pure-Radiation Fluid System -/

/-- Squared rest-frame propagation speeds $(1/3, 1/2, 1/2, 1)$ for the acoustic, repeated
transverse shear ($\nu = 2$), and luminal dissipation cones. -/
noncomputable def radiationModeSpeedSq : Fin 4 → ℝ := ![1 / 3, 1 / 2, 1 / 2, 1]

lemma radiationModeSpeedSq_bounds (α : Fin 4) :
    (1 / 3 : ℝ) ≤ radiationModeSpeedSq α ∧ radiationModeSpeedSq α ≤ 1 := by
  fin_cases α <;> simp [radiationModeSpeedSq] <;> norm_num

/-- Divergence-form first-order causal dissipative relativistic pure-radiation fluid system on
$(1+3)$-dimensional Minkowski spacetime ($d = 3, n = 4$). -/
noncomputable def relativisticPureRadiationFluid : FirstOrderDissipativeSystem 3 4 where
  Udom := pureRadiationDomain
  F0 ψ α := pureRadiationEulerTensor ψ α 0
  Fk ψ k α := pureRadiationEulerTensor ψ α k.succ
  B00 ψ := Matrix.diagonal fun α ↦
    -((1 - radiationModeSpeedSq α) * radiationFourVelocity ψ 0 ^ 2 + radiationModeSpeedSq α)
  D0j ψ j := Matrix.diagonal fun α ↦
    -((1 - radiationModeSpeedSq α) * radiationFourVelocity ψ 0 * radiationFourVelocity ψ j.succ)
  Dk0 ψ k := Matrix.diagonal fun α ↦
    -((1 - radiationModeSpeedSq α) * radiationFourVelocity ψ 0 * radiationFourVelocity ψ k.succ)
  B ψ j k := Matrix.diagonal fun α ↦
    (if j = k then radiationModeSpeedSq α else 0) -
      (1 - radiationModeSpeedSq α) * radiationFourVelocity ψ j.succ *
        radiationFourVelocity ψ k.succ
  G _ := 0

@[simp] lemma relativisticPureRadiationFluid_Udom :
    relativisticPureRadiationFluid.Udom = pureRadiationDomain := by rfl

/-! ### Pointwise Semi-Strict Definite Hyperbolicity on $\mathbb{R}^{1+3}$ -/

private lemma sphere_fin3_sq_sum_eq_one
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 = 1 := by
  have hnorm : ‖ξ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hξ
  have hs := EuclideanSpace.norm_sq_eq ξ
  rw [hnorm, one_pow, Fin.sum_univ_three] at hs
  simpa [Real.norm_eq_abs, sq_abs, add_assoc] using hs.symm

private def lorentzSpatialDot (u : Fin 4 → ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  u 1 * ξ 0 + u 2 * ξ 1 + u 3 * ξ 2

private lemma lorentzSpatialDot_sq_le (u : Fin 4 → ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    lorentzSpatialDot u ξ ^ 2 ≤
      (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) := by
  have hlag : (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) -
      lorentzSpatialDot u ξ ^ 2 = (u 1 * ξ 1 - u 2 * ξ 0) ^ 2 +
      (u 1 * ξ 2 - u 3 * ξ 0) ^ 2 + (u 2 * ξ 2 - u 3 * ξ 1) ^ 2 := by
    simp only [lorentzSpatialDot]; ring
  linarith [show 0 ≤ (u 1 * ξ 1 - u 2 * ξ 0) ^ 2 + (u 1 * ξ 2 - u 3 * ξ 0) ^ 2 +
      (u 2 * ξ 2 - u 3 * ξ 1) ^ 2 by positivity]

private lemma lorentzSpatialDot_sq_lt_third {ψ : Fin 4 → ℝ} (hψ : ψ ∈ pureRadiationDomain)
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    lorentzSpatialDot (radiationFourVelocity ψ) ξ ^ 2 < 1 / 3 := by
  have hle := lorentzSpatialDot_sq_le (radiationFourVelocity ψ) ξ
  rw [sphere_fin3_sq_sum_eq_one hξ, mul_one] at hle
  exact lt_of_le_of_lt hle (spatial_sq_radiationFourVelocity_lt hψ)

private def lorentzWaveA (u : Fin 4 → ℝ) (s : ℝ) : ℝ := (1 - s) * u 0 ^ 2 + s
private def lorentzWaveB (u : Fin 4 → ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) (s : ℝ) : ℝ :=
  -2 * (1 - s) * u 0 * lorentzSpatialDot u ξ
private def lorentzWaveC (u : Fin 4 → ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) (s : ℝ) : ℝ :=
  s - (1 - s) * lorentzSpatialDot u ξ ^ 2
private noncomputable def lorentzWavePoly (u : Fin 4 → ℝ) (ξ : EuclideanSpace ℝ (Fin 3))
    (s : ℝ) : Polynomial ℝ :=
  negQuadPoly (lorentzWaveA u s) (lorentzWaveB u ξ s) (lorentzWaveC u ξ s)
private noncomputable def lorentzPosRoot (u : Fin 4 → ℝ) (ξ : EuclideanSpace ℝ (Fin 3))
    (s : ℝ) : ℝ :=
  (lorentzWaveB u ξ s + √(lorentzWaveB u ξ s ^ 2 + 4 * lorentzWaveA u s * lorentzWaveC u ξ s)) /
    (2 * lorentzWaveA u s)
private noncomputable def lorentzNegRoot (u : Fin 4 → ℝ) (ξ : EuclideanSpace ℝ (Fin 3))
    (s : ℝ) : ℝ :=
  (lorentzWaveB u ξ s - √(lorentzWaveB u ξ s ^ 2 + 4 * lorentzWaveA u s * lorentzWaveC u ξ s)) /
    (2 * lorentzWaveA u s)

private lemma lorentzWaveA_pos (u : Fin 4 → ℝ) (s : ℝ) (hs_lo : 1 / 3 ≤ s) (hs_hi : s ≤ 1) :
    0 < lorentzWaveA u s := by rw [lorentzWaveA]; nlinarith [sq_nonneg (u 0), hs_lo, hs_hi]

private lemma lorentzWaveC_pos {ψ : Fin 4 → ℝ} (hψ : ψ ∈ pureRadiationDomain)
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (s : ℝ) (hs_lo : 1 / 3 ≤ s) : 0 < lorentzWaveC (radiationFourVelocity ψ) ξ s := by
  rw [lorentzWaveC]
  nlinarith [lorentzSpatialDot_sq_lt_third hψ hξ,
    sq_nonneg (lorentzSpatialDot (radiationFourVelocity ψ) ξ), hs_lo]

private lemma lorentzWavePoly_props {ψ : Fin 4 → ℝ} (hψ : ψ ∈ pureRadiationDomain)
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (s : ℝ) (hs_lo : 1 / 3 ≤ s) (hs_hi : s ≤ 1) :
    let q := lorentzWavePoly (radiationFourVelocity ψ) ξ s
    q ≠ 0 ∧ q.natDegree = 2 ∧ q.Splits ∧ q.eval 0 ≠ 0 ∧
      q.roots = {lorentzPosRoot (radiationFourVelocity ψ) ξ s,
        lorentzNegRoot (radiationFourVelocity ψ) ξ s} ∧
      lorentzPosRoot (radiationFourVelocity ψ) ξ s ≠
        lorentzNegRoot (radiationFourVelocity ψ) ξ s ∧
      q.IsRoot (lorentzPosRoot (radiationFourVelocity ψ) ξ s) ∧
      q.IsRoot (lorentzNegRoot (radiationFourVelocity ψ) ξ s) := by
  intro q
  have ha := lorentzWaveA_pos (radiationFourVelocity ψ) s hs_lo hs_hi
  have hc := lorentzWaveC_pos hψ hξ s hs_lo
  have hne : q ≠ 0 := negQuadPoly_ne_zero hc
  have hr : q.roots = {lorentzPosRoot (radiationFourVelocity ψ) ξ s,
      lorentzNegRoot (radiationFourVelocity ψ) ξ s} := negQuadPoly_roots ha hc
  refine ⟨hne, negQuadPoly_natDegree ha hc, negQuadPoly_splits ha hc,
    by simp [q, lorentzWavePoly, hc.ne'], hr, negQuadPoly_roots_ne ha hc, ?_, ?_⟩ <;>
    (rw [← Polynomial.mem_roots hne, hr]; simp)

private lemma eval_lorentzWavePoly (u : Fin 4 → ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) (s x : ℝ) :
    (lorentzWavePoly u ξ s).eval x = -(u 0 * x + lorentzSpatialDot u ξ) ^ 2 +
      s * ((u 0 * x + lorentzSpatialDot u ξ) ^ 2 - x ^ 2 + 1) := by
  simp only [lorentzWavePoly, eval_negQuadPoly, lorentzWaveA, lorentzWaveB, lorentzWaveC]; ring

private lemma lorentzWavePoly_roots_disjoint {ψ : Fin 4 → ℝ} (hψ : ψ ∈ pureRadiationDomain)
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {s₁ s₂ : ℝ} (hs : s₁ ≠ s₂) {r₁ r₂ : ℝ}
    (hr₁ : (lorentzWavePoly (radiationFourVelocity ψ) ξ s₁).IsRoot r₁)
    (hr₂ : (lorentzWavePoly (radiationFourVelocity ψ) ξ s₂).IsRoot r₂) : r₁ ≠ r₂ := by
  intro heq; subst heq; set u := radiationFourVelocity ψ
  rw [Polynomial.IsRoot, eval_lorentzWavePoly] at hr₁ hr₂
  have hsub : (s₁ - s₂) * ((u 0 * r₁ + lorentzSpatialDot u ξ) ^ 2 - r₁ ^ 2 + 1) = 0 := by linarith
  have hcone := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hs)
  rw [hcone, mul_zero, add_zero, neg_eq_zero] at hr₁
  have horth : u 0 * r₁ + lorentzSpatialDot u ξ = 0 := sq_eq_zero_iff.mp hr₁
  have hr1_sq : r₁ ^ 2 = 1 := by linarith
  have hdot_sq : lorentzSpatialDot u ξ ^ 2 = u 0 ^ 2 := by
    have hdot_eq : lorentzSpatialDot u ξ = -(u 0 * r₁) := by linarith
    calc lorentzSpatialDot u ξ ^ 2 = u 0 ^ 2 * r₁ ^ 2 := by rw [hdot_eq]; ring
      _ = u 0 ^ 2 := by rw [hr1_sq, mul_one]
  have hle := lorentzSpatialDot_sq_le u ξ
  rw [sphere_fin3_sq_sum_eq_one hξ, mul_one, hdot_sq] at hle
  linarith [minkowski_norm_radiationFourVelocity hψ]

private lemma relativisticPureRadiationFluid_BMat (ψ : Fin 4 → ℝ)
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (relativisticPureRadiationFluid.toQuasisemilinear.freeze ψ).BMat ξ =
      Matrix.diagonal fun α ↦
        lorentzWaveC (radiationFourVelocity ψ) ξ (radiationModeSpeedSq α) := by
  have hsq := sphere_fin3_sq_sum_eq_one hξ
  have h2 : (2 : Fin 3).succ = 3 := rfl
  ext α β; rw [LinearSecondOrderSystem.BMat_apply]
  by_cases h : α = β
  · subst h
    simp only [QuasisemilinearSecondOrderSystem.freeze_B,
      FirstOrderDissipativeSystem.toQuasisemilinear_B, relativisticPureRadiationFluid,
      Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
      smul_eq_mul, ↓reduceIte, Fin.isValue, Fin.reduceEq, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, h2, lorentzWaveC, lorentzSpatialDot]
    calc _ = radiationModeSpeedSq α * (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) -
        (1 - radiationModeSpeedSq α) *
          (radiationFourVelocity ψ 1 * ξ 0 + radiationFourVelocity ψ 2 * ξ 1 +
            radiationFourVelocity ψ 3 * ξ 2) ^ 2 := by ring
      _ = _ := by rw [hsq, mul_one]
  · simp [Matrix.sum_apply, relativisticPureRadiationFluid, Matrix.diagonal_apply_ne _ h]

private lemma relativisticPureRadiationFluid_CMat (ψ : Fin 4 → ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    (relativisticPureRadiationFluid.toQuasisemilinear.freeze ψ).CMat ξ =
      Matrix.diagonal fun α ↦
        lorentzWaveB (radiationFourVelocity ψ) ξ (radiationModeSpeedSq α) := by
  have h2 : (2 : Fin 3).succ = 3 := rfl
  ext α β; rw [LinearSecondOrderSystem.CMat_apply]
  by_cases h : α = β
  · subst h
    simp only [QuasisemilinearSecondOrderSystem.freeze_C,
      FirstOrderDissipativeSystem.toQuasisemilinear_C, relativisticPureRadiationFluid,
      Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
      smul_eq_mul, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h2, lorentzWaveB,
      lorentzSpatialDot]; ring
  · simp [Matrix.sum_apply, relativisticPureRadiationFluid, Matrix.diagonal_apply_ne _ h]

private lemma relativisticPureRadiationFluid_pencil (ψ : Fin 4 → ℝ) (ξ₀ : ℝ)
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (relativisticPureRadiationFluid.toQuasisemilinear.freeze ψ).pencil ξ₀ ξ =
      Matrix.diagonal fun α ↦
        (lorentzWavePoly (radiationFourVelocity ψ) ξ (radiationModeSpeedSq α)).eval ξ₀ := by
  rw [LinearSecondOrderSystem.pencil_def]; dsimp only
  rw [relativisticPureRadiationFluid_CMat ψ ξ, relativisticPureRadiationFluid_BMat ψ hξ]
  ext α β; by_cases h : α = β
  · subst h
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      QuasisemilinearSecondOrderSystem.freeze_B00,
      FirstOrderDissipativeSystem.toQuasisemilinear_B00, relativisticPureRadiationFluid,
      Matrix.diagonal_apply_eq, lorentzWavePoly, eval_negQuadPoly, lorentzWaveA]; ring
  · simp [relativisticPureRadiationFluid, Matrix.diagonal_apply_ne _ h]

private lemma relativisticPureRadiationFluid_dispersionPoly (ψ : Fin 4 → ℝ)
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    let u := radiationFourVelocity ψ
    (relativisticPureRadiationFluid.toQuasisemilinear.freeze ψ).dispersionPoly ξ =
      lorentzWavePoly u ξ (1 / 3) * lorentzWavePoly u ξ (1 / 2) ^ 2 * lorentzWavePoly u ξ 1 := by
  intro u; rw [LinearSecondOrderSystem.dispersionPoly_def]; dsimp only
  have hpen : (relativisticPureRadiationFluid.toQuasisemilinear.freeze ψ).polyPencil ξ =
      Matrix.diagonal fun α ↦ lorentzWavePoly u ξ (radiationModeSpeedSq α) := by
    refine Matrix.ext fun α β ↦ ?_
    rw [LinearSecondOrderSystem.polyPencil_apply,
      relativisticPureRadiationFluid_CMat ψ ξ, relativisticPureRadiationFluid_BMat ψ hξ]
    by_cases h : α = β
    · subst h
      simp only [QuasisemilinearSecondOrderSystem.freeze_B00,
        FirstOrderDissipativeSystem.toQuasisemilinear_B00, relativisticPureRadiationFluid,
        Matrix.diagonal_apply_eq, lorentzWavePoly, negQuadPoly_def, lorentzWaveA, u,
        Polynomial.C_neg, Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul]; ring
    · simp [relativisticPureRadiationFluid, Matrix.diagonal_apply_ne _ h]
  rw [hpen, Matrix.det_diagonal, Fin.prod_univ_four]
  simp only [radiationModeSpeedSq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma six_roots_counts {r₁ r₂ r₃ r₄ r₅ r₆ : ℝ}
    (hnd : (r₃ ::ₘ r₄ ::ₘ r₁ ::ₘ r₂ ::ₘ r₅ ::ₘ ({r₆} : Multiset ℝ)).Nodup) :
    let M : Multiset ℝ := r₃ ::ₘ r₃ ::ₘ r₄ ::ₘ r₄ ::ₘ r₁ ::ₘ r₂ ::ₘ r₅ ::ₘ {r₆}
    Multiset.count r₃ M = 2 ∧ Multiset.count r₄ M = 2 ∧
      Multiset.count r₁ M = 1 ∧ Multiset.count r₂ M = 1 ∧
      Multiset.count r₅ M = 1 ∧ Multiset.count r₆ M = 1 ∧
      M.dedup = r₃ ::ₘ r₄ ::ₘ r₁ ::ₘ r₂ ::ₘ r₅ ::ₘ {r₆} := by
  intro M; have hnd' := hnd
  simp only [Multiset.nodup_cons, Multiset.mem_cons, Multiset.mem_singleton] at hnd'
  have hm3 : r₃ ∈ r₃ ::ₘ r₄ ::ₘ r₄ ::ₘ r₁ ::ₘ r₂ ::ₘ r₅ ::ₘ ({r₆} : Multiset ℝ) := by simp
  have hm3_no : r₃ ∉ r₄ ::ₘ r₄ ::ₘ r₁ ::ₘ r₂ ::ₘ r₅ ::ₘ ({r₆} : Multiset ℝ) := by
    simp only [Multiset.mem_cons, Multiset.mem_singleton]; tauto
  have hm4 : r₄ ∈ r₄ ::ₘ r₁ ::ₘ r₂ ::ₘ r₅ ::ₘ ({r₆} : Multiset ℝ) := by simp
  have hdedup : M.dedup = r₃ ::ₘ r₄ ::ₘ r₁ ::ₘ r₂ ::ₘ r₅ ::ₘ {r₆} := by
    rw [Multiset.dedup_cons_of_mem hm3, Multiset.dedup_cons_of_notMem hm3_no,
      Multiset.dedup_cons_of_mem hm4, Multiset.dedup_eq_self.mpr (Multiset.nodup_cons.mp hnd).2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hdedup⟩ <;>
    (simp only [M, Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> simp_all)

private lemma multiset_six_roots_multiplicities (p : Polynomial ℝ) {r₁ r₂ r₃ r₄ r₅ r₆ : ℝ}
    (hroots : p.roots = r₃ ::ₘ r₃ ::ₘ r₄ ::ₘ r₄ ::ₘ r₁ ::ₘ r₂ ::ₘ r₅ ::ₘ {r₆})
    (hnd : (r₃ ::ₘ r₄ ::ₘ r₁ ::ₘ r₂ ::ₘ r₅ ::ₘ ({r₆} : Multiset ℝ)).Nodup) :
    polyRootMultiplicities p = {1, 1, 2, 2, 1, 1} := by
  obtain ⟨hc3, hc4, hc1, hc2, hc5, hc6, hdedup⟩ := six_roots_counts hnd
  rw [polyRootMultiplicities_def]
  change Multiset.map p.rootMultiplicity p.roots.dedup = {1, 1, 2, 2, 1, 1}
  have hcnt (x : ℝ) : p.rootMultiplicity x =
      Multiset.count x (r₃ ::ₘ r₃ ::ₘ r₄ ::ₘ r₄ ::ₘ r₁ ::ₘ r₂ ::ₘ r₅ ::ₘ {r₆}) := by
    rw [← Polynomial.count_roots, hroots]
  rw [hroots, hdedup]
  simp only [Multiset.map_cons, Multiset.map_singleton, hcnt, hc3, hc4, hc1, hc2, hc5, hc6]; decide

/-- Pointwise semi-strict definite hyperbolicity of `relativisticPureRadiationFluid` on the open
subsonic future timelike cone `pureRadiationDomain`, with constant root-multiplicity multiset
`{1, 1, 2, 2, 1, 1}` across $S^2$ (total dispersion degree $2n = 8$). -/
theorem isPointwiseSSDH_relativisticPureRadiationFluid :
    relativisticPureRadiationFluid.toQuasisemilinear.IsPointwiseSSDH := by
  rw [QuasisemilinearSecondOrderSystem.isPointwiseSSDH_iff]
  intro ψ hψU
  have hψ : ψ ∈ pureRadiationDomain := by simpa using hψU
  let u := radiationFourVelocity ψ
  set L := relativisticPureRadiationFluid.toQuasisemilinear.freeze ψ
  have hB00 : (-L.B00).PosDef := by
    have heq : -L.B00 = Matrix.diagonal fun α ↦ lorentzWaveA u (radiationModeSpeedSq α) := by
      ext α β; by_cases h : α = β
      · subst h; simp [L, relativisticPureRadiationFluid, lorentzWaveA, u]
      · simp [L, relativisticPureRadiationFluid, Matrix.diagonal_apply_ne _ h]
    rw [heq]; exact Matrix.PosDef.diagonal fun α ↦ lorentzWaveA_pos u (radiationModeSpeedSq α)
      (radiationModeSpeedSq_bounds α).1 (radiationModeSpeedSq_bounds α).2
  have hroots : ∀ ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      let q₁ := lorentzWavePoly u ξ (1 / 3)
      let q₂ := lorentzWavePoly u ξ (1 / 2)
      let q₃ := lorentzWavePoly u ξ 1
      (L.dispersionPoly ξ ≠ 0 ∧ (L.dispersionPoly ξ).natDegree = 2 * 4 ∧
        (L.dispersionPoly ξ).Splits ∧ (L.dispersionPoly ξ).eval 0 ≠ 0) ∧
      ∃ r₁ r₂ r₃ r₄ r₅ r₆ : ℝ, q₁ ≠ 0 ∧ q₂ ≠ 0 ∧ q₃ ≠ 0 ∧
        q₁.roots = {r₁, r₂} ∧ q₂.roots = {r₃, r₄} ∧ q₃.roots = {r₅, r₆} ∧
        (L.dispersionPoly ξ).roots = r₃ ::ₘ r₃ ::ₘ r₄ ::ₘ r₄ ::ₘ r₁ ::ₘ r₂ ::ₘ r₅ ::ₘ {r₆} ∧
        (r₃ ::ₘ r₄ ::ₘ r₁ ::ₘ r₂ ::ₘ r₅ ::ₘ ({r₆} : Multiset ℝ)).Nodup := by
    intro ξ hξ q₁ q₂ q₃
    obtain ⟨hq1_ne, hd1, hsp1, hev1, hrq1, h12, hr1, hr2⟩ :=
      lorentzWavePoly_props hψ hξ (1 / 3) le_rfl (by norm_num)
    obtain ⟨hq2_ne, hd2, hsp2, hev2, hrq2, h34, hr3, hr4⟩ :=
      lorentzWavePoly_props hψ hξ (1 / 2) (by norm_num) (by norm_num)
    obtain ⟨hq3_ne, hd3, hsp3, hev3, hrq3, h56, hr5, hr6⟩ :=
      lorentzWavePoly_props hψ hξ 1 (by norm_num) le_rfl
    have hdp : L.dispersionPoly ξ = q₁ * q₂ ^ 2 * q₃ :=
      relativisticPureRadiationFluid_dispersionPoly ψ hξ
    have hp_ne : L.dispersionPoly ξ ≠ 0 := by
      rw [hdp]; exact mul_ne_zero (mul_ne_zero hq1_ne (pow_ne_zero 2 hq2_ne)) hq3_ne
    refine ⟨⟨hp_ne, ?_, ?_, ?_⟩, lorentzPosRoot u ξ (1 / 3), lorentzNegRoot u ξ (1 / 3),
      lorentzPosRoot u ξ (1 / 2), lorentzNegRoot u ξ (1 / 2), lorentzPosRoot u ξ 1,
      lorentzNegRoot u ξ 1, hq1_ne, hq2_ne, hq3_ne, hrq1, hrq2, hrq3, ?_, ?_⟩
    · rw [hdp, Polynomial.natDegree_mul (mul_ne_zero hq1_ne (pow_ne_zero 2 hq2_ne)) hq3_ne,
        Polynomial.natDegree_mul hq1_ne (pow_ne_zero 2 hq2_ne), Polynomial.natDegree_pow,
        hd1, hd2, hd3]
    · rw [hdp]; exact ((hsp1.mul (hsp2.pow 2)).mul hsp3)
    · rw [hdp]; simp only [Polynomial.eval_mul, sq]
      exact mul_ne_zero (mul_ne_zero hev1 (mul_ne_zero hev2 hev2)) hev3
    · rw [hdp,
        Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hq1_ne (pow_ne_zero 2 hq2_ne)) hq3_ne),
        Polynomial.roots_mul (mul_ne_zero hq1_ne (pow_ne_zero 2 hq2_ne)),
        sq, Polynomial.roots_mul (mul_ne_zero hq2_ne hq2_ne), hrq1, hrq2, hrq3]
      ext x; simp only [Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_cons,
        Multiset.count_singleton]; ring
    · have hd := @lorentzWavePoly_roots_disjoint ψ hψ ξ hξ
      simp only [Multiset.nodup_cons, Multiset.mem_cons, Multiset.mem_singleton,
        Multiset.nodup_singleton, not_or]
      exact ⟨⟨h34, hd (by norm_num) hr3 hr1, hd (by norm_num) hr3 hr2,
          hd (by norm_num) hr3 hr5, hd (by norm_num) hr3 hr6⟩,
        ⟨hd (by norm_num) hr4 hr1, hd (by norm_num) hr4 hr2,
          hd (by norm_num) hr4 hr5, hd (by norm_num) hr4 hr6⟩,
        ⟨h12, hd (by norm_num) hr1 hr5, hd (by norm_num) hr1 hr6⟩,
        ⟨hd (by norm_num) hr2 hr5, hd (by norm_num) hr2 hr6⟩, h56, trivial⟩
  rw [LinearSecondOrderSystem.isSemiStrictlyDefinitelyHyperbolic_iff]
  refine ⟨hB00, fun ξ hξ ↦ (hroots ξ hξ).1.2, fun ξ hξ η hη ↦ ?_, fun ξ hξ ξ₀ hroot ↦ ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hrx, hnx⟩ := hroots ξ hξ
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hry, hny⟩ := hroots η hη
    rw [multiset_six_roots_multiplicities _ hrx hnx, multiset_six_roots_multiplicities _ hry hny]
  · obtain ⟨⟨hp_ne, _⟩, r₁, r₂, r₃, r₄, r₅, r₆, hq1_ne, hq2_ne, hq3_ne, hrq1, hrq2, hrq3,
      hroots_all, hnd⟩ := hroots ξ hξ
    obtain ⟨hc_r3, hc_r4, hc_r1, hc_r2, hc_r5, hc_r6, _⟩ := six_roots_counts hnd
    let dvec : Fin 4 → ℝ := fun α ↦ (lorentzWavePoly u ξ (radiationModeSpeedSq α)).eval ξ₀
    rw [LinearSecondOrderSystem.amplitudeSpace_def]; dsimp only
    rw [congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ Module.finrank ℝ (LinearMap.ker M.mulVecLin))
      (relativisticPureRadiationFluid_pencil ψ ξ₀ hξ),
      finrank_ker_diagonal_mulVecLin, Fintype.card_subtype, ← Polynomial.count_roots, hroots_all]
    have hmem := (Polynomial.mem_roots hp_ne).mpr hroot
    rw [hroots_all] at hmem; simp only [Multiset.mem_cons, Multiset.mem_singleton] at hmem
    have hcases : (ξ₀ = r₃ ∨ ξ₀ = r₄) ∨ (ξ₀ = r₁ ∨ ξ₀ = r₂) ∨ (ξ₀ = r₅ ∨ ξ₀ = r₆) := by tauto
    have hd_iff {s₀ : ℝ} (h0 : (lorentzWavePoly u ξ s₀).IsRoot ξ₀) (α : Fin 4) :
        dvec α = 0 ↔ radiationModeSpeedSq α = s₀ :=
      ⟨fun h ↦ by_contra fun hne ↦ lorentzWavePoly_roots_disjoint hψ hξ hne h h0 rfl,
       fun h ↦ by dsimp only [dvec]; rw [h]; exact h0⟩
    let Z := Finset.univ.filter fun α : Fin 4 ↦ dvec α = 0; change Z.card = _
    rcases hcases with hsh | hac | hlu
    · have h0 : (lorentzWavePoly u ξ (1 / 2)).IsRoot ξ₀ := by
        rw [← Polynomial.mem_roots hq2_ne, hrq2]; rcases hsh with rfl | rfl <;> simp
      rw [show Z = {1, 2} by ext α; fin_cases α <;> simp [Z, hd_iff h0, radiationModeSpeedSq]]
      rcases hsh with rfl | rfl <;> simp [hc_r3, hc_r4]
    · have h0 : (lorentzWavePoly u ξ (1 / 3)).IsRoot ξ₀ := by
        rw [← Polynomial.mem_roots hq1_ne, hrq1]; rcases hac with rfl | rfl <;> simp
      rw [show Z = {0} by ext α; fin_cases α <;> simp [Z, hd_iff h0, radiationModeSpeedSq]]
      rcases hac with rfl | rfl <;> simp [hc_r1, hc_r2]
    · have h0 : (lorentzWavePoly u ξ 1).IsRoot ξ₀ := by
        rw [← Polynomial.mem_roots hq3_ne, hrq3]; rcases hlu with rfl | rfl <;> simp
      rw [show Z = {3} by ext α; fin_cases α <;> simp [Z, hd_iff h0, radiationModeSpeedSq]]
      rcases hlu with rfl | rfl <;> simp [hc_r5, hc_r6]

/-! ### Smooth $\nu = 2$ Boosted Shear Mode and Linear Degeneracy -/

/-- Characteristic speed $\lambda(\mathcal{V}, \boldsymbol{\xi}) = -r_+$ of the forward-propagating
transverse shear mode ($c_{\mathrm{sh}}^2 = 1/2$, multiplicity $\nu = 2$) of
`relativisticPureRadiationFluid`. -/
noncomputable def relativisticShearModeLam (ξ : EuclideanSpace ℝ (Fin 3))
    (v : QuasiState 3 4) : ℝ :=
  -lorentzPosRoot (radiationFourVelocity (quasiU 3 4 v)) ξ (1 / 2)

/-- Mode eigenspace $\ker(-\lambda(\mathcal{V}, \boldsymbol{\xi})\mathcal{A}^0(\mathcal{V}) +
\mathcal{A}(\mathcal{V}, \boldsymbol{\xi}))$ associated to `relativisticShearModeLam`. -/
noncomputable def relativisticShearModeSpace (ξ : EuclideanSpace ℝ (Fin 3))
    (v : QuasiState 3 4) : Submodule ℝ (QuasiState 3 4) :=
  LinearMap.ker
    ((-relativisticShearModeLam ξ v) • relativisticPureRadiationFluid.toQuasisemilinear.quasiA0 v +
      relativisticPureRadiationFluid.toQuasisemilinear.quasiDirMat v ξ).mulVecLin

private lemma contDiffOn_radiationFourVelocity_coord (α : Fin 4) :
    ContDiffOn ℝ ∞ (fun ψ ↦ radiationFourVelocity ψ α) pureRadiationDomain := by
  have hc (β : Fin 4) : ContDiffOn ℝ ∞ (fun ψ : Fin 4 → ℝ ↦ ψ β) pureRadiationDomain :=
    ((ContinuousLinearMap.proj (R := ℝ) β : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff).contDiffOn
  have hg : ContDiffOn ℝ ∞ godunovLorentzSq pureRadiationDomain :=
    (hc 0).pow 2 |>.sub (((hc 1).pow 2).add ((hc 2).pow 2) |>.add ((hc 3).pow 2))
  have hθ : ContDiffOn ℝ ∞ radiationTemp pureRadiationDomain :=
    (hg.sqrt fun _ hψ ↦ (godunovLorentzSq_pos hψ).ne').inv
      fun _ hψ ↦ (Real.sqrt_pos.mpr (godunovLorentzSq_pos hψ)).ne'
  exact hθ.mul (hc α)

private lemma contDiffOn_relativisticShearModeLam
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ContDiffOn ℝ ∞ (relativisticShearModeLam ξ)
      relativisticPureRadiationFluid.toQuasisemilinear.quasiDomain := by
  set Ω := relativisticPureRadiationFluid.toQuasisemilinear.quasiDomain
  let u (v : QuasiState 3 4) := radiationFourVelocity (quasiU 3 4 v)
  have hmaps : Set.MapsTo (quasiU 3 4) Ω pureRadiationDomain := fun v hv ↦ by simpa [Ω] using hv
  have hu (α : Fin 4) : ContDiffOn ℝ ∞ (fun v ↦ u v α) Ω :=
    (contDiffOn_radiationFourVelocity_coord α).comp (quasiU 3 4).contDiff.contDiffOn hmaps
  let aFn (v : QuasiState 3 4) := lorentzWaveA (u v) (1 / 2)
  let bFn (v : QuasiState 3 4) := lorentzWaveB (u v) ξ (1 / 2)
  let cFn (v : QuasiState 3 4) := lorentzWaveC (u v) ξ (1 / 2)
  have hdot : ContDiffOn ℝ ∞ (fun v ↦ lorentzSpatialDot (u v) ξ) Ω :=
    ((hu 1).mul contDiffOn_const).add ((hu 2).mul contDiffOn_const) |>.add
      ((hu 3).mul contDiffOn_const)
  have ha : ContDiffOn ℝ ∞ aFn Ω := (contDiffOn_const.mul ((hu 0).pow 2)).add contDiffOn_const
  have hb : ContDiffOn ℝ ∞ bFn Ω := (contDiffOn_const.mul (hu 0)).mul hdot
  have hc : ContDiffOn ℝ ∞ cFn Ω := contDiffOn_const.sub (contDiffOn_const.mul (hdot.pow 2))
  have hdisc : ContDiffOn ℝ ∞ (fun v ↦ bFn v ^ 2 + 4 * aFn v * cFn v) Ω :=
    (hb.pow 2).add ((contDiffOn_const.mul ha).mul hc)
  have hdisc_ne : ∀ v ∈ Ω, bFn v ^ 2 + 4 * aFn v * cFn v ≠ 0 := fun v hv ↦ by
    have ha_pos : 0 < aFn v := lorentzWaveA_pos _ (1 / 2) (by norm_num) (by norm_num)
    have hc_pos : 0 < cFn v :=
      lorentzWaveC_pos (by simpa [Ω] using hv) hξ (1 / 2) (by norm_num)
    positivity
  have h2a_ne : ∀ v ∈ Ω, 2 * aFn v ≠ 0 := fun v _ ↦
    mul_ne_zero two_ne_zero (lorentzWaveA_pos _ (1 / 2) (by norm_num) (by norm_num)).ne'
  exact ((hb.add (hdisc.sqrt hdisc_ne)).div (contDiffOn_const.mul ha) h2a_ne).neg

private def shearBasisVec : Fin 2 → Fin 4 → ℝ := ![![0, 1, 0, 0], ![0, 0, 1, 0]]

private lemma linearIndependent_shearBasisVec : LinearIndependent ℝ shearBasisVec := by
  rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
  · simpa [shearBasisVec, Fin.sum_univ_two] using congrFun hg 1
  · simpa [shearBasisVec, Fin.sum_univ_two] using congrFun hg 2

/-- The boosted transverse shear mode `(relativisticShearModeLam ξ, relativisticShearModeSpace ξ)`
is a smooth rank-2 mode (`IsSmoothQuasiModeOn`) on the entire open state domain
`relativisticPureRadiationFluid.toQuasisemilinear.quasiDomain`. -/
theorem isSmoothQuasiModeOn_relativisticShearMode
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    relativisticPureRadiationFluid.toQuasisemilinear.IsSmoothQuasiModeOn
      relativisticPureRadiationFluid.toQuasisemilinear.quasiDomain ξ
      (relativisticShearModeLam ξ) (relativisticShearModeSpace ξ) := by
  set S := relativisticPureRadiationFluid.toQuasisemilinear
  have hopen : IsOpen S.quasiDomain :=
    S.isOpen_quasiDomain (by simpa [S] using isOpen_pureRadiationDomain)
  let frame (i : Fin 2) (v : QuasiState 3 4) : QuasiState 3 4 :=
    zeroEndStateLin 3 4 (liftAmplitudeLin (-relativisticShearModeLam ξ v) ξ (shearBasisVec i))
  have hframe_smooth (i : Fin 2) : ContDiffOn ℝ ∞ (frame i) S.quasiDomain := by
    rw [contDiffOn_pi]; intro a; rcases a with (α | ⟨j, α⟩) | α
    · simp only [frame, zeroEndStateLin_inl, liftAmplitudeLin_inl]
      exact (contDiffOn_relativisticShearModeLam hξ).neg.mul contDiffOn_const
    · simp only [frame, zeroEndStateLin_inl, liftAmplitudeLin_inr]; exact contDiffOn_const
    · simp only [frame, zeroEndStateLin_inr]; exact contDiffOn_const
  have hspan_ker : ∀ v ∈ S.quasiDomain,
      LinearIndependent ℝ (fun i ↦ frame i v) ∧
        Submodule.span ℝ (Set.range fun i ↦ frame i v) = relativisticShearModeSpace ξ v := by
    intro v hv
    let ψ := quasiU 3 4 v
    have hψ : ψ ∈ pureRadiationDomain := by simpa [S, ψ] using hv
    let u := radiationFourVelocity ψ
    obtain ⟨_, _, _, hev0, _, _, hpos_root, _⟩ :=
      lorentzWavePoly_props hψ hξ (1 / 2) (by norm_num) (by norm_num)
    let ξ₀ := -relativisticShearModeLam ξ v
    have hξ₀_eq : ξ₀ = lorentzPosRoot u ξ (1 / 2) := by simp [ξ₀, relativisticShearModeLam, u, ψ]
    have hroot : (lorentzWavePoly u ξ (1 / 2)).IsRoot ξ₀ := by rw [hξ₀_eq]; exact hpos_root
    have hξ₀_ne : ξ₀ ≠ 0 := fun h0 ↦
      hev0 ((congrArg (lorentzWavePoly u ξ (1 / 2)).eval h0).symm.trans hroot)
    have hq1_nz : (lorentzWavePoly u ξ (1 / 3)).eval ξ₀ ≠ 0 := fun h0 ↦
      lorentzWavePoly_roots_disjoint hψ hξ (by norm_num) hroot h0 rfl
    have hq3_nz : (lorentzWavePoly u ξ 1).eval ξ₀ ≠ 0 := fun h0 ↦
      lorentzWavePoly_roots_disjoint hψ hξ (by norm_num) hroot h0 rfl
    have hroot2 : (lorentzWavePoly u ξ 2⁻¹).eval ξ₀ = 0 := by
      simpa [Polynomial.IsRoot.def, one_div] using hroot
    have hamp : Submodule.span ℝ (Set.range shearBasisVec) =
        (S.freeze ψ).amplitudeSpace ξ₀ ξ := by
      ext x; rw [LinearSecondOrderSystem.mem_amplitudeSpace_iff,
        relativisticPureRadiationFluid_pencil ψ ξ₀ hξ]
      constructor
      · intro hx; rcases (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx with ⟨c, rfl⟩
        ext α; fin_cases α <;>
          simp [Matrix.mulVec_diagonal, shearBasisVec, Fin.sum_univ_two, radiationModeSpeedSq,
            u, hroot2]
      · intro hx
        have h0 : x 0 = 0 := (mul_eq_zero.mp (by
          simpa [Matrix.mulVec_diagonal, radiationModeSpeedSq] using congrFun hx 0)).resolve_left
          (by simpa [one_div, u] using hq1_nz)
        have h3 : x 3 = 0 := (mul_eq_zero.mp (by
          simpa [Matrix.mulVec_diagonal, radiationModeSpeedSq] using congrFun hx 3)).resolve_left
          hq3_nz
        refine (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨![x 1, x 2], ?_⟩
        ext α; fin_cases α <;> simp [shearBasisVec, Fin.sum_univ_two, h0, h3]
    let L := (zeroEndStateLin 3 4).comp (liftAmplitudeLin ξ₀ ξ)
    have hLinj := (zeroEndStateLin_injective 3 4).comp (liftAmplitudeLin_injective hξ₀_ne ξ)
    refine ⟨linearIndependent_shearBasisVec.map' L (LinearMap.ker_eq_bot.mpr hLinj), ?_⟩
    calc Submodule.span ℝ (Set.range fun i ↦ frame i v)
        = (Submodule.span ℝ (Set.range shearBasisVec)).map L := by
            rw [Submodule.map_span, ← Set.range_comp]; rfl
      _ = relativisticShearModeSpace ξ v := by
            rw [hamp, Submodule.map_comp, relativisticShearModeSpace, ← S.quasiPencil_apply v ξ₀ ξ,
              S.ker_quasiPencil_of_ne_zero v hξ₀_ne ξ,
              LinearSecondOrderSystem.liftedAmplitudeSpace_def]
  rw [QuasisemilinearSecondOrderSystem.isSmoothQuasiModeOn_iff]
  refine ⟨hopen, Set.Subset.rfl, contDiffOn_relativisticShearModeLam hξ, fun v hv ↦ ⟨?_, rfl⟩,
    fun v₀ hv₀ ↦ ⟨S.quasiDomain, 2, frame, hopen, hv₀, Set.Subset.rfl, hframe_smooth, hspan_ker⟩⟩
  intro hbot; obtain ⟨hli, hsp⟩ := hspan_ker v hv
  exact hli.ne_zero 0 ((Submodule.mem_bot ℝ).mp (hbot ▸ hsp ▸ Submodule.subset_span ⟨0, rfl⟩))

/-- Linear degeneracy of the boosted $\nu = 2$ shear mode of `relativisticPureRadiationFluid`
for every propagation direction $\boldsymbol{\xi} \in S^2$. -/
theorem isLinearlyDegenerate_relativisticShearMode
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsLinearlyDegenerateModeOn
      relativisticPureRadiationFluid.toQuasisemilinear.quasiDomain
      (relativisticShearModeLam ξ) (relativisticShearModeSpace ξ) :=
  relativisticPureRadiationFluid.corollary_1 hξ
    isPointwiseSSDH_relativisticPureRadiationFluid
    (isSmoothQuasiModeOn_relativisticShearMode hξ)

/-- Genuine state-dependence of the boosted shear speed: in direction $e_1 \in S^2$,
`relativisticShearModeLam` takes strictly distinct values at the rest state
$\psi_{\mathrm{rest}} = (1, 0, 0, 0)$ and the boosted state $\psi_{\mathrm{boost}} =
(1, \tfrac{1}{4}, 0, 0)$ inside `pureRadiationDomain`. -/
theorem relativisticShearModeLam_nonconstant :
    let ξ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let v₀ : QuasiState 3 4 := uOnlyStateLin 3 4 ![1, 0, 0, 0]
    let v₁ : QuasiState 3 4 := uOnlyStateLin 3 4 ![1, 1 / 4, 0, 0]
    ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      v₀ ∈ relativisticPureRadiationFluid.toQuasisemilinear.quasiDomain ∧
      v₁ ∈ relativisticPureRadiationFluid.toQuasisemilinear.quasiDomain ∧
      relativisticShearModeLam ξ v₀ ≠ relativisticShearModeLam ξ v₁ := by
  intro ξ v₀ v₁
  have hξ : ξ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by simp [ξ]
  have hU₀ : quasiU 3 4 v₀ = ![1, 0, 0, 0] := by ext α; simp [v₀]
  have hU₁ : quasiU 3 4 v₁ = ![1, 1 / 4, 0, 0] := by ext α; simp [v₁]
  have hψ₀ : (![1, 0, 0, 0] : Fin 4 → ℝ) ∈ pureRadiationDomain := by simp
  have hψ₁ : (![1, 1 / 4, 0, 0] : Fin 4 → ℝ) ∈ pureRadiationDomain := by
    rw [mem_pureRadiationDomain_iff]; norm_num
  refine ⟨hξ, by simp [hU₀], by simpa [hU₁] using hψ₁, fun heq ↦ ?_⟩
  let r₀ := lorentzPosRoot (radiationFourVelocity ![1, 0, 0, 0]) ξ (1 / 2)
  have hu0 : radiationFourVelocity ![1, 0, 0, 0] = ![1, 0, 0, 0] := by
    ext α; fin_cases α <;> simp [radiationFourVelocity, radiationTemp, godunovLorentzSq]
  have hr₀_pos : 0 < r₀ := by
    dsimp only [r₀, lorentzPosRoot]; rw [hu0]
    simp only [lorentzWaveA, lorentzWaveB, lorentzWaveC, lorentzSpatialDot,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero]; positivity
  have hroot0 : (lorentzWavePoly (radiationFourVelocity ![1, 0, 0, 0]) ξ (1 / 2)).IsRoot r₀ :=
    (lorentzWavePoly_props hψ₀ hξ (1 / 2) (by norm_num) (by norm_num)).2.2.2.2.2.2.1
  have hr1_eq : r₀ = lorentzPosRoot (radiationFourVelocity ![1, 1 / 4, 0, 0]) ξ (1 / 2) := by
    simpa [relativisticShearModeLam, hU₀, hU₁, r₀] using neg_inj.mp heq
  have hroot1 :
      (lorentzWavePoly (radiationFourVelocity ![1, 1 / 4, 0, 0]) ξ (1 / 2)).IsRoot r₀ :=
    hr1_eq.symm ▸ (lorentzWavePoly_props hψ₁ hξ (1 / 2) (by norm_num) (by norm_num)).2.2.2.2.2.2.1
  rw [Polynomial.IsRoot, eval_lorentzWavePoly] at hroot0 hroot1
  have hr₀_sq : r₀ ^ 2 = 1 / 2 := by
    rw [hu0] at hroot0
    simp only [Matrix.cons_val_zero, lorentzSpatialDot, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, add_zero, one_mul] at hroot0; linarith
  set θ₁ := radiationTemp ![1, 1 / 4, 0, 0]
  have hθ₁_pos : 0 < θ₁ := radiationTemp_pos hψ₁
  have hθ₁_gt_one : 1 < θ₁ := by
    have hn := radiationTemp_sq_mul_godunovLorentzSq hψ₁
    have hg1 : godunovLorentzSq ![1, 1 / 4, 0, 0] = 15 / 16 := by
      simp [godunovLorentzSq]; norm_num
    rw [hg1] at hn; nlinarith [hθ₁_pos, hn]
  have hξ0 : ξ 0 = 1 := by simp [ξ]
  have hdot1 : lorentzSpatialDot (radiationFourVelocity ![1, 1 / 4, 0, 0]) ξ =
      (1 / 4 : ℝ) * θ₁ := by simp [lorentzSpatialDot, radiationFourVelocity, θ₁, hξ0]; ring
  have hu1_0 : radiationFourVelocity ![1, 1 / 4, 0, 0] 0 = θ₁ := by simp [radiationFourVelocity, θ₁]
  rw [hu1_0, hdot1] at hroot1
  have hgt : r₀ < θ₁ * r₀ + (1 / 4 : ℝ) * θ₁ := by nlinarith [hr₀_pos, hθ₁_gt_one, hθ₁_pos]
  linarith [hr₀_sq, show r₀ ^ 2 < (θ₁ * r₀ + (1 / 4 : ℝ) * θ₁) ^ 2 by nlinarith [hr₀_pos, hgt],
    hroot1]

end Papers.arxiv_2406_00719
