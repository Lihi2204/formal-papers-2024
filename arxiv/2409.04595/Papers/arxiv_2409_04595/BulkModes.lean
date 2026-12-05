/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renebeth B. Payod, Vasil A. Saroka, "On a
   solution to the Dirac equation with a triangular potential well", arXiv:2409.04595,
   https://arxiv.org/abs/2409.04595, DOI: https://doi.org/10.1063/5.0214567. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2409_04595.DiracMatrices
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Zero-Field Bulk Modes and Zero-Energy Edge Modes on a Dirac Stripe

Analytical spectral and eigenmode theory for the reduced $2 \times 2$ valley Dirac equation on a
hard-wall planar stripe of width $L$ at vanishing electric field $F = 0$. We establish the coupled
first-order sublattice ODEs and second-order sublattice-$B$ reduction, the general hyperbolic
exponential solution and boundary equations, the absence of nontrivial modes along the spurious
dispersion $\varepsilon^2 = \kappa_y^2$, standing-wave transverse momentum quantization
$\kappa_x = \pi n / L$, the complete $F = 0, \varepsilon \neq 0$ bulk spectrum, the valley-resolved
normalized bulk spinors and their one-dimensional eigenspace completeness (together with a concrete
disproof of the unadjusted $\mathbf{K}$-valley phase sign), and the complete theory of zero-energy
edge modes (ZEMs), including hard-wall sublattice selection, exact $L^2([-L/2, L/2])$ normalization,
delocalization at the Dirac point $\kappa_y \to 0$, opposite-sublattice boundary modes, charge
conjugation $\Xi = \sigma_x K$, non-Majorana character, and valley-flip substitution.

## Main declarations

* `Papers.arxiv_2409_04595.solvesValleyDirac_zero_field_iff`,
  `Papers.arxiv_2409_04595.SolvesValleyDirac.differentiable_zero`,
  `Papers.arxiv_2409_04595.SolvesValleyDirac.differentiable_one`,
  `Papers.arxiv_2409_04595.SolvesValleyDirac.differentiable_deriv_zero`,
  `Papers.arxiv_2409_04595.SolvesValleyDirac.differentiable_deriv_one`,
  `Papers.arxiv_2409_04595.SolvesValleyDirac.neg_deriv_deriv_one_add_sq`,
`Papers.arxiv_2409_04595.SolvesValleyDirac.phiA_eq_of_ne_zero`: zero-field coupled ODEs and
  second-order
  sublattice-$B$ reduction.
* `Papers.arxiv_2409_04595.existsUnique_exp_of_second_order_ode`,
  `Papers.arxiv_2409_04595.second_order_ode_iff_exists_exp`,
`Papers.arxiv_2409_04595.exp_neg_half_bc_iff`, `Papers.arxiv_2409_04595.exp_pos_half_bc_sub_c2`,
`Papers.arxiv_2409_04595.hyperbolic_hardWallBC_iff`,
  `Papers.arxiv_2409_04595.phiB_eq_zero_of_sq_eq`,
`Papers.arxiv_2409_04595.isValleyDiracMode_eq_zero_of_sq_eq`: hyperbolic exponential basis,
  boundary equations,
  and vanishing of the spurious $z = 0$ ($\varepsilon^2 = \kappa_y^2$) mode.
* `Papers.arxiv_2409_04595.standing_wave_bc_iff_sin_eq_zero`,
  `Papers.arxiv_2409_04595.standing_wave_bc_iff_quantized`,
  `Papers.arxiv_2409_04595.exists_nontrivial_isValleyDiracMode_zero_field_iff`,
`Papers.arxiv_2409_04595.exists_nontrivial_isValleyDiracMode_zero_field_iff_nat`: standing-wave
  secular
  condition and complete nonzero-energy spectrum at $F = 0$.
* `Papers.arxiv_2409_04595.transverseMomentum`, `Papers.arxiv_2409_04595.bulkEnergy`,
  `Papers.arxiv_2409_04595.bulkPhase`,
`Papers.arxiv_2409_04595.bulkModeSpinor`,
  `Papers.arxiv_2409_04595.erratum_bulkSpinor_literal_K_valley`,
  `Papers.arxiv_2409_04595.isValleyDiracMode_bulkModeSpinor`,
  `Papers.arxiv_2409_04595.integral_spinorNormSq_bulkModeSpinor`,
  `Papers.arxiv_2409_04595.existsUnique_smul_bulkModeSpinor_of_isValleyDiracMode`,
`Papers.arxiv_2409_04595.isValleyDiracMode_bulkEnergy_iff`: valley-repaired normalized bulk
  spinor, erratum
  disproof in valley $\mathbf{K}$, unit normalization, and one-dimensional eigenspace completeness.
* `Papers.arxiv_2409_04595.solvesValleyDirac_zero_energy_iff`,
  `Papers.arxiv_2409_04595.sublatticeBasisPlus`,
`Papers.arxiv_2409_04595.sublatticeBasisMinus`,
  `Papers.arxiv_2409_04595.solvesValleyDirac_zero_energy_smul_iff`,
`Papers.arxiv_2409_04595.solvesValleyDirac_zero_energy_iff_exp`,
  `Papers.arxiv_2409_04595.isValleyDiracMode_zero_energy_iff`:
  zero-energy matrix/scalar ODEs and hard-wall sublattice-$A$ selection.
* `Papers.arxiv_2409_04595.zemNormFactor`, `Papers.arxiv_2409_04595.zemPlus`,
  `Papers.arxiv_2409_04595.zemNormFactor_pos`,
`Papers.arxiv_2409_04595.isValleyDiracMode_zemPlus`,
  `Papers.arxiv_2409_04595.sigmaZ_mulVec_zemPlus`,
`Papers.arxiv_2409_04595.integral_spinorNormSq_zemPlus`,
  `Papers.arxiv_2409_04595.tendsto_zemNormFactor_zero`,
`Papers.arxiv_2409_04595.tendsto_zemPlus_zero`,
  `Papers.arxiv_2409_04595.integral_spinorNormSq_delocalizedPlus`: normalized
  sublattice-$A$ ZEM, chiral polarization, unit normalization, and $\kappa_y \to 0$ delocalization.
* `Papers.arxiv_2409_04595.SatisfiesOppositeHardWallBC`, `Papers.arxiv_2409_04595.zemMinus`,
`Papers.arxiv_2409_04595.solvesValleyDirac_zemMinus`,
  `Papers.arxiv_2409_04595.satisfiesOppositeHardWallBC_zemMinus`,
  `Papers.arxiv_2409_04595.solvesValleyDirac_zero_energy_and_oppositeBC_iff`,
`Papers.arxiv_2409_04595.integral_spinorNormSq_zemMinus`: opposite hard-wall boundary condition
  and normalized
  sublattice-$B$ ZEM.
* `Papers.arxiv_2409_04595.chargeConj`,
  `Papers.arxiv_2409_04595.solvesValleyDirac_zero_field_chargeConj_iff`,
`Papers.arxiv_2409_04595.solvesValleyDirac_zero_field_flip_chargeConj_iff`,
  `Papers.arxiv_2409_04595.chargeConj_zemPlus`,
  `Papers.arxiv_2409_04595.chargeConj_zemMinus`, `Papers.arxiv_2409_04595.zemPlus_not_majorana`,
`Papers.arxiv_2409_04595.zemMinus_not_majorana`, `Papers.arxiv_2409_04595.zemPlus_flip`,
  `Papers.arxiv_2409_04595.zemMinus_flip`: charge
  conjugation $\Xi = \sigma_x K$, particle-hole symmetry, non-Majorana theorems, and valley flip.

## Source correspondence

* `manuscript.tex` (`\label{sec:Spinor}` and `\label{sec:ZEM}`):
  - Zero-field coupled sublattice ODEs: `Papers.arxiv_2409_04595.solvesValleyDirac_zero_field_iff`.
  - Second-order sublattice-$B$ ODE and $\phi_A$ reconstruction:
    `Papers.arxiv_2409_04595.SolvesValleyDirac.neg_deriv_deriv_one_add_sq`,
    `Papers.arxiv_2409_04595.SolvesValleyDirac.phiA_eq_of_ne_zero`.
  - Hyperbolic representation, boundary system, and spurious $z = 0$ mode
    (`\label{eq:DiracEquationhbGNRbc}`, lines 319–329):
`Papers.arxiv_2409_04595.existsUnique_exp_of_second_order_ode`,
    `Papers.arxiv_2409_04595.second_order_ode_iff_exists_exp`,
`Papers.arxiv_2409_04595.exp_neg_half_bc_iff`, `Papers.arxiv_2409_04595.exp_pos_half_bc_sub_c2`,
`Papers.arxiv_2409_04595.hyperbolic_hardWallBC_iff`,
    `Papers.arxiv_2409_04595.phiB_eq_zero_of_sq_eq`,
    `Papers.arxiv_2409_04595.isValleyDiracMode_eq_zero_of_sq_eq`.
  - Standing-wave system and bulk spectrum quantization (`\label{eq:DiracEquationbc2}`,
    lines 330–335): `Papers.arxiv_2409_04595.standing_wave_bc_iff_sin_eq_zero`,
    `Papers.arxiv_2409_04595.standing_wave_bc_iff_quantized`,
    `Papers.arxiv_2409_04595.exists_nontrivial_isValleyDiracMode_zero_field_iff`,
    `Papers.arxiv_2409_04595.exists_nontrivial_isValleyDiracMode_zero_field_iff_nat`.
  - Normalized bulk spinor:
`Papers.arxiv_2409_04595.transverseMomentum`, `Papers.arxiv_2409_04595.bulkEnergy`,
    `Papers.arxiv_2409_04595.bulkPhase`,
`Papers.arxiv_2409_04595.bulkModeSpinor`,
    `Papers.arxiv_2409_04595.erratum_bulkSpinor_literal_K_valley`,
    `Papers.arxiv_2409_04595.isValleyDiracMode_bulkModeSpinor`,
    `Papers.arxiv_2409_04595.integral_spinorNormSq_bulkModeSpinor`,
    `Papers.arxiv_2409_04595.existsUnique_smul_bulkModeSpinor_of_isValleyDiracMode`,
    `Papers.arxiv_2409_04595.isValleyDiracMode_bulkEnergy_iff`.
  - Zero-energy matrix, scalar, and general exponential solutions:
`Papers.arxiv_2409_04595.solvesValleyDirac_zero_energy_iff`,
    `Papers.arxiv_2409_04595.sublatticeBasisPlus`,
`Papers.arxiv_2409_04595.sublatticeBasisMinus`,
    `Papers.arxiv_2409_04595.solvesValleyDirac_zero_energy_smul_iff`,
    `Papers.arxiv_2409_04595.solvesValleyDirac_zero_energy_iff_exp`.
  - Hard-wall ZEM selection, normalization, and $\kappa_y \to 0$ delocalization
    (`\label{eq:DiracEuationhbGNRJackiwRebbiExponentialGrowth}`, lines 370–392):
`Papers.arxiv_2409_04595.isValleyDiracMode_zero_energy_iff`,
    `Papers.arxiv_2409_04595.zemNormFactor`, `Papers.arxiv_2409_04595.zemPlus`,
    `Papers.arxiv_2409_04595.div_sinh_mul_pos`, `Papers.arxiv_2409_04595.zemNormFactor_pos`,
`Papers.arxiv_2409_04595.isValleyDiracMode_zemPlus`,
    `Papers.arxiv_2409_04595.sigmaZ_mulVec_zemPlus`,
`Papers.arxiv_2409_04595.integral_spinorNormSq_zemPlus`,
    `Papers.arxiv_2409_04595.tendsto_zemNormFactor_zero`,
`Papers.arxiv_2409_04595.tendsto_zemPlus_zero`,
    `Papers.arxiv_2409_04595.integral_spinorNormSq_delocalizedPlus`.
  - Opposite-sublattice ZEM, charge conjugation $\Xi = \sigma_x K$, non-Majorana property, and
    valley flip (`\label{eq:DiracEuationhbGNRJackiwRebbiExponentialGrowthNormA}`, lines 393–401):
    `Papers.arxiv_2409_04595.SatisfiesOppositeHardWallBC`, `Papers.arxiv_2409_04595.zemMinus`,
`Papers.arxiv_2409_04595.solvesValleyDirac_zemMinus`,
    `Papers.arxiv_2409_04595.satisfiesOppositeHardWallBC_zemMinus`,
    `Papers.arxiv_2409_04595.solvesValleyDirac_zero_energy_and_oppositeBC_iff`,
`Papers.arxiv_2409_04595.integral_spinorNormSq_zemMinus`, `Papers.arxiv_2409_04595.chargeConj`,
    `Papers.arxiv_2409_04595.solvesValleyDirac_zero_field_chargeConj_iff`,
    `Papers.arxiv_2409_04595.solvesValleyDirac_zero_field_flip_chargeConj_iff`,
`Papers.arxiv_2409_04595.chargeConj_zemPlus`, `Papers.arxiv_2409_04595.zemPlus_not_majorana`,
`Papers.arxiv_2409_04595.zemMinus_not_majorana`, `Papers.arxiv_2409_04595.zemPlus_flip`,
    `Papers.arxiv_2409_04595.zemMinus_flip`.

## Formalization Notes

1. `manuscript.tex`, lines 335–345 write $\phi_A = \pm \frac{1}{\sqrt{L}}
   \cos[\kappa_x(L/2 - x) + \varphi]$ with $+\varphi$ independent of the valley sign. Because
   $-i \partial_x \phi_B \pm i \kappa_y \phi_B = \varepsilon \phi_A$ has $+\kappa_y$ in valley
   $\mathbf{K}$ and $-\kappa_y$ in valley $\mathbf{K}'$, $+\varphi$ solves valley $\mathbf{K}'$
   while valley $\mathbf{K}$ requires $-\varphi$ (unified as $-\mathrm{sign}(v)\varphi$ in
`Papers.arxiv_2409_04595.bulkModeSpinor`). We disprove the literal $+\varphi$ formula in valley
   $\mathbf{K}$ at
$L = \pi, n = 1, \kappa_y = 1$ in `Papers.arxiv_2409_04595.erratum_bulkSpinor_literal_K_valley`
   and prove the
   repaired theorem in `Papers.arxiv_2409_04595.isValleyDiracMode_bulkModeSpinor`.
-/

public section

open Matrix Complex MeasureTheory
open scoped Matrix ComplexConjugate

namespace Papers.arxiv_2409_04595

/-! ## Section III.A: Zero-field coupled ODEs and second-order reduction -/

private lemma hasDerivAt_cexp_const_mul (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := by
  have hlin : HasDerivAt (fun z : ℂ ↦ c * z) (c * 1) (x : ℂ) := (hasDerivAt_id (x : ℂ)).const_mul c
  simpa [mul_comm (Complex.exp _)] using hlin.cexp.comp_ofReal

/-- **Zero-field coupled sublattice ODEs**: at $F = 0$, `SolvesValleyDirac v 0 κ_y ε ψ` is
equivalent to $-i \phi_B'(x) + \mathrm{sign}(v) i \kappa_y \phi_B(x) = \varepsilon \phi_A(x)$ and
$-i \phi_A'(x) - \mathrm{sign}(v) i \kappa_y \phi_A(x) = \varepsilon \phi_B(x)$. -/
theorem solvesValleyDirac_zero_field_iff (v : Valley) (κ_y ε : ℝ) (ψ : ℝ → Fin 2 → ℂ) :
    SolvesValleyDirac v 0 κ_y ε ψ ↔ ∀ x : ℝ, ∃ φA' φB' : ℂ,
      HasDerivAt (fun t ↦ ψ t 0) φA' x ∧ HasDerivAt (fun t ↦ ψ t 1) φB' x ∧
      -I * φB' + (v.sign : ℂ) * I * (κ_y : ℂ) * ψ x 1 = (ε : ℂ) * ψ x 0 ∧
      -I * φA' - (v.sign : ℂ) * I * (κ_y : ℂ) * ψ x 0 = (ε : ℂ) * ψ x 1 := by
  rw [solvesValleyDirac_iff_components]
  refine forall_congr' fun x ↦ exists_congr fun φA' ↦ exists_congr fun φB' ↦ ?_
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [zero_mul, add_zero]
  constructor
  · rintro ⟨hA, hB⟩
    exact ⟨by linear_combination -I * hB - (ε : ℂ) * ψ x 0 * Complex.I_sq,
      by linear_combination -I * hA - (ε : ℂ) * ψ x 1 * Complex.I_sq⟩
  · rintro ⟨hB, hA⟩
    exact ⟨by linear_combination I * hA + (φA' + (v.sign : ℂ) * (κ_y : ℂ) * ψ x 0) * Complex.I_sq,
      by linear_combination I * hB + (φB' - (v.sign : ℂ) * (κ_y : ℂ) * ψ x 1) * Complex.I_sq⟩

private lemma SolvesValleyDirac.hasDerivAt_components_zero_field {v : Valley} {κ_y ε : ℝ}
    {ψ : ℝ → Fin 2 → ℂ} (h : SolvesValleyDirac v 0 κ_y ε ψ) (x : ℝ) :
    HasDerivAt (fun t ↦ ψ t 0) (-(v.sign * κ_y : ℂ) * ψ x 0 + I * (ε : ℂ) * ψ x 1) x ∧
      HasDerivAt (fun t ↦ ψ t 1) ((v.sign * κ_y : ℂ) * ψ x 1 + I * (ε : ℂ) * ψ x 0) x := by
  obtain ⟨φA', φB', hdA, hdB, heqA, heqB⟩ := (solvesValleyDirac_iff_components v 0 κ_y ε ψ).mp h x
  simp only [zero_mul, add_zero] at heqA heqB
  have hA : φA' = -(v.sign * κ_y : ℂ) * ψ x 0 + I * (ε : ℂ) * ψ x 1 := by linear_combination heqA
  have hB : φB' = (v.sign * κ_y : ℂ) * ψ x 1 + I * (ε : ℂ) * ψ x 0 := by linear_combination heqB
  exact ⟨hA ▸ hdA, hB ▸ hdB⟩

/-- If `SolvesValleyDirac v 0 κ_y ε ψ`, $x \mapsto \psi(x)_0$ is differentiable on $\mathbb{R}$. -/
theorem SolvesValleyDirac.differentiable_zero {v : Valley} {κ_y ε : ℝ} {ψ : ℝ → Fin 2 → ℂ}
    (h : SolvesValleyDirac v 0 κ_y ε ψ) : Differentiable ℝ (fun t ↦ ψ t 0) :=
  fun x ↦ (h.hasDerivAt_components_zero_field x).1.differentiableAt

/-- If `SolvesValleyDirac v 0 κ_y ε ψ`, $x \mapsto \psi(x)_1$ is differentiable on $\mathbb{R}$. -/
theorem SolvesValleyDirac.differentiable_one {v : Valley} {κ_y ε : ℝ} {ψ : ℝ → Fin 2 → ℂ}
    (h : SolvesValleyDirac v 0 κ_y ε ψ) : Differentiable ℝ (fun t ↦ ψ t 1) :=
  fun x ↦ (h.hasDerivAt_components_zero_field x).2.differentiableAt

private lemma SolvesValleyDirac.hasDerivAt_deriv_zero {v : Valley} {κ_y ε : ℝ}
    {ψ : ℝ → Fin 2 → ℂ} (h : SolvesValleyDirac v 0 κ_y ε ψ) (x : ℝ) :
    HasDerivAt (deriv (fun t ↦ ψ t 0)) (((κ_y : ℂ) ^ 2 - (ε : ℂ) ^ 2) * ψ x 0) x := by
  have hfun : deriv (fun t ↦ ψ t 0) =
      fun t ↦ -(v.sign * κ_y : ℂ) * ψ t 0 + I * (ε : ℂ) * ψ t 1 :=
    funext fun t ↦ (h.hasDerivAt_components_zero_field t).1.deriv
  rw [hfun]
  obtain ⟨hd0, hd1⟩ := h.hasDerivAt_components_zero_field x
  convert (hd0.const_mul (-(v.sign * κ_y : ℂ))).fun_add (hd1.const_mul (I * (ε : ℂ))) using 1
  have hs : (v.sign : ℂ) ^ 2 = 1 := by exact_mod_cast v.sign_sq
  linear_combination -(κ_y : ℂ) ^ 2 * ψ x 0 * hs - (ε : ℂ) ^ 2 * ψ x 0 * Complex.I_sq

private lemma SolvesValleyDirac.hasDerivAt_deriv_one {v : Valley} {κ_y ε : ℝ}
    {ψ : ℝ → Fin 2 → ℂ} (h : SolvesValleyDirac v 0 κ_y ε ψ) (x : ℝ) :
    HasDerivAt (deriv (fun t ↦ ψ t 1)) (((κ_y : ℂ) ^ 2 - (ε : ℂ) ^ 2) * ψ x 1) x := by
  have hfun : deriv (fun t ↦ ψ t 1) =
      fun t ↦ (v.sign * κ_y : ℂ) * ψ t 1 + I * (ε : ℂ) * ψ t 0 :=
    funext fun t ↦ (h.hasDerivAt_components_zero_field t).2.deriv
  rw [hfun]
  obtain ⟨hd0, hd1⟩ := h.hasDerivAt_components_zero_field x
  convert (hd1.const_mul (v.sign * κ_y : ℂ)).fun_add (hd0.const_mul (I * (ε : ℂ))) using 1
  have hs : (v.sign : ℂ) ^ 2 = 1 := by exact_mod_cast v.sign_sq
  linear_combination -(κ_y : ℂ) ^ 2 * ψ x 1 * hs - (ε : ℂ) ^ 2 * ψ x 1 * Complex.I_sq

/-- If `SolvesValleyDirac v 0 κ_y ε ψ`, `deriv (fun t ↦ ψ t 0)` is differentiable on $\mathbb{R}$.
-/
theorem SolvesValleyDirac.differentiable_deriv_zero {v : Valley} {κ_y ε : ℝ} {ψ : ℝ → Fin 2 → ℂ}
    (h : SolvesValleyDirac v 0 κ_y ε ψ) : Differentiable ℝ (deriv (fun t ↦ ψ t 0)) :=
  fun x ↦ (h.hasDerivAt_deriv_zero x).differentiableAt

/-- If `SolvesValleyDirac v 0 κ_y ε ψ`, `deriv (fun t ↦ ψ t 1)` is differentiable on $\mathbb{R}$.
-/
theorem SolvesValleyDirac.differentiable_deriv_one {v : Valley} {κ_y ε : ℝ} {ψ : ℝ → Fin 2 → ℂ}
    (h : SolvesValleyDirac v 0 κ_y ε ψ) : Differentiable ℝ (deriv (fun t ↦ ψ t 1)) :=
  fun x ↦ (h.hasDerivAt_deriv_one x).differentiableAt

/-- **Second-order zero-field ODE for $\phi_B$**: every zero-field valley Dirac solution satisfies
$-\phi_B''(x) + \kappa_y^2 \phi_B(x) = \varepsilon^2 \phi_B(x)$ for all $x \in \mathbb{R}$. -/
theorem SolvesValleyDirac.neg_deriv_deriv_one_add_sq {v : Valley} {κ_y ε : ℝ} {ψ : ℝ → Fin 2 → ℂ}
    (h : SolvesValleyDirac v 0 κ_y ε ψ) (x : ℝ) :
    -deriv (deriv (fun t ↦ ψ t 1)) x + (κ_y : ℂ) ^ 2 * ψ x 1 = (ε : ℂ) ^ 2 * ψ x 1 := by
  rw [(h.hasDerivAt_deriv_one x).deriv]; ring

/-- **Second-order zero-field ODE for $\phi_A$**: every zero-field valley Dirac solution satisfies
$-\phi_A''(x) + \kappa_y^2 \phi_A(x) = \varepsilon^2 \phi_A(x)$ for all $x \in \mathbb{R}$. -/
theorem SolvesValleyDirac.neg_deriv_deriv_zero_add_sq {v : Valley} {κ_y ε : ℝ} {ψ : ℝ → Fin 2 → ℂ}
    (h : SolvesValleyDirac v 0 κ_y ε ψ) (x : ℝ) :
    -deriv (deriv (fun t ↦ ψ t 0)) x + (κ_y : ℂ) ^ 2 * ψ x 0 = (ε : ℂ) ^ 2 * ψ x 0 := by
  rw [(h.hasDerivAt_deriv_zero x).deriv]; ring

/-- **Reconstruction of $\phi_A$ from $\phi_B$ for $\varepsilon \neq 0$**: if
`SolvesValleyDirac v 0 κ_y ε ψ` and $\varepsilon \neq 0$, then
$\phi_A(x) = -(i / \varepsilon) \phi_B'(x) + (\mathrm{sign}(v) i \kappa_y / \varepsilon) \phi_B(x)$
for all $x \in \mathbb{R}$. -/
theorem SolvesValleyDirac.phiA_eq_of_ne_zero {v : Valley} {κ_y ε : ℝ} {ψ : ℝ → Fin 2 → ℂ}
    (h : SolvesValleyDirac v 0 κ_y ε ψ) (hε : ε ≠ 0) (x : ℝ) :
    ψ x 0 = -(I / (ε : ℂ)) * deriv (fun t ↦ ψ t 1) x +
      ((v.sign : ℂ) * I * (κ_y : ℂ) / (ε : ℂ)) * ψ x 1 := by
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  rw [(h.hasDerivAt_components_zero_field x).2.deriv]
  field_simp [hεc]
  linear_combination ψ x 0 * (ε : ℂ) * Complex.I_sq

private lemma SolvesValleyDirac.eq_zero_of_phiB_eq_zero {v : Valley} {κ_y ε : ℝ}
    {ψ : ℝ → Fin 2 → ℂ} (h : SolvesValleyDirac v 0 κ_y ε ψ) (hε : ε ≠ 0)
    (hB : ∀ x : ℝ, ψ x 1 = 0) : ψ = 0 := by
  funext x; rw [funext_iff, Fin.forall_fin_two]
  have hBfun : (fun t ↦ ψ t 1) = 0 := funext hB
  refine ⟨?_, hB x⟩
  rw [h.phiA_eq_of_ne_zero hε x, hBfun, hB x]; simp

/-! ## Hyperbolic representation, boundary equations, and the spurious $z = 0$ mode -/

private lemma eq_const_of_hasDerivAt_zero {f : ℝ → ℂ} (h : ∀ x : ℝ, HasDerivAt f 0 x) (x : ℝ) :
    f x = f 0 :=
  is_const_of_deriv_eq_zero (fun t ↦ (h t).differentiableAt) (fun t ↦ (h t).deriv) x 0

/-- **Unique hyperbolic exponential decomposition**: for $z \in \mathbb{C}$ with
$z^2 = \kappa_y^2 - \varepsilon^2$ and $z \neq 0$, every twice-differentiable solution of
$-\phi_B''(x) + \kappa_y^2 \phi_B(x) = \varepsilon^2 \phi_B(x)$ on $\mathbb{R}$ admits a unique
pair $(C_1, C_2) \in \mathbb{C}^2$ such that $\phi_B(x) = C_1 e^{z x} + C_2 e^{-z x}$ on
$\mathbb{R}$. -/
theorem existsUnique_exp_of_second_order_ode {κ_y ε : ℝ} {z : ℂ}
    (hz_sq : z ^ 2 = (κ_y : ℂ) ^ 2 - (ε : ℂ) ^ 2) (hz : z ≠ 0) {φB : ℝ → ℂ}
    (hφ : Differentiable ℝ φB) (hφ' : Differentiable ℝ (deriv φB))
    (hode : ∀ x : ℝ, -deriv (deriv φB) x + (κ_y : ℂ) ^ 2 * φB x = (ε : ℂ) ^ 2 * φB x) :
    ∃! c : ℂ × ℂ, ∀ x : ℝ, φB x = c.1 * Complex.exp (z * x) + c.2 * Complex.exp (-z * x) := by
  have hdd : ∀ x : ℝ, deriv (deriv φB) x = z ^ 2 * φB x := fun x ↦ by
    linear_combination -hode x - hz_sq * φB x
  have hu_pos : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Complex.exp (-z * t) * (deriv φB t + z * φB t))
      0 x := fun x ↦ by
    have he := hasDerivAt_cexp_const_mul (-z) x
    have hm := (hφ' x).hasDerivAt.fun_add ((hφ x).hasDerivAt.const_mul z)
    convert he.fun_mul hm using 1
    simp only [hdd x, neg_mul]; ring
  have hu_neg : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Complex.exp (z * t) * (deriv φB t - z * φB t))
      0 x := fun x ↦ by
    have he := hasDerivAt_cexp_const_mul z x
    have hm := (hφ' x).hasDerivAt.fun_sub ((hφ x).hasDerivAt.const_mul z)
    convert he.fun_mul hm using 1
    rw [hdd x]; ring
  let C₁ : ℂ := (deriv φB 0 + z * φB 0) / (2 * z)
  let C₂ : ℂ := (z * φB 0 - deriv φB 0) / (2 * z)
  have h2z : (2 : ℂ) * z ≠ 0 := mul_ne_zero two_ne_zero hz
  refine ⟨(C₁, C₂), fun x ↦ ?_, ?_⟩
  · have hp := eq_const_of_hasDerivAt_zero hu_pos x
    have hn := eq_const_of_hasDerivAt_zero hu_neg x
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hp hn
    have hp' : deriv φB x + z * φB x = (deriv φB 0 + z * φB 0) * Complex.exp (z * x) := by
      calc deriv φB x + z * φB x
          = Complex.exp (z * x) * (Complex.exp (-z * x) * (deriv φB x + z * φB x)) := by
            rw [← mul_assoc, ← Complex.exp_add]; ring_nf; simp
        _ = (deriv φB 0 + z * φB 0) * Complex.exp (z * x) := by rw [hp, mul_comm]
    have hn' : deriv φB x - z * φB x = (deriv φB 0 - z * φB 0) * Complex.exp (-z * x) := by
      calc deriv φB x - z * φB x
          = Complex.exp (-z * x) * (Complex.exp (z * x) * (deriv φB x - z * φB x)) := by
            rw [← mul_assoc, ← Complex.exp_add]; ring_nf; simp
        _ = (deriv φB 0 - z * φB 0) * Complex.exp (-z * x) := by rw [hn, mul_comm]
    have hsum : 2 * z * φB x = (deriv φB 0 + z * φB 0) * Complex.exp (z * x) -
        (deriv φB 0 - z * φB 0) * Complex.exp (-z * x) := by linear_combination hp' - hn'
    dsimp only [C₁, C₂]
    field_simp [h2z]
    simp only [neg_mul] at hsum ⊢
    linear_combination hsum
  · rintro ⟨D₁, D₂⟩ hD
    have hD0 : φB 0 = D₁ + D₂ := by simpa using hD 0
    have hDderiv : HasDerivAt φB (z * D₁ - z * D₂) 0 := by
      rw [funext hD]
      have h1 := (hasDerivAt_cexp_const_mul z 0).const_mul D₁
      have h2 := (hasDerivAt_cexp_const_mul (-z) 0).const_mul D₂
      convert h1.fun_add h2 using 1
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]; ring
    have hd0 : deriv φB 0 = z * D₁ - z * D₂ := hDderiv.deriv
    ext <;> dsimp only [C₁, C₂] <;> rw [hD0, hd0] <;> field_simp [h2z] <;> ring

/-- **Equivalence between the zero-field second-order ODE and the hyperbolic exponential span**:
for $z^2 = \kappa_y^2 - \varepsilon^2$ with $z \neq 0$, $\phi_B : \mathbb{R} \to \mathbb{C}$ is
twice differentiable and solves $-\phi_B'' + \kappa_y^2 \phi_B = \varepsilon^2 \phi_B$ if and only
if $\phi_B(x) = C_1 e^{z x} + C_2 e^{-z x}$ for some $C_1, C_2 \in \mathbb{C}$. -/
theorem second_order_ode_iff_exists_exp {κ_y ε : ℝ} {z : ℂ}
    (hz_sq : z ^ 2 = (κ_y : ℂ) ^ 2 - (ε : ℂ) ^ 2) (hz : z ≠ 0) (φB : ℝ → ℂ) :
    (Differentiable ℝ φB ∧ Differentiable ℝ (deriv φB) ∧
        ∀ x : ℝ, -deriv (deriv φB) x + (κ_y : ℂ) ^ 2 * φB x = (ε : ℂ) ^ 2 * φB x) ↔
      ∃ C₁ C₂ : ℂ, ∀ x : ℝ, φB x = C₁ * Complex.exp (z * x) + C₂ * Complex.exp (-z * x) := by
  constructor
  · rintro ⟨hφ, hφ', hode⟩
    obtain ⟨⟨C₁, C₂⟩, hc, -⟩ := existsUnique_exp_of_second_order_ode hz_sq hz hφ hφ' hode
    exact ⟨C₁, C₂, hc⟩
  · rintro ⟨C₁, C₂, hφB⟩
    rw [funext hφB]
    have hd1 : ∀ x : ℝ, HasDerivAt
        (fun t : ℝ ↦ C₁ * Complex.exp (z * t) + C₂ * Complex.exp (-z * t))
        (C₁ * (z * Complex.exp (z * x)) + C₂ * (-z * Complex.exp (-z * x))) x := fun x ↦
      ((hasDerivAt_cexp_const_mul z x).const_mul C₁).fun_add
        ((hasDerivAt_cexp_const_mul (-z) x).const_mul C₂)
    have hderiv1 : deriv (fun t : ℝ ↦ C₁ * Complex.exp (z * t) + C₂ * Complex.exp (-z * t)) =
        fun x : ℝ ↦ (C₁ * z) * Complex.exp (z * x) + (-C₂ * z) * Complex.exp (-z * x) := by
      ext x; rw [(hd1 x).deriv]; ring
    have hd2 : ∀ x : ℝ, HasDerivAt
        (deriv (fun t : ℝ ↦ C₁ * Complex.exp (z * t) + C₂ * Complex.exp (-z * t)))
        ((C₁ * z) * (z * Complex.exp (z * x)) + (-C₂ * z) * (-z * Complex.exp (-z * x))) x := by
      intro x; rw [hderiv1]
      exact ((hasDerivAt_cexp_const_mul z x).const_mul (C₁ * z)).fun_add
        ((hasDerivAt_cexp_const_mul (-z) x).const_mul (-C₂ * z))
    refine ⟨fun x ↦ (hd1 x).differentiableAt, fun x ↦ (hd2 x).differentiableAt, fun x ↦ ?_⟩
    rw [(hd2 x).deriv]
    linear_combination -(C₁ * Complex.exp (z * x) + C₂ * Complex.exp (-z * x)) * hz_sq

/-- **Left hard-wall boundary equation**: $C_1 e^{-z L / 2} + C_2 e^{z L / 2} = 0$ is equivalent
to $C_1 = -C_2 e^{z L}$. -/
theorem exp_neg_half_bc_iff (z : ℂ) (L : ℝ) (C₁ C₂ : ℂ) :
    C₁ * Complex.exp (-z * L / 2) + C₂ * Complex.exp (z * L / 2) = 0 ↔
      C₁ = -C₂ * Complex.exp (z * L) := by
  constructor
  · intro h
    have hmul := congrArg (· * Complex.exp (z * L / 2)) h
    simp only [add_mul, zero_mul, mul_assoc, ← Complex.exp_add] at hmul
    have h1 : -z * (L : ℂ) / 2 + z * (L : ℂ) / 2 = 0 := by ring
    have h2 : z * (L : ℂ) / 2 + z * (L : ℂ) / 2 = z * (L : ℂ) := by ring
    rw [h1, h2, Complex.exp_zero, mul_one] at hmul
    linear_combination hmul
  · intro h
    rw [h, mul_assoc, ← Complex.exp_add]
    have h1 : z * (L : ℂ) + -z * (L : ℂ) / 2 = z * (L : ℂ) / 2 := by ring
    rw [h1]; ring

private lemma exp_neg_half_bc_iff_c2 (z : ℂ) (L : ℝ) (C₁ C₂ : ℂ) :
    C₁ * Complex.exp (-z * L / 2) + C₂ * Complex.exp (z * L / 2) = 0 ↔
      C₂ = -C₁ * Complex.exp (-z * L) := by
  rw [add_comm]
  simpa [neg_neg] using exp_neg_half_bc_iff (-z) L C₂ C₁

/-- **Right hard-wall secular substitution**: substituting $C_2 = -C_1 e^{-z L}$ into
$C_1 e^{z L / 2} + C_2 e^{-z L / 2}$ yields $2 e^{-z L / 2} C_1 \sinh(z L)$. -/
theorem exp_pos_half_bc_sub_c2 (z : ℂ) (L : ℝ) (C₁ : ℂ) :
    C₁ * Complex.exp (z * L / 2) + (-C₁ * Complex.exp (-z * L)) * Complex.exp (-z * L / 2) =
      2 * Complex.exp (-z * L / 2) * C₁ * Complex.sinh (z * L) := by
  rw [Complex.sinh]
  have h1 : Complex.exp (-z * (L : ℂ) / 2) * Complex.exp (z * (L : ℂ)) =
      Complex.exp (z * (L : ℂ) / 2) := by rw [← Complex.exp_add]; congr 1; ring
  have h2 : Complex.exp (-z * (L : ℂ)) * Complex.exp (-z * (L : ℂ) / 2) =
      Complex.exp (-z * (L : ℂ) / 2) * Complex.exp (-(z * (L : ℂ))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  linear_combination -C₁ * h2 - C₁ * h1

/-- **Combined hyperbolic boundary system**: the boundary conditions at $x = \mp L/2$ are
equivalent to $C_2 = -C_1 e^{-z L}$ together with $2 e^{-z L / 2} C_1 \sinh(z L) = 0$. -/
theorem hyperbolic_hardWallBC_iff (z : ℂ) (L : ℝ) (C₁ C₂ : ℂ) :
    (C₁ * Complex.exp (-z * L / 2) + C₂ * Complex.exp (z * L / 2) = 0 ∧
        C₁ * Complex.exp (z * L / 2) + C₂ * Complex.exp (-z * L / 2) = 0) ↔
      (C₂ = -C₁ * Complex.exp (-z * L) ∧
        2 * Complex.exp (-z * L / 2) * C₁ * Complex.sinh (z * L) = 0) := by
  rw [exp_neg_half_bc_iff_c2]
  exact and_congr_right fun hC₂ ↦ by rw [hC₂, exp_pos_half_bc_sub_c2]

private lemma exp_bc_pair_of_eq {φB : ℝ → ℂ} {z C₁ C₂ : ℂ} {L : ℝ}
    (hc : ∀ x : ℝ, φB x = C₁ * Complex.exp (z * x) + C₂ * Complex.exp (-z * x))
    (hbc : φB (-L / 2) = 0 ∧ φB (L / 2) = 0) :
    C₁ * Complex.exp (-z * L / 2) + C₂ * Complex.exp (z * L / 2) = 0 ∧
      C₁ * Complex.exp (z * L / 2) + C₂ * Complex.exp (-z * L / 2) = 0 := by
  obtain ⟨h1, h2⟩ := hbc
  rw [hc (-L / 2)] at h1; rw [hc (L / 2)] at h2
  refine ⟨?_, ?_⟩
  · convert h1 using 2 <;> (congr 2; push_cast; ring)
  · convert h2 using 2 <;> (congr 2; push_cast; ring)

/-- **Spurious $z = 0$ theorem for $\phi_B$**: when $0 < L$ and $\varepsilon^2 = \kappa_y^2$, every
confined valley Dirac mode at $F = 0$ has identically vanishing $\phi_B(x) = \psi(x)_1 = 0$. -/
theorem phiB_eq_zero_of_sq_eq {v : Valley} {κ_y ε L : ℝ} {ψ : ℝ → Fin 2 → ℂ}
    (hL : 0 < L) (hsq : ε ^ 2 = κ_y ^ 2) (hmode : IsValleyDiracMode v 0 κ_y ε L ψ) (x : ℝ) :
    ψ x 1 = 0 := by
  obtain ⟨hsol, hbc⟩ := (isValleyDiracMode_iff v 0 κ_y ε L ψ).mp hmode
  rw [satisfiesHardWallBC_iff] at hbc
  have hsq_c : (κ_y : ℂ) ^ 2 - (ε : ℂ) ^ 2 = 0 := by exact_mod_cast sub_eq_zero.mpr hsq.symm
  have hd_const : ∀ t : ℝ, deriv (fun s ↦ ψ s 1) t = deriv (fun s ↦ ψ s 1) 0 := fun t ↦
    eq_const_of_hasDerivAt_zero (fun s ↦ by
      simpa [hsq_c] using hsol.hasDerivAt_deriv_one s) t
  let A : ℂ := deriv (fun s ↦ ψ s 1) 0
  have hlin_const : ∀ t : ℝ, ψ t 1 - A * t = ψ 0 1 - A * (0 : ℝ) := fun t ↦
    eq_const_of_hasDerivAt_zero (fun s ↦ by
      have hd1 : HasDerivAt (fun u ↦ ψ u 1) A s := by
        simpa [A, hd_const s] using (hsol.differentiable_one s).hasDerivAt
      have hd2 : HasDerivAt (fun u : ℝ ↦ A * (u : ℂ)) A s := by
        simpa using ((hasDerivAt_id (s : ℂ)).const_mul A).comp_ofReal
      simpa using hd1.fun_sub hd2) t
  let B : ℂ := ψ 0 1
  have hform : ∀ t : ℝ, ψ t 1 = A * t + B := fun t ↦ by
    have ht := hlin_const t
    simp only [Complex.ofReal_zero, mul_zero, sub_zero] at ht
    linear_combination ht
  have hneg := hbc.1; rw [hform (-L / 2)] at hneg
  have hpos := hbc.2; rw [hform (L / 2)] at hpos
  push_cast at hneg hpos
  have hB : B = 0 := by linear_combination (hneg + hpos) / 2
  have hAL : A * (L : ℂ) = 0 := by linear_combination hpos - hneg
  have hA : A = 0 := (mul_eq_zero.mp hAL).resolve_right (Complex.ofReal_ne_zero.mpr hL.ne')
  simp [hform x, hA, hB]

/-- **Spurious $z = 0$ theorem for nonzero energy**: when $0 < L$, $\varepsilon \neq 0$, and
$\varepsilon^2 = \kappa_y^2$, every `IsValleyDiracMode v 0 κ_y ε L ψ` satisfies $\psi = 0$. -/
theorem isValleyDiracMode_eq_zero_of_sq_eq {v : Valley} {κ_y ε L : ℝ} {ψ : ℝ → Fin 2 → ℂ}
    (hL : 0 < L) (hε : ε ≠ 0) (hsq : ε ^ 2 = κ_y ^ 2)
    (hmode : IsValleyDiracMode v 0 κ_y ε L ψ) : ψ = 0 :=
  ((isValleyDiracMode_iff v 0 κ_y ε L ψ).mp hmode).1.eq_zero_of_phiB_eq_zero hε
    (phiB_eq_zero_of_sq_eq hL hsq hmode)

/-! ## Standing-wave secular equation, bulk quantization, and normalized bulk spinors -/

/-- **Standing-wave secular condition**: for $z = i \kappa_x$, the homogeneous boundary system
admits a nontrivial solution $(C_1, C_2) \neq (0, 0)$ if and only if $\sin(\kappa_x L) = 0$. -/
theorem standing_wave_bc_iff_sin_eq_zero (κ_x L : ℝ) :
    (∃ C₁ C₂ : ℂ, (C₁ ≠ 0 ∨ C₂ ≠ 0) ∧
        C₁ * Complex.exp (-I * κ_x * L / 2) + C₂ * Complex.exp (I * κ_x * L / 2) = 0 ∧
        C₁ * Complex.exp (I * κ_x * L / 2) + C₂ * Complex.exp (-I * κ_x * L / 2) = 0) ↔
      Real.sin (κ_x * L) = 0 := by
  have hsinh : Complex.sinh ((I * κ_x) * L) = I * (Real.sin (κ_x * L) : ℂ) := by
    have harg : (I * (κ_x : ℂ)) * (L : ℂ) = ((κ_x * L : ℝ) : ℂ) * I := by push_cast; ring
    rw [harg, Complex.sinh_mul_I, Complex.ofReal_sin, mul_comm]
  constructor
  · rintro ⟨C₁, C₂, hne, h1, h2⟩
    have h1' : C₁ * Complex.exp (-(I * κ_x) * L / 2) + C₂ * Complex.exp ((I * κ_x) * L / 2) = 0 :=
      by simpa [neg_mul] using h1
    have h2' : C₁ * Complex.exp ((I * κ_x) * L / 2) + C₂ * Complex.exp (-(I * κ_x) * L / 2) = 0 :=
      by simpa [neg_mul] using h2
    obtain ⟨hC₂, hsec⟩ := (hyperbolic_hardWallBC_iff (I * κ_x) L C₁ C₂).mp ⟨h1', h2'⟩
    have hC₁ : C₁ ≠ 0 := by
      rcases hne with hC₁ | hC₂_ne
      · exact hC₁
      · intro h0; apply hC₂_ne; simp [hC₂, h0]
    rw [hsinh] at hsec
    have hcoeff : 2 * Complex.exp (-(I * κ_x) * L / 2) * C₁ * I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)) hC₁)
        Complex.I_ne_zero
    have hsec' : (2 * Complex.exp (-(I * κ_x) * L / 2) * C₁ * I) * (Real.sin (κ_x * L) : ℂ) = 0 :=
      by linear_combination hsec
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hsec').resolve_left hcoeff)
  · intro hsin
    refine ⟨1, -Complex.exp (-(I * κ_x) * L), Or.inl one_ne_zero, ?_⟩
    have hbc := (hyperbolic_hardWallBC_iff (I * κ_x) L 1 (-Complex.exp (-(I * κ_x) * L))).mpr
      ⟨by simp, by rw [hsinh, hsin]; simp⟩
    simpa [neg_mul] using hbc

/-- **Transverse momentum quantization**: for $0 < L$ and $\kappa_x \neq 0$, the standing-wave
boundary system admits a nontrivial solution iff $\kappa_x = \pi n / L$ for some $n \in
\mathbb{Z} \setminus \{0\}$. -/
theorem standing_wave_bc_iff_quantized {κ_x L : ℝ} (hL : 0 < L) (hκx : κ_x ≠ 0) :
    (∃ C₁ C₂ : ℂ, (C₁ ≠ 0 ∨ C₂ ≠ 0) ∧
        C₁ * Complex.exp (-I * κ_x * L / 2) + C₂ * Complex.exp (I * κ_x * L / 2) = 0 ∧
        C₁ * Complex.exp (I * κ_x * L / 2) + C₂ * Complex.exp (-I * κ_x * L / 2) = 0) ↔
      ∃ n : ℤ, n ≠ 0 ∧ κ_x = Real.pi * n / L := by
  rw [standing_wave_bc_iff_sin_eq_zero, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hκ_eq : κ_x = Real.pi * n / L := by rw [eq_div_iff hL.ne']; linarith
    refine ⟨n, ?_, hκ_eq⟩
    rintro rfl; simp [hκx] at hκ_eq
  · rintro ⟨n, -, rfl⟩
    exact ⟨n, by field_simp [hL.ne']⟩

/-- Quantized transverse momentum $\kappa_x(L, n) = \pi n / L$ of the $n$-th standing-wave band. -/
noncomputable def transverseMomentum (L : ℝ) (n : ℕ) : ℝ := Real.pi * n / L
/-- Defining formula for `Papers.arxiv_2409_04595.transverseMomentum`. -/
theorem transverseMomentum_def (L : ℝ) (n : ℕ) : transverseMomentum L n = Real.pi * n / L := (rfl)

/-- Positive-branch bulk band energy
$\varepsilon_n(\kappa_y, L) = \sqrt{\kappa_y^2 + (\pi n / L)^2}$. -/
noncomputable def bulkEnergy (κ_y L : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (κ_y ^ 2 + (transverseMomentum L n) ^ 2)
/-- Defining formula for `Papers.arxiv_2409_04595.bulkEnergy`. -/
theorem bulkEnergy_def (κ_y L : ℝ) (n : ℕ) :
    bulkEnergy κ_y L n = Real.sqrt (κ_y ^ 2 + (transverseMomentum L n) ^ 2) := (rfl)

/-- Spinor sublattice phase $\varphi = \arcsin(\kappa_y / \sqrt{\kappa_y^2 + \kappa_x^2})$. -/
noncomputable def bulkPhase (κ_y L : ℝ) (n : ℕ) : ℝ :=
  Real.arcsin (κ_y / bulkEnergy κ_y L n)
/-- Defining formula for `Papers.arxiv_2409_04595.bulkPhase`. -/
theorem bulkPhase_def (κ_y L : ℝ) (n : ℕ) :
    bulkPhase κ_y L n = Real.arcsin (κ_y / bulkEnergy κ_y L n) := (rfl)

/-- Normalized bulk mode spinor on a stripe of width $L$, with valley-resolved sublattice-$A$
phase shift $-\mathrm{sign}(v) \varphi$ (`+\varphi` in $\mathbf{K}'$, `-\varphi` in $\mathbf{K}$).
-/
noncomputable def bulkModeSpinor (v : Valley) (bandSign : ℝ) (κ_y L : ℝ) (n : ℕ) (x : ℝ) :
    Fin 2 → ℂ :=
  ![(bandSign / Real.sqrt L : ℝ) *
      (Real.cos (transverseMomentum L n * (L / 2 - x) - v.sign * bulkPhase κ_y L n) : ℂ),
    -(I / (Real.sqrt L : ℂ)) * (Real.sin (transverseMomentum L n * (L / 2 - x)) : ℂ)]

/-- Defining formula for `Papers.arxiv_2409_04595.bulkModeSpinor`. -/
theorem bulkModeSpinor_def (v : Valley) (bandSign : ℝ) (κ_y L : ℝ) (n : ℕ) (x : ℝ) :
    bulkModeSpinor v bandSign κ_y L n x =
      ![(bandSign / Real.sqrt L : ℝ) *
          (Real.cos (transverseMomentum L n * (L / 2 - x) - v.sign * bulkPhase κ_y L n) : ℂ),
        -(I / (Real.sqrt L : ℂ)) * (Real.sin (transverseMomentum L n * (L / 2 - x)) : ℂ)] := (rfl)

@[simp] theorem bulkModeSpinor_apply_zero (v : Valley) (bandSign : ℝ) (κ_y L : ℝ) (n : ℕ)
    (x : ℝ) :
    bulkModeSpinor v bandSign κ_y L n x 0 = (bandSign / Real.sqrt L : ℝ) *
      (Real.cos (transverseMomentum L n * (L / 2 - x) - v.sign * bulkPhase κ_y L n) : ℂ) := (rfl)

@[simp] theorem bulkModeSpinor_apply_one (v : Valley) (bandSign : ℝ) (κ_y L : ℝ) (n : ℕ)
    (x : ℝ) :
    bulkModeSpinor v bandSign κ_y L n x 1 =
      -(I / (Real.sqrt L : ℂ)) * (Real.sin (transverseMomentum L n * (L / 2 - x)) : ℂ) := (rfl)

/-- For $0 < L$ and $0 < n$, `transverseMomentum L n` is strictly positive. -/
theorem transverseMomentum_pos {L : ℝ} {n : ℕ} (hL : 0 < L) (hn : 0 < n) :
    0 < transverseMomentum L n := by
  rw [transverseMomentum_def]
  exact div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr hn)) hL

/-- Squared dispersion identity `bulkEnergy κ_y L n ^ 2 = κ_y ^ 2 + transverseMomentum L n ^ 2`. -/
@[simp] theorem bulkEnergy_sq (κ_y L : ℝ) (n : ℕ) :
    (bulkEnergy κ_y L n) ^ 2 = κ_y ^ 2 + (transverseMomentum L n) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- For $0 < L$ and $0 < n$, `bulkEnergy κ_y L n` is strictly positive. -/
theorem bulkEnergy_pos (κ_y : ℝ) {L : ℝ} {n : ℕ} (hL : 0 < L) (hn : 0 < n) :
    0 < bulkEnergy κ_y L n := by
  rw [bulkEnergy_def]
  have hκx := transverseMomentum_pos hL hn
  exact Real.sqrt_pos.mpr (by positivity)

private lemma sin_bulkPhase (κ_y : ℝ) {L : ℝ} {n : ℕ} (hL : 0 < L) (hn : 0 < n) :
    Real.sin (bulkPhase κ_y L n) = κ_y / bulkEnergy κ_y L n := by
  rw [bulkPhase_def]
  have hκx := transverseMomentum_pos hL hn
  have hden : 0 < κ_y ^ 2 + (transverseMomentum L n) ^ 2 := by positivity
  have hsq : (κ_y / bulkEnergy κ_y L n) ^ 2 ≤ 1 := by
    rw [div_pow, bulkEnergy_sq, div_le_one hden]
    linarith [sq_nonneg (transverseMomentum L n)]
  have habs := abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hsq))
  exact Real.sin_arcsin habs.1 habs.2

private lemma cos_bulkPhase (κ_y : ℝ) {L : ℝ} {n : ℕ} (hL : 0 < L) (hn : 0 < n) :
    Real.cos (bulkPhase κ_y L n) = transverseMomentum L n / bulkEnergy κ_y L n := by
  rw [bulkPhase_def, Real.cos_arcsin]
  have hE := bulkEnergy_pos κ_y hL hn
  have hκx := transverseMomentum_pos hL hn
  have hrad : 1 - (κ_y / bulkEnergy κ_y L n) ^ 2 =
      (transverseMomentum L n / bulkEnergy κ_y L n) ^ 2 := by
    rw [div_pow, div_pow, bulkEnergy_sq]
    have hden : κ_y ^ 2 + (transverseMomentum L n) ^ 2 ≠ 0 := by positivity
    field_simp [hden]; ring
  rw [hrad, Real.sqrt_sq (div_pos hκx hE).le]

private lemma hasDerivAt_phase_arg (κ_x L c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ κ_x * (L / 2 - t) - c) (-κ_x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ L / 2 - t) (-1) x := by
    simpa using (hasDerivAt_const x (L / 2)).fun_sub (hasDerivAt_id x)
  simpa using (h1.const_mul κ_x).sub_const c

private lemma hasDerivAt_sin_phase (κ_x L x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (κ_x * (L / 2 - t)))
      (-κ_x * Real.cos (κ_x * (L / 2 - x))) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ κ_x * (L / 2 - t)) (-κ_x) x := by
    simpa using hasDerivAt_phase_arg κ_x L 0 x
  simpa [mul_comm] using h1.sin

private lemma hasDerivAt_cos_phase (κ_x L c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (κ_x * (L / 2 - t) - c))
      (κ_x * Real.sin (κ_x * (L / 2 - x) - c)) x := by
  convert (hasDerivAt_phase_arg κ_x L c x).cos using 1; ring

/-- **Erratum disproof for the literal $+\varphi$ bulk spinor in valley $\mathbf{K}$**: at
$L = \pi > 0$, $n = 1 > 0$, and $\kappa_y = 1$, the spinor with $+\varphi$ instead of $-\varphi$ in
its upper component fails to solve `SolvesValleyDirac .K 0 1 (bulkEnergy 1 Real.pi 1)`. -/
theorem erratum_bulkSpinor_literal_K_valley :
    let ψ_lit : ℝ → Fin 2 → ℂ := fun x ↦
      ![(1 / Real.sqrt Real.pi : ℝ) *
          (Real.cos (transverseMomentum Real.pi 1 * (Real.pi / 2 - x) +
            bulkPhase 1 Real.pi 1) : ℂ),
        -(I / (Real.sqrt Real.pi : ℂ)) *
          (Real.sin (transverseMomentum Real.pi 1 * (Real.pi / 2 - x)) : ℂ)]
    0 < Real.pi ∧ (0 < (1 : ℕ)) ∧ ¬ SolvesValleyDirac .K 0 1 (bulkEnergy 1 Real.pi 1) ψ_lit := by
  intro ψ_lit
  refine ⟨Real.pi_pos, Nat.one_pos, fun hsol ↦ ?_⟩
  have hκx : transverseMomentum Real.pi 1 = 1 := by
    rw [transverseMomentum_def]; simp [Real.pi_ne_zero]
  obtain ⟨φA', φB', -, hdB, heqB, -⟩ :=
    (solvesValleyDirac_zero_field_iff .K 1 (bulkEnergy 1 Real.pi 1) ψ_lit).mp hsol (Real.pi / 4)
  have hp : transverseMomentum Real.pi 1 * (Real.pi / 2 - Real.pi / 4) = Real.pi / 4 := by
    rw [hκx]; ring
  have hdB_true : HasDerivAt (fun t ↦ ψ_lit t 1)
      ((I / (Real.sqrt Real.pi : ℂ)) * (Real.cos (Real.pi / 4) : ℂ)) (Real.pi / 4) := by
    change HasDerivAt (fun t : ℝ ↦ -(I / (Real.sqrt Real.pi : ℂ)) *
      (Real.sin (transverseMomentum Real.pi 1 * (Real.pi / 2 - t)) : ℂ)) _ (Real.pi / 4)
    convert ((hasDerivAt_sin_phase (transverseMomentum Real.pi 1) Real.pi
      (Real.pi / 4)).ofReal_comp).const_mul (-(I / (Real.sqrt Real.pi : ℂ))) using 1
    rw [hp, hκx]; simp only [neg_one_mul, Complex.ofReal_neg]; ring
  have hφB'_eq : φB' = (I / (Real.sqrt Real.pi : ℂ)) * (Real.cos (Real.pi / 4) : ℂ) :=
    hdB.unique hdB_true
  have hsinφ := sin_bulkPhase 1 Real.pi_pos Nat.one_pos
  have hcosφ := cos_bulkPhase 1 Real.pi_pos Nat.one_pos
  rw [hκx] at hcosφ
  have hψ0 : (bulkEnergy 1 Real.pi 1 : ℂ) * ψ_lit (Real.pi / 4) 0 = 0 := by
    change (bulkEnergy 1 Real.pi 1 : ℂ) * ((1 / Real.sqrt Real.pi : ℝ) *
      (Real.cos (transverseMomentum Real.pi 1 * (Real.pi / 2 - Real.pi / 4) +
        bulkPhase 1 Real.pi 1) : ℂ)) = 0
    rw [hp, Real.cos_add, hcosφ, hsinφ, Real.cos_pi_div_four, Real.sin_pi_div_four]; simp
  have hψ1 : ψ_lit (Real.pi / 4) 1 =
      -(I / (Real.sqrt Real.pi : ℂ)) * (Real.sin (Real.pi / 4) : ℂ) := by
    change -(I / (Real.sqrt Real.pi : ℂ)) *
      (Real.sin (transverseMomentum Real.pi 1 * (Real.pi / 2 - Real.pi / 4)) : ℂ) = _
    rw [hp]
  rw [hφB'_eq, hψ0, hψ1, Valley.sign_K, Complex.ofReal_one, Real.cos_pi_div_four,
    Real.sin_pi_div_four] at heqB
  simp only [Complex.ofReal_div, Complex.ofReal_ofNat] at heqB
  have hsqrt_pi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hcontra : (Real.sqrt 2 : ℂ) / (Real.sqrt Real.pi : ℂ) = 0 := by
    linear_combination heqB + ((Real.sqrt 2 : ℂ) / (Real.sqrt Real.pi : ℂ)) * Complex.I_sq
  exact div_ne_zero hsqrt2 hsqrt_pi hcontra

private lemma cos_sign_mul (v : Valley) (x : ℝ) : Real.cos (v.sign * x) = Real.cos x := by
  cases v <;> simp

private lemma sin_sign_mul (v : Valley) (x : ℝ) : Real.sin (v.sign * x) = v.sign * Real.sin x := by
  cases v <;> simp

/-- **Normalized bulk spinor solves the confined valley Dirac problem**: for $0 < L$, $0 < n$, and
`bandSign ∈ {1, -1}`, `bulkModeSpinor v bandSign κ_y L n` satisfies `IsValleyDiracMode` at energy
`bandSign * bulkEnergy κ_y L n`. -/
theorem isValleyDiracMode_bulkModeSpinor (v : Valley) {bandSign : ℝ} (κ_y : ℝ) {L : ℝ} {n : ℕ}
    (hL : 0 < L) (hn : 0 < n) (hband : bandSign = 1 ∨ bandSign = -1) :
    IsValleyDiracMode v 0 κ_y (bandSign * bulkEnergy κ_y L n) L
      (bulkModeSpinor v bandSign κ_y L n) := by
  have hb_sq : bandSign ^ 2 = 1 := by rcases hband with rfl | rfl <;> norm_num
  have hE_pos := bulkEnergy_pos κ_y hL hn
  have hE_sin : bulkEnergy κ_y L n * Real.sin (bulkPhase κ_y L n) = κ_y := by
    rw [sin_bulkPhase κ_y hL hn, mul_div_cancel₀ _ hE_pos.ne']
  have hE_cos : bulkEnergy κ_y L n * Real.cos (bulkPhase κ_y L n) = transverseMomentum L n := by
    rw [cos_bulkPhase κ_y hL hn, mul_div_cancel₀ _ hE_pos.ne']
  rw [isValleyDiracMode_iff]
  refine ⟨?_, ?_⟩
  · rw [solvesValleyDirac_zero_field_iff]
    intro x
    let κ_x := transverseMomentum L n
    let φ := bulkPhase κ_y L n
    let θ := κ_x * (L / 2 - x)
    let α := θ - v.sign * φ
    have hdA : HasDerivAt (fun t ↦ bulkModeSpinor v bandSign κ_y L n t 0)
        (((bandSign / Real.sqrt L : ℝ) : ℂ) * ((κ_x * Real.sin α : ℝ) : ℂ)) x :=
      ((hasDerivAt_cos_phase κ_x L (v.sign * φ) x).ofReal_comp).const_mul
        ((bandSign / Real.sqrt L : ℝ) : ℂ)
    have hdB : HasDerivAt (fun t ↦ bulkModeSpinor v bandSign κ_y L n t 1)
        ((I / (Real.sqrt L : ℂ)) * ((κ_x * Real.cos θ : ℝ) : ℂ)) x := by
      simp only [bulkModeSpinor_apply_one]
      convert ((hasDerivAt_sin_phase κ_x L x).ofReal_comp).const_mul
        (-(I / (Real.sqrt L : ℂ))) using 1
      simp only [Complex.ofReal_mul, Complex.ofReal_neg]; ring
    refine ⟨_, _, hdA, hdB, ?_, ?_⟩
    · simp only [bulkModeSpinor_apply_zero, bulkModeSpinor_apply_one]
      have htrig : κ_x * Real.cos θ + v.sign * κ_y * Real.sin θ =
          bulkEnergy κ_y L n * Real.cos α := by
        calc κ_x * Real.cos θ + v.sign * κ_y * Real.sin θ
            = (bulkEnergy κ_y L n * Real.cos φ) * Real.cos θ +
                v.sign * (bulkEnergy κ_y L n * Real.sin φ) * Real.sin θ := by
              dsimp only [κ_x, φ]; rw [hE_cos, hE_sin]
          _ = bulkEnergy κ_y L n * Real.cos α := by
              dsimp only [α]; rw [Real.cos_sub, cos_sign_mul, sin_sign_mul]; ring
      have htrig_c : (κ_x : ℂ) * (Real.cos θ : ℂ) + (v.sign : ℂ) * (κ_y : ℂ) * (Real.sin θ : ℂ) =
          (bulkEnergy κ_y L n : ℂ) * (Real.cos α : ℂ) := by exact_mod_cast htrig
      have hb_c : (bandSign : ℂ) ^ 2 = 1 := by exact_mod_cast hb_sq
      dsimp only [θ, α, κ_x, φ] at htrig_c ⊢
      simp only [Complex.ofReal_mul, Complex.ofReal_div]
      linear_combination (htrig_c - ((transverseMomentum L n : ℂ) *
        (Real.cos (transverseMomentum L n * (L / 2 - x)) : ℂ) + (v.sign : ℂ) * (κ_y : ℂ) *
          (Real.sin (transverseMomentum L n * (L / 2 - x)) : ℂ)) * Complex.I_sq -
        (bulkEnergy κ_y L n : ℂ) *
          (Real.cos (transverseMomentum L n * (L / 2 - x) - v.sign * bulkPhase κ_y L n) : ℂ) *
            hb_c) / (Real.sqrt L : ℂ)
    · simp only [bulkModeSpinor_apply_zero, bulkModeSpinor_apply_one]
      have htrig : κ_x * Real.sin α + v.sign * κ_y * Real.cos α =
          bulkEnergy κ_y L n * Real.sin θ := by
        calc κ_x * Real.sin α + v.sign * κ_y * Real.cos α
            = (bulkEnergy κ_y L n * Real.cos φ) * Real.sin α +
                v.sign * (bulkEnergy κ_y L n * Real.sin φ) * Real.cos α := by
              dsimp only [κ_x, φ]; rw [hE_cos, hE_sin]
          _ = bulkEnergy κ_y L n * Real.sin θ := by
              have hθ_eq : θ = α + v.sign * φ := by dsimp only [α]; ring
              rw [hθ_eq, Real.sin_add, cos_sign_mul, sin_sign_mul]; ring
      have htrig_c : (κ_x : ℂ) * (Real.sin α : ℂ) + (v.sign : ℂ) * (κ_y : ℂ) * (Real.cos α : ℂ) =
          (bulkEnergy κ_y L n : ℂ) * (Real.sin θ : ℂ) := by exact_mod_cast htrig
      dsimp only [θ, α, κ_x, φ] at htrig_c ⊢
      simp only [Complex.ofReal_mul, Complex.ofReal_div]
      linear_combination -I * ((bandSign : ℂ) / (Real.sqrt L : ℂ)) * htrig_c
  · rw [satisfiesHardWallBC_iff]
    simp only [bulkModeSpinor_apply_one, transverseMomentum_def]
    have h1 : Real.pi * (n : ℝ) / L * (L / 2 - -L / 2) = (n : ℝ) * Real.pi := by
      field_simp [hL.ne']; ring
    have h2 : Real.pi * (n : ℝ) / L * (L / 2 - L / 2) = 0 := by ring
    rw [h1, h2, Real.sin_nat_mul_pi, Real.sin_zero]; simp

/-- For $0 < L$ and $0 < n$, `bulkModeSpinor v bandSign κ_y L n` is nonzero. -/
theorem bulkModeSpinor_ne_zero (v : Valley) (bandSign κ_y : ℝ) {L : ℝ} {n : ℕ}
    (hL : 0 < L) (hn : 0 < n) : bulkModeSpinor v bandSign κ_y L n ≠ 0 := by
  intro h0
  let x₀ : ℝ := L / 2 - L / (2 * (n : ℝ))
  have hx := congrArg (fun f ↦ f x₀ 1) h0
  simp only [bulkModeSpinor_apply_one, Pi.zero_apply, transverseMomentum_def] at hx
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have harg : Real.pi * (n : ℝ) / L * (L / 2 - x₀) = Real.pi / 2 := by
    dsimp only [x₀]; field_simp [hL.ne', hn_ne]; ring
  rw [harg, Real.sin_pi_div_two, Complex.ofReal_one, mul_one, neg_eq_zero] at hx
  exact div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hL).ne') hx

private lemma natAbs_cast_sq (n : ℤ) : ((n.natAbs : ℕ) : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
  rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]

/-- **Complete zero-field nonzero-energy spectrum**: for $0 < L$ and $\varepsilon \neq 0$, a
nontrivial confined mode `IsValleyDiracMode v 0 κ_y ε L ψ` exists if and only if
$\varepsilon^2 = \kappa_y^2 + (\pi n / L)^2$ for some nonzero integer $n \in \mathbb{Z}$. -/
theorem exists_nontrivial_isValleyDiracMode_zero_field_iff (v : Valley) (κ_y : ℝ) {ε L : ℝ}
    (hL : 0 < L) (hε : ε ≠ 0) :
    (∃ ψ : ℝ → Fin 2 → ℂ, ψ ≠ 0 ∧ IsValleyDiracMode v 0 κ_y ε L ψ) ↔
      ∃ n : ℤ, n ≠ 0 ∧ ε ^ 2 = κ_y ^ 2 + (Real.pi * n / L) ^ 2 := by
  constructor
  · rintro ⟨ψ, hψ_ne, hmode⟩
    obtain ⟨hsol, hbc⟩ := (isValleyDiracMode_iff v 0 κ_y ε L ψ).mp hmode
    rw [satisfiesHardWallBC_iff] at hbc
    have hB_ne : ∃ x : ℝ, ψ x 1 ≠ 0 := by
      by_contra! hB0; exact hψ_ne (hsol.eq_zero_of_phiB_eq_zero hε hB0)
    rcases lt_trichotomy (ε ^ 2) (κ_y ^ 2) with hlt | heq | hgt
    · exfalso
      let r : ℝ := Real.sqrt (κ_y ^ 2 - ε ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
      have hz_sq : ((r : ℂ)) ^ 2 = (κ_y : ℂ) ^ 2 - (ε : ℂ) ^ 2 := by
        exact_mod_cast Real.sq_sqrt (sub_pos.mpr hlt).le
      obtain ⟨⟨C₁, C₂⟩, hc, -⟩ := existsUnique_exp_of_second_order_ode hz_sq
        (Complex.ofReal_ne_zero.mpr hr_pos.ne') hsol.differentiable_one
        hsol.differentiable_deriv_one hsol.neg_deriv_deriv_one_add_sq
      obtain ⟨hC₂, hsec⟩ := (hyperbolic_hardWallBC_iff (r : ℂ) L C₁ C₂).mp
        (exp_bc_pair_of_eq hc hbc)
      have hsinh_ne : Complex.sinh ((r : ℂ) * (L : ℂ)) ≠ 0 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_sinh]
        exact Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr (mul_pos hr_pos hL)).ne'
      have hC₁ : C₁ = 0 := by
        rcases mul_eq_zero.mp hsec with hleft | hsinh
        · rcases mul_eq_zero.mp hleft with hexp | hC₁
          · exact False.elim (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _) hexp)
          · exact hC₁
        · exact False.elim (hsinh_ne hsinh)
      obtain ⟨x₀, hx₀⟩ := hB_ne; apply hx₀; simp [hc x₀, hC₂, hC₁]
    · exact False.elim (hψ_ne (isValleyDiracMode_eq_zero_of_sq_eq hL hε heq hmode))
    · let κ_x : ℝ := Real.sqrt (ε ^ 2 - κ_y ^ 2)
      have hκx_pos : 0 < κ_x := Real.sqrt_pos.mpr (sub_pos.mpr hgt)
      have hz_sq : (I * (κ_x : ℂ)) ^ 2 = (κ_y : ℂ) ^ 2 - (ε : ℂ) ^ 2 := by
        have hsq : κ_x ^ 2 = ε ^ 2 - κ_y ^ 2 := Real.sq_sqrt (sub_pos.mpr hgt).le
        have hsq_c : (κ_x : ℂ) ^ 2 = (ε : ℂ) ^ 2 - (κ_y : ℂ) ^ 2 := by exact_mod_cast hsq
        linear_combination (κ_x : ℂ) ^ 2 * Complex.I_sq - hsq_c
      have hz_ne : I * (κ_x : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hκx_pos.ne')
      obtain ⟨⟨C₁, C₂⟩, hc, -⟩ := existsUnique_exp_of_second_order_ode hz_sq hz_ne
        hsol.differentiable_one hsol.differentiable_deriv_one hsol.neg_deriv_deriv_one_add_sq
      have hC_ne : C₁ ≠ 0 ∨ C₂ ≠ 0 := by
        by_contra! hC0
        obtain ⟨x₀, hx₀⟩ := hB_ne; apply hx₀; simp [hc x₀, hC0.1, hC0.2]
      obtain ⟨hbc1, hbc2⟩ := exp_bc_pair_of_eq hc hbc
      obtain ⟨n, hn_ne, hκx_eq⟩ := (standing_wave_bc_iff_quantized hL hκx_pos.ne').mp
        ⟨C₁, C₂, hC_ne, by simpa [neg_mul] using hbc1, by simpa [neg_mul] using hbc2⟩
      have hsq : κ_x ^ 2 = ε ^ 2 - κ_y ^ 2 := Real.sq_sqrt (sub_pos.mpr hgt).le
      exact ⟨n, hn_ne, by rw [hκx_eq] at hsq; linarith⟩
  · rintro ⟨n, hn_ne, hsq⟩
    let m : ℕ := n.natAbs
    have hm_pos : 0 < m := Int.natAbs_pos.mpr hn_ne
    have hE_sq : ε ^ 2 = (bulkEnergy κ_y L m) ^ 2 := by
      rw [bulkEnergy_sq, transverseMomentum_def, hsq]
      congr 1; rw [div_pow, div_pow, mul_pow, mul_pow, natAbs_cast_sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hE_sq with hpos | hneg
    · refine ⟨bulkModeSpinor v 1 κ_y L m, bulkModeSpinor_ne_zero v 1 κ_y hL hm_pos, ?_⟩
      simpa [hpos] using isValleyDiracMode_bulkModeSpinor v κ_y hL hm_pos (Or.inl rfl)
    · refine ⟨bulkModeSpinor v (-1) κ_y L m, bulkModeSpinor_ne_zero v (-1) κ_y hL hm_pos, ?_⟩
      simpa [← hneg] using isValleyDiracMode_bulkModeSpinor v κ_y hL hm_pos (Or.inr rfl)

/-- **Positive-integer valence/conduction band decomposition**: for $0 < L$ and $\varepsilon \neq
0$, a nontrivial confined zero-field valley Dirac mode exists if and only if
$\varepsilon = \pm \sqrt{\kappa_y^2 + (\pi n / L)^2}$ for some integer $n \ge 1$. -/
theorem exists_nontrivial_isValleyDiracMode_zero_field_iff_nat (v : Valley) (κ_y : ℝ) {ε L : ℝ}
    (hL : 0 < L) (hε : ε ≠ 0) :
    (∃ ψ : ℝ → Fin 2 → ℂ, ψ ≠ 0 ∧ IsValleyDiracMode v 0 κ_y ε L ψ) ↔
      ∃ n : ℕ, 0 < n ∧
        (ε = Real.sqrt (κ_y ^ 2 + (Real.pi * n / L) ^ 2) ∨
          ε = -Real.sqrt (κ_y ^ 2 + (Real.pi * n / L) ^ 2)) := by
  rw [exists_nontrivial_isValleyDiracMode_zero_field_iff v κ_y hL hε]
  constructor
  · rintro ⟨n, hn_ne, hsq⟩
    refine ⟨n.natAbs, Int.natAbs_pos.mpr hn_ne, ?_⟩
    have hrhs : κ_y ^ 2 + (Real.pi * (n.natAbs : ℝ) / L) ^ 2 =
        κ_y ^ 2 + (Real.pi * (n : ℝ) / L) ^ 2 := by
      congr 1; rw [div_pow, div_pow, mul_pow, mul_pow, natAbs_cast_sq]
    rw [hrhs, ← hsq, Real.sqrt_sq_eq_abs]
    rcases le_or_gt 0 ε with h0 | h0
    · exact Or.inl (abs_of_nonneg h0).symm
    · exact Or.inr (by rw [abs_of_neg h0, neg_neg])
  · rintro ⟨n, hn_pos, hpos | hneg⟩
    · exact ⟨n, Nat.cast_ne_zero.mpr hn_pos.ne', by
        rw [hpos, Int.cast_natCast, Real.sq_sqrt (by positivity)]⟩
    · exact ⟨n, Nat.cast_ne_zero.mpr hn_pos.ne', by
        rw [hneg, neg_sq, Int.cast_natCast, Real.sq_sqrt (by positivity)]⟩

/-- `spinorNormSq (bulkModeSpinor v bandSign κ_y L n)` is interval-integrable on $[-L/2, L/2]$. -/
theorem intervalIntegrable_spinorNormSq_bulkModeSpinor (v : Valley) (bandSign κ_y L : ℝ) (n : ℕ) :
    IntervalIntegrable (spinorNormSq (bulkModeSpinor v bandSign κ_y L n))
      volume (-L / 2) (L / 2) := by
  have hcont : Continuous (spinorNormSq (bulkModeSpinor v bandSign κ_y L n)) := by
    have hfun : spinorNormSq (bulkModeSpinor v bandSign κ_y L n) = fun x ↦
        ‖(bandSign / Real.sqrt L : ℝ) *
          (Real.cos (transverseMomentum L n * (L / 2 - x) - v.sign * bulkPhase κ_y L n) : ℂ)‖ ^ 2 +
          ‖-(I / (Real.sqrt L : ℂ)) *
            (Real.sin (transverseMomentum L n * (L / 2 - x)) : ℂ)‖ ^ 2 := by
      ext x; rw [spinorNormSq_def, bulkModeSpinor_apply_zero, bulkModeSpinor_apply_one]
    rw [hfun]; fun_prop
  exact hcont.intervalIntegrable _ _

/-- **Unit normalization of `bulkModeSpinor`**: for $0 < L$, $0 < n$, and `bandSign ∈ {1, -1}`,
$\int_{-L/2}^{L/2} \|\psi(x)\|^2 \, dx = 1$. -/
theorem integral_spinorNormSq_bulkModeSpinor (v : Valley) {bandSign : ℝ} (κ_y : ℝ) {L : ℝ} {n : ℕ}
    (hL : 0 < L) (hn : 0 < n) (hband : bandSign = 1 ∨ bandSign = -1) :
    ∫ x in (-L / 2)..(L / 2), spinorNormSq (bulkModeSpinor v bandSign κ_y L n) x = 1 := by
  have hb_sq : bandSign ^ 2 = 1 := by rcases hband with rfl | rfl <;> norm_num
  let κ_x := transverseMomentum L n
  have hκx_pos := transverseMomentum_pos hL hn
  let φ := bulkPhase κ_y L n
  let α : ℝ → ℝ := fun x ↦ 2 * κ_x * (L / 2 - x) - 2 * v.sign * φ
  let θ : ℝ → ℝ := fun x ↦ 2 * κ_x * (L / 2 - x)
  have hnorm : ∀ x : ℝ, spinorNormSq (bulkModeSpinor v bandSign κ_y L n) x =
      (1 / L) * (1 + Real.cos (α x) / 2 - Real.cos (θ x) / 2) := fun x ↦ by
    rw [spinorNormSq_def, bulkModeSpinor_apply_zero, bulkModeSpinor_apply_one]
    simp only [norm_mul, norm_neg, norm_div, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs]
    rw [mul_pow, mul_pow, div_pow, div_pow, sq_abs, hb_sq, sq_abs,
      Real.sq_sqrt hL.le, sq_abs, sq_abs, Real.sin_sq, Real.cos_sq, Real.cos_sq]
    have hα : 2 * (κ_x * (L / 2 - x) - v.sign * φ) = α x := by dsimp only [α]; ring
    have hθ : 2 * (κ_x * (L / 2 - x)) = θ x := by dsimp only [θ]; ring
    dsimp only [κ_x, φ] at hα hθ
    rw [hα, hθ]; ring
  let G : ℝ → ℝ := fun x ↦
    (1 / L) * (x - Real.sin (α x) / (4 * κ_x) + Real.sin (θ x) / (4 * κ_x))
  have hG_deriv : ∀ x ∈ Set.uIcc (-L / 2) (L / 2),
      HasDerivAt G (spinorNormSq (bulkModeSpinor v bandSign κ_y L n) x) x := by
    intro x _
    rw [hnorm x]
    have hα' : HasDerivAt α (-2 * κ_x) x := by
      simpa [α, neg_mul] using hasDerivAt_phase_arg (2 * κ_x) L (2 * v.sign * φ) x
    have hθ' : HasDerivAt θ (-2 * κ_x) x := by
      simpa [θ, neg_mul] using hasDerivAt_phase_arg (2 * κ_x) L 0 x
    have hsinα : HasDerivAt (fun t ↦ Real.sin (α t) / (4 * κ_x)) (-Real.cos (α x) / 2) x := by
      convert (hα'.sin).div_const (4 * κ_x) using 1
      dsimp only [κ_x]; field_simp [hκx_pos.ne']; ring
    have hsinθ : HasDerivAt (fun t ↦ Real.sin (θ t) / (4 * κ_x)) (-Real.cos (θ x) / 2) x := by
      convert (hθ'.sin).div_const (4 * κ_x) using 1
      dsimp only [κ_x]; field_simp [hκx_pos.ne']; ring
    convert (((hasDerivAt_id' x).fun_sub hsinα).fun_add hsinθ).const_mul (1 / L) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
    (intervalIntegrable_spinorNormSq_bulkModeSpinor v bandSign κ_y L n)]
  dsimp only [G, α, θ, κ_x]
  rw [transverseMomentum_def]
  have hθ_pos : 2 * (Real.pi * (n : ℝ) / L) * (L / 2 - L / 2) = 0 := by ring
  have hθ_neg : 2 * (Real.pi * (n : ℝ) / L) * (L / 2 - -L / 2) = ((2 * n : ℕ) : ℝ) * Real.pi := by
    push_cast; field_simp [hL.ne']; ring
  have hα_neg : ((2 * n : ℕ) : ℝ) * Real.pi - 2 * v.sign * φ =
      -(2 * v.sign * φ) + (n : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [hθ_pos, hθ_neg, zero_sub, hα_neg, Real.sin_add_nat_mul_two_pi, Real.sin_nat_mul_pi,
    Real.sin_zero]
  field_simp [hL.ne']; ring

/-- **One-dimensional eigenspace completeness of `bulkModeSpinor`**: for $0 < L$, $0 < n$, and
`bandSign ∈ {1, -1}`, every confined mode `IsValleyDiracMode v 0 κ_y (bandSign * bulkEnergy κ_y L
n) L ψ` is a unique complex scalar multiple $c \cdot \text{bulkModeSpinor}$. -/
theorem existsUnique_smul_bulkModeSpinor_of_isValleyDiracMode {v : Valley} {bandSign : ℝ}
    {κ_y L : ℝ} {n : ℕ} {ψ : ℝ → Fin 2 → ℂ} (hL : 0 < L) (hn : 0 < n)
    (hband : bandSign = 1 ∨ bandSign = -1)
    (hψ : IsValleyDiracMode v 0 κ_y (bandSign * bulkEnergy κ_y L n) L ψ) :
    ∃! c : ℂ, ψ = c • bulkModeSpinor v bandSign κ_y L n := by
  let ε := bandSign * bulkEnergy κ_y L n
  have hb_ne : bandSign ≠ 0 := by rcases hband with rfl | rfl <;> norm_num
  have hε : ε ≠ 0 := mul_ne_zero hb_ne (bulkEnergy_pos κ_y hL hn).ne'
  let κ_x := transverseMomentum L n
  have hκx_pos := transverseMomentum_pos hL hn
  have hz_sq : (I * (κ_x : ℂ)) ^ 2 = (κ_y : ℂ) ^ 2 - (ε : ℂ) ^ 2 := by
    have hb_sq : bandSign ^ 2 = 1 := by rcases hband with rfl | rfl <;> norm_num
    have hE_sq : ε ^ 2 = κ_y ^ 2 + κ_x ^ 2 := by
      dsimp only [ε, κ_x]; rw [mul_pow, hb_sq, one_mul, bulkEnergy_sq]
    have hE_c : (ε : ℂ) ^ 2 = (κ_y : ℂ) ^ 2 + (κ_x : ℂ) ^ 2 := by exact_mod_cast hE_sq
    linear_combination (κ_x : ℂ) ^ 2 * Complex.I_sq + hE_c
  have hz_ne : I * (κ_x : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hκx_pos.ne')
  obtain ⟨hsol, hbc⟩ := (isValleyDiracMode_iff v 0 κ_y ε L ψ).mp hψ
  rw [satisfiesHardWallBC_iff] at hbc
  obtain ⟨⟨C₁, C₂⟩, hc, -⟩ := existsUnique_exp_of_second_order_ode hz_sq hz_ne
    hsol.differentiable_one hsol.differentiable_deriv_one hsol.neg_deriv_deriv_one_add_sq
  have hC₂ : C₂ = -C₁ * Complex.exp (I * κ_x * L) := by
    have hbc_pos := (exp_bc_pair_of_eq hc hbc).2
    have h := (exp_neg_half_bc_iff_c2 (-(I * κ_x)) L C₁ C₂).mp (by simpa [neg_neg] using hbc_pos)
    simpa [neg_neg] using h
  let c : ℂ := 2 * (Real.sqrt L : ℂ) * C₁ * Complex.exp (I * κ_x * L / 2)
  have hc_eq : ψ = c • bulkModeSpinor v bandSign κ_y L n := by
    have hB_eq : ∀ x : ℝ, ψ x 1 = c * bulkModeSpinor v bandSign κ_y L n x 1 := fun x ↦ by
      have hcx : ψ x 1 = C₁ * Complex.exp (I * κ_x * x) + C₂ * Complex.exp (-(I * κ_x * x)) := by
        simpa [neg_mul, mul_assoc] using hc x
      rw [hcx, hC₂, bulkModeSpinor_apply_one, Complex.ofReal_sin]
      have harg : (↑(transverseMomentum L n * (L / 2 - x)) : ℂ) =
          (κ_x : ℂ) * ((L : ℂ) / 2 - (x : ℂ)) := by dsimp only [κ_x]; push_cast; ring
      rw [harg]
      have hsqrt_ne : (Real.sqrt L : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hL).ne'
      have hcancel : ∀ w : ℂ, c * (-(I / (Real.sqrt L : ℂ)) * w) =
          -2 * I * C₁ * Complex.exp (I * (κ_x : ℂ) * (L : ℂ) / 2) * w := fun w ↦ by
        dsimp only [c]; field_simp [hsqrt_ne]
      rw [hcancel, Complex.sin]
      have he1 : Complex.exp (I * (κ_x : ℂ) * (L : ℂ) / 2) *
          Complex.exp (-((κ_x : ℂ) * ((L : ℂ) / 2 - (x : ℂ))) * I) =
          Complex.exp (I * (κ_x : ℂ) * (x : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      have he2 : Complex.exp (I * (κ_x : ℂ) * (L : ℂ) / 2) *
          Complex.exp (((κ_x : ℂ) * ((L : ℂ) / 2 - (x : ℂ))) * I) =
          Complex.exp (I * (κ_x : ℂ) * (L : ℂ)) * Complex.exp (-(I * (κ_x : ℂ) * (x : ℂ))) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      linear_combination -C₁ * he1 + C₁ * he2 +
        C₁ * Complex.exp (I * (κ_x : ℂ) * (L : ℂ) / 2) *
          (Complex.exp (-((κ_x : ℂ) * ((L : ℂ) / 2 - (x : ℂ))) * I) -
            Complex.exp (((κ_x : ℂ) * ((L : ℂ) / 2 - (x : ℂ))) * I)) * Complex.I_sq
    let δ : ℝ → Fin 2 → ℂ := fun x ↦ ψ x + (-c) • bulkModeSpinor v bandSign κ_y L n x
    have hbulk_sol := ((isValleyDiracMode_iff _ _ _ _ _ _).mp
      (isValleyDiracMode_bulkModeSpinor v κ_y hL hn hband)).1
    have hδ0 : δ = 0 := (hsol.add (hbulk_sol.smul (-c))).eq_zero_of_phiB_eq_zero hε fun x ↦ by
      simp [hB_eq x]
    funext x; ext i
    have hx := congrArg (fun f ↦ f x i) hδ0
    simp only [δ, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hx ⊢
    linear_combination hx
  refine ⟨c, hc_eq, fun d hd ↦ ?_⟩
  by_contra hne
  apply bulkModeSpinor_ne_zero v bandSign κ_y hL hn
  ext x i
  have hx : (d - c) * bulkModeSpinor v bandSign κ_y L n x i = 0 := by
    have h1 := congrArg (fun f ↦ f x i) hd
    have h2 := congrArg (fun f ↦ f x i) hc_eq
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
    linear_combination h1.symm - h2.symm
  exact (mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr hne)

/-- **Eigenspace characterization at bulk band energies**: for $0 < L$, $0 < n$, and
`bandSign ∈ {1, -1}`, `IsValleyDiracMode v 0 κ_y (bandSign * bulkEnergy κ_y L n) L ψ` holds iff
$\psi$ is a complex scalar multiple of `bulkModeSpinor v bandSign κ_y L n`. -/
theorem isValleyDiracMode_bulkEnergy_iff (v : Valley) {bandSign : ℝ} (κ_y : ℝ) {L : ℝ} {n : ℕ}
    (hL : 0 < L) (hn : 0 < n) (hband : bandSign = 1 ∨ bandSign = -1) (ψ : ℝ → Fin 2 → ℂ) :
    IsValleyDiracMode v 0 κ_y (bandSign * bulkEnergy κ_y L n) L ψ ↔
      ∃ c : ℂ, ψ = c • bulkModeSpinor v bandSign κ_y L n := by
  refine ⟨fun hψ ↦ ?_, ?_⟩
  · obtain ⟨c, hc, -⟩ := existsUnique_smul_bulkModeSpinor_of_isValleyDiracMode hL hn hband hψ
    exact ⟨c, hc⟩
  · rintro ⟨c, rfl⟩; exact (isValleyDiracMode_bulkModeSpinor v κ_y hL hn hband).smul c


end Papers.arxiv_2409_04595

end
