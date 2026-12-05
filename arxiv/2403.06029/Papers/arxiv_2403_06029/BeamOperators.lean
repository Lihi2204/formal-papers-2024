module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Lihong Feng, Peter Benner,
   "Estimates of the Kolmogorov n-width for nonlinear transformations with application to
   distributed-parameter control systems", arXiv:2403.06029 (v1),
   https://arxiv.org/abs/2403.06029, DOI: https://doi.org/10.1109/LCSYS.2024.3418314. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Fourier.SineSeries
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Euler--Bernoulli Beam Operators, Eigenbasis, and Galerkin Coupling Coefficients

This module formalizes Section 5.1--5.2 (`sec_beam`, lines 446--560) of Alexander Zuyev,
Lihong Feng, and Peter Benner, *Estimates of the Kolmogorov n-width for nonlinear transformations
with application to distributed-parameter control systems* (`arXiv:2403.06029v1`).

We define the kinetic energy $\mathcal{K}$, bending potential energy $\mathcal{U}$, and actuator
virtual work $\delta\mathcal{A}$, prove the spatial integration-by-parts identities connecting
Hamilton's principle to the fourth-order Euler--Bernoulli operator $E I w_{zzzz} - f(\chi w_z)_z$
and the simply supported natural boundary conditions $w_{zz}(0) = w_{zz}(L) = 0$, construct the
fourth-order differential operator $U = d^4/dz^4$ together with its $L^2((0, L); \mathbb{R})$
eigenbasis $\{\varphi_n\}_{n \ge 1}$, and derive the closed-form Galerkin modal frequencies
$\omega_n$ and coupling matrix entries $b_{nj}$ and $b_{nn}$ (including the full-span reduction
$[z_1, z_2] = [0, L]$). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2403.06029».beamKineticEnergy`, `Papers.«arxiv-2403.06029».beamPotentialEnergy`,
  `Papers.«arxiv-2403.06029».beamVirtualWork`, `Papers.«arxiv-2403.06029».beamActionLagrangian`:
  energy and virtual-work functionals for the controlled Euler--Bernoulli beam.
* `Papers.«arxiv-2403.06029».integral_mul_deriv2_eq_boundary_add_integral_deriv4`,
  `Papers.«arxiv-2403.06029».integral_mul_deriv2_eq_integral_deriv4_iff_natural_bc`,
  `Papers.«arxiv-2403.06029».integral_smoothControl_mul_deriv_eq`,
  `Papers.«arxiv-2403.06029».beamHamiltonSpatialVariation_eq`: spatial integration-by-parts
  variational identities and natural boundary condition characterization.
* `Papers.«arxiv-2403.06029».IsBeamOperatorDomain`, `Papers.«arxiv-2403.06029».beamFourthDerivOp`,
  `Papers.«arxiv-2403.06029».beamEigVal`, `Papers.«arxiv-2403.06029».beamEigFun`,
  `Papers.«arxiv-2403.06029».integral_beamEigFun_mul_eq_ite`,
  `Papers.«arxiv-2403.06029».beamHilbertBasis`: fourth-order Euler--Bernoulli operator and its
  complete orthonormal eigenbasis in $L^2((0, L); \mathbb{R})$.
* `Papers.«arxiv-2403.06029».beamFreq`, `Papers.«arxiv-2403.06029».beamCouplingCoeff`,
  `Papers.«arxiv-2403.06029».beamCouplingCoeff_of_ne`,
  `Papers.«arxiv-2403.06029».beamCouplingCoeff_diag`,
  `Papers.«arxiv-2403.06029».beamCouplingCoeff_fullSpan`: Galerkin modal frequencies and
  closed-form piezoactuator coupling matrix entries.
-/

@[expose] public section

namespace Papers.arxiv_2403_06029

open MeasureTheory Set intervalIntegral
open scoped Real Interval

/-! ### 1. Variational Hamilton principle and Euler--Bernoulli PDE/BCs -/

/-- Kinetic energy $\mathcal{K} = \frac{1}{2} \int_0^L \rho_0 w_t(z)^2\,dz$ of a beam of length
`L` and linear mass density `ρ₀`. -/
noncomputable def beamKineticEnergy (ρ₀ L : ℝ) (wt : ℝ → ℝ) : ℝ :=
  (1 / 2) * ∫ z in (0 : ℝ)..L, ρ₀ * (wt z) ^ 2

@[simp]
theorem beamKineticEnergy_def (ρ₀ L : ℝ) (wt : ℝ → ℝ) :
    beamKineticEnergy ρ₀ L wt = (1 / 2) * ∫ z in (0 : ℝ)..L, ρ₀ * (wt z) ^ 2 :=
  rfl

/-- Bending potential energy $\mathcal{U} = \frac{1}{2} \int_0^L E I w_{zz}(z)^2\,dz$ of an
Euler--Bernoulli beam of length `L` and flexural rigidity `E * I`. -/
noncomputable def beamPotentialEnergy (E I L : ℝ) (wzz : ℝ → ℝ) : ℝ :=
  (1 / 2) * ∫ z in (0 : ℝ)..L, E * I * (wzz z) ^ 2

@[simp]
theorem beamPotentialEnergy_def (E I L : ℝ) (wzz : ℝ → ℝ) :
    beamPotentialEnergy E I L wzz = (1 / 2) * ∫ z in (0 : ℝ)..L, E * I * (wzz z) ^ 2 :=
  rfl

/-- Virtual work $\delta\mathcal{A} = -f \int_0^L \chi_{[z_1, z_2]}(z) w_z(z) \delta w_z(z)\,dz$
done by a contraction force `f` applied across `[z₁, z₂]`. -/
noncomputable def beamVirtualWork (f L z₁ z₂ : ℝ) (wz δwz : ℝ → ℝ) : ℝ :=
  -f * ∫ z in (0 : ℝ)..L, Set.indicator (Set.Icc z₁ z₂) 1 z * wz z * δwz z

@[simp]
theorem beamVirtualWork_def (f L z₁ z₂ : ℝ) (wz δwz : ℝ → ℝ) :
    beamVirtualWork f L z₁ z₂ wz δwz =
      -f * ∫ z in (0 : ℝ)..L, Set.indicator (Set.Icc z₁ z₂) 1 z * wz z * δwz z :=
  rfl

/-- Instantaneous action Lagrangian $\mathcal{K} - \mathcal{U}$ of the Euler--Bernoulli beam. -/
noncomputable def beamActionLagrangian (ρ₀ E I L : ℝ) (wt wzz : ℝ → ℝ) : ℝ :=
  beamKineticEnergy ρ₀ L wt - beamPotentialEnergy E I L wzz

@[simp]
theorem beamActionLagrangian_def (ρ₀ E I L : ℝ) (wt wzz : ℝ → ℝ) :
    beamActionLagrangian ρ₀ E I L wt wzz =
      beamKineticEnergy ρ₀ L wt - beamPotentialEnergy E I L wzz :=
  rfl

/-- Quadratic expansion of the bending potential energy under a perturbation `wzz + ε • δwzz`. -/
theorem beamPotentialEnergy_add_smul {E I L : ℝ} {wzz δwzz : ℝ → ℝ}
    (hw : IntervalIntegrable (fun z => E * I * (wzz z) ^ 2) volume 0 L)
    (hcross : IntervalIntegrable (fun z => E * I * (wzz z * δwzz z)) volume 0 L)
    (hδ : IntervalIntegrable (fun z => E * I * (δwzz z) ^ 2) volume 0 L) (ε : ℝ) :
    beamPotentialEnergy E I L (fun z => wzz z + ε * δwzz z) =
      beamPotentialEnergy E I L wzz +
        (ε * ∫ z in (0 : ℝ)..L, E * I * (wzz z * δwzz z)) +
        ε ^ 2 * beamPotentialEnergy E I L δwzz := by
  have hpt : (fun z => E * I * (wzz z + ε * δwzz z) ^ 2) =
      (fun z => (E * I * (wzz z) ^ 2 + (2 * ε) * (E * I * (wzz z * δwzz z))) +
        ε ^ 2 * (E * I * (δwzz z) ^ 2)) := by
    ext z
    ring
  rw [beamPotentialEnergy_def, hpt,
    intervalIntegral.integral_add (hw.add (hcross.const_mul (2 * ε))) (hδ.const_mul (ε ^ 2)),
    intervalIntegral.integral_add hw (hcross.const_mul (2 * ε)),
    intervalIntegral.integral_const_mul (2 * ε), intervalIntegral.integral_const_mul (ε ^ 2),
    beamPotentialEnergy_def, beamPotentialEnergy_def]
  ring

/-- First variation $\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0}
\mathcal{U}(w_{zz} + \varepsilon \delta w_{zz}) = \int_0^L E I w_{zz}(z) \delta w_{zz}(z)\,dz$
of the bending potential energy. -/
theorem hasDerivAt_beamPotentialEnergy_add_smul {E I L : ℝ} {wzz δwzz : ℝ → ℝ}
    (hw : IntervalIntegrable (fun z => E * I * (wzz z) ^ 2) volume 0 L)
    (hcross : IntervalIntegrable (fun z => E * I * (wzz z * δwzz z)) volume 0 L)
    (hδ : IntervalIntegrable (fun z => E * I * (δwzz z) ^ 2) volume 0 L) :
    HasDerivAt (fun ε => beamPotentialEnergy E I L (fun z => wzz z + ε * δwzz z))
      (∫ z in (0 : ℝ)..L, E * I * (wzz z * δwzz z)) 0 := by
  rw [funext (beamPotentialEnergy_add_smul hw hcross hδ)]
  have hd1 : HasDerivAt (fun ε : ℝ => ε * ∫ z in (0 : ℝ)..L, E * I * (wzz z * δwzz z))
      (1 * ∫ z in (0 : ℝ)..L, E * I * (wzz z * δwzz z)) 0 :=
    (hasDerivAt_id (0 : ℝ)).mul_const _
  have hd2 : HasDerivAt (fun ε : ℝ => ε ^ 2 * beamPotentialEnergy E I L δwzz)
      ((2 * (0 : ℝ) ^ 1) * beamPotentialEnergy E I L δwzz) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).mul_const _
  have hd := (hd1.const_add (beamPotentialEnergy E I L wzz)).add hd2
  have hval : (1 * ∫ z in (0 : ℝ)..L, E * I * (wzz z * δwzz z)) +
      2 * (0 : ℝ) ^ 1 * beamPotentialEnergy E I L δwzz =
      ∫ z in (0 : ℝ)..L, E * I * (wzz z * δwzz z) := by ring
  rw [hval] at hd
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

/-- Spatial double integration by parts for the Euler--Bernoulli bending energy variation:
for `w ∈ C⁴` and an admissible variation `δw ∈ C²` vanishing at `z = 0` and `z = L`,
$$\int_0^L E I w''(z) (\delta w)''(z)\,dz = E I w''(L) (\delta w)'(L) - E I w''(0) (\delta w)'(0)
+ \int_0^L E I w''''(z) \delta w(z)\,dz.$$ -/
theorem integral_mul_deriv2_eq_boundary_add_integral_deriv4 {E I L : ℝ} {w δw : ℝ → ℝ}
    (hw : ContDiff ℝ 4 w) (hδ : ContDiff ℝ 2 δw) (hδ0 : δw 0 = 0) (hδL : δw L = 0) :
    ∫ z in (0 : ℝ)..L, E * I * deriv^[2] w z * deriv^[2] δw z =
      E * I * deriv^[2] w L * deriv δw L - E * I * deriv^[2] w 0 * deriv δw 0 +
        ∫ z in (0 : ℝ)..L, E * I * deriv^[4] w z * δw z := by
  have hw1 : ContDiff ℝ 3 (deriv w) := hw.deriv'
  have hw2 : ContDiff ℝ 2 (deriv (deriv w)) := hw1.deriv'
  have hw3 : ContDiff ℝ 1 (deriv (deriv (deriv w))) := hw2.deriv'
  have hδ1 : ContDiff ℝ 1 (deriv δw) := hδ.deriv'
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun z => E * I * deriv (deriv w) z)
    (u' := fun z => E * I * deriv (deriv (deriv w)) z)
    (v := deriv δw) (v' := deriv (deriv δw)) (a := 0) (b := L)
    (fun z _ => ((hw2.differentiable (by norm_num)).differentiableAt.hasDerivAt).const_mul (E * I))
    (fun z _ => (hδ1.differentiable (by norm_num)).differentiableAt.hasDerivAt)
    (((hw2.continuous_deriv (by norm_num)).const_mul (E * I)).intervalIntegrable 0 L)
    (hδ1.continuous_deriv_one.intervalIntegrable 0 L)
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun z => E * I * deriv (deriv (deriv w)) z)
    (u' := fun z => E * I * deriv (deriv (deriv (deriv w))) z)
    (v := δw) (v' := deriv δw) (a := 0) (b := L)
    (fun z _ => ((hw3.differentiable (by norm_num)).differentiableAt.hasDerivAt).const_mul (E * I))
    (fun z _ => (hδ.differentiable (by norm_num)).differentiableAt.hasDerivAt)
    ((hw3.continuous_deriv_one.const_mul (E * I)).intervalIntegrable 0 L)
    ((hδ.continuous_deriv (by norm_num)).intervalIntegrable 0 L)
  have hiter2 : ∀ f : ℝ → ℝ, deriv^[2] f = deriv (deriv f) := fun _ => rfl
  have hiter4 : ∀ f : ℝ → ℝ, deriv^[4] f = deriv (deriv (deriv (deriv f))) := fun _ => rfl
  simp only [hiter2, hiter4]
  rw [hibp1, hibp2, hδ0, hδL]
  ring

private theorem hasDerivAt_sub_right (L z : ℝ) : HasDerivAt (fun x => L - x) (-1) z := by
  simpa using (hasDerivAt_id z).const_sub L

/-- **Natural boundary condition characterization:** when `E ≠ 0`, `I ≠ 0`, and `L ≠ 0`, the
bending energy integration-by-parts identity without boundary terms holds for every admissible
variation `δw ∈ C²` vanishing at `0` and `L` if and only if `w''(0) = 0` and `w''(L) = 0`. -/
theorem integral_mul_deriv2_eq_integral_deriv4_iff_natural_bc {E I L : ℝ}
    (hE : E ≠ 0) (hI : I ≠ 0) (hL : L ≠ 0) {w : ℝ → ℝ} (hw : ContDiff ℝ 4 w) :
    (∀ δw : ℝ → ℝ, ContDiff ℝ 2 δw → δw 0 = 0 → δw L = 0 →
      ∫ z in (0 : ℝ)..L, E * I * deriv^[2] w z * deriv^[2] δw z =
        ∫ z in (0 : ℝ)..L, E * I * deriv^[4] w z * δw z) ↔
      (deriv^[2] w 0 = 0 ∧ deriv^[2] w L = 0) := by
  constructor
  · intro hall
    let δ₁ : ℝ → ℝ := fun z => z * (L - z) ^ 2
    let δ₂ : ℝ → ℝ := fun z => z ^ 2 * (L - z)
    have hδ₁_cd : ContDiff ℝ 2 δ₁ := by fun_prop
    have hδ₂_cd : ContDiff ℝ 2 δ₂ := by fun_prop
    have hδ₁_0 : δ₁ 0 = 0 := by simp [δ₁]
    have hδ₁_L : δ₁ L = 0 := by simp [δ₁]
    have hδ₂_0 : δ₂ 0 = 0 := by simp [δ₂]
    have hδ₂_L : δ₂ L = 0 := by simp [δ₂]
    have hd₁_0 : deriv δ₁ 0 = L ^ 2 := by
      have h := ((hasDerivAt_id (0 : ℝ)).mul ((hasDerivAt_sub_right L 0).pow 2)).deriv
      change deriv δ₁ 0 = _ at h
      rw [h]; simp
    have hd₁_L : deriv δ₁ L = 0 := by
      have h := ((hasDerivAt_id L).mul ((hasDerivAt_sub_right L L).pow 2)).deriv
      change deriv δ₁ L = _ at h
      rw [h]; simp
    have hd₂_0 : deriv δ₂ 0 = 0 := by
      have h := ((hasDerivAt_pow 2 (0 : ℝ)).mul (hasDerivAt_sub_right L 0)).deriv
      change deriv δ₂ 0 = _ at h
      rw [h]; simp
    have hd₂_L : deriv δ₂ L = -L ^ 2 := by
      have h := ((hasDerivAt_pow 2 L).mul (hasDerivAt_sub_right L L)).deriv
      change deriv δ₂ L = _ at h
      rw [h]; simp
    have h1 := hall δ₁ hδ₁_cd hδ₁_0 hδ₁_L
    rw [integral_mul_deriv2_eq_boundary_add_integral_deriv4 hw hδ₁_cd hδ₁_0 hδ₁_L,
      hd₁_0, hd₁_L] at h1
    have h2 := hall δ₂ hδ₂_cd hδ₂_0 hδ₂_L
    rw [integral_mul_deriv2_eq_boundary_add_integral_deriv4 hw hδ₂_cd hδ₂_0 hδ₂_L,
      hd₂_0, hd₂_L] at h2
    have hcoeff : E * I * L ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero hE hI) (pow_ne_zero 2 hL)
    refine ⟨?_, ?_⟩
    · have : E * I * L ^ 2 * deriv^[2] w 0 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hcoeff
    · have : E * I * L ^ 2 * deriv^[2] w L = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hcoeff
  · rintro ⟨hw0, hwL⟩ δw hδ hδ0 hδL
    rw [integral_mul_deriv2_eq_boundary_add_integral_deriv4 hw hδ hδ0 hδL, hw0, hwL]
    ring

/-- Spatial integration by parts for a `C¹` smooth actuator profile `χ` approximating
`χ_{[z₁, z₂]}` and an admissible variation `δw ∈ C¹` vanishing at `z = 0` and `z = L`. -/
theorem integral_smoothControl_mul_deriv_eq {f L : ℝ} {χ w δw : ℝ → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hw : ContDiff ℝ 2 w) (hδ : ContDiff ℝ 1 δw)
    (hδ0 : δw 0 = 0) (hδL : δw L = 0) :
    -f * ∫ z in (0 : ℝ)..L, χ z * deriv w z * deriv δw z =
      f * ∫ z in (0 : ℝ)..L, deriv (fun y => χ y * deriv w y) z * δw z := by
  have hcw : ContDiff ℝ 1 (fun y => χ y * deriv w y) := hχ.mul hw.deriv'
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun y => χ y * deriv w y)
    (u' := deriv (fun y => χ y * deriv w y))
    (v := δw) (v' := deriv δw) (a := 0) (b := L)
    (fun z _ => (hcw.differentiable (by norm_num)).differentiableAt.hasDerivAt)
    (fun z _ => (hδ.differentiable (by norm_num)).differentiableAt.hasDerivAt)
    (hcw.continuous_deriv_one.intervalIntegrable 0 L)
    (hδ.continuous_deriv_one.intervalIntegrable 0 L)
  rw [hibp, hδ0, hδL]
  ring

/-- Combined spatial variational identity for Hamilton's principle with a `C¹` smooth actuator
profile `χ`, reducing the sum of bending potential variation and virtual work variation under the
natural boundary conditions `w''(0) = w''(L) = 0` to the spatial Euler--Bernoulli operator
$E I w_{zzzz} - f (\chi w_z)_z$. -/
theorem beamHamiltonSpatialVariation_eq {E I f L : ℝ} {χ w δw : ℝ → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hw : ContDiff ℝ 4 w) (hw0 : deriv^[2] w 0 = 0)
    (hwL : deriv^[2] w L = 0) (hδ : ContDiff ℝ 2 δw) (hδ0 : δw 0 = 0) (hδL : δw L = 0) :
    (∫ z in (0 : ℝ)..L, E * I * deriv^[2] w z * deriv^[2] δw z) -
        (-f * ∫ z in (0 : ℝ)..L, χ z * deriv w z * deriv δw z) =
      ∫ z in (0 : ℝ)..L,
        (E * I * deriv^[4] w z - f * deriv (fun y => χ y * deriv w y) z) * δw z := by
  rw [integral_mul_deriv2_eq_boundary_add_integral_deriv4 hw hδ hδ0 hδL, hw0, hwL,
    integral_smoothControl_mul_deriv_eq hχ (hw.of_le (by norm_num))
      (hδ.of_le (by norm_num)) hδ0 hδL]
  have hint1 : IntervalIntegrable (fun z => E * I * deriv^[4] w z * δw z) volume 0 L := by
    have h4 : Continuous (deriv^[4] w) := hw.deriv'.deriv'.deriv'.continuous_deriv_one
    exact ((continuous_const.mul h4).mul hδ.continuous).intervalIntegrable 0 L
  have hint2 : IntervalIntegrable
      (fun z => f * (deriv (fun y => χ y * deriv w y) z * δw z)) volume 0 L := by
    have hcw : ContDiff ℝ 1 (fun y => χ y * deriv w y) := hχ.mul (hw.of_le (by norm_num)).deriv'
    exact (continuous_const.mul (hcw.continuous_deriv_one.mul hδ.continuous)).intervalIntegrable 0 L
  have hrhs : (fun z => (E * I * deriv^[4] w z - f * deriv (fun y => χ y * deriv w y) z) * δw z) =
      fun z => E * I * deriv^[4] w z * δw z - f * (deriv (fun y => χ y * deriv w y) z * δw z) := by
    ext z; ring
  have hcm : (∫ z in (0 : ℝ)..L, f * (deriv (fun y => χ y * deriv w y) z * δw z)) =
      f * ∫ z in (0 : ℝ)..L, deriv (fun y => χ y * deriv w y) z * δw z :=
    intervalIntegral.integral_const_mul (μ := volume) f
      (fun z => deriv (fun y => χ y * deriv w y) z * δw z)
  simp only [mul_zero, zero_mul, sub_self, zero_add]
  rw [hrhs, intervalIntegral.integral_sub hint1 hint2, hcm]

/-- Restriction of the virtual work integral to `[z₁, z₂]` when `0 ≤ z₁ ≤ z₂ ≤ L`. -/
theorem beamVirtualWork_eq_intervalIntegral {f L z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁)
    (hz₁₂ : z₁ ≤ z₂) (hz₂ : z₂ ≤ L) (wz δwz : ℝ → ℝ) :
    beamVirtualWork f L z₁ z₂ wz δwz = -f * ∫ z in z₁..z₂, wz z * δwz z := by
  have hL : 0 ≤ L := hz₁.trans (hz₁₂.trans hz₂)
  rw [beamVirtualWork_def]
  congr 1
  have hpt : (fun z => Set.indicator (Set.Icc z₁ z₂) 1 z * wz z * δwz z) =
      Set.indicator (Set.Icc z₁ z₂) (fun z => wz z * δwz z) := by
    ext z
    by_cases hz : z ∈ Set.Icc z₁ z₂ <;> simp [hz]
  rw [hpt, intervalIntegral.integral_of_le hL, intervalIntegral.integral_of_le hz₁₂,
    MeasureTheory.setIntegral_indicator measurableSet_Icc]
  refine MeasureTheory.setIntegral_congr_set ?_
  have hsub : Set.Ioc z₁ z₂ ⊆ Set.Ioc 0 L ∩ Set.Icc z₁ z₂ := fun z hz =>
    ⟨⟨hz₁.trans_lt hz.1, hz.2.trans hz₂⟩, ⟨hz.1.le, hz.2⟩⟩
  have hdiff : (Set.Ioc 0 L ∩ Set.Icc z₁ z₂) \ Set.Ioc z₁ z₂ ⊆ {z₁} := by
    intro z hz
    simp only [mem_sdiff, mem_inter_iff, mem_Ioc, mem_Icc, not_and, not_le] at hz
    have hle : z ≤ z₁ := by
      by_contra hgt
      exact (hz.2 (not_le.mp hgt)).not_ge hz.1.2.2
    exact le_antisymm hle hz.1.2.1
  rw [ae_eq_set]
  refine ⟨measure_mono_null hdiff (measure_singleton z₁), ?_⟩
  simp [sdiff_eq_empty.mpr hsub]

/-! ### 2. Fourth-order differential operator $U$ and $L^2((0, L); \mathbb{R})$ eigenbasis -/

/-- Domain $D(U)$ of the simply supported fourth-order Euler--Bernoulli differential operator on
`(0, L)`: $C^4$ functions satisfying $\varphi(0) = \varphi(L) = 0$ and
$\varphi''(0) = \varphi''(L) = 0$. -/
def IsBeamOperatorDomain (L : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 4 φ ∧ φ 0 = 0 ∧ φ L = 0 ∧ deriv^[2] φ 0 = 0 ∧ deriv^[2] φ L = 0

@[simp]
theorem isBeamOperatorDomain_iff (L : ℝ) (φ : ℝ → ℝ) :
    IsBeamOperatorDomain L φ ↔
      ContDiff ℝ 4 φ ∧ φ 0 = 0 ∧ φ L = 0 ∧ deriv^[2] φ 0 = 0 ∧ deriv^[2] φ L = 0 :=
  Iff.rfl

/-- Fourth-order spatial differential operator $(U \varphi)(z) = \frac{d^4 \varphi}{dz^4}(z)$. -/
noncomputable def beamFourthDerivOp (φ : ℝ → ℝ) (z : ℝ) : ℝ :=
  deriv^[4] φ z

@[simp]
theorem beamFourthDerivOp_apply (φ : ℝ → ℝ) (z : ℝ) :
    beamFourthDerivOp φ z = deriv^[4] φ z :=
  rfl

/-- Eigenvalues $\lambda_{n+1} = \left(\frac{\pi (n + 1)}{L}\right)^4$ of the simply supported
fourth-order beam operator (0-indexed by `n : ℕ` corresponding to mode `n + 1 ≥ 1`). -/
noncomputable def beamEigVal (L : ℝ) (n : ℕ) : ℝ :=
  (Real.pi * (n + 1 : ℕ) / L) ^ 4

@[simp]
theorem beamEigVal_def (L : ℝ) (n : ℕ) :
    beamEigVal L n = (Real.pi * (n + 1 : ℕ) / L) ^ 4 :=
  rfl

theorem beamEigVal_pos {L : ℝ} (hL : 0 < L) (n : ℕ) : 0 < beamEigVal L n := by
  rw [beamEigVal_def]
  positivity

/-- Normalized $L^2((0, L); \mathbb{R})$ eigenfunctions
$\varphi_{n+1}(z) = \sqrt{\frac{2}{L}} \sin\left(\frac{\pi (n + 1) z}{L}\right)$ of $U$. -/
noncomputable def beamEigFun (L : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  Real.sqrt (2 / L) * Real.sin (Real.pi * (n + 1 : ℕ) * z / L)

@[simp]
theorem beamEigFun_apply (L : ℝ) (n : ℕ) (z : ℝ) :
    beamEigFun L n z = Real.sqrt (2 / L) * Real.sin (Real.pi * (n + 1 : ℕ) * z / L) :=
  rfl

/-- First derivative of the `n`-th normalized beam eigenfunction. -/
theorem deriv_beamEigFun (L : ℝ) (n : ℕ) (z : ℝ) :
    deriv (beamEigFun L n) z =
      Real.sqrt (2 / L) * (Real.pi * (n + 1 : ℕ) / L) *
        Real.cos (Real.pi * (n + 1 : ℕ) * z / L) := by
  have hd : HasDerivAt (beamEigFun L n)
      (Real.sqrt (2 / L) * (Real.cos (Real.pi * (n + 1 : ℕ) * z / L) *
        (Real.pi * (n + 1 : ℕ) * 1 / L))) z := by
    unfold beamEigFun
    refine HasDerivAt.const_mul _ (Real.hasDerivAt_sin _ |>.comp z ?_)
    exact (((hasDerivAt_id z).const_mul (Real.pi * (n + 1 : ℕ))).div_const L)
  rw [hd.deriv]
  ring

/-- Second derivative of the `n`-th normalized beam eigenfunction:
$\varphi_n''(z) = -\left(\frac{\pi(n+1)}{L}\right)^2 \varphi_n(z)$. -/
theorem deriv2_beamEigFun (L : ℝ) (n : ℕ) (z : ℝ) :
    deriv^[2] (beamEigFun L n) z = -((Real.pi * (n + 1 : ℕ) / L) ^ 2) * beamEigFun L n z := by
  have h1 : deriv (beamEigFun L n) = fun y =>
      Real.sqrt (2 / L) * (Real.pi * (n + 1 : ℕ) / L) *
        Real.cos (Real.pi * (n + 1 : ℕ) * y / L) :=
    funext (deriv_beamEigFun L n)
  have hd : HasDerivAt (fun y => Real.sqrt (2 / L) * (Real.pi * (n + 1 : ℕ) / L) *
      Real.cos (Real.pi * (n + 1 : ℕ) * y / L))
      (Real.sqrt (2 / L) * (Real.pi * (n + 1 : ℕ) / L) *
        (-Real.sin (Real.pi * (n + 1 : ℕ) * z / L) *
          (Real.pi * (n + 1 : ℕ) * 1 / L))) z := by
    refine HasDerivAt.const_mul _ (Real.hasDerivAt_cos _ |>.comp z ?_)
    exact (((hasDerivAt_id z).const_mul (Real.pi * (n + 1 : ℕ))).div_const L)
  change deriv (deriv (beamEigFun L n)) z = _
  rw [h1, hd.deriv, beamEigFun_apply]
  ring

private theorem beamEigFun_end_eq_zero (L : ℝ) (n : ℕ) : beamEigFun L n L = 0 := by
  by_cases hL : L = 0
  · simp [hL]
  · simp only [beamEigFun_apply, mul_div_cancel_right₀ _ hL]
    have hsin : Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ)) = 0 := by
      simpa [mul_comm] using Real.sin_nat_mul_pi (n + 1)
    rw [hsin, mul_zero]

/-- Every normalized eigenfunction `beamEigFun L n` belongs to the domain $D(U)$ of the simply
supported fourth-order operator. -/
theorem isBeamOperatorDomain_beamEigFun (L : ℝ) (n : ℕ) :
    IsBeamOperatorDomain L (beamEigFun L n) := by
  refine ⟨?_, by simp [beamEigFun], beamEigFun_end_eq_zero L n, ?_, ?_⟩
  · unfold beamEigFun
    fun_prop
  · simp [deriv2_beamEigFun]
  · rw [deriv2_beamEigFun, beamEigFun_end_eq_zero, mul_zero]

/-- Eigenvalue equation $(U \varphi_n)(z) = \lambda_n \varphi_n(z)$ for the fourth-order
Euler--Bernoulli differential operator. -/
theorem beamFourthDerivOp_beamEigFun (L : ℝ) (n : ℕ) (z : ℝ) :
    beamFourthDerivOp (beamEigFun L n) z = beamEigVal L n * beamEigFun L n z := by
  have hw_cd : ContDiff ℝ 4 (beamEigFun L n) := (isBeamOperatorDomain_beamEigFun L n).1
  have hw1_cd : ContDiff ℝ 3 (deriv (beamEigFun L n)) := hw_cd.deriv'
  have hw_diff : Differentiable ℝ (beamEigFun L n) := hw_cd.differentiable (by norm_num)
  have hw1_diff : Differentiable ℝ (deriv (beamEigFun L n)) :=
    hw1_cd.differentiable (by norm_num)
  have h2 : deriv^[2] (beamEigFun L n) =
      fun y => -((Real.pi * (n + 1 : ℕ) / L) ^ 2) * beamEigFun L n y :=
    funext (deriv2_beamEigFun L n)
  have hd3 : deriv (fun y => -((Real.pi * (n + 1 : ℕ) / L) ^ 2) * beamEigFun L n y) =
      fun y => -((Real.pi * (n + 1 : ℕ) / L) ^ 2) * deriv (beamEigFun L n) y := by
    ext y
    exact deriv_const_mul _ hw_diff.differentiableAt
  have hd4 : deriv (fun y => -((Real.pi * (n + 1 : ℕ) / L) ^ 2) * deriv (beamEigFun L n) y) z =
      -((Real.pi * (n + 1 : ℕ) / L) ^ 2) * deriv^[2] (beamEigFun L n) z :=
    deriv_const_mul _ hw1_diff.differentiableAt
  rw [beamFourthDerivOp_apply]
  change deriv (deriv (deriv^[2] (beamEigFun L n))) z = _
  rw [h2, hd3, hd4, deriv2_beamEigFun, beamEigVal_def]
  ring

/-- $L^2((0, L); \mathbb{R})$ orthonormality of the normalized beam eigenfunctions:
$\int_0^L \varphi_m(z) \varphi_n(z)\,dz = \delta_{mn}$ for `0 < L`. -/
theorem integral_beamEigFun_mul_eq_ite {L : ℝ} (hL : 0 < L) (m n : ℕ) :
    ∫ z in (0 : ℝ)..L, beamEigFun L m z * beamEigFun L n z = if m = n then 1 else 0 := by
  have hc : Real.pi / L ≠ 0 := div_ne_zero Real.pi_ne_zero hL.ne'
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun θ => Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ)) hc (a := 0) (b := L)
  simp only [mul_zero, div_mul_cancel₀ _ hL.ne'] at hsub
  have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L :=
    Real.mul_self_sqrt (by positivity)
  have hpt : (fun z => beamEigFun L m z * beamEigFun L n z) =
      fun z => (2 / L) *
        (Real.sin (((m : ℝ) + 1) * ((Real.pi / L) * z)) *
          Real.sin (((n : ℝ) + 1) * ((Real.pi / L) * z))) := by
    ext z
    have ha1 : Real.pi * (m + 1 : ℕ) * z / L = ((m : ℝ) + 1) * ((Real.pi / L) * z) := by
      push_cast; ring
    have ha2 : Real.pi * (n + 1 : ℕ) * z / L = ((n : ℝ) + 1) * ((Real.pi / L) * z) := by
      push_cast; ring
    calc
      beamEigFun L m z * beamEigFun L n z =
        (Real.sqrt (2 / L) * Real.sqrt (2 / L)) *
          (Real.sin (Real.pi * (m + 1 : ℕ) * z / L) *
            Real.sin (Real.pi * (n + 1 : ℕ) * z / L)) := by
        simp only [beamEigFun_apply]; ring
      _ = (2 / L) *
          (Real.sin (((m : ℝ) + 1) * ((Real.pi / L) * z)) *
            Real.sin (((n : ℝ) + 1) * ((Real.pi / L) * z))) := by
        rw [hsq, ha1, ha2]
  rw [hpt, intervalIntegral.integral_const_mul, hsub, TauCeti.integral_sin_succ_mul_sin_succ]
  split_ifs with hmn
  · simp only [smul_eq_mul]
    field_simp [hL.ne', Real.pi_ne_zero]
  · simp

/-- Each normalized beam eigenfunction belongs to $L^2((0, L); \mathbb{R})$. -/
theorem memLp_beamEigFun {L : ℝ} (n : ℕ) :
    MemLp (beamEigFun L n) 2 (volume.restrict (Set.Ioo (0 : ℝ) L)) :=
  (by unfold beamEigFun; fun_prop : Continuous (beamEigFun L n)).continuousOn
    |>.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Set.Ioo_subset_Icc_self 2

/-- The `n`-th normalized beam eigenfunction viewed as an element of
`Lp ℝ 2 (volume.restrict (Set.Ioo 0 L))`. -/
noncomputable def beamEigFunLp (L : ℝ) (n : ℕ) :
    Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) L)) :=
  (memLp_beamEigFun n).toLp (beamEigFun L n)

/-- Orthonormality of `beamEigFunLp L` in `Lp ℝ 2 (volume.restrict (Set.Ioo 0 L))` for `0 < L`. -/
theorem orthonormal_beamEigFunLp {L : ℝ} (hL : 0 < L) :
    Orthonormal ℝ (beamEigFunLp L) := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [L2.inner_def]
  have hae : (fun z => inner ℝ ((beamEigFunLp L m : ℝ → ℝ) z) ((beamEigFunLp L n : ℝ → ℝ) z)) =ᵐ[
      volume.restrict (Set.Ioo (0 : ℝ) L)]
      fun z => beamEigFun L m z * beamEigFun L n z := by
    filter_upwards [(memLp_beamEigFun m).coeFn_toLp, (memLp_beamEigFun n).coeFn_toLp] with z hm hn
    simp only [beamEigFunLp, hm, hn, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hae, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hL.le, integral_beamEigFun_mul_eq_ite hL m n]

/-- Completeness of the beam eigenfunctions in `Lp ℝ 2 (volume.restrict (Set.Ioo 0 L))`:
any square-integrable function orthogonal to every `beamEigFunLp L n` vanishes in `L²`. -/
theorem orthogonal_span_beamEigFunLp_eq_bot {L : ℝ} (hL : 0 < L) :
    (Submodule.span ℝ (Set.range (beamEigFunLp L)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  rw [Submodule.mem_orthogonal] at hg
  have horth : ∀ k : ℕ, 0 < k →
      ∫ z in (0 : ℝ)..L, (g : ℝ → ℝ) z * Real.sin ((k : ℝ) * Real.pi * (z - 0) / (L - 0)) = 0 := by
    intro k hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hinner : inner ℝ (beamEigFunLp L n) g = 0 :=
      hg (beamEigFunLp L n) (Submodule.subset_span ⟨n, rfl⟩)
    rw [L2.inner_def] at hinner
    have hae : (fun z => inner ℝ ((beamEigFunLp L n : ℝ → ℝ) z) ((g : ℝ → ℝ) z)) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) L)]
        fun z => Real.sqrt (2 / L) *
          ((g : ℝ → ℝ) z * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * (z - 0) / (L - 0))) := by
      filter_upwards [(memLp_beamEigFun n).coeFn_toLp] with z hn
      simp only [beamEigFunLp, hn, RCLike.inner_apply, conj_trivial, beamEigFun_apply, sub_zero]
      have hsin : Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * z / L) =
          Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * z / L) := by
        congr 1; ring
      rw [hsin]
      ring
    rw [integral_congr_ae hae, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_const_mul,
      mul_eq_zero] at hinner
    exact hinner.resolve_left (Real.sqrt_pos.mpr (by positivity)).ne'
  have hg_mem : MemLp (g : ℝ → ℝ) 2 (volume.restrict (Set.Ioc (0 : ℝ) L)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact Lp.memLp g
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) L)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  have hzero := TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero
    (hg_mem.integrable one_le_two) horth
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hzero
  exact Lp.ext_iff.mpr (hzero.trans (Lp.coeFn_zero _ _ _).symm)

/-- Complete orthonormal Hilbert basis $\{\varphi_{n+1}\}_{n \in \mathbb{N}}$ of
$L^2((0, L); \mathbb{R})$ formed by the eigenfunctions of the simply supported fourth-order
Euler--Bernoulli differential operator. -/
noncomputable def beamHilbertBasis (L : ℝ) (hL : 0 < L) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) L))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_beamEigFunLp hL)
    (orthogonal_span_beamEigFunLp_eq_bot hL)

@[simp]
theorem coe_beamHilbertBasis (L : ℝ) (hL : 0 < L) :
    ⇑(beamHilbertBasis L hL) = beamEigFunLp L :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

theorem beamHilbertBasis_apply (L : ℝ) (hL : 0 < L) (n : ℕ) :
    beamHilbertBasis L hL n = beamEigFunLp L n := by
  simp

/-! ### 3. Galerkin modal frequencies $\omega_n$ and coupling matrix $b_{nj}, b_{nn}$ -/

/-- Natural modal frequency $\omega_{n+1} = a \left(\frac{\pi (n + 1)}{L}\right)^2$ of the
`n`-th beam mode (0-indexed `n : ℕ` corresponding to mode `n + 1 ≥ 1`). -/
noncomputable def beamFreq (a L : ℝ) (n : ℕ) : ℝ :=
  a * (Real.pi * (n + 1 : ℕ) / L) ^ 2

@[simp]
theorem beamFreq_def (a L : ℝ) (n : ℕ) :
    beamFreq a L n = a * (Real.pi * (n + 1 : ℕ) / L) ^ 2 :=
  rfl

theorem beamFreq_pos {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (n : ℕ) :
    0 < beamFreq a L n := by
  rw [beamFreq_def]
  positivity

theorem beamFreq_sq (a L : ℝ) (n : ℕ) :
    (beamFreq a L n) ^ 2 = a ^ 2 * beamEigVal L n := by
  rw [beamFreq_def, beamEigVal_def]
  ring

/-- Galerkin bilinear coupling matrix entry
$b_{n+1, j+1} = -\frac{1}{\omega_{j+1}}
\langle \chi_{[z_1, z_2]} \varphi_{j+1}', \varphi_{n+1}' \rangle_{L^2(0, L)}$. -/
noncomputable def beamCouplingCoeff (a L z₁ z₂ : ℝ) (n j : ℕ) : ℝ :=
  -(1 / beamFreq a L j) *
    ∫ z in (0 : ℝ)..L,
      Set.indicator (Set.Icc z₁ z₂) 1 z * deriv (beamEigFun L j) z * deriv (beamEigFun L n) z

@[simp]
theorem beamCouplingCoeff_def (a L z₁ z₂ : ℝ) (n j : ℕ) :
    beamCouplingCoeff a L z₁ z₂ n j =
      -(1 / beamFreq a L j) *
        ∫ z in (0 : ℝ)..L,
          Set.indicator (Set.Icc z₁ z₂) 1 z * deriv (beamEigFun L j) z * deriv (beamEigFun L n) z :=
  rfl

/-- Product-to-sum cosine integral representation of `beamCouplingCoeff a L z₁ z₂ n j` on
`0 ≤ z₁ ≤ z₂ ≤ L`. -/
theorem beamCouplingCoeff_eq_integral_cos {a L z₁ z₂ : ℝ} (ha : a ≠ 0) (hL : 0 < L)
    (hz₁ : 0 ≤ z₁) (hz₁₂ : z₁ ≤ z₂) (hz₂ : z₂ ≤ L) (n j : ℕ) :
    beamCouplingCoeff a L z₁ z₂ n j =
      -((n + 1 : ℕ) : ℝ) / (a * Real.pi * ((j + 1 : ℕ) : ℝ)) *
        ∫ s in (Real.pi * z₁ / L)..(Real.pi * z₂ / L),
          (Real.cos (((n + 1 : ℕ) + (j + 1 : ℕ) : ℝ) * s) +
            Real.cos (((n + 1 : ℕ) - (j + 1 : ℕ) : ℝ) * s)) := by
  have hrestrict : ∫ z in (0 : ℝ)..L,
      Set.indicator (Set.Icc z₁ z₂) 1 z * deriv (beamEigFun L j) z * deriv (beamEigFun L n) z =
      ∫ z in z₁..z₂, deriv (beamEigFun L j) z * deriv (beamEigFun L n) z := by
    simpa [beamVirtualWork_def] using beamVirtualWork_eq_intervalIntegral (f := -1)
      hz₁ hz₁₂ hz₂ (deriv (beamEigFun L j)) (deriv (beamEigFun L n))
  have hc : Real.pi / L ≠ 0 := div_ne_zero Real.pi_ne_zero hL.ne'
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun s => Real.cos (((n + 1 : ℕ) + (j + 1 : ℕ) : ℝ) * s) +
      Real.cos (((n + 1 : ℕ) - (j + 1 : ℕ) : ℝ) * s)) hc (a := z₁) (b := z₂)
  rw [show Real.pi / L * z₁ = Real.pi * z₁ / L by ring,
    show Real.pi / L * z₂ = Real.pi * z₂ / L by ring] at hsub
  have hpt : (fun z => deriv (beamEigFun L j) z * deriv (beamEigFun L n) z) =
      fun z => ((Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) / L ^ 3) *
        (Real.cos (((n + 1 : ℕ) + (j + 1 : ℕ) : ℝ) * ((Real.pi / L) * z)) +
          Real.cos (((n + 1 : ℕ) - (j + 1 : ℕ) : ℝ) * ((Real.pi / L) * z))) := by
    ext z
    rw [deriv_beamEigFun, deriv_beamEigFun]
    have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L :=
      Real.mul_self_sqrt (by positivity)
    have hsum := Real.two_mul_cos_mul_cos
      (((n + 1 : ℕ) : ℝ) * ((Real.pi / L) * z)) (((j + 1 : ℕ) : ℝ) * ((Real.pi / L) * z))
    have hcos : 2 * Real.cos (Real.pi * (j + 1 : ℕ) * z / L) *
        Real.cos (Real.pi * (n + 1 : ℕ) * z / L) =
        Real.cos (((n + 1 : ℕ) + (j + 1 : ℕ) : ℝ) * ((Real.pi / L) * z)) +
          Real.cos (((n + 1 : ℕ) - (j + 1 : ℕ) : ℝ) * ((Real.pi / L) * z)) := by
      have ha1 : ((n + 1 : ℕ) : ℝ) * ((Real.pi / L) * z) -
          ((j + 1 : ℕ) : ℝ) * ((Real.pi / L) * z) =
          (((n + 1 : ℕ) - (j + 1 : ℕ) : ℝ) * ((Real.pi / L) * z)) := by ring
      have ha2 : ((n + 1 : ℕ) : ℝ) * ((Real.pi / L) * z) +
          ((j + 1 : ℕ) : ℝ) * ((Real.pi / L) * z) =
          (((n + 1 : ℕ) + (j + 1 : ℕ) : ℝ) * ((Real.pi / L) * z)) := by ring
      have ha3 : ((n + 1 : ℕ) : ℝ) * ((Real.pi / L) * z) = Real.pi * (n + 1 : ℕ) * z / L := by
        ring
      have ha4 : ((j + 1 : ℕ) : ℝ) * ((Real.pi / L) * z) = Real.pi * (j + 1 : ℕ) * z / L := by
        ring
      rw [ha1, ha2, ha3, ha4] at hsum
      linarith
    calc
      Real.sqrt (2 / L) * (Real.pi * (j + 1 : ℕ) / L) *
          Real.cos (Real.pi * (j + 1 : ℕ) * z / L) *
          (Real.sqrt (2 / L) * (Real.pi * (n + 1 : ℕ) / L) *
            Real.cos (Real.pi * (n + 1 : ℕ) * z / L)) =
        (Real.sqrt (2 / L) * Real.sqrt (2 / L)) *
          ((Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) / (2 * L ^ 2)) *
          (2 * Real.cos (Real.pi * (j + 1 : ℕ) * z / L) *
            Real.cos (Real.pi * (n + 1 : ℕ) * z / L)) := by ring
      _ = ((Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) / L ^ 3) *
          (Real.cos (((n + 1 : ℕ) + (j + 1 : ℕ) : ℝ) * ((Real.pi / L) * z)) +
            Real.cos (((n + 1 : ℕ) - (j + 1 : ℕ) : ℝ) * ((Real.pi / L) * z))) := by
        rw [hsq, hcos]
        field_simp [hL.ne']
  rw [beamCouplingCoeff_def, hrestrict, hpt, intervalIntegral.integral_const_mul, hsub,
    beamFreq_def]
  simp only [smul_eq_mul]
  have hj : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [ha, hL.ne', Real.pi_ne_zero, hj]
  simp_rw [mul_comm _ (((n + 1 : ℕ) - (j + 1 : ℕ) : ℝ))]

/-- Closed-form off-diagonal coupling coefficient `b_{n+1, j+1}` for `n ≠ j` on
`0 ≤ z₁ ≤ z₂ ≤ L`. -/
theorem beamCouplingCoeff_of_ne {a L z₁ z₂ : ℝ} (ha : a ≠ 0) (hL : 0 < L)
    (hz₁ : 0 ≤ z₁) (hz₁₂ : z₁ ≤ z₂) (hz₂ : z₂ ≤ L) {n j : ℕ} (hne : n ≠ j) :
    beamCouplingCoeff a L z₁ z₂ n j =
      ((n + 1 : ℕ) : ℝ) / (a * Real.pi * ((j + 1 : ℕ) : ℝ) * ((j : ℝ) - (n : ℝ))) *
        (Real.sin (((j : ℝ) - (n : ℝ)) * Real.pi * z₁ / L) +
          Real.sin (((n : ℝ) - (j : ℝ)) * Real.pi * z₂ / L)) +
      ((n + 1 : ℕ) : ℝ) /
        (a * Real.pi * ((j + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ))) *
        (Real.sin ((((n + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ)) * Real.pi * z₁ / L) -
          Real.sin ((((n + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ)) * Real.pi * z₂ / L)) := by
  have hp : ((n + 1 : ℕ) + (j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hjn : (j : ℝ) - (n : ℝ) ≠ 0 := fun hzero =>
    hne (Nat.cast_injective (sub_eq_zero.mp hzero).symm)
  have hq : ((n + 1 : ℕ) - (j + 1 : ℕ) : ℝ) ≠ 0 := by
    push_cast
    intro hzero
    apply hjn
    linarith
  have hint1 := intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) hp
    (a := Real.pi * z₁ / L) (b := Real.pi * z₂ / L)
  have hint2 := intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) hq
    (a := Real.pi * z₁ / L) (b := Real.pi * z₂ / L)
  rw [integral_cos, smul_eq_mul] at hint1 hint2
  have hc1 : Continuous (fun s => Real.cos (((n + 1 : ℕ) + (j + 1 : ℕ) : ℝ) * s)) := by fun_prop
  have hc2 : Continuous (fun s => Real.cos (((n + 1 : ℕ) - (j + 1 : ℕ) : ℝ) * s)) := by fun_prop
  rw [beamCouplingCoeff_eq_integral_cos ha hL hz₁ hz₁₂ hz₂ n j,
    intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    hint1, hint2]
  have harg1 : ((n + 1 : ℕ) - (j + 1 : ℕ) : ℝ) * (Real.pi * z₂ / L) =
      ((n : ℝ) - (j : ℝ)) * Real.pi * z₂ / L := by push_cast; ring
  have harg2 : ((n + 1 : ℕ) - (j + 1 : ℕ) : ℝ) * (Real.pi * z₁ / L) =
      -(((j : ℝ) - (n : ℝ)) * Real.pi * z₁ / L) := by push_cast; ring
  have harg3 : ((n + 1 : ℕ) + (j + 1 : ℕ) : ℝ) * (Real.pi * z₂ / L) =
      (((n + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ)) * Real.pi * z₂ / L := by ring
  have harg4 : ((n + 1 : ℕ) + (j + 1 : ℕ) : ℝ) * (Real.pi * z₁ / L) =
      (((n + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ)) * Real.pi * z₁ / L := by ring
  have hdiff : ((n + 1 : ℕ) - (j + 1 : ℕ) : ℝ) = -((j : ℝ) - (n : ℝ)) := by push_cast; ring
  have hj : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [harg1, harg2, Real.sin_neg, harg3, harg4, hdiff]
  field_simp [ha, hL.ne', Real.pi_ne_zero, hj, hjn, hp]
  push_cast
  ring

/-- Closed-form diagonal coupling coefficient `b_{n+1, n+1}` on `0 ≤ z₁ ≤ z₂ ≤ L`. -/
theorem beamCouplingCoeff_diag {a L z₁ z₂ : ℝ} (ha : a ≠ 0) (hL : 0 < L)
    (hz₁ : 0 ≤ z₁) (hz₁₂ : z₁ ≤ z₂) (hz₂ : z₂ ≤ L) (n : ℕ) :
    beamCouplingCoeff a L z₁ z₂ n n =
      (z₁ - z₂) / (a * L) +
        (1 / (2 * a * Real.pi * ((n + 1 : ℕ) : ℝ))) *
          (Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * z₁ / L) -
            Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * z₂ / L)) := by
  have hp : ((n + 1 : ℕ) + (n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hint1 := intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) hp
    (a := Real.pi * z₁ / L) (b := Real.pi * z₂ / L)
  rw [integral_cos, smul_eq_mul] at hint1
  have hc1 : Continuous (fun s => Real.cos (((n + 1 : ℕ) + (n + 1 : ℕ) : ℝ) * s)) := by fun_prop
  rw [beamCouplingCoeff_eq_integral_cos ha hL hz₁ hz₁₂ hz₂ n n]
  have hsimp : (fun s => Real.cos (((n + 1 : ℕ) + (n + 1 : ℕ) : ℝ) * s) +
      Real.cos (((n + 1 : ℕ) - (n + 1 : ℕ) : ℝ) * s)) =
      fun s => Real.cos (((n + 1 : ℕ) + (n + 1 : ℕ) : ℝ) * s) + 1 := by
    ext s; simp
  rw [hsimp, intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
    hint1, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have hp2 : ((n + 1 : ℕ) + (n + 1 : ℕ) : ℝ) = 2 * ((n + 1 : ℕ) : ℝ) := by ring
  have harg1 : ((n + 1 : ℕ) + (n + 1 : ℕ) : ℝ) * (Real.pi * z₂ / L) =
      2 * Real.pi * ((n + 1 : ℕ) : ℝ) * z₂ / L := by ring
  have harg2 : ((n + 1 : ℕ) + (n + 1 : ℕ) : ℝ) * (Real.pi * z₁ / L) =
      2 * Real.pi * ((n + 1 : ℕ) : ℝ) * z₁ / L := by ring
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [harg1, harg2, hp2]
  field_simp [ha, hL.ne', Real.pi_ne_zero, hn]
  ring

/-- Full-span reduction `[z₁, z₂] = [0, L]`: the coupling matrix reduces to `-(1 / a)` times the
identity (`b_{nj} = -(1 / a) δ_{nj}`). -/
theorem beamCouplingCoeff_fullSpan {a L : ℝ} (ha : a ≠ 0) (hL : 0 < L) (n j : ℕ) :
    beamCouplingCoeff a L 0 L n j = if n = j then -(1 / a) else 0 := by
  split_ifs with hnj
  · subst hnj
    rw [beamCouplingCoeff_diag ha hL le_rfl hL.le le_rfl n]
    have h2 : 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * L / L =
        ((2 * (n + 1) : ℕ) : ℝ) * Real.pi := by
      push_cast; field_simp [hL.ne']
    rw [mul_zero, zero_div, Real.sin_zero, h2, Real.sin_nat_mul_pi]
    field_simp [ha, hL.ne']
    ring
  · rw [beamCouplingCoeff_of_ne ha hL le_rfl hL.le le_rfl hnj]
    have hs2 : ((n : ℝ) - (j : ℝ)) * Real.pi * L / L =
        (((n : ℤ) - (j : ℤ) : ℤ) : ℝ) * Real.pi := by
      push_cast; field_simp [hL.ne']
    have hs3 : (((n + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ)) * Real.pi * L / L =
        (((n + 1) + (j + 1) : ℕ) : ℝ) * Real.pi := by
      push_cast; field_simp [hL.ne']
    rw [mul_zero, zero_div, mul_zero, zero_div, Real.sin_zero,
      hs2, Real.sin_int_mul_pi, hs3, Real.sin_nat_mul_pi]
    ring

end Papers.arxiv_2403_06029
