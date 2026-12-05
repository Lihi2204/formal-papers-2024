module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Touboul, Bruno Lombard, Raphaël
   Assier, Sébastien Guenneau, Richard Craster, "Propagation and non-reciprocity in
   time-modulated diffusion through the lens of high-order homogenization", arXiv:2407.08456
   (v1), https://arxiv.org/abs/2407.08456, DOI: https://doi.org/10.1098/rspa.2024.0513. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2407_08456.FloquetBloch
public import Papers.arxiv_2407_08456.Model1GammaConstant
public import Papers.arxiv_2407_08456.Model2Homogenization

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Model 2 Non-Reciprocity Reduction, Effective PDE, and Bilayer Polynomial Analysis

Formalizes Sections 6.1–6.3 of `arXiv:2407.08456v1`: the master reduction of
$\mathcal{N}_{\mathrm{adv}}$, strict single-parameter non-reciprocity ($\sigma$-only and
$\rho$-only modulation), specialization of `\eqref{eff_order2_adv}` at $\sigma \equiv 1, f = 0$
and $C^3$ dimensionalization to `\eqref{eq:final_eff_eq_adv}`, dispersive parameter $\beta_3$
(`\eqref{eq:beta3}`, `\eqref{eq:beta3_bilayer}`), harmonic dispersion relation (L972), and
exact bilayer polynomial characterization $\mathcal{N}_{\mathrm{adv}}(\varphi) = 0 \iff
\rho_A \sigma_A = \rho_B \sigma_B$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_08456.nonRecipCoeffAdv_eq`, `nonRecipCoeffAdv_eq_normalized`:
  master reduction of $\mathcal{N}_{\mathrm{adv}}$ (`\eqref{eq:Ncoeff_adv_final}`).
* `Papers.arxiv_2407_08456.nonRecipCoeffAdv_rho_const`, `nonRecipCoeffAdv_rho_const_pos`,
  `nonRecipCoeffAdv_sigma_one`, `nonRecipCoeffAdv_sigma_one_pos`: strict single-parameter
  non-reciprocity theorems (Sections 6.1–6.2).
* `Papers.arxiv_2407_08456.effOrder2AdvRhs_sigma_one_f_zero`, `beta3`, `beta3_bilayer`,
  `IsAdvSecondOrderSolDimless`, `IsAdvSecondOrderSolDim`,
  `isAdvSecondOrderSolDim_iff_dimless`, `dispersionAdvSigmaOne_re_im`: specialization and
  dimensionalization to `\eqref{eq:final_eff_eq_adv}`, $\beta_3$, and L972 dispersion.
* `Papers.arxiv_2407_08456.nonRecipCoeffAdv_bilayer_eq`, `nonRecipCoeffAdv_bilayer_poly_eq`,
  `nonRecipCoeffAdv_bilayer_eq_zero_iff`, `nonRecipCoeffAdv_bilayer_ne_zero`: Section 6.3 bilayer
  polynomial identity and exact vanishing criterion.

## Source correspondence

* `Prsa5-HAL.tex` (`arXiv:2407.08456v1`):
  * Section `\ref{Sec:Homog_advection}` (L914–L1002): Eqs. `\eqref{eq:Ncoeff_adv}`–
    `\eqref{eq:beta3_bilayer}`, L972, and Section 6.3.

## Formalization Notes

* Section 6.3 (L1000–L1001) states that $\mathcal{N}_{\mathrm{adv}}(\varphi)$ is a non-zero
  polynomial of degree 4 in $\varphi$ with at most 4 values on $(0, 1)$, and Section 6 (L935)
  states it was always observed non-zero numerically. Exact integration yields
  $(\gamma_0\rho)\mathcal{N}_{\mathrm{adv}} = \frac{c v}{6}\varphi^2(1-\varphi)^2
  [(\rho_A-\rho_B) - (\gamma_0\rho)\sigma_0(\sigma_A^{-1}-\sigma_B^{-1})]^2$, whose
  cleared-denominator polynomial simplifies identically to
  $\frac{c v}{6}\varphi^2(1-\varphi)^2(\rho_A\sigma_B^{-1} - \rho_B\sigma_A^{-1})^2$.
  Thus for $c v \neq 0$ and $\rho_A\sigma_A \neq \rho_B\sigma_B$,
  $\mathcal{N}_{\mathrm{adv}}(\varphi)$ never vanishes on $(0, 1)$, whereas when
  $\rho_A\sigma_A = \rho_B\sigma_B$ it vanishes identically on $(0, 1)$.
-/

public section

namespace Papers.arxiv_2407_08456

open MeasureTheory Set

/-! ### 1. Master Reduction Theorem for $\mathcal{N}_{\mathrm{adv}}$ -/

section MasterReduction

private lemma unitMean_rho_mul_eq_neg_D {B : Finset ℝ} {ρ u u' : ℝ → ℝ}
    (hρ : IsPiecewiseReg B ρ) (hu : IsPiecewiseC1Periodic B u u') (humean : unitMean u = 0) :
    unitMean (fun y ↦ ρ y * u y) = -unitMean (fun y ↦ rhoAntideriv ρ y * u' y) := by
  have hibp := unitMean_mul_deriv_eq_neg (rhoAntideriv_c1 hρ) hu
  have heq : (fun y ↦ ρ y * u y) = fun y ↦ (ρ y - gamma0 ρ) * u y + gamma0 ρ * u y := by
    ext y; ring
  have hi1 : IntervalIntegrable (fun y ↦ (ρ y - gamma0 ρ) * u y) volume 0 1 :=
    ((hρ.sub (isPiecewiseReg_const B (gamma0 ρ))).mul hu.toIsPiecewiseReg).intervalIntegrable
  have hi2 : IntervalIntegrable (fun y ↦ gamma0 ρ * u y) volume 0 1 :=
    (hu.toIsPiecewiseReg.const_mul (gamma0 ρ)).intervalIntegrable
  rw [heq, unitMean_add hi1 hi2, unitMean_smul, humean, mul_zero, add_zero]
  linarith

private lemma unitMean_sigma0_mul_P_mul_D_mul_inv_sigma {B : Finset ℝ} {σ ρ P P' : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ) (hρ : IsPiecewiseReg B ρ) (hP : IsCellP B σ P P') :
    sigma0 σ * unitMean (fun y ↦ P y * rhoAntideriv ρ y * (σ y)⁻¹) =
      -(1 / 2) * unitMean (fun y ↦ ρ y * P y ^ 2) +
        (1 / 2) * gamma0 ρ * unitMean (fun y ↦ P y ^ 2) +
          unitMean (fun y ↦ P y * rhoAntideriv ρ y) := by
  have hP0 := isCellP_iff.mp hP
  have hDc1 := rhoAntideriv_c1 hρ
  have hDreg := hDc1.toIsPiecewiseReg
  have hPreg := hP0.c1.toIsPiecewiseReg
  have hibp := unitMean_mul_deriv_eq_neg (hP0.c1.mul hP0.c1) hDc1
  have h1 : (fun y ↦ (P y * P y) * (ρ y - gamma0 ρ)) =
      fun y ↦ ρ y * P y ^ 2 - gamma0 ρ * P y ^ 2 := by ext y; ring
  have h2 : (fun y ↦ (P' y * P y + P y * P' y) * rhoAntideriv ρ y) =
      fun y ↦ 2 * (P y * P' y * rhoAntideriv ρ y) := by ext y; ring
  rw [h1, h2, unitMean_sub (hρ.mul hPreg.sq).intervalIntegrable
    (hPreg.sq.const_mul (gamma0 ρ)).intervalIntegrable, unitMean_smul, unitMean_smul] at hibp
  have hsplit : (fun y ↦ sigma0 σ * (P y * rhoAntideriv ρ y * (σ y)⁻¹)) =
      fun y ↦ P y * P' y * rhoAntideriv ρ y + P y * rhoAntideriv ρ y := by
    ext y
    have hne : σ y ≠ 0 := IsPositiveLaminate.ne_zero hσ y
    have hs := sigma_mul_P'_add_one_eq_sigma0 hσ hP y
    calc sigma0 σ * (P y * rhoAntideriv ρ y * (σ y)⁻¹) =
          (σ y * (P' y + 1)) * P y * rhoAntideriv ρ y * (σ y)⁻¹ := by rw [← hs]; ring
      _ = P y * P' y * rhoAntideriv ρ y + P y * rhoAntideriv ρ y := by field_simp
  rw [← unitMean_smul, hsplit,
    unitMean_add ((hPreg.mul hP0.c1.deriv_reg).mul hDreg).intervalIntegrable
      (hPreg.mul hDreg).intervalIntegrable]
  linarith

private lemma unitMean_sigma_mul_LAdv'_eq {B : Finset ℝ}
    {σ ρ P P' S S' RAdv RAdv' LAdv LAdv' : ℝ → ℝ} {c v : ℝ}
    (hσ : IsPositiveLaminate B σ) (hρ : IsPiecewiseReg B ρ)
    (hP : IsCellP B σ P P') (hS : IsCellS B σ (fun y ↦ c * ρ y) P S S')
    (hRAdv : IsCellRAdv B σ ρ P RAdv RAdv' c v)
    (hLAdv : IsCellLAdv B σ ρ P S RAdv RAdv' LAdv LAdv' c v) :
    unitMean (fun y ↦ σ y * RAdv y) + unitMean (fun y ↦ σ y * LAdv' y) =
      c * v * unitMean (fun y ↦ ρ y * P y ^ 2) -
        c * v * unitMean (fun y ↦ P y * rhoAntideriv ρ y) -
          v * sigma0 σ * unitMean (fun y ↦ S' y * P y) := by
  have hP0 := isCellP_iff.mp hP
  have hreg := IsPositiveLaminate.reg hσ
  have hDreg := (rhoAntideriv_c1 hρ).toIsPiecewiseReg
  have hPreg := hP0.c1.toIsPiecewiseReg
  have hm := (isCellLAdv_iff.mp hLAdv).unitMean_sigma_mul_deriv_eq hσ hP
  have hRAdv'_P : unitMean (fun y ↦ σ y * RAdv' y * P y) =
      c * v * unitMean (fun y ↦ P y * rhoAntideriv ρ y) -
        c * v * gamma0 ρ * unitMean (fun y ↦ P y ^ 2) := by
    set mD := unitMean (fun z ↦ rhoAntideriv ρ z * (σ z)⁻¹)
    have heq : (fun y ↦ σ y * RAdv' y * P y) =
        fun y ↦ (c * v) * (P y * rhoAntideriv ρ y) - (c * v * sigma0 σ * mD) * P y -
          (c * v * gamma0 ρ) * P y ^ 2 := by
      ext y
      have hne : σ y ≠ 0 := IsPositiveLaminate.ne_zero hσ y
      rw [RAdv'_eq hσ hρ hP hRAdv y]
      change σ y * (c * v * (σ y)⁻¹ * (rhoAntideriv ρ y - sigma0 σ * mD - gamma0 ρ * P y)) * P y = _
      field_simp
    have hi1 := ((hPreg.mul hDreg).const_mul (c * v)).intervalIntegrable
    have hi2 := (hPreg.const_mul (c * v * sigma0 σ * mD)).intervalIntegrable
    rw [heq, unitMean_sub (hi1.sub hi2) (hPreg.sq.const_mul (c * v * gamma0 ρ)).intervalIntegrable,
      unitMean_sub hi1 hi2, unitMean_smul, unitMean_smul, unitMean_smul, hP0.mean_zero]
    ring
  have hrhs_eq : unitMean (fun y ↦ ((ρ y - gamma0 ρ) * c * v * P y - σ y * RAdv' y) * P y) =
      c * v * unitMean (fun y ↦ ρ y * P y ^ 2) -
        c * v * unitMean (fun y ↦ P y * rhoAntideriv ρ y) := by
    have heq : (fun y ↦ ((ρ y - gamma0 ρ) * c * v * P y - σ y * RAdv' y) * P y) =
        fun y ↦ ((c * v) * (ρ y * P y ^ 2) - (c * v * gamma0 ρ) * P y ^ 2) -
          σ y * RAdv' y * P y := by ext y; ring
    have hi1 := ((hρ.mul hPreg.sq).const_mul (c * v)).intervalIntegrable
    have hi2 := (hPreg.sq.const_mul (c * v * gamma0 ρ)).intervalIntegrable
    rw [heq, unitMean_sub (hi1.sub hi2)
        ((hreg.mul (isCellRAdv_iff.mp hRAdv).c1.deriv_reg).mul hPreg).intervalIntegrable,
      unitMean_sub hi1 hi2, unitMean_smul, unitMean_smul, hRAdv'_P]
    ring
  have hsh_eq : unitMean (fun y ↦ (v * sigma0 σ * S y + σ y * RAdv y) * P' y) =
      -v * sigma0 σ * unitMean (fun y ↦ S' y * P y) - unitMean (fun y ↦ σ y * RAdv y) := by
    have heq : (fun y ↦ (v * sigma0 σ * S y + σ y * RAdv y) * P' y) =
        fun y ↦ (v * sigma0 σ) * (S y * P' y) + σ y * P' y * RAdv y := by ext y; ring
    have hS0 := isCellS_iff.mp hS
    have hR0 := isCellRAdv_iff.mp hRAdv
    rw [heq,
      unitMean_add ((hS0.c1.toIsPiecewiseReg.mul hP0.c1.deriv_reg).const_mul _).intervalIntegrable
        ((hreg.mul hP0.c1.deriv_reg).mul hR0.c1.toIsPiecewiseReg).intervalIntegrable,
      unitMean_smul, unitMean_mul_deriv_eq_neg hS0.c1 hP0.c1,
      unitMean_sigma_mul_P'_mul_R hσ hP hR0.c1.toIsPiecewiseReg hR0.mean_zero]
    ring
  rw [hrhs_eq, hsh_eq] at hm
  linarith

/-- Master reduction theorem for $\mathcal{N}_{\mathrm{adv}}$ for general $\sigma_0$:
$$\mathcal{N}_{\mathrm{adv}} =
\frac{2c\sigma_0 v}{\gamma_0\rho}\left(\left\langle \frac{D^2}{\sigma}\right\rangle -
\sigma_0\left\langle\frac{D}{\sigma}\right\rangle^2\right) +
2cv\langle\rho P^2\rangle - 4cv\langle P D\rangle.$$ -/
theorem nonRecipCoeffAdv_eq {B : Finset ℝ}
    {σ ρ P P' S S' RAdv RAdv' LAdv LAdv' : ℝ → ℝ} {c v : ℝ}
    (hσ : IsPositiveLaminate B σ) (hρ : IsPositiveLaminate B ρ)
    (hP : IsCellP B σ P P') (hS : IsCellS B σ (fun y ↦ c * ρ y) P S S')
    (hRAdv : IsCellRAdv B σ ρ P RAdv RAdv' c v)
    (hLAdv : IsCellLAdv B σ ρ P S RAdv RAdv' LAdv LAdv' c v) :
    nonRecipCoeffAdv σ ρ RAdv S LAdv' v =
      (2 * c * sigma0 σ * v / gamma0 ρ) *
        (unitMean (fun y ↦ rhoAntideriv ρ y ^ 2 * (σ y)⁻¹) -
          sigma0 σ * (unitMean (fun y ↦ rhoAntideriv ρ y * (σ y)⁻¹)) ^ 2) +
        2 * c * v * unitMean (fun y ↦ ρ y * P y ^ 2) -
          4 * c * v * unitMean (fun y ↦ P y * rhoAntideriv ρ y) := by
  have hP0 := isCellP_iff.mp hP
  have hρ_reg := IsPositiveLaminate.reg hρ
  have hinv := IsPositiveLaminate.inv_reg hσ
  have hDreg := (rhoAntideriv_c1 hρ_reg).toIsPiecewiseReg
  have hPreg := hP0.c1.toIsPiecewiseReg
  have hS0 := isCellS_iff.mp hS
  have hR0 := isCellRAdv_iff.mp hRAdv
  have hs0 : sigma0 σ ≠ 0 := sigma0_ne_zero hσ
  have hg0 : gamma0 ρ ≠ 0 := gamma0_ne_zero hρ
  set mD := unitMean (fun z ↦ rhoAntideriv ρ z * (σ z)⁻¹)
  have hS'_P : unitMean (fun y ↦ S' y * P y) =
      c * unitMean (fun y ↦ P y * rhoAntideriv ρ y * (σ y)⁻¹) -
        c * (gamma0 ρ / sigma0 σ) * unitMean (fun y ↦ P y ^ 2) := by
    have heq : (fun y ↦ S' y * P y) =
        fun y ↦ c * (P y * rhoAntideriv ρ y * (σ y)⁻¹) -
          (c * sigma0 σ * mD) * (P y * (σ y)⁻¹) -
            (c * (gamma0 ρ / sigma0 σ)) * P y ^ 2 := by
      ext y; rw [S'_adv_eq hσ hρ_reg hP hS y]
      change (c * (σ y)⁻¹ * (rhoAntideriv ρ y - sigma0 σ * mD) -
        c * (gamma0 ρ / sigma0 σ) * P y) * P y = _
      ring
    have hi1 := (((hPreg.mul hDreg).mul hinv).const_mul c).intervalIntegrable
    have hi2 := ((hPreg.mul hinv).const_mul (c * sigma0 σ * mD)).intervalIntegrable
    rw [heq, unitMean_sub (hi1.sub hi2)
        (hPreg.sq.const_mul (c * (gamma0 ρ / sigma0 σ))).intervalIntegrable,
      unitMean_sub hi1 hi2, unitMean_smul, unitMean_smul, unitMean_smul,
      unitMean_P_mul_inv_sigma_eq_zero hσ hP, mul_zero, sub_zero]
  have hD_sum : unitMean (fun y ↦ rhoAntideriv ρ y * RAdv' y) +
      v * unitMean (fun y ↦ rhoAntideriv ρ y * S' y) =
      2 * c * v * (unitMean (fun y ↦ rhoAntideriv ρ y ^ 2 * (σ y)⁻¹) - sigma0 σ * mD ^ 2) -
        c * v * gamma0 ρ * unitMean (fun y ↦ P y * rhoAntideriv ρ y * (σ y)⁻¹) -
          c * v * (gamma0 ρ / sigma0 σ) * unitMean (fun y ↦ P y * rhoAntideriv ρ y) := by
    have heq : (fun y ↦ rhoAntideriv ρ y * RAdv' y + v * (rhoAntideriv ρ y * S' y)) =
        fun y ↦ (2 * c * v) * (rhoAntideriv ρ y ^ 2 * (σ y)⁻¹) -
          (2 * c * v * sigma0 σ * mD) * (rhoAntideriv ρ y * (σ y)⁻¹) -
            (c * v * gamma0 ρ) * (P y * rhoAntideriv ρ y * (σ y)⁻¹) -
              (c * v * (gamma0 ρ / sigma0 σ)) * (P y * rhoAntideriv ρ y) := by
      ext y; rw [RAdv'_eq hσ hρ_reg hP hRAdv y, S'_adv_eq hσ hρ_reg hP hS y]
      change rhoAntideriv ρ y * (c * v * (σ y)⁻¹ *
          (rhoAntideriv ρ y - sigma0 σ * mD - gamma0 ρ * P y)) +
        v * (rhoAntideriv ρ y * (c * (σ y)⁻¹ * (rhoAntideriv ρ y - sigma0 σ * mD) -
          c * (gamma0 ρ / sigma0 σ) * P y)) = _
      ring
    have hi1 := ((hDreg.sq.mul hinv).const_mul (2 * c * v)).intervalIntegrable
    have hi2 := ((hDreg.mul hinv).const_mul (2 * c * v * sigma0 σ * mD)).intervalIntegrable
    have hi3 := (((hPreg.mul hDreg).mul hinv).const_mul (c * v * gamma0 ρ)).intervalIntegrable
    have hi4 := ((hPreg.mul hDreg).const_mul (c * v * (gamma0 ρ / sigma0 σ))).intervalIntegrable
    have hmean_lhs : unitMean (fun y ↦ rhoAntideriv ρ y * RAdv' y +
        v * (rhoAntideriv ρ y * S' y)) =
        unitMean (fun y ↦ rhoAntideriv ρ y * RAdv' y) +
          v * unitMean (fun y ↦ rhoAntideriv ρ y * S' y) := by
      rw [unitMean_add (hDreg.mul hR0.c1.deriv_reg).intervalIntegrable
        ((hDreg.mul hS0.c1.deriv_reg).const_mul v).intervalIntegrable, unitMean_smul]
    rw [← hmean_lhs, heq, unitMean_sub ((hi1.sub hi2).sub hi3) hi4,
      unitMean_sub (hi1.sub hi2) hi3, unitMean_sub hi1 hi2,
      unitMean_smul, unitMean_smul, unitMean_smul, unitMean_smul]
    change (2 * c * v) * unitMean (fun y ↦ rhoAntideriv ρ y ^ 2 * (σ y)⁻¹) -
      (2 * c * v * sigma0 σ * mD) * mD - _ - _ = _
    ring
  rw [nonRecipCoeffAdv_def,
    unitMean_rho_mul_eq_neg_D hρ_reg hR0.c1 hR0.mean_zero,
    unitMean_rho_mul_eq_neg_D hρ_reg hS0.c1 hS0.mean_zero,
    show -(sigma0 σ / gamma0 ρ) * -unitMean (fun y ↦ rhoAntideriv ρ y * RAdv' y) -
        v * (sigma0 σ / gamma0 ρ) * -unitMean (fun y ↦ rhoAntideriv ρ y * S' y) +
          unitMean (fun y ↦ σ y * RAdv y) + unitMean (fun y ↦ σ y * LAdv' y) =
        (sigma0 σ / gamma0 ρ) * (unitMean (fun y ↦ rhoAntideriv ρ y * RAdv' y) +
          v * unitMean (fun y ↦ rhoAntideriv ρ y * S' y)) +
          (unitMean (fun y ↦ σ y * RAdv y) + unitMean (fun y ↦ σ y * LAdv' y)) by ring,
    hD_sum, unitMean_sigma_mul_LAdv'_eq hσ hρ_reg hP hS hRAdv hLAdv, hS'_P]
  have hPDinv := unitMean_sigma0_mul_P_mul_D_mul_inv_sigma hσ hρ_reg hP
  set A1 := unitMean (fun y ↦ rhoAntideriv ρ y ^ 2 * (σ y)⁻¹)
  set A2 := unitMean (fun y ↦ P y * rhoAntideriv ρ y * (σ y)⁻¹)
  set A3 := unitMean (fun y ↦ ρ y * P y ^ 2)
  set A4 := unitMean (fun y ↦ P y ^ 2)
  set A5 := unitMean (fun y ↦ P y * rhoAntideriv ρ y)
  have hrel1 : (sigma0 σ / gamma0 ρ) * (2 * c * v * (A1 - sigma0 σ * mD ^ 2) -
      c * v * gamma0 ρ * A2 - c * v * (gamma0 ρ / sigma0 σ) * A5) =
      (2 * c * sigma0 σ * v / gamma0 ρ) * (A1 - sigma0 σ * mD ^ 2) -
        c * v * (sigma0 σ * A2) - c * v * A5 := by field_simp
  have hrel2 : v * sigma0 σ * (c * A2 - c * (gamma0 ρ / sigma0 σ) * A4) =
      c * v * (sigma0 σ * A2) - c * v * gamma0 ρ * A4 := by field_simp
  rw [hrel1, hrel2, hPDinv]; ring

/-- Normalized master reduction when $\langle 1/\sigma \rangle = 1$ (so $\sigma_0 = 1$). -/
theorem nonRecipCoeffAdv_eq_normalized {B : Finset ℝ}
    {σ ρ P P' S S' RAdv RAdv' LAdv LAdv' : ℝ → ℝ} {c v : ℝ}
    (hσ : IsPositiveLaminate B σ) (hσ_norm : unitMean (fun y ↦ (σ y)⁻¹) = 1)
    (hρ : IsPositiveLaminate B ρ)
    (hP : IsCellP B σ P P') (hS : IsCellS B σ (fun y ↦ c * ρ y) P S S')
    (hRAdv : IsCellRAdv B σ ρ P RAdv RAdv' c v)
    (hLAdv : IsCellLAdv B σ ρ P S RAdv RAdv' LAdv LAdv' c v) :
    nonRecipCoeffAdv σ ρ RAdv S LAdv' v =
      (2 * c * v / gamma0 ρ) *
        (unitMean (fun y ↦ rhoAntideriv ρ y ^ 2 * (σ y)⁻¹) -
          (unitMean (fun y ↦ rhoAntideriv ρ y * (σ y)⁻¹)) ^ 2) +
        2 * c * v * unitMean (fun y ↦ ρ y * P y ^ 2) -
          4 * c * v * unitMean (fun y ↦ P y * rhoAntideriv ρ y) := by
  have hs0_one : sigma0 σ = 1 := by rw [sigma0_def, hσ_norm, inv_one]
  rw [nonRecipCoeffAdv_eq hσ hρ hP hS hRAdv hLAdv, hs0_one]; ring

end MasterReduction

/-! ### 2. Single-Parameter Non-Reciprocity -/

section SingleParameterModel2

/-- When $\rho$ is constant ($\delta\rho = 0$),
$\mathcal{N}_{\mathrm{adv}} = 2 c v (\gamma_0\rho) \langle P^2 \rangle$. -/
theorem nonRecipCoeffAdv_rho_const {B : Finset ℝ}
    {σ ρ P P' S S' RAdv RAdv' LAdv LAdv' : ℝ → ℝ} {c v ρ0 : ℝ}
    (hσ : IsPositiveLaminate B σ) (hρ : IsPositiveLaminate B ρ)
    (hρ_const : ∀ y ∈ Ioo (0 : ℝ) 1, y ∉ B → ρ y = ρ0)
    (hP : IsCellP B σ P P') (hS : IsCellS B σ (fun y ↦ c * ρ y) P S S')
    (hRAdv : IsCellRAdv B σ ρ P RAdv RAdv' c v)
    (hLAdv : IsCellLAdv B σ ρ P S RAdv RAdv' LAdv LAdv' c v) :
    nonRecipCoeffAdv σ ρ RAdv S LAdv' v =
      2 * c * v * gamma0 ρ * unitMean (fun y ↦ P y ^ 2) := by
  have hD0 := rhoAntideriv_eq_zero_of_const ρ0 hρ_const (IsPositiveLaminate.reg hρ)
  have hm4 : unitMean (fun y ↦ ρ y * P y ^ 2) = gamma0 ρ * unitMean (fun y ↦ P y ^ 2) := by
    have hg0 : gamma0 ρ = ρ0 := by
      rw [gamma0_def, unitMean_congr_off_finset B hρ_const, unitMean_const]
    rw [hg0, unitMean_congr_off_finset B (g := fun y ↦ ρ0 * P y ^ 2)
      (fun y hy hyB ↦ by rw [hρ_const y hy hyB]), unitMean_smul]
  rw [nonRecipCoeffAdv_eq hσ hρ hP hS hRAdv hLAdv,
    show (fun y ↦ rhoAntideriv ρ y ^ 2 * (σ y)⁻¹) = fun _ ↦ 0 by ext y; simp [hD0 y],
    show (fun y ↦ rhoAntideriv ρ y * (σ y)⁻¹) = fun _ ↦ 0 by ext y; simp [hD0 y],
    show (fun y ↦ P y * rhoAntideriv ρ y) = fun _ ↦ 0 by ext y; simp [hD0 y],
    unitMean_zero, hm4]
  ring

/-- Strict positivity of $\mathcal{N}_{\mathrm{adv}}$ when $\rho$ is constant,
$c, v, \gamma_0\rho > 0$, and $\sigma$ is non-constant on $(0, 1) \setminus B$. -/
theorem nonRecipCoeffAdv_rho_const_pos {B : Finset ℝ}
    {σ ρ P P' S S' RAdv RAdv' LAdv LAdv' : ℝ → ℝ} {c v ρ0 : ℝ}
    (hc : 0 < c) (hv : 0 < v)
    (hσ : IsPositiveLaminate B σ)
    (hσ_nonconst : ¬ ∃ s0 : ℝ, ∀ y ∈ Ioo (0 : ℝ) 1, y ∉ B → σ y = s0)
    (hρ : IsPositiveLaminate B ρ)
    (hρ_const : ∀ y ∈ Ioo (0 : ℝ) 1, y ∉ B → ρ y = ρ0)
    (hP : IsCellP B σ P P') (hS : IsCellS B σ (fun y ↦ c * ρ y) P S S')
    (hRAdv : IsCellRAdv B σ ρ P RAdv RAdv' c v)
    (hLAdv : IsCellLAdv B σ ρ P S RAdv RAdv' LAdv LAdv' c v) :
    0 < nonRecipCoeffAdv σ ρ RAdv S LAdv' v := by
  have hP0 := isCellP_iff.mp hP
  rw [nonRecipCoeffAdv_rho_const hσ hρ hρ_const hP hS hRAdv hLAdv]
  have hP2_nn : 0 ≤ unitMean (fun y ↦ P y ^ 2) := unitMean_nonneg fun _ _ ↦ sq_nonneg _
  have hP2_ne : unitMean (fun y ↦ P y ^ 2) ≠ 0 := by
    intro hzero
    have hP'0 := deriv_eq_zero_of_unitMean_sq_eq_zero hP0.c1 hP0.mean_zero (fun _ _ _ ↦ rfl) hzero
    apply hσ_nonconst
    refine ⟨sigma0 σ, fun y hy hyB ↦ ?_⟩
    have hs := sigma_mul_P'_add_one_eq_sigma0 hσ hP y
    rwa [hP'0 y hy hyB, zero_add, mul_one] at hs
  exact mul_pos (mul_pos (mul_pos (by positivity) hv) (gamma0_pos hρ))
    (lt_of_le_of_ne hP2_nn (Ne.symm hP2_ne))

/-- When $\sigma \equiv 1$,
$\mathcal{N}_{\mathrm{adv}} =
\frac{2 c v}{\gamma_0\rho}(\langle D^2 \rangle - \langle D \rangle^2)$. -/
theorem nonRecipCoeffAdv_sigma_one {B : Finset ℝ}
    {ρ P P' S S' RAdv RAdv' LAdv LAdv' : ℝ → ℝ} {c v : ℝ}
    (hρ : IsPositiveLaminate B ρ)
    (hP : IsCellP B (fun _ ↦ 1) P P')
    (hS : IsCellS B (fun _ ↦ 1) (fun y ↦ c * ρ y) P S S')
    (hRAdv : IsCellRAdv B (fun _ ↦ 1) ρ P RAdv RAdv' c v)
    (hLAdv : IsCellLAdv B (fun _ ↦ 1) ρ P S RAdv RAdv' LAdv LAdv' c v) :
    nonRecipCoeffAdv (fun _ ↦ 1) ρ RAdv S LAdv' v =
      (2 * c * v / gamma0 ρ) *
        (unitMean (fun y ↦ rhoAntideriv ρ y ^ 2) - (unitMean (rhoAntideriv ρ)) ^ 2) := by
  have hσ := isPositiveLaminate_const B zero_lt_one
  obtain ⟨hP0, _⟩ := P_eq_zero_of_sigma_const zero_lt_one hP
  rw [nonRecipCoeffAdv_eq hσ hρ hP hS hRAdv hLAdv, sigma0_one,
    show (fun y ↦ ρ y * P y ^ 2) = fun _ ↦ 0 by ext y; simp [hP0 y],
    show (fun y ↦ P y * rhoAntideriv ρ y) = fun _ ↦ 0 by ext y; simp [hP0 y], unitMean_zero]
  simp only [inv_one, mul_one]; ring

/-- Strict positivity of $\mathcal{N}_{\mathrm{adv}}$ when $\sigma \equiv 1$,
$c, v, \gamma_0\rho > 0$, and $\rho$ is non-constant on $(0, 1) \setminus B$. -/
theorem nonRecipCoeffAdv_sigma_one_pos {B : Finset ℝ}
    {ρ P P' S S' RAdv RAdv' LAdv LAdv' : ℝ → ℝ} {c v : ℝ}
    (hc : 0 < c) (hv : 0 < v)
    (hρ : IsPositiveLaminate B ρ)
    (hρ_nonconst : ¬ ∃ r0 : ℝ, ∀ y ∈ Ioo (0 : ℝ) 1, y ∉ B → ρ y = r0)
    (hP : IsCellP B (fun _ ↦ 1) P P')
    (hS : IsCellS B (fun _ ↦ 1) (fun y ↦ c * ρ y) P S S')
    (hRAdv : IsCellRAdv B (fun _ ↦ 1) ρ P RAdv RAdv' c v)
    (hLAdv : IsCellLAdv B (fun _ ↦ 1) ρ P S RAdv RAdv' LAdv LAdv' c v) :
    0 < nonRecipCoeffAdv (fun _ ↦ 1) ρ RAdv S LAdv' v := by
  rw [nonRecipCoeffAdv_sigma_one hρ hP hS hRAdv hLAdv]
  have hDc1 := rhoAntideriv_c1 (IsPositiveLaminate.reg hρ)
  have hw := isPositiveLaminate_const B zero_lt_one
  have hw_mean : unitMean (fun _ : ℝ ↦ (1 : ℝ)) = 1 := unitMean_const 1
  have hle := unitMean_sq_weighted_le hDc1.toIsPiecewiseReg
    (IsPositiveLaminate.reg hw) (fun _ ↦ zero_le_one) hw_mean
  simp only [mul_one] at hle
  have hvar_nn : 0 ≤ unitMean (fun y ↦ rhoAntideriv ρ y ^ 2) - (unitMean (rhoAntideriv ρ)) ^ 2 := by
    linarith
  have hvar_ne : unitMean (fun y ↦ rhoAntideriv ρ y ^ 2) - (unitMean (rhoAntideriv ρ)) ^ 2 ≠ 0 := by
    intro hzero
    have hiff := unitMean_weighted_variance_eq_zero_iff hDc1.continuous hDc1.periodic hw hw_mean
    simp only [mul_one] at hiff
    apply hρ_nonconst
    refine ⟨gamma0 ρ, fun y hy hyB ↦ ?_⟩
    have hd := hDc1.hasDerivAt_off hy hyB
    rw [show rhoAntideriv ρ = fun _ ↦ unitMean (rhoAntideriv ρ) from funext (hiff.mp hzero)] at hd
    have h0 : ρ y - gamma0 ρ = 0 :=
      ((hasDerivAt_const y (unitMean (rhoAntideriv ρ))).unique hd).symm
    linarith
  exact mul_pos (div_pos (mul_pos (by positivity) hv) (gamma0_pos hρ))
    (lt_of_le_of_ne hvar_nn (Ne.symm hvar_ne))

private lemma unitMean_sigma_one_mul_S_eq_neg {B : Finset ℝ} {ρ P P' S S' : ℝ → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hρ : IsPiecewiseReg B ρ) (hP : IsCellP B (fun _ ↦ 1) P P')
    (hS : IsCellS B (fun _ ↦ 1) (fun y ↦ c * ρ y) P S S') :
    unitMean (fun y ↦ ρ y * S y) = -(c⁻¹) * unitMean (fun y ↦ S' y ^ 2) := by
  have hS0 := isCellS_iff.mp hS
  obtain ⟨hP0, _⟩ := P_eq_zero_of_sigma_const zero_lt_one hP
  have hflux : IsPiecewiseC1Periodic B S' (fun y ↦ c * (ρ y - gamma0 ρ)) := by
    have hfl := hS0.flux_c1
    rwa [show (fun y ↦ (1 : ℝ) * S' y + gamma0 (fun w ↦ c * ρ w) / sigma0 (fun _ ↦ 1) *
          ((1 : ℝ) * P y)) = S' by ext y; simp [hP0 y],
        show (fun y ↦ c * ρ y - gamma0 (fun w ↦ c * ρ w)) = fun y ↦ c * (ρ y - gamma0 ρ) by
          ext y; rw [← gamma0Adv_eq_gamma0, gamma0Adv_def]; ring] at hfl
  have hibp := unitMean_mul_deriv_eq_neg hS0.c1 hflux
  rw [show (fun y ↦ S' y * S' y) = fun y ↦ S' y ^ 2 by ext y; ring,
    show (fun y ↦ S y * (c * (ρ y - gamma0 ρ))) =
      fun y ↦ c * (ρ y * S y - gamma0 ρ * S y) by ext y; ring,
    unitMean_smul, unitMean_sub (hρ.mul hS0.c1.toIsPiecewiseReg).intervalIntegrable
      (hS0.c1.toIsPiecewiseReg.const_mul (gamma0 ρ)).intervalIntegrable,
    unitMean_smul, hS0.mean_zero, mul_zero, sub_zero] at hibp
  calc unitMean (fun y ↦ ρ y * S y) = c⁻¹ * (c * unitMean (fun y ↦ ρ y * S y)) := by field_simp
    _ = -(c⁻¹) * unitMean (fun y ↦ S' y ^ 2) := by rw [hibp]; ring

private lemma RAdv_eq_v_mul_S_of_sigma_one {B : Finset ℝ}
    {ρ P P' S S' RAdv RAdv' : ℝ → ℝ} {c v : ℝ}
    (hP : IsCellP B (fun _ ↦ 1) P P')
    (hS : IsCellS B (fun _ ↦ 1) (fun y ↦ c * ρ y) P S S')
    (hRAdv : IsCellRAdv B (fun _ ↦ 1) ρ P RAdv RAdv' c v) :
    ∀ y : ℝ, RAdv y = v * S y := by
  have hS0 := isCellS_iff.mp hS
  have hR0 := isCellRAdv_iff.mp hRAdv
  have hσ := isPositiveLaminate_const B zero_lt_one
  obtain ⟨hP0, _⟩ := P_eq_zero_of_sigma_const zero_lt_one hP
  have hvS : IsCellRAdv B (fun _ ↦ 1) ρ P (fun y ↦ v * S y) (fun y ↦ v * S' y) c v := by
    refine isCellRAdv_iff.mpr (isCellSol_iff.mpr ⟨hS0.c1.const_mul v,
      by rw [unitMean_smul, hS0.mean_zero, mul_zero], ?_⟩)
    have hfl := hS0.flux_c1.const_mul v
    rwa [show (fun y ↦ v * ((1 : ℝ) * S' y + gamma0 (fun w ↦ c * ρ w) / sigma0 (fun _ ↦ 1) *
          ((1 : ℝ) * P y))) = fun y ↦ (1 : ℝ) * (v * S' y) + v * c * gamma0 ρ * P y by
          ext y; simp [hP0 y],
        show (fun y ↦ v * (c * ρ y - gamma0 (fun w ↦ c * ρ w))) =
          fun y ↦ (ρ y - gamma0 ρ) * c * v by
          ext y; rw [← gamma0Adv_eq_gamma0, gamma0Adv_def]; ring] at hfl
  exact (hR0.unique hσ (isCellRAdv_iff.mp hvS)).1

/-- Exact reduction of `effOrder2AdvRhs` when $\sigma \equiv 1$ and $f = 0$:
$$\mathcal{E}_{\mathrm{adv}}(\mathcal{T}_0) =
\frac{1}{c\gamma_0\rho}\langle(S')^2\rangle\partial^3_{txx}\mathcal{T}_0 +
v^2\langle(S')^2\rangle\partial^2_{xx}\mathcal{T}_0 +
\frac{2 v}{c\gamma_0\rho}\langle(S')^2\rangle\partial^3_{xxx}\mathcal{T}_0.$$ -/
theorem effOrder2AdvRhs_sigma_one_f_zero {B : Finset ℝ}
    {ρ P P' RAdv RAdv' S S' A LAdv LAdv' M M' NAdv NAdv' BAdv' C' : ℝ → ℝ}
    {c v T0txx T0xx T0xxx : ℝ}
    (hc : c ≠ 0) (hρ : IsPositiveLaminate B ρ)
    (hP : IsCellP B (fun _ ↦ 1) P P') (hRAdv : IsCellRAdv B (fun _ ↦ 1) ρ P RAdv RAdv' c v)
    (hS : IsCellS B (fun _ ↦ 1) (fun y ↦ c * ρ y) P S S')
    (hLAdv : IsCellLAdv B (fun _ ↦ 1) ρ P S RAdv RAdv' LAdv LAdv' c v)
    (hM : IsCellM B (fun _ ↦ 1) (fun y ↦ c * ρ y) P S S' M M')
    (hNAdv : IsCellNAdv B (fun _ ↦ 1) ρ RAdv NAdv NAdv' c v) :
    effOrder2AdvRhs (fun _ ↦ 1) ρ RAdv S M' NAdv' LAdv' A C' BAdv' c v T0txx T0xx T0xxx 0 0 0 =
      (1 / (c * gamma0 ρ)) * unitMean (fun y ↦ S' y ^ 2) * T0txx +
        v ^ 2 * unitMean (fun y ↦ S' y ^ 2) * T0xx +
        (2 * v / (c * gamma0 ρ)) * unitMean (fun y ↦ S' y ^ 2) * T0xxx := by
  have hσ := isPositiveLaminate_const B zero_lt_one
  have hρreg := IsPositiveLaminate.reg hρ
  have hS0 := isCellS_iff.mp hS
  have hM0 := isCellM_iff.mp hM
  have hN0 := isCellNAdv_iff.mp hNAdv
  obtain ⟨hP0, _⟩ := P_eq_zero_of_sigma_const zero_lt_one hP
  have hR_eq := RAdv_eq_v_mul_S_of_sigma_one hP hS hRAdv
  have hmS : unitMean (fun y ↦ ρ y * S y) = -(c⁻¹) * unitMean (fun y ↦ S' y ^ 2) :=
    unitMean_sigma_one_mul_S_eq_neg hc hρreg hP hS
  have hmR : unitMean (fun y ↦ ρ y * RAdv y) = -v * c⁻¹ * unitMean (fun y ↦ S' y ^ 2) := by
    rw [show (fun y ↦ ρ y * RAdv y) = fun y ↦ v * (ρ y * S y) by
      ext y; rw [hR_eq y]; ring, unitMean_smul, hmS]; ring
  have hm1M' : unitMean (fun y ↦ (1 : ℝ) * S y) + unitMean (fun y ↦ (1 : ℝ) * M' y) = 0 := by
    rw [show (fun y ↦ (1 : ℝ) * S y) = S by ext y; ring,
      show (fun y ↦ (1 : ℝ) * M' y) = M' by ext y; ring,
      hS0.mean_zero, unitMean_deriv_eq_zero hM0.c1, add_zero]
  have hm1N' : unitMean (fun y ↦ (1 : ℝ) * NAdv' y) = 0 := by
    rw [show (fun y ↦ (1 : ℝ) * NAdv' y) = NAdv' by ext y; ring, unitMean_deriv_eq_zero hN0.c1]
  have hS'_sq : unitMean (fun y ↦ S' y ^ 2) =
      c ^ 2 * (unitMean (fun y ↦ rhoAntideriv ρ y ^ 2) - (unitMean (rhoAntideriv ρ)) ^ 2) := by
    have hDreg := (rhoAntideriv_c1 hρreg).toIsPiecewiseReg
    have hw := isPositiveLaminate_const B zero_lt_one
    have hvar := unitMean_weighted_sq_sub_sq_eq hDreg
      (IsPositiveLaminate.reg hw) (unitMean_const 1)
    simp only [mul_one] at hvar
    rw [show (fun y ↦ S' y ^ 2) =
        fun y ↦ c ^ 2 * (rhoAntideriv ρ y - unitMean (rhoAntideriv ρ)) ^ 2 by
      ext y
      rw [S'_adv_eq hσ hρreg hP hS y, sigma0_one, hP0 y]
      simp only [inv_one, mul_one, mul_zero, sub_zero]; ring, unitMean_smul, hvar]
  have hN_eq : nonRecipCoeffAdv (fun _ ↦ 1) ρ RAdv S LAdv' v =
      (2 * v / (c * gamma0 ρ)) * unitMean (fun y ↦ S' y ^ 2) := by
    rw [nonRecipCoeffAdv_sigma_one hρ hP hS hRAdv hLAdv, hS'_sq]
    have hg0 : gamma0 ρ ≠ 0 := gamma0_ne_zero hρ
    field_simp
  rw [effOrder2AdvRhs_def, sigma0_one, hN_eq, hmS, hmR, hm1N']
  have h1S : (unitMean fun y ↦ (1 : ℝ) * S y) = unitMean S := by simp
  have h1M : (unitMean fun y ↦ (1 : ℝ) * M' y) = unitMean M' := by simp
  have hmSM : unitMean S + unitMean M' = 0 := by rwa [← h1S, ← h1M]
  have hg0 : gamma0 ρ ≠ 0 := gamma0_ne_zero hρ
  field_simp [hc, hg0]
  linear_combination (c * gamma0 ρ * T0txx) * hmSM

/-- Second-order dispersive parameter $\beta_3 = (\rho^\star)^2 \langle (S')^2 \rangle$
(`\eqref{eq:beta3}`, L963). -/
noncomputable def beta3 (rhoStar : ℝ) (S' : ℝ → ℝ) : ℝ :=
  rhoStar ^ 2 * unitMean (fun y ↦ S' y ^ 2)

theorem beta3_def (rhoStar : ℝ) (S' : ℝ → ℝ) :
    beta3 rhoStar S' = rhoStar ^ 2 * unitMean (fun y ↦ S' y ^ 2) := by
  unfold beta3; rfl

/-- Explicit expression for $S'(y)$ and $\beta_3$ when $\sigma \equiv 1$:
$S'(y) = c(D(y) - \langle D \rangle)$ and
$\beta_3 = (\rho^\star c)^2 (\langle D^2 \rangle - \langle D \rangle^2)$. -/
theorem S'_sigma_one_eq {B : Finset ℝ} {ρ P P' S S' : ℝ → ℝ} {c : ℝ}
    (hρ : IsPiecewiseReg B ρ) (hP : IsCellP B (fun _ ↦ 1) P P')
    (hS : IsCellS B (fun _ ↦ 1) (fun y ↦ c * ρ y) P S S') (y : ℝ) :
    S' y = c * (rhoAntideriv ρ y - unitMean (rhoAntideriv ρ)) := by
  have hσ := isPositiveLaminate_const B zero_lt_one
  obtain ⟨hP0, _⟩ := P_eq_zero_of_sigma_const zero_lt_one hP
  rw [S'_adv_eq hσ hρ hP hS y, sigma0_one, hP0 y]
  simp only [inv_one, mul_one, mul_zero, sub_zero]; ring

theorem beta3_sigma_one_eq {B : Finset ℝ} {ρ P P' S S' : ℝ → ℝ} {c rhoStar : ℝ}
    (hρ : IsPiecewiseReg B ρ) (hP : IsCellP B (fun _ ↦ 1) P P')
    (hS : IsCellS B (fun _ ↦ 1) (fun y ↦ c * ρ y) P S S') :
    beta3 rhoStar S' = (rhoStar * c) ^ 2 *
      (unitMean (fun y ↦ rhoAntideriv ρ y ^ 2) - (unitMean (rhoAntideriv ρ)) ^ 2) := by
  have hDreg := (rhoAntideriv_c1 hρ).toIsPiecewiseReg
  have hw := isPositiveLaminate_const B zero_lt_one
  have hvar := unitMean_weighted_sq_sub_sq_eq hDreg (IsPositiveLaminate.reg hw) (unitMean_const 1)
  simp only [mul_one] at hvar
  rw [beta3_def, show (fun y ↦ S' y ^ 2) =
      fun y ↦ c ^ 2 * (rhoAntideriv ρ y - unitMean (rhoAntideriv ρ)) ^ 2 by
      ext y; rw [S'_sigma_one_eq hρ hP hS y]; ring, unitMean_smul, hvar]; ring

/-- Dimensionless second-order effective PDE operator for Model 2 at $\sigma \equiv 1, f = 0$:
$c\gamma_0\rho\,\partial_t\mathcal{T} -
(1 + \eta^2 v^2 \langle (S')^2 \rangle)\partial^2_{xx}\mathcal{T}
- \eta^2 \frac{2 v}{c\gamma_0\rho}\langle (S')^2 \rangle \partial^3_{xxx}\mathcal{T}
- \eta^2 \frac{1}{c\gamma_0\rho}\langle (S')^2 \rangle \partial^3_{txx}\mathcal{T}$. -/
noncomputable def advSecondOrderOpDimless (eta c v : ℝ) (ρ S' : ℝ → ℝ)
    (T : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  c * gamma0 ρ * deriv (fun t' ↦ T x t') t -
    (1 + eta ^ 2 * v ^ 2 * unitMean (fun y ↦ S' y ^ 2)) *
      deriv (deriv (fun x' ↦ T x' t)) x -
    eta ^ 2 * (2 * v / (c * gamma0 ρ)) * unitMean (fun y ↦ S' y ^ 2) *
      deriv (deriv (deriv (fun x' ↦ T x' t))) x -
    eta ^ 2 * (1 / (c * gamma0 ρ)) * unitMean (fun y ↦ S' y ^ 2) *
      deriv (fun t' ↦ deriv (deriv (fun x' ↦ T x' t')) x) t

theorem advSecondOrderOpDimless_def (eta c v : ℝ) (ρ S' : ℝ → ℝ)
    (T : ℝ → ℝ → ℝ) (x t : ℝ) :
    advSecondOrderOpDimless eta c v ρ S' T x t =
      c * gamma0 ρ * deriv (fun t' ↦ T x t') t -
        (1 + eta ^ 2 * v ^ 2 * unitMean (fun y ↦ S' y ^ 2)) *
          deriv (deriv (fun x' ↦ T x' t)) x -
        eta ^ 2 * (2 * v / (c * gamma0 ρ)) * unitMean (fun y ↦ S' y ^ 2) *
          deriv (deriv (deriv (fun x' ↦ T x' t))) x -
        eta ^ 2 * (1 / (c * gamma0 ρ)) * unitMean (fun y ↦ S' y ^ 2) *
          deriv (fun t' ↦ deriv (deriv (fun x' ↦ T x' t')) x) t := by
  unfold advSecondOrderOpDimless; rfl

/-- Dimensionalized second-order effective PDE operator for Model 2 at constant $\bar{\sigma}$
and $F = 0$ (`\eqref{eq:final_eff_eq_adv}`, L958):
$\bar{c}\bar{\rho}_0\,\partial_\tau\Theta - (\bar{\sigma} +
h^2 v_m^2 \frac{\bar{c}^2}{\bar{\sigma}}\beta_3)\partial^2_{XX}\Theta -
2 h^2 v_m \frac{\bar{c}}{\bar{\rho}_0}\beta_3 \partial^3_{XXX}\Theta -
h^2 \frac{\bar{c}}{\bar{\rho}_0}\beta_3 \partial^3_{\tau XX}\Theta$. -/
noncomputable def advSecondOrderOpDim (cBar sigmaBar rho0Bar h vm b3 : ℝ)
    (Theta : ℝ → ℝ → ℝ) (X tau : ℝ) : ℝ :=
  cBar * rho0Bar * deriv (fun tau' ↦ Theta X tau') tau -
    (sigmaBar + h ^ 2 * vm ^ 2 * (cBar ^ 2 / sigmaBar) * b3) *
      deriv (deriv (fun X' ↦ Theta X' tau)) X -
    2 * h ^ 2 * vm * (cBar / rho0Bar) * b3 * deriv (deriv (deriv (fun X' ↦ Theta X' tau))) X -
    h ^ 2 * (cBar / rho0Bar) * b3 *
      deriv (fun tau' ↦ deriv (deriv (fun X' ↦ Theta X' tau')) X) tau

theorem advSecondOrderOpDim_def (cBar sigmaBar rho0Bar h vm b3 : ℝ)
    (Theta : ℝ → ℝ → ℝ) (X tau : ℝ) :
    advSecondOrderOpDim cBar sigmaBar rho0Bar h vm b3 Theta X tau =
      cBar * rho0Bar * deriv (fun tau' ↦ Theta X tau') tau -
        (sigmaBar + h ^ 2 * vm ^ 2 * (cBar ^ 2 / sigmaBar) * b3) *
          deriv (deriv (fun X' ↦ Theta X' tau)) X -
        2 * h ^ 2 * vm * (cBar / rho0Bar) * b3 * deriv (deriv (deriv (fun X' ↦ Theta X' tau))) X -
        h ^ 2 * (cBar / rho0Bar) * b3 *
          deriv (fun tau' ↦ deriv (deriv (fun X' ↦ Theta X' tau')) X) tau := by
  unfold advSecondOrderOpDim; rfl

/-- Classical $C^3$ solution predicate for the dimensionless Model 2 second-order effective PDE
when $\sigma \equiv 1, f = 0$. -/
def IsAdvSecondOrderSolDimless (eta c v : ℝ) (ρ S' : ℝ → ℝ) (T : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 (Function.uncurry T) ∧
    ∀ x t : ℝ, advSecondOrderOpDimless eta c v ρ S' T x t = 0

theorem isAdvSecondOrderSolDimless_def (eta c v : ℝ) (ρ S' : ℝ → ℝ) (T : ℝ → ℝ → ℝ) :
    IsAdvSecondOrderSolDimless eta c v ρ S' T =
      (ContDiff ℝ 3 (Function.uncurry T) ∧
        ∀ x t : ℝ, advSecondOrderOpDimless eta c v ρ S' T x t = 0) := by
  unfold IsAdvSecondOrderSolDimless; rfl

/-- Classical $C^3$ solution predicate for the dimensionalized Model 2 second-order effective PDE
`\eqref{eq:final_eff_eq_adv}` (L958). -/
def IsAdvSecondOrderSolDim (cBar sigmaBar rho0Bar h vm b3 : ℝ) (Theta : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 (Function.uncurry Theta) ∧
    ∀ X tau : ℝ, advSecondOrderOpDim cBar sigmaBar rho0Bar h vm b3 Theta X tau = 0

theorem isAdvSecondOrderSolDim_def (cBar sigmaBar rho0Bar h vm b3 : ℝ) (Theta : ℝ → ℝ → ℝ) :
    IsAdvSecondOrderSolDim cBar sigmaBar rho0Bar h vm b3 Theta =
      (ContDiff ℝ 3 (Function.uncurry Theta) ∧
        ∀ X tau : ℝ, advSecondOrderOpDim cBar sigmaBar rho0Bar h vm b3 Theta X tau = 0) := by
  unfold IsAdvSecondOrderSolDim; rfl

private lemma adv_deriv_const_mul_comp_mul (c k : ℝ) (g : ℝ → ℝ) (z : ℝ) :
    deriv (fun s ↦ c * g (k * s)) z = c * (k * deriv g (k * z)) := by
  rw [deriv_const_mul_field c, deriv_comp_mul_left k g z, smul_eq_mul]

/-- Pointwise operator scaling identity between `\eqref{eq:final_eff_eq_adv}` and the
dimensionless Model 2 second-order operator under $\gamma^\star = \bar{c}\rho^\star$ ($c = 1$)
with independent $\rho^\star > 0$ and $\bar{\rho}_0 = \langle\bar{\rho}\rangle_h$. -/
theorem advSecondOrderOpDim_dimField_eq (p : DiffusionScaling) (rhoBar S' : ℝ → ℝ)
    {cBar rhoStar vm : ℝ} (hcBar : cBar ≠ 0) (hrhoStar : rhoStar ≠ 0)
    (hγStar : p.gammaStar = cBar * rhoStar) (T : ℝ → ℝ → ℝ) (X tau : ℝ) :
    let ρ := fun y ↦ rhoBar (p.h * y) / rhoStar
    advSecondOrderOpDim cBar p.sigmaStar (cellMean p.h rhoBar) p.h vm (beta3 rhoStar S')
        (p.dimField T) X tau =
      p.sigmaStar * p.thetaStar * p.kappaStar ^ 2 *
        advSecondOrderOpDimless p.eta 1 (p.vDimless vm) ρ S' T (p.xCoord X) (p.tCoord tau) := by
  intro ρ
  have hd_tau : deriv (fun tau' ↦ p.dimField T X tau') tau =
      p.thetaStar * ((p.kappaStar ^ 2 * p.alphaStar) *
        deriv (fun t' ↦ T (p.xCoord X) t') (p.tCoord tau)) := by
    rw [show (fun tau' ↦ p.dimField T X tau') = fun tau' ↦
      p.thetaStar * (fun t' ↦ T (p.xCoord X) t') (p.kappaStar ^ 2 * p.alphaStar * tau') by
      ext tau'; rw [p.dimField_def, p.tCoord_def], p.tCoord_def]
    exact adv_deriv_const_mul_comp_mul p.thetaStar (p.kappaStar ^ 2 * p.alphaStar)
      (fun t' ↦ T (p.xCoord X) t') tau
  have h1_all : ∀ s X' : ℝ, deriv (fun X'' ↦ p.dimField T X'' s) X' =
      (p.thetaStar * p.kappaStar) * deriv (fun x'' ↦ T x'' (p.tCoord s)) (p.kappaStar * X') := by
    intro s X'
    rw [show (fun X'' ↦ p.dimField T X'' s) =
      fun X'' ↦ p.thetaStar * (fun x'' ↦ T x'' (p.tCoord s)) (p.kappaStar * X'') by
      ext X''; rw [p.dimField_def, p.xCoord_def],
      adv_deriv_const_mul_comp_mul p.thetaStar p.kappaStar (fun x'' ↦ T x'' (p.tCoord s)) X']
    ring
  have h2_all : ∀ s X' : ℝ, deriv (deriv (fun X'' ↦ p.dimField T X'' s)) X' =
      (p.thetaStar * p.kappaStar ^ 2) *
        deriv (deriv (fun x'' ↦ T x'' (p.tCoord s))) (p.kappaStar * X') := by
    intro s X'
    rw [funext (h1_all s), adv_deriv_const_mul_comp_mul (p.thetaStar * p.kappaStar) p.kappaStar
      (deriv (fun x''' ↦ T x''' (p.tCoord s))) X']
    ring
  have hxxx : deriv (deriv (deriv (fun X' ↦ p.dimField T X' tau))) X =
      p.thetaStar * p.kappaStar ^ 3 *
        deriv (deriv (deriv (fun x' ↦ T x' (p.tCoord tau)))) (p.xCoord X) := by
    rw [funext (h2_all tau), p.xCoord_def, adv_deriv_const_mul_comp_mul
      (p.thetaStar * p.kappaStar ^ 2) p.kappaStar
      (deriv (deriv (fun x'' ↦ T x'' (p.tCoord tau)))) X]
    ring
  have htxx : deriv (fun tau' ↦ deriv (deriv (fun X' ↦ p.dimField T X' tau')) X) tau =
      (p.thetaStar * p.kappaStar ^ 2) * ((p.kappaStar ^ 2 * p.alphaStar) *
        deriv (fun t' ↦ deriv (deriv (fun x' ↦ T x' t')) (p.xCoord X)) (p.tCoord tau)) := by
    rw [show (fun tau' ↦ deriv (deriv (fun X' ↦ p.dimField T X' tau')) X) = fun s ↦
      (p.thetaStar * p.kappaStar ^ 2) *
        (fun t' ↦ deriv (deriv (fun x' ↦ T x' t')) (p.xCoord X))
          (p.kappaStar ^ 2 * p.alphaStar * s) from
      funext fun s ↦ by simpa [p.xCoord_def, p.tCoord_def] using h2_all s X, p.tCoord_def]
    exact adv_deriv_const_mul_comp_mul (p.thetaStar * p.kappaStar ^ 2)
      (p.kappaStar ^ 2 * p.alphaStar) (fun t' ↦ deriv (deriv (fun x' ↦ T x' t')) (p.xCoord X)) tau
  have hg0 : gamma0 ρ = cellMean p.h rhoBar / rhoStar := by
    rw [gamma0_def, cellMean_eq_unitMean_comp_mul p.hh]
    rw [show ρ = fun y ↦ rhoStar⁻¹ * rhoBar (p.h * y) by ext y; dsimp only [ρ]; ring,
      unitMean_smul]
    ring
  rw [advSecondOrderOpDim_def, advSecondOrderOpDimless_def, hd_tau, h2_all tau X,
    ← p.xCoord_def, hxxx, htxx, beta3_def, hg0, p.eta_def, p.vDimless_def, p.vStar_def,
    p.alphaStar_def, hγStar]
  have hs : p.sigmaStar ≠ 0 := p.hσ.ne'
  have hk : p.kappaStar ≠ 0 := p.hk.ne'
  by_cases hm : cellMean p.h rhoBar = 0
  · rw [hm]
    field_simp
  · field_simp

/-- Scaling equivalence between classical $C^3$ solutions of `\eqref{eq:final_eff_eq_adv}` (L958)
and the dimensionless Model 2 second-order PDE for $\sigma \equiv 1, f = 0$. -/
theorem isAdvSecondOrderSolDim_iff_dimless (p : DiffusionScaling) (rhoBar S' : ℝ → ℝ)
    {cBar rhoStar vm : ℝ} (hcBar : cBar ≠ 0) (hrhoStar : rhoStar ≠ 0)
    (hγStar : p.gammaStar = cBar * rhoStar) (T : ℝ → ℝ → ℝ) :
    let ρ := fun y ↦ rhoBar (p.h * y) / rhoStar
    IsAdvSecondOrderSolDim cBar p.sigmaStar (cellMean p.h rhoBar) p.h vm (beta3 rhoStar S')
        (p.dimField T) ↔
      IsAdvSecondOrderSolDimless p.eta 1 (p.vDimless vm) ρ S' T := by
  intro ρ
  rw [isAdvSecondOrderSolDim_def, isAdvSecondOrderSolDimless_def]
  have hΘ : p.thetaStar ≠ 0 := p.hΘ.ne'
  have hk : p.kappaStar ≠ 0 := p.hk.ne'
  have hs : p.sigmaStar ≠ 0 := p.hσ.ne'
  have htc : p.kappaStar ^ 2 * p.alphaStar ≠ 0 := (mul_pos (sq_pos_of_pos p.hk) p.alphaStar_pos).ne'
  have hlin : ∀ a b : ℝ, ContDiff ℝ 3 (fun q : ℝ × ℝ ↦ (a * q.1, b * q.2)) := fun a b ↦
    (contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
  have hcd :
      ContDiff ℝ 3 (Function.uncurry (p.dimField T)) ↔ ContDiff ℝ 3 (Function.uncurry T) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hcomp := contDiff_const (c := p.thetaStar⁻¹).mul
        (h.comp (hlin p.kappaStar⁻¹ (p.kappaStar ^ 2 * p.alphaStar)⁻¹))
      rwa [show (fun x : ℝ × ℝ ↦ p.thetaStar⁻¹ * (Function.uncurry (p.dimField T) ∘
        fun q : ℝ × ℝ ↦ (p.kappaStar⁻¹ * q.1, (p.kappaStar ^ 2 * p.alphaStar)⁻¹ * q.2)) x) =
        Function.uncurry T by
        ext ⟨x, t⟩
        simp only [Function.comp_apply, Function.uncurry, DiffusionScaling.dimField_def,
          DiffusionScaling.xCoord_def, DiffusionScaling.tCoord_def]
        rw [inv_mul_cancel_left₀ hΘ, mul_inv_cancel_left₀ hk, mul_inv_cancel_left₀ htc]] at hcomp
    · have hcomp := contDiff_const (c := p.thetaStar).mul
        (h.comp (hlin p.kappaStar (p.kappaStar ^ 2 * p.alphaStar)))
      rwa [show (fun x : ℝ × ℝ ↦ p.thetaStar * (Function.uncurry T ∘
        fun q : ℝ × ℝ ↦ (p.kappaStar * q.1, (p.kappaStar ^ 2 * p.alphaStar * q.2))) x) =
        Function.uncurry (p.dimField T) by
        ext ⟨X, tau⟩
        simp [Function.uncurry, DiffusionScaling.dimField_def, DiffusionScaling.xCoord_def,
          DiffusionScaling.tCoord_def]] at hcomp
  have hS : p.sigmaStar * p.thetaStar * p.kappaStar ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hs hΘ) (pow_ne_zero 2 hk)
  refine and_congr hcd ⟨fun h x t ↦ ?_, fun h X tau ↦ ?_⟩
  · have h1 := h (p.kappaStar⁻¹ * x) ((p.kappaStar ^ 2 * p.alphaStar)⁻¹ * t)
    rw [advSecondOrderOpDim_dimField_eq p rhoBar S' hcBar hrhoStar hγStar, p.xCoord_def,
      p.tCoord_def, mul_inv_cancel_left₀ hk, mul_inv_cancel_left₀ htc] at h1
    exact (mul_eq_zero.mp h1).resolve_left hS
  · rw [advSecondOrderOpDim_dimField_eq p rhoBar S' hcBar hrhoStar hγStar,
      h (p.xCoord X) (p.tCoord tau), mul_zero]

/-- Harmonic dispersion relation upon substituting
$\Theta^{(2)} = \exp(\mathrm{i}(\Omega\tau - \kappa X))$ into `\eqref{eq:final_eff_eq_adv}`
(L972). -/
def dispersionAdvSigmaOne (cBar gamma0Bar sigmaBar rho0Bar vm h beta3Val : ℝ)
    (Omega : ℂ) (kappa : ℝ) : Prop :=
  Complex.I * (gamma0Bar : ℂ) * Omega +
    ((sigmaBar + h ^ 2 * vm ^ 2 * (cBar ^ 2 / sigmaBar) * beta3Val : ℝ) : ℂ) *
      (kappa : ℂ) ^ 2 -
      ((2 * h ^ 2 * vm * (cBar / rho0Bar) * beta3Val : ℝ) : ℂ) * Complex.I * (kappa : ℂ) ^ 3 +
        ((h ^ 2 * (cBar / rho0Bar) * beta3Val : ℝ) : ℂ) * Complex.I * Omega * (kappa : ℂ) ^ 2 = 0

@[simp]
theorem dispersionAdvSigmaOne_iff {cBar gamma0Bar sigmaBar rho0Bar vm h beta3Val : ℝ}
    {Omega : ℂ} {kappa : ℝ} :
    dispersionAdvSigmaOne cBar gamma0Bar sigmaBar rho0Bar vm h beta3Val Omega kappa ↔
      Complex.I * (gamma0Bar : ℂ) * Omega +
        ((sigmaBar + h ^ 2 * vm ^ 2 * (cBar ^ 2 / sigmaBar) * beta3Val : ℝ) : ℂ) *
          (kappa : ℂ) ^ 2 -
        ((2 * h ^ 2 * vm * (cBar / rho0Bar) * beta3Val : ℝ) : ℂ) * Complex.I * (kappa : ℂ) ^ 3 +
        ((h ^ 2 * (cBar / rho0Bar) * beta3Val : ℝ) : ℂ) * Complex.I * Omega *
          (kappa : ℂ) ^ 2 = 0 := by
  unfold dispersionAdvSigmaOne; exact Iff.rfl

/-- Exact real and imaginary parts of $\Omega(\kappa)$ solving `dispersionAdvSigmaOne` (L972). -/
theorem dispersionAdvSigmaOne_re_im {cBar gamma0Bar sigmaBar rho0Bar vm h beta3Val : ℝ}
    {Omega : ℂ} {kappa : ℝ}
    (hdenom : gamma0Bar + h ^ 2 * (cBar / rho0Bar) * beta3Val * kappa ^ 2 ≠ 0) :
    dispersionAdvSigmaOne cBar gamma0Bar sigmaBar rho0Bar vm h beta3Val Omega kappa ↔
      Omega.re = 2 * h ^ 2 * vm * (cBar / rho0Bar) * beta3Val * kappa ^ 3 /
        (gamma0Bar + h ^ 2 * (cBar / rho0Bar) * beta3Val * kappa ^ 2) ∧
      Omega.im = (sigmaBar + h ^ 2 * vm ^ 2 * (cBar ^ 2 / sigmaBar) * beta3Val) * kappa ^ 2 /
        (gamma0Bar + h ^ 2 * (cBar / rho0Bar) * beta3Val * kappa ^ 2) := by
  unfold dispersionAdvSigmaOne
  set D0 : ℝ := gamma0Bar + h ^ 2 * (cBar / rho0Bar) * beta3Val * kappa ^ 2
  set A0 : ℝ := (sigmaBar + h ^ 2 * vm ^ 2 * (cBar ^ 2 / sigmaBar) * beta3Val) * kappa ^ 2
  set B0 : ℝ := 2 * h ^ 2 * vm * (cBar / rho0Bar) * beta3Val * kappa ^ 3
  rw [Complex.ext_iff]
  have hre : (Complex.I * (gamma0Bar : ℂ) * Omega +
      ((sigmaBar + h ^ 2 * vm ^ 2 * (cBar ^ 2 / sigmaBar) * beta3Val : ℝ) : ℂ) *
        (kappa : ℂ) ^ 2 -
      ((2 * h ^ 2 * vm * (cBar / rho0Bar) * beta3Val : ℝ) : ℂ) * Complex.I * (kappa : ℂ) ^ 3 +
      ((h ^ 2 * (cBar / rho0Bar) * beta3Val : ℝ) : ℂ) * Complex.I * Omega * (kappa : ℂ) ^ 2).re =
      A0 - D0 * Omega.im := by
    simp only [pow_two, pow_three, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
    dsimp only [A0, D0]; ring
  have him : (Complex.I * (gamma0Bar : ℂ) * Omega +
      ((sigmaBar + h ^ 2 * vm ^ 2 * (cBar ^ 2 / sigmaBar) * beta3Val : ℝ) : ℂ) *
        (kappa : ℂ) ^ 2 -
      ((2 * h ^ 2 * vm * (cBar / rho0Bar) * beta3Val : ℝ) : ℂ) * Complex.I * (kappa : ℂ) ^ 3 +
      ((h ^ 2 * (cBar / rho0Bar) * beta3Val : ℝ) : ℂ) * Complex.I * Omega * (kappa : ℂ) ^ 2).im =
      D0 * Omega.re - B0 := by
    simp only [pow_two, pow_three, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.sub_im, Complex.mul_im]
    dsimp only [B0, D0]; ring
  rw [hre, him, Complex.zero_re, Complex.zero_im]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨by rw [h2]; field_simp; ring,
    by rw [h1]; field_simp; ring⟩⟩
  · calc Omega.re = (D0 * Omega.re) / D0 := by field_simp
      _ = B0 / D0 := by rw [sub_eq_zero.mp h2]
  · calc Omega.im = (D0 * Omega.im) / D0 := by field_simp
      _ = A0 / D0 := by rw [sub_eq_zero.mp h1]

end SingleParameterModel2

/-! ### 3. Bilayer Laminate Formulas and Bilayer Polynomial Theorem -/

section BilayerModel2

private lemma unitMean_bilayer_piecewise {B : Finset ℝ} {f fL fR : ℝ → ℝ} {phi : ℝ}
    (hphi0 : 0 < phi) (hphi1 : phi < 1) (hf : IsPiecewiseReg B f)
    (hL : ∀ y ∈ Ioc (0 : ℝ) phi, y ≠ phi → f y = fL y)
    (hR : ∀ y ∈ Ioc phi (1 : ℝ), y ≠ 1 → f y = fR y) :
    unitMean f = (∫ y in (0 : ℝ)..phi, fL y) + ∫ y in phi..(1 : ℝ), fR y := by
  have h1 : ∫ y in (0 : ℝ)..phi, f y = ∫ y in (0 : ℝ)..phi, fL y := by
    refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le hphi0.le]
    filter_upwards [(Set.countable_singleton phi).ae_notMem volume] with y hyphi hy
    exact hL y hy hyphi
  have h2 : ∫ y in phi..(1 : ℝ), f y = ∫ y in phi..(1 : ℝ), fR y := by
    refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le hphi1.le]
    filter_upwards [(Set.countable_singleton (1 : ℝ)).ae_notMem volume] with y hy1 hy
    exact hR y hy hy1
  rw [unitMean_def, ← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable_any 0 phi) (hf.intervalIntegrable_any phi 1), h1, h2]

private lemma integral_id_zero_phi (phi : ℝ) : ∫ y in (0 : ℝ)..phi, y = phi ^ 2 / 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ ↦ y ^ 2 / 2)
    (f' := fun y : ℝ ↦ y) (a := 0) (b := phi)
    (fun x _ ↦ by simpa using ((hasDerivAt_pow 2 x).div_const 2))
    (continuous_id.intervalIntegrable 0 phi)
  linarith [show (0 : ℝ) ^ 2 / 2 = 0 by norm_num]

private lemma integral_one_sub_phi_one (phi : ℝ) :
    ∫ y in phi..(1 : ℝ), (1 - y) = (1 - phi) ^ 2 / 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ ↦ -(1 - y) ^ 2 / 2)
    (f' := fun y : ℝ ↦ 1 - y) (a := phi) (b := 1)
    (fun x _ ↦ (((hasDerivAt_pow 2 (1 - x)).comp x
      ((hasDerivAt_id x).const_sub 1)).neg.div_const 2).congr_deriv (by ring))
    ((by fun_prop : Continuous fun y : ℝ ↦ 1 - y).intervalIntegrable phi 1)
  linarith [show -(1 - (1 : ℝ)) ^ 2 / 2 = 0 by norm_num]

private lemma integral_sq_zero_phi (phi : ℝ) : ∫ y in (0 : ℝ)..phi, y ^ 2 = phi ^ 3 / 3 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ ↦ y ^ 3 / 3)
    (f' := fun y : ℝ ↦ y ^ 2) (a := 0) (b := phi)
    (fun x _ ↦ by simpa using ((hasDerivAt_pow 3 x).div_const 3))
    ((continuous_id.pow 2).intervalIntegrable 0 phi)
  linarith [show (0 : ℝ) ^ 3 / 3 = 0 by norm_num]

private lemma integral_one_sub_sq_phi_one (phi : ℝ) :
    ∫ y in phi..(1 : ℝ), (1 - y) ^ 2 = (1 - phi) ^ 3 / 3 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ ↦ -(1 - y) ^ 3 / 3)
    (f' := fun y : ℝ ↦ (1 - y) ^ 2) (a := phi) (b := 1)
    (fun x _ ↦ (((hasDerivAt_pow 3 (1 - x)).comp x
      ((hasDerivAt_id x).const_sub 1)).neg.div_const 3).congr_deriv (by ring))
    ((by fun_prop : Continuous fun y : ℝ ↦ (1 - y) ^ 2).intervalIntegrable phi 1)
  linarith [show -(1 - (1 : ℝ)) ^ 3 / 3 = 0 by norm_num]

private lemma rhoAntideriv_bilayer_left {a b phi y : ℝ}
    (hphi0 : 0 < phi) (hphi1 : phi < 1) (hy0 : 0 ≤ y) (hyphi : y ≤ phi) :
    rhoAntideriv (bilayerStep a b phi) y = (a - b) * (1 - phi) * y := by
  have hg0 : gamma0 (bilayerStep a b phi) = phi * a + (1 - phi) * b := by
    rw [gamma0_def, unitMean_bilayerStep a b hphi0.le hphi1.le]
  have hae : ∀ᵐ z ∂volume, z ∈ uIoc 0 y →
      bilayerStep a b phi z - gamma0 (bilayerStep a b phi) = (a - b) * (1 - phi) := by
    rw [uIoc_of_le hy0]
    filter_upwards [(Set.countable_singleton phi).ae_notMem volume] with z hzphi hz
    rw [bilayerStep_of_mem_Ico_left hphi1.le ⟨hz.1.le, lt_of_le_of_ne (hz.2.trans hyphi) hzphi⟩,
      hg0]
    ring
  rw [rhoAntideriv_def, cellAntideriv_def, intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring

private lemma rhoAntideriv_bilayer_right {a b phi y : ℝ}
    (hphi0 : 0 < phi) (hphi1 : phi < 1) (hphiy : phi ≤ y) (hy1 : y ≤ 1) :
    rhoAntideriv (bilayerStep a b phi) y = (a - b) * phi * (1 - y) := by
  have hg0 : gamma0 (bilayerStep a b phi) = phi * a + (1 - phi) * b := by
    rw [gamma0_def, unitMean_bilayerStep a b hphi0.le hphi1.le]
  have hint := (bilayerStep_isPiecewiseReg a b phi).sub
    (isPiecewiseReg_const {phi} (gamma0 (bilayerStep a b phi)))
  have hphi_val : ∫ z in (0 : ℝ)..phi,
      (bilayerStep a b phi z - gamma0 (bilayerStep a b phi)) = (a - b) * (1 - phi) * phi := by
    have h0 := rhoAntideriv_bilayer_left hphi0 hphi1 hphi0.le le_rfl (a := a) (b := b)
    rwa [rhoAntideriv_def, cellAntideriv_def] at h0
  have hae : ∀ᵐ z ∂volume, z ∈ uIoc phi y →
      bilayerStep a b phi z - gamma0 (bilayerStep a b phi) = (b - a) * phi := by
    rw [uIoc_of_le hphiy]
    filter_upwards [(Set.countable_singleton (1 : ℝ)).ae_notMem volume] with z hz1 hz
    rw [bilayerStep_of_mem_Ico_right hphi0.le ⟨hz.1.le, lt_of_le_of_ne (hz.2.trans hy1) hz1⟩,
      hg0]
    ring
  rw [rhoAntideriv_def, cellAntideriv_def, ← intervalIntegral.integral_add_adjacent_intervals
      (hint.intervalIntegrable_any 0 phi) (hint.intervalIntegrable_any phi y),
    hphi_val, intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma unitMean_rhoAntideriv_bilayer (a b phi : ℝ) (hphi0 : 0 < phi) (hphi1 : phi < 1) :
    unitMean (rhoAntideriv (bilayerStep a b phi)) = (1 / 2) * (a - b) * phi * (1 - phi) := by
  have hDreg := (rhoAntideriv_c1 (bilayerStep_isPiecewiseReg a b phi)).toIsPiecewiseReg
  rw [unitMean_bilayer_piecewise hphi0 hphi1 hDreg
    (fun y hy _ ↦ rhoAntideriv_bilayer_left hphi0 hphi1 hy.1.le hy.2)
    (fun y hy _ ↦ rhoAntideriv_bilayer_right hphi0 hphi1 hy.1.le hy.2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id_zero_phi, integral_one_sub_phi_one]; ring

private lemma unitMean_rhoAntideriv_mul_bilayer (a b wA wB phi : ℝ)
    (hphi0 : 0 < phi) (hphi1 : phi < 1) :
    unitMean (fun y ↦ rhoAntideriv (bilayerStep a b phi) y * bilayerStep wA wB phi y) =
      (1 / 2) * (a - b) * phi * (1 - phi) * (phi * wA + (1 - phi) * wB) := by
  have hDreg := (rhoAntideriv_c1 (bilayerStep_isPiecewiseReg a b phi)).toIsPiecewiseReg
  rw [unitMean_bilayer_piecewise hphi0 hphi1 (hDreg.mul (bilayerStep_isPiecewiseReg wA wB phi))
    (fun y hy hyphi ↦ by rw [rhoAntideriv_bilayer_left hphi0 hphi1 hy.1.le hy.2,
      bilayerStep_of_mem_Ico_left hphi1.le ⟨hy.1.le, lt_of_le_of_ne hy.2 hyphi⟩])
    (fun y hy hy1 ↦ by rw [rhoAntideriv_bilayer_right hphi0 hphi1 hy.1.le hy.2,
      bilayerStep_of_mem_Ico_right hphi0.le ⟨hy.1.le, lt_of_le_of_ne hy.2 hy1⟩]),
    show (fun y ↦ (a - b) * (1 - phi) * y * wA) =
      fun y ↦ ((a - b) * (1 - phi) * wA) * y by ext y; ring,
    show (fun y ↦ (a - b) * phi * (1 - y) * wB) =
      fun y ↦ ((a - b) * phi * wB) * (1 - y) by ext y; ring,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id_zero_phi, integral_one_sub_phi_one]; ring

private lemma unitMean_rhoAntideriv_sq_mul_bilayer (a b wA wB phi : ℝ)
    (hphi0 : 0 < phi) (hphi1 : phi < 1) :
    unitMean (fun y ↦ rhoAntideriv (bilayerStep a b phi) y ^ 2 * bilayerStep wA wB phi y) =
      (1 / 3) * (a - b) ^ 2 * phi ^ 2 * (1 - phi) ^ 2 * (phi * wA + (1 - phi) * wB) := by
  have hDreg := (rhoAntideriv_c1 (bilayerStep_isPiecewiseReg a b phi)).toIsPiecewiseReg
  rw [unitMean_bilayer_piecewise hphi0 hphi1
    (hDreg.sq.mul (bilayerStep_isPiecewiseReg wA wB phi))
    (fun y hy hyphi ↦ by rw [rhoAntideriv_bilayer_left hphi0 hphi1 hy.1.le hy.2,
      bilayerStep_of_mem_Ico_left hphi1.le ⟨hy.1.le, lt_of_le_of_ne hy.2 hyphi⟩])
    (fun y hy hy1 ↦ by rw [rhoAntideriv_bilayer_right hphi0 hphi1 hy.1.le hy.2,
      bilayerStep_of_mem_Ico_right hphi0.le ⟨hy.1.le, lt_of_le_of_ne hy.2 hy1⟩]),
    show (fun y ↦ ((a - b) * (1 - phi) * y) ^ 2 * wA) =
      fun y ↦ ((a - b) ^ 2 * (1 - phi) ^ 2 * wA) * y ^ 2 by ext y; ring,
    show (fun y ↦ ((a - b) * phi * (1 - y)) ^ 2 * wB) =
      fun y ↦ ((a - b) ^ 2 * phi ^ 2 * wB) * (1 - y) ^ 2 by ext y; ring,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sq_zero_phi, integral_one_sub_sq_phi_one]; ring

private lemma unitMean_rhoAntideriv_bilayer_prod (a1 b1 a2 b2 phi : ℝ)
    (hphi0 : 0 < phi) (hphi1 : phi < 1) :
    unitMean (fun y ↦ rhoAntideriv (bilayerStep a1 b1 phi) y *
        rhoAntideriv (bilayerStep a2 b2 phi) y) =
      (1 / 3) * (a1 - b1) * (a2 - b2) * phi ^ 2 * (1 - phi) ^ 2 := by
  have hD1 := (rhoAntideriv_c1 (bilayerStep_isPiecewiseReg a1 b1 phi)).toIsPiecewiseReg
  have hD2 := (rhoAntideriv_c1 (bilayerStep_isPiecewiseReg a2 b2 phi)).toIsPiecewiseReg
  rw [unitMean_bilayer_piecewise hphi0 hphi1 (hD1.mul hD2)
    (fun y hy _ ↦ by rw [rhoAntideriv_bilayer_left hphi0 hphi1 hy.1.le hy.2,
      rhoAntideriv_bilayer_left hphi0 hphi1 hy.1.le hy.2])
    (fun y hy _ ↦ by rw [rhoAntideriv_bilayer_right hphi0 hphi1 hy.1.le hy.2,
      rhoAntideriv_bilayer_right hphi0 hphi1 hy.1.le hy.2]),
    show (fun y ↦ ((a1 - b1) * (1 - phi) * y) * ((a2 - b2) * (1 - phi) * y)) =
      fun y ↦ ((a1 - b1) * (a2 - b2) * (1 - phi) ^ 2) * y ^ 2 by ext y; ring,
    show (fun y ↦ ((a1 - b1) * phi * (1 - y)) * ((a2 - b2) * phi * (1 - y))) =
      fun y ↦ ((a1 - b1) * (a2 - b2) * phi ^ 2) * (1 - y) ^ 2 by ext y; ring,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sq_zero_phi, integral_one_sub_sq_phi_one]; ring

private lemma P_eq_sigma0_mul_rhoAntideriv_inv_sub_mean {B : Finset ℝ} {σ P P' : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ) (hP : IsCellP B σ P P') (y : ℝ) :
    P y = sigma0 σ * (rhoAntideriv (fun z ↦ (σ z)⁻¹) y -
      unitMean (rhoAntideriv (fun z ↦ (σ z)⁻¹))) := by
  have hinv := IsPositiveLaminate.inv_reg hσ
  have hrel : ∀ z : ℝ, sigma0 σ * rhoAntideriv (fun w ↦ (σ w)⁻¹) z =
      sigma0 σ * cellAntideriv (fun w ↦ (σ w)⁻¹) z - z := fun z ↦ by
    have hcancel : sigma0 σ * gamma0 (fun w ↦ (σ w)⁻¹) = 1 := by
      rw [sigma0_def, gamma0_def]
      exact inv_mul_cancel₀ (IsPositiveLaminate.inv_unitMean_pos hσ).ne'
    rw [rhoAntideriv_def, cellAntideriv_def, cellAntideriv_def,
      intervalIntegral.integral_sub (hinv.intervalIntegrable_any 0 z) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    linear_combination -z * hcancel
  have hmean : sigma0 σ * unitMean (rhoAntideriv (fun w ↦ (σ w)⁻¹)) =
      sigma0 σ * unitMean (cellAntideriv (fun w ↦ (σ w)⁻¹)) - 1 / 2 := by
    have hcont := (cellAntideriv_continuous hinv).const_mul (sigma0 σ)
    have hid : unitMean (fun z : ℝ ↦ z) = 1 / 2 := by rw [unitMean_def]; simp
    rw [← unitMean_smul, funext hrel,
      unitMean_sub (hcont.intervalIntegrable 0 1) (continuous_id'.intervalIntegrable 0 1),
      unitMean_smul, hid]
  rw [P_eq_explicit hσ hP y]; linear_combination -hrel y + hmean

/-- Bilayer formula for $\beta_3$ (`\eqref{eq:beta3_bilayer}`, L969) when $\sigma \equiv 1$,
$\bar\rho(y) = \text{bilayerStep }\bar\rho_A\,\bar\rho_B\,\varphi\,y$,
$\rho(y) = \bar\rho(y)/\rho^\star$, and $c = 1$:
$$\beta_3 = \frac{1}{12}(\bar\rho_A - \bar\rho_B)^2(-1 + \phi)^2\phi^2.$$ -/
theorem beta3_bilayer {P P' S S' : ℝ → ℝ} {rhoBarA rhoBarB rhoStar phi : ℝ}
    (hphi0 : 0 < phi) (hphi1 : phi < 1) (hrhoStar : rhoStar ≠ 0)
    (hP : IsCellP {phi} (fun _ ↦ 1) P P')
    (hS : IsCellS {phi} (fun _ ↦ 1)
      (fun y ↦ 1 * (bilayerStep rhoBarA rhoBarB phi y / rhoStar)) P S S') :
    beta3 rhoStar S' =
      (1 / 12) * (rhoBarA - rhoBarB) ^ 2 * (-1 + phi) ^ 2 * phi ^ 2 := by
  have hρ_eq : (fun y ↦ bilayerStep rhoBarA rhoBarB phi y / rhoStar) =
      bilayerStep (rhoBarA / rhoStar) (rhoBarB / rhoStar) phi := by
    ext y; simp only [bilayerStep_def]; split_ifs <;> rfl
  have hρ_reg := bilayerStep_isPiecewiseReg (rhoBarA / rhoStar) (rhoBarB / rhoStar) phi
  rw [show (fun y ↦ 1 * (bilayerStep rhoBarA rhoBarB phi y / rhoStar)) =
      fun y ↦ 1 * bilayerStep (rhoBarA / rhoStar) (rhoBarB / rhoStar) phi y by
    ext y; rw [congrFun hρ_eq y]] at hS
  rw [beta3_sigma_one_eq hρ_reg hP hS]
  have hm2 : unitMean (fun y ↦ rhoAntideriv (bilayerStep (rhoBarA / rhoStar)
      (rhoBarB / rhoStar) phi) y ^ 2) =
      (1 / 3) * (rhoBarA / rhoStar - rhoBarB / rhoStar) ^ 2 * phi ^ 2 * (1 - phi) ^ 2 := by
    have h := unitMean_rhoAntideriv_sq_mul_bilayer (rhoBarA / rhoStar) (rhoBarB / rhoStar) 1 1 phi
      hphi0 hphi1
    rw [show (fun y ↦ rhoAntideriv (bilayerStep (rhoBarA / rhoStar)
          (rhoBarB / rhoStar) phi) y ^ 2 * bilayerStep 1 1 phi y) =
        fun y ↦ rhoAntideriv (bilayerStep (rhoBarA / rhoStar)
          (rhoBarB / rhoStar) phi) y ^ 2 by
        ext y; simp only [bilayerStep_same, mul_one]] at h
    rw [h]; ring
  rw [hm2, unitMean_rhoAntideriv_bilayer (rhoBarA / rhoStar) (rhoBarB / rhoStar) phi hphi0 hphi1]
  field_simp; ring

/-- Bilayer closed-form identity for Model 2:
for a bilayer with phases $(\sigma_A, \rho_A)$, $(\sigma_B, \rho_B)$ and volume fraction
$\varphi \in (0, 1)$,
$$(\gamma_0\rho)\,\mathcal{N}_{\mathrm{adv}} = \frac{c v}{6}\varphi^2(1-\varphi)^2
\left[(\rho_A - \rho_B) - (\gamma_0\rho)\sigma_0(\sigma_A^{-1} - \sigma_B^{-1})\right]^2.$$ -/
theorem nonRecipCoeffAdv_bilayer_eq
    {P P' S S' RAdv RAdv' LAdv LAdv' : ℝ → ℝ}
    {sigmaA sigmaB rhoA rhoB phi c v : ℝ}
    (hphi0 : 0 < phi) (hphi1 : phi < 1)
    (hσA : 0 < sigmaA) (hσB : 0 < sigmaB)
    (hρA : 0 < rhoA) (hρB : 0 < rhoB)
    (hP : IsCellP {phi} (bilayerStep sigmaA sigmaB phi) P P')
    (hS : IsCellS {phi} (bilayerStep sigmaA sigmaB phi)
      (fun y ↦ c * bilayerStep rhoA rhoB phi y) P S S')
    (hRAdv : IsCellRAdv {phi} (bilayerStep sigmaA sigmaB phi)
      (bilayerStep rhoA rhoB phi) P RAdv RAdv' c v)
    (hLAdv : IsCellLAdv {phi} (bilayerStep sigmaA sigmaB phi)
      (bilayerStep rhoA rhoB phi) P S RAdv RAdv' LAdv LAdv' c v) :
    gamma0 (bilayerStep rhoA rhoB phi) *
        nonRecipCoeffAdv (bilayerStep sigmaA sigmaB phi)
          (bilayerStep rhoA rhoB phi) RAdv S LAdv' v =
      (c * v / 6) * phi ^ 2 * (1 - phi) ^ 2 *
        ((rhoA - rhoB) - gamma0 (bilayerStep rhoA rhoB phi) *
          sigma0 (bilayerStep sigmaA sigmaB phi) * (sigmaA⁻¹ - sigmaB⁻¹)) ^ 2 := by
  set σ := bilayerStep sigmaA sigmaB phi
  set ρ := bilayerStep rhoA rhoB phi
  have hσ := bilayerStep_isPositiveLaminate (phi := phi) hσA hσB
  have hρ := bilayerStep_isPositiveLaminate (phi := phi) hρA hρB
  have hinv_eq : (fun y ↦ (σ y)⁻¹) = bilayerStep sigmaA⁻¹ sigmaB⁻¹ phi :=
    funext (bilayerStep_inv sigmaA sigmaB phi)
  have hg0 : gamma0 ρ = phi * rhoA + (1 - phi) * rhoB := by
    rw [gamma0_def, unitMean_bilayerStep rhoA rhoB hphi0.le hphi1.le]
  have hs0_inv : (sigma0 σ)⁻¹ = phi * sigmaA⁻¹ + (1 - phi) * sigmaB⁻¹ := by
    rw [sigma0_def, inv_inv, hinv_eq, unitMean_bilayerStep sigmaA⁻¹ sigmaB⁻¹ hphi0.le hphi1.le]
  have hs0_ne : sigma0 σ ≠ 0 := sigma0_ne_zero hσ
  have hg0_ne : gamma0 ρ ≠ 0 := gamma0_ne_zero hρ
  have hD_inv : unitMean (fun y ↦ rhoAntideriv ρ y * (σ y)⁻¹) =
      (1 / 2) * (rhoA - rhoB) * phi * (1 - phi) * (sigma0 σ)⁻¹ := by
    rw [show (fun y ↦ rhoAntideriv ρ y * (σ y)⁻¹) =
      fun y ↦ rhoAntideriv (bilayerStep rhoA rhoB phi) y *
        bilayerStep sigmaA⁻¹ sigmaB⁻¹ phi y by
      ext y; exact congrArg (rhoAntideriv ρ y * ·) (bilayerStep_inv sigmaA sigmaB phi y),
      unitMean_rhoAntideriv_mul_bilayer rhoA rhoB sigmaA⁻¹ sigmaB⁻¹ phi hphi0 hphi1, hs0_inv]
  have hD2_inv : unitMean (fun y ↦ rhoAntideriv ρ y ^ 2 * (σ y)⁻¹) =
      (1 / 3) * (rhoA - rhoB) ^ 2 * phi ^ 2 * (1 - phi) ^ 2 * (sigma0 σ)⁻¹ := by
    rw [show (fun y ↦ rhoAntideriv ρ y ^ 2 * (σ y)⁻¹) =
      fun y ↦ rhoAntideriv (bilayerStep rhoA rhoB phi) y ^ 2 *
        bilayerStep sigmaA⁻¹ sigmaB⁻¹ phi y by
      ext y; exact congrArg (rhoAntideriv ρ y ^ 2 * ·) (bilayerStep_inv sigmaA sigmaB phi y),
      unitMean_rhoAntideriv_sq_mul_bilayer rhoA rhoB sigmaA⁻¹ sigmaB⁻¹ phi hphi0 hphi1, hs0_inv]
  set G := rhoAntideriv (bilayerStep sigmaA⁻¹ sigmaB⁻¹ phi)
  have hP_G : ∀ y : ℝ, P y = sigma0 σ * (G y - unitMean G) := fun y ↦ by
    rw [P_eq_sigma0_mul_rhoAntideriv_inv_sub_mean hσ hP y, hinv_eq]
  have hG_reg : IsPiecewiseReg {phi} G :=
    (rhoAntideriv_c1 (bilayerStep_isPiecewiseReg sigmaA⁻¹ sigmaB⁻¹ phi)).toIsPiecewiseReg
  have hρ_reg := IsPositiveLaminate.reg hρ
  have hmρG : unitMean (fun y ↦ ρ y * G y) =
      (1 / 2) * (sigmaA⁻¹ - sigmaB⁻¹) * phi * (1 - phi) * gamma0 ρ := by
    rw [show (fun y ↦ ρ y * G y) = fun y ↦ G y * ρ y by ext y; ring,
      unitMean_rhoAntideriv_mul_bilayer sigmaA⁻¹ sigmaB⁻¹ rhoA rhoB phi hphi0 hphi1, hg0]
  have hmρG2 : unitMean (fun y ↦ ρ y * G y ^ 2) =
      (1 / 3) * (sigmaA⁻¹ - sigmaB⁻¹) ^ 2 * phi ^ 2 * (1 - phi) ^ 2 * gamma0 ρ := by
    rw [show (fun y ↦ ρ y * G y ^ 2) = fun y ↦ G y ^ 2 * ρ y by ext y; ring,
      unitMean_rhoAntideriv_sq_mul_bilayer sigmaA⁻¹ sigmaB⁻¹ rhoA rhoB phi hphi0 hphi1, hg0]
  have hmρP2 : unitMean (fun y ↦ ρ y * P y ^ 2) =
      sigma0 σ ^ 2 * (unitMean (fun y ↦ ρ y * G y ^ 2) -
        2 * unitMean G * unitMean (fun y ↦ ρ y * G y) + unitMean G ^ 2 * gamma0 ρ) := by
    have hi1 := ((hρ_reg.mul hG_reg.sq).const_mul (sigma0 σ ^ 2)).intervalIntegrable
    have hi2 := ((hρ_reg.mul hG_reg).const_mul (2 * sigma0 σ ^ 2 * unitMean G)).intervalIntegrable
    rw [show (fun y ↦ ρ y * P y ^ 2) =
        fun y ↦ sigma0 σ ^ 2 * (ρ y * G y ^ 2) - (2 * sigma0 σ ^ 2 * unitMean G) * (ρ y * G y) +
          (sigma0 σ ^ 2 * unitMean G ^ 2) * ρ y by ext y; rw [hP_G y]; ring,
      unitMean_add (hi1.sub hi2) (hρ_reg.const_mul _).intervalIntegrable,
      unitMean_sub hi1 hi2, unitMean_smul, unitMean_smul, unitMean_smul, gamma0_def]; ring
  have hmPD : unitMean (fun y ↦ P y * rhoAntideriv ρ y) =
      sigma0 σ * (unitMean (fun y ↦ rhoAntideriv ρ y * G y) -
        unitMean G * unitMean (rhoAntideriv ρ)) := by
    have hDreg := (rhoAntideriv_c1 hρ_reg).toIsPiecewiseReg
    rw [show (fun y ↦ P y * rhoAntideriv ρ y) =
        fun y ↦ sigma0 σ * (rhoAntideriv ρ y * G y) -
          (sigma0 σ * unitMean G) * rhoAntideriv ρ y by ext y; rw [hP_G y]; ring,
      unitMean_sub ((hDreg.mul hG_reg).const_mul (sigma0 σ)).intervalIntegrable
        (hDreg.const_mul _).intervalIntegrable, unitMean_smul, unitMean_smul]; ring
  rw [nonRecipCoeffAdv_eq hσ hρ hP hS hRAdv hLAdv, hD2_inv, hD_inv, hmρP2, hmPD,
    unitMean_rhoAntideriv_bilayer_prod rhoA rhoB sigmaA⁻¹ sigmaB⁻¹ phi hphi0 hphi1,
    hmρG2, hmρG, unitMean_rhoAntideriv_bilayer sigmaA⁻¹ sigmaB⁻¹ phi hphi0 hphi1,
    unitMean_rhoAntideriv_bilayer rhoA rhoB phi hphi0 hphi1, hg0]
  have hg0_ne' : phi * rhoA + (1 - phi) * rhoB ≠ 0 := by rwa [← hg0]
  set s0 := sigma0 σ
  have hs0_one : s0 * s0⁻¹ = 1 := mul_inv_cancel₀ hs0_ne
  have hs0_sq_one : s0 ^ 2 * s0⁻¹ ^ 2 = 1 := by rw [← mul_pow, hs0_one, one_pow]
  have hclear : ∀ X Y : ℝ,
      (phi * rhoA + (1 - phi) * rhoB) *
        ((2 * c * s0 * v / (phi * rhoA + (1 - phi) * rhoB)) * X + Y) =
      (2 * c * s0 * v) * X + (phi * rhoA + (1 - phi) * rhoB) * Y := fun X Y ↦ by field_simp
  rw [add_sub_assoc, hclear]
  linear_combination
    (2 / 3) * c * v * (rhoA - rhoB) ^ 2 * phi ^ 2 * (1 - phi) ^ 2 * hs0_one -
    (1 / 2) * c * v * (rhoA - rhoB) ^ 2 * phi ^ 2 * (1 - phi) ^ 2 * hs0_sq_one

/-- Cleared-denominator degree-4 polynomial form of the bilayer non-reciprocity identity:
$$(\gamma_0\rho)(\varphi\sigma_A^{-1} + (1-\varphi)\sigma_B^{-1})^2 \mathcal{N}_{\mathrm{adv}} =
\frac{c v}{6}\varphi^2(1-\varphi)^2
\left[(\rho_A - \rho_B)(\varphi\sigma_A^{-1} + (1-\varphi)\sigma_B^{-1}) -
(\varphi\rho_A + (1-\varphi)\rho_B)(\sigma_A^{-1} - \sigma_B^{-1})\right]^2.$$ -/
theorem nonRecipCoeffAdv_bilayer_poly_eq
    {P P' S S' RAdv RAdv' LAdv LAdv' : ℝ → ℝ}
    {sigmaA sigmaB rhoA rhoB phi c v : ℝ}
    (hphi0 : 0 < phi) (hphi1 : phi < 1)
    (hσA : 0 < sigmaA) (hσB : 0 < sigmaB)
    (hρA : 0 < rhoA) (hρB : 0 < rhoB)
    (hP : IsCellP {phi} (bilayerStep sigmaA sigmaB phi) P P')
    (hS : IsCellS {phi} (bilayerStep sigmaA sigmaB phi)
      (fun y ↦ c * bilayerStep rhoA rhoB phi y) P S S')
    (hRAdv : IsCellRAdv {phi} (bilayerStep sigmaA sigmaB phi)
      (bilayerStep rhoA rhoB phi) P RAdv RAdv' c v)
    (hLAdv : IsCellLAdv {phi} (bilayerStep sigmaA sigmaB phi)
      (bilayerStep rhoA rhoB phi) P S RAdv RAdv' LAdv LAdv' c v) :
    gamma0 (bilayerStep rhoA rhoB phi) *
        (phi * sigmaA⁻¹ + (1 - phi) * sigmaB⁻¹) ^ 2 *
          nonRecipCoeffAdv (bilayerStep sigmaA sigmaB phi)
            (bilayerStep rhoA rhoB phi) RAdv S LAdv' v =
      (c * v / 6) * phi ^ 2 * (1 - phi) ^ 2 *
        ((rhoA - rhoB) * (phi * sigmaA⁻¹ + (1 - phi) * sigmaB⁻¹) -
          (phi * rhoA + (1 - phi) * rhoB) * (sigmaA⁻¹ - sigmaB⁻¹)) ^ 2 := by
  set σ := bilayerStep sigmaA sigmaB phi
  set ρ := bilayerStep rhoA rhoB phi
  have hσ := bilayerStep_isPositiveLaminate (phi := phi) hσA hσB
  have hs0_inv : (sigma0 σ)⁻¹ = phi * sigmaA⁻¹ + (1 - phi) * sigmaB⁻¹ := by
    rw [sigma0_def, inv_inv, show (fun y ↦ (σ y)⁻¹) = bilayerStep sigmaA⁻¹ sigmaB⁻¹ phi from
      funext (bilayerStep_inv sigmaA sigmaB phi),
      unitMean_bilayerStep sigmaA⁻¹ sigmaB⁻¹ hphi0.le hphi1.le]
  have hscale : (phi * sigmaA⁻¹ + (1 - phi) * sigmaB⁻¹) * sigma0 σ = 1 := by
    rw [← hs0_inv]; exact inv_mul_cancel₀ (sigma0_ne_zero hσ)
  have hmain := nonRecipCoeffAdv_bilayer_eq hphi0 hphi1 hσA hσB hρA hρB hP hS hRAdv hLAdv
  rw [show gamma0 ρ * (phi * sigmaA⁻¹ + (1 - phi) * sigmaB⁻¹) ^ 2 *
        nonRecipCoeffAdv σ ρ RAdv S LAdv' v =
      (phi * sigmaA⁻¹ + (1 - phi) * sigmaB⁻¹) ^ 2 *
        (gamma0 ρ * nonRecipCoeffAdv σ ρ RAdv S LAdv' v) by ring, hmain,
    show (phi * sigmaA⁻¹ + (1 - phi) * sigmaB⁻¹) ^ 2 *
        ((c * v / 6) * phi ^ 2 * (1 - phi) ^ 2 *
          ((rhoA - rhoB) - gamma0 ρ * sigma0 σ * (sigmaA⁻¹ - sigmaB⁻¹)) ^ 2) =
      (c * v / 6) * phi ^ 2 * (1 - phi) ^ 2 *
        ((rhoA - rhoB) * (phi * sigmaA⁻¹ + (1 - phi) * sigmaB⁻¹) -
          gamma0 ρ * ((phi * sigmaA⁻¹ + (1 - phi) * sigmaB⁻¹) * sigma0 σ) *
            (sigmaA⁻¹ - sigmaB⁻¹)) ^ 2 by ring,
    hscale, mul_one, gamma0_def, unitMean_bilayerStep rhoA rhoB hphi0.le hphi1.le]

/-- Exact vanishing characterization for a bilayer on $(0, 1)$ with $c v \neq 0$:
$\mathcal{N}_{\mathrm{adv}} = 0 \iff \rho_A \sigma_A = \rho_B \sigma_B$. -/
theorem nonRecipCoeffAdv_bilayer_eq_zero_iff
    {P P' S S' RAdv RAdv' LAdv LAdv' : ℝ → ℝ}
    {sigmaA sigmaB rhoA rhoB phi c v : ℝ}
    (hcv : c * v ≠ 0) (hphi0 : 0 < phi) (hphi1 : phi < 1)
    (hσA : 0 < sigmaA) (hσB : 0 < sigmaB) (hρA : 0 < rhoA) (hρB : 0 < rhoB)
    (hP : IsCellP {phi} (bilayerStep sigmaA sigmaB phi) P P')
    (hS : IsCellS {phi} (bilayerStep sigmaA sigmaB phi)
      (fun y ↦ c * bilayerStep rhoA rhoB phi y) P S S')
    (hR : IsCellRAdv {phi} (bilayerStep sigmaA sigmaB phi)
      (bilayerStep rhoA rhoB phi) P RAdv RAdv' c v)
    (hL : IsCellLAdv {phi} (bilayerStep sigmaA sigmaB phi)
      (bilayerStep rhoA rhoB phi) P S RAdv RAdv' LAdv LAdv' c v) :
    nonRecipCoeffAdv (bilayerStep sigmaA sigmaB phi)
        (bilayerStep rhoA rhoB phi) RAdv S LAdv' v = 0 ↔
      rhoA * sigmaA = rhoB * sigmaB := by
  have hpoly := nonRecipCoeffAdv_bilayer_poly_eq hphi0 hphi1 hσA hσB hρA hρB hP hS hR hL
  have hg0 : 0 < gamma0 (bilayerStep rhoA rhoB phi) :=
    gamma0_pos (bilayerStep_isPositiveLaminate hρA hρB)
  have hden : 0 < phi * sigmaA⁻¹ + (1 - phi) * sigmaB⁻¹ := by
    have := sub_pos.mpr hphi1; positivity
  have hpreL : gamma0 (bilayerStep rhoA rhoB phi) *
      (phi * sigmaA⁻¹ + (1 - phi) * sigmaB⁻¹) ^ 2 ≠ 0 :=
    mul_ne_zero hg0.ne' (pow_ne_zero 2 hden.ne')
  have hpreR : (c * v / 6) * phi ^ 2 * (1 - phi) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (div_ne_zero hcv (by norm_num)) (pow_ne_zero 2 hphi0.ne'))
      (pow_ne_zero 2 (sub_pos.mpr hphi1).ne')
  have hident : (rhoA - rhoB) * (phi * sigmaA⁻¹ + (1 - phi) * sigmaB⁻¹) -
      (phi * rhoA + (1 - phi) * rhoB) * (sigmaA⁻¹ - sigmaB⁻¹) =
      (rhoA * sigmaA - rhoB * sigmaB) * (sigmaA⁻¹ * sigmaB⁻¹) := by
    linear_combination -rhoA * sigmaB⁻¹ * mul_inv_cancel₀ hσA.ne' +
      rhoB * sigmaA⁻¹ * mul_inv_cancel₀ hσB.ne'
  rw [hident] at hpoly
  have hinv_prod : sigmaA⁻¹ * sigmaB⁻¹ ≠ 0 :=
    mul_ne_zero (inv_ne_zero hσA.ne') (inv_ne_zero hσB.ne')
  refine ⟨fun hzero ↦ ?_, fun heq ↦ ?_⟩
  · rw [hzero, mul_zero] at hpoly
    have hsq := (mul_eq_zero.mp hpoly.symm).resolve_left hpreR
    exact sub_eq_zero.mp ((mul_eq_zero.mp (sq_eq_zero_iff.mp hsq)).resolve_right hinv_prod)
  · have h0 : c * v / 6 * phi ^ 2 * (1 - phi) ^ 2 * (0 * (sigmaA⁻¹ * sigmaB⁻¹)) ^ 2 = 0 := by ring
    rw [sub_eq_zero.mpr heq, h0] at hpoly
    exact (mul_eq_zero.mp hpoly).resolve_left hpreL

/-- Non-vanishing theorem for a bilayer: when $c v \neq 0$ and
$\rho_A \sigma_A \neq \rho_B \sigma_B$, $\mathcal{N}_{\mathrm{adv}}$ is non-zero everywhere on
$(0, 1)$ (zero roots on $(0, 1)$). -/
theorem nonRecipCoeffAdv_bilayer_ne_zero
    {P P' S S' RAdv RAdv' LAdv LAdv' : ℝ → ℝ}
    {sigmaA sigmaB rhoA rhoB phi c v : ℝ}
    (hcv : c * v ≠ 0) (hphi0 : 0 < phi) (hphi1 : phi < 1)
    (hσA : 0 < sigmaA) (hσB : 0 < sigmaB) (hρA : 0 < rhoA) (hρB : 0 < rhoB)
    (hmismatch : rhoA * sigmaA ≠ rhoB * sigmaB)
    (hP : IsCellP {phi} (bilayerStep sigmaA sigmaB phi) P P')
    (hS : IsCellS {phi} (bilayerStep sigmaA sigmaB phi)
      (fun y ↦ c * bilayerStep rhoA rhoB phi y) P S S')
    (hR : IsCellRAdv {phi} (bilayerStep sigmaA sigmaB phi)
      (bilayerStep rhoA rhoB phi) P RAdv RAdv' c v)
    (hL : IsCellLAdv {phi} (bilayerStep sigmaA sigmaB phi)
      (bilayerStep rhoA rhoB phi) P S RAdv RAdv' LAdv LAdv' c v) :
    nonRecipCoeffAdv (bilayerStep sigmaA sigmaB phi)
      (bilayerStep rhoA rhoB phi) RAdv S LAdv' v ≠ 0 :=
  mt (nonRecipCoeffAdv_bilayer_eq_zero_iff hcv hphi0 hphi1 hσA hσB hρA hρB hP hS hR hL).mp
    hmismatch

end BilayerModel2

end Papers.arxiv_2407_08456
