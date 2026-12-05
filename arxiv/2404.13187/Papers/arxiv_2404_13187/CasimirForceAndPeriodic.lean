module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byron Droguett, Claudio Bórquez, "Casimir
   effect of a rough membrane in an Aether-like Lorentz-violating scenario", arXiv:2404.13187
   (v1), https://arxiv.org/abs/2404.13187v1, DOI: https://doi.org/10.1142/S0217751X24500982.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13187.ZeroTempCasimir

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Casimir Force Density, Periodic Roughness, and Perturbative Expansions

Formalization of Section 3, Eqs. (3.10)--(3.14) and Figure 1 parameters of Droguett and Bórquez,
*"Casimir effect of a rough membrane in an Aether-like Lorentz-violating scenario"*.

We formalize:
1. The parallel and perpendicular Casimir force densities `F_C = -∂_a E_C` (Eqs. (3.10)--(3.11),
   both the paper's `(1 - σ₂)^2` versions and the operator-consistent `(1 - σ₂)` versions), with
   exact `HasDerivAt` theorems connecting to `ZeroTempCasimir.casimirEnergyDensity*`.
2. The periodic cosine roughness profile `periodicRoughness ε L θ x = ε cos(2π x / L + θ)`
   (Eq. (3.12)), dimensionless moments `∫_0^1 h(uL) du = 0` and `∫_0^1 h(uL)^2 du = ε^2 / 2`,
   the averaged potential `∫_0^1 M(u) du = -3 ε^2 / (2 a^4)`, infinite-length `Tendsto` limits,
   and exact closed-form periodic Casimir energy and force densities.
3. Second-order perturbative Taylor polynomials in `(σ₁, σ₂)` (Eqs. (3.13)--(3.14)), full
   periodic Casimir force-density approximations `periodicForceApprox*` with rigorous remainder
   bounds `O((|σ₁|^3 + |σ₂|^3)/a^3 + (|σ₁| + |σ₂|)ε^2/a^5)` connecting to
   `casimirForceDensity*_periodic`, and difference identities exposing Erratum #3.
4. Attractive negativity (`< 0`), magnitude ordering `|F_{C,∥}| > |F_{C,⊥}|` for `0 < σ₂ < 1`,
   equality at `σ₂ = 0`, reversal for `σ₂ < 0`, and the Figure 1 parameter witness
   (`σ₁ = 0.02`, `σ₂ = 0.03`, `ε = 0.25`, `a = 1`).

## Main declarations

- `casimirForceDensityParPaper`, `casimirForceDensityParCorr`,
  `casimirForceDensityPerpPaper`, `casimirForceDensityPerpCorr`
- `hasDerivAt_casimirEnergyDensityParPaper`, `hasDerivAt_casimirEnergyDensityParCorr`,
  `hasDerivAt_casimirEnergyDensityPerpPaper`, `hasDerivAt_casimirEnergyDensityPerpCorr`
- `periodicRoughness`, `integral_periodicRoughness_dimless`,
  `integral_sq_periodicRoughness_dimless`, `integral_roughPerturbationPotential_periodic`
- `tendsto_casimirEnergyDensityParPaper_periodic`,
  `tendsto_casimirEnergyDensityParCorr_periodic`,
  `tendsto_casimirEnergyDensityPerpPaper_periodic`,
  `tendsto_casimirEnergyDensityPerpCorr_periodic`
- `casimirForceDensityParPaper_periodic`, `casimirForceDensityParCorr_periodic`,
  `casimirForceDensityPerpPaper_periodic`, `casimirForceDensityPerpCorr_periodic`
- `forceTaylorParPaper`, `forceTaylorParExact2`, `forceTaylorParCorr2`,
  `forceTaylorPerpPaper`, `forceTaylorPerpCorr2`,
  `abs_parPaperFactor_sub_taylorExact2`, `abs_parCorrFactor_sub_taylorCorr2`,
  `abs_perpPaperFactor_sub_taylor`, `abs_perpCorrFactor_sub_taylorCorr2`
- `periodicForceApproxParPaper`, `periodicForceApproxParExact2`, `periodicForceApproxParCorr2`,
  `periodicForceApproxPerpPaper`, `periodicForceApproxPerpCorr2`,
  `periodicForceApproxPerpPaper_sub_parPaper`, `periodicForceApproxPerpPaper_sub_parExact2`,
  `periodicForceApproxPerpCorr2_sub_parCorr2`
- `abs_casimirForceDensityParPaper_periodic_sub_taylorExact2`,
  `abs_casimirForceDensityParCorr_periodic_sub_taylorCorr2`,
  `abs_casimirForceDensityPerpPaper_periodic_sub_taylor`,
  `abs_casimirForceDensityPerpCorr_periodic_sub_taylorCorr2`,
  `abs_casimirForceDensityPerpPaper_sub_parPaper_sub_taylorExact2`,
  `abs_casimirForceDensityPerpCorr_sub_parCorr_sub_taylorCorr2`
- `abs_casimirForceDensityParPaper_gt_perpPaper`, `abs_casimirForceDensityParCorr_gt_perpCorr`,
  `casimirForce_fig1_witness`

## Source correspondence

- `main.tex` (Section 3, Eqs. (3.10)--(3.14), Figure 1):
  - Eq. (3.10): `casimirForceDensityParPaper`,
    `hasDerivAt_casimirEnergyDensityParPaper`
  - Eq. (3.11): `casimirForceDensityPerpPaper`,
    `hasDerivAt_casimirEnergyDensityPerpPaper`
  - Eq. (3.12): `periodicRoughness`, `integral_periodicRoughness_dimless`,
    `integral_sq_periodicRoughness_dimless`, `integral_roughPerturbationPotential_periodic`
  - Eq. (3.13): `forceTaylorParPaper`, `forceTaylorParExact2`, `periodicForceApproxParPaper`,
    `periodicForceApproxParExact2`, `abs_parPaperFactor_sub_taylorExact2`,
    `abs_casimirForceDensityParPaper_periodic_sub_taylorExact2`
  - Eq. (3.14): `forceTaylorPerpPaper`, `periodicForceApproxPerpPaper`,
    `abs_perpPaperFactor_sub_taylor`, `abs_casimirForceDensityPerpPaper_periodic_sub_taylor`
  - Prose comparison (p. 8) & Figure 1 (`σ₁ = 0.02`, `σ₂ = 0.03`, `ε = 0.25`):
    `periodicForceApproxPerpPaper_sub_parPaper`, `periodicForceApproxPerpPaper_sub_parExact2`,
    `abs_casimirForceDensityPerpPaper_sub_parPaper_sub_taylorExact2`,
    `abs_casimirForceDensityParPaper_gt_perpPaper`, `casimirForce_fig1_witness`

## Formalization Notes

1. Propagation of Erratum #1 (`(1 - σ₂)^2` vs. `(1 - σ₂)`): `casimirForceDensityParPaper` vs.
   `casimirForceDensityParCorr` and `casimirForceDensityPerpPaper` vs.
   `casimirForceDensityPerpCorr` (`casimirForceDensityParPaper_ne_corr`,
   `casimirForceDensityPerpPaper_ne_corr`).
2. Erratum #3(a): Eq. (3.13) omits the cross term `-(1/2) σ₁ σ₂` in the 2nd-order expansion of
   `(1 + σ₁)^(-1/2) (1 - σ₂)^(-1)` (`forceTaylorParPaper` vs. `forceTaylorParExact2`). As a
   result, subtracting Eq. (3.14) gives `σ₂ (3 - σ₁)` (`forceTaylorParPaper_sub_perpPaper`) rather
   than `(3/2) σ₂ (2 - σ₁)` (`forceTaylorParExact2_sub_perpPaper`), shifting the discarded
   spurious zero from `σ₁ = 2` to `σ₁ = 3`.
3. Erratum #3(b): The text asserts `|F_{C,∥}| > |F_{C,⊥}|` unconditionally apart from `σ₂ = 0`,
   relying tacitly on `σ₂ > 0`; when `σ₂ < 0`, the inequality reverses
   (`abs_casimirForceDensityParPaper_lt_perpPaper_of_neg`,
   `abs_casimirForceDensityParCorr_lt_perpCorr_of_neg`).
-/

public section

noncomputable section

namespace Papers.arxiv_2404_13187

open scoped Topology

private lemma riemannZeta_three_re_pos : 0 < (riemannZeta 3).re := by
  have hC : riemannZeta 3 = ((∑' n : ℕ, 1 / (n : ℝ) ^ 3 : ℝ) : ℂ) := by
    rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, zeta_nat_eq_tsum_of_gt_one (by norm_num),
      Complex.ofReal_tsum]
    exact tsum_congr fun n ↦ by push_cast; rfl
  rw [hC, Complex.ofReal_re]
  have hs : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 3) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3)).congr fun n ↦ by
      rw [← Real.rpow_natCast]; norm_num
  exact hs.tsum_pos (fun _ ↦ by positivity) 1 (by positivity)

section CasimirForceDensities

/-- Paper's Eq. (3.10) parallel Casimir force density, with moments
`I₁ = ∫_0^1 h(uL) du` and `I₂ = ∫_0^1 h(uL)^2 du`. -/
def casimirForceDensityParPaper (σ₁ σ₂ a I₁ I₂ : ℝ) : ℝ :=
  -((1 + σ₁) ^ (-1 / 2 : ℝ) / (1 - σ₂)) * ((riemannZeta 3).re / (8 * Real.pi)) *
    (1 / a ^ 3 - 3 / a ^ 4 * I₁ + 6 / a ^ 5 * I₂)
theorem casimirForceDensityParPaper_def (σ₁ σ₂ a I₁ I₂ : ℝ) :
    casimirForceDensityParPaper σ₁ σ₂ a I₁ I₂ =
      -((1 + σ₁) ^ (-1 / 2 : ℝ) / (1 - σ₂)) * ((riemannZeta 3).re / (8 * Real.pi)) *
        (1 / a ^ 3 - 3 / a ^ 4 * I₁ + 6 / a ^ 5 * I₂) := by rfl
@[simp, grind =] theorem casimirForceDensityParPaper_apply (σ₁ σ₂ a I₁ I₂ : ℝ) :
    casimirForceDensityParPaper σ₁ σ₂ a I₁ I₂ =
      -((1 + σ₁) ^ (-1 / 2 : ℝ) / (1 - σ₂)) * ((riemannZeta 3).re / (8 * Real.pi)) *
        (1 / a ^ 3 - 3 / a ^ 4 * I₁ + 6 / a ^ 5 * I₂) := by rfl

/-- Operator-consistent parallel Casimir force density (with `√(1 - σ₂)` denominator). -/
def casimirForceDensityParCorr (σ₁ σ₂ a I₁ I₂ : ℝ) : ℝ :=
  -((1 + σ₁) ^ (-1 / 2 : ℝ) / Real.sqrt (1 - σ₂)) * ((riemannZeta 3).re / (8 * Real.pi)) *
    (1 / a ^ 3 - 3 / a ^ 4 * I₁ + 6 / a ^ 5 * I₂)
theorem casimirForceDensityParCorr_def (σ₁ σ₂ a I₁ I₂ : ℝ) :
    casimirForceDensityParCorr σ₁ σ₂ a I₁ I₂ =
      -((1 + σ₁) ^ (-1 / 2 : ℝ) / Real.sqrt (1 - σ₂)) * ((riemannZeta 3).re / (8 * Real.pi)) *
        (1 / a ^ 3 - 3 / a ^ 4 * I₁ + 6 / a ^ 5 * I₂) := by rfl
@[simp, grind =] theorem casimirForceDensityParCorr_apply (σ₁ σ₂ a I₁ I₂ : ℝ) :
    casimirForceDensityParCorr σ₁ σ₂ a I₁ I₂ =
      -((1 + σ₁) ^ (-1 / 2 : ℝ) / Real.sqrt (1 - σ₂)) * ((riemannZeta 3).re / (8 * Real.pi)) *
        (1 / a ^ 3 - 3 / a ^ 4 * I₁ + 6 / a ^ 5 * I₂) := by rfl

/-- Paper's Eq. (3.11) perpendicular Casimir force density. -/
def casimirForceDensityPerpPaper (σ₁ σ₂ a I₁ I₂ : ℝ) : ℝ :=
  -((1 - σ₂) / (1 + σ₁) ^ (1 / 2 : ℝ)) * ((riemannZeta 3).re / (8 * Real.pi)) *
    ((1 - σ₂) / a ^ 3 - 3 / a ^ 4 * I₁ + 6 / a ^ 5 * I₂)
theorem casimirForceDensityPerpPaper_def (σ₁ σ₂ a I₁ I₂ : ℝ) :
    casimirForceDensityPerpPaper σ₁ σ₂ a I₁ I₂ =
      -((1 - σ₂) / (1 + σ₁) ^ (1 / 2 : ℝ)) * ((riemannZeta 3).re / (8 * Real.pi)) *
        ((1 - σ₂) / a ^ 3 - 3 / a ^ 4 * I₁ + 6 / a ^ 5 * I₂) := by rfl
@[simp, grind =] theorem casimirForceDensityPerpPaper_apply (σ₁ σ₂ a I₁ I₂ : ℝ) :
    casimirForceDensityPerpPaper σ₁ σ₂ a I₁ I₂ =
      -((1 - σ₂) / (1 + σ₁) ^ (1 / 2 : ℝ)) * ((riemannZeta 3).re / (8 * Real.pi)) *
        ((1 - σ₂) / a ^ 3 - 3 / a ^ 4 * I₁ + 6 / a ^ 5 * I₂) := by rfl

/-- Operator-consistent perpendicular Casimir force density (linear `(1 - σ₂)` factor). -/
def casimirForceDensityPerpCorr (σ₁ σ₂ a I₁ I₂ : ℝ) : ℝ :=
  -((1 - σ₂) / (1 + σ₁) ^ (1 / 2 : ℝ)) * ((riemannZeta 3).re / (8 * Real.pi)) *
    (1 / a ^ 3 - 3 / a ^ 4 * I₁ + 6 / a ^ 5 * I₂)
theorem casimirForceDensityPerpCorr_def (σ₁ σ₂ a I₁ I₂ : ℝ) :
    casimirForceDensityPerpCorr σ₁ σ₂ a I₁ I₂ =
      -((1 - σ₂) / (1 + σ₁) ^ (1 / 2 : ℝ)) * ((riemannZeta 3).re / (8 * Real.pi)) *
        (1 / a ^ 3 - 3 / a ^ 4 * I₁ + 6 / a ^ 5 * I₂) := by rfl
@[simp, grind =] theorem casimirForceDensityPerpCorr_apply (σ₁ σ₂ a I₁ I₂ : ℝ) :
    casimirForceDensityPerpCorr σ₁ σ₂ a I₁ I₂ =
      -((1 - σ₂) / (1 + σ₁) ^ (1 / 2 : ℝ)) * ((riemannZeta 3).re / (8 * Real.pi)) *
        (1 / a ^ 3 - 3 / a ^ 4 * I₁ + 6 / a ^ 5 * I₂) := by rfl

/-- Linearity of `∫_0^1 roughPerturbationPotential L a h u du` in the moments `∫_0^1 h(uL) du`
and `∫_0^1 h(uL)^2 du`. -/
theorem integral_roughPerturbationPotential {L a : ℝ} {h : ℝ → ℝ}
    (h1 : IntervalIntegrable (fun u ↦ h (u * L)) MeasureTheory.volume 0 1)
    (h2 : IntervalIntegrable (fun u ↦ h (u * L) ^ 2) MeasureTheory.volume 0 1) :
    ∫ u in (0 : ℝ)..1, roughPerturbationPotential L a h u =
      (2 / a ^ 3) * (∫ u in (0 : ℝ)..1, h (u * L)) -
        (3 / a ^ 4) * (∫ u in (0 : ℝ)..1, h (u * L) ^ 2) := by
  have heq : (fun u ↦ roughPerturbationPotential L a h u) =
      fun u ↦ (2 / a ^ 3) * h (u * L) - (3 / a ^ 4) * h (u * L) ^ 2 := by
    ext u
    rw [roughPerturbationPotential_apply]
    ring
  rw [heq, intervalIntegral.integral_sub (h1.const_mul (2 / a ^ 3)) (h2.const_mul (3 / a ^ 4)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private lemma hasDerivAt_inv_sq {a : ℝ} (ha : a ≠ 0) :
    HasDerivAt (fun a' : ℝ ↦ (1 : ℝ) / a' ^ 2) (-2 / a ^ 3) a := by
  convert (hasDerivAt_pow 2 a).inv (pow_ne_zero 2 ha) using 1
  · ext a'; simp [one_div]
  · norm_num; field_simp [ha]

private lemma hasDerivAt_inv_cube {a : ℝ} (ha : a ≠ 0) :
    HasDerivAt (fun a' : ℝ ↦ (1 : ℝ) / a' ^ 3) (-3 / a ^ 4) a := by
  convert (hasDerivAt_pow 3 a).inv (pow_ne_zero 3 ha) using 1
  · ext a'; simp [one_div]
  · norm_num; field_simp [ha]

private lemma hasDerivAt_inv_pow4 {a : ℝ} (ha : a ≠ 0) :
    HasDerivAt (fun a' : ℝ ↦ (1 : ℝ) / a' ^ 4) (-4 / a ^ 5) a := by
  convert (hasDerivAt_pow 4 a).inv (pow_ne_zero 4 ha) using 1
  · ext a'; simp [one_div]
  · norm_num; field_simp [ha]

private lemma hasDerivAt_moment_combo {a : ℝ} (ha : a ≠ 0) (I₁ I₂ : ℝ) :
    HasDerivAt (fun a' : ℝ ↦ 2 / a' ^ 3 * I₁ - 3 / a' ^ 4 * I₂)
      (-6 / a ^ 4 * I₁ + 12 / a ^ 5 * I₂) a := by
  have h1 : HasDerivAt (fun a' : ℝ ↦ 2 * I₁ * (1 / a' ^ 3)) (2 * I₁ * (-3 / a ^ 4)) a :=
    (hasDerivAt_inv_cube ha).const_mul (2 * I₁)
  have h2 : HasDerivAt (fun a' : ℝ ↦ 3 * I₂ * (1 / a' ^ 4)) (3 * I₂ * (-4 / a ^ 5)) a :=
    (hasDerivAt_inv_pow4 ha).const_mul (3 * I₂)
  convert h1.sub h2 using 1
  · ext a'; dsimp; ring
  · ring

/-- Differentiation identity `F_{C,∥} = -∂_a E_{C,∥}` for `casimirEnergyDensityParPaper`
(Eq. (3.10)). -/
theorem hasDerivAt_casimirEnergyDensityParPaper {σ₁ σ₂ a I₁ I₂ : ℝ} (ha : 0 < a) :
    HasDerivAt
      (fun a' ↦ casimirEnergyDensityParPaper σ₁ σ₂ a' (2 / a' ^ 3 * I₁ - 3 / a' ^ 4 * I₂))
      (-casimirForceDensityParPaper σ₁ σ₂ a I₁ I₂) a := by
  have hinner := (hasDerivAt_inv_sq ha.ne').sub (hasDerivAt_moment_combo ha.ne' I₁ I₂)
  have hfull := hinner.const_mul
    (-((1 + σ₁) ^ (-1 / 2 : ℝ) / (1 - σ₂)) * ((riemannZeta 3).re / (16 * Real.pi)))
  convert hfull using 1
  · ext a'; dsimp; rw [casimirEnergyDensityParPaper_apply]
  · rw [casimirForceDensityParPaper_apply]; ring

/-- Differentiation identity `F_{C,∥} = -∂_a E_{C,∥}` for `casimirEnergyDensityParCorr`. -/
theorem hasDerivAt_casimirEnergyDensityParCorr {σ₁ σ₂ a I₁ I₂ : ℝ} (ha : 0 < a) :
    HasDerivAt
      (fun a' ↦ casimirEnergyDensityParCorr σ₁ σ₂ a' (2 / a' ^ 3 * I₁ - 3 / a' ^ 4 * I₂))
      (-casimirForceDensityParCorr σ₁ σ₂ a I₁ I₂) a := by
  have hinner := (hasDerivAt_inv_sq ha.ne').sub (hasDerivAt_moment_combo ha.ne' I₁ I₂)
  have hfull := hinner.const_mul
    (-((1 + σ₁) ^ (-1 / 2 : ℝ) / Real.sqrt (1 - σ₂)) * ((riemannZeta 3).re / (16 * Real.pi)))
  convert hfull using 1
  · ext a'; dsimp; rw [casimirEnergyDensityParCorr_apply]
  · rw [casimirForceDensityParCorr_apply]; ring

private lemma rpow_neg_half_eq_inv_half {x : ℝ} (hx : 0 < x) :
    x ^ (-1 / 2 : ℝ) = (x ^ (1 / 2 : ℝ))⁻¹ := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hx.le]

/-- Differentiation identity `F_{C,⊥} = -∂_a E_{C,⊥}` for `casimirEnergyDensityPerpPaper`
(Eq. (3.11)). -/
theorem hasDerivAt_casimirEnergyDensityPerpPaper {σ₁ σ₂ a I₁ I₂ : ℝ}
    (hσ₁ : 0 < 1 + σ₁) (ha : 0 < a) :
    HasDerivAt
      (fun a' ↦ casimirEnergyDensityPerpPaper σ₁ σ₂ a' (2 / a' ^ 3 * I₁ - 3 / a' ^ 4 * I₂))
      (-casimirForceDensityPerpPaper σ₁ σ₂ a I₁ I₂) a := by
  have hinner := ((hasDerivAt_inv_sq ha.ne').const_mul ((1 - σ₂) ^ 2)).sub
    ((hasDerivAt_moment_combo ha.ne' I₁ I₂).const_mul (1 - σ₂))
  have hfull := hinner.const_mul
    (-(1 + σ₁) ^ (-1 / 2 : ℝ) * ((riemannZeta 3).re / (16 * Real.pi)))
  convert hfull using 1
  · ext a'; dsimp; rw [casimirEnergyDensityPerpPaper_apply]; ring
  · rw [casimirForceDensityPerpPaper_apply, rpow_neg_half_eq_inv_half hσ₁]; ring

/-- Differentiation identity `F_{C,⊥} = -∂_a E_{C,⊥}` for `casimirEnergyDensityPerpCorr`. -/
theorem hasDerivAt_casimirEnergyDensityPerpCorr {σ₁ σ₂ a I₁ I₂ : ℝ}
    (hσ₁ : 0 < 1 + σ₁) (ha : 0 < a) :
    HasDerivAt
      (fun a' ↦ casimirEnergyDensityPerpCorr σ₁ σ₂ a' (2 / a' ^ 3 * I₁ - 3 / a' ^ 4 * I₂))
      (-casimirForceDensityPerpCorr σ₁ σ₂ a I₁ I₂) a := by
  have hinner := ((hasDerivAt_inv_sq ha.ne').const_mul (1 - σ₂)).sub
    ((hasDerivAt_moment_combo ha.ne' I₁ I₂).const_mul (1 - σ₂))
  have hfull := hinner.const_mul
    (-(1 + σ₁) ^ (-1 / 2 : ℝ) * ((riemannZeta 3).re / (16 * Real.pi)))
  convert hfull using 1
  · ext a'; dsimp; rw [casimirEnergyDensityPerpCorr_apply]; ring
  · rw [casimirForceDensityPerpCorr_apply, rpow_neg_half_eq_inv_half hσ₁]; ring

/-- Erratum #1 propagation into parallel Casimir force density. -/
theorem casimirForceDensityParPaper_ne_corr {σ₁ σ₂ a I₁ I₂ : ℝ}
    (hσ₁ : 0 < 1 + σ₁) (hσ₂0 : σ₂ ≠ 0) (hσ₂ : σ₂ < 1)
    (hgeom : 0 < 1 / a ^ 3 - 3 / a ^ 4 * I₁ + 6 / a ^ 5 * I₂) :
    casimirForceDensityParPaper σ₁ σ₂ a I₁ I₂ ≠
      casimirForceDensityParCorr σ₁ σ₂ a I₁ I₂ := by
  intro heq
  rw [casimirForceDensityParPaper_apply, casimirForceDensityParCorr_apply] at heq
  have hpre : -((1 + σ₁) ^ (-1 / 2 : ℝ)) * ((riemannZeta 3).re / (8 * Real.pi)) *
      (1 / a ^ 3 - 3 / a ^ 4 * I₁ + 6 / a ^ 5 * I₂) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Real.rpow_pos_of_pos hσ₁ _).ne')
      (div_ne_zero riemannZeta_three_re_pos.ne' (mul_ne_zero (by norm_num) Real.pi_ne_zero)))
      hgeom.ne'
  have hdiv : (1 - σ₂)⁻¹ = (Real.sqrt (1 - σ₂))⁻¹ := by
    have h1 : (1 - σ₂)⁻¹ * (-((1 + σ₁) ^ (-1 / 2 : ℝ)) * ((riemannZeta 3).re / (8 * Real.pi)) *
          (1 / a ^ 3 - 3 / a ^ 4 * I₁ + 6 / a ^ 5 * I₂)) =
        (Real.sqrt (1 - σ₂))⁻¹ * (-((1 + σ₁) ^ (-1 / 2 : ℝ)) *
          ((riemannZeta 3).re / (8 * Real.pi)) *
          (1 / a ^ 3 - 3 / a ^ 4 * I₁ + 6 / a ^ 5 * I₂)) := by
      linear_combination heq
    exact mul_right_cancel₀ hpre h1
  have hsq : 1 - σ₂ = Real.sqrt (1 - σ₂) := inv_inj.mp hdiv
  have hsq2 : (1 - σ₂) ^ 2 = 1 - σ₂ := by
    conv_lhs => rw [hsq]
    exact Real.sq_sqrt (sub_pos.mpr hσ₂).le
  have h01 : 1 - σ₂ = 1 := mul_right_cancel₀ (sub_pos.mpr hσ₂).ne' (by linarith [sq (1 - σ₂)])
  exact hσ₂0 (by linarith)

/-- Erratum #1 propagation into perpendicular Casimir force density. -/
theorem casimirForceDensityPerpPaper_ne_corr {σ₁ σ₂ a I₁ I₂ : ℝ}
    (hσ₁ : 0 < 1 + σ₁) (hσ₂0 : σ₂ ≠ 0) (hσ₂ : σ₂ < 1) (ha : a ≠ 0) :
    casimirForceDensityPerpPaper σ₁ σ₂ a I₁ I₂ ≠
      casimirForceDensityPerpCorr σ₁ σ₂ a I₁ I₂ := by
  intro heq
  rw [casimirForceDensityPerpPaper_apply, casimirForceDensityPerpCorr_apply] at heq
  have hpre : -((1 - σ₂) / (1 + σ₁) ^ (1 / 2 : ℝ)) * ((riemannZeta 3).re / (8 * Real.pi)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (sub_pos.mpr hσ₂).ne'
      (Real.rpow_pos_of_pos hσ₁ _).ne'))
      (div_ne_zero riemannZeta_three_re_pos.ne' (mul_ne_zero (by norm_num) Real.pi_ne_zero))
  have hdiff : ((1 - σ₂) / a ^ 3 - 3 / a ^ 4 * I₁ + 6 / a ^ 5 * I₂) -
      (1 / a ^ 3 - 3 / a ^ 4 * I₁ + 6 / a ^ 5 * I₂) = -σ₂ / a ^ 3 := by ring
  have hsub : -((1 - σ₂) / (1 + σ₁) ^ (1 / 2 : ℝ)) * ((riemannZeta 3).re / (8 * Real.pi)) *
      (-σ₂ / a ^ 3) = 0 := by
    rw [← hdiff]
    linear_combination heq
  exact mul_ne_zero hpre (div_ne_zero (neg_ne_zero.mpr hσ₂0) (pow_ne_zero 3 ha)) hsub

end CasimirForceDensities

section PeriodicRoughness

/-- Periodic cosine roughness profile `h(x) = ε cos(2π x / L + θ)` (Eq. (3.12)).
-/
def periodicRoughness (ε L θ x : ℝ) : ℝ :=
  ε * Real.cos (2 * Real.pi * x / L + θ)
theorem periodicRoughness_def (ε L θ x : ℝ) :
    periodicRoughness ε L θ x = ε * Real.cos (2 * Real.pi * x / L + θ) := by rfl
@[simp, grind =] theorem periodicRoughness_apply (ε L θ x : ℝ) :
    periodicRoughness ε L θ x = ε * Real.cos (2 * Real.pi * x / L + θ) := by rfl

private lemma integral_cos_two_pi_add (θ : ℝ) :
    ∫ u in (0 : ℝ)..1, Real.cos (2 * Real.pi * u + θ) = 0 := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ Real.sin (2 * Real.pi * t + θ) / (2 * Real.pi))
        (Real.cos (2 * Real.pi * u + θ)) u := fun u _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t + θ) (2 * Real.pi) u := by
      simpa using ((hasDerivAt_id' u).const_mul (2 * Real.pi)).add_const θ
    have hsin := (Real.hasDerivAt_sin (2 * Real.pi * u + θ)).comp u hlin
    convert hsin.div_const (2 * Real.pi) using 1
    · ext t; rfl
    · field_simp [Real.pi_ne_zero]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  simp only [mul_one, mul_zero, zero_add]
  rw [add_comm (2 * Real.pi) θ, Real.sin_add_two_pi, sub_self]

private lemma integral_cos_four_pi_add (θ : ℝ) :
    ∫ u in (0 : ℝ)..1, Real.cos (4 * Real.pi * u + θ) = 0 := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ Real.sin (4 * Real.pi * t + θ) / (4 * Real.pi))
        (Real.cos (4 * Real.pi * u + θ)) u := fun u _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ 4 * Real.pi * t + θ) (4 * Real.pi) u := by
      simpa using ((hasDerivAt_id' u).const_mul (4 * Real.pi)).add_const θ
    have hsin := (Real.hasDerivAt_sin (4 * Real.pi * u + θ)).comp u hlin
    convert hsin.div_const (4 * Real.pi) using 1
    · ext t; rfl
    · field_simp [Real.pi_ne_zero]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  simp only [mul_one, mul_zero, zero_add]
  rw [show 4 * Real.pi + θ = (θ + 2 * Real.pi) + 2 * Real.pi by ring,
    Real.sin_add_two_pi, Real.sin_add_two_pi, sub_self]

/-- Dimensionless mean of the periodic cosine roughness profile vanishes: `∫_0^1 h(uL) du = 0`.
-/
theorem integral_periodicRoughness_dimless {ε L θ : ℝ} (hL : L ≠ 0) :
    ∫ u in (0 : ℝ)..1, periodicRoughness ε L θ (u * L) = 0 := by
  have heq : (fun u ↦ periodicRoughness ε L θ (u * L)) =
      fun u ↦ ε * Real.cos (2 * Real.pi * u + θ) := by
    ext u
    rw [periodicRoughness_apply,
      show 2 * Real.pi * (u * L) / L + θ = 2 * Real.pi * u + θ by field_simp [hL]]
  rw [heq, intervalIntegral.integral_const_mul, integral_cos_two_pi_add, mul_zero]

/-- Dimensionless second moment of the periodic cosine roughness profile:
`∫_0^1 h(uL)^2 du = ε^2 / 2`. -/
theorem integral_sq_periodicRoughness_dimless {ε L θ : ℝ} (hL : L ≠ 0) :
    ∫ u in (0 : ℝ)..1, (periodicRoughness ε L θ (u * L)) ^ 2 = ε ^ 2 / 2 := by
  have heq : (fun u ↦ (periodicRoughness ε L θ (u * L)) ^ 2) =
      fun u ↦ (ε ^ 2 / 2) * (1 + Real.cos (4 * Real.pi * u + 2 * θ)) := by
    ext u
    rw [periodicRoughness_apply,
      show 2 * Real.pi * (u * L) / L + θ = 2 * Real.pi * u + θ by field_simp [hL]]
    have h2 := Real.cos_two_mul (2 * Real.pi * u + θ)
    have hsq := Real.sin_sq_add_cos_sq (2 * Real.pi * u + θ)
    rw [show 2 * (2 * Real.pi * u + θ) = 4 * Real.pi * u + 2 * θ by ring] at h2
    nlinarith
  rw [heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (Continuous.intervalIntegrable continuous_const 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, integral_cos_four_pi_add,
    add_zero, mul_one]

/-- Average of the roughness perturbation potential `M(u)` for the periodic cosine profile:
`∫_0^1 M(u) du = -3 ε^2 / (2 a^4)`. -/
theorem integral_roughPerturbationPotential_periodic {ε L θ a : ℝ} (hL : L ≠ 0) :
    ∫ u in (0 : ℝ)..1, roughPerturbationPotential L a (periodicRoughness ε L θ) u =
      -(3 * ε ^ 2 / (2 * a ^ 4)) := by
  have h1 : IntervalIntegrable (fun u ↦ periodicRoughness ε L θ (u * L))
      MeasureTheory.volume 0 1 := by
    have heq : (fun u ↦ periodicRoughness ε L θ (u * L)) =
        fun u ↦ ε * Real.cos (2 * Real.pi * u + θ) := by
      ext u
      rw [periodicRoughness_apply,
        show 2 * Real.pi * (u * L) / L + θ = 2 * Real.pi * u + θ by field_simp [hL]]
    rw [heq]
    exact Continuous.intervalIntegrable (by fun_prop) 0 1
  have h2 : IntervalIntegrable (fun u ↦ (periodicRoughness ε L θ (u * L)) ^ 2)
      MeasureTheory.volume 0 1 := by
    have heq : (fun u ↦ (periodicRoughness ε L θ (u * L)) ^ 2) =
        fun u ↦ (ε * Real.cos (2 * Real.pi * u + θ)) ^ 2 := by
      ext u
      rw [periodicRoughness_apply,
        show 2 * Real.pi * (u * L) / L + θ = 2 * Real.pi * u + θ by field_simp [hL]]
    rw [heq]
    exact Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [integral_roughPerturbationPotential h1 h2, integral_periodicRoughness_dimless hL,
    integral_sq_periodicRoughness_dimless hL]
  ring

private lemma tendsto_integral_roughPerturbation_periodic (ε θ a : ℝ) :
    Filter.Tendsto
      (fun L ↦ ∫ u in (0 : ℝ)..1, roughPerturbationPotential L a (periodicRoughness ε L θ) u)
      Filter.atTop (𝓝 (-(3 * ε ^ 2 / (2 * a ^ 4)))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with L hL
  exact (integral_roughPerturbationPotential_periodic (by linarith : L ≠ 0)).symm

/-- Closed form of `casimirEnergyDensityParPaper` at `M_inf = -3 ε^2 / (2 a^4)`. -/
theorem casimirEnergyDensityParPaper_periodic (σ₁ σ₂ a ε : ℝ) :
    casimirEnergyDensityParPaper σ₁ σ₂ a (-(3 * ε ^ 2 / (2 * a ^ 4))) =
      -((1 + σ₁) ^ (-1 / 2 : ℝ) / (1 - σ₂)) * ((riemannZeta 3).re / (16 * Real.pi)) *
        (1 / a ^ 2 + 3 * ε ^ 2 / (2 * a ^ 4)) := by
  rw [casimirEnergyDensityParPaper_apply]; ring

/-- Closed form of `casimirEnergyDensityParCorr` at `M_inf = -3 ε^2 / (2 a^4)`. -/
theorem casimirEnergyDensityParCorr_periodic (σ₁ σ₂ a ε : ℝ) :
    casimirEnergyDensityParCorr σ₁ σ₂ a (-(3 * ε ^ 2 / (2 * a ^ 4))) =
      -((1 + σ₁) ^ (-1 / 2 : ℝ) / Real.sqrt (1 - σ₂)) * ((riemannZeta 3).re / (16 * Real.pi)) *
        (1 / a ^ 2 + 3 * ε ^ 2 / (2 * a ^ 4)) := by
  rw [casimirEnergyDensityParCorr_apply]; ring

/-- Closed form of `casimirEnergyDensityPerpPaper` at `M_inf = -3 ε^2 / (2 a^4)`. -/
theorem casimirEnergyDensityPerpPaper_periodic (σ₁ σ₂ a ε : ℝ) :
    casimirEnergyDensityPerpPaper σ₁ σ₂ a (-(3 * ε ^ 2 / (2 * a ^ 4))) =
      -(1 + σ₁) ^ (-1 / 2 : ℝ) * ((riemannZeta 3).re / (16 * Real.pi)) *
        ((1 - σ₂) ^ 2 / a ^ 2 + (1 - σ₂) * (3 * ε ^ 2 / (2 * a ^ 4))) := by
  rw [casimirEnergyDensityPerpPaper_apply]; ring

/-- Closed form of `casimirEnergyDensityPerpCorr` at `M_inf = -3 ε^2 / (2 a^4)`. -/
theorem casimirEnergyDensityPerpCorr_periodic (σ₁ σ₂ a ε : ℝ) :
    casimirEnergyDensityPerpCorr σ₁ σ₂ a (-(3 * ε ^ 2 / (2 * a ^ 4))) =
      -(1 + σ₁) ^ (-1 / 2 : ℝ) * ((riemannZeta 3).re / (16 * Real.pi)) *
        ((1 - σ₂) / a ^ 2 + (1 - σ₂) * (3 * ε ^ 2 / (2 * a ^ 4))) := by
  rw [casimirEnergyDensityPerpCorr_apply]; ring

private lemma neg_rough_lt_div_sq {c a ε : ℝ} (hc : 0 < c) (ha : a ≠ 0) :
    -(3 * ε ^ 2 / (2 * a ^ 4)) < c / a ^ 2 := by
  have hpos := div_pos hc (sq_pos_of_ne_zero ha)
  linarith [show (0 : ℝ) ≤ 3 * ε ^ 2 / (2 * a ^ 4) by positivity]

/-- Infinite-length limit of the periodic parallel Casimir energy density (paper version). -/
theorem tendsto_casimirEnergyDensityParPaper_periodic {σ₁ σ₂ a ε θ : ℝ}
    (hσ₁ : 0 < 1 + σ₁) (hσ₂ : σ₂ < 1) (ha : a ≠ 0) :
    Filter.Tendsto
      (fun L ↦ zeroTempCasimirEnergy σ₁
        (r1Par (roughPerturbationPotential L a (periodicRoughness ε L θ)) a)
        (r2ParPaper L σ₂) / L)
      Filter.atTop
      (𝓝 (casimirEnergyDensityParPaper σ₁ σ₂ a (-(3 * ε ^ 2 / (2 * a ^ 4))))) :=
  tendsto_casimirEnergyDensityParPaper hσ₁ hσ₂ (neg_rough_lt_div_sq zero_lt_one ha)
    (tendsto_integral_roughPerturbation_periodic ε θ a)

/-- Infinite-length limit of the periodic parallel Casimir energy density (operator-consistent
version). -/
theorem tendsto_casimirEnergyDensityParCorr_periodic {σ₁ σ₂ a ε θ : ℝ}
    (hσ₁ : 0 < 1 + σ₁) (hσ₂ : σ₂ < 1) (ha : a ≠ 0) :
    Filter.Tendsto
      (fun L ↦ zeroTempCasimirEnergy σ₁
        (r1Par (roughPerturbationPotential L a (periodicRoughness ε L θ)) a)
        (r2ParCorr L σ₂) / L)
      Filter.atTop
      (𝓝 (casimirEnergyDensityParCorr σ₁ σ₂ a (-(3 * ε ^ 2 / (2 * a ^ 4))))) :=
  tendsto_casimirEnergyDensityParCorr hσ₁ hσ₂ (neg_rough_lt_div_sq zero_lt_one ha)
    (tendsto_integral_roughPerturbation_periodic ε θ a)

/-- Infinite-length limit of the periodic perpendicular Casimir energy density (paper version). -/
theorem tendsto_casimirEnergyDensityPerpPaper_periodic {σ₁ σ₂ a ε θ : ℝ}
    (hσ₁ : 0 < 1 + σ₁) (hσ₂ : σ₂ < 1) (ha : a ≠ 0) :
    Filter.Tendsto
      (fun L ↦ zeroTempCasimirEnergy σ₁
        (r1PerpPaper σ₂ (roughPerturbationPotential L a (periodicRoughness ε L θ)) a)
        (r2Perp L) / L)
      Filter.atTop
      (𝓝 (casimirEnergyDensityPerpPaper σ₁ σ₂ a (-(3 * ε ^ 2 / (2 * a ^ 4))))) :=
  tendsto_casimirEnergyDensityPerpPaper hσ₁ hσ₂ (neg_rough_lt_div_sq (sub_pos.mpr hσ₂) ha)
    (tendsto_integral_roughPerturbation_periodic ε θ a)

/-- Infinite-length limit of the periodic perpendicular Casimir energy density
(operator-consistent version). -/
theorem tendsto_casimirEnergyDensityPerpCorr_periodic {σ₁ σ₂ a ε θ : ℝ}
    (hσ₁ : 0 < 1 + σ₁) (hσ₂ : σ₂ < 1) (ha : a ≠ 0) :
    Filter.Tendsto
      (fun L ↦ zeroTempCasimirEnergy σ₁
        (r1PerpCorr σ₂ (roughPerturbationPotential L a (periodicRoughness ε L θ)) a)
        (r2Perp L) / L)
      Filter.atTop
      (𝓝 (casimirEnergyDensityPerpCorr σ₁ σ₂ a (-(3 * ε ^ 2 / (2 * a ^ 4))))) :=
  tendsto_casimirEnergyDensityPerpCorr hσ₁ hσ₂ (neg_rough_lt_div_sq zero_lt_one ha)
    (tendsto_integral_roughPerturbation_periodic ε θ a)

/-- Closed-form parallel Casimir force density for the periodic roughness `h(x) = ε cos(2πx/L+θ)`
(paper version). -/
theorem casimirForceDensityParPaper_periodic (σ₁ σ₂ a ε : ℝ) :
    casimirForceDensityParPaper σ₁ σ₂ a 0 (ε ^ 2 / 2) =
      -((1 + σ₁) ^ (-1 / 2 : ℝ) / (1 - σ₂)) * ((riemannZeta 3).re / (8 * Real.pi)) *
        (1 / a ^ 3 + 3 * ε ^ 2 / a ^ 5) := by
  rw [casimirForceDensityParPaper_apply]; ring

/-- Closed-form parallel Casimir force density for the periodic roughness (operator-consistent
version). -/
theorem casimirForceDensityParCorr_periodic (σ₁ σ₂ a ε : ℝ) :
    casimirForceDensityParCorr σ₁ σ₂ a 0 (ε ^ 2 / 2) =
      -((1 + σ₁) ^ (-1 / 2 : ℝ) / Real.sqrt (1 - σ₂)) * ((riemannZeta 3).re / (8 * Real.pi)) *
        (1 / a ^ 3 + 3 * ε ^ 2 / a ^ 5) := by
  rw [casimirForceDensityParCorr_apply]; ring

/-- Closed-form perpendicular Casimir force density for the periodic roughness (paper version). -/
theorem casimirForceDensityPerpPaper_periodic (σ₁ σ₂ a ε : ℝ) :
    casimirForceDensityPerpPaper σ₁ σ₂ a 0 (ε ^ 2 / 2) =
      -((1 - σ₂) / (1 + σ₁) ^ (1 / 2 : ℝ)) * ((riemannZeta 3).re / (8 * Real.pi)) *
        ((1 - σ₂) / a ^ 3 + 3 * ε ^ 2 / a ^ 5) := by
  rw [casimirForceDensityPerpPaper_apply]; ring

/-- Closed-form perpendicular Casimir force density for the periodic roughness
(operator-consistent version). -/
theorem casimirForceDensityPerpCorr_periodic (σ₁ σ₂ a ε : ℝ) :
    casimirForceDensityPerpCorr σ₁ σ₂ a 0 (ε ^ 2 / 2) =
      -((1 - σ₂) / (1 + σ₁) ^ (1 / 2 : ℝ)) * ((riemannZeta 3).re / (8 * Real.pi)) *
        (1 / a ^ 3 + 3 * ε ^ 2 / a ^ 5) := by
  rw [casimirForceDensityPerpCorr_apply]; ring

end PeriodicRoughness

section PerturbativeTaylorExpansions

/-- Paper's Eq. (3.13) parallel 2nd-order polynomial (omitting `-(1/2) σ₁ σ₂`). -/
def forceTaylorParPaper (σ₁ σ₂ : ℝ) : ℝ :=
  1 - (1 / 2 : ℝ) * σ₁ + σ₂ + (3 / 8 : ℝ) * σ₁ ^ 2 + σ₂ ^ 2
theorem forceTaylorParPaper_def (σ₁ σ₂ : ℝ) :
    forceTaylorParPaper σ₁ σ₂ =
      1 - (1 / 2 : ℝ) * σ₁ + σ₂ + (3 / 8 : ℝ) * σ₁ ^ 2 + σ₂ ^ 2 := by rfl
@[simp, grind =] theorem forceTaylorParPaper_apply (σ₁ σ₂ : ℝ) :
    forceTaylorParPaper σ₁ σ₂ =
      1 - (1 / 2 : ℝ) * σ₁ + σ₂ + (3 / 8 : ℝ) * σ₁ ^ 2 + σ₂ ^ 2 := by rfl

/-- Exact 2nd-order Taylor polynomial of `(1 + σ₁)^(-1/2) (1 - σ₂)^(-1)`. -/
def forceTaylorParExact2 (σ₁ σ₂ : ℝ) : ℝ :=
  1 - (1 / 2 : ℝ) * σ₁ + σ₂ + (3 / 8 : ℝ) * σ₁ ^ 2 - (1 / 2 : ℝ) * σ₁ * σ₂ + σ₂ ^ 2
theorem forceTaylorParExact2_def (σ₁ σ₂ : ℝ) :
    forceTaylorParExact2 σ₁ σ₂ =
      1 - (1 / 2 : ℝ) * σ₁ + σ₂ + (3 / 8 : ℝ) * σ₁ ^ 2 - (1 / 2 : ℝ) * σ₁ * σ₂ + σ₂ ^ 2 := by rfl
@[simp, grind =] theorem forceTaylorParExact2_apply (σ₁ σ₂ : ℝ) :
    forceTaylorParExact2 σ₁ σ₂ =
      1 - (1 / 2 : ℝ) * σ₁ + σ₂ + (3 / 8 : ℝ) * σ₁ ^ 2 - (1 / 2 : ℝ) * σ₁ * σ₂ + σ₂ ^ 2 := by rfl

/-- Exact 2nd-order Taylor polynomial of `(1 + σ₁)^(-1/2) (1 - σ₂)^(-1/2)`. -/
def forceTaylorParCorr2 (σ₁ σ₂ : ℝ) : ℝ :=
  1 - (1 / 2 : ℝ) * σ₁ + (1 / 2 : ℝ) * σ₂ + (3 / 8 : ℝ) * σ₁ ^ 2 -
    (1 / 4 : ℝ) * σ₁ * σ₂ + (3 / 8 : ℝ) * σ₂ ^ 2
theorem forceTaylorParCorr2_def (σ₁ σ₂ : ℝ) :
    forceTaylorParCorr2 σ₁ σ₂ =
      1 - (1 / 2 : ℝ) * σ₁ + (1 / 2 : ℝ) * σ₂ + (3 / 8 : ℝ) * σ₁ ^ 2 -
        (1 / 4 : ℝ) * σ₁ * σ₂ + (3 / 8 : ℝ) * σ₂ ^ 2 := by rfl
@[simp, grind =] theorem forceTaylorParCorr2_apply (σ₁ σ₂ : ℝ) :
    forceTaylorParCorr2 σ₁ σ₂ =
      1 - (1 / 2 : ℝ) * σ₁ + (1 / 2 : ℝ) * σ₂ + (3 / 8 : ℝ) * σ₁ ^ 2 -
        (1 / 4 : ℝ) * σ₁ * σ₂ + (3 / 8 : ℝ) * σ₂ ^ 2 := by rfl

/-- Paper's Eq. (3.14) perpendicular 2nd-order Taylor polynomial of `(1 + σ₁)^(-1/2) (1 - σ₂)^2`.
-/
def forceTaylorPerpPaper (σ₁ σ₂ : ℝ) : ℝ :=
  1 - (1 / 2 : ℝ) * σ₁ - 2 * σ₂ + (3 / 8 : ℝ) * σ₁ ^ 2 + σ₁ * σ₂ + σ₂ ^ 2
theorem forceTaylorPerpPaper_def (σ₁ σ₂ : ℝ) :
    forceTaylorPerpPaper σ₁ σ₂ =
      1 - (1 / 2 : ℝ) * σ₁ - 2 * σ₂ + (3 / 8 : ℝ) * σ₁ ^ 2 + σ₁ * σ₂ + σ₂ ^ 2 := by rfl
@[simp, grind =] theorem forceTaylorPerpPaper_apply (σ₁ σ₂ : ℝ) :
    forceTaylorPerpPaper σ₁ σ₂ =
      1 - (1 / 2 : ℝ) * σ₁ - 2 * σ₂ + (3 / 8 : ℝ) * σ₁ ^ 2 + σ₁ * σ₂ + σ₂ ^ 2 := by rfl

/-- Exact 2nd-order Taylor polynomial of `(1 + σ₁)^(-1/2) (1 - σ₂)`. -/
def forceTaylorPerpCorr2 (σ₁ σ₂ : ℝ) : ℝ :=
  1 - (1 / 2 : ℝ) * σ₁ - σ₂ + (3 / 8 : ℝ) * σ₁ ^ 2 + (1 / 2 : ℝ) * σ₁ * σ₂
theorem forceTaylorPerpCorr2_def (σ₁ σ₂ : ℝ) :
    forceTaylorPerpCorr2 σ₁ σ₂ =
      1 - (1 / 2 : ℝ) * σ₁ - σ₂ + (3 / 8 : ℝ) * σ₁ ^ 2 + (1 / 2 : ℝ) * σ₁ * σ₂ := by rfl
@[simp, grind =] theorem forceTaylorPerpCorr2_apply (σ₁ σ₂ : ℝ) :
    forceTaylorPerpCorr2 σ₁ σ₂ =
      1 - (1 / 2 : ℝ) * σ₁ - σ₂ + (3 / 8 : ℝ) * σ₁ ^ 2 + (1 / 2 : ℝ) * σ₁ * σ₂ := by rfl

/-- Erratum #3(a): discrepancy `(1/2) σ₁ σ₂` between Eq. (3.13) `forceTaylorParPaper` and the
exact 2nd-order Taylor expansion `forceTaylorParExact2`. -/
theorem forceTaylorParPaper_sub_exact2 (σ₁ σ₂ : ℝ) :
    forceTaylorParPaper σ₁ σ₂ - forceTaylorParExact2 σ₁ σ₂ = (1 / 2 : ℝ) * σ₁ * σ₂ := by
  rw [forceTaylorParPaper_apply, forceTaylorParExact2_apply]; ring

/-- Difference between Eq. (3.13) and Eq. (3.14), matching the paper's `σ₂ (3 - σ₁)` factor. -/
theorem forceTaylorParPaper_sub_perpPaper (σ₁ σ₂ : ℝ) :
    forceTaylorParPaper σ₁ σ₂ - forceTaylorPerpPaper σ₁ σ₂ = σ₂ * (3 - σ₁) := by
  rw [forceTaylorParPaper_apply, forceTaylorPerpPaper_apply]; ring

/-- Difference between the exact 2nd-order parallel Taylor polynomial and Eq. (3.14):
`(3/2) σ₂ (2 - σ₁)`. -/
theorem forceTaylorParExact2_sub_perpPaper (σ₁ σ₂ : ℝ) :
    forceTaylorParExact2 σ₁ σ₂ - forceTaylorPerpPaper σ₁ σ₂ = (3 / 2 : ℝ) * σ₂ * (2 - σ₁) := by
  rw [forceTaylorParExact2_apply, forceTaylorPerpPaper_apply]; ring

/-- Difference between the operator-consistent 2nd-order parallel and perpendicular Taylor
polynomials. -/
theorem forceTaylorParCorr2_sub_perpCorr2 (σ₁ σ₂ : ℝ) :
    forceTaylorParCorr2 σ₁ σ₂ - forceTaylorPerpCorr2 σ₁ σ₂ =
      (3 / 2 : ℝ) * σ₂ - (3 / 4 : ℝ) * σ₁ * σ₂ + (3 / 8 : ℝ) * σ₂ ^ 2 := by
  rw [forceTaylorParCorr2_apply, forceTaylorPerpCorr2_apply]; ring

private lemma abs_rpow_neg_half_one_add_sub_taylor {x : ℝ} (hx : |x| < 1) :
    |(1 + x) ^ (-1 / 2 : ℝ) - (1 - (1 / 2 : ℝ) * x + (3 / 8 : ℝ) * x ^ 2)| ≤
      (6 / 5 : ℝ) * |x| ^ 3 / (1 - |x|) := by
  set y : ℝ := (1 + x) ^ (-1 / 2 : ℝ)
  set P : ℝ := 1 - (1 / 2 : ℝ) * x + (3 / 8 : ℝ) * x ^ 2
  have h1x : 0 < 1 + x := by linarith [(abs_lt.mp hx).1]
  have hy_pos : 0 < y := Real.rpow_pos_of_pos h1x _
  have hP_ge : (5 / 6 : ℝ) ≤ P := by
    have hsq : 0 ≤ (x - 2 / 3) ^ 2 := sq_nonneg _
    dsimp [P]; linarith
  have hsum_ge : (5 / 6 : ℝ) ≤ y + P := by linarith
  have hy2 : y ^ 2 = (1 + x)⁻¹ := by
    dsimp [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1x.le]
    norm_num
    exact Real.rpow_neg_one (1 + x)
  have hdiff_sq : y ^ 2 - P ^ 2 = -(x ^ 3 * (40 - 15 * x + 9 * x ^ 2) / (64 * (1 + x))) := by
    rw [hy2]; dsimp [P]; field_simp [h1x.ne']; ring
  have hpoly_le : |40 - 15 * x + 9 * x ^ 2| ≤ 64 := by
    have h1 : |40 - 15 * x + 9 * x ^ 2| ≤ |(40 : ℝ)| + |15 * x| + |9 * x ^ 2| :=
      calc |40 - 15 * x + 9 * x ^ 2|
          ≤ |40 - 15 * x| + |9 * x ^ 2| := abs_add_le _ _
        _ ≤ (|(40 : ℝ)| + |15 * x|) + |9 * x ^ 2| := add_le_add (abs_sub _ _) le_rfl
        _ = |(40 : ℝ)| + |15 * x| + |9 * x ^ 2| := by ring
    have hx_le : |x| ≤ 1 := hx.le
    have hx2_le : |x| ^ 2 ≤ 1 := by nlinarith [abs_nonneg x]
    have hnum : |(40 : ℝ)| + |15 * x| + |9 * x ^ 2| = 40 + 15 * |x| + 9 * |x| ^ 2 := by
      simp only [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 40),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 15), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9)]
    linarith
  have h1x_ge : 1 - |x| ≤ 1 + x := by linarith [neg_abs_le x]
  have hden_pos : 0 < 1 - |x| := sub_pos.mpr hx
  have hsq_bd : |y ^ 2 - P ^ 2| ≤ |x| ^ 3 / (1 - |x|) := by
    rw [hdiff_sq, abs_neg, abs_div, abs_mul, abs_pow, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 64), abs_of_pos h1x]
    have hnum_le : |x| ^ 3 * |40 - 15 * x + 9 * x ^ 2| ≤ |x| ^ 3 * 64 :=
      mul_le_mul_of_nonneg_left hpoly_le (pow_nonneg (abs_nonneg x) 3)
    have hden_le : 64 * (1 - |x|) ≤ 64 * (1 + x) := by linarith
    calc |x| ^ 3 * |40 - 15 * x + 9 * x ^ 2| / (64 * (1 + x))
        ≤ (|x| ^ 3 * 64) / (64 * (1 + x)) := div_le_div_of_nonneg_right hnum_le (by positivity)
      _ ≤ (|x| ^ 3 * 64) / (64 * (1 - |x|)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
      _ = |x| ^ 3 / (1 - |x|) := by field_simp [hden_pos.ne']
  have hprod : |y - P| * (y + P) = |y ^ 2 - P ^ 2| := by
    rw [← abs_of_pos (by linarith : 0 < y + P), ← abs_mul]
    congr 1; ring
  have hstep : (5 / 6 : ℝ) * |y - P| ≤ |x| ^ 3 / (1 - |x|) := by
    calc (5 / 6 : ℝ) * |y - P| ≤ (y + P) * |y - P| :=
          mul_le_mul_of_nonneg_right hsum_ge (abs_nonneg _)
      _ = |y - P| * (y + P) := by ring
      _ = |y ^ 2 - P ^ 2| := hprod
      _ ≤ |x| ^ 3 / (1 - |x|) := hsq_bd
  calc |y - P| = (6 / 5 : ℝ) * ((5 / 6 : ℝ) * |y - P|) := by ring
    _ ≤ (6 / 5 : ℝ) * (|x| ^ 3 / (1 - |x|)) := mul_le_mul_of_nonneg_left hstep (by norm_num)
    _ = (6 / 5 : ℝ) * |x| ^ 3 / (1 - |x|) := by ring

private lemma abs_rpow_neg_half_one_add_sub_taylor_half {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |(1 + x) ^ (-1 / 2 : ℝ) - (1 - (1 / 2 : ℝ) * x + (3 / 8 : ℝ) * x ^ 2)| ≤
      (12 / 5 : ℝ) * |x| ^ 3 := by
  have h := abs_rpow_neg_half_one_add_sub_taylor (lt_of_le_of_lt hx (by norm_num))
  have hden : (1 / 2 : ℝ) ≤ 1 - |x| := by linarith
  calc |(1 + x) ^ (-1 / 2 : ℝ) - (1 - (1 / 2 : ℝ) * x + (3 / 8 : ℝ) * x ^ 2)|
      ≤ (6 / 5 : ℝ) * |x| ^ 3 / (1 - |x|) := h
    _ ≤ (6 / 5 : ℝ) * |x| ^ 3 / (1 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
    _ = (12 / 5 : ℝ) * |x| ^ 3 := by ring

private lemma abs_rpow_neg_half_one_sub_sub_taylor_half {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |(1 - x) ^ (-1 / 2 : ℝ) - (1 + (1 / 2 : ℝ) * x + (3 / 8 : ℝ) * x ^ 2)| ≤
      (12 / 5 : ℝ) * |x| ^ 3 := by
  have h := abs_rpow_neg_half_one_add_sub_taylor_half (x := -x) (by rw [abs_neg]; exact hx)
  simpa [sub_eq_add_neg, abs_neg] using h

private lemma abs_inv_one_sub_sub_taylor_half {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |(1 - x)⁻¹ - (1 + x + x ^ 2)| ≤ 2 * |x| ^ 3 := by
  have hx1 : |x| < 1 := lt_of_le_of_lt hx (by norm_num)
  have h1x : 0 < 1 - x := by linarith [(abs_lt.mp hx1).2]
  have halg : (1 - x)⁻¹ - (1 + x + x ^ 2) = x ^ 3 / (1 - x) := by field_simp [h1x.ne']; ring
  have hden : (1 / 2 : ℝ) ≤ 1 - x := by linarith [(abs_le.mp hx).2]
  rw [halg, abs_div, abs_pow, abs_of_pos h1x]
  calc |x| ^ 3 / (1 - x) ≤ |x| ^ 3 / (1 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
    _ = 2 * |x| ^ 3 := by ring

private lemma abs_quad_taylor_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |1 - (1 / 2 : ℝ) * x + (3 / 8 : ℝ) * x ^ 2| ≤ 3 / 2 := by
  have h1 : |1 - (1 / 2 : ℝ) * x + (3 / 8 : ℝ) * x ^ 2| ≤
      1 + (1 / 2 : ℝ) * |x| + (3 / 8 : ℝ) * |x| ^ 2 := by
    calc |1 - (1 / 2 : ℝ) * x + (3 / 8 : ℝ) * x ^ 2|
        ≤ |1 - (1 / 2 : ℝ) * x| + |(3 / 8 : ℝ) * x ^ 2| := abs_add_le _ _
      _ ≤ (|(1 : ℝ)| + |(1 / 2 : ℝ) * x|) + |(3 / 8 : ℝ) * x ^ 2| :=
          add_le_add (abs_sub _ _) le_rfl
      _ = 1 + (1 / 2 : ℝ) * |x| + (3 / 8 : ℝ) * |x| ^ 2 := by
          simp only [abs_mul, abs_pow, abs_one, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8)]
  nlinarith [abs_nonneg x]

private lemma sq_mul_le_cube_add_cube {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ^ 2 * v ≤ u ^ 3 + v ^ 3 := by
  by_cases huv : u ≤ v
  · calc u ^ 2 * v ≤ v ^ 2 * v := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu huv 2) hv
      _ = v ^ 3 := by ring
      _ ≤ u ^ 3 + v ^ 3 := le_add_of_nonneg_left (pow_nonneg hu 3)
  · push Not at huv
    calc u ^ 2 * v ≤ u ^ 2 * u := mul_le_mul_of_nonneg_left huv.le (sq_nonneg u)
      _ = u ^ 3 := by ring
      _ ≤ u ^ 3 + v ^ 3 := le_add_of_nonneg_right (pow_nonneg hv 3)

private lemma mul_sq_le_cube_add_cube {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u * v ^ 2 ≤ u ^ 3 + v ^ 3 := by
  simpa [mul_comm, add_comm] using sq_mul_le_cube_add_cube hv hu

private lemma sq_mul_sq_le_cube_add_cube {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    u ^ 2 * v ^ 2 ≤ u ^ 3 + v ^ 3 := by
  calc u ^ 2 * v ^ 2 = u ^ 2 * (v * v) := by ring
    _ ≤ u ^ 2 * (v * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv1 hv) (sq_nonneg u)
    _ = u ^ 2 * v := by ring
    _ ≤ u ^ 3 + v ^ 3 := sq_mul_le_cube_add_cube hu hv

private lemma abs_taylor_cross_bound {σ₁ σ₂ : ℝ} (hσ₂ : |σ₂| ≤ 1) (s₁ s₂ s₃ : ℝ) :
    |s₁ * σ₁ * σ₂ ^ 2 + s₂ * σ₁ ^ 2 * σ₂ + s₃ * σ₁ ^ 2 * σ₂ ^ 2| ≤
      (|s₁| + |s₂| + |s₃|) * (|σ₁| ^ 3 + |σ₂| ^ 3) := by
  have hc1 := mul_sq_le_cube_add_cube (abs_nonneg σ₁) (abs_nonneg σ₂)
  have hc2 := sq_mul_le_cube_add_cube (abs_nonneg σ₁) (abs_nonneg σ₂)
  have hc3 := sq_mul_sq_le_cube_add_cube (abs_nonneg σ₁) (abs_nonneg σ₂) hσ₂
  calc |s₁ * σ₁ * σ₂ ^ 2 + s₂ * σ₁ ^ 2 * σ₂ + s₃ * σ₁ ^ 2 * σ₂ ^ 2|
      ≤ (|s₁ * σ₁ * σ₂ ^ 2| + |s₂ * σ₁ ^ 2 * σ₂|) + |s₃ * σ₁ ^ 2 * σ₂ ^ 2| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = |s₁| * (|σ₁| * |σ₂| ^ 2) + |s₂| * (|σ₁| ^ 2 * |σ₂|) +
          |s₃| * (|σ₁| ^ 2 * |σ₂| ^ 2) := by
        simp only [abs_mul, abs_pow]; ring
    _ ≤ |s₁| * (|σ₁| ^ 3 + |σ₂| ^ 3) + |s₂| * (|σ₁| ^ 3 + |σ₂| ^ 3) +
          |s₃| * (|σ₁| ^ 3 + |σ₂| ^ 3) := by gcongr
    _ = (|s₁| + |s₂| + |s₃|) * (|σ₁| ^ 3 + |σ₂| ^ 3) := by ring

/-- Cubic remainder bound `O(|σ₁|^3 + |σ₂|^3)` for the exact parallel prefactor
`(1 + σ₁)^(-1/2) / (1 - σ₂)` vs. `forceTaylorParExact2 σ₁ σ₂` on `|σ₁|, |σ₂| ≤ 1/2`. -/
theorem abs_parPaperFactor_sub_taylorExact2 {σ₁ σ₂ : ℝ}
    (hσ₁ : |σ₁| ≤ 1 / 2) (hσ₂ : |σ₂| ≤ 1 / 2) :
    |(1 + σ₁) ^ (-1 / 2 : ℝ) / (1 - σ₂) - forceTaylorParExact2 σ₁ σ₂| ≤
      7 * (|σ₁| ^ 3 + |σ₂| ^ 3) := by
  set A : ℝ := (1 + σ₁) ^ (-1 / 2 : ℝ)
  set PA : ℝ := 1 - (1 / 2 : ℝ) * σ₁ + (3 / 8 : ℝ) * σ₁ ^ 2
  set B : ℝ := (1 - σ₂)⁻¹
  set PB : ℝ := 1 + σ₂ + σ₂ ^ 2
  have hA_err := abs_rpow_neg_half_one_add_sub_taylor_half hσ₁
  have hB_err := abs_inv_one_sub_sub_taylor_half hσ₂
  have hPA_abs := abs_quad_taylor_le hσ₁
  have hB_abs : |B| ≤ 2 := by
    have h12 : (1 / 2 : ℝ) ≤ 1 - σ₂ := by linarith [(abs_le.mp hσ₂).2]
    rw [show B = (1 - σ₂)⁻¹ by rfl, abs_inv, abs_of_pos (by linarith)]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hcross : |PA * PB - forceTaylorParExact2 σ₁ σ₂| ≤
      (5 / 4 : ℝ) * (|σ₁| ^ 3 + |σ₂| ^ 3) := by
    rw [show PA * PB - forceTaylorParExact2 σ₁ σ₂ =
        -(1 / 2 * σ₁ * σ₂ ^ 2) + (3 / 8 : ℝ) * σ₁ ^ 2 * σ₂ +
          (3 / 8 : ℝ) * σ₁ ^ 2 * σ₂ ^ 2 by dsimp [PA, PB]; rw [forceTaylorParExact2_apply]; ring]
    have hbd := abs_taylor_cross_bound (σ₁ := σ₁) (by linarith : |σ₂| ≤ 1)
      (-(1 / 2)) (3 / 8) (3 / 8)
    norm_num at hbd; exact hbd
  have hsplit : A / (1 - σ₂) - forceTaylorParExact2 σ₁ σ₂ =
      (A - PA) * B + PA * (B - PB) + (PA * PB - forceTaylorParExact2 σ₁ σ₂) := by
    dsimp [B]; rw [div_eq_mul_inv]; ring
  rw [show (1 + σ₁) ^ (-1 / 2 : ℝ) / (1 - σ₂) = A / (1 - σ₂) by rfl, hsplit]
  have ht1 : |(A - PA) * B| ≤ (24 / 5 : ℝ) * |σ₁| ^ 3 := by
    rw [abs_mul]; exact (mul_le_mul hA_err hB_abs (abs_nonneg B) (by positivity)).trans_eq (by ring)
  have ht2 : |PA * (B - PB)| ≤ 3 * |σ₂| ^ 3 := by
    rw [abs_mul]
    exact (mul_le_mul hPA_abs hB_err (abs_nonneg _) (by positivity)).trans_eq (by ring)
  calc |(A - PA) * B + PA * (B - PB) + (PA * PB - forceTaylorParExact2 σ₁ σ₂)|
      ≤ (|(A - PA) * B| + |PA * (B - PB)|) + |PA * PB - forceTaylorParExact2 σ₁ σ₂| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 7 * (|σ₁| ^ 3 + |σ₂| ^ 3) := by
        linarith [pow_nonneg (abs_nonneg σ₁) 3, pow_nonneg (abs_nonneg σ₂) 3]

/-- Cubic remainder bound `O(|σ₁|^3 + |σ₂|^3)` for the operator-consistent parallel prefactor
`(1 + σ₁)^(-1/2) / √(1 - σ₂)` vs. `forceTaylorParCorr2 σ₁ σ₂` on `|σ₁|, |σ₂| ≤ 1/2`. -/
theorem abs_parCorrFactor_sub_taylorCorr2 {σ₁ σ₂ : ℝ}
    (hσ₁ : |σ₁| ≤ 1 / 2) (hσ₂ : |σ₂| ≤ 1 / 2) :
    |(1 + σ₁) ^ (-1 / 2 : ℝ) / Real.sqrt (1 - σ₂) - forceTaylorParCorr2 σ₁ σ₂| ≤
      5 * (|σ₁| ^ 3 + |σ₂| ^ 3) := by
  set A : ℝ := (1 + σ₁) ^ (-1 / 2 : ℝ)
  set PA : ℝ := 1 - (1 / 2 : ℝ) * σ₁ + (3 / 8 : ℝ) * σ₁ ^ 2
  set B : ℝ := (1 - σ₂) ^ (-1 / 2 : ℝ)
  set PB : ℝ := 1 + (1 / 2 : ℝ) * σ₂ + (3 / 8 : ℝ) * σ₂ ^ 2
  have h1s2 : 0 < 1 - σ₂ := by linarith [(abs_le.mp hσ₂).2]
  have hB_eq : (Real.sqrt (1 - σ₂))⁻¹ = B := by
    dsimp [B]; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1s2.le]; norm_num
  have hA_err := abs_rpow_neg_half_one_add_sub_taylor_half hσ₁
  have hB_err := abs_rpow_neg_half_one_sub_sub_taylor_half hσ₂
  have hPA_abs := abs_quad_taylor_le hσ₁
  have hB_abs : |B| ≤ 3 / 2 := by
    have hB_pos : 0 < B := Real.rpow_pos_of_pos h1s2 _
    have hB2 : B ^ 2 ≤ 2 := by
      rw [← hB_eq, inv_pow, Real.sq_sqrt h1s2.le]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith [(abs_le.mp hσ₂).2])
    rw [abs_of_pos hB_pos]; nlinarith
  have hcross : |PA * PB - forceTaylorParCorr2 σ₁ σ₂| ≤ |σ₁| ^ 3 + |σ₂| ^ 3 := by
    rw [show PA * PB - forceTaylorParCorr2 σ₁ σ₂ =
        -(3 / 16 * σ₁ * σ₂ ^ 2) + (3 / 16 : ℝ) * σ₁ ^ 2 * σ₂ +
          (9 / 64 : ℝ) * σ₁ ^ 2 * σ₂ ^ 2 by dsimp [PA, PB]; rw [forceTaylorParCorr2_apply]; ring]
    have hbd := abs_taylor_cross_bound (σ₁ := σ₁) (by linarith : |σ₂| ≤ 1)
      (-(3 / 16)) (3 / 16) (9 / 64)
    norm_num at hbd
    linarith [hbd, pow_nonneg (abs_nonneg σ₁) 3, pow_nonneg (abs_nonneg σ₂) 3]
  have hsplit : A / Real.sqrt (1 - σ₂) - forceTaylorParCorr2 σ₁ σ₂ =
      (A - PA) * B + PA * (B - PB) + (PA * PB - forceTaylorParCorr2 σ₁ σ₂) := by
    rw [div_eq_mul_inv, hB_eq]; ring
  rw [show (1 + σ₁) ^ (-1 / 2 : ℝ) / Real.sqrt (1 - σ₂) = A / Real.sqrt (1 - σ₂) by rfl, hsplit]
  have ht1 : |(A - PA) * B| ≤ (18 / 5 : ℝ) * |σ₁| ^ 3 := by
    rw [abs_mul]
    exact (mul_le_mul hA_err hB_abs (abs_nonneg B) (by positivity)).trans_eq (by ring)
  have ht2 : |PA * (B - PB)| ≤ (18 / 5 : ℝ) * |σ₂| ^ 3 := by
    rw [abs_mul]
    exact (mul_le_mul hPA_abs hB_err (abs_nonneg _) (by positivity)).trans_eq (by ring)
  calc |(A - PA) * B + PA * (B - PB) + (PA * PB - forceTaylorParCorr2 σ₁ σ₂)|
      ≤ (|(A - PA) * B| + |PA * (B - PB)|) + |PA * PB - forceTaylorParCorr2 σ₁ σ₂| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 5 * (|σ₁| ^ 3 + |σ₂| ^ 3) := by
        linarith [pow_nonneg (abs_nonneg σ₁) 3, pow_nonneg (abs_nonneg σ₂) 3]

/-- Cubic remainder bound `O(|σ₁|^3 + |σ₂|^3)` for the paper's perpendicular prefactor
`(1 + σ₁)^(-1/2) (1 - σ₂)^2` vs. Eq. (3.14) `forceTaylorPerpPaper σ₁ σ₂` on
`|σ₁|, |σ₂| ≤ 1/2`. -/
theorem abs_perpPaperFactor_sub_taylor {σ₁ σ₂ : ℝ} (hσ₁ : |σ₁| ≤ 1 / 2) (hσ₂ : |σ₂| ≤ 1 / 2) :
    |(1 + σ₁) ^ (-1 / 2 : ℝ) * (1 - σ₂) ^ 2 - forceTaylorPerpPaper σ₁ σ₂| ≤
      8 * (|σ₁| ^ 3 + |σ₂| ^ 3) := by
  set A : ℝ := (1 + σ₁) ^ (-1 / 2 : ℝ)
  set PA : ℝ := 1 - (1 / 2 : ℝ) * σ₁ + (3 / 8 : ℝ) * σ₁ ^ 2
  have hA_err := abs_rpow_neg_half_one_add_sub_taylor_half hσ₁
  have hB_abs : |(1 - σ₂) ^ 2| ≤ 9 / 4 := by
    have h12 : |1 - σ₂| ≤ 3 / 2 := (abs_sub 1 σ₂).trans (by norm_num; linarith)
    rw [abs_pow]; nlinarith [abs_nonneg (1 - σ₂)]
  have hcross : |PA * (1 - σ₂) ^ 2 - forceTaylorPerpPaper σ₁ σ₂| ≤
      (13 / 8 : ℝ) * (|σ₁| ^ 3 + |σ₂| ^ 3) := by
    rw [show PA * (1 - σ₂) ^ 2 - forceTaylorPerpPaper σ₁ σ₂ =
        -(1 / 2 * σ₁ * σ₂ ^ 2) + -(3 / 4 * σ₁ ^ 2 * σ₂) +
          (3 / 8 : ℝ) * σ₁ ^ 2 * σ₂ ^ 2 by dsimp [PA]; rw [forceTaylorPerpPaper_apply]; ring]
    have hbd := abs_taylor_cross_bound (σ₁ := σ₁) (by linarith : |σ₂| ≤ 1)
      (-(1 / 2)) (-(3 / 4)) (3 / 8)
    norm_num at hbd; exact hbd
  have hsplit : A * (1 - σ₂) ^ 2 - forceTaylorPerpPaper σ₁ σ₂ =
      (A - PA) * (1 - σ₂) ^ 2 + (PA * (1 - σ₂) ^ 2 - forceTaylorPerpPaper σ₁ σ₂) := by ring
  rw [show (1 + σ₁) ^ (-1 / 2 : ℝ) * (1 - σ₂) ^ 2 = A * (1 - σ₂) ^ 2 by rfl, hsplit]
  have ht1 : |(A - PA) * (1 - σ₂) ^ 2| ≤ (27 / 5 : ℝ) * |σ₁| ^ 3 := by
    rw [abs_mul]
    exact (mul_le_mul hA_err hB_abs (abs_nonneg _) (by positivity)).trans_eq (by ring)
  calc |(A - PA) * (1 - σ₂) ^ 2 + (PA * (1 - σ₂) ^ 2 - forceTaylorPerpPaper σ₁ σ₂)|
      ≤ |(A - PA) * (1 - σ₂) ^ 2| + |PA * (1 - σ₂) ^ 2 - forceTaylorPerpPaper σ₁ σ₂| :=
        abs_add_le _ _
    _ ≤ 8 * (|σ₁| ^ 3 + |σ₂| ^ 3) := by
        linarith [pow_nonneg (abs_nonneg σ₁) 3, pow_nonneg (abs_nonneg σ₂) 3]

/-- Cubic remainder bound `O(|σ₁|^3 + |σ₂|^3)` for the operator-consistent perpendicular
prefactor `(1 - σ₂) / (1 + σ₁)^(1/2)` vs. `forceTaylorPerpCorr2 σ₁ σ₂` on `|σ₁|, |σ₂| ≤ 1/2`. -/
theorem abs_perpCorrFactor_sub_taylorCorr2 {σ₁ σ₂ : ℝ}
    (hσ₁ : |σ₁| ≤ 1 / 2) (hσ₂ : |σ₂| ≤ 1 / 2) :
    |(1 - σ₂) / (1 + σ₁) ^ (1 / 2 : ℝ) - forceTaylorPerpCorr2 σ₁ σ₂| ≤
      4 * (|σ₁| ^ 3 + |σ₂| ^ 3) := by
  set A : ℝ := (1 + σ₁) ^ (-1 / 2 : ℝ)
  set PA : ℝ := 1 - (1 / 2 : ℝ) * σ₁ + (3 / 8 : ℝ) * σ₁ ^ 2
  have h1s1 : 0 < 1 + σ₁ := by linarith [(abs_le.mp hσ₁).1]
  have hA_eq : (1 - σ₂) / (1 + σ₁) ^ (1 / 2 : ℝ) = A * (1 - σ₂) := by
    rw [div_eq_mul_inv, ← rpow_neg_half_eq_inv_half h1s1]; ring
  have hA_err := abs_rpow_neg_half_one_add_sub_taylor_half hσ₁
  have hB_abs : |1 - σ₂| ≤ 3 / 2 := (abs_sub 1 σ₂).trans (by norm_num; linarith)
  have hcross : |PA * (1 - σ₂) - forceTaylorPerpCorr2 σ₁ σ₂| ≤
      (3 / 8 : ℝ) * (|σ₁| ^ 3 + |σ₂| ^ 3) := by
    rw [show PA * (1 - σ₂) - forceTaylorPerpCorr2 σ₁ σ₂ = -(3 / 8 : ℝ) * σ₁ ^ 2 * σ₂ by
      dsimp [PA]; rw [forceTaylorPerpCorr2_apply]; ring, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8), abs_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (sq_mul_le_cube_add_cube (abs_nonneg σ₁) (abs_nonneg σ₂))
      (by norm_num)
  have hsplit : A * (1 - σ₂) - forceTaylorPerpCorr2 σ₁ σ₂ =
      (A - PA) * (1 - σ₂) + (PA * (1 - σ₂) - forceTaylorPerpCorr2 σ₁ σ₂) := by ring
  rw [hA_eq, hsplit]
  have ht1 : |(A - PA) * (1 - σ₂)| ≤ (18 / 5 : ℝ) * |σ₁| ^ 3 := by
    rw [abs_mul]
    exact (mul_le_mul hA_err hB_abs (abs_nonneg _) (by positivity)).trans_eq (by ring)
  calc |(A - PA) * (1 - σ₂) + (PA * (1 - σ₂) - forceTaylorPerpCorr2 σ₁ σ₂)|
      ≤ |(A - PA) * (1 - σ₂)| + |PA * (1 - σ₂) - forceTaylorPerpCorr2 σ₁ σ₂| := abs_add_le _ _
    _ ≤ 4 * (|σ₁| ^ 3 + |σ₂| ^ 3) := by
        linarith [pow_nonneg (abs_nonneg σ₁) 3, pow_nonneg (abs_nonneg σ₂) 3]

/-- Full periodic Casimir force-density Taylor approximation of Eq. (3.13) (paper polynomial,
omitting `-(1/2) σ₁ σ₂` on the `a^-3` term). -/
def periodicForceApproxParPaper (σ₁ σ₂ a ε : ℝ) : ℝ :=
  -((riemannZeta 3).re / (8 * Real.pi * a ^ 3)) * forceTaylorParPaper σ₁ σ₂ -
    3 * (riemannZeta 3).re * ε ^ 2 / (8 * Real.pi * a ^ 5)
theorem periodicForceApproxParPaper_def (σ₁ σ₂ a ε : ℝ) :
    periodicForceApproxParPaper σ₁ σ₂ a ε = -((riemannZeta 3).re / (8 * Real.pi * a ^ 3)) *
      forceTaylorParPaper σ₁ σ₂ - 3 * (riemannZeta 3).re * ε ^ 2 / (8 * Real.pi * a ^ 5) := by rfl
@[simp, grind =] theorem periodicForceApproxParPaper_apply (σ₁ σ₂ a ε : ℝ) :
    periodicForceApproxParPaper σ₁ σ₂ a ε = -((riemannZeta 3).re / (8 * Real.pi * a ^ 3)) *
      forceTaylorParPaper σ₁ σ₂ - 3 * (riemannZeta 3).re * ε ^ 2 / (8 * Real.pi * a ^ 5) := by rfl

/-- Full periodic parallel Casimir force-density approximation using `forceTaylorParExact2` on
`a^-3` and decoupling `σ₁, σ₂` from `ε^2 / a^5`. -/
def periodicForceApproxParExact2 (σ₁ σ₂ a ε : ℝ) : ℝ :=
  -((riemannZeta 3).re / (8 * Real.pi * a ^ 3)) * forceTaylorParExact2 σ₁ σ₂ -
    3 * (riemannZeta 3).re * ε ^ 2 / (8 * Real.pi * a ^ 5)
theorem periodicForceApproxParExact2_def (σ₁ σ₂ a ε : ℝ) :
    periodicForceApproxParExact2 σ₁ σ₂ a ε = -((riemannZeta 3).re / (8 * Real.pi * a ^ 3)) *
      forceTaylorParExact2 σ₁ σ₂ - 3 * (riemannZeta 3).re * ε ^ 2 / (8 * Real.pi * a ^ 5) := by rfl
@[simp, grind =] theorem periodicForceApproxParExact2_apply (σ₁ σ₂ a ε : ℝ) :
    periodicForceApproxParExact2 σ₁ σ₂ a ε = -((riemannZeta 3).re / (8 * Real.pi * a ^ 3)) *
      forceTaylorParExact2 σ₁ σ₂ - 3 * (riemannZeta 3).re * ε ^ 2 / (8 * Real.pi * a ^ 5) := by rfl

/-- Full periodic parallel Casimir force-density approximation for the operator-consistent
`(1 - σ₂)` formulation. -/
def periodicForceApproxParCorr2 (σ₁ σ₂ a ε : ℝ) : ℝ :=
  -((riemannZeta 3).re / (8 * Real.pi * a ^ 3)) * forceTaylorParCorr2 σ₁ σ₂ -
    3 * (riemannZeta 3).re * ε ^ 2 / (8 * Real.pi * a ^ 5)
theorem periodicForceApproxParCorr2_def (σ₁ σ₂ a ε : ℝ) :
    periodicForceApproxParCorr2 σ₁ σ₂ a ε = -((riemannZeta 3).re / (8 * Real.pi * a ^ 3)) *
      forceTaylorParCorr2 σ₁ σ₂ - 3 * (riemannZeta 3).re * ε ^ 2 / (8 * Real.pi * a ^ 5) := by rfl
@[simp, grind =] theorem periodicForceApproxParCorr2_apply (σ₁ σ₂ a ε : ℝ) :
    periodicForceApproxParCorr2 σ₁ σ₂ a ε = -((riemannZeta 3).re / (8 * Real.pi * a ^ 3)) *
      forceTaylorParCorr2 σ₁ σ₂ - 3 * (riemannZeta 3).re * ε ^ 2 / (8 * Real.pi * a ^ 5) := by rfl

/-- Full periodic perpendicular Casimir force-density Taylor approximation of Eq. (3.14). -/
def periodicForceApproxPerpPaper (σ₁ σ₂ a ε : ℝ) : ℝ :=
  -((riemannZeta 3).re / (8 * Real.pi * a ^ 3)) * forceTaylorPerpPaper σ₁ σ₂ -
    3 * (riemannZeta 3).re * ε ^ 2 / (8 * Real.pi * a ^ 5)
theorem periodicForceApproxPerpPaper_def (σ₁ σ₂ a ε : ℝ) :
    periodicForceApproxPerpPaper σ₁ σ₂ a ε = -((riemannZeta 3).re / (8 * Real.pi * a ^ 3)) *
      forceTaylorPerpPaper σ₁ σ₂ - 3 * (riemannZeta 3).re * ε ^ 2 / (8 * Real.pi * a ^ 5) := by rfl
@[simp, grind =] theorem periodicForceApproxPerpPaper_apply (σ₁ σ₂ a ε : ℝ) :
    periodicForceApproxPerpPaper σ₁ σ₂ a ε = -((riemannZeta 3).re / (8 * Real.pi * a ^ 3)) *
      forceTaylorPerpPaper σ₁ σ₂ - 3 * (riemannZeta 3).re * ε ^ 2 / (8 * Real.pi * a ^ 5) := by rfl

/-- Full periodic perpendicular Casimir force-density approximation for the operator-consistent
`(1 - σ₂)` formulation. -/
def periodicForceApproxPerpCorr2 (σ₁ σ₂ a ε : ℝ) : ℝ :=
  -((riemannZeta 3).re / (8 * Real.pi * a ^ 3)) * forceTaylorPerpCorr2 σ₁ σ₂ -
    3 * (riemannZeta 3).re * ε ^ 2 / (8 * Real.pi * a ^ 5)
theorem periodicForceApproxPerpCorr2_def (σ₁ σ₂ a ε : ℝ) :
    periodicForceApproxPerpCorr2 σ₁ σ₂ a ε = -((riemannZeta 3).re / (8 * Real.pi * a ^ 3)) *
      forceTaylorPerpCorr2 σ₁ σ₂ - 3 * (riemannZeta 3).re * ε ^ 2 / (8 * Real.pi * a ^ 5) := by rfl
@[simp, grind =] theorem periodicForceApproxPerpCorr2_apply (σ₁ σ₂ a ε : ℝ) :
    periodicForceApproxPerpCorr2 σ₁ σ₂ a ε = -((riemannZeta 3).re / (8 * Real.pi * a ^ 3)) *
      forceTaylorPerpCorr2 σ₁ σ₂ - 3 * (riemannZeta 3).re * ε ^ 2 / (8 * Real.pi * a ^ 5) := by rfl

/-- Difference between Eq. (3.14) and Eq. (3.13), canceling `ε^2 / a^5` to yield `σ₂ (3 - σ₁)`.
-/
theorem periodicForceApproxPerpPaper_sub_parPaper (σ₁ σ₂ a ε : ℝ) :
    periodicForceApproxPerpPaper σ₁ σ₂ a ε - periodicForceApproxParPaper σ₁ σ₂ a ε =
      ((riemannZeta 3).re / (8 * Real.pi * a ^ 3)) * (σ₂ * (3 - σ₁)) := by
  simp only [periodicForceApproxPerpPaper_apply, periodicForceApproxParPaper_apply]
  linear_combination ((riemannZeta 3).re / (8 * Real.pi * a ^ 3)) *
    forceTaylorParPaper_sub_perpPaper σ₁ σ₂

/-- Difference between Eq. (3.14) and `periodicForceApproxParExact2`, canceling `ε^2 / a^5`. -/
theorem periodicForceApproxPerpPaper_sub_parExact2 (σ₁ σ₂ a ε : ℝ) :
    periodicForceApproxPerpPaper σ₁ σ₂ a ε - periodicForceApproxParExact2 σ₁ σ₂ a ε =
      ((riemannZeta 3).re / (8 * Real.pi * a ^ 3)) * ((3 / 2 : ℝ) * σ₂ * (2 - σ₁)) := by
  simp only [periodicForceApproxPerpPaper_apply, periodicForceApproxParExact2_apply]
  linear_combination ((riemannZeta 3).re / (8 * Real.pi * a ^ 3)) *
    forceTaylorParExact2_sub_perpPaper σ₁ σ₂

/-- Difference between operator-consistent periodic force-density approximations. -/
theorem periodicForceApproxPerpCorr2_sub_parCorr2 (σ₁ σ₂ a ε : ℝ) :
    periodicForceApproxPerpCorr2 σ₁ σ₂ a ε - periodicForceApproxParCorr2 σ₁ σ₂ a ε =
      ((riemannZeta 3).re / (8 * Real.pi * a ^ 3)) *
        ((3 / 2 : ℝ) * σ₂ - (3 / 4 : ℝ) * σ₁ * σ₂ + (3 / 8 : ℝ) * σ₂ ^ 2) := by
  simp only [periodicForceApproxPerpCorr2_apply, periodicForceApproxParCorr2_apply]
  linear_combination ((riemannZeta 3).re / (8 * Real.pi * a ^ 3)) *
    forceTaylorParCorr2_sub_perpCorr2 σ₁ σ₂

private lemma abs_rpow_neg_half_one_add_sub_one {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |(1 + x) ^ (-1 / 2 : ℝ) - 1| ≤ 2 * |x| := by
  have h3 := abs_rpow_neg_half_one_add_sub_taylor_half hx
  have hx2 : |x| ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg x]
  have h1 : |-(1 / 2 : ℝ) * x + (3 / 8 : ℝ) * x ^ 2| ≤ (11 / 16 : ℝ) * |x| := by
    calc |-(1 / 2 : ℝ) * x + (3 / 8 : ℝ) * x ^ 2|
        ≤ |-(1 / 2 : ℝ) * x| + |(3 / 8 : ℝ) * x ^ 2| := abs_add_le _ _
      _ = (1 / 2 : ℝ) * |x| + (3 / 8 : ℝ) * (|x| * |x|) := by
          simp only [abs_mul, abs_neg, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8)]; ring
      _ ≤ (1 / 2 : ℝ) * |x| + (3 / 8 : ℝ) * ((1 / 2 : ℝ) * |x|) := by gcongr
      _ = (11 / 16 : ℝ) * |x| := by ring
  have h3lin : (12 / 5 : ℝ) * |x| ^ 3 ≤ (3 / 5 : ℝ) * |x| := by
    rw [show |x| ^ 3 = |x| ^ 2 * |x| by ring]; nlinarith [abs_nonneg x]
  have hsplit : (1 + x) ^ (-1 / 2 : ℝ) - 1 =
      ((1 + x) ^ (-1 / 2 : ℝ) - (1 - (1 / 2 : ℝ) * x + (3 / 8 : ℝ) * x ^ 2)) +
        (-(1 / 2 : ℝ) * x + (3 / 8 : ℝ) * x ^ 2) := by ring
  rw [hsplit]; exact (abs_add_le _ _).trans (by linarith [abs_nonneg x])

private lemma abs_mul_sub_one_le {a b ra rb bmax : ℝ} (ha : |a - 1| ≤ ra) (hb : |b - 1| ≤ rb)
    (hbm : |b| ≤ bmax) (hra : 0 ≤ ra) : |a * b - 1| ≤ ra * bmax + rb := by
  rw [show a * b - 1 = (a - 1) * b + (b - 1) by ring]
  calc |(a - 1) * b + (b - 1)| ≤ |a - 1| * |b| + |b - 1| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ ra * bmax + rb := add_le_add (mul_le_mul ha hbm (abs_nonneg _) hra) hb

private lemma abs_perpSec_sub_one {σ₁ σ₂ : ℝ} (hσ₁ : |σ₁| ≤ 1 / 2) (hσ₂ : |σ₂| ≤ 1 / 2) :
    |(1 - σ₂) / (1 + σ₁) ^ (1 / 2 : ℝ) - 1| ≤ 3 * (|σ₁| + |σ₂|) := by
  have h1s1 : 0 < 1 + σ₁ := by linarith [(abs_le.mp hσ₁).1]
  have hB : |1 - σ₂| ≤ 3 / 2 := (abs_sub 1 σ₂).trans (by norm_num; linarith)
  rw [div_eq_mul_inv, ← rpow_neg_half_eq_inv_half h1s1, mul_comm]
  have h := abs_mul_sub_one_le (abs_rpow_neg_half_one_add_sub_one hσ₁)
    (by simp : |(1 - σ₂) - 1| ≤ |σ₂|) hB (by positivity)
  linarith [abs_nonneg σ₂]

private lemma abs_periodicForce_sub_approx {a ε f₁ f₂ P σ₁ σ₂ c₁ c₂ : ℝ} (ha : 0 < a)
    (h₁ : |f₁ - P| ≤ c₁ * (|σ₁| ^ 3 + |σ₂| ^ 3)) (h₂ : |f₂ - 1| ≤ c₂ * (|σ₁| + |σ₂|)) :
    |-((riemannZeta 3).re / (8 * Real.pi)) * (f₁ / a ^ 3 + f₂ * (3 * ε ^ 2 / a ^ 5)) -
        (-((riemannZeta 3).re / (8 * Real.pi * a ^ 3)) * P -
          3 * (riemannZeta 3).re * ε ^ 2 / (8 * Real.pi * a ^ 5))| ≤
      ((riemannZeta 3).re / (8 * Real.pi)) *
        (c₁ * (|σ₁| ^ 3 + |σ₂| ^ 3) / a ^ 3 + (3 * c₂) * (|σ₁| + |σ₂|) * ε ^ 2 / a ^ 5) := by
  set C : ℝ := (riemannZeta 3).re / (8 * Real.pi)
  have hC : 0 < C := div_pos riemannZeta_three_re_pos (mul_pos (by norm_num) Real.pi_pos)
  have hsplit : -C * (f₁ / a ^ 3 + f₂ * (3 * ε ^ 2 / a ^ 5)) -
      (-((riemannZeta 3).re / (8 * Real.pi * a ^ 3)) * P -
        3 * (riemannZeta 3).re * ε ^ 2 / (8 * Real.pi * a ^ 5)) =
      -C * ((f₁ - P) / a ^ 3 + (f₂ - 1) * (3 * ε ^ 2 / a ^ 5)) := by
    dsimp [C]; field_simp [Real.pi_ne_zero, ha.ne']; ring
  rw [hsplit, abs_mul, abs_neg, abs_of_pos hC]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hC.le
  · rw [abs_div, abs_of_pos (pow_pos ha 3)]
    exact div_le_div_of_nonneg_right h₁ (pow_pos ha 3).le
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * ε ^ 2 / a ^ 5)]
    exact (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans_eq (by ring)

/-- Full periodic Casimir force-density error bound connecting `casimirForceDensityParPaper` to
`periodicForceApproxParExact2` (`O((|σ₁|^3 + |σ₂|^3)/a^3 + (|σ₁| + |σ₂|) ε^2 / a^5)`). -/
theorem abs_casimirForceDensityParPaper_periodic_sub_taylorExact2 {σ₁ σ₂ a ε : ℝ}
    (hσ₁ : |σ₁| ≤ 1 / 2) (hσ₂ : |σ₂| ≤ 1 / 2) (ha : 0 < a) :
    |casimirForceDensityParPaper σ₁ σ₂ a 0 (ε ^ 2 / 2) -
        periodicForceApproxParExact2 σ₁ σ₂ a ε| ≤
      ((riemannZeta 3).re / (8 * Real.pi)) *
        (7 * (|σ₁| ^ 3 + |σ₂| ^ 3) / a ^ 3 + 12 * (|σ₁| + |σ₂|) * ε ^ 2 / a ^ 5) := by
  have h12 : (1 / 2 : ℝ) ≤ 1 - σ₂ := by linarith [(abs_le.mp hσ₂).2]
  have hne : 1 - σ₂ ≠ 0 := by linarith
  have hB : |(1 - σ₂)⁻¹ - 1| ≤ 2 * |σ₂| := by
    rw [show (1 - σ₂)⁻¹ - 1 = σ₂ / (1 - σ₂) by field_simp [hne]; ring, abs_div,
      abs_of_pos (by linarith : 0 < 1 - σ₂)]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) h12).trans_eq (by ring)
  have hB_abs : |(1 - σ₂)⁻¹| ≤ 2 := by
    rw [abs_inv, abs_of_pos (by linarith)]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hf₂ : |(1 + σ₁) ^ (-1 / 2 : ℝ) / (1 - σ₂) - 1| ≤ 4 * (|σ₁| + |σ₂|) := by
    rw [div_eq_mul_inv]
    have h := abs_mul_sub_one_le (abs_rpow_neg_half_one_add_sub_one hσ₁) hB hB_abs (by positivity)
    linarith [abs_nonneg σ₂]
  have hF : casimirForceDensityParPaper σ₁ σ₂ a 0 (ε ^ 2 / 2) =
      -((riemannZeta 3).re / (8 * Real.pi)) * (((1 + σ₁) ^ (-1 / 2 : ℝ) / (1 - σ₂)) / a ^ 3 +
        ((1 + σ₁) ^ (-1 / 2 : ℝ) / (1 - σ₂)) * (3 * ε ^ 2 / a ^ 5)) := by
    rw [casimirForceDensityParPaper_periodic]; ring
  rw [hF, periodicForceApproxParExact2_apply]
  exact (abs_periodicForce_sub_approx (ε := ε) ha
    (abs_parPaperFactor_sub_taylorExact2 hσ₁ hσ₂) hf₂).trans_eq (by ring)

/-- Full periodic Casimir force-density error bound for the operator-consistent parallel
formulation `casimirForceDensityParCorr` vs. `periodicForceApproxParCorr2`. -/
theorem abs_casimirForceDensityParCorr_periodic_sub_taylorCorr2 {σ₁ σ₂ a ε : ℝ}
    (hσ₁ : |σ₁| ≤ 1 / 2) (hσ₂ : |σ₂| ≤ 1 / 2) (ha : 0 < a) :
    |casimirForceDensityParCorr σ₁ σ₂ a 0 (ε ^ 2 / 2) -
        periodicForceApproxParCorr2 σ₁ σ₂ a ε| ≤
      ((riemannZeta 3).re / (8 * Real.pi)) *
        (5 * (|σ₁| ^ 3 + |σ₂| ^ 3) / a ^ 3 + 9 * (|σ₁| + |σ₂|) * ε ^ 2 / a ^ 5) := by
  have h1s2 : 0 < 1 - σ₂ := by linarith [(abs_le.mp hσ₂).2]
  have hB : |(Real.sqrt (1 - σ₂))⁻¹ - 1| ≤ 2 * |σ₂| := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1s2.le, show -(1 / 2 : ℝ) = -1 / 2 by norm_num]
    simpa [sub_eq_add_neg, abs_neg] using
      abs_rpow_neg_half_one_add_sub_one (x := -σ₂) (by rw [abs_neg]; exact hσ₂)
  have hB_abs : |(Real.sqrt (1 - σ₂))⁻¹| ≤ 3 / 2 := by
    have hrt : 0 < (Real.sqrt (1 - σ₂))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr h1s2)
    have hsq : ((Real.sqrt (1 - σ₂))⁻¹) ^ 2 ≤ 2 := by
      rw [inv_pow, Real.sq_sqrt h1s2.le]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith [(abs_le.mp hσ₂).2])
    rw [abs_of_pos hrt]; nlinarith
  have hf₂ : |(1 + σ₁) ^ (-1 / 2 : ℝ) / Real.sqrt (1 - σ₂) - 1| ≤ 3 * (|σ₁| + |σ₂|) := by
    rw [div_eq_mul_inv]
    have h := abs_mul_sub_one_le (abs_rpow_neg_half_one_add_sub_one hσ₁) hB hB_abs (by positivity)
    linarith [abs_nonneg σ₂]
  have hF : casimirForceDensityParCorr σ₁ σ₂ a 0 (ε ^ 2 / 2) =
      -((riemannZeta 3).re / (8 * Real.pi)) *
        (((1 + σ₁) ^ (-1 / 2 : ℝ) / Real.sqrt (1 - σ₂)) / a ^ 3 +
          ((1 + σ₁) ^ (-1 / 2 : ℝ) / Real.sqrt (1 - σ₂)) * (3 * ε ^ 2 / a ^ 5)) := by
    rw [casimirForceDensityParCorr_periodic]; ring
  rw [hF, periodicForceApproxParCorr2_apply]
  exact (abs_periodicForce_sub_approx (ε := ε) ha
    (abs_parCorrFactor_sub_taylorCorr2 hσ₁ hσ₂) hf₂).trans_eq (by ring)

/-- Full periodic Casimir force-density error bound connecting `casimirForceDensityPerpPaper` to
Eq. (3.14) `periodicForceApproxPerpPaper`. -/
theorem abs_casimirForceDensityPerpPaper_periodic_sub_taylor {σ₁ σ₂ a ε : ℝ}
    (hσ₁ : |σ₁| ≤ 1 / 2) (hσ₂ : |σ₂| ≤ 1 / 2) (ha : 0 < a) :
    |casimirForceDensityPerpPaper σ₁ σ₂ a 0 (ε ^ 2 / 2) -
        periodicForceApproxPerpPaper σ₁ σ₂ a ε| ≤
      ((riemannZeta 3).re / (8 * Real.pi)) *
        (8 * (|σ₁| ^ 3 + |σ₂| ^ 3) / a ^ 3 + 9 * (|σ₁| + |σ₂|) * ε ^ 2 / a ^ 5) := by
  have h1s1 : 0 < 1 + σ₁ := by linarith [(abs_le.mp hσ₁).1]
  have hF : casimirForceDensityPerpPaper σ₁ σ₂ a 0 (ε ^ 2 / 2) =
      -((riemannZeta 3).re / (8 * Real.pi)) * (((1 + σ₁) ^ (-1 / 2 : ℝ) * (1 - σ₂) ^ 2) / a ^ 3 +
        ((1 - σ₂) / (1 + σ₁) ^ (1 / 2 : ℝ)) * (3 * ε ^ 2 / a ^ 5)) := by
    rw [casimirForceDensityPerpPaper_periodic, rpow_neg_half_eq_inv_half h1s1]; ring
  rw [hF, periodicForceApproxPerpPaper_apply]
  exact (abs_periodicForce_sub_approx (ε := ε) ha
    (abs_perpPaperFactor_sub_taylor hσ₁ hσ₂) (abs_perpSec_sub_one hσ₁ hσ₂)).trans_eq (by ring)

/-- Full periodic Casimir force-density error bound for the operator-consistent perpendicular
formulation `casimirForceDensityPerpCorr` vs. `periodicForceApproxPerpCorr2`. -/
theorem abs_casimirForceDensityPerpCorr_periodic_sub_taylorCorr2 {σ₁ σ₂ a ε : ℝ}
    (hσ₁ : |σ₁| ≤ 1 / 2) (hσ₂ : |σ₂| ≤ 1 / 2) (ha : 0 < a) :
    |casimirForceDensityPerpCorr σ₁ σ₂ a 0 (ε ^ 2 / 2) -
        periodicForceApproxPerpCorr2 σ₁ σ₂ a ε| ≤
      ((riemannZeta 3).re / (8 * Real.pi)) *
        (4 * (|σ₁| ^ 3 + |σ₂| ^ 3) / a ^ 3 + 9 * (|σ₁| + |σ₂|) * ε ^ 2 / a ^ 5) := by
  have hF : casimirForceDensityPerpCorr σ₁ σ₂ a 0 (ε ^ 2 / 2) =
      -((riemannZeta 3).re / (8 * Real.pi)) * (((1 - σ₂) / (1 + σ₁) ^ (1 / 2 : ℝ)) / a ^ 3 +
        ((1 - σ₂) / (1 + σ₁) ^ (1 / 2 : ℝ)) * (3 * ε ^ 2 / a ^ 5)) := by
    rw [casimirForceDensityPerpCorr_periodic]; ring
  rw [hF, periodicForceApproxPerpCorr2_apply]
  exact (abs_periodicForce_sub_approx (ε := ε) ha
    (abs_perpCorrFactor_sub_taylorCorr2 hσ₁ hσ₂) (abs_perpSec_sub_one hσ₁ hσ₂)).trans_eq (by ring)

/-- Full force-difference error bound for `casimirForceDensityPerpPaper` minus
`casimirForceDensityParPaper` against `(riemannZeta 3).re / (8π a^3) * ((3/2) σ₂ (2 - σ₁))`. -/
theorem abs_casimirForceDensityPerpPaper_sub_parPaper_sub_taylorExact2 {σ₁ σ₂ a ε : ℝ}
    (hσ₁ : |σ₁| ≤ 1 / 2) (hσ₂ : |σ₂| ≤ 1 / 2) (ha : 0 < a) :
    |(casimirForceDensityPerpPaper σ₁ σ₂ a 0 (ε ^ 2 / 2) -
          casimirForceDensityParPaper σ₁ σ₂ a 0 (ε ^ 2 / 2)) -
        ((riemannZeta 3).re / (8 * Real.pi * a ^ 3)) * ((3 / 2 : ℝ) * σ₂ * (2 - σ₁))| ≤
      ((riemannZeta 3).re / (8 * Real.pi)) *
        (15 * (|σ₁| ^ 3 + |σ₂| ^ 3) / a ^ 3 + 21 * (|σ₁| + |σ₂|) * ε ^ 2 / a ^ 5) := by
  rw [← periodicForceApproxPerpPaper_sub_parExact2 σ₁ σ₂ a ε, show
    (casimirForceDensityPerpPaper σ₁ σ₂ a 0 (ε ^ 2 / 2) -
        casimirForceDensityParPaper σ₁ σ₂ a 0 (ε ^ 2 / 2)) -
      (periodicForceApproxPerpPaper σ₁ σ₂ a ε - periodicForceApproxParExact2 σ₁ σ₂ a ε) =
      (casimirForceDensityPerpPaper σ₁ σ₂ a 0 (ε ^ 2 / 2) -
        periodicForceApproxPerpPaper σ₁ σ₂ a ε) -
      (casimirForceDensityParPaper σ₁ σ₂ a 0 (ε ^ 2 / 2) -
        periodicForceApproxParExact2 σ₁ σ₂ a ε) by ring]
  exact ((abs_sub _ _).trans (add_le_add
    (abs_casimirForceDensityPerpPaper_periodic_sub_taylor (ε := ε) hσ₁ hσ₂ ha)
    (abs_casimirForceDensityParPaper_periodic_sub_taylorExact2 (ε := ε) hσ₁ hσ₂ ha))).trans_eq
    (by ring)

/-- Full force-difference error bound for the operator-consistent periodic Casimir force
densities `casimirForceDensityPerpCorr - casimirForceDensityParCorr`. -/
theorem abs_casimirForceDensityPerpCorr_sub_parCorr_sub_taylorCorr2 {σ₁ σ₂ a ε : ℝ}
    (hσ₁ : |σ₁| ≤ 1 / 2) (hσ₂ : |σ₂| ≤ 1 / 2) (ha : 0 < a) :
    |(casimirForceDensityPerpCorr σ₁ σ₂ a 0 (ε ^ 2 / 2) -
          casimirForceDensityParCorr σ₁ σ₂ a 0 (ε ^ 2 / 2)) -
        ((riemannZeta 3).re / (8 * Real.pi * a ^ 3)) *
          ((3 / 2 : ℝ) * σ₂ - (3 / 4 : ℝ) * σ₁ * σ₂ + (3 / 8 : ℝ) * σ₂ ^ 2)| ≤
      ((riemannZeta 3).re / (8 * Real.pi)) *
        (9 * (|σ₁| ^ 3 + |σ₂| ^ 3) / a ^ 3 + 18 * (|σ₁| + |σ₂|) * ε ^ 2 / a ^ 5) := by
  rw [← periodicForceApproxPerpCorr2_sub_parCorr2 σ₁ σ₂ a ε, show
    (casimirForceDensityPerpCorr σ₁ σ₂ a 0 (ε ^ 2 / 2) -
        casimirForceDensityParCorr σ₁ σ₂ a 0 (ε ^ 2 / 2)) -
      (periodicForceApproxPerpCorr2 σ₁ σ₂ a ε - periodicForceApproxParCorr2 σ₁ σ₂ a ε) =
      (casimirForceDensityPerpCorr σ₁ σ₂ a 0 (ε ^ 2 / 2) -
        periodicForceApproxPerpCorr2 σ₁ σ₂ a ε) -
      (casimirForceDensityParCorr σ₁ σ₂ a 0 (ε ^ 2 / 2) -
        periodicForceApproxParCorr2 σ₁ σ₂ a ε) by ring]
  exact ((abs_sub _ _).trans (add_le_add
    (abs_casimirForceDensityPerpCorr_periodic_sub_taylorCorr2 (ε := ε) hσ₁ hσ₂ ha)
    (abs_casimirForceDensityParCorr_periodic_sub_taylorCorr2 (ε := ε) hσ₁ hσ₂ ha))).trans_eq
    (by ring)

end PerturbativeTaylorExpansions

section QualitativePropertiesAndWitness

/-- Attractive Casimir force density (`< 0`) for `casimirForceDensityParPaper`. -/
theorem casimirForceDensityParPaper_neg {σ₁ σ₂ a I₁ I₂ : ℝ}
    (hσ₁ : 0 < 1 + σ₁) (hσ₂ : 0 < 1 - σ₂)
    (hgeom : 0 < 1 / a ^ 3 - 3 / a ^ 4 * I₁ + 6 / a ^ 5 * I₂) :
    casimirForceDensityParPaper σ₁ σ₂ a I₁ I₂ < 0 := by
  rw [casimirForceDensityParPaper_apply]
  nlinarith [mul_pos (div_pos (Real.rpow_pos_of_pos hσ₁ (-1 / 2 : ℝ)) hσ₂)
    (div_pos riemannZeta_three_re_pos (mul_pos (by norm_num : (0 : ℝ) < 8) Real.pi_pos))]

/-- Attractive Casimir force density (`< 0`) for `casimirForceDensityParCorr`. -/
theorem casimirForceDensityParCorr_neg {σ₁ σ₂ a I₁ I₂ : ℝ}
    (hσ₁ : 0 < 1 + σ₁) (hσ₂ : 0 < 1 - σ₂)
    (hgeom : 0 < 1 / a ^ 3 - 3 / a ^ 4 * I₁ + 6 / a ^ 5 * I₂) :
    casimirForceDensityParCorr σ₁ σ₂ a I₁ I₂ < 0 := by
  rw [casimirForceDensityParCorr_apply]
  nlinarith [mul_pos (div_pos (Real.rpow_pos_of_pos hσ₁ (-1 / 2 : ℝ)) (Real.sqrt_pos.mpr hσ₂))
    (div_pos riemannZeta_three_re_pos (mul_pos (by norm_num : (0 : ℝ) < 8) Real.pi_pos))]

/-- Attractive Casimir force density (`< 0`) for `casimirForceDensityPerpPaper`. -/
theorem casimirForceDensityPerpPaper_neg {σ₁ σ₂ a I₁ I₂ : ℝ}
    (hσ₁ : 0 < 1 + σ₁) (hσ₂ : 0 < 1 - σ₂)
    (hgeom : 0 < (1 - σ₂) / a ^ 3 - 3 / a ^ 4 * I₁ + 6 / a ^ 5 * I₂) :
    casimirForceDensityPerpPaper σ₁ σ₂ a I₁ I₂ < 0 := by
  rw [casimirForceDensityPerpPaper_apply]
  nlinarith [mul_pos (div_pos hσ₂ (Real.rpow_pos_of_pos hσ₁ (1 / 2 : ℝ)))
    (div_pos riemannZeta_three_re_pos (mul_pos (by norm_num : (0 : ℝ) < 8) Real.pi_pos))]

/-- Attractive Casimir force density (`< 0`) for `casimirForceDensityPerpCorr`. -/
theorem casimirForceDensityPerpCorr_neg {σ₁ σ₂ a I₁ I₂ : ℝ}
    (hσ₁ : 0 < 1 + σ₁) (hσ₂ : 0 < 1 - σ₂)
    (hgeom : 0 < 1 / a ^ 3 - 3 / a ^ 4 * I₁ + 6 / a ^ 5 * I₂) :
    casimirForceDensityPerpCorr σ₁ σ₂ a I₁ I₂ < 0 := by
  rw [casimirForceDensityPerpCorr_apply]
  nlinarith [mul_pos (div_pos hσ₂ (Real.rpow_pos_of_pos hσ₁ (1 / 2 : ℝ)))
    (div_pos riemannZeta_three_re_pos (mul_pos (by norm_num : (0 : ℝ) < 8) Real.pi_pos))]

/-- Magnitude ordering `|F_{C,∥}| > |F_{C,⊥}|` for the periodic membrane (paper `(1 - σ₂)^2`
version) whenever `-1 < σ₁`, `0 < σ₂ < 1`, and `0 < a`. -/
theorem abs_casimirForceDensityParPaper_gt_perpPaper {σ₁ σ₂ a ε : ℝ}
    (hσ₁ : -1 < σ₁) (hσ₂0 : 0 < σ₂) (hσ₂1 : σ₂ < 1) (ha : 0 < a) :
    |casimirForceDensityPerpPaper σ₁ σ₂ a 0 (ε ^ 2 / 2)| <
      |casimirForceDensityParPaper σ₁ σ₂ a 0 (ε ^ 2 / 2)| := by
  have h1s1 : 0 < 1 + σ₁ := by linarith
  have h1s2 : 0 < 1 - σ₂ := sub_pos.mpr hσ₂1
  have hpar_neg : casimirForceDensityParPaper σ₁ σ₂ a 0 (ε ^ 2 / 2) < 0 :=
    casimirForceDensityParPaper_neg h1s1 h1s2 (by rw [mul_zero, sub_zero]; positivity)
  have hperp_neg : casimirForceDensityPerpPaper σ₁ σ₂ a 0 (ε ^ 2 / 2) < 0 :=
    casimirForceDensityPerpPaper_neg h1s1 h1s2 (by rw [mul_zero, sub_zero]; positivity)
  rw [abs_of_neg hpar_neg, abs_of_neg hperp_neg]
  have hC : 0 < ((1 + σ₁) ^ (1 / 2 : ℝ))⁻¹ * ((riemannZeta 3).re / (8 * Real.pi)) :=
    mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos h1s1 _))
      (div_pos riemannZeta_three_re_pos (mul_pos (by norm_num) Real.pi_pos))
  have hlt1 : (1 - σ₂) ^ 2 < (1 - σ₂)⁻¹ := by
    have hcube : (1 - σ₂) ^ 3 < 1 := pow_lt_one₀ h1s2.le (by linarith) (by norm_num)
    calc (1 - σ₂) ^ 2 = (1 - σ₂) ^ 3 * (1 - σ₂)⁻¹ := by field_simp [h1s2.ne']
      _ < 1 * (1 - σ₂)⁻¹ := mul_lt_mul_of_pos_right hcube (inv_pos.mpr h1s2)
      _ = (1 - σ₂)⁻¹ := one_mul _
  have hlt2 : 1 - σ₂ < (1 - σ₂)⁻¹ := by
    have hsq : (1 - σ₂) ^ 2 < 1 := pow_lt_one₀ h1s2.le (by linarith) (by norm_num)
    calc 1 - σ₂ = (1 - σ₂) ^ 2 * (1 - σ₂)⁻¹ := by field_simp [h1s2.ne']
      _ < 1 * (1 - σ₂)⁻¹ := mul_lt_mul_of_pos_right hsq (inv_pos.mpr h1s2)
      _ = (1 - σ₂)⁻¹ := one_mul _
  have hterm1 : (1 - σ₂) ^ 2 / a ^ 3 < (1 - σ₂)⁻¹ / a ^ 3 :=
    div_lt_div_of_pos_right hlt1 (pow_pos ha 3)
  have hterm2 : (1 - σ₂) * (3 * ε ^ 2 / a ^ 5) ≤ (1 - σ₂)⁻¹ * (3 * ε ^ 2 / a ^ 5) :=
    mul_le_mul_of_nonneg_right hlt2.le (by positivity)
  have hbr : (1 - σ₂) * ((1 - σ₂) / a ^ 3 + 3 * ε ^ 2 / a ^ 5) <
      (1 - σ₂)⁻¹ * (1 / a ^ 3 + 3 * ε ^ 2 / a ^ 5) := by
    calc (1 - σ₂) * ((1 - σ₂) / a ^ 3 + 3 * ε ^ 2 / a ^ 5)
        = (1 - σ₂) ^ 2 / a ^ 3 + (1 - σ₂) * (3 * ε ^ 2 / a ^ 5) := by ring
      _ < (1 - σ₂)⁻¹ / a ^ 3 + (1 - σ₂)⁻¹ * (3 * ε ^ 2 / a ^ 5) := by linarith
      _ = (1 - σ₂)⁻¹ * (1 / a ^ 3 + 3 * ε ^ 2 / a ^ 5) := by ring
  calc -casimirForceDensityPerpPaper σ₁ σ₂ a 0 (ε ^ 2 / 2)
      = (((1 + σ₁) ^ (1 / 2 : ℝ))⁻¹ * ((riemannZeta 3).re / (8 * Real.pi))) *
          ((1 - σ₂) * ((1 - σ₂) / a ^ 3 + 3 * ε ^ 2 / a ^ 5)) := by
        rw [casimirForceDensityPerpPaper_periodic]; ring
    _ < (((1 + σ₁) ^ (1 / 2 : ℝ))⁻¹ * ((riemannZeta 3).re / (8 * Real.pi))) *
          ((1 - σ₂)⁻¹ * (1 / a ^ 3 + 3 * ε ^ 2 / a ^ 5)) := mul_lt_mul_of_pos_left hbr hC
    _ = -casimirForceDensityParPaper σ₁ σ₂ a 0 (ε ^ 2 / 2) := by
        rw [casimirForceDensityParPaper_periodic, rpow_neg_half_eq_inv_half h1s1]; ring

/-- Magnitude ordering `|F_{C,∥}| > |F_{C,⊥}|` for the periodic membrane (operator-consistent
version) whenever `-1 < σ₁`, `0 < σ₂ < 1`, and `0 < a`. -/
theorem abs_casimirForceDensityParCorr_gt_perpCorr {σ₁ σ₂ a ε : ℝ}
    (hσ₁ : -1 < σ₁) (hσ₂0 : 0 < σ₂) (hσ₂1 : σ₂ < 1) (ha : 0 < a) :
    |casimirForceDensityPerpCorr σ₁ σ₂ a 0 (ε ^ 2 / 2)| <
      |casimirForceDensityParCorr σ₁ σ₂ a 0 (ε ^ 2 / 2)| := by
  have h1s1 : 0 < 1 + σ₁ := by linarith
  have h1s2 : 0 < 1 - σ₂ := sub_pos.mpr hσ₂1
  have hpar_neg : casimirForceDensityParCorr σ₁ σ₂ a 0 (ε ^ 2 / 2) < 0 :=
    casimirForceDensityParCorr_neg h1s1 h1s2 (by rw [mul_zero, sub_zero]; positivity)
  have hperp_neg : casimirForceDensityPerpCorr σ₁ σ₂ a 0 (ε ^ 2 / 2) < 0 :=
    casimirForceDensityPerpCorr_neg h1s1 h1s2 (by rw [mul_zero, sub_zero]; positivity)
  rw [abs_of_neg hpar_neg, abs_of_neg hperp_neg]
  have hC : 0 < ((1 + σ₁) ^ (1 / 2 : ℝ))⁻¹ * ((riemannZeta 3).re / (8 * Real.pi)) *
      (1 / a ^ 3 + 3 * ε ^ 2 / a ^ 5) :=
    mul_pos (mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos h1s1 _))
      (div_pos riemannZeta_three_re_pos (mul_pos (by norm_num) Real.pi_pos))) (by positivity)
  have hlt : 1 - σ₂ < (Real.sqrt (1 - σ₂))⁻¹ := by
    have hrt : Real.sqrt (1 - σ₂) < 1 := Real.sqrt_lt' (by norm_num) |>.mpr (by linarith)
    have hsq : (1 - σ₂) * Real.sqrt (1 - σ₂) < 1 := by nlinarith [Real.sqrt_pos.mpr h1s2]
    rw [← one_div, lt_div_iff₀ (Real.sqrt_pos.mpr h1s2)]
    exact hsq
  calc -casimirForceDensityPerpCorr σ₁ σ₂ a 0 (ε ^ 2 / 2)
      = (((1 + σ₁) ^ (1 / 2 : ℝ))⁻¹ * ((riemannZeta 3).re / (8 * Real.pi)) *
          (1 / a ^ 3 + 3 * ε ^ 2 / a ^ 5)) * (1 - σ₂) := by
        rw [casimirForceDensityPerpCorr_periodic]; ring
    _ < (((1 + σ₁) ^ (1 / 2 : ℝ))⁻¹ * ((riemannZeta 3).re / (8 * Real.pi)) *
          (1 / a ^ 3 + 3 * ε ^ 2 / a ^ 5)) * (Real.sqrt (1 - σ₂))⁻¹ :=
        mul_lt_mul_of_pos_left hlt hC
    _ = -casimirForceDensityParCorr σ₁ σ₂ a 0 (ε ^ 2 / 2) := by
        rw [casimirForceDensityParCorr_periodic, rpow_neg_half_eq_inv_half h1s1]; ring

/-- At `σ₂ = 0`, parallel and perpendicular force densities coincide (paper version). -/
theorem casimirForceDensityParPaper_eq_perpPaper_of_zero {σ₁ a I₁ I₂ : ℝ} (hσ₁ : 0 < 1 + σ₁) :
    casimirForceDensityParPaper σ₁ 0 a I₁ I₂ = casimirForceDensityPerpPaper σ₁ 0 a I₁ I₂ := by
  rw [casimirForceDensityParPaper_apply, casimirForceDensityPerpPaper_apply,
    rpow_neg_half_eq_inv_half hσ₁]
  ring

/-- At `σ₂ = 0`, parallel and perpendicular force densities coincide (operator-consistent
version). -/
theorem casimirForceDensityParCorr_eq_perpCorr_of_zero {σ₁ a I₁ I₂ : ℝ} (hσ₁ : 0 < 1 + σ₁) :
    casimirForceDensityParCorr σ₁ 0 a I₁ I₂ = casimirForceDensityPerpCorr σ₁ 0 a I₁ I₂ := by
  rw [casimirForceDensityParCorr_apply, casimirForceDensityPerpCorr_apply,
    rpow_neg_half_eq_inv_half hσ₁]
  simp

/-- Erratum #3(b): when `σ₂ < 0`, the magnitude ordering reverses (`|F_{C,∥}| < |F_{C,⊥}|`) in
the paper's formulation. -/
theorem abs_casimirForceDensityParPaper_lt_perpPaper_of_neg {σ₁ σ₂ a ε : ℝ}
    (hσ₁ : 0 < 1 + σ₁) (hσ₂ : σ₂ < 0) (ha : 0 < a) :
    |casimirForceDensityParPaper σ₁ σ₂ a 0 (ε ^ 2 / 2)| <
      |casimirForceDensityPerpPaper σ₁ σ₂ a 0 (ε ^ 2 / 2)| := by
  have h1s2 : 1 < 1 - σ₂ := by linarith
  have hpar_neg : casimirForceDensityParPaper σ₁ σ₂ a 0 (ε ^ 2 / 2) < 0 :=
    casimirForceDensityParPaper_neg hσ₁ (by linarith) (by rw [mul_zero, sub_zero]; positivity)
  have hperp_neg : casimirForceDensityPerpPaper σ₁ σ₂ a 0 (ε ^ 2 / 2) < 0 :=
    casimirForceDensityPerpPaper_neg hσ₁ (by linarith) (by rw [mul_zero, sub_zero]; positivity)
  rw [abs_of_neg hpar_neg, abs_of_neg hperp_neg]
  have hC : 0 < ((1 + σ₁) ^ (1 / 2 : ℝ))⁻¹ * ((riemannZeta 3).re / (8 * Real.pi)) :=
    mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos hσ₁ _))
      (div_pos riemannZeta_three_re_pos (mul_pos (by norm_num) Real.pi_pos))
  have hlt1 : (1 - σ₂)⁻¹ < (1 - σ₂) ^ 2 := by
    have hinv : (1 - σ₂)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1s2
    have hsq : 1 < (1 - σ₂) ^ 2 := one_lt_pow₀ h1s2 (by norm_num)
    linarith
  have hlt2 : (1 - σ₂)⁻¹ < 1 - σ₂ := lt_trans (inv_lt_one_of_one_lt₀ h1s2) h1s2
  have hterm1 : (1 - σ₂)⁻¹ / a ^ 3 < (1 - σ₂) ^ 2 / a ^ 3 :=
    div_lt_div_of_pos_right hlt1 (pow_pos ha 3)
  have hterm2 : (1 - σ₂)⁻¹ * (3 * ε ^ 2 / a ^ 5) ≤ (1 - σ₂) * (3 * ε ^ 2 / a ^ 5) :=
    mul_le_mul_of_nonneg_right hlt2.le (by positivity)
  have hbr : (1 - σ₂)⁻¹ * (1 / a ^ 3 + 3 * ε ^ 2 / a ^ 5) <
      (1 - σ₂) * ((1 - σ₂) / a ^ 3 + 3 * ε ^ 2 / a ^ 5) := by
    calc (1 - σ₂)⁻¹ * (1 / a ^ 3 + 3 * ε ^ 2 / a ^ 5)
        = (1 - σ₂)⁻¹ / a ^ 3 + (1 - σ₂)⁻¹ * (3 * ε ^ 2 / a ^ 5) := by ring
      _ < (1 - σ₂) ^ 2 / a ^ 3 + (1 - σ₂) * (3 * ε ^ 2 / a ^ 5) := by linarith
      _ = (1 - σ₂) * ((1 - σ₂) / a ^ 3 + 3 * ε ^ 2 / a ^ 5) := by ring
  calc -casimirForceDensityParPaper σ₁ σ₂ a 0 (ε ^ 2 / 2)
      = (((1 + σ₁) ^ (1 / 2 : ℝ))⁻¹ * ((riemannZeta 3).re / (8 * Real.pi))) *
          ((1 - σ₂)⁻¹ * (1 / a ^ 3 + 3 * ε ^ 2 / a ^ 5)) := by
        rw [casimirForceDensityParPaper_periodic, rpow_neg_half_eq_inv_half hσ₁]; ring
    _ < (((1 + σ₁) ^ (1 / 2 : ℝ))⁻¹ * ((riemannZeta 3).re / (8 * Real.pi))) *
          ((1 - σ₂) * ((1 - σ₂) / a ^ 3 + 3 * ε ^ 2 / a ^ 5)) := mul_lt_mul_of_pos_left hbr hC
    _ = -casimirForceDensityPerpPaper σ₁ σ₂ a 0 (ε ^ 2 / 2) := by
        rw [casimirForceDensityPerpPaper_periodic]; ring

/-- Erratum #3(b): when `σ₂ < 0`, the magnitude ordering reverses (`|F_{C,∥}| < |F_{C,⊥}|`) in
the operator-consistent formulation as well. -/
theorem abs_casimirForceDensityParCorr_lt_perpCorr_of_neg {σ₁ σ₂ a ε : ℝ}
    (hσ₁ : 0 < 1 + σ₁) (hσ₂ : σ₂ < 0) (ha : 0 < a) :
    |casimirForceDensityParCorr σ₁ σ₂ a 0 (ε ^ 2 / 2)| <
      |casimirForceDensityPerpCorr σ₁ σ₂ a 0 (ε ^ 2 / 2)| := by
  have h1s2 : 1 < 1 - σ₂ := by linarith
  have hpar_neg : casimirForceDensityParCorr σ₁ σ₂ a 0 (ε ^ 2 / 2) < 0 :=
    casimirForceDensityParCorr_neg hσ₁ (by linarith) (by rw [mul_zero, sub_zero]; positivity)
  have hperp_neg : casimirForceDensityPerpCorr σ₁ σ₂ a 0 (ε ^ 2 / 2) < 0 :=
    casimirForceDensityPerpCorr_neg hσ₁ (by linarith) (by rw [mul_zero, sub_zero]; positivity)
  rw [abs_of_neg hpar_neg, abs_of_neg hperp_neg]
  have hC : 0 < ((1 + σ₁) ^ (1 / 2 : ℝ))⁻¹ * ((riemannZeta 3).re / (8 * Real.pi)) *
      (1 / a ^ 3 + 3 * ε ^ 2 / a ^ 5) :=
    mul_pos (mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos hσ₁ _))
      (div_pos riemannZeta_three_re_pos (mul_pos (by norm_num) Real.pi_pos))) (by positivity)
  have hlt : (Real.sqrt (1 - σ₂))⁻¹ < 1 - σ₂ := by
    have hrt : 1 < Real.sqrt (1 - σ₂) := (Real.lt_sqrt zero_le_one).mpr (by linarith)
    exact lt_trans (inv_lt_one_of_one_lt₀ hrt) h1s2
  calc -casimirForceDensityParCorr σ₁ σ₂ a 0 (ε ^ 2 / 2)
      = (((1 + σ₁) ^ (1 / 2 : ℝ))⁻¹ * ((riemannZeta 3).re / (8 * Real.pi)) *
          (1 / a ^ 3 + 3 * ε ^ 2 / a ^ 5)) * (Real.sqrt (1 - σ₂))⁻¹ := by
        rw [casimirForceDensityParCorr_periodic, rpow_neg_half_eq_inv_half hσ₁]; ring
    _ < (((1 + σ₁) ^ (1 / 2 : ℝ))⁻¹ * ((riemannZeta 3).re / (8 * Real.pi)) *
          (1 / a ^ 3 + 3 * ε ^ 2 / a ^ 5)) * (1 - σ₂) := mul_lt_mul_of_pos_left hlt hC
    _ = -casimirForceDensityPerpCorr σ₁ σ₂ a 0 (ε ^ 2 / 2) := by
        rw [casimirForceDensityPerpCorr_periodic]; ring

/-- Concrete Figure 1 parameter witness (`σ₁ = 0.02`, `σ₂ = 0.03`, `ε = 0.25`, `a = 1`): all
physical bounds hold jointly, all four Casimir force densities are strictly attractive (`< 0`),
`|F_{C,∥}| > |F_{C,⊥}|` holds in both variants, roughness strictly increases force magnitude, and
Erratum #1 and #3 separations are realized. -/
theorem casimirForce_fig1_witness :
    let σ₁ : ℝ := 1 / 50
    let σ₂ : ℝ := 3 / 100
    let ε : ℝ := 1 / 4
    let a : ℝ := 1
    (0 < 1 + σ₁ ∧ 0 < σ₂ ∧ σ₂ < 1 ∧ |σ₁| ≤ 1 / 2 ∧ |σ₂| ≤ 1 / 2 ∧ |ε| < a ∧ 0 < a) ∧
    (casimirForceDensityParPaper σ₁ σ₂ a 0 (ε ^ 2 / 2) < 0 ∧
      casimirForceDensityParCorr σ₁ σ₂ a 0 (ε ^ 2 / 2) < 0 ∧
      casimirForceDensityPerpPaper σ₁ σ₂ a 0 (ε ^ 2 / 2) < 0 ∧
      casimirForceDensityPerpCorr σ₁ σ₂ a 0 (ε ^ 2 / 2) < 0) ∧
    (|casimirForceDensityPerpPaper σ₁ σ₂ a 0 (ε ^ 2 / 2)| <
        |casimirForceDensityParPaper σ₁ σ₂ a 0 (ε ^ 2 / 2)| ∧
      |casimirForceDensityPerpCorr σ₁ σ₂ a 0 (ε ^ 2 / 2)| <
        |casimirForceDensityParCorr σ₁ σ₂ a 0 (ε ^ 2 / 2)|) ∧
    (|casimirForceDensityParCorr σ₁ σ₂ a 0 0| <
        |casimirForceDensityParCorr σ₁ σ₂ a 0 (ε ^ 2 / 2)| ∧
      |casimirForceDensityPerpCorr σ₁ σ₂ a 0 0| <
        |casimirForceDensityPerpCorr σ₁ σ₂ a 0 (ε ^ 2 / 2)|) ∧
    (casimirForceDensityParPaper σ₁ σ₂ a 0 (ε ^ 2 / 2) ≠
        casimirForceDensityParCorr σ₁ σ₂ a 0 (ε ^ 2 / 2) ∧
      casimirForceDensityPerpPaper σ₁ σ₂ a 0 (ε ^ 2 / 2) ≠
        casimirForceDensityPerpCorr σ₁ σ₂ a 0 (ε ^ 2 / 2) ∧
      forceTaylorParPaper σ₁ σ₂ ≠ forceTaylorParExact2 σ₁ σ₂) := by
  intro σ₁ σ₂ ε a
  have h1s1 : 0 < 1 + σ₁ := by norm_num [σ₁]
  have hs1m : -1 < σ₁ := by norm_num [σ₁]
  have hs2p : 0 < σ₂ := by norm_num [σ₂]
  have hs2l : σ₂ < 1 := by norm_num [σ₂]
  have h1s2 : 0 < 1 - σ₂ := by norm_num [σ₂]
  have ha : 0 < a := by norm_num [a]
  have hgeom : 0 < 1 / a ^ 3 - 3 / a ^ 4 * 0 + 6 / a ^ 5 * (ε ^ 2 / 2) := by norm_num [a, ε]
  have hpar0 : casimirForceDensityParCorr σ₁ σ₂ a 0 0 < 0 :=
    casimirForceDensityParCorr_neg h1s1 h1s2 (by norm_num [a])
  have hpar : casimirForceDensityParCorr σ₁ σ₂ a 0 (ε ^ 2 / 2) < 0 :=
    casimirForceDensityParCorr_neg h1s1 h1s2 hgeom
  have hperp0 : casimirForceDensityPerpCorr σ₁ σ₂ a 0 0 < 0 :=
    casimirForceDensityPerpCorr_neg h1s1 h1s2 (by norm_num [a])
  have hperp : casimirForceDensityPerpCorr σ₁ σ₂ a 0 (ε ^ 2 / 2) < 0 :=
    casimirForceDensityPerpCorr_neg h1s1 h1s2 hgeom
  have hdiff : 1 / a ^ 3 - 3 / a ^ 4 * 0 + 6 / a ^ 5 * 0 <
      1 / a ^ 3 - 3 / a ^ 4 * 0 + 6 / a ^ 5 * (ε ^ 2 / 2) := by norm_num [a, ε]
  have hzp := div_pos riemannZeta_three_re_pos (mul_pos (by norm_num : (0 : ℝ) < 8) Real.pi_pos)
  refine ⟨⟨h1s1, hs2p, hs2l, by norm_num [σ₁], by norm_num [σ₂], by norm_num [ε, a], ha⟩,
    ⟨casimirForceDensityParPaper_neg h1s1 h1s2 hgeom, hpar,
      casimirForceDensityPerpPaper_neg h1s1 h1s2 (by norm_num [σ₂, a, ε]), hperp⟩,
    ⟨abs_casimirForceDensityParPaper_gt_perpPaper hs1m hs2p hs2l ha,
      abs_casimirForceDensityParCorr_gt_perpCorr hs1m hs2p hs2l ha⟩,
    ⟨?_, ?_⟩,
    ⟨casimirForceDensityParPaper_ne_corr h1s1 (by norm_num [σ₂]) hs2l hgeom,
      casimirForceDensityPerpPaper_ne_corr h1s1 (by norm_num [σ₂]) hs2l ha.ne', ?_⟩⟩
  · rw [abs_of_neg hpar0, abs_of_neg hpar, casimirForceDensityParCorr_apply,
      casimirForceDensityParCorr_apply]
    have hC := mul_pos (div_pos (Real.rpow_pos_of_pos h1s1 (-1 / 2 : ℝ)) (Real.sqrt_pos.mpr h1s2))
      hzp
    nlinarith
  · rw [abs_of_neg hperp0, abs_of_neg hperp, casimirForceDensityPerpCorr_apply,
      casimirForceDensityPerpCorr_apply]
    have hC := mul_pos (div_pos h1s2 (Real.rpow_pos_of_pos h1s1 (1 / 2 : ℝ))) hzp
    nlinarith
  · rw [forceTaylorParPaper_apply, forceTaylorParExact2_apply]; norm_num [σ₁, σ₂]

end QualitativePropertiesAndWitness

end Papers.arxiv_2404_13187
