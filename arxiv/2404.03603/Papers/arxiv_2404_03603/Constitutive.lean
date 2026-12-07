module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nour-eddine Toutlini, Abdelaziz Beljadid, and
   Azzeddine Soulaïmani, "A semi-implicit second-order temporal scheme for solving the pressure
   head-based form of Richards' and advection-dispersion equations", arXiv:2404.03603 (v3),
   https://arxiv.org/abs/2404.03603. Dedicated to the public domain (2024) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Constitutive Laws, Dispersion Tensor, and Soil Parameterizations

Formalization of the hydraulic retention curves, unsaturated hydraulic conductivities, Leverett
$J$-function head inversions, moisture capacity, unsaturated diffusivity, Bear two-dimensional
advection-dispersion tensor with Millington–Quirk tortuosity, and benchmark soil/solute
parameterizations from Toutlini, Beljadid, and Soulaïmani (`arXiv:2404.03603v3`).

## Main declarations

- **Porous medium**: `PorousMediumSoil`, `PorousMediumSoil.IsPhysical`, `PorousMediumSoil.porosity`,
  `PorousMediumSoil.porosity_pos`, `PorousMediumSoil.saturationOfWaterContent`,
  `PorousMediumSoil.waterContentOfSaturation`,
  `PorousMediumSoil.saturationOfWaterContent_waterContentOfSaturation`,
  `PorousMediumSoil.waterContentOfSaturation_saturationOfWaterContent`.
- **Gardner**: `gardnerSaturation`, `gardnerRelCond`, `gardnerUnsatCond`, `gardnerSpecificSatDeriv`,
  `hasDerivAt_gardnerSaturation`, `gardnerCapillaryRise`, `gardnerLeverettJ`,
  `gardnerUnsatCond_bounds`, `gardnerCapillaryRise_mul_leverettJ_eq`.
- **van Genuchten–Mualem**: `VanGenuchtenParams`, `VanGenuchtenParams.IsPhysical`,
  `VanGenuchtenParams.IsMualem`, `vgSaturation`, `vgWaterContent`, `vgSpecificSatDeriv`,
  `vgMoistureCapacity`, `hasDerivAt_vgSaturation`, `continuous_vgSaturation`,
  `strictMonoOn_vgSaturation_Iic`, `vgRelCond`, `vgRelCondExpanded`,
  `vgRelCond_eq_vgRelCondExpanded`, `vgUnsatCond`, `vgLeverettJ`,
  `vgCapillaryRise_mul_leverettJ_eq`, `vgInverseHead`, `vgUnsatDiffusivity`,
  `vgUnsatDiffusivity_mul_vgMoistureCapacity_eq`.
- **Solute dispersion**: `DispersionTensorParams`, `millingtonQuirkTortuosity`, `fluidVelocityVec`,
  `bearDispersionTensor2D`, `isSymm_bearDispersionTensor2D`,
  `dotProduct_bearDispersionTensor2D_mulVec`, `bearDispersionTensor2D_quadratic_bounds`.
- **Benchmarks**: `table1GardnerSoil`, `table2VauclinSoil`, `table3HeterogeneousSoil`,
  `table4SaltSoil`, `table4SaltDispersion`, `table5NitrateSoil`, `table5NitrateDispersion`,
  `table5NitrateDispersionHour`.

## Source correspondence

- `Docts/ARichards_equation.tex` (Eqs. (2.1)–(2.3)), `Docts/weak_form.tex` (line 19),
  `Docts/Ph.RHC.tex` (Gardner and van Genuchten–Mualem retention, conductivity, and Leverett
  $J$-function laws), `Docts/ADE.tex` (Eq. (2.4), lines 7–19), `Docts/timediscrete.tex`
  (Remark 3.1), `Docts/numerical_tests.tex` (line 10, Table 1, line 108), `Docts/Vaclintest.tex`
  (Table 5), `Docts/Heter.tex` (Eq. (4.11), Table 3), `Docts/SolutePENNS.tex` (Table 6), and
  `Docts/Nitrate.tex` (lines 8, 15, Table 7).

## Formalization notes

- Statement notes: `vgSaturation` clamps $S(\Psi) = 1$ on $\Psi > 0$ per Remark 3.1
  (`Docts/timediscrete.tex:105`) and `Docts/Nitrate.tex:8`, preserving $C^1(\mathbb{R})$ regularity
  for $n_v > 1$. Bear's hydrodynamic dispersion (`Docts/ADE.tex:10-12`) is set to $0$ when
  $|\mathbf{v}| = 0$ (and $\mathbf{v} = 0$ when $\theta = 0$). In Table 7
  (`Docts/Nitrate.tex:61-63`), line 63 prints `$\lambda_L$` for $\lambda_T = 0.0032$, and
  $\lambda_m = 0.0015$ is listed in $\mathrm{cm}^2/\mathrm{min}$ next to $K_s$ in
  $\mathrm{cm}/\mathrm{hour}$ (both raw and $\times 60$ hour-consistent forms are given).
-/

public section

namespace Papers.arxiv_2404_03603

open Filter Topology
open scoped Matrix

/-- Hydraulic and retention parameters of an unsaturated porous medium. -/
@[ext]
structure PorousMediumSoil where
  /-- Residual volumetric water content $\theta_r$. -/
  thetaR : ℝ
  /-- Saturated volumetric water content $\theta_s$. -/
  thetaS : ℝ
  /-- Saturated hydraulic conductivity $K_s$. -/
  kS : ℝ
  /-- Inverse capillary length parameter $\alpha_v$. -/
  alphaV : ℝ

/-- Physical admissibility: $0 \le \theta_r < \theta_s \le 1$, $K_s > 0$, $\alpha_v > 0$. -/
def PorousMediumSoil.IsPhysical (p : PorousMediumSoil) : Prop :=
  0 ≤ p.thetaR ∧ p.thetaR < p.thetaS ∧ p.thetaS ≤ 1 ∧ 0 < p.kS ∧ 0 < p.alphaV
theorem PorousMediumSoil.isPhysical_def (p : PorousMediumSoil) :
    p.IsPhysical = (0 ≤ p.thetaR ∧ p.thetaR < p.thetaS ∧ p.thetaS ≤ 1 ∧ 0 < p.kS ∧ 0 < p.alphaV) :=
  by rfl
@[grind =]
theorem PorousMediumSoil.isPhysical_iff (p : PorousMediumSoil) :
    p.IsPhysical ↔ 0 ≤ p.thetaR ∧ p.thetaR < p.thetaS ∧ p.thetaS ≤ 1 ∧ 0 < p.kS ∧ 0 < p.alphaV := by
  rw [PorousMediumSoil.isPhysical_def p]

/-- Effective porosity $\phi = \theta_s - \theta_r$ of a porous medium. -/
def PorousMediumSoil.porosity (p : PorousMediumSoil) : ℝ := p.thetaS - p.thetaR
theorem PorousMediumSoil.porosity_def (p : PorousMediumSoil) : p.porosity = p.thetaS - p.thetaR :=
  by rfl
@[simp, grind =]
theorem PorousMediumSoil.porosity_mk (thetaR thetaS kS alphaV : ℝ) :
    (PorousMediumSoil.mk thetaR thetaS kS alphaV).porosity = thetaS - thetaR := by rfl

/-- Effective porosity $\phi = \theta_s - \theta_r$ is strictly positive for physical soils. -/
theorem PorousMediumSoil.porosity_pos {p : PorousMediumSoil} (hp : p.IsPhysical) :
    0 < p.porosity := sub_pos.mpr hp.2.1

/-- Effective porosity is nonzero for physical soils. -/
theorem PorousMediumSoil.porosity_ne_zero {p : PorousMediumSoil} (hp : p.IsPhysical) :
    p.porosity ≠ 0 := (PorousMediumSoil.porosity_pos hp).ne'

/-- Effective saturation $S(\theta) = (\theta - \theta_r) / (\theta_s - \theta_r)$. -/
noncomputable def PorousMediumSoil.saturationOfWaterContent (p : PorousMediumSoil) (θ : ℝ) : ℝ :=
  (θ - p.thetaR) / p.porosity
theorem PorousMediumSoil.saturationOfWaterContent_def (p : PorousMediumSoil) (θ : ℝ) :
    p.saturationOfWaterContent θ = (θ - p.thetaR) / p.porosity := by rfl
@[grind =]
theorem PorousMediumSoil.saturationOfWaterContent_apply (p : PorousMediumSoil) (θ : ℝ) :
    p.saturationOfWaterContent θ = (θ - p.thetaR) / p.porosity := by rfl

/-- Volumetric water content $\theta(S) = \theta_r + (\theta_s - \theta_r) S$. -/
def PorousMediumSoil.waterContentOfSaturation (p : PorousMediumSoil) (S : ℝ) : ℝ :=
  p.thetaR + p.porosity * S
theorem PorousMediumSoil.waterContentOfSaturation_def (p : PorousMediumSoil) (S : ℝ) :
    p.waterContentOfSaturation S = p.thetaR + p.porosity * S := by rfl
@[grind =]
theorem PorousMediumSoil.waterContentOfSaturation_apply (p : PorousMediumSoil) (S : ℝ) :
    p.waterContentOfSaturation S = p.thetaR + p.porosity * S := by rfl

/-- Left inverse identity $S(\theta(S)) = S$ for physical soils. -/
@[simp, grind =]
theorem PorousMediumSoil.saturationOfWaterContent_waterContentOfSaturation {p : PorousMediumSoil}
    (hp : p.IsPhysical) (S : ℝ) :
    p.saturationOfWaterContent (p.waterContentOfSaturation S) = S := by
  rw [PorousMediumSoil.saturationOfWaterContent, PorousMediumSoil.waterContentOfSaturation,
    add_sub_cancel_left, mul_div_cancel_left₀ _ (PorousMediumSoil.porosity_ne_zero hp)]

/-- Right inverse identity $\theta(S(\theta)) = \theta$ for physical soils. -/
@[simp, grind =]
theorem PorousMediumSoil.waterContentOfSaturation_saturationOfWaterContent {p : PorousMediumSoil}
    (hp : p.IsPhysical) (θ : ℝ) :
    p.waterContentOfSaturation (p.saturationOfWaterContent θ) = θ := by
  rw [PorousMediumSoil.waterContentOfSaturation, PorousMediumSoil.saturationOfWaterContent,
    mul_div_cancel₀ _ (PorousMediumSoil.porosity_ne_zero hp), add_sub_cancel]

/-- Gardner effective saturation $S(\Psi) = \exp(\alpha_v \Psi)$. -/
noncomputable def gardnerSaturation (αv ψ : ℝ) : ℝ := Real.exp (αv * ψ)
theorem gardnerSaturation_def (αv ψ : ℝ) : gardnerSaturation αv ψ = Real.exp (αv * ψ) := by rfl

/-- Gardner relative hydraulic conductivity $K_r(\Psi) = \exp(\alpha_v \Psi)$. -/
noncomputable def gardnerRelCond (αv ψ : ℝ) : ℝ := Real.exp (αv * ψ)
theorem gardnerRelCond_def (αv ψ : ℝ) : gardnerRelCond αv ψ = Real.exp (αv * ψ) := by rfl

/-- Equality of relative hydraulic conductivity and effective saturation in the Gardner law. -/
theorem gardnerRelCond_eq_gardnerSaturation (αv ψ : ℝ) :
    gardnerRelCond αv ψ = gardnerSaturation αv ψ := by rfl

/-- Gardner unsaturated hydraulic conductivity $K(\Psi) = K_s K_r(\Psi)$. -/
noncomputable def gardnerUnsatCond (kS αv ψ : ℝ) : ℝ := kS * gardnerRelCond αv ψ
theorem gardnerUnsatCond_def (kS αv ψ : ℝ) :
    gardnerUnsatCond kS αv ψ = kS * gardnerRelCond αv ψ := by rfl

/-- Specific saturation derivative $\dot{S}(\Psi) = \alpha_v \exp(\alpha_v \Psi)$ for Gardner. -/
noncomputable def gardnerSpecificSatDeriv (αv ψ : ℝ) : ℝ := αv * Real.exp (αv * ψ)
theorem gardnerSpecificSatDeriv_def (αv ψ : ℝ) :
    gardnerSpecificSatDeriv αv ψ = αv * Real.exp (αv * ψ) := by rfl

/-- Gardner capillary rise length $\psi_c = 1 / \alpha_v$. -/
noncomputable def gardnerCapillaryRise (αv : ℝ) : ℝ := 1 / αv
theorem gardnerCapillaryRise_def (αv : ℝ) : gardnerCapillaryRise αv = 1 / αv := by rfl

/-- Gardner Leverett $J$-function $J(S) = \log S$. -/
noncomputable def gardnerLeverettJ (S : ℝ) : ℝ := Real.log S
theorem gardnerLeverettJ_def (S : ℝ) : gardnerLeverettJ S = Real.log S := by rfl

/-- Gardner saturation is strictly positive for all pressure heads. -/
theorem gardnerSaturation_pos (αv ψ : ℝ) : 0 < gardnerSaturation αv ψ := Real.exp_pos (αv * ψ)

/-- On $\Psi \le 0$ with $\alpha_v \ge 0$, Gardner saturation is at most $1$. -/
theorem gardnerSaturation_le_one_of_nonpos {αv ψ : ℝ} (hα : 0 ≤ αv) (hψ : ψ ≤ 0) :
    gardnerSaturation αv ψ ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hα hψ)

@[simp, grind =]
theorem gardnerSaturation_zero (αv : ℝ) : gardnerSaturation αv 0 = 1 := by simp [gardnerSaturation]
@[simp, grind =]
theorem gardnerRelCond_zero (αv : ℝ) : gardnerRelCond αv 0 = 1 := by simp [gardnerRelCond]
@[simp, grind =]
theorem gardnerUnsatCond_zero (kS αv : ℝ) : gardnerUnsatCond kS αv 0 = kS := by
  simp [gardnerUnsatCond]

/-- Exact derivative of Gardner saturation with respect to pressure head $\Psi$. -/
theorem hasDerivAt_gardnerSaturation (αv ψ : ℝ) :
    HasDerivAt (gardnerSaturation αv) (gardnerSpecificSatDeriv αv ψ) ψ :=
  ((Real.hasDerivAt_exp (αv * ψ)).comp ψ ((hasDerivAt_id ψ).const_mul αv)).congr_deriv
    (by rw [gardnerSpecificSatDeriv]; ring)

/-- Bounds $0 \le K(\Psi) \le K_s$ for Gardner conductivity on $\Psi \le 0$ with
$K_s, \alpha_v \ge 0$. -/
theorem gardnerUnsatCond_bounds {kS αv ψ : ℝ} (hk : 0 ≤ kS) (hα : 0 ≤ αv) (hψ : ψ ≤ 0) :
    0 ≤ gardnerUnsatCond kS αv ψ ∧ gardnerUnsatCond kS αv ψ ≤ kS :=
  ⟨mul_nonneg hk (Real.exp_nonneg _), by
    simpa [gardnerUnsatCond, gardnerRelCond_eq_gardnerSaturation] using
      mul_le_mul_of_nonneg_left (gardnerSaturation_le_one_of_nonpos hα hψ) hk⟩

/-- For $S \in (0, 1]$, the Gardner Leverett $J$-function satisfies $J(S) \le 0$. -/
theorem gardnerLeverettJ_nonpos {S : ℝ} (hS₀ : 0 < S) (hS₁ : S ≤ 1) :
    gardnerLeverettJ S ≤ 0 := Real.log_nonpos hS₀.le hS₁

/-- Leverett head reconstruction $\psi_c J(S(\Psi)) = \Psi$ for Gardner when $\alpha_v \ne 0$. -/
theorem gardnerCapillaryRise_mul_leverettJ_eq {αv : ℝ} (hα : αv ≠ 0) (ψ : ℝ) :
    gardnerCapillaryRise αv * gardnerLeverettJ (gardnerSaturation αv ψ) = ψ := by
  rw [gardnerCapillaryRise, gardnerLeverettJ, gardnerSaturation, Real.log_exp]; field_simp

/-- Parameters of the van Genuchten retention and Mualem hydraulic conductivity laws. -/
@[ext]
structure VanGenuchtenParams where
  /-- Underlying porous-medium parameters $(\theta_r, \theta_s, K_s, \alpha_v)$. -/
  soil : PorousMediumSoil
  /-- Dimensionless pore-size distribution exponent $n_v$. -/
  nV : ℝ
  /-- Dimensionless retention exponent $m_v$. -/
  mV : ℝ

/-- Physical admissibility of van Genuchten parameters: physical soil, $n_v > 1$, $0 < m_v < 1$. -/
def VanGenuchtenParams.IsPhysical (p : VanGenuchtenParams) : Prop :=
  p.soil.IsPhysical ∧ 1 < p.nV ∧ 0 < p.mV ∧ p.mV < 1
theorem VanGenuchtenParams.isPhysical_def (p : VanGenuchtenParams) :
    p.IsPhysical = (p.soil.IsPhysical ∧ 1 < p.nV ∧ 0 < p.mV ∧ p.mV < 1) := by rfl
@[grind =]
theorem VanGenuchtenParams.isPhysical_iff (p : VanGenuchtenParams) :
    p.IsPhysical ↔ p.soil.IsPhysical ∧ 1 < p.nV ∧ 0 < p.mV ∧ p.mV < 1 := by
  rw [VanGenuchtenParams.isPhysical_def p]

/-- Mualem coupling condition $m_v = 1 - 1 / n_v$ combined with physical admissibility. -/
def VanGenuchtenParams.IsMualem (p : VanGenuchtenParams) : Prop :=
  p.IsPhysical ∧ p.mV = 1 - 1 / p.nV
theorem VanGenuchtenParams.isMualem_def (p : VanGenuchtenParams) :
    p.IsMualem = (p.IsPhysical ∧ p.mV = 1 - 1 / p.nV) := by rfl
@[grind =]
theorem VanGenuchtenParams.isMualem_iff (p : VanGenuchtenParams) :
    p.IsMualem ↔ p.IsPhysical ∧ p.mV = 1 - 1 / p.nV := by
  rw [VanGenuchtenParams.isMualem_def p]

/-- Mualem parameter sets are physically admissible. -/
theorem VanGenuchtenParams.IsMualem.isPhysical {p : VanGenuchtenParams} (hp : p.IsMualem) :
    p.IsPhysical := hp.1

/-- van Genuchten effective saturation: $(1 + (\alpha_v |\Psi|)^{n_v})^{-m_v}$ on $\Psi \le 0$ and
$1$ on $\Psi > 0$. -/
noncomputable def vgSaturation (p : VanGenuchtenParams) (ψ : ℝ) : ℝ :=
  if ψ ≤ 0 then (1 + (p.soil.alphaV * |ψ|) ^ p.nV) ^ (-p.mV) else 1
theorem vgSaturation_def (p : VanGenuchtenParams) (ψ : ℝ) :
    vgSaturation p ψ = if ψ ≤ 0 then (1 + (p.soil.alphaV * |ψ|) ^ p.nV) ^ (-p.mV) else 1 := by rfl

/-- van Genuchten volumetric water content $\theta(\Psi) = \theta_r + \phi S(\Psi)$. -/
noncomputable def vgWaterContent (p : VanGenuchtenParams) (ψ : ℝ) : ℝ :=
  p.soil.waterContentOfSaturation (vgSaturation p ψ)
theorem vgWaterContent_def (p : VanGenuchtenParams) (ψ : ℝ) :
    vgWaterContent p ψ = p.soil.waterContentOfSaturation (vgSaturation p ψ) := by rfl

/-- Specific saturation derivative $\dot{S}(\Psi) = dS/d\Psi$ for the van Genuchten law. -/
noncomputable def vgSpecificSatDeriv (p : VanGenuchtenParams) (ψ : ℝ) : ℝ :=
  if ψ < 0 then
    p.mV * p.nV * p.soil.alphaV * (p.soil.alphaV * |ψ|) ^ (p.nV - 1) *
      (1 + (p.soil.alphaV * |ψ|) ^ p.nV) ^ (-p.mV - 1)
  else 0
theorem vgSpecificSatDeriv_def (p : VanGenuchtenParams) (ψ : ℝ) :
    vgSpecificSatDeriv p ψ =
      if ψ < 0 then
        p.mV * p.nV * p.soil.alphaV * (p.soil.alphaV * |ψ|) ^ (p.nV - 1) *
          (1 + (p.soil.alphaV * |ψ|) ^ p.nV) ^ (-p.mV - 1)
      else 0 := by rfl

/-- Specific moisture capacity $C(\Psi) = d\theta/d\Psi = \phi \dot{S}(\Psi)$. -/
noncomputable def vgMoistureCapacity (p : VanGenuchtenParams) (ψ : ℝ) : ℝ :=
  p.soil.porosity * vgSpecificSatDeriv p ψ
theorem vgMoistureCapacity_def (p : VanGenuchtenParams) (ψ : ℝ) :
    vgMoistureCapacity p ψ = p.soil.porosity * vgSpecificSatDeriv p ψ := by rfl

/-- On the saturated regime $\Psi \ge 0$, van Genuchten saturation equals $1$. -/
theorem vgSaturation_of_nonneg {p : VanGenuchtenParams} (hp : p.IsPhysical) {ψ : ℝ} (hψ : 0 ≤ ψ) :
    vgSaturation p ψ = 1 := by
  rw [vgSaturation]; split_ifs with hle
  · have hn : p.nV ≠ 0 := by linarith [hp.2.1]
    simp [le_antisymm hle hψ, Real.zero_rpow hn]
  · rfl

@[simp, grind =]
theorem vgSaturation_zero {p : VanGenuchtenParams} (hp : p.IsPhysical) : vgSaturation p 0 = 1 :=
  vgSaturation_of_nonneg hp le_rfl

/-- For physical van Genuchten parameters, $S(\Psi) \in (0, 1]$ for all $\Psi \in \mathbb{R}$. -/
theorem vgSaturation_mem_Ioc {p : VanGenuchtenParams} (hp : p.IsPhysical) (ψ : ℝ) :
    vgSaturation p ψ ∈ Set.Ioc 0 1 := by
  rw [vgSaturation]; split_ifs with hψ
  · have hw : 0 ≤ (p.soil.alphaV * |ψ|) ^ p.nV :=
      Real.rpow_nonneg (mul_nonneg hp.1.2.2.2.2.le (abs_nonneg ψ)) p.nV
    exact ⟨Real.rpow_pos_of_pos (by linarith) (-p.mV),
      by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_nonpos.mpr hp.2.2.1.le)⟩
  · exact ⟨zero_lt_one, le_rfl⟩

/-- Strict monotonicity of van Genuchten saturation on $(-\infty, 0]$. -/
theorem strictMonoOn_vgSaturation_Iic {p : VanGenuchtenParams} (hp : p.IsPhysical) :
    StrictMonoOn (vgSaturation p) (Set.Iic 0) := by
  intro ψ₁ hψ₁ ψ₂ hψ₂ hlt
  have hle₁ : ψ₁ ≤ 0 := hψ₁; have hle₂ : ψ₂ ≤ 0 := hψ₂; have hα : 0 < p.soil.alphaV := hp.1.2.2.2.2
  have habs : |ψ₂| < |ψ₁| := by rw [abs_of_nonpos hle₂, abs_of_nonpos hle₁]; linarith
  have ha₂ : 0 ≤ p.soil.alphaV * |ψ₂| := mul_nonneg hα.le (abs_nonneg ψ₂)
  have hpow : (p.soil.alphaV * |ψ₂|) ^ p.nV < (p.soil.alphaV * |ψ₁|) ^ p.nV :=
    Real.rpow_lt_rpow ha₂ (mul_lt_mul_of_pos_left habs hα) (by linarith [hp.2.1])
  have hb₂_pos : 0 < 1 + (p.soil.alphaV * |ψ₂|) ^ p.nV := by linarith [Real.rpow_nonneg ha₂ p.nV]
  have hb₁_pos : 0 < 1 + (p.soil.alphaV * |ψ₁|) ^ p.nV := by linarith
  simp only [vgSaturation, hle₁, hle₂, ↓reduceIte, Real.rpow_neg hb₁_pos.le,
    Real.rpow_neg hb₂_pos.le]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos hb₂_pos p.mV)
    (Real.rpow_lt_rpow hb₂_pos.le (by linarith) hp.2.2.1)

/-- On $\Psi \ge 0$, the specific saturation derivative vanishes. -/
theorem vgSpecificSatDeriv_of_nonneg (p : VanGenuchtenParams) {ψ : ℝ} (hψ : 0 ≤ ψ) :
    vgSpecificSatDeriv p ψ = 0 := by
  rw [vgSpecificSatDeriv_def p ψ]; simp [not_lt.mpr hψ]
@[simp, grind =]
theorem vgSpecificSatDeriv_zero (p : VanGenuchtenParams) : vgSpecificSatDeriv p 0 = 0 :=
  vgSpecificSatDeriv_of_nonneg p le_rfl

/-- On $\Psi < 0$, the specific saturation derivative is strictly positive. -/
theorem vgSpecificSatDeriv_pos_of_neg {p : VanGenuchtenParams} (hp : p.IsPhysical) {ψ : ℝ}
    (hψ : ψ < 0) : 0 < vgSpecificSatDeriv p ψ := by
  simp only [vgSpecificSatDeriv, hψ, ↓reduceIte]
  have hα : 0 < p.soil.alphaV := hp.1.2.2.2.2; have hn : 0 < p.nV := by linarith [hp.2.1]
  have hm : 0 < p.mV := hp.2.2.1
  have ha : 0 < p.soil.alphaV * |ψ| := mul_pos hα (abs_pos.mpr hψ.ne)
  have hbase : 0 < 1 + (p.soil.alphaV * |ψ|) ^ p.nV := by linarith [Real.rpow_pos_of_pos ha p.nV]
  positivity

private lemma abs_vgSaturation_sub_one_le {p : VanGenuchtenParams} (hp : p.IsPhysical) (t : ℝ) :
    |t|⁻¹ * |vgSaturation p t - 1| ≤ p.soil.alphaV ^ p.nV * |t| ^ (p.nV - 1) := by
  have hα : 0 < p.soil.alphaV := hp.1.2.2.2.2
  by_cases ht : 0 ≤ t
  · rw [vgSaturation_of_nonneg hp ht, sub_self, abs_zero, mul_zero]
    exact mul_nonneg (Real.rpow_nonneg hα.le _) (Real.rpow_nonneg (abs_nonneg t) _)
  · push Not at ht
    have ht_le : t ≤ 0 := ht.le; have ht_abs : 0 < |t| := abs_pos.mpr ht.ne
    let w := (p.soil.alphaV * |t|) ^ p.nV
    have hw : 0 ≤ w := Real.rpow_nonneg (mul_nonneg hα.le ht_abs.le) p.nV
    have h1w : 1 ≤ 1 + w := by linarith
    have hm_le : (1 + w) ^ (-1 : ℝ) ≤ (1 + w) ^ (-p.mV) :=
      Real.rpow_le_rpow_of_exponent_le h1w (by linarith [hp.2.2.2])
    have hm_ub : (1 + w) ^ (-p.mV) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le h1w (neg_nonpos.mpr hp.2.2.1.le)
    have hdiff : |(1 + w) ^ (-p.mV) - 1| ≤ w := by
      rw [abs_of_nonpos (sub_nonpos.mpr hm_ub), neg_sub]
      have hinv : (1 + w) ^ (-1 : ℝ) = (1 + w)⁻¹ := Real.rpow_neg_one (1 + w)
      have hdiv : 1 - (1 + w)⁻¹ = w / (1 + w) := by
        have hpos : (1 + w) ≠ 0 := by linarith
        field_simp; ring
      exact (by linarith : 1 - (1 + w) ^ (-p.mV) ≤ 1 - (1 + w)⁻¹).trans
        (hdiv.le.trans (div_le_self hw h1w))
    have hw_split : w = p.soil.alphaV ^ p.nV * (|t| ^ (p.nV - 1) * |t|) := by
      have ht_pow : |t| ^ p.nV = |t| ^ (p.nV - 1) * |t| := by
        simpa [sub_add_cancel] using Real.rpow_add_one ht_abs.ne' (p.nV - 1)
      dsimp only [w]; rw [Real.mul_rpow hα.le ht_abs.le, ht_pow]
    simp only [vgSaturation, ht_le, ↓reduceIte]
    exact (mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr ht_abs.le)).trans_eq
      (by rw [hw_split]; field_simp [ht_abs.ne'])

/-- Everywhere differentiability of van Genuchten saturation on $\mathbb{R}$, including at
$\Psi = 0$ via $n_v > 1$. -/
theorem hasDerivAt_vgSaturation {p : VanGenuchtenParams} (hp : p.IsPhysical) (ψ : ℝ) :
    HasDerivAt (vgSaturation p) (vgSpecificSatDeriv p ψ) ψ := by
  rcases lt_trichotomy ψ 0 with hψ | rfl | hψ
  · have ha : 0 < -p.soil.alphaV * ψ := by nlinarith [hp.1.2.2.2.2]
    have hv_pos : 0 < 1 + (-p.soil.alphaV * ψ) ^ p.nV := by
      linarith [Real.rpow_pos_of_pos ha p.nV]
    have hcomp := ((((hasDerivAt_id ψ).const_mul (-p.soil.alphaV)).rpow_const
      (p := p.nV) (Or.inl ha.ne')).const_add 1).rpow_const (p := -p.mV) (Or.inl hv_pos.ne')
    have heq : (fun x : ℝ ↦ (1 + (-p.soil.alphaV * x) ^ p.nV) ^ (-p.mV)) =ᶠ[𝓝 ψ]
        vgSaturation p := by
      filter_upwards [isOpen_Iio.mem_nhds hψ] with x hx
      have hx_le : x ≤ 0 := hx.le
      have hx_abs : -p.soil.alphaV * x = p.soil.alphaV * |x| := by rw [abs_of_neg hx]; ring
      simp [vgSaturation, hx_le, hx_abs]
    have habs : -p.soil.alphaV * id ψ = p.soil.alphaV * |ψ| := by
      simp only [id_eq, abs_of_neg hψ]; ring
    refine (hcomp.congr_of_eventuallyEq heq.symm).congr_deriv ?_
    simp only [vgSpecificSatDeriv, hψ, ↓reduceIte]; rw [habs]; ring
  · rw [vgSpecificSatDeriv_zero, hasDerivAt_iff_tendsto]
    have hn1 : 0 < p.nV - 1 := sub_pos.mpr hp.2.1
    have hcont : ContinuousAt (fun t : ℝ ↦ p.soil.alphaV ^ p.nV * |t| ^ (p.nV - 1)) 0 :=
      continuousAt_const.mul (continuous_abs.continuousAt.rpow_const (Or.inr hn1.le))
    have htend : Tendsto (fun t : ℝ ↦ p.soil.alphaV ^ p.nV * |t| ^ (p.nV - 1)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hn1.ne'] using hcont.tendsto
    exact squeeze_zero (fun _ ↦ by positivity)
      (fun t ↦ by simpa [vgSaturation_zero hp] using abs_vgSaturation_sub_one_le hp t) htend
  · rw [vgSpecificSatDeriv_of_nonneg p hψ.le]
    have heq : vgSaturation p =ᶠ[𝓝 ψ] fun _ : ℝ ↦ (1 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hψ] with x hx
      exact vgSaturation_of_nonneg hp hx.le
    exact (hasDerivAt_const ψ (1 : ℝ)).congr_of_eventuallyEq heq

/-- Continuity of van Genuchten saturation across $\mathbb{R}$. -/
theorem continuous_vgSaturation {p : VanGenuchtenParams} (hp : p.IsPhysical) :
    Continuous (vgSaturation p) :=
  continuous_iff_continuousAt.mpr fun ψ ↦ (hasDerivAt_vgSaturation hp ψ).continuousAt

/-- Exact derivative of van Genuchten volumetric water content: $d\theta/d\Psi = C(\Psi)$. -/
theorem hasDerivAt_vgWaterContent {p : VanGenuchtenParams} (hp : p.IsPhysical) (ψ : ℝ) :
    HasDerivAt (vgWaterContent p) (vgMoistureCapacity p ψ) ψ :=
  ((hasDerivAt_vgSaturation hp ψ).const_mul p.soil.porosity).const_add p.soil.thetaR

/-- On $\Psi \ge 0$, van Genuchten moisture capacity vanishes. -/
theorem vgMoistureCapacity_of_nonneg (p : VanGenuchtenParams) {ψ : ℝ} (hψ : 0 ≤ ψ) :
    vgMoistureCapacity p ψ = 0 := by
  rw [vgMoistureCapacity, vgSpecificSatDeriv_of_nonneg p hψ, mul_zero]
@[simp, grind =]
theorem vgMoistureCapacity_zero (p : VanGenuchtenParams) : vgMoistureCapacity p 0 = 0 :=
  vgMoistureCapacity_of_nonneg p le_rfl

/-- On $\Psi < 0$, van Genuchten moisture capacity is strictly positive. -/
theorem vgMoistureCapacity_pos_of_neg {p : VanGenuchtenParams} (hp : p.IsPhysical) {ψ : ℝ}
    (hψ : ψ < 0) : 0 < vgMoistureCapacity p ψ :=
  mul_pos (PorousMediumSoil.porosity_pos hp.1) (vgSpecificSatDeriv_pos_of_neg hp hψ)

/-- Nonnegativity of van Genuchten moisture capacity across all pressure heads $\Psi$. -/
theorem vgMoistureCapacity_nonneg {p : VanGenuchtenParams} (hp : p.IsPhysical) (ψ : ℝ) :
    0 ≤ vgMoistureCapacity p ψ := by
  by_cases hψ : ψ < 0
  · exact (vgMoistureCapacity_pos_of_neg hp hψ).le
  · rw [vgMoistureCapacity_of_nonneg p (not_lt.mp hψ)]

/-- van Genuchten–Mualem relative conductivity
$K_r(\Psi) = S(\Psi)^{1/2} [1 - (1 - S(\Psi)^{1/m_v})^{m_v}]^2$. -/
noncomputable def vgRelCond (p : VanGenuchtenParams) (ψ : ℝ) : ℝ :=
  (vgSaturation p ψ) ^ (1 / 2 : ℝ) * (1 - (1 - (vgSaturation p ψ) ^ (1 / p.mV)) ^ p.mV) ^ 2
theorem vgRelCond_def (p : VanGenuchtenParams) (ψ : ℝ) :
    vgRelCond p ψ = (vgSaturation p ψ) ^ (1 / 2 : ℝ) *
      (1 - (1 - (vgSaturation p ψ) ^ (1 / p.mV)) ^ p.mV) ^ 2 := by rfl

/-- Expanded pressure-head expression for Mualem relative hydraulic conductivity on $\Psi \le 0$. -/
noncomputable def vgRelCondExpanded (p : VanGenuchtenParams) (ψ : ℝ) : ℝ :=
  (1 - (p.soil.alphaV * |ψ|) ^ (p.nV - 1) * (1 + (p.soil.alphaV * |ψ|) ^ p.nV) ^ (-p.mV)) ^ 2 /
    (1 + (p.soil.alphaV * |ψ|) ^ p.nV) ^ (p.mV / 2)
theorem vgRelCondExpanded_def (p : VanGenuchtenParams) (ψ : ℝ) :
    vgRelCondExpanded p ψ = (1 - (p.soil.alphaV * |ψ|) ^ (p.nV - 1) *
        (1 + (p.soil.alphaV * |ψ|) ^ p.nV) ^ (-p.mV)) ^ 2 /
      (1 + (p.soil.alphaV * |ψ|) ^ p.nV) ^ (p.mV / 2) := by rfl

/-- Under Mualem's relation $m_v = 1 - 1 / n_v$ and $\Psi \le 0$, `vgRelCond` coincides identically
with `vgRelCondExpanded`. -/
theorem vgRelCond_eq_vgRelCondExpanded {p : VanGenuchtenParams} (hp : p.IsMualem) {ψ : ℝ}
    (hψ : ψ ≤ 0) : vgRelCond p ψ = vgRelCondExpanded p ψ := by
  have hphys : p.IsPhysical := hp.1; have hn : p.nV ≠ 0 := by linarith [hphys.2.1]
  let a := p.soil.alphaV * |ψ|
  have ha : 0 ≤ a := mul_nonneg hphys.1.2.2.2.2.le (abs_nonneg ψ)
  have han : 0 ≤ a ^ p.nV := Real.rpow_nonneg ha p.nV
  let B := 1 + a ^ p.nV; have hB : 0 < B := by linarith
  have hS : vgSaturation p ψ = B ^ (-p.mV) := by simp [vgSaturation, hψ, B, a]
  have hShalf : (vgSaturation p ψ) ^ (1 / 2 : ℝ) = (B ^ (p.mV / 2))⁻¹ := by
    have hexp : -p.mV * (1 / 2 : ℝ) = -(p.mV / 2) := by ring
    rw [hS, ← Real.rpow_mul hB.le, hexp, Real.rpow_neg hB.le]
  have hSinv : 1 - (vgSaturation p ψ) ^ (1 / p.mV) = a ^ p.nV * B⁻¹ := by
    have hexp : -p.mV * (1 / p.mV) = -1 := by field_simp [hphys.2.2.1.ne']
    rw [hS, ← Real.rpow_mul hB.le, hexp, Real.rpow_neg_one]
    have hBne : B ≠ 0 := hB.ne'
    exact (by field_simp [hBne] : 1 - B⁻¹ = (B - 1) * B⁻¹).trans (by simp [B])
  have hinner : (1 - (vgSaturation p ψ) ^ (1 / p.mV)) ^ p.mV = a ^ (p.nV - 1) * B ^ (-p.mV) := by
    have hnm : p.nV * p.mV = p.nV - 1 := by rw [hp.2]; field_simp [hn]
    have hexpB : -1 * p.mV = -p.mV := by ring
    rw [hSinv, Real.mul_rpow han (inv_nonneg.mpr hB.le), ← Real.rpow_mul ha, hnm,
      ← Real.rpow_neg_one B, ← Real.rpow_mul hB.le, hexpB]
  rw [vgRelCond, vgRelCondExpanded, hShalf, hinner]; dsimp only [B, a]; ring

/-- On $\Psi \ge 0$, van Genuchten relative hydraulic conductivity equals $1$. -/
theorem vgRelCond_of_nonneg {p : VanGenuchtenParams} (hp : p.IsPhysical) {ψ : ℝ} (hψ : 0 ≤ ψ) :
    vgRelCond p ψ = 1 := by
  rw [vgRelCond, vgSaturation_of_nonneg hp hψ, Real.one_rpow, Real.one_rpow, sub_self,
    Real.zero_rpow hp.2.2.1.ne']; norm_num
@[simp, grind =]
theorem vgRelCond_zero {p : VanGenuchtenParams} (hp : p.IsPhysical) : vgRelCond p 0 = 1 :=
  vgRelCond_of_nonneg hp le_rfl

/-- Bounds $0 \le K_r(\Psi) \le 1$ for van Genuchten relative hydraulic conductivity. -/
theorem vgRelCond_bounds {p : VanGenuchtenParams} (hp : p.IsPhysical) (ψ : ℝ) :
    0 ≤ vgRelCond p ψ ∧ vgRelCond p ψ ≤ 1 := by
  have hS := vgSaturation_mem_Ioc hp ψ; have hS₀ : 0 ≤ vgSaturation p ψ := hS.1.le
  have hm : 0 ≤ p.mV := hp.2.2.1.le
  refine ⟨mul_nonneg (Real.rpow_nonneg hS₀ _) (sq_nonneg _), ?_⟩
  have h1 : (vgSaturation p ψ) ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hS₀ hS.2 (by norm_num)
  have h2 : 0 ≤ 1 - (vgSaturation p ψ) ^ (1 / p.mV) :=
    sub_nonneg.mpr (Real.rpow_le_one hS₀ hS.2 (div_nonneg zero_le_one hm))
  have h3 : 1 - (vgSaturation p ψ) ^ (1 / p.mV) ≤ 1 := sub_le_self 1 (Real.rpow_nonneg hS₀ _)
  have h4 : 0 ≤ (1 - (vgSaturation p ψ) ^ (1 / p.mV)) ^ p.mV := Real.rpow_nonneg h2 _
  have h5 : (1 - (vgSaturation p ψ) ^ (1 / p.mV)) ^ p.mV ≤ 1 := Real.rpow_le_one h2 h3 hm
  have hsq : (1 - (1 - (vgSaturation p ψ) ^ (1 / p.mV)) ^ p.mV) ^ 2 ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr h5) (sub_le_self 1 h4)
  have hsq₀ : 0 ≤ (1 - (1 - (vgSaturation p ψ) ^ (1 / p.mV)) ^ p.mV) ^ 2 := sq_nonneg _
  rw [vgRelCond]; nlinarith [Real.rpow_nonneg hS₀ (1 / 2 : ℝ)]

/-- van Genuchten unsaturated hydraulic conductivity $K(\Psi) = K_s K_r(\Psi)$. -/
noncomputable def vgUnsatCond (p : VanGenuchtenParams) (ψ : ℝ) : ℝ := p.soil.kS * vgRelCond p ψ
theorem vgUnsatCond_def (p : VanGenuchtenParams) (ψ : ℝ) :
    vgUnsatCond p ψ = p.soil.kS * vgRelCond p ψ := by rfl

/-- On $\Psi \ge 0$, unsaturated hydraulic conductivity equals $K_s$. -/
theorem vgUnsatCond_of_nonneg {p : VanGenuchtenParams} (hp : p.IsPhysical) {ψ : ℝ} (hψ : 0 ≤ ψ) :
    vgUnsatCond p ψ = p.soil.kS := by rw [vgUnsatCond, vgRelCond_of_nonneg hp hψ, mul_one]

/-- Bounds $0 \le K(\Psi) \le K_s$ for van Genuchten unsaturated hydraulic conductivity. -/
theorem vgUnsatCond_bounds {p : VanGenuchtenParams} (hp : p.IsPhysical) (ψ : ℝ) :
    0 ≤ vgUnsatCond p ψ ∧ vgUnsatCond p ψ ≤ p.soil.kS := by
  have hkS : 0 ≤ p.soil.kS := hp.1.2.2.2.1.le; obtain ⟨h₀, h₁⟩ := vgRelCond_bounds hp ψ
  exact ⟨mul_nonneg hkS h₀, by rw [vgUnsatCond]; linarith [mul_le_mul_of_nonneg_left h₁ hkS]⟩

/-- van Genuchten Leverett $J$-function $J(S) = -(S^{-1/m_v} - 1)^{1/n_v}$. -/
noncomputable def vgLeverettJ (p : VanGenuchtenParams) (S : ℝ) : ℝ :=
  -((S ^ (-1 / p.mV) - 1) ^ (1 / p.nV))
theorem vgLeverettJ_def (p : VanGenuchtenParams) (S : ℝ) :
    vgLeverettJ p S = -((S ^ (-1 / p.mV) - 1) ^ (1 / p.nV)) := by rfl

/-- For physical van Genuchten parameters and $S \in (0, 1]$, $J(S) \le 0$. -/
theorem vgLeverettJ_nonpos {p : VanGenuchtenParams} (hp : p.IsPhysical) {S : ℝ} (hS₀ : 0 < S)
    (hS₁ : S ≤ 1) : vgLeverettJ p S ≤ 0 := by
  have hpow_le : S ^ (1 / p.mV) ≤ 1 :=
    Real.rpow_le_one hS₀.le hS₁ (div_nonneg zero_le_one hp.2.2.1.le)
  have hone_le : 1 ≤ S ^ (-1 / p.mV) := by
    rw [neg_div, Real.rpow_neg hS₀.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hS₀ _)).mpr hpow_le
  exact neg_nonpos.mpr (Real.rpow_nonneg (sub_nonneg.mpr hone_le) _)

/-- Exact Leverett head inversion $(1 / \alpha_v) J(S(\Psi)) = \Psi$ on $\Psi \le 0$. -/
theorem vgCapillaryRise_mul_leverettJ_eq {p : VanGenuchtenParams} (hp : p.IsPhysical) {ψ : ℝ}
    (hψ : ψ ≤ 0) : (1 / p.soil.alphaV) * vgLeverettJ p (vgSaturation p ψ) = ψ := by
  have hα : 0 < p.soil.alphaV := hp.1.2.2.2.2; have hn : p.nV ≠ 0 := by linarith [hp.2.1]
  let a := p.soil.alphaV * |ψ|; have ha : 0 ≤ a := mul_nonneg hα.le (abs_nonneg ψ)
  let B := 1 + a ^ p.nV; have hB : 0 < B := by linarith [Real.rpow_nonneg ha p.nV]
  have hS : vgSaturation p ψ = B ^ (-p.mV) := by simp [vgSaturation, hψ, B, a]
  have h1 : (vgSaturation p ψ) ^ (-1 / p.mV) - 1 = a ^ p.nV := by
    have hexp : -p.mV * (-1 / p.mV) = 1 := by field_simp [hp.2.2.1.ne']
    rw [hS, ← Real.rpow_mul hB.le, hexp, Real.rpow_one]; simp [B]
  have h2 : (a ^ p.nV) ^ (1 / p.nV) = a := by
    have hexp : p.nV * (1 / p.nV) = 1 := by field_simp [hn]
    rw [← Real.rpow_mul ha, hexp, Real.rpow_one]
  have habs : a = -(p.soil.alphaV * ψ) := by simp [a, abs_of_nonpos hψ]
  rw [vgLeverettJ, h1, h2, habs, neg_neg]; field_simp [hα.ne']

/-- Inverse pressure-head map $\Psi(\theta) = (1 / \alpha_v) J((\theta - \theta_r)/\phi)$. -/
noncomputable def vgInverseHead (p : VanGenuchtenParams) (θ : ℝ) : ℝ :=
  (1 / p.soil.alphaV) * vgLeverettJ p (p.soil.saturationOfWaterContent θ)
theorem vgInverseHead_def (p : VanGenuchtenParams) (θ : ℝ) :
    vgInverseHead p θ = (1 / p.soil.alphaV) * vgLeverettJ p (p.soil.saturationOfWaterContent θ) :=
  by rfl

/-- Applying `vgInverseHead` to `vgWaterContent p ψ` recovers $\Psi$ for all $\Psi \le 0$. -/
@[simp, grind =]
theorem vgInverseHead_vgWaterContent {p : VanGenuchtenParams} (hp : p.IsPhysical) {ψ : ℝ}
    (hψ : ψ ≤ 0) : vgInverseHead p (vgWaterContent p ψ) = ψ := by
  rw [vgInverseHead, vgWaterContent,
    PorousMediumSoil.saturationOfWaterContent_waterContentOfSaturation hp.1,
    vgCapillaryRise_mul_leverettJ_eq hp hψ]

/-- van Genuchten unsaturated diffusivity $D(\theta) = K(\Psi(\theta)) / C(\Psi(\theta))$. -/
noncomputable def vgUnsatDiffusivity (p : VanGenuchtenParams) (θ : ℝ) : ℝ :=
  vgUnsatCond p (vgInverseHead p θ) / vgMoistureCapacity p (vgInverseHead p θ)
theorem vgUnsatDiffusivity_def (p : VanGenuchtenParams) (θ : ℝ) :
    vgUnsatDiffusivity p θ =
      vgUnsatCond p (vgInverseHead p θ) / vgMoistureCapacity p (vgInverseHead p θ) := by rfl

/-- Compatibility identity $D(\theta(\Psi)) C(\Psi) = K(\Psi)$ on $\Psi < 0$. -/
theorem vgUnsatDiffusivity_mul_vgMoistureCapacity_eq {p : VanGenuchtenParams} (hp : p.IsPhysical)
    {ψ : ℝ} (hψ : ψ < 0) :
    vgUnsatDiffusivity p (vgWaterContent p ψ) * vgMoistureCapacity p ψ = vgUnsatCond p ψ := by
  rw [vgUnsatDiffusivity, vgInverseHead_vgWaterContent hp hψ.le]
  exact div_mul_cancel₀ _ (vgMoistureCapacity_pos_of_neg hp hψ).ne'

/-- Parameters of the Bear hydrodynamic dispersion and Millington–Quirk diffusion tensor. -/
@[ext]
structure DispersionTensorParams where
  /-- Longitudinal dispersivity $\lambda_L$. -/
  lambdaL : ℝ
  /-- Transverse dispersivity $\lambda_T$. -/
  lambdaT : ℝ
  /-- Molecular diffusion coefficient in free water $\lambda_m$. -/
  lambdaM : ℝ
  /-- Saturated volumetric water content $\theta_s$. -/
  thetaS : ℝ

/-- Physical admissibility: $0 \le \lambda_T \le \lambda_L$, $0 \le \lambda_m$,
$0 < \theta_s \le 1$. -/
def DispersionTensorParams.IsPhysical (d : DispersionTensorParams) : Prop :=
  0 ≤ d.lambdaT ∧ d.lambdaT ≤ d.lambdaL ∧ 0 ≤ d.lambdaM ∧ 0 < d.thetaS ∧ d.thetaS ≤ 1
theorem DispersionTensorParams.isPhysical_def (d : DispersionTensorParams) :
    d.IsPhysical = (0 ≤ d.lambdaT ∧ d.lambdaT ≤ d.lambdaL ∧ 0 ≤ d.lambdaM ∧ 0 < d.thetaS ∧
      d.thetaS ≤ 1) := by rfl
@[grind =]
theorem DispersionTensorParams.isPhysical_iff (d : DispersionTensorParams) :
    d.IsPhysical ↔ 0 ≤ d.lambdaT ∧ d.lambdaT ≤ d.lambdaL ∧ 0 ≤ d.lambdaM ∧ 0 < d.thetaS ∧
      d.thetaS ≤ 1 := by
  rw [DispersionTensorParams.isPhysical_def d]

/-- Millington–Quirk liquid-phase tortuosity factor $\tau(\theta) = \theta^{7/3} / \theta_s^2$. -/
noncomputable def millingtonQuirkTortuosity (θs θ : ℝ) : ℝ := θ ^ (7 / 3 : ℝ) / θs ^ 2
theorem millingtonQuirkTortuosity_def (θs θ : ℝ) :
    millingtonQuirkTortuosity θs θ = θ ^ (7 / 3 : ℝ) / θs ^ 2 := by rfl

@[simp, grind =]
theorem millingtonQuirkTortuosity_zero (θs : ℝ) : millingtonQuirkTortuosity θs 0 = 0 := by
  have hexp : (7 / 3 : ℝ) ≠ 0 := by norm_num
  simp [millingtonQuirkTortuosity, Real.zero_rpow hexp]

/-- Nonnegativity of Millington–Quirk tortuosity for $\theta_s > 0$ and $\theta \ge 0$. -/
theorem millingtonQuirkTortuosity_nonneg {θs θ : ℝ} (hθs : 0 < θs) (hθ : 0 ≤ θ) :
    0 ≤ millingtonQuirkTortuosity θs θ :=
  div_nonneg (Real.rpow_nonneg hθ _) (pow_pos hθs 2).le

/-- Monotonicity of Millington–Quirk tortuosity on $[0, \infty)$ for $\theta_s > 0$. -/
theorem monotoneOn_millingtonQuirkTortuosity {θs : ℝ} (hθs : 0 < θs) :
    MonotoneOn (millingtonQuirkTortuosity θs) (Set.Ici 0) := fun _ hθ₁ _ _ hle ↦
  div_le_div_of_nonneg_right (Real.rpow_le_rpow hθ₁ hle (by norm_num)) (pow_pos hθs 2).le

/-- Pore-water velocity vector $\mathbf{v} = \mathbf{q} / \theta$, set to $0$ when $\theta = 0$. -/
noncomputable def fluidVelocityVec {n : ℕ} (θ : ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := if θ = 0 then 0 else θ⁻¹ • q
theorem fluidVelocityVec_def {n : ℕ} (θ : ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    fluidVelocityVec θ q = if θ = 0 then 0 else θ⁻¹ • q := by rfl
@[simp, grind =]
theorem fluidVelocityVec_zero_left {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) :
    fluidVelocityVec 0 q = 0 := by simp [fluidVelocityVec]
@[simp, grind =]
theorem fluidVelocityVec_zero_right {n : ℕ} (θ : ℝ) :
    fluidVelocityVec θ (0 : EuclideanSpace ℝ (Fin n)) = 0 := by simp [fluidVelocityVec]

/-- For $\theta \ne 0$, `fluidVelocityVec θ q` equals $\theta^{-1} \mathbf{q}$. -/
theorem fluidVelocityVec_of_ne_zero {n : ℕ} {θ : ℝ} (hθ : θ ≠ 0)
    (q : EuclideanSpace ℝ (Fin n)) : fluidVelocityVec θ q = θ⁻¹ • q := by
  simp [fluidVelocityVec, hθ]

/-- Bear two-dimensional dispersion tensor $\mathbf{D}(\theta, \mathbf{q})$. -/
noncomputable def bearDispersionTensor2D (d : DispersionTensorParams) (θ : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  let v := fluidVelocityVec θ q
  let s := ‖v‖
  let hyd :=
    if s = 0 then (0 : Matrix (Fin 2) (Fin 2) ℝ)
    else (d.lambdaT * s) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      ((d.lambdaL - d.lambdaT) / s) • Matrix.of (fun i j ↦ v i * v j)
  hyd + (millingtonQuirkTortuosity d.thetaS θ * d.lambdaM) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
theorem bearDispersionTensor2D_def (d : DispersionTensorParams) (θ : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    bearDispersionTensor2D d θ q =
      (let v := fluidVelocityVec θ q; let s := ‖v‖
       (if s = 0 then (0 : Matrix (Fin 2) (Fin 2) ℝ)
        else (d.lambdaT * s) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          ((d.lambdaL - d.lambdaT) / s) • Matrix.of (fun i j ↦ v i * v j)) +
         (millingtonQuirkTortuosity d.thetaS θ * d.lambdaM) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
  by rfl

/-- Horizontal normal component $D_{xx}$ of Bear's 2D dispersion tensor when
$|\mathbf{v}| \ne 0$. -/
theorem bearDispersionTensor2D_apply_zero_zero (d : DispersionTensorParams) (θ : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (hs : ‖fluidVelocityVec θ q‖ ≠ 0) :
    bearDispersionTensor2D d θ q 0 0 =
      d.lambdaT * ‖fluidVelocityVec θ q‖ +
        (d.lambdaL - d.lambdaT) * (fluidVelocityVec θ q 0 ^ 2 / ‖fluidVelocityVec θ q‖) +
        millingtonQuirkTortuosity d.thetaS θ * d.lambdaM := by
  rw [bearDispersionTensor2D_def d θ q]
  simp only [hs, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, Matrix.of_apply, smul_eq_mul]; ring

/-- Off-diagonal shear component $D_{xz}$ of Bear's 2D dispersion tensor when
$|\mathbf{v}| \ne 0$. -/
theorem bearDispersionTensor2D_apply_zero_one (d : DispersionTensorParams) (θ : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (hs : ‖fluidVelocityVec θ q‖ ≠ 0) :
    bearDispersionTensor2D d θ q 0 1 =
      (d.lambdaL - d.lambdaT) *
        (fluidVelocityVec θ q 0 * fluidVelocityVec θ q 1 / ‖fluidVelocityVec θ q‖) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [bearDispersionTensor2D_def d θ q]
  simp only [hs, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply_ne h01, Matrix.of_apply, smul_eq_mul]; ring

/-- Vertical normal component $D_{zz}$ of Bear's 2D dispersion tensor when $|\mathbf{v}| \ne 0$. -/
theorem bearDispersionTensor2D_apply_one_one (d : DispersionTensorParams) (θ : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (hs : ‖fluidVelocityVec θ q‖ ≠ 0) :
    bearDispersionTensor2D d θ q 1 1 =
      d.lambdaT * ‖fluidVelocityVec θ q‖ +
        (d.lambdaL - d.lambdaT) * (fluidVelocityVec θ q 1 ^ 2 / ‖fluidVelocityVec θ q‖) +
        millingtonQuirkTortuosity d.thetaS θ * d.lambdaM := by
  rw [bearDispersionTensor2D_def d θ q]
  simp only [hs, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, Matrix.of_apply, smul_eq_mul]; ring

/-- Symmetry $D^T = D$ of the Bear 2D dispersion tensor. -/
theorem isSymm_bearDispersionTensor2D (d : DispersionTensorParams) (θ : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) : (bearDispersionTensor2D d θ q).IsSymm := by
  ext i j; simp only [bearDispersionTensor2D_def d θ q, Matrix.transpose_apply]
  split_ifs <;> simp [Matrix.one_apply, eq_comm, mul_comm (fluidVelocityVec θ q j)]

private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

/-- Exact quadratic-form identity for the Bear 2D dispersion tensor on $\xi \in \mathbb{R}^2$. -/
theorem dotProduct_bearDispersionTensor2D_mulVec (d : DispersionTensorParams) (θ : ℝ)
    (q ξ : EuclideanSpace ℝ (Fin 2)) :
    let v := fluidVelocityVec θ q; let s := ‖v‖; let τ := millingtonQuirkTortuosity d.thetaS θ
    (⇑ξ ⬝ᵥ (bearDispersionTensor2D d θ q *ᵥ ⇑ξ)) =
      (d.lambdaT * s + τ * d.lambdaM) * ‖ξ‖ ^ 2 +
        if s = 0 then 0 else ((d.lambdaL - d.lambdaT) / s) * (⇑v ⬝ᵥ ⇑ξ) ^ 2 := by
  dsimp only; rw [norm_sq_fin2 ξ, bearDispersionTensor2D]
  split_ifs with hs <;> simp [hs, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.one_apply] <;>
    ring

/-- Bilateral spectral bounds $(\lambda_T |\mathbf{v}| + \tau \lambda_m) \|\xi\|^2 \le \xi^T D \xi
\le (\lambda_L |\mathbf{v}| + \tau \lambda_m) \|\xi\|^2$ for the Bear 2D dispersion tensor. -/
theorem bearDispersionTensor2D_quadratic_bounds {d : DispersionTensorParams} {θ : ℝ}
    (hlamT : 0 ≤ d.lambdaT) (hlamTL : d.lambdaT ≤ d.lambdaL) (hlamM : 0 ≤ d.lambdaM)
    (hθs : 0 < d.thetaS) (hθ : 0 ≤ θ) (q ξ : EuclideanSpace ℝ (Fin 2)) :
    let s := ‖fluidVelocityVec θ q‖; let τ := millingtonQuirkTortuosity d.thetaS θ
    0 ≤ d.lambdaT * s * ‖ξ‖ ^ 2 + τ * d.lambdaM * ‖ξ‖ ^ 2 ∧
      d.lambdaT * s * ‖ξ‖ ^ 2 + τ * d.lambdaM * ‖ξ‖ ^ 2 ≤
        (⇑ξ ⬝ᵥ (bearDispersionTensor2D d θ q *ᵥ ⇑ξ)) ∧
      (⇑ξ ⬝ᵥ (bearDispersionTensor2D d θ q *ᵥ ⇑ξ)) ≤
        (d.lambdaL * s + τ * d.lambdaM) * ‖ξ‖ ^ 2 := by
  dsimp only
  let v := fluidVelocityVec θ q; let s := ‖v‖; let τ := millingtonQuirkTortuosity d.thetaS θ
  have hs_nonneg : 0 ≤ s := norm_nonneg v
  have hτ_nonneg : 0 ≤ τ := millingtonQuirkTortuosity_nonneg hθs hθ
  have hdiff : 0 ≤ d.lambdaL - d.lambdaT := sub_nonneg.mpr hlamTL
  refine ⟨by positivity, ?_, ?_⟩
  · rw [dotProduct_bearDispersionTensor2D_mulVec]
    have hrem :
        0 ≤ (if s = 0 then (0 : ℝ) else ((d.lambdaL - d.lambdaT) / s) * (⇑v ⬝ᵥ ⇑ξ) ^ 2) := by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (div_nonneg hdiff hs_nonneg) (sq_nonneg _)
    dsimp only [v, s, τ] at hrem ⊢; linarith
  · rw [dotProduct_bearDispersionTensor2D_mulVec]; dsimp only [v, s, τ]
    split_ifs with hs₀
    · rw [hs₀]; ring_nf; exact le_rfl
    · have hs_pos : 0 < ‖fluidVelocityVec θ q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hs₀)
      have hcs : (⇑(fluidVelocityVec θ q) ⬝ᵥ ⇑ξ) ^ 2 ≤ ‖fluidVelocityVec θ q‖ ^ 2 * ‖ξ‖ ^ 2 := by
        rw [norm_sq_fin2 (fluidVelocityVec θ q), norm_sq_fin2 ξ]
        simp only [dotProduct, Fin.sum_univ_two]
        nlinarith [sq_nonneg (fluidVelocityVec θ q 0 * ξ 1 - fluidVelocityVec θ q 1 * ξ 0)]
      have hterm := mul_le_mul_of_nonneg_left hcs (div_nonneg hdiff hs_pos.le)
      have hsimp : ((d.lambdaL - d.lambdaT) / ‖fluidVelocityVec θ q‖) *
            (‖fluidVelocityVec θ q‖ ^ 2 * ‖ξ‖ ^ 2) =
          (d.lambdaL - d.lambdaT) * ‖fluidVelocityVec θ q‖ * ‖ξ‖ ^ 2 := by field_simp [hs_pos.ne']
      linarith

/-- Square domain side length $L = 15.24\;\mathrm{m}$ for the 2D Green–Ampt infiltration tests. -/
noncomputable def table1DomainLength : ℝ := 15.24
theorem table1DomainLength_def : table1DomainLength = 15.24 := by rfl

/-- Gardner soil parameters for the 2D Green–Ampt tests. -/
noncomputable def table1GardnerSoil : PorousMediumSoil :=
  { thetaR := 0.150, thetaS := 0.450, kS := 0.10, alphaV := 0.164 }
theorem table1GardnerSoil_def :
    table1GardnerSoil = { thetaR := 0.150, thetaS := 0.450, kS := 0.10, alphaV := 0.164 } := by
  rfl

/-- Initial dry pressure head $\Psi_d = -15.24\;\mathrm{m}$ for the 2D Green–Ampt tests. -/
noncomputable def table1InitialHead : ℝ := -15.24
theorem table1InitialHead_def : table1InitialHead = -15.24 := by rfl

/-- Nonlinear iteration stopping tolerance $\epsilon = 10^{-6}$ for the 2D infiltration tests. -/
noncomputable def table1Tolerance : ℝ := 1e-6
theorem table1Tolerance_def : table1Tolerance = 1e-6 := by rfl

/-- Analytical Fourier-series truncation count $nt = 200$ for the 2D Green–Ampt solutions. -/
def table1SeriesTerms : ℕ := 200
theorem table1SeriesTerms_def : table1SeriesTerms = 200 := by rfl

/-- Grid of stabilization parameters $\nu \in \{0.6, 0.7, 0.8, 0.9, 1.0\}$ for SILF2. -/
noncomputable def table1NuGrid : List ℝ := [0.6, 0.7, 0.8, 0.9, 1.0]
theorem table1NuGrid_def : table1NuGrid = [0.6, 0.7, 0.8, 0.9, 1.0] := by rfl

/-- Physical admissibility of the 2D Green–Ampt Gardner soil parameters. -/
theorem isPhysical_table1GardnerSoil : table1GardnerSoil.IsPhysical := by
  simp only [PorousMediumSoil.isPhysical_iff, table1GardnerSoil]; norm_num

/-- Positivity and unsaturated-regime bounds for the 2D Green–Ampt benchmark constants. -/
theorem table1Benchmark_bounds :
    0 < table1DomainLength ∧ table1InitialHead < 0 ∧ 0 < table1Tolerance ∧
      0 < table1SeriesTerms ∧ (∀ ν ∈ table1NuGrid, 0 < ν) ∧
      gardnerSaturation table1GardnerSoil.alphaV table1InitialHead < 1 := by
  refine ⟨by norm_num [table1DomainLength], by norm_num [table1InitialHead],
    by norm_num [table1Tolerance], by decide, ?_, ?_⟩
  · intro ν hν; simp only [table1NuGrid, List.mem_cons, List.not_mem_nil, or_false] at hν
    rcases hν with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · rw [gardnerSaturation, Real.exp_lt_one_iff]; norm_num [table1GardnerSoil, table1InitialHead]

/-- van Genuchten–Mualem sandy soil parameters for the 2D Vauclin water table recharge
benchmark (Table 5, `Docts/Vaclintest.tex`). -/
noncomputable def table2VauclinSoil : VanGenuchtenParams :=
  ⟨⟨0.01, 0.3, 840, 0.033⟩, 4, 1 - 1 / 4⟩
lemma table2VauclinSoil_def :
    table2VauclinSoil = ⟨⟨0.01, 0.3, 840, 0.033⟩, 4, 1 - 1 / 4⟩ := by rfl

/-- Physical and Mualem admissibility of the Vauclin water table recharge benchmark soil. -/
theorem isMualem_table2VauclinSoil : table2VauclinSoil.IsMualem := by
  simp only [VanGenuchtenParams.isMualem_iff, VanGenuchtenParams.isPhysical_iff,
    PorousMediumSoil.isPhysical_iff, table2VauclinSoil]; norm_num

/-- van Genuchten–Mualem base soil parameters for the heterogeneous L-shaped benchmark. -/
noncomputable def table3HeterogeneousSoil : VanGenuchtenParams :=
  ⟨⟨0.12, 0.5, 6.944e-5, 0.02⟩, 3, 1 - 1 / 3⟩
lemma table3HeterogeneousSoil_def :
    table3HeterogeneousSoil = ⟨⟨0.12, 0.5, 6.944e-5, 0.02⟩, 3, 1 - 1 / 3⟩ := by rfl

/-- Physical and Mualem admissibility of the heterogeneous L-shaped benchmark soil. -/
theorem isMualem_table3HeterogeneousSoil : table3HeterogeneousSoil.IsMualem := by
  simp only [VanGenuchtenParams.isMualem_iff, VanGenuchtenParams.isPhysical_iff,
    PorousMediumSoil.isPhysical_iff, table3HeterogeneousSoil]; norm_num

/-- van Genuchten–Mualem loamy soil parameters for the 2D salt transport benchmark. -/
noncomputable def table4SaltSoil : VanGenuchtenParams :=
  ⟨⟨0.078, 0.43, 0.25, 3.6⟩, 1.56, 1 - 1 / 1.56⟩
lemma table4SaltSoil_def :
    table4SaltSoil = ⟨⟨0.078, 0.43, 0.25, 3.6⟩, 1.56, 1 - 1 / 1.56⟩ := by rfl

/-- Dispersion parameters for the 2D salt transport benchmark. -/
noncomputable def table4SaltDispersion : DispersionTensorParams :=
  { lambdaL := 0.5, lambdaT := 0.1, lambdaM := 0.0, thetaS := 0.43 }
lemma table4SaltDispersion_def :
    table4SaltDispersion = { lambdaL := 0.5, lambdaT := 0.1, lambdaM := 0.0, thetaS := 0.43 } := by
  rfl

/-- Physical and Mualem admissibility of the loamy soil salt-transport retention parameters. -/
theorem isMualem_table4SaltSoil : table4SaltSoil.IsMualem := by
  simp only [VanGenuchtenParams.isMualem_iff, VanGenuchtenParams.isPhysical_iff,
    PorousMediumSoil.isPhysical_iff, table4SaltSoil]; norm_num

/-- Physical admissibility of the loamy soil salt-transport dispersion parameters. -/
theorem isPhysical_table4SaltDispersion : table4SaltDispersion.IsPhysical := by
  simp only [DispersionTensorParams.isPhysical_iff, table4SaltDispersion]; norm_num

/-- van Genuchten–Mualem soil parameters for the surface drip-fertigation nitrate benchmark. -/
noncomputable def table5NitrateSoil : VanGenuchtenParams :=
  ⟨⟨0.047, 0.41, 1.96, 0.015⟩, 1.48, 1 - 1 / 1.48⟩
lemma table5NitrateSoil_def :
    table5NitrateSoil = ⟨⟨0.047, 0.41, 1.96, 0.015⟩, 1.48, 1 - 1 / 1.48⟩ := by rfl

/-- Tabulated dispersion parameters for the nitrate benchmark
($\lambda_m = 0.0015\;\mathrm{cm}^2/\mathrm{min}$). -/
noncomputable def table5NitrateDispersion : DispersionTensorParams :=
  { lambdaL := 0.32, lambdaT := 0.0032, lambdaM := 0.0015, thetaS := 0.41 }
lemma table5NitrateDispersion_def :
    table5NitrateDispersion =
      { lambdaL := 0.32, lambdaT := 0.0032, lambdaM := 0.0015, thetaS := 0.41 } := by rfl

/-- Hour-consistent dispersion parameters for the nitrate benchmark ($\lambda_m \times 60$). -/
noncomputable def table5NitrateDispersionHour : DispersionTensorParams :=
  { lambdaL := 0.32, lambdaT := 0.0032, lambdaM := 0.0015 * 60, thetaS := 0.41 }
lemma table5NitrateDispersionHour_def :
    table5NitrateDispersionHour =
      { lambdaL := 0.32, lambdaT := 0.0032, lambdaM := 0.0015 * 60, thetaS := 0.41 } := by rfl

/-- Physical and Mualem admissibility of the nitrate transport soil parameters. -/
theorem isMualem_table5NitrateSoil : table5NitrateSoil.IsMualem := by
  simp only [VanGenuchtenParams.isMualem_iff, VanGenuchtenParams.isPhysical_iff,
    PorousMediumSoil.isPhysical_iff, table5NitrateSoil]; norm_num

/-- Physical admissibility of the tabulated nitrate dispersion parameters. -/
theorem isPhysical_table5NitrateDispersion : table5NitrateDispersion.IsPhysical := by
  simp only [DispersionTensorParams.isPhysical_iff, table5NitrateDispersion]; norm_num

/-- Physical admissibility of the hour-converted nitrate dispersion parameters. -/
theorem isPhysical_table5NitrateDispersionHour : table5NitrateDispersionHour.IsPhysical := by
  simp only [DispersionTensorParams.isPhysical_iff, table5NitrateDispersionHour]; norm_num

/-- Saturated-zone behavior at the ponded entry pressure head $\Psi = 0.15\;\mathrm{cm}$. -/
theorem vgSaturation_table5NitrateSoil_ponded :
    vgSaturation table5NitrateSoil 0.15 = 1 ∧
      vgMoistureCapacity table5NitrateSoil 0.15 = 0 ∧
      vgUnsatCond table5NitrateSoil 0.15 = table5NitrateSoil.soil.kS := by
  have hp : table5NitrateSoil.IsPhysical := isMualem_table5NitrateSoil.isPhysical
  have hψ : (0 : ℝ) ≤ 0.15 := by norm_num
  exact ⟨vgSaturation_of_nonneg hp hψ, vgMoistureCapacity_of_nonneg table5NitrateSoil hψ,
    vgUnsatCond_of_nonneg hp hψ⟩

end Papers.arxiv_2404_03603
