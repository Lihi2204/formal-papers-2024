module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Safi, Mohammad Taghi Dabiri, Julian
   Cheng, Iman Tavakkolnia, Harald Haas, "CubeSat-Enabled Free-Space Optics: Joint Data
   Communication and Fine Beam Tracking", arXiv:2406.18598 (v1),
   https://arxiv.org/abs/2406.18598v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Ground-to-CubeSat FSO Channel and Received Signal Model

Formalizes Section II of Safi, Dabiri, Cheng, Tavakkolnia, and Haas (`arXiv:2406.18598v1`),
covering the ground-to-lens atmospheric and pointing channel (`h_1`, including the Gamma-Gamma
turbulence density), the converging-lens to avalanche photodiode (APD) array coupling model
(`h_{2,ij}`), and the shot-noise-limited on-off keying (OOK) received photocurrent model
(`r_{ij}[k]`).

## Main declarations

- `Papers.arxiv_2406_18598.linkDistance`: oblique propagation distance
  `Z = (H_s - H_g) / cos ξ`.
- `Papers.arxiv_2406_18598.gaussianBeamIntensity`: normalized 2D Gaussian beam intensity
  `I_r(x, y, w_z) = 2 / (π w_z^2) * exp(-2 (x^2 + y^2) / w_z^2)`.
- `Papers.arxiv_2406_18598.pointingLossIntegral` & `pointingLossApprox`: geometric spread and
  pointing-error channel coefficient `h_{p_u}` and its small-aperture plane-wave approximation.
- `Papers.arxiv_2406_18598.gammaGammaPdf` & `integral_gammaGammaPdf_eq_one`: Gamma-Gamma
  atmospheric turbulence density `f_G(h_a)` (`\eqref{ss8}`) and normalization over `(0, ∞)`.
- `Papers.arxiv_2406_18598.hufnagelValleyCn2` & `rytovVariance`: Hufnagel-Valley refractive
  index structure profile `C_n^2(h)` and slant-path Rytov variance `σ_R^2`.
- `Papers.arxiv_2406_18598.aoaJointPdf` & `integral_aoaJointPdf_eq_one`: joint Gaussian AoA PDF.
- `Papers.arxiv_2406_18598.solidAngleFov`: spherical field-of-view solid angle `Ω_FoV`.
- `Papers.arxiv_2406_18598.apdOverlapX`, `apdOverlapY`, `apdCouplingCoeff`: 1D and 2D Gaussian
  `Q`-function overlap factors `h_{2,ij}^1`, `h_{2,ij}^2`, and `h_{2,ij}`, together with exact
  1D and 2D integral identities (`apdOverlapX_eq_integral`, `apdCouplingCoeff_eq_integral_prod`,
  `apdCouplingCoeff_eq_setIntegral_prod`).
- `Papers.arxiv_2406_18598.symbolNoiseVar`, `receivedPhotocurrent`, `conditionalSignalPdf`:
  shot-noise-limited OOK photocurrent and conditional Gaussian density.

## Source correspondence

- `CubeSat_data_detection.tex` (`arXiv:2406.18598v1`), Section II, equations
  `\eqref{n2}`, `\eqref{po1}`, `\eqref{ss1}`, `\eqref{ss2}`, `\eqref{ss3}`, `\eqref{ss6}`,
  `\eqref{ss8}`, `\eqref{sss1}`, `\eqref{h1_final}`, `\eqref{AOA}`, `\eqref{orientation}`,
  `\eqref{sdfff}`, `\eqref{n1}`, `\eqref{n3}`, `\eqref{n4}`, `\eqref{f3}`, `\eqref{f4}`, and
  `\eqref{xf1}`.

## Formalization Notes

- In `\eqref{n4}` (`CubeSat_data_detection.tex:364`), the second `Q`-function in the vertical
  (`j`) factor writes `- f_c θ_x` instead of `- f_c θ_y`. `apdOverlapY` uses the corrected
  `- f_c θ_y` required by the integral on lines 353–356; `apdOverlapYTypo` preserves the
  verbatim formula for counterexample verification in `BeamTracking.lean`.
-/

namespace Papers.arxiv_2406_18598

open MeasureTheory ProbabilityTheory Real

public section

/-! ### Ground-to-Lens Channel Model (Section II.A.1) -/

/-- Propagation distance `Z = (H_s - H_g) / cos ξ` between a ground node at altitude `H_g` and a
CubeSat at altitude `H_s` with zenith angle `ξ`. -/
noncomputable def linkDistance (H_s H_g ξ : ℝ) : ℝ :=
  (H_s - H_g) / Real.cos ξ

theorem linkDistance_def (H_s H_g ξ : ℝ) :
    linkDistance H_s H_g ξ = (H_s - H_g) / Real.cos ξ := by
  unfold linkDistance; rfl

/-- Pointing-induced horizontal displacement `d_{dx} = Z sin(θ_{ex})` (`\eqref{po1}`). -/
noncomputable def pointingDisplacementX (Z θ_ex : ℝ) : ℝ :=
  Z * Real.sin θ_ex

theorem pointingDisplacementX_def (Z θ_ex : ℝ) :
    pointingDisplacementX Z θ_ex = Z * Real.sin θ_ex := by
  unfold pointingDisplacementX; rfl

/-- Pointing-induced vertical displacement `d_{dy} = Z sin(θ_{ey})` (`\eqref{po1}`). -/
noncomputable def pointingDisplacementY (Z θ_ey : ℝ) : ℝ :=
  Z * Real.sin θ_ey

theorem pointingDisplacementY_def (Z θ_ey : ℝ) :
    pointingDisplacementY Z θ_ey = Z * Real.sin θ_ey := by
  unfold pointingDisplacementY; rfl

/-- Radial pointing displacement `d_d = √(d_{dx}^2 + d_{dy}^2)`. -/
noncomputable def radialDisplacement (d_dx d_dy : ℝ) : ℝ :=
  Real.sqrt (d_dx ^ 2 + d_dy ^ 2)

theorem radialDisplacement_def (d_dx d_dy : ℝ) :
    radialDisplacement d_dx d_dy = Real.sqrt (d_dx ^ 2 + d_dy ^ 2) := by
  unfold radialDisplacement; rfl

@[simp]
theorem radialDisplacement_sq (d_dx d_dy : ℝ) :
    radialDisplacement d_dx d_dy ^ 2 = d_dx ^ 2 + d_dy ^ 2 := by
  rw [radialDisplacement_def]
  exact Real.sq_sqrt (by positivity)

/-- Normalized 2D Gaussian optical beam intensity `I_r(d, Z)` at beamwidth `w_z`. -/
noncomputable def gaussianBeamIntensity (x y w_z : ℝ) : ℝ :=
  2 / (Real.pi * w_z ^ 2) * Real.exp (-2 * (x ^ 2 + y ^ 2) / w_z ^ 2)

theorem gaussianBeamIntensity_def (x y w_z : ℝ) :
    gaussianBeamIntensity x y w_z =
      2 / (Real.pi * w_z ^ 2) * Real.exp (-2 * (x ^ 2 + y ^ 2) / w_z ^ 2) := by
  unfold gaussianBeamIntensity; rfl

theorem gaussianBeamIntensity_nonneg (x y w_z : ℝ) :
    0 ≤ gaussianBeamIntensity x y w_z := by
  unfold gaussianBeamIntensity
  positivity

/-- The 2D Gaussian beam intensity integrates to `1` over `ℝ × ℝ` for every `w_z > 0`. -/
theorem integral_gaussianBeamIntensity {w_z : ℝ} (hw : 0 < w_z) :
    ∫ p : ℝ × ℝ, gaussianBeamIntensity p.1 p.2 w_z = 1 := by
  let v : NNReal := ⟨w_z ^ 2 / 4, by positivity⟩
  have hv_val : (v : ℝ) = w_z ^ 2 / 4 := rfl
  have hv : v ≠ 0 := by
    intro h
    have : (v : ℝ) = 0 := congrArg NNReal.toReal h
    rw [hv_val] at this
    linarith [sq_pos_of_pos hw]
  have h_eq : (fun p : ℝ × ℝ ↦ gaussianBeamIntensity p.1 p.2 w_z) =
      fun p ↦ gaussianPDFReal 0 v p.1 * gaussianPDFReal 0 v p.2 := by
    ext ⟨x, y⟩
    rw [gaussianBeamIntensity_def, gaussianPDFReal_def]
    simp only [sub_zero, hv_val]
    have hsqrt : Real.sqrt (2 * Real.pi * (w_z ^ 2 / 4)) = Real.sqrt (Real.pi / 2) * w_z := by
      have h1 : 2 * Real.pi * (w_z ^ 2 / 4) = (Real.pi / 2) * w_z ^ 2 := by ring
      rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq hw.le]
    have hsqrt_sq : (Real.sqrt (Real.pi / 2)) ^ 2 = Real.pi / 2 := Real.sq_sqrt (by positivity)
    rw [hsqrt, mul_mul_mul_comm, ← Real.exp_add]
    have hpref : 2 / (Real.pi * w_z ^ 2) =
        (Real.sqrt (Real.pi / 2) * w_z)⁻¹ * (Real.sqrt (Real.pi / 2) * w_z)⁻¹ := by
      have hne1 : Real.sqrt (Real.pi / 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      have hne2 : w_z ≠ 0 := ne_of_gt hw
      field_simp [hne1, hne2]
      linarith [hsqrt_sq]
    have hexp : -2 * (x ^ 2 + y ^ 2) / w_z ^ 2 =
        -x ^ 2 / (2 * (w_z ^ 2 / 4)) + -y ^ 2 / (2 * (w_z ^ 2 / 4)) := by
      have hne : w_z ≠ 0 := ne_of_gt hw
      field_simp [hne]
      ring
    rw [hpref, hexp]
  rw [h_eq, Measure.volume_eq_prod, MeasureTheory.integral_prod_mul
    (fun x ↦ gaussianPDFReal 0 v x) (fun y ↦ gaussianPDFReal 0 v y),
    integral_gaussianPDFReal_eq_one 0 hv, mul_one]

/-- Optical beamwidth `w_z` at propagation distance `Z` (`\eqref{ss1}`). -/
noncomputable def beamWidth (w_0 lam Z : ℝ) : ℝ :=
  w_0 * Real.sqrt (1 + lam * Z / (Real.pi * w_0 ^ 2))

theorem beamWidth_def (w_0 lam Z : ℝ) :
    beamWidth w_0 lam Z = w_0 * Real.sqrt (1 + lam * Z / (Real.pi * w_0 ^ 2)) := by
  unfold beamWidth; rfl

/-- Small-waist divergence-angle beamwidth approximation `w_z ≈ θ_div Z`. -/
def beamWidthDivApprox (θ_div Z : ℝ) : ℝ :=
  θ_div * Z

theorem beamWidthDivApprox_def (θ_div Z : ℝ) :
    beamWidthDivApprox θ_div Z = θ_div * Z := by
  unfold beamWidthDivApprox; rfl

/-- Integral geometric-spread and pointing-error channel factor `h_{p_u}` (`\eqref{ss2}`) over an
aperture region `S ⊆ ℝ × ℝ`. -/
noncomputable def pointingLossIntegral (S : Set (ℝ × ℝ)) (w_z d_dx d_dy : ℝ) : ℝ :=
  ∫ p in S, gaussianBeamIntensity (p.1 - d_dx) (p.2 - d_dy) w_z

theorem pointingLossIntegral_def (S : Set (ℝ × ℝ)) (w_z d_dx d_dy : ℝ) :
    pointingLossIntegral S w_z d_dx d_dy =
      ∫ p in S, gaussianBeamIntensity (p.1 - d_dx) (p.2 - d_dy) w_z := by
  unfold pointingLossIntegral; rfl

/-- Small-aperture plane-wave approximation `h_{p_u} ≈ (2 A_r / (π w_z^2)) exp(-2(d_{dx}^2 +
d_{dy}^2)/w_z^2)` (`\eqref{ss3}`). -/
noncomputable def pointingLossApprox (A_r w_z d_dx d_dy : ℝ) : ℝ :=
  2 * A_r / (Real.pi * w_z ^ 2) * Real.exp (-2 * (d_dx ^ 2 + d_dy ^ 2) / w_z ^ 2)

theorem pointingLossApprox_def (A_r w_z d_dx d_dy : ℝ) :
    pointingLossApprox A_r w_z d_dx d_dy =
      2 * A_r / (Real.pi * w_z ^ 2) * Real.exp (-2 * (d_dx ^ 2 + d_dy ^ 2) / w_z ^ 2) := by
  unfold pointingLossApprox; rfl

theorem pointingLossApprox_nonneg {A_r : ℝ} (hA : 0 ≤ A_r) (w_z d_dx d_dy : ℝ) :
    0 ≤ pointingLossApprox A_r w_z d_dx d_dy := by
  unfold pointingLossApprox
  positivity

/-- Beer-Lambert atmospheric attenuation factor `h_l = exp(-Z ζ)` (`\eqref{ss6}`). -/
noncomputable def atmosphericAttenuation (Z ζ : ℝ) : ℝ :=
  Real.exp (-Z * ζ)

theorem atmosphericAttenuation_def (Z ζ : ℝ) :
    atmosphericAttenuation Z ζ = Real.exp (-Z * ζ) := by
  unfold atmosphericAttenuation; rfl

theorem atmosphericAttenuation_pos (Z ζ : ℝ) :
    0 < atmosphericAttenuation Z ζ := by
  rw [atmosphericAttenuation_def]
  exact Real.exp_pos _

/-- Gamma-Gamma atmospheric turbulence probability density `f_G(h_a)` (`\eqref{ss8}`) on
`h_a > 0`, expressed with `Real.Gamma` and `Real.besselK`. -/
noncomputable def gammaGammaPdf (α β h_a : ℝ) : ℝ :=
  2 * (α * β) ^ ((α + β) / 2) / (Real.Gamma α * Real.Gamma β) *
    h_a ^ ((α + β) / 2 - 1) * Real.besselK (α - β) (2 * Real.sqrt (α * β * h_a))

theorem gammaGammaPdf_def (α β h_a : ℝ) :
    gammaGammaPdf α β h_a =
      2 * (α * β) ^ ((α + β) / 2) / (Real.Gamma α * Real.Gamma β) *
        h_a ^ ((α + β) / 2 - 1) * Real.besselK (α - β) (2 * Real.sqrt (α * β * h_a)) := by
  unfold gammaGammaPdf; rfl

theorem gammaGammaPdf_nonneg {α β h_a : ℝ} (hα : 0 < α) (hβ : 0 < β) (hh : 0 < h_a) :
    0 ≤ gammaGammaPdf α β h_a := by
  rw [gammaGammaPdf_def]
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hK : 0 < Real.besselK (α - β) (2 * Real.sqrt (α * β * h_a)) :=
    Real.besselK_pos (α - β) (by positivity)
  positivity

/-- The Gamma-Gamma turbulence PDF (`\eqref{ss8}`) integrates to `1` over `(0, ∞)` for all
shape parameters `α > 0` and `β > 0`. -/
theorem integral_gammaGammaPdf_eq_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ h_a in Set.Ioi (0 : ℝ), gammaGammaPdf α β h_a = 1 := by
  have hab : 0 < α * β := mul_pos hα hβ
  have h4ab : 0 < 4 * α * β := by positivity
  have hscale :
      ∫ h_a in Set.Ioi (0 : ℝ), gammaGammaPdf α β h_a =
        (4 * α * β)⁻¹ * ∫ x in Set.Ioi (0 : ℝ), gammaGammaPdf α β ((4 * α * β)⁻¹ * x) := by
    have h := MeasureTheory.integral_comp_mul_left_Ioi
      (fun y : ℝ ↦ gammaGammaPdf α β y) (0 : ℝ) (inv_pos.mpr h4ab)
    simp only [mul_zero, inv_inv, smul_eq_mul] at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ h4ab.ne', one_mul]
  have hrpow :
      ∫ x in Set.Ioi (0 : ℝ), gammaGammaPdf α β ((4 * α * β)⁻¹ * x) =
        ∫ u in Set.Ioi (0 : ℝ), (2 * u) * gammaGammaPdf α β ((4 * α * β)⁻¹ * u ^ 2) := by
    have h := MeasureTheory.integral_comp_rpow_Ioi
      (fun y : ℝ ↦ gammaGammaPdf α β ((4 * α * β)⁻¹ * y)) (p := (2 : ℝ)) two_ne_zero
    rw [abs_of_pos (zero_lt_two : (0 : ℝ) < 2), show (2 : ℝ) - 1 = 1 by norm_num] at h
    simpa [smul_eq_mul, Real.rpow_two] using h.symm
  have hfun : Set.EqOn
      (fun u : ℝ ↦ (4 * α * β)⁻¹ * ((2 * u) * gammaGammaPdf α β ((4 * α * β)⁻¹ * u ^ 2)))
      (fun u : ℝ ↦ ((2 : ℝ) ^ (2 - (α + β)) / (Real.Gamma α * Real.Gamma β)) *
        (u ^ ((α + β) - 1) * Real.besselK (α - β) u))
      (Set.Ioi (0 : ℝ)) := by
    intro u (hu : 0 < u)
    dsimp only
    rw [gammaGammaPdf_def]
    have harg : 2 * Real.sqrt (α * β * ((4 * α * β)⁻¹ * u ^ 2)) = u := by
      have hid : α * β * ((4 * α * β)⁻¹ * u ^ 2) = (u / 2) ^ 2 := by
        field_simp [hab.ne']
        ring
      rw [hid, Real.sqrt_sq (by positivity)]
      ring
    have hpow_mul : ((4 * α * β)⁻¹ * u ^ 2) ^ ((α + β) / 2 - 1) =
        (4 * α * β) ^ (-((α + β) / 2 - 1)) * (u ^ 2) ^ ((α + β) / 2 - 1) := by
      rw [Real.mul_rpow (inv_nonneg.mpr h4ab.le) (sq_nonneg u),
        Real.inv_rpow h4ab.le, ← Real.rpow_neg h4ab.le]
    have hu_pow : (u ^ 2) ^ ((α + β) / 2 - 1) = u ^ ((α + β) - 2) := by
      rw [← Real.rpow_two u, ← Real.rpow_mul hu.le]
      congr 1
      ring
    have h4ab_pow : (4 * α * β) ^ (-((α + β) / 2 - 1)) =
        (2 : ℝ) ^ (2 - (α + β)) * (α * β) ^ (1 - (α + β) / 2) := by
      have h4split : (4 * α * β) = (4 : ℝ) * (α * β) := by ring
      rw [h4split, Real.mul_rpow (by positivity) hab.le]
      have h2pow : (4 : ℝ) ^ (-((α + β) / 2 - 1)) = (2 : ℝ) ^ (2 - (α + β)) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
        congr 1
        ring
      rw [h2pow]
      congr 2
      ring
    have hab_cancel : (α * β) ^ ((α + β) / 2) * (α * β) ^ (1 - (α + β) / 2) = α * β := by
      rw [← Real.rpow_add hab]
      norm_num
    have hu_cancel : u * u ^ ((α + β) - 2) = u ^ ((α + β) - 1) := by
      calc u * u ^ ((α + β) - 2)
          = u ^ (1 : ℝ) * u ^ ((α + β) - 2) := by rw [Real.rpow_one]
        _ = u ^ (1 + ((α + β) - 2)) := (Real.rpow_add hu 1 ((α + β) - 2)).symm
        _ = u ^ ((α + β) - 1) := by congr 1; ring
    rw [harg, hpow_mul, hu_pow, h4ab_pow]
    have hGα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    have hGβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
    calc (4 * α * β)⁻¹ * (2 * u *
            (2 * (α * β) ^ ((α + β) / 2) / (Real.Gamma α * Real.Gamma β) *
              ((2 : ℝ) ^ (2 - (α + β)) * (α * β) ^ (1 - (α + β) / 2) * u ^ ((α + β) - 2)) *
              Real.besselK (α - β) u))
        = (2 : ℝ) ^ (2 - (α + β)) / (Real.Gamma α * Real.Gamma β) *
            ((α * β) ^ ((α + β) / 2) * (α * β) ^ (1 - (α + β) / 2)) * (α * β)⁻¹ *
            ((u * u ^ ((α + β) - 2)) * Real.besselK (α - β) u) := by ring
      _ = (2 : ℝ) ^ (2 - (α + β)) / (Real.Gamma α * Real.Gamma β) *
            ((α * β) * (α * β)⁻¹) * (u ^ ((α + β) - 1) * Real.besselK (α - β) u) := by
          rw [hab_cancel, hu_cancel]; ring
      _ = (2 : ℝ) ^ (2 - (α + β)) / (Real.Gamma α * Real.Gamma β) *
            (u ^ ((α + β) - 1) * Real.besselK (α - β) u) := by
          rw [mul_inv_cancel₀ hab.ne', mul_one]
  have hmellin_cond : |α - β| < α + β := by
    rw [abs_sub_lt_iff]
    constructor <;> linarith
  have hmellin := Real.integral_rpow_mul_besselK hmellin_cond
  have hsub_add : ((α + β) - (α - β)) / 2 = β ∧ ((α + β) + (α - β)) / 2 = α := by
    constructor <;> ring
  rw [hsub_add.1, hsub_add.2] at hmellin
  rw [hscale, hrpow, ← MeasureTheory.integral_const_mul,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hfun,
    MeasureTheory.integral_const_mul, hmellin]
  have h2_cancel : (2 : ℝ) ^ (2 - (α + β)) * (2 : ℝ) ^ (α + β - 2) = 1 := by
    rw [← Real.rpow_add zero_lt_two]
    norm_num
  have hGα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hGβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  calc (2 : ℝ) ^ (2 - (α + β)) / (Real.Gamma α * Real.Gamma β) *
        ((2 : ℝ) ^ (α + β - 2) * Real.Gamma β * Real.Gamma α)
      = ((2 : ℝ) ^ (2 - (α + β)) * (2 : ℝ) ^ (α + β - 2)) *
          ((Real.Gamma β * Real.Gamma α) / (Real.Gamma α * Real.Gamma β)) := by ring
    _ = 1 * 1 := by rw [h2_cancel, mul_comm (Real.Gamma β), div_self (mul_ne_zero hGα hGβ)]
    _ = 1 := one_mul 1

/-- Hufnagel-Valley atmospheric refractive index structure parameter `C_n^2(h)` at altitude `h`,
wind speed `V`, and ground turbulence level `C_n0^2`. -/
noncomputable def hufnagelValleyCn2 (V Cn0_sq h : ℝ) : ℝ :=
  0.00594 * (V / 27) ^ 2 * (1e-5 * h) ^ 10 * Real.exp (-h / 1000) +
    2.7e-16 * Real.exp (-h / 1500) + Cn0_sq * Real.exp (-h / 100)

theorem hufnagelValleyCn2_def (V Cn0_sq h : ℝ) :
    hufnagelValleyCn2 V Cn0_sq h =
      0.00594 * (V / 27) ^ 2 * (1e-5 * h) ^ 10 * Real.exp (-h / 1000) +
        2.7e-16 * Real.exp (-h / 1500) + Cn0_sq * Real.exp (-h / 100) := by
  unfold hufnagelValleyCn2; rfl

/-- Slant-path Rytov variance `σ_R^2` between ground altitude `H_g` and satellite altitude `H_s`
at zenith angle `ξ` (`\eqref{sss1}`). -/
noncomputable def rytovVariance (lam H_s H_g ξ V Cn0_sq : ℝ) : ℝ :=
  2.25 * (2 * Real.pi / lam) ^ ((7 : ℝ) / 6) * (H_s - H_g) ^ ((5 : ℝ) / 6) *
    (Real.cos ξ)⁻¹ ^ ((11 : ℝ) / 6) *
    ∫ h in H_g..H_s,
      hufnagelValleyCn2 V Cn0_sq h *
        (1 - (h - H_g) / (H_s - H_g)) ^ ((5 : ℝ) / 6) *
        ((h - H_g) / (H_s - H_g)) ^ ((5 : ℝ) / 6)

theorem rytovVariance_def (lam H_s H_g ξ V Cn0_sq : ℝ) :
    rytovVariance lam H_s H_g ξ V Cn0_sq =
      2.25 * (2 * Real.pi / lam) ^ ((7 : ℝ) / 6) * (H_s - H_g) ^ ((5 : ℝ) / 6) *
        (Real.cos ξ)⁻¹ ^ ((11 : ℝ) / 6) *
        ∫ h in H_g..H_s,
          hufnagelValleyCn2 V Cn0_sq h *
            (1 - (h - H_g) / (H_s - H_g)) ^ ((5 : ℝ) / 6) *
            ((h - H_g) / (H_s - H_g)) ^ ((5 : ℝ) / 6) := by
  unfold rytovVariance; rfl

/-- Ground-to-lens channel coefficient `h_1 = h_{p_u} h_l h_a` (`\eqref{h1_final}`). -/
def groundToLensGain (h_pu h_l h_a : ℝ) : ℝ :=
  h_pu * h_l * h_a

theorem groundToLensGain_def (h_pu h_l h_a : ℝ) :
    groundToLensGain h_pu h_l h_a = h_pu * h_l * h_a := by
  unfold groundToLensGain; rfl

/-- Composite optical channel coefficient `h_c = h_1 h_2` (`\eqref{n2}`). -/
def totalChannelGain (h_1 h_2 : ℝ) : ℝ :=
  h_1 * h_2

theorem totalChannelGain_def (h_1 h_2 : ℝ) :
    totalChannelGain h_1 h_2 = h_1 * h_2 := by
  unfold totalChannelGain; rfl

/-! ### Lens-to-APD-Array Channel Model (Section II.A.2) -/

/-- Small-angle approximation `θ_r ≈ √(θ_x^2 + θ_y^2)` for the angle of arrival (`\eqref{AOA}`). -/
noncomputable def aoaAngle (θ_x θ_y : ℝ) : ℝ :=
  Real.sqrt (θ_x ^ 2 + θ_y ^ 2)

theorem aoaAngle_def (θ_x θ_y : ℝ) :
    aoaAngle θ_x θ_y = Real.sqrt (θ_x ^ 2 + θ_y ^ 2) := by
  unfold aoaAngle; rfl

/-- Horizontal focal-plane beam center offset `x_d = f_c θ_x` (small-angle regime). -/
def focalDisplacementX (f_c θ_x : ℝ) : ℝ :=
  f_c * θ_x

theorem focalDisplacementX_def (f_c θ_x : ℝ) :
    focalDisplacementX f_c θ_x = f_c * θ_x := by
  unfold focalDisplacementX; rfl

/-- Vertical focal-plane beam center offset `y_d = f_c θ_y` (small-angle regime). -/
def focalDisplacementY (f_c θ_y : ℝ) : ℝ :=
  f_c * θ_y

theorem focalDisplacementY_def (f_c θ_y : ℝ) :
    focalDisplacementY f_c θ_y = f_c * θ_y := by
  unfold focalDisplacementY; rfl

/-- Radial focal-plane beam offset `r_d = √(x_d^2 + y_d^2)`. -/
noncomputable def focalRadialOffset (x_d y_d : ℝ) : ℝ :=
  Real.sqrt (x_d ^ 2 + y_d ^ 2)

theorem focalRadialOffset_def (x_d y_d : ℝ) :
    focalRadialOffset x_d y_d = Real.sqrt (x_d ^ 2 + y_d ^ 2) := by
  unfold focalRadialOffset; rfl

/-- Joint Gaussian probability density `p_θ(θ_x, θ_y)` of AoA deviations (`\eqref{orientation}`). -/
noncomputable def aoaJointPdf (σ_x σ_y θ_x θ_y : ℝ) : ℝ :=
  1 / (2 * Real.pi * σ_x * σ_y) *
    Real.exp (-θ_x ^ 2 / (2 * σ_x ^ 2) - θ_y ^ 2 / (2 * σ_y ^ 2))

theorem aoaJointPdf_def (σ_x σ_y θ_x θ_y : ℝ) :
    aoaJointPdf σ_x σ_y θ_x θ_y =
      1 / (2 * Real.pi * σ_x * σ_y) *
        Real.exp (-θ_x ^ 2 / (2 * σ_x ^ 2) - θ_y ^ 2 / (2 * σ_y ^ 2)) := by
  unfold aoaJointPdf; rfl

/-- The joint Gaussian AoA density `p_θ(θ_x, θ_y)` (`\eqref{orientation}`) integrates to `1`
over `ℝ × ℝ` whenever `σ_x > 0` and `σ_y > 0`. -/
theorem integral_aoaJointPdf_eq_one {σ_x σ_y : ℝ} (hx : 0 < σ_x) (hy : 0 < σ_y) :
    ∫ p : ℝ × ℝ, aoaJointPdf σ_x σ_y p.1 p.2 = 1 := by
  let vx : NNReal := ⟨σ_x ^ 2, sq_nonneg σ_x⟩
  let vy : NNReal := ⟨σ_y ^ 2, sq_nonneg σ_y⟩
  have hvx : vx ≠ 0 := by
    intro h
    have : (vx : ℝ) = 0 := congrArg NNReal.toReal h
    exact (sq_pos_of_pos hx).ne' this
  have hvy : vy ≠ 0 := by
    intro h
    have : (vy : ℝ) = 0 := congrArg NNReal.toReal h
    exact (sq_pos_of_pos hy).ne' this
  have h_eq : (fun p : ℝ × ℝ ↦ aoaJointPdf σ_x σ_y p.1 p.2) =
      fun p ↦ gaussianPDFReal 0 vx p.1 * gaussianPDFReal 0 vy p.2 := by
    ext ⟨θ_x, θ_y⟩
    rw [aoaJointPdf_def, gaussianPDFReal_def, gaussianPDFReal_def]
    simp only [sub_zero, show (vx : ℝ) = σ_x ^ 2 from rfl, show (vy : ℝ) = σ_y ^ 2 from rfl]
    have hsx : Real.sqrt (2 * Real.pi * σ_x ^ 2) = Real.sqrt (2 * Real.pi) * σ_x := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hx.le]
    have hsy : Real.sqrt (2 * Real.pi * σ_y ^ 2) = Real.sqrt (2 * Real.pi) * σ_y := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hy.le]
    have hpi_sq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt (by positivity)
    rw [hsx, hsy, mul_mul_mul_comm, ← Real.exp_add]
    have hpref : 1 / (2 * Real.pi * σ_x * σ_y) =
        (Real.sqrt (2 * Real.pi) * σ_x)⁻¹ * (Real.sqrt (2 * Real.pi) * σ_y)⁻¹ := by
      rw [← mul_inv,
        show (Real.sqrt (2 * Real.pi) * σ_x) * (Real.sqrt (2 * Real.pi) * σ_y) =
          (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) * σ_x * σ_y by ring,
        hpi_sq, one_div]
    have hexp : -θ_x ^ 2 / (2 * σ_x ^ 2) - θ_y ^ 2 / (2 * σ_y ^ 2) =
        -θ_x ^ 2 / (2 * σ_x ^ 2) + -θ_y ^ 2 / (2 * σ_y ^ 2) := by ring
    rw [hpref, hexp]
  rw [h_eq, Measure.volume_eq_prod,
    MeasureTheory.integral_prod_mul (gaussianPDFReal 0 vx) (gaussianPDFReal 0 vy),
    integral_gaussianPDFReal_eq_one 0 hvx, integral_gaussianPDFReal_eq_one 0 hvy, mul_one]

/-- Planar receiver field-of-view angle `θ_FoV = arctan(N_a w_a / f_c)`. -/
noncomputable def planarFovAngle (N_a : ℕ) (w_a f_c : ℝ) : ℝ :=
  Real.arctan ((N_a : ℝ) * w_a / f_c)

theorem planarFovAngle_def (N_a : ℕ) (w_a f_c : ℝ) :
    planarFovAngle N_a w_a f_c = Real.arctan ((N_a : ℝ) * w_a / f_c) := by
  unfold planarFovAngle; rfl

/-- Spherical solid-angle field of view
`Ω_FoV = 4 arccos(√((1 + u^2 + v^2) / ((1 + u^2)(1 + v^2))))` (`\eqref{sdfff}`). -/
noncomputable def solidAngleFov (u v : ℝ) : ℝ :=
  4 * Real.arccos (Real.sqrt ((1 + u ^ 2 + v ^ 2) / ((1 + u ^ 2) * (1 + v ^ 2))))

theorem solidAngleFov_def (u v : ℝ) :
    solidAngleFov u v =
      4 * Real.arccos (Real.sqrt ((1 + u ^ 2 + v ^ 2) / ((1 + u ^ 2) * (1 + v ^ 2)))) := by
  unfold solidAngleFov; rfl

/-- The solid-angle field of view satisfies `0 ≤ Ω_FoV ≤ 2π` for all real tangent half-angles. -/
theorem solidAngleFov_mem_Icc (u v : ℝ) :
    0 ≤ solidAngleFov u v ∧ solidAngleFov u v ≤ 2 * Real.pi := by
  unfold solidAngleFov
  have h1 : 0 ≤ (1 + u ^ 2 + v ^ 2) / ((1 + u ^ 2) * (1 + v ^ 2)) := by positivity
  have h2 : (1 + u ^ 2 + v ^ 2) / ((1 + u ^ 2) * (1 + v ^ 2)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg u, sq_nonneg v]
  have hsqrt0 : 0 ≤ Real.sqrt ((1 + u ^ 2 + v ^ 2) / ((1 + u ^ 2) * (1 + v ^ 2))) :=
    Real.sqrt_nonneg _
  constructor
  · have := Real.arccos_nonneg (Real.sqrt ((1 + u ^ 2 + v ^ 2) / ((1 + u ^ 2) * (1 + v ^ 2))))
    linarith
  · have := Real.arccos_le_pi_div_two.mpr hsqrt0
    linarith

/-- Focal-plane 2D Gaussian optical beam intensity `I_p(x, y)` (`\eqref{n1}`). -/
noncomputable def focalBeamIntensity (h_1 P_t σ_I f_c θ_x θ_y x y : ℝ) : ℝ :=
  h_1 * P_t / (2 * Real.pi * σ_I ^ 2) *
    Real.exp (-((x - f_c * θ_x) ^ 2 + (y - f_c * θ_y) ^ 2) / (2 * σ_I ^ 2))

theorem focalBeamIntensity_def (h_1 P_t σ_I f_c θ_x θ_y x y : ℝ) :
    focalBeamIntensity h_1 P_t σ_I f_c θ_x θ_y x y =
      h_1 * P_t / (2 * Real.pi * σ_I ^ 2) *
        Real.exp (-((x - f_c * θ_x) ^ 2 + (y - f_c * θ_y) ^ 2) / (2 * σ_I ^ 2)) := by
  unfold focalBeamIntensity; rfl

/-- Lower active-region coordinate `(i - 1 - N_a / 2) w_a + w_f / 2` of the `i`-th cell (`1 ≤ i ≤
N_a`) in an `N_a × N_a` APD array with pitch `w_a` and dead-space junction width `w_f`. -/
noncomputable def apdLowerEdge (N_a : ℕ) (w_a w_f : ℝ) (i : ℕ) : ℝ :=
  ((i : ℝ) - 1 - (N_a : ℝ) / 2) * w_a + w_f / 2

theorem apdLowerEdge_def (N_a : ℕ) (w_a w_f : ℝ) (i : ℕ) :
    apdLowerEdge N_a w_a w_f i = ((i : ℝ) - 1 - (N_a : ℝ) / 2) * w_a + w_f / 2 := by
  unfold apdLowerEdge; rfl

/-- Upper active-region coordinate `(i - N_a / 2) w_a - w_f / 2` of the `i`-th cell (`1 ≤ i ≤ N_a`)
in an `N_a × N_a` APD array with pitch `w_a` and dead-space junction width `w_f`. -/
noncomputable def apdUpperEdge (N_a : ℕ) (w_a w_f : ℝ) (i : ℕ) : ℝ :=
  ((i : ℝ) - (N_a : ℝ) / 2) * w_a - w_f / 2

theorem apdUpperEdge_def (N_a : ℕ) (w_a w_f : ℝ) (i : ℕ) :
    apdUpperEdge N_a w_a w_f i = ((i : ℝ) - (N_a : ℝ) / 2) * w_a - w_f / 2 := by
  unfold apdUpperEdge; rfl

@[simp]
theorem apdUpperEdge_sub_apdLowerEdge (N_a : ℕ) (w_a w_f : ℝ) (i : ℕ) :
    apdUpperEdge N_a w_a w_f i - apdLowerEdge N_a w_a w_f i = w_a - w_f := by
  unfold apdUpperEdge apdLowerEdge
  ring

theorem apdLowerEdge_succ_sub_apdUpperEdge (N_a : ℕ) (w_a w_f : ℝ) (i : ℕ) :
    apdLowerEdge N_a w_a w_f (i + 1) - apdUpperEdge N_a w_a w_f i = w_f := by
  unfold apdLowerEdge apdUpperEdge
  push_cast
  ring

/-- Horizontal 1D Gaussian-`Q` overlap factor `h_{2,ij}^1` for the `i`-th column (`\eqref{x1}`). -/
noncomputable def apdOverlapX (N_a : ℕ) (w_a w_f σ_I f_c θ_x : ℝ) (i : ℕ) : ℝ :=
  gaussianQ ((apdLowerEdge N_a w_a w_f i - f_c * θ_x) / σ_I) -
    gaussianQ ((apdUpperEdge N_a w_a w_f i - f_c * θ_x) / σ_I)

theorem apdOverlapX_def (N_a : ℕ) (w_a w_f σ_I f_c θ_x : ℝ) (i : ℕ) :
    apdOverlapX N_a w_a w_f σ_I f_c θ_x i =
      gaussianQ ((apdLowerEdge N_a w_a w_f i - f_c * θ_x) / σ_I) -
        gaussianQ ((apdUpperEdge N_a w_a w_f i - f_c * θ_x) / σ_I) := by
  unfold apdOverlapX; rfl

/-- Vertical 1D Gaussian-`Q` overlap factor `h_{2,ij}^2` for the `j`-th row (corrected `- f_c θ_y`
in the upper-limit argument). -/
noncomputable def apdOverlapY (N_a : ℕ) (w_a w_f σ_I f_c θ_y : ℝ) (j : ℕ) : ℝ :=
  gaussianQ ((apdLowerEdge N_a w_a w_f j - f_c * θ_y) / σ_I) -
    gaussianQ ((apdUpperEdge N_a w_a w_f j - f_c * θ_y) / σ_I)

theorem apdOverlapY_def (N_a : ℕ) (w_a w_f σ_I f_c θ_y : ℝ) (j : ℕ) :
    apdOverlapY N_a w_a w_f σ_I f_c θ_y j =
      gaussianQ ((apdLowerEdge N_a w_a w_f j - f_c * θ_y) / σ_I) -
        gaussianQ ((apdUpperEdge N_a w_a w_f j - f_c * θ_y) / σ_I) := by
  unfold apdOverlapY; rfl

/-- Verbatim source expression for `h_{2,ij}^2` in `\eqref{n4}`/`\eqref{x2}` containing `- f_c θ_x`
in the second `Q`-function argument. -/
noncomputable def apdOverlapYTypo (N_a : ℕ) (w_a w_f σ_I f_c θ_x θ_y : ℝ) (j : ℕ) : ℝ :=
  gaussianQ ((apdLowerEdge N_a w_a w_f j - f_c * θ_y) / σ_I) -
    gaussianQ ((apdUpperEdge N_a w_a w_f j - f_c * θ_x) / σ_I)

theorem apdOverlapYTypo_def (N_a : ℕ) (w_a w_f σ_I f_c θ_x θ_y : ℝ) (j : ℕ) :
    apdOverlapYTypo N_a w_a w_f σ_I f_c θ_x θ_y j =
      gaussianQ ((apdLowerEdge N_a w_a w_f j - f_c * θ_y) / σ_I) -
        gaussianQ ((apdUpperEdge N_a w_a w_f j - f_c * θ_x) / σ_I) := by
  unfold apdOverlapYTypo; rfl

/-- Lens-to-APD coupling coefficient `h_{2,ij} = h_{2,ij}^1 h_{2,ij}^2` (`\eqref{n4}`). -/
noncomputable def apdCouplingCoeff (N_a : ℕ) (w_a w_f σ_I f_c θ_x θ_y : ℝ) (i j : ℕ) : ℝ :=
  apdOverlapX N_a w_a w_f σ_I f_c θ_x i * apdOverlapY N_a w_a w_f σ_I f_c θ_y j

theorem apdCouplingCoeff_def (N_a : ℕ) (w_a w_f σ_I f_c θ_x θ_y : ℝ) (i j : ℕ) :
    apdCouplingCoeff N_a w_a w_f σ_I f_c θ_x θ_y i j =
      apdOverlapX N_a w_a w_f σ_I f_c θ_x i * apdOverlapY N_a w_a w_f σ_I f_c θ_y j := by
  unfold apdCouplingCoeff; rfl

/-- Verbatim source coupling expression `h_{2,ij}` using `apdOverlapYTypo`. -/
noncomputable def apdCouplingCoeffTypo (N_a : ℕ) (w_a w_f σ_I f_c θ_x θ_y : ℝ) (i j : ℕ) : ℝ :=
  apdOverlapX N_a w_a w_f σ_I f_c θ_x i * apdOverlapYTypo N_a w_a w_f σ_I f_c θ_x θ_y j

theorem apdCouplingCoeffTypo_def (N_a : ℕ) (w_a w_f σ_I f_c θ_x θ_y : ℝ) (i j : ℕ) :
    apdCouplingCoeffTypo N_a w_a w_f σ_I f_c θ_x θ_y i j =
      apdOverlapX N_a w_a w_f σ_I f_c θ_x i *
        apdOverlapYTypo N_a w_a w_f σ_I f_c θ_x θ_y j := by
  unfold apdCouplingCoeffTypo; rfl

/-- Total channel gain `h_{ij} = h_1 h_{2,ij}` for the `(i, j)`-th APD (`\eqref{n3}`). -/
def apdGain (h_1 h_2_ij : ℝ) : ℝ :=
  h_1 * h_2_ij

theorem apdGain_def (h_1 h_2_ij : ℝ) :
    apdGain h_1 h_2_ij = h_1 * h_2_ij := by
  unfold apdGain; rfl

/-- 1D Gaussian interval integral equals the difference of `gaussianQ` values (`\sigma > 0`). -/
theorem integral_gaussian1D_eq_gaussianQ_sub {a b μ σ : ℝ} (hσ : 0 < σ) :
    ∫ x in a..b, (1 / (Real.sqrt (2 * Real.pi) * σ)) *
      Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2)) =
    gaussianQ ((a - μ) / σ) - gaussianQ ((b - μ) / σ) := by
  let F : ℝ → ℝ := fun x ↦ -gaussianQ ((x - μ) / σ)
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt F ((1 / (Real.sqrt (2 * Real.pi) * σ)) *
        Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2))) x := by
    intro x _
    have h1 : HasDerivAt (fun t ↦ (t - μ) / σ) (1 / σ) x := by
      simpa using ((hasDerivAt_id x).sub_const μ).div_const σ
    have h2 : HasDerivAt F (-(-gaussianPDFReal 0 1 ((x - μ) / σ) * (1 / σ))) x :=
      ((hasDerivAt_gaussianQ ((x - μ) / σ)).comp x h1).neg
    convert h2 using 1
    rw [gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one, neg_mul, neg_neg]
    have hpow : -((x - μ) / σ) ^ 2 / 2 = -(x - μ) ^ 2 / (2 * σ ^ 2) := by
      field_simp [ne_of_gt hσ]
    rw [hpow]
    field_simp [ne_of_gt hσ, ne_of_gt (Real.sqrt_pos.mpr Real.two_pi_pos)]
  have hint : IntervalIntegrable
      (fun x ↦ (1 / (Real.sqrt (2 * Real.pi) * σ)) *
        Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2))) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F]
  ring

/-- The 1D overlap factor `apdOverlapX` equals the 1D Gaussian integral over `[a_i, b_i]`. -/
theorem apdOverlapX_eq_integral (N_a : ℕ) (w_a w_f : ℝ) {σ_I : ℝ} (hσ : 0 < σ_I)
    (f_c θ_x : ℝ) (i : ℕ) :
    apdOverlapX N_a w_a w_f σ_I f_c θ_x i =
      ∫ x in apdLowerEdge N_a w_a w_f i..apdUpperEdge N_a w_a w_f i,
        (1 / (Real.sqrt (2 * Real.pi) * σ_I)) *
          Real.exp (-(x - f_c * θ_x) ^ 2 / (2 * σ_I ^ 2)) := by
  rw [apdOverlapX_def, integral_gaussian1D_eq_gaussianQ_sub hσ]

/-- The 2D coupling coefficient `apdCouplingCoeff` equals the product of the 1D horizontal and
vertical Gaussian integrals (`\eqref{n4}`). -/
theorem apdCouplingCoeff_eq_integral_prod (N_a : ℕ) (w_a w_f : ℝ) {σ_I : ℝ} (hσ : 0 < σ_I)
    (f_c θ_x θ_y : ℝ) (i j : ℕ) :
    apdCouplingCoeff N_a w_a w_f σ_I f_c θ_x θ_y i j =
      (∫ x in apdLowerEdge N_a w_a w_f i..apdUpperEdge N_a w_a w_f i,
        (1 / (Real.sqrt (2 * Real.pi) * σ_I)) *
          Real.exp (-(x - f_c * θ_x) ^ 2 / (2 * σ_I ^ 2))) *
      (∫ y in apdLowerEdge N_a w_a w_f j..apdUpperEdge N_a w_a w_f j,
        (1 / (Real.sqrt (2 * Real.pi) * σ_I)) *
          Real.exp (-(y - f_c * θ_y) ^ 2 / (2 * σ_I ^ 2))) := by
  rw [apdCouplingCoeff_def, apdOverlapX_eq_integral N_a w_a w_f hσ f_c θ_x i,
    apdOverlapY_def, ← integral_gaussian1D_eq_gaussianQ_sub hσ]

/-- The 2D coupling coefficient `apdCouplingCoeff` equals the 2D Gaussian integral over the
`(i, j)`-th APD active rectangle `[a_i, b_i] × [a_j, b_j]` (`\eqref{n4}`). -/
theorem apdCouplingCoeff_eq_setIntegral_prod (N_a : ℕ) {w_a w_f σ_I : ℝ}
    (hw : w_f ≤ w_a) (hσ : 0 < σ_I) (f_c θ_x θ_y : ℝ) (i j : ℕ) :
    apdCouplingCoeff N_a w_a w_f σ_I f_c θ_x θ_y i j =
      ∫ p in Set.Icc (apdLowerEdge N_a w_a w_f i) (apdUpperEdge N_a w_a w_f i) ×ˢ
          Set.Icc (apdLowerEdge N_a w_a w_f j) (apdUpperEdge N_a w_a w_f j),
        (1 / (2 * Real.pi * σ_I ^ 2)) *
          Real.exp (-((p.1 - f_c * θ_x) ^ 2 + (p.2 - f_c * θ_y) ^ 2) / (2 * σ_I ^ 2)) := by
  have hle_i : apdLowerEdge N_a w_a w_f i ≤ apdUpperEdge N_a w_a w_f i := by
    have hsub := apdUpperEdge_sub_apdLowerEdge N_a w_a w_f i; linarith
  have hle_j : apdLowerEdge N_a w_a w_f j ≤ apdUpperEdge N_a w_a w_f j := by
    have hsub := apdUpperEdge_sub_apdLowerEdge N_a w_a w_f j; linarith
  let fx : ℝ → ℝ := fun x ↦ (1 / (Real.sqrt (2 * Real.pi) * σ_I)) *
    Real.exp (-(x - f_c * θ_x) ^ 2 / (2 * σ_I ^ 2))
  let fy : ℝ → ℝ := fun y ↦ (1 / (Real.sqrt (2 * Real.pi) * σ_I)) *
    Real.exp (-(y - f_c * θ_y) ^ 2 / (2 * σ_I ^ 2))
  have hfun : (fun p : ℝ × ℝ ↦ (1 / (2 * Real.pi * σ_I ^ 2)) *
      Real.exp (-((p.1 - f_c * θ_x) ^ 2 + (p.2 - f_c * θ_y) ^ 2) / (2 * σ_I ^ 2))) =
      fun p ↦ fx p.1 * fy p.2 := by
    ext ⟨x, y⟩
    dsimp only [fx, fy]
    have hpref : 1 / (2 * Real.pi * σ_I ^ 2) =
        (1 / (Real.sqrt (2 * Real.pi) * σ_I)) * (1 / (Real.sqrt (2 * Real.pi) * σ_I)) := by
      have hne1 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
      have hne2 : σ_I ≠ 0 := hσ.ne'
      field_simp [hne1, hne2]
      rw [Real.sq_sqrt (by positivity)]
    have hexp : -((x - f_c * θ_x) ^ 2 + (y - f_c * θ_y) ^ 2) / (2 * σ_I ^ 2) =
        -(x - f_c * θ_x) ^ 2 / (2 * σ_I ^ 2) + -(y - f_c * θ_y) ^ 2 / (2 * σ_I ^ 2) := by
      ring
    rw [hpref, hexp, Real.exp_add]
    ring
  rw [hfun, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod_mul fx fy,
    MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hle_i, ← intervalIntegral.integral_of_le hle_j,
    apdCouplingCoeff_eq_integral_prod N_a w_a w_f hσ f_c θ_x θ_y i j]

theorem apdOverlapX_nonneg {N_a : ℕ} {w_a w_f σ_I f_c θ_x : ℝ}
    (hw : w_f ≤ w_a) (hσ : 0 < σ_I) (i : ℕ) :
    0 ≤ apdOverlapX N_a w_a w_f σ_I f_c θ_x i := by
  rw [apdOverlapX_def, sub_nonneg]
  apply antitone_gaussianQ
  rw [div_le_div_iff_of_pos_right hσ]
  have hsub := apdUpperEdge_sub_apdLowerEdge N_a w_a w_f i
  linarith

theorem apdOverlapY_nonneg {N_a : ℕ} {w_a w_f σ_I f_c θ_y : ℝ}
    (hw : w_f ≤ w_a) (hσ : 0 < σ_I) (j : ℕ) :
    0 ≤ apdOverlapY N_a w_a w_f σ_I f_c θ_y j := by
  rw [apdOverlapY_def, sub_nonneg]
  apply antitone_gaussianQ
  rw [div_le_div_iff_of_pos_right hσ]
  have hsub := apdUpperEdge_sub_apdLowerEdge N_a w_a w_f j
  linarith

theorem apdOverlapX_le_one (N_a : ℕ) (w_a w_f σ_I f_c θ_x : ℝ) (i : ℕ) :
    apdOverlapX N_a w_a w_f σ_I f_c θ_x i ≤ 1 := by
  rw [apdOverlapX_def]
  have h1 := gaussianQ_lt_one ((apdLowerEdge N_a w_a w_f i - f_c * θ_x) / σ_I)
  have h2 := gaussianQ_nonneg ((apdUpperEdge N_a w_a w_f i - f_c * θ_x) / σ_I)
  linarith

theorem apdOverlapY_le_one (N_a : ℕ) (w_a w_f σ_I f_c θ_y : ℝ) (j : ℕ) :
    apdOverlapY N_a w_a w_f σ_I f_c θ_y j ≤ 1 := by
  rw [apdOverlapY_def]
  have h1 := gaussianQ_lt_one ((apdLowerEdge N_a w_a w_f j - f_c * θ_y) / σ_I)
  have h2 := gaussianQ_nonneg ((apdUpperEdge N_a w_a w_f j - f_c * θ_y) / σ_I)
  linarith

theorem apdCouplingCoeff_nonneg {N_a : ℕ} {w_a w_f σ_I f_c θ_x θ_y : ℝ}
    (hw : w_f ≤ w_a) (hσ : 0 < σ_I) (i j : ℕ) :
    0 ≤ apdCouplingCoeff N_a w_a w_f σ_I f_c θ_x θ_y i j :=
  mul_nonneg (apdOverlapX_nonneg hw hσ i) (apdOverlapY_nonneg hw hσ j)

theorem apdCouplingCoeff_le_one {N_a : ℕ} {w_a w_f σ_I f_c θ_x θ_y : ℝ}
    (hw : w_f ≤ w_a) (hσ : 0 < σ_I) (i j : ℕ) :
    apdCouplingCoeff N_a w_a w_f σ_I f_c θ_x θ_y i j ≤ 1 := by
  rw [apdCouplingCoeff_def]
  have hy0 : 0 ≤ apdOverlapY N_a w_a w_f σ_I f_c θ_y j := apdOverlapY_nonneg hw hσ j
  calc apdOverlapX N_a w_a w_f σ_I f_c θ_x i * apdOverlapY N_a w_a w_f σ_I f_c θ_y j
      ≤ 1 * apdOverlapY N_a w_a w_f σ_I f_c θ_y j :=
        mul_le_mul_of_nonneg_right (apdOverlapX_le_one _ _ _ _ _ _ _) hy0
    _ ≤ 1 := by linarith [apdOverlapY_le_one N_a w_a w_f σ_I f_c θ_y j]

/-! ### Received Signal Model (Section II.B) -/

/-- APD responsivity `μ = e G η / (h_p ν)`. -/
noncomputable def apdResponsivity (e G η h_p ν : ℝ) : ℝ :=
  e * G * η / (h_p * ν)

theorem apdResponsivity_def (e G η h_p ν : ℝ) :
    apdResponsivity e G η h_p ν = e * G * η / (h_p * ν) := by
  unfold apdResponsivity; rfl

/-- Background optical power `P_b = N_b B_o Ω_FoV A_a` (`\eqref{xf1}`). -/
def backgroundPower (N_b B_o Ω_FoV A_a : ℝ) : ℝ :=
  N_b * B_o * Ω_FoV * A_a

theorem backgroundPower_def (N_b B_o Ω_FoV A_a : ℝ) :
    backgroundPower N_b B_o Ω_FoV A_a = N_b * B_o * Ω_FoV * A_a := by
  unfold backgroundPower; rfl

/-- Background radiation noise variance `σ_b^2 = 2 e G F μ B P_b`. -/
def backgroundNoiseVar (e G F μ B P_b : ℝ) : ℝ :=
  2 * e * G * F * μ * B * P_b

theorem backgroundNoiseVar_def (e G F μ B P_b : ℝ) :
    backgroundNoiseVar e G F μ B P_b = 2 * e * G * F * μ * B * P_b := by
  unfold backgroundNoiseVar; rfl

/-- Receiver thermal noise variance `σ_th^2 = 4 K_B T_r B / R_l`. -/
noncomputable def thermalNoiseVar (K_B T_r B R_l : ℝ) : ℝ :=
  4 * K_B * T_r * B / R_l

theorem thermalNoiseVar_def (K_B T_r B R_l : ℝ) :
    thermalNoiseVar K_B T_r B R_l = 4 * K_B * T_r * B / R_l := by
  unfold thermalNoiseVar; rfl

/-- Total signal-independent noise variance `σ_0^2 = σ_b^2 + σ_th^2`. -/
def totalDarkNoiseVar (σ_b_sq σ_th_sq : ℝ) : ℝ :=
  σ_b_sq + σ_th_sq

theorem totalDarkNoiseVar_def (σ_b_sq σ_th_sq : ℝ) :
    totalDarkNoiseVar σ_b_sq σ_th_sq = σ_b_sq + σ_th_sq := by
  unfold totalDarkNoiseVar; rfl

/-- Signal-dependent photocurrent noise variance `σ_{ij,k}^2 = σ_s^2 h_{ij} s[k] + σ_0^2`
(`\eqref{f4}`). -/
def symbolNoiseVar (σ_s_sq σ_0_sq h_ij s_k : ℝ) : ℝ :=
  σ_s_sq * h_ij * s_k + σ_0_sq

theorem symbolNoiseVar_def (σ_s_sq σ_0_sq h_ij s_k : ℝ) :
    symbolNoiseVar σ_s_sq σ_0_sq h_ij s_k = σ_s_sq * h_ij * s_k + σ_0_sq := by
  unfold symbolNoiseVar; rfl

@[simp]
theorem symbolNoiseVar_zero (σ_s_sq σ_0_sq h_ij : ℝ) :
    symbolNoiseVar σ_s_sq σ_0_sq h_ij 0 = σ_0_sq := by
  simp [symbolNoiseVar]

@[simp]
theorem symbolNoiseVar_one (σ_s_sq σ_0_sq h_ij : ℝ) :
    symbolNoiseVar σ_s_sq σ_0_sq h_ij 1 = σ_s_sq * h_ij + σ_0_sq := by
  simp [symbolNoiseVar]

/-- Received photocurrent `r_{ij}[k] = h_{ij} μ s[k] + n_{ij}[k]` (`\eqref{f3}`). -/
def receivedPhotocurrent (h_ij μ s_k n_ijk : ℝ) : ℝ :=
  h_ij * μ * s_k + n_ijk

theorem receivedPhotocurrent_def (h_ij μ s_k n_ijk : ℝ) :
    receivedPhotocurrent h_ij μ s_k n_ijk = h_ij * μ * s_k + n_ijk := by
  unfold receivedPhotocurrent; rfl

/-- Conditional Gaussian probability density `p(r_{ij}[k] | h_{ij}; s[k])` on the canonical
`ProbabilityTheory.gaussianPDFReal` carrier. -/
noncomputable def conditionalSignalPdf (μ σ_s_sq σ_0_sq h_ij s_k r_ijk : ℝ) : ℝ :=
  gaussianPDFReal (μ * h_ij * s_k) (Real.toNNReal (symbolNoiseVar σ_s_sq σ_0_sq h_ij s_k)) r_ijk

theorem conditionalSignalPdf_def (μ σ_s_sq σ_0_sq h_ij s_k r_ijk : ℝ) :
    conditionalSignalPdf μ σ_s_sq σ_0_sq h_ij s_k r_ijk =
      gaussianPDFReal (μ * h_ij * s_k)
        (Real.toNNReal (symbolNoiseVar σ_s_sq σ_0_sq h_ij s_k)) r_ijk := by
  unfold conditionalSignalPdf; rfl

end

end Papers.arxiv_2406_18598
