module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Yu, Tailong Jin, Yanfeng Shen, Lei
   Zhang, "Local interaction simulation approach for the acoustic wave equation with perfectly
   matched layer", arXiv:2411.12443, https://arxiv.org/abs/2411.12443. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12443.TimeFourier

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Polynomial PML Damping Profile and Plane-Wave Attenuation (`arXiv:2411.12443`)

Formalization of the polynomial perfectly matched layer (PML) damping profile and reflectionless
plane-wave attenuation from Section 3.2 (lines 382–390) and Section 4 (Example 4, line 515) of
`main.tex` (`arXiv:2411.12443`):

1. **Positivity and activation of `pmlLambdaMax` and `pmlDampingPoly`**:
   `pmlLambdaMax_nonneg`, `pmlLambdaMax_pos`, `pmlDampingPoly_at_onset`, `pmlDampingPoly_nonneg`,
   and `continuous_pmlDampingPoly`.
2. **Exact layer integral and exponential attenuation factor `R`** (eq. (388)):
   `integral_pmlDampingPoly`, `exp_pmlDampingPoly_attenuation`, and the concrete Example 4
   instantiation `ex4_pml_attenuation` (`R = 10⁻⁴`, `m = 4`).
3. **1D stretched-coordinate harmonic plane wave**: `stretchedPlaneWave1D`, proving exact
   frequency-independent modulus decay `norm_stretchedPlaneWave1D`, interface-to-boundary decay
   `norm_stretchedPlaneWave1D_at_pml_end`, and exact stretched-coordinate dispersion
   `stretchedPlaneWave1D_stretched_deriv`.

## Main declarations

* `Papers.arxiv_2411_12443.pmlLambdaMax_nonneg`,
  `Papers.arxiv_2411_12443.pmlLambdaMax_pos`,
  `Papers.arxiv_2411_12443.pmlDampingPoly_at_onset`,
  `Papers.arxiv_2411_12443.pmlDampingPoly_nonneg`,
  `Papers.arxiv_2411_12443.continuous_pmlDampingPoly`,
  `Papers.arxiv_2411_12443.integral_pmlDampingPoly`,
  `Papers.arxiv_2411_12443.exp_pmlDampingPoly_attenuation`,
  `Papers.arxiv_2411_12443.ex4_pml_attenuation`.
* `Papers.arxiv_2411_12443.stretchedPlaneWave1D`,
  `Papers.arxiv_2411_12443.stretchedPlaneWave1D_def`,
  `Papers.arxiv_2411_12443.norm_stretchedPlaneWave1D`,
  `Papers.arxiv_2411_12443.norm_stretchedPlaneWave1D_at_pml_end`,
  `Papers.arxiv_2411_12443.stretchedPlaneWave1D_stretched_deriv`.

## Source correspondence

* `main.tex` (`arXiv:2411.12443`):
  * Section 3.2 (lines 382–390): `pmlLambdaMax_nonneg`, `pmlLambdaMax_pos`,
    `pmlDampingPoly_at_onset`, `pmlDampingPoly_nonneg`, `integral_pmlDampingPoly`,
    `exp_pmlDampingPoly_attenuation`.
  * Section 4 (Example 4, line 515): `ex4_pml_attenuation`, `stretchedPlaneWave1D`,
    `norm_stretchedPlaneWave1D_at_pml_end`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_12443

open Complex Filter MeasureTheory Real Set
open scoped Topology

noncomputable section

section PolynomialDamping

/-- Nonnegativity of `pmlLambdaMax c R m x₀ xMax` for wave speed `0 ≤ c`, target reflection
`0 < R ≤ 1`, and layer thickness `x₀ < xMax`. -/
theorem pmlLambdaMax_nonneg {c R x₀ xMax : ℝ} (hc : 0 ≤ c) (hR0 : 0 < R) (hR1 : R ≤ 1)
    (hx : x₀ < xMax) (m : ℕ) :
    0 ≤ pmlLambdaMax c R m x₀ xMax := by
  rw [pmlLambdaMax_def]
  have hlog : Real.log R ≤ 0 := Real.log_nonpos hR0.le hR1
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hnum : 0 ≤ -(c * Real.log R * ((m : ℝ) + 1)) := by
    have hprod : c * Real.log R * ((m : ℝ) + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc hlog) hm.le
    linarith
  have hden : 0 < (xMax - x₀) ^ (m + 1) := pow_pos (sub_pos.mpr hx) (m + 1)
  exact div_nonneg hnum hden.le

/-- Strict positivity of `pmlLambdaMax c R m x₀ xMax` when `0 < c`, `0 < R < 1`, and `x₀ < xMax`. -/
theorem pmlLambdaMax_pos {c R x₀ xMax : ℝ} (hc : 0 < c) (hR0 : 0 < R) (hR1 : R < 1)
    (hx : x₀ < xMax) (m : ℕ) :
    0 < pmlLambdaMax c R m x₀ xMax := by
  rw [pmlLambdaMax_def]
  have hlog : Real.log R < 0 := Real.log_neg hR0 hR1
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hnum : 0 < -(c * Real.log R * ((m : ℝ) + 1)) := by
    have hprod : c * Real.log R * ((m : ℝ) + 1) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc hlog) hm
    linarith
  have hden : 0 < (xMax - x₀) ^ (m + 1) := pow_pos (sub_pos.mpr hx) (m + 1)
  exact div_pos hnum hden

/-- For `1 ≤ m`, `pmlDampingPoly` vanishes continuously at the PML activation interface `x = x₀`. -/
@[simp]
theorem pmlDampingPoly_at_onset (c R : ℝ) {m : ℕ} (hm : 1 ≤ m) (x₀ xMax : ℝ) :
    pmlDampingPoly c R m x₀ xMax x₀ = 0 := by
  rw [pmlDampingPoly_def, sub_self, zero_pow (Nat.one_le_iff_ne_zero.mp hm), mul_zero]

/-- Nonnegativity of `pmlDampingPoly` throughout the PML region `x₀ ≤ x` when `0 ≤ c`,
`0 < R ≤ 1`, and `x₀ < xMax`. -/
theorem pmlDampingPoly_nonneg {c R x₀ xMax x : ℝ} (hc : 0 ≤ c) (hR0 : 0 < R) (hR1 : R ≤ 1)
    (hxMax : x₀ < xMax) (hx : x₀ ≤ x) (m : ℕ) :
    0 ≤ pmlDampingPoly c R m x₀ xMax x := by
  rw [pmlDampingPoly_def]
  exact mul_nonneg (pmlLambdaMax_nonneg hc hR0 hR1 hxMax m) (pow_nonneg (sub_nonneg.mpr hx) m)

/-- Continuity of `pmlDampingPoly c R m x₀ xMax`. -/
theorem continuous_pmlDampingPoly (c R : ℝ) (m : ℕ) (x₀ xMax : ℝ) :
    Continuous (pmlDampingPoly c R m x₀ xMax) := by
  rw [funext (pmlDampingPoly_def c R m x₀ xMax)]
  fun_prop

/-- Exact integral of the polynomial PML damping function across the layer `[x₀, xMax]`:
`∫ x in x₀..xMax, pmlDampingPoly c R m x₀ xMax x = -c * log R` (justifying eq. (388)). -/
theorem integral_pmlDampingPoly (c R : ℝ) (m : ℕ) {x₀ xMax : ℝ} (hx : x₀ ≠ xMax) :
    ∫ x in x₀..xMax, pmlDampingPoly c R m x₀ xMax x = -(c * Real.log R) := by
  have hsub : xMax - x₀ ≠ 0 := sub_ne_zero.mpr hx.symm
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hfun : (fun x ↦ pmlDampingPoly c R m x₀ xMax x) =
      fun x ↦ pmlLambdaMax c R m x₀ xMax * (x - x₀) ^ m :=
    funext (pmlDampingPoly_def c R m x₀ xMax)
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ m) x₀, sub_self, integral_pow,
    zero_pow (Nat.succ_ne_zero m), sub_zero, pmlLambdaMax_def]
  field_simp [pow_ne_zero (m + 1) hsub, hm1]

/-- Exact exponential PML attenuation theorem: for wave speed `0 < c`, target factor `0 < R`, and
`x₀ ≠ xMax`, the integrated polynomial damping profile produces exact exponential decay factor `R`:
`exp (-c⁻¹ * ∫_{x₀}^{xMax} λ(x) dx) = R`. -/
theorem exp_pmlDampingPoly_attenuation {c R : ℝ} (hc : 0 < c) (hR : 0 < R) (m : ℕ)
    {x₀ xMax : ℝ} (hx : x₀ ≠ xMax) :
    Real.exp (-c⁻¹ * ∫ x in x₀..xMax, pmlDampingPoly c R m x₀ xMax x) = R := by
  rw [integral_pmlDampingPoly c R m hx]
  have hcancel : -c⁻¹ * -(c * Real.log R) = Real.log R := by
    field_simp [hc.ne']
  rw [hcancel, Real.exp_log hR]

/-- Concrete instantiation for the standard Section 3.2 / Example 4 PML parameters `R = 10⁻⁴` and
`m = 4` (line 390): the exponential damping factor across any non-degenerate layer `[x₀, xMax]`
is `10⁻⁴` and `λ_max > 0`. -/
theorem ex4_pml_attenuation {c x₀ xMax : ℝ} (hc : 0 < c) (hx : x₀ < xMax) :
    0 < pmlLambdaMax c (1e-4 : ℝ) 4 x₀ xMax ∧
    Real.exp (-c⁻¹ * ∫ x in x₀..xMax, pmlDampingPoly c (1e-4 : ℝ) 4 x₀ xMax x) = (1e-4 : ℝ) :=
  ⟨pmlLambdaMax_pos hc (by norm_num) (by norm_num) hx 4,
    exp_pmlDampingPoly_attenuation hc (by norm_num) 4 hx.ne⟩

/-- Stretched 1D right-going harmonic acoustic plane wave
`U*(ω, x) = exp (i (ω / c) \tilde{x}(x))` in a PML medium with damping `lam` and wave speed `c`. -/
def stretchedPlaneWave1D (c : ℝ) (lam : ℝ → ℝ) (ω x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((ω : ℂ) / (c : ℂ)) * complexStretchedCoord lam ω x)

/-- Definitional unfolding of `stretchedPlaneWave1D`. -/
theorem stretchedPlaneWave1D_def (c : ℝ) (lam : ℝ → ℝ) (ω x : ℝ) :
    stretchedPlaneWave1D c lam ω x =
      Complex.exp (Complex.I * ((ω : ℂ) / (c : ℂ)) * complexStretchedCoord lam ω x) := rfl

/-- Exact frequency-independent modulus decay of `stretchedPlaneWave1D`: for `c ≠ 0` and `ω ≠ 0`,
`‖stretchedPlaneWave1D c lam ω x‖ = exp (-c⁻¹ * ∫ s in 0..x, lam s)`, proving reflectionless
frequency-independent absorption inside the PML. -/
theorem norm_stretchedPlaneWave1D {c ω : ℝ} (hc : c ≠ 0) (hω : ω ≠ 0) (lam : ℝ → ℝ) (x : ℝ) :
    ‖stretchedPlaneWave1D c lam ω x‖ = Real.exp (-c⁻¹ * ∫ s in (0 : ℝ)..x, lam s) := by
  rw [stretchedPlaneWave1D_def, Complex.norm_exp]
  congr 1
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have halg : Complex.I * ((ω : ℂ) / (c : ℂ)) * complexStretchedCoord lam ω x =
      (((ω * x / c : ℝ) : ℂ) * Complex.I) +
        (((-c⁻¹ * ∫ s in (0 : ℝ)..x, lam s : ℝ)) : ℂ) := by
    rw [complexStretchedCoord_def]
    calc Complex.I * ((ω : ℂ) / (c : ℂ)) *
          ((x : ℂ) + Complex.I / (ω : ℂ) * ((∫ s in (0 : ℝ)..x, lam s : ℝ) : ℂ))
        = ((ω * x / c : ℝ) : ℂ) * Complex.I +
            Complex.I ^ 2 * ((ω : ℂ) / (ω : ℂ)) * ((∫ s in (0 : ℝ)..x, lam s : ℝ) : ℂ) /
              (c : ℂ) := by
          push_cast; ring
      _ = (((ω * x / c : ℝ) : ℂ) * Complex.I) +
            (((-c⁻¹ * ∫ s in (0 : ℝ)..x, lam s : ℝ)) : ℂ) := by
          rw [Complex.I_sq, div_self hωc]
          push_cast; ring
  rw [halg, add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
    zero_add, ofReal_re]

/-- When the PML starts at `x₀ = 0` with polynomial profile `pmlDampingPoly c R m 0 xMax`, the
stretched plane wave has unit amplitude `1` at the interface `x = 0` and exact amplitude `R` at
the outer boundary `x = xMax`. -/
theorem norm_stretchedPlaneWave1D_at_pml_end {c R ω xMax : ℝ} (hc : 0 < c) (hR : 0 < R)
    (hω : ω ≠ 0) (hx : 0 < xMax) (m : ℕ) :
    ‖stretchedPlaneWave1D c (pmlDampingPoly c R m 0 xMax) ω 0‖ = 1 ∧
    ‖stretchedPlaneWave1D c (pmlDampingPoly c R m 0 xMax) ω xMax‖ = R := by
  refine ⟨?_, ?_⟩
  · rw [norm_stretchedPlaneWave1D hc.ne' hω, intervalIntegral.integral_same, mul_zero,
      Real.exp_zero]
  · rw [norm_stretchedPlaneWave1D hc.ne' hω]
    exact exp_pmlDampingPoly_attenuation hc hR m hx.ne

/-- Exact stretched-coordinate differential equation satisfied by `stretchedPlaneWave1D`: for
continuous `lam` and `ω ≠ 0`, `(1 + i λ(x)/ω)⁻¹ ∂_x U* = i (ω / c) U*`, matching the interior
dispersion relation `k = ω / c` with zero impedance mismatch across `x = x₀`. -/
theorem stretchedPlaneWave1D_stretched_deriv {c ω : ℝ} (hω : ω ≠ 0) {lam : ℝ → ℝ}
    (hlam : Continuous lam) (x : ℝ) :
    (pmlStretchFactor (lam x) ω)⁻¹ * deriv (stretchedPlaneWave1D c lam ω) x =
      Complex.I * ((ω : ℂ) / (c : ℂ)) * stretchedPlaneWave1D c lam ω x := by
  let k : ℂ := Complex.I * ((ω : ℂ) / (c : ℂ))
  let F : ℂ → ℂ := fun z ↦ Complex.exp (k * z)
  have hF : HasDerivAt F (k * F (complexStretchedCoord lam ω x))
      (complexStretchedCoord lam ω x) := by
    have hlin : HasDerivAt (fun z : ℂ ↦ k * z) k (complexStretchedCoord lam ω x) := by
      simpa only [mul_one] using (hasDerivAt_id' (complexStretchedCoord lam ω x)).const_mul k
    simpa only [F, Function.comp_def, mul_comm] using hlin.cexp
  have hres := inv_pmlStretchFactor_mul_deriv_comp hlam hω hF
  have hfun : (fun s ↦ F (complexStretchedCoord lam ω s)) = stretchedPlaneWave1D c lam ω :=
    funext fun s ↦ (stretchedPlaneWave1D_def c lam ω s).symm
  rwa [hfun] at hres

end PolynomialDamping

end

end Papers.arxiv_2411_12443
