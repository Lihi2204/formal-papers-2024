module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurizio Ceseri, Roberto Natalini, Mario
   Pezzella, "An Integro-Differential Model of Cadmium Yellow Photodegradation",
   arXiv:2411.06997v2, https://arxiv.org/abs/2411.06997v2, DOI: https://doi.org/10.1137/24m1709704.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Dimensional and Dimensionless Models of Cadmium Yellow Photodegradation

Physical and mathematical foundations of the integro-differential photodegradation model for
cadmium yellow ($CdS \to CdSO_4$) from Sections 1 and 2 of Maurizio Ceseri, Roberto Natalini, and
Mario Pezzella, *An Integro-differential Model of Cadmium Yellow Photodegradation*
(`Ceseri_Natalini_Pezzella_Preprint.tex`).

## Main declarations

- **Band-gap photon energy**: `photonEnergy`, `photonEnergy_def`,
  `photonEnergy_pos`, `photonEnergy_strictAntiOn`,
  `bandGap_lt_photonEnergy_iff`,
  `cadmiumSulfide_cutoff_wavelength_bounds`,
  `bandGap_lt_photonEnergy_of_mem_Ioc_512`,
  `bandGap_lt_photonEnergy_512`.
- **Eilers–Peeters response and right inverse**: `eilersPeeters`,
  `eilersPeeters_def`, `eilersPeeters_zero`,
  `eilersPeeters_one`, `eilersPeeters_neg`,
  `eilersPeeters_inv`, `eilersPeeters_eq_zero_iff`,
  `eilersPeeters_nonneg_iff`, `eilersPeeters_pos_iff`,
  `eilersPeeters_le_one`, `abs_eilersPeeters_le_one`,
  `eilersPeeters_eq_one_iff`, `eilersPeeters_mem_Icc`,
  `hasDerivAt_eilersPeeters`, `deriv_eilersPeeters`,
  `differentiable_eilersPeeters`, `continuous_eilersPeeters`,
  `contDiff_eilersPeeters`, `abs_deriv_eilersPeeters_le_two`,
  `lipschitzWith_eilersPeeters`, `abs_eilersPeeters_sub_le`,
  `strictMonoOn_eilersPeeters_Icc`, `monotoneOn_eilersPeeters_Icc`,
  `strictAntiOn_eilersPeeters_Ici`, `eilersPeetersInv`,
  `eilersPeetersInv_def`, `eilersPeetersInv_zero`,
  `eilersPeetersInv_one`, `eilersPeetersInv_mem_Icc`,
  `eilersPeeters_eilersPeetersInv`, `eilersPeetersInv_eilersPeeters`,
  `contDiffOn_eilersPeetersInv`.
- **Production–Destruction System**: `IsPDSSolution`,
  `isPDSSolution_def`, `IsPDSSolution.add_eq_init`,
  `IsPDSSolution.sulfate_eq_init_sub`, `exists_isPDSSolution_pos`,
  `exists_not_isPDSSolution_nonconserving`.
- **Beer–Lambert attenuation, dimensional/dimensionless equations, and rescaling equivalence**:
  `beerLambertAbsorbance`, `beerLambertAbsorbance_eq_eliminated`,
  `integral_beerLambertAbsorbance_eq`, `dimIntensity`,
  `dimIntensityLiteral`, `dimIntensityLiteral_one`,
  `adimIntensity`, `adimNu`, `adimMu`,
  `adimXi`, `adimConc`, `dimConc`,
  `adimWater`, `adimIrradiance`, `adimAbsorpG`,
  `adimAbsorpC`, `adimAbsorpDiff`,
  `dimIntensity_eq_adimIntensity`,
  `dimIntensityLiteral_eq_adimIntensity`, `IsContinuousSolution`,
  `IsDimSolution`, `IsDimSolutionLiteral`,
  `isDimSolutionLiteral_iff_isContinuousSolution_adimConc`,
  `isDimSolution_iff_isContinuousSolution_adimConc`,
  `isContinuousSolution_iff_isDimSolution_dimConc`,
  `isContinuousSolution_exp_witness`,
  `not_isContinuousSolution_const_one`, `isDimSolution_exp_witness`,
  `not_isDimSolution_const_one`.

## Source correspondence

- Section 1 (`lines 128–136`) and Table 2 (`\label{tab:Parameters_Base_Case}`, `lines 329–354`):
  supra-band-gap condition $E_M = h c / \lambda_M > E_{\mathrm{bg}}$ ($E_{\mathrm{bg}} = 2.42$,
  $h = 4.13567 \cdot 10^{-15}$, $c = 2.99792 \cdot 10^{17}$, $\lambda_M \approx 512.331$, and
  simulation cutoff $\lambda_M = 512$).
- Section 2 (`\label{sec:M_Model}`, `lines 143–179`) and Section 3 (`line 226`):
  `\eqref{eq:PDS_Chem}` (`IsPDSSolution`), Beer–Lambert law (`beerLambertAbsorbance`,
  `dimIntensity`), Eilers–Peeters (`eilersPeeters`), `\eqref{eq:5}` (`IsDimSolution`,
  `IsDimSolutionLiteral`).
- Subsection 2.1 (`\label{subsec:Adim_Model}`, `lines 181–215`): `\eqref{eqref:parametri_ADIM}`,
  `\eqref{eq:transformations}`–`\eqref{eqref:funzioni_ADIM}`, and
  `\eqref{eq:Continuous_model:ADIM}`–`\eqref{eq:Adimensional_I}` (`adimIntensity`,
  `IsContinuousSolution`, `isDimSolution_iff_isContinuousSolution_adimConc`).

## Formalization notes

- **Dimensional-to-dimensionless Beer–Lambert rescaling (Equation (2.2), line 172, and $\lambda_0$
  notation in Equation (2.5), lines 197–199)**: Equation (2.2) (`line 172`) inserts $\mu$ inside
  the dimensional exponential before $\mu = L c^{\mathrm{ref}} \varepsilon_g^{\mathrm{ref}}$ is
  defined in Equation (2.3) (`line 187`), rescaling literally to $\mu^2$
  (`dimIntensityLiteral_eq_adimIntensity`, `isDimSolutionLiteral_iff_isContinuousSolution_adimConc`)
  instead of $\mu$ (`dimIntensity_eq_adimIntensity`,
  `isDimSolution_iff_isContinuousSolution_adimConc`). Also Equation (2.5)
  (`lines 197–199`) writes $\lambda_0$ for $\lambda_m$ from Equation (2.4).
-/
@[expose] public section
open Set MeasureTheory intervalIntegral
namespace Papers.arxiv_2411_06997
noncomputable section

/-! ### Band-Gap Photon Energy -/

/-- Photon energy $E = h c / \lambda$ for Planck constant `h_planck`, light speed `c_light`, and
wavelength `wavelength`. -/
def photonEnergy (h_planck c_light wavelength : ℝ) : ℝ := h_planck * c_light / wavelength
theorem photonEnergy_def (h_planck c_light wavelength : ℝ) :
    photonEnergy h_planck c_light wavelength = h_planck * c_light / wavelength := rfl

/-- Photon energy is strictly positive for positive `h_planck`, `c_light`, and `wavelength`. -/
theorem photonEnergy_pos {h_planck c_light wavelength : ℝ}
    (hh : 0 < h_planck) (hc : 0 < c_light) (hw : 0 < wavelength) :
    0 < photonEnergy h_planck c_light wavelength := div_pos (mul_pos hh hc) hw

/-- For positive `h_planck` and `c_light`, photon energy is strictly decreasing on $(0, \infty)$. -/
theorem photonEnergy_strictAntiOn {h_planck c_light : ℝ} (hh : 0 < h_planck) (hc : 0 < c_light) :
    StrictAntiOn (photonEnergy h_planck c_light) (Ioi 0) :=
  fun _ hx _ _ hxy ↦ div_lt_div_of_pos_left (mul_pos hh hc) hx hxy

/-- For positive `bandGap` and `wavelength`, `bandGap < photonEnergy` iff `wavelength` lies below
`h_planck * c_light / bandGap`. -/
theorem bandGap_lt_photonEnergy_iff {h_planck c_light bandGap wavelength : ℝ}
    (hbg : 0 < bandGap) (hw : 0 < wavelength) :
    bandGap < photonEnergy h_planck c_light wavelength ↔
      wavelength < h_planck * c_light / bandGap := by
  rw [photonEnergy_def, lt_div_iff₀ hw, lt_div_iff₀ hbg, mul_comm]

/-- Tight rational enclosure of the cadmium sulfide band-gap cutoff wavelength $h c /
E_{\mathrm{bg}}$ (in nm) for $h = 4.13567 \times 10^{-15}$, $c = 2.99792 \times 10^{17}$, and
$E_{\mathrm{bg}} = 2.42$. -/
theorem cadmiumSulfide_cutoff_wavelength_bounds :
    512.330 < (4.13567e-15 : ℝ) * 2.99792e17 / 2.42 ∧
      (4.13567e-15 : ℝ) * 2.99792e17 / 2.42 < 512.331 := by norm_num

/-- Every positive wavelength up to $512\,\mathrm{nm}$ has photon energy above $2.42\,\mathrm{eV}$.
-/
theorem bandGap_lt_photonEnergy_of_mem_Ioc_512 {wavelength : ℝ} (hw : wavelength ∈ Ioc 0 512) :
    2.42 < photonEnergy 4.13567e-15 2.99792e17 wavelength := by
  rw [bandGap_lt_photonEnergy_iff (by norm_num) hw.1]
  linarith [hw.2, cadmiumSulfide_cutoff_wavelength_bounds.1]

/-- At $\lambda_M = 512\,\mathrm{nm}$, the photon energy strictly exceeds $2.42\,\mathrm{eV}$. -/
theorem bandGap_lt_photonEnergy_512 : 2.42 < photonEnergy 4.13567e-15 2.99792e17 512 :=
  bandGap_lt_photonEnergy_of_mem_Ioc_512 ⟨by norm_num, le_rfl⟩

/-! ### Eilers–Peeters Light Response Function -/

/-- The Eilers–Peeters rational light response function $F(x) = 2x / (x^2 + 1)$. -/
def eilersPeeters (x : ℝ) : ℝ := 2 * x / (x ^ 2 + 1)
theorem eilersPeeters_def (x : ℝ) : eilersPeeters x = 2 * x / (x ^ 2 + 1) := rfl
@[simp, grind =] theorem eilersPeeters_zero : eilersPeeters 0 = 0 := by norm_num [eilersPeeters_def]
@[simp, grind =] theorem eilersPeeters_one : eilersPeeters 1 = 1 := by norm_num [eilersPeeters_def]

/-- The Eilers–Peeters function is odd on $\mathbb{R}$. -/
theorem eilersPeeters_neg (x : ℝ) : eilersPeeters (-x) = -eilersPeeters x := by
  rw [eilersPeeters_def, eilersPeeters_def]; ring

/-- The Eilers–Peeters function is invariant under inversion on $\mathbb{R} \setminus \{0\}$. -/
theorem eilersPeeters_inv {x : ℝ} (hx : x ≠ 0) : eilersPeeters x⁻¹ = eilersPeeters x := by
  rw [eilersPeeters_def, eilersPeeters_def]; field_simp; ring

@[simp, grind =]
theorem eilersPeeters_eq_zero_iff {x : ℝ} : eilersPeeters x = 0 ↔ x = 0 := by
  have hden : x ^ 2 + 1 ≠ 0 := by positivity
  simp [eilersPeeters_def, div_eq_zero_iff, hden]

@[simp, grind =]
theorem eilersPeeters_nonneg_iff {x : ℝ} : 0 ≤ eilersPeeters x ↔ 0 ≤ x := by
  rw [eilersPeeters_def, div_nonneg_iff]
  refine ⟨?_, fun hx ↦ Or.inl ⟨by linarith, by positivity⟩⟩
  rintro (⟨hx, _⟩ | ⟨_, hden⟩)
  · linarith
  · exfalso; nlinarith [sq_nonneg x]

@[simp, grind =]
theorem eilersPeeters_pos_iff {x : ℝ} : 0 < eilersPeeters x ↔ 0 < x := by
  rw [eilersPeeters_def, div_pos_iff_of_pos_right (by positivity : 0 < x ^ 2 + 1)]
  exact ⟨fun hx ↦ by linarith, fun hx ↦ by linarith⟩

/-- The Eilers–Peeters function never exceeds $1$. -/
theorem eilersPeeters_le_one (x : ℝ) : eilersPeeters x ≤ 1 := by
  rw [eilersPeeters_def, div_le_one (by positivity)]; nlinarith [sq_nonneg (x - 1)]

/-- The Eilers–Peeters function is bounded in absolute value by $1$ on all of $\mathbb{R}$. -/
theorem abs_eilersPeeters_le_one (x : ℝ) : |eilersPeeters x| ≤ 1 := by
  refine abs_le.mpr ⟨?_, eilersPeeters_le_one x⟩
  have h := eilersPeeters_le_one (-x); rw [eilersPeeters_neg] at h; linarith

@[simp, grind =]
theorem eilersPeeters_eq_one_iff {x : ℝ} : eilersPeeters x = 1 ↔ x = 1 := by
  rw [eilersPeeters_def, div_eq_iff (by positivity : x ^ 2 + 1 ≠ 0)]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; norm_num⟩
  have hsq : (x - 1) ^ 2 = 0 := by nlinarith
  linarith [sq_eq_zero_iff.mp hsq]

/-- On $[0, \infty)$, the Eilers–Peeters function takes values in $[0, 1]$. -/
theorem eilersPeeters_mem_Icc {x : ℝ} (hx : 0 ≤ x) : eilersPeeters x ∈ Icc 0 1 :=
  ⟨eilersPeeters_nonneg_iff.mpr hx, eilersPeeters_le_one x⟩

private lemma eilersPeeters_sub_eq (x y : ℝ) :
    eilersPeeters y - eilersPeeters x =
      2 * (y - x) * (1 - x * y) / ((x ^ 2 + 1) * (y ^ 2 + 1)) := by
  have hx : x ^ 2 + 1 ≠ 0 := by positivity
  have hy : y ^ 2 + 1 ≠ 0 := by positivity
  rw [eilersPeeters_def, eilersPeeters_def]; field_simp; ring

/-- Pointwise derivative formula $F'(x) = 2(1 - x^2) / (x^2 + 1)^2$ for `eilersPeeters`. -/
theorem hasDerivAt_eilersPeeters (x : ℝ) :
    HasDerivAt eilersPeeters (2 * (1 - x ^ 2) / (x ^ 2 + 1) ^ 2) x := by
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * t) (2 * 1) x := (hasDerivAt_id' x).const_mul 2
  have hden : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * x ^ (2 - 1)) x :=
    (hasDerivAt_pow 2 x).add_const 1
  exact (hnum.fun_div hden (by positivity)).congr_deriv (by ring)

/-- Explicit expression for `deriv eilersPeeters`. -/
theorem deriv_eilersPeeters (x : ℝ) :
    deriv eilersPeeters x = 2 * (1 - x ^ 2) / (x ^ 2 + 1) ^ 2 :=
  (hasDerivAt_eilersPeeters x).deriv

/-- `eilersPeeters` is differentiable everywhere on $\mathbb{R}$. -/
theorem differentiable_eilersPeeters : Differentiable ℝ eilersPeeters :=
  fun x ↦ (hasDerivAt_eilersPeeters x).differentiableAt

/-- `eilersPeeters` is continuous on $\mathbb{R}$. -/
theorem continuous_eilersPeeters : Continuous eilersPeeters :=
  differentiable_eilersPeeters.continuous

/-- `eilersPeeters` is $C^n$ (including real-analytic for $n = \top$) on $\mathbb{R}$. -/
theorem contDiff_eilersPeeters {n : WithTop ℕ∞} : ContDiff ℝ n eilersPeeters :=
  (contDiff_const.mul contDiff_id).div ((contDiff_id.pow 2).add contDiff_const)
    (fun _ ↦ by positivity)

/-- The derivative of `eilersPeeters` has absolute value at most $2$ everywhere on $\mathbb{R}$. -/
theorem abs_deriv_eilersPeeters_le_two (x : ℝ) : |deriv eilersPeeters x| ≤ 2 := by
  rw [deriv_eilersPeeters, abs_div, abs_of_pos (by positivity : 0 < (x ^ 2 + 1) ^ 2),
    div_le_iff₀ (by positivity)]
  refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]

/-- `eilersPeeters` is globally $2$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_eilersPeeters : LipschitzWith 2 eilersPeeters :=
  lipschitzWith_of_nnNorm_deriv_le differentiable_eilersPeeters
    (fun x ↦ mod_cast abs_deriv_eilersPeeters_le_two x)

/-- Global Lipschitz bound $|F(x) - F(y)| \le 2 |x - y|$ for `eilersPeeters`. -/
theorem abs_eilersPeeters_sub_le (x y : ℝ) :
    |eilersPeeters x - eilersPeeters y| ≤ 2 * |x - y| := by
  simpa [Real.dist_eq] using lipschitzWith_eilersPeeters.dist_le_mul x y

/-- `eilersPeeters` is strictly increasing on $[0, 1]$. -/
theorem strictMonoOn_eilersPeeters_Icc : StrictMonoOn eilersPeeters (Icc 0 1) := by
  intro x hx y hy hxy
  rw [← sub_pos, eilersPeeters_sub_eq]
  have hxy_sub : 0 < y - x := sub_pos.mpr hxy
  have hprod : x * y < 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
  exact div_pos (by nlinarith) (by positivity)

/-- `eilersPeeters` is monotone nondecreasing on $[0, 1]$. -/
theorem monotoneOn_eilersPeeters_Icc : MonotoneOn eilersPeeters (Icc 0 1) :=
  strictMonoOn_eilersPeeters_Icc.monotoneOn

/-- `eilersPeeters` is strictly decreasing on $[1, \infty)$ (photoinhibition branch). -/
theorem strictAntiOn_eilersPeeters_Ici : StrictAntiOn eilersPeeters (Ici 1) := by
  intro x hx y _ hxy
  have hsub : eilersPeeters y - eilersPeeters x < 0 := by
    rw [eilersPeeters_sub_eq]
    have hx1 : 1 ≤ x := hx
    have hxy_sub : 0 < y - x := sub_pos.mpr hxy
    have hprod : 1 < x * y := by nlinarith
    exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  linarith

/-- Principal-branch right inverse $F^{-1}(y) = y / (1 + \sqrt{1 - y^2})$ of `eilersPeeters`. -/
def eilersPeetersInv (y : ℝ) : ℝ := y / (1 + Real.sqrt (1 - y ^ 2))
theorem eilersPeetersInv_def (y : ℝ) :
    eilersPeetersInv y = y / (1 + Real.sqrt (1 - y ^ 2)) := rfl
@[simp, grind =] theorem eilersPeetersInv_zero : eilersPeetersInv 0 = 0 := by
  simp [eilersPeetersInv_def]
@[simp, grind =] theorem eilersPeetersInv_one : eilersPeetersInv 1 = 1 := by
  norm_num [eilersPeetersInv_def]

/-- `eilersPeetersInv` maps $[0, 1]$ into $[0, 1]$. -/
theorem eilersPeetersInv_mem_Icc {y : ℝ} (hy : y ∈ Icc 0 1) :
    eilersPeetersInv y ∈ Icc 0 1 := by
  have hden : 0 < 1 + Real.sqrt (1 - y ^ 2) := by positivity
  rw [eilersPeetersInv_def]
  exact ⟨div_nonneg hy.1 hden.le,
    (div_le_one hden).mpr (by linarith [hy.2, Real.sqrt_nonneg (1 - y ^ 2)])⟩

/-- `eilersPeetersInv` is a right inverse to `eilersPeeters` on $[-1, 1]$. -/
theorem eilersPeeters_eilersPeetersInv {y : ℝ} (hy : y ∈ Icc (-1) 1) :
    eilersPeeters (eilersPeetersInv y) = y := by
  have hden1 : 1 + Real.sqrt (1 - y ^ 2) ≠ 0 := by positivity
  have hden2 : (y / (1 + Real.sqrt (1 - y ^ 2))) ^ 2 + 1 ≠ 0 := by positivity
  have hs_sq : Real.sqrt (1 - y ^ 2) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by nlinarith [hy.1, hy.2])
  rw [eilersPeeters_def, eilersPeetersInv_def]; field_simp [hden1, hden2]
  calc 2 * y * (1 + Real.sqrt (1 - y ^ 2))
      = y * (y ^ 2 + (1 + 2 * Real.sqrt (1 - y ^ 2) + (1 - y ^ 2))) := by ring
    _ = y * (y ^ 2 + (1 + 2 * Real.sqrt (1 - y ^ 2) + Real.sqrt (1 - y ^ 2) ^ 2)) := by rw [hs_sq]
    _ = y * (y ^ 2 + (1 + Real.sqrt (1 - y ^ 2)) ^ 2) := by ring

/-- `eilersPeetersInv` is a left inverse to `eilersPeeters` on the principal branch $[0, 1]$. -/
theorem eilersPeetersInv_eilersPeeters {x : ℝ} (hx : x ∈ Icc 0 1) :
    eilersPeetersInv (eilersPeeters x) = x := by
  have hmem : eilersPeeters x ∈ Icc 0 1 := eilersPeeters_mem_Icc hx.1
  refine strictMonoOn_eilersPeeters_Icc.injOn (eilersPeetersInv_mem_Icc hmem) hx ?_
  exact eilersPeeters_eilersPeetersInv ⟨by linarith [hmem.1], hmem.2⟩

/-- On every compact subinterval $[-a, a]$ with $a < 1$, `eilersPeetersInv` is $C^n$. -/
theorem contDiffOn_eilersPeetersInv {n : WithTop ℕ∞} {a : ℝ} (ha : a < 1) :
    ContDiffOn ℝ n eilersPeetersInv (Icc (-a) a) := by
  have hsqrt : ContDiffOn ℝ n (fun y : ℝ ↦ Real.sqrt (1 - y ^ 2)) (Icc (-a) a) :=
    (contDiffOn_const.sub (contDiffOn_id.pow 2)).sqrt (fun y hy ↦ by
      dsimp only [id_eq]; nlinarith [hy.1, hy.2, ha])
  exact contDiffOn_id.div (contDiffOn_const.add hsqrt) (fun _ _ ↦ by positivity)

/-! ### Conservative Production–Destruction System -/

/-- A pair $(c, g)$ on $[0, L] \times [0, T_{\max}]$ solves the conservative Production–Destruction
System with kinetic rate `k₁`, water profile `w`, and initial concentrations `c₀` and `g₀`. -/
def IsPDSSolution (k₁ : ℝ → ℝ → ℝ) (w c₀ g₀ : ℝ → ℝ) (L T_max : ℝ) (c g : ℝ → ℝ → ℝ) : Prop :=
  (∀ z ∈ Icc 0 L, c z 0 = c₀ z) ∧ (∀ z ∈ Icc 0 L, g z 0 = g₀ z) ∧
  (∀ z ∈ Icc 0 L, ∀ t ∈ Icc 0 T_max,
    HasDerivWithinAt (c z) (-k₁ (c z t) (g z t) * c z t * w z) (Icc 0 T_max) t) ∧
  (∀ z ∈ Icc 0 L, ∀ t ∈ Icc 0 T_max,
    HasDerivWithinAt (g z) (k₁ (c z t) (g z t) * c z t * w z) (Icc 0 T_max) t)

theorem isPDSSolution_def {k₁ : ℝ → ℝ → ℝ} {w c₀ g₀ : ℝ → ℝ} {L T_max : ℝ} {c g : ℝ → ℝ → ℝ} :
    IsPDSSolution k₁ w c₀ g₀ L T_max c g ↔
      (∀ z ∈ Icc 0 L, c z 0 = c₀ z) ∧ (∀ z ∈ Icc 0 L, g z 0 = g₀ z) ∧
      (∀ z ∈ Icc 0 L, ∀ t ∈ Icc 0 T_max,
        HasDerivWithinAt (c z) (-k₁ (c z t) (g z t) * c z t * w z) (Icc 0 T_max) t) ∧
      (∀ z ∈ Icc 0 L, ∀ t ∈ Icc 0 T_max,
        HasDerivWithinAt (g z) (k₁ (c z t) (g z t) * c z t * w z) (Icc 0 T_max) t) := Iff.rfl

/-- Pointwise linear conservation invariant $c(z, t) + g(z, t) = c_0(z) + g_0(z)$ for any solution
of the Production–Destruction System, independent of the nonlinear rate `k₁`. -/
theorem IsPDSSolution.add_eq_init {k₁ : ℝ → ℝ → ℝ} {w c₀ g₀ : ℝ → ℝ} {L T_max : ℝ}
    {c g : ℝ → ℝ → ℝ} (h : IsPDSSolution k₁ w c₀ g₀ L T_max c g)
    {z t : ℝ} (hz : z ∈ Icc 0 L) (ht : t ∈ Icc 0 T_max) :
    c z t + g z t = c₀ z + g₀ z := by
  have h0_mem : (0 : ℝ) ∈ Icc 0 T_max := ⟨le_rfl, ht.1.trans ht.2⟩
  have hderiv : ∀ τ ∈ Icc 0 T_max, HasDerivWithinAt (c z + g z) 0 (Icc 0 T_max) τ := fun τ hτ ↦ by
    simpa using (h.2.2.1 z hz τ hτ).add (h.2.2.2 z hz τ hτ)
  have hnorm := (convex_Icc 0 T_max).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv (C := 0) (fun _ _ ↦ by simp) h0_mem ht
  simp only [Pi.add_apply, zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  rw [hnorm, h.1 z hz, h.2.1 z hz]

/-- Under zero initial product concentration ($g_0(z) = 0$ on $[0, L]$), the second species is
algebraically determined by $g(z, t) = c_0(z) - c(z, t)$. -/
theorem IsPDSSolution.sulfate_eq_init_sub {k₁ : ℝ → ℝ → ℝ} {w c₀ g₀ : ℝ → ℝ} {L T_max : ℝ}
    {c g : ℝ → ℝ → ℝ} (h : IsPDSSolution k₁ w c₀ g₀ L T_max c g)
    (hg₀ : ∀ z ∈ Icc 0 L, g₀ z = 0) {z t : ℝ} (hz : z ∈ Icc 0 L) (ht : t ∈ Icc 0 T_max) :
    g z t = c₀ z - c z t := by
  have hsum := h.add_eq_init hz ht; rw [hg₀ z hz, add_zero] at hsum; linarith

/-- Positive non-vacuity witness: `IsPDSSolution` is inhabited by a genuinely time-dependent
exponential decay/growth pair for positive reaction rate, water profile, depth, and time horizon. -/
theorem exists_isPDSSolution_pos :
    ∃ c g : ℝ → ℝ → ℝ,
      IsPDSSolution (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) 1 1 c g ∧ c 0 1 ≠ c 0 0 := by
  refine ⟨fun _ t ↦ Real.exp (-t), fun _ t ↦ 1 - Real.exp (-t), ?_, by simp⟩
  refine ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, ?_, ?_⟩
  · intro _ _ t _
    exact (((hasDerivAt_id' t).fun_neg).exp).hasDerivWithinAt.congr_deriv (by dsimp only; ring)
  · intro _ _ t _
    exact ((((hasDerivAt_id' t).fun_neg).exp).const_sub 1).hasDerivWithinAt.congr_deriv
      (by dsimp only; ring)

/-- Negative non-vacuity witness: a smooth pair matching initial data $(1, 0)$ but violating mass
conservation fails `IsPDSSolution`. -/
theorem exists_not_isPDSSolution_nonconserving :
    ∃ c g : ℝ → ℝ → ℝ,
      (∀ z ∈ Icc (0 : ℝ) 1, c z 0 = 1 ∧ g z 0 = 0) ∧
        ¬ IsPDSSolution (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) 1 1 c g := by
  refine ⟨fun _ _ ↦ 1, fun _ t ↦ t, fun _ _ ↦ ⟨rfl, rfl⟩, fun h ↦ ?_⟩
  have hcons := h.add_eq_init (z := 0) (t := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  norm_num at hcons

/-! ### Beer–Lambert Law, Dimensional and Dimensionless Formulations, and Rescaling -/

/-- Local two-species Beer–Lambert absorbance $\mu_a(\lambda, c, g) = \varepsilon_c(\lambda) c +
\varepsilon_g(\lambda) g$. -/
def beerLambertAbsorbance (ε_c ε_g : ℝ → ℝ) (lam c_val g_val : ℝ) : ℝ :=
  ε_c lam * c_val + ε_g lam * g_val
theorem beerLambertAbsorbance_def (ε_c ε_g : ℝ → ℝ) (lam c_val g_val : ℝ) :
    beerLambertAbsorbance ε_c ε_g lam c_val g_val = ε_c lam * c_val + ε_g lam * g_val := rfl

/-- Eliminating $g = c_0 - c$ rewrites local Beer–Lambert absorbance in terms of $c$ and $c_0$. -/
theorem beerLambertAbsorbance_eq_eliminated {ε_c ε_g : ℝ → ℝ} {lam c_val g_val c₀_val : ℝ}
    (hg : g_val = c₀_val - c_val) :
    beerLambertAbsorbance ε_c ε_g lam c_val g_val =
      (ε_c lam - ε_g lam) * c_val + ε_g lam * c₀_val := by rw [beerLambertAbsorbance_def, hg]; ring

/-- Integrating local Beer–Lambert absorbance over $[0, z]$ under $g(\zeta, t) = c_0(\zeta) -
c(\zeta, t)$ expresses the optical depth via $\int_0^z c(\zeta, t)\,d\zeta$ and $\int_0^z c_0$. -/
theorem integral_beerLambertAbsorbance_eq {ε_c ε_g c₀ : ℝ → ℝ} {c g : ℝ → ℝ → ℝ}
    {lam z t : ℝ} (hz : 0 ≤ z) (hg : ∀ ζ ∈ Icc 0 z, g ζ t = c₀ ζ - c ζ t)
    (hc : IntervalIntegrable (fun ζ ↦ c ζ t) volume 0 z)
    (hc₀ : IntervalIntegrable c₀ volume 0 z) :
    (∫ ζ in (0 : ℝ)..z, beerLambertAbsorbance ε_c ε_g lam (c ζ t) (g ζ t)) =
      (ε_c lam - ε_g lam) * (∫ ζ in (0 : ℝ)..z, c ζ t) +
        ε_g lam * (∫ ζ in (0 : ℝ)..z, c₀ ζ) := by
  have hcongr : EqOn (fun ζ ↦ beerLambertAbsorbance ε_c ε_g lam (c ζ t) (g ζ t))
      (fun ζ ↦ (ε_c lam - ε_g lam) * c ζ t + ε_g lam * c₀ ζ) (uIcc 0 z) := fun ζ hζ ↦ by
    rw [uIcc_of_le hz] at hζ; exact beerLambertAbsorbance_eq_eliminated (hg ζ hζ)
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_add (hc.const_mul _) (hc₀.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Repaired dimensional normalized Beer–Lambert intensity $\hat{I}(\lambda, m) =
(I_0(\lambda) / I_{\mathrm{ref}}) \exp(-((\varepsilon_c(\lambda) - \varepsilon_g(\lambda)) m +
\varepsilon_g(\lambda) C_0(z)))$. -/
def dimIntensity (I_ref : ℝ) (I₀ ε_c ε_g : ℝ → ℝ) (lam m C₀_z : ℝ) : ℝ :=
  (I₀ lam / I_ref) * Real.exp (-((ε_c lam - ε_g lam) * m + ε_g lam * C₀_z))
theorem dimIntensity_def (I_ref : ℝ) (I₀ ε_c ε_g : ℝ → ℝ) (lam m C₀_z : ℝ) :
    dimIntensity I_ref I₀ ε_c ε_g lam m C₀_z =
      (I₀ lam / I_ref) * Real.exp (-((ε_c lam - ε_g lam) * m + ε_g lam * C₀_z)) := rfl

/-- `dimIntensity` is nonnegative whenever $0 \le I_{\mathrm{ref}}$ and $0 \le I_0(\lambda)$. -/
theorem dimIntensity_nonneg {I_ref : ℝ} {I₀ ε_c ε_g : ℝ → ℝ} {lam m C₀_z : ℝ}
    (hI_ref : 0 ≤ I_ref) (hI₀ : 0 ≤ I₀ lam) : 0 ≤ dimIntensity I_ref I₀ ε_c ε_g lam m C₀_z :=
  mul_nonneg (div_nonneg hI₀ hI_ref) (Real.exp_pos _).le

/-- `dimIntensity` is strictly positive whenever $0 < I_{\mathrm{ref}}$ and $0 < I_0(\lambda)$. -/
theorem dimIntensity_pos {I_ref : ℝ} {I₀ ε_c ε_g : ℝ → ℝ} {lam m C₀_z : ℝ}
    (hI_ref : 0 < I_ref) (hI₀ : 0 < I₀ lam) : 0 < dimIntensity I_ref I₀ ε_c ε_g lam m C₀_z :=
  mul_pos (div_pos hI₀ hI_ref) (Real.exp_pos _)

/-- Literal printed dimensional normalized intensity inserting `μ` inside the exponential. -/
def dimIntensityLiteral (μ I_ref : ℝ) (I₀ ε_c ε_g : ℝ → ℝ) (lam m C₀_z : ℝ) : ℝ :=
  (I₀ lam / I_ref) * Real.exp (-μ * ((ε_c lam - ε_g lam) * m + ε_g lam * C₀_z))
theorem dimIntensityLiteral_def (μ I_ref : ℝ) (I₀ ε_c ε_g : ℝ → ℝ) (lam m C₀_z : ℝ) :
    dimIntensityLiteral μ I_ref I₀ ε_c ε_g lam m C₀_z =
      (I₀ lam / I_ref) * Real.exp (-μ * ((ε_c lam - ε_g lam) * m + ε_g lam * C₀_z)) := rfl
@[simp, grind =]
theorem dimIntensityLiteral_one (I_ref : ℝ) (I₀ ε_c ε_g : ℝ → ℝ) (lam m C₀_z : ℝ) :
    dimIntensityLiteral 1 I_ref I₀ ε_c ε_g lam m C₀_z =
      dimIntensity I_ref I₀ ε_c ε_g lam m C₀_z := by
  rw [dimIntensityLiteral_def, dimIntensity_def, neg_one_mul]

/-- Dimensionless Beer–Lambert intensity $\hat{I}(\lambda, z, m) = I(\lambda)
\exp(-\mu (\varepsilon_\nu(\lambda) m + z \varepsilon_g(\lambda)))$. -/
def adimIntensity (μ : ℝ) (I ε_ν ε_g : ℝ → ℝ) (lam z m : ℝ) : ℝ :=
  I lam * Real.exp (-μ * (ε_ν lam * m + z * ε_g lam))
theorem adimIntensity_def (μ : ℝ) (I ε_ν ε_g : ℝ → ℝ) (lam z m : ℝ) :
    adimIntensity μ I ε_ν ε_g lam z m = I lam * Real.exp (-μ * (ε_ν lam * m + z * ε_g lam)) := rfl
@[simp, grind =] theorem adimIntensity_zero_mu (I ε_ν ε_g : ℝ → ℝ) (lam z m : ℝ) :
    adimIntensity 0 I ε_ν ε_g lam z m = I lam := by simp [adimIntensity_def]
@[simp, grind =] theorem adimIntensity_zero_depth (μ : ℝ) (I ε_ν ε_g : ℝ → ℝ) (lam : ℝ) :
    adimIntensity μ I ε_ν ε_g lam 0 0 = I lam := by simp [adimIntensity_def]

/-- `adimIntensity` is nonnegative whenever $0 \le I(\lambda)$. -/
theorem adimIntensity_nonneg {μ : ℝ} {I ε_ν ε_g : ℝ → ℝ} {lam z m : ℝ} (hI : 0 ≤ I lam) :
    0 ≤ adimIntensity μ I ε_ν ε_g lam z m := mul_nonneg hI (Real.exp_pos _).le

/-- `adimIntensity` is strictly positive whenever $0 < I(\lambda)$. -/
theorem adimIntensity_pos {μ : ℝ} {I ε_ν ε_g : ℝ → ℝ} {lam z m : ℝ} (hI : 0 < I lam) :
    0 < adimIntensity μ I ε_ν ε_g lam z m := mul_pos hI (Real.exp_pos _)

/-- Dimensionless absorptivity ratio $\nu = \varepsilon_c^{\mathrm{ref}} /
\varepsilon_g^{\mathrm{ref}}$. -/
def adimNu (ε_c_ref ε_g_ref : ℝ) : ℝ := ε_c_ref / ε_g_ref
theorem adimNu_def (ε_c_ref ε_g_ref : ℝ) : adimNu ε_c_ref ε_g_ref = ε_c_ref / ε_g_ref := rfl

/-- `adimNu` is strictly positive for positive reference molar absorptivities. -/
theorem adimNu_pos {ε_c_ref ε_g_ref : ℝ} (hε_c : 0 < ε_c_ref) (hε_g : 0 < ε_g_ref) :
    0 < adimNu ε_c_ref ε_g_ref := div_pos hε_c hε_g

/-- Dimensionless optical attenuation number $\mu = L c^{\mathrm{ref}}
\varepsilon_g^{\mathrm{ref}}$. -/
def adimMu (L c_ref ε_g_ref : ℝ) : ℝ := L * c_ref * ε_g_ref
theorem adimMu_def (L c_ref ε_g_ref : ℝ) : adimMu L c_ref ε_g_ref = L * c_ref * ε_g_ref := rfl

/-- `adimMu` is strictly positive for positive `L`, `c_ref`, and `ε_g_ref`. -/
theorem adimMu_pos {L c_ref ε_g_ref : ℝ} (hL : 0 < L) (hc : 0 < c_ref) (hε_g : 0 < ε_g_ref) :
    0 < adimMu L c_ref ε_g_ref := mul_pos (mul_pos hL hc) hε_g

/-- Dimensionless Arrhenius kinetic group $\xi = (\lambda_M - \lambda_m) w^{\mathrm{ref}} T_{\max} A
\exp(-E_a / (R_{\mathrm{gas}} T))$. -/
def adimXi (lam_m lam_M w_ref T_max A E_a R_gas temp : ℝ) : ℝ :=
  (lam_M - lam_m) * w_ref * T_max * A * Real.exp (-E_a / (R_gas * temp))
theorem adimXi_def (lam_m lam_M w_ref T_max A E_a R_gas temp : ℝ) :
    adimXi lam_m lam_M w_ref T_max A E_a R_gas temp =
      (lam_M - lam_m) * w_ref * T_max * A * Real.exp (-E_a / (R_gas * temp)) := rfl

/-- `adimXi` is strictly positive when $\lambda_m < \lambda_M$, $w^{\mathrm{ref}} > 0$,
$T_{\max} > 0$, and $A > 0$. -/
theorem adimXi_pos {lam_m lam_M w_ref T_max A E_a R_gas temp : ℝ}
    (hlam : lam_m < lam_M) (hw : 0 < w_ref) (hT : 0 < T_max) (hA : 0 < A) :
    0 < adimXi lam_m lam_M w_ref T_max A E_a R_gas temp :=
  mul_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr hlam) hw) hT) hA) (Real.exp_pos _)

/-- Dimensionless rescaled concentration $\tilde{c}(\tilde{z}, \tilde{t}) =
c(\tilde{z} L, \tilde{t} T_{\max}) / c^{\mathrm{ref}}$. -/
def adimConc (L T_max c_ref : ℝ) (c : ℝ → ℝ → ℝ) (z t : ℝ) : ℝ := c (z * L) (t * T_max) / c_ref
theorem adimConc_def (L T_max c_ref : ℝ) (c : ℝ → ℝ → ℝ) (z t : ℝ) :
    adimConc L T_max c_ref c z t = c (z * L) (t * T_max) / c_ref := rfl

/-- Inverse dimensional concentration $c(z, t) = c^{\mathrm{ref}} \tilde{c}(z / L, t / T_{\max})$.
-/
def dimConc (L T_max c_ref : ℝ) (c_tilde : ℝ → ℝ → ℝ) (z t : ℝ) : ℝ :=
  c_ref * c_tilde (z / L) (t / T_max)
theorem dimConc_def (L T_max c_ref : ℝ) (c_tilde : ℝ → ℝ → ℝ) (z t : ℝ) :
    dimConc L T_max c_ref c_tilde z t = c_ref * c_tilde (z / L) (t / T_max) := rfl

/-- `adimConc` is a left inverse to `dimConc` for nonzero `L`, `T_max`, and `c_ref`. -/
theorem adimConc_dimConc {L T_max c_ref : ℝ} (hL : L ≠ 0) (hT : T_max ≠ 0) (hc_ref : c_ref ≠ 0)
    (c_tilde : ℝ → ℝ → ℝ) : adimConc L T_max c_ref (dimConc L T_max c_ref c_tilde) = c_tilde := by
  ext z t; rw [adimConc_def, dimConc_def, mul_div_cancel_right₀ z hL, mul_div_cancel_right₀ t hT,
    mul_div_cancel_left₀ _ hc_ref]

/-- `dimConc` is a left inverse to `adimConc` for nonzero `L`, `T_max`, and `c_ref`. -/
theorem dimConc_adimConc {L T_max c_ref : ℝ} (hL : L ≠ 0) (hT : T_max ≠ 0) (hc_ref : c_ref ≠ 0)
    (c : ℝ → ℝ → ℝ) : dimConc L T_max c_ref (adimConc L T_max c_ref c) = c := by
  ext z t; rw [dimConc_def, adimConc_def, div_mul_cancel₀ z hL, div_mul_cancel₀ t hT,
    mul_div_cancel₀ _ hc_ref]

/-- Dimensionless humidity profile $\tilde{w}(\tilde{z}) = w(\tilde{z} L) / w^{\mathrm{ref}}$. -/
def adimWater (L w_ref : ℝ) (w : ℝ → ℝ) (z : ℝ) : ℝ := w (z * L) / w_ref
theorem adimWater_def (L w_ref : ℝ) (w : ℝ → ℝ) (z : ℝ) :
    adimWater L w_ref w z = w (z * L) / w_ref := rfl

/-- Dimensionless surface irradiance $\tilde{I}(\tilde{\lambda}) =
I_0(\lambda_m + \tilde{\lambda} (\lambda_M - \lambda_m)) / I_{\mathrm{ref}}$. -/
def adimIrradiance (lam_m lam_M I_ref : ℝ) (I₀ : ℝ → ℝ) (lam : ℝ) : ℝ :=
  I₀ (lam_m + lam * (lam_M - lam_m)) / I_ref
theorem adimIrradiance_def (lam_m lam_M I_ref : ℝ) (I₀ : ℝ → ℝ) (lam : ℝ) :
    adimIrradiance lam_m lam_M I_ref I₀ lam = I₀ (lam_m + lam * (lam_M - lam_m)) / I_ref := rfl

/-- Dimensionless cadmium sulfate absorptivity $\tilde{\varepsilon}_g(\tilde{\lambda}) =
\varepsilon_g(\lambda_m + \tilde{\lambda} (\lambda_M - \lambda_m)) / \varepsilon_g^{\mathrm{ref}}$.
-/
def adimAbsorpG (lam_m lam_M ε_g_ref : ℝ) (ε_g : ℝ → ℝ) (lam : ℝ) : ℝ :=
  ε_g (lam_m + lam * (lam_M - lam_m)) / ε_g_ref
theorem adimAbsorpG_def (lam_m lam_M ε_g_ref : ℝ) (ε_g : ℝ → ℝ) (lam : ℝ) :
    adimAbsorpG lam_m lam_M ε_g_ref ε_g lam =
      ε_g (lam_m + lam * (lam_M - lam_m)) / ε_g_ref := rfl

/-- Dimensionless cadmium sulfide absorptivity $\tilde{\varepsilon}_c(\tilde{\lambda}) =
\varepsilon_c(\lambda_m + \tilde{\lambda} (\lambda_M - \lambda_m)) / \varepsilon_c^{\mathrm{ref}}$.
-/
def adimAbsorpC (lam_m lam_M ε_c_ref : ℝ) (ε_c : ℝ → ℝ) (lam : ℝ) : ℝ :=
  ε_c (lam_m + lam * (lam_M - lam_m)) / ε_c_ref
theorem adimAbsorpC_def (lam_m lam_M ε_c_ref : ℝ) (ε_c : ℝ → ℝ) (lam : ℝ) :
    adimAbsorpC lam_m lam_M ε_c_ref ε_c lam =
      ε_c (lam_m + lam * (lam_M - lam_m)) / ε_c_ref := rfl

/-- Dimensionless weighted absorptivity difference $\tilde{\varepsilon}_\nu(\tilde{\lambda}) =
\nu \tilde{\varepsilon}_c(\tilde{\lambda}) - \tilde{\varepsilon}_g(\tilde{\lambda})$. -/
def adimAbsorpDiff (ν : ℝ) (ε_c_tilde ε_g_tilde : ℝ → ℝ) (lam : ℝ) : ℝ :=
  ν * ε_c_tilde lam - ε_g_tilde lam
theorem adimAbsorpDiff_def (ν : ℝ) (ε_c_tilde ε_g_tilde : ℝ → ℝ) (lam : ℝ) :
    adimAbsorpDiff ν ε_c_tilde ε_g_tilde lam = ν * ε_c_tilde lam - ε_g_tilde lam := rfl

/-- Literal Beer–Lambert rescaling identity: inserting a factor `μ` inside `dimIntensityLiteral`
produces `μ * adimMu L c_ref ε_g_ref` in `adimIntensity` (in particular yielding
`(adimMu L c_ref ε_g_ref) ^ 2` when `μ = adimMu L c_ref ε_g_ref`). -/
theorem dimIntensityLiteral_eq_adimIntensity
    {μ L c_ref ε_c_ref ε_g_ref I_ref lam_m lam_M : ℝ}
    {I₀ ε_c ε_g : ℝ → ℝ} (hε_c : ε_c_ref ≠ 0) (hε_g : ε_g_ref ≠ 0) (lam z m : ℝ) :
    dimIntensityLiteral μ I_ref I₀ ε_c ε_g (lam_m + lam * (lam_M - lam_m))
        (L * c_ref * m) (L * c_ref * z) =
      adimIntensity (μ * adimMu L c_ref ε_g_ref) (adimIrradiance lam_m lam_M I_ref I₀)
        (adimAbsorpDiff (adimNu ε_c_ref ε_g_ref) (adimAbsorpC lam_m lam_M ε_c_ref ε_c)
          (adimAbsorpG lam_m lam_M ε_g_ref ε_g))
        (adimAbsorpG lam_m lam_M ε_g_ref ε_g) lam z m := by
  rw [dimIntensityLiteral_def, adimIntensity_def, adimIrradiance_def, adimAbsorpDiff_def,
    adimNu_def, adimAbsorpC_def, adimAbsorpG_def, adimMu_def]
  congr 2; field_simp [hε_c, hε_g]

/-- Repaired Beer–Lambert rescaling identity: the true Beer–Lambert normalized intensity
`dimIntensity` rescales directly to `adimIntensity` with optical depth `adimMu L c_ref ε_g_ref`. -/
theorem dimIntensity_eq_adimIntensity
    {L c_ref ε_c_ref ε_g_ref I_ref lam_m lam_M : ℝ}
    {I₀ ε_c ε_g : ℝ → ℝ} (hε_c : ε_c_ref ≠ 0) (hε_g : ε_g_ref ≠ 0) (lam z m : ℝ) :
    dimIntensity I_ref I₀ ε_c ε_g (lam_m + lam * (lam_M - lam_m))
        (L * c_ref * m) (L * c_ref * z) =
      adimIntensity (adimMu L c_ref ε_g_ref) (adimIrradiance lam_m lam_M I_ref I₀)
        (adimAbsorpDiff (adimNu ε_c_ref ε_g_ref) (adimAbsorpC lam_m lam_M ε_c_ref ε_c)
          (adimAbsorpG lam_m lam_M ε_g_ref ε_g))
        (adimAbsorpG lam_m lam_M ε_g_ref ε_g) lam z m := by
  simpa using dimIntensityLiteral_eq_adimIntensity (μ := 1) (L := L) (c_ref := c_ref)
    (I_ref := I_ref) (lam_m := lam_m) (lam_M := lam_M) (I₀ := I₀) hε_c hε_g lam z m

/-- Classical solution predicate for the dimensionless cadmium yellow photodegradation equation on
$[0, 1] \times [0, 1]$ with unit initial condition $c(z, 0) = 1$. -/
def IsContinuousSolution (ξ μ : ℝ) (w I ε_ν ε_g : ℝ → ℝ) (c : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry c) (Icc 0 1 ×ˢ Icc 0 1) ∧ (∀ z ∈ Icc 0 1, c z 0 = 1) ∧
  ∀ z ∈ Icc 0 1, ∀ t ∈ Icc 0 1, HasDerivWithinAt (c z)
    (-ξ * w z * c z t * ∫ l in (0 : ℝ)..1,
      eilersPeeters (adimIntensity μ I ε_ν ε_g l z (∫ ζ in (0 : ℝ)..z, c ζ t))) (Icc 0 1) t
theorem isContinuousSolution_def {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ} :
    IsContinuousSolution ξ μ w I ε_ν ε_g c ↔
      ContinuousOn (Function.uncurry c) (Icc 0 1 ×ˢ Icc 0 1) ∧ (∀ z ∈ Icc 0 1, c z 0 = 1) ∧
      ∀ z ∈ Icc 0 1, ∀ t ∈ Icc 0 1, HasDerivWithinAt (c z)
        (-ξ * w z * c z t * ∫ l in (0 : ℝ)..1,
          eilersPeeters (adimIntensity μ I ε_ν ε_g l z (∫ ζ in (0 : ℝ)..z, c ζ t)))
        (Icc 0 1) t := Iff.rfl

/-- Joint space-time continuity of a dimensionless solution on $[0, 1] \times [0, 1]$. -/
theorem IsContinuousSolution.continuousOn {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (h : IsContinuousSolution ξ μ w I ε_ν ε_g c) :
    ContinuousOn (Function.uncurry c) (Icc 0 1 ×ˢ Icc 0 1) := h.1

/-- Unit initial condition $c(z, 0) = 1$ of a dimensionless solution on $[0, 1]$. -/
theorem IsContinuousSolution.init {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (h : IsContinuousSolution ξ μ w I ε_ν ε_g c) {z : ℝ} (hz : z ∈ Icc 0 1) : c z 0 = 1 :=
  h.2.1 z hz

/-- Pointwise time-derivative evolution law of a dimensionless solution on $[0, 1] \times [0, 1]$.
-/
theorem IsContinuousSolution.hasDerivWithinAt {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (h : IsContinuousSolution ξ μ w I ε_ν ε_g c) {z t : ℝ} (hz : z ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt (c z)
      (-ξ * w z * c z t * ∫ l in (0 : ℝ)..1,
        eilersPeeters (adimIntensity μ I ε_ν ε_g l z (∫ ζ in (0 : ℝ)..z, c ζ t)))
      (Icc 0 1) t := h.2.2 z hz t ht

/-- Repaired classical solution predicate for the dimensional cadmium yellow photodegradation
equation on $[0, L] \times [0, T_{\max}]$ with $c(z, 0) = c^{\mathrm{ref}}$. -/
def IsDimSolution (L T_max lam_m lam_M A E_a R_gas temp c_ref I_ref : ℝ)
    (w I₀ ε_c ε_g : ℝ → ℝ) (c : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry c) (Icc 0 L ×ˢ Icc 0 T_max) ∧ (∀ z ∈ Icc 0 L, c z 0 = c_ref) ∧
  ∀ z ∈ Icc 0 L, ∀ t ∈ Icc 0 T_max, HasDerivWithinAt (c z)
    (-A * Real.exp (-E_a / (R_gas * temp)) * w z * c z t * ∫ lam in lam_m..lam_M,
      eilersPeeters (dimIntensity I_ref I₀ ε_c ε_g lam (∫ ζ in (0 : ℝ)..z, c ζ t) (c_ref * z)))
    (Icc 0 T_max) t
theorem isDimSolution_def {L T_max lam_m lam_M A E_a R_gas temp c_ref I_ref : ℝ}
    {w I₀ ε_c ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ} :
    IsDimSolution L T_max lam_m lam_M A E_a R_gas temp c_ref I_ref w I₀ ε_c ε_g c ↔
      ContinuousOn (Function.uncurry c) (Icc 0 L ×ˢ Icc 0 T_max) ∧ (∀ z ∈ Icc 0 L, c z 0 = c_ref) ∧
      ∀ z ∈ Icc 0 L, ∀ t ∈ Icc 0 T_max, HasDerivWithinAt (c z)
        (-A * Real.exp (-E_a / (R_gas * temp)) * w z * c z t * ∫ lam in lam_m..lam_M,
          eilersPeeters (dimIntensity I_ref I₀ ε_c ε_g lam (∫ ζ in (0 : ℝ)..z, c ζ t) (c_ref * z)))
        (Icc 0 T_max) t := Iff.rfl

/-- Literal classical solution predicate for the printed dimensional equation containing `μ` inside
`dimIntensityLiteral`. -/
def IsDimSolutionLiteral (μ L T_max lam_m lam_M A E_a R_gas temp c_ref I_ref : ℝ)
    (w I₀ ε_c ε_g : ℝ → ℝ) (c : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry c) (Icc 0 L ×ˢ Icc 0 T_max) ∧ (∀ z ∈ Icc 0 L, c z 0 = c_ref) ∧
  ∀ z ∈ Icc 0 L, ∀ t ∈ Icc 0 T_max, HasDerivWithinAt (c z)
    (-A * Real.exp (-E_a / (R_gas * temp)) * w z * c z t * ∫ lam in lam_m..lam_M, eilersPeeters
      (dimIntensityLiteral μ I_ref I₀ ε_c ε_g lam (∫ ζ in (0 : ℝ)..z, c ζ t) (c_ref * z)))
    (Icc 0 T_max) t
theorem isDimSolutionLiteral_def {μ L T_max lam_m lam_M A E_a R_gas temp c_ref I_ref : ℝ}
    {w I₀ ε_c ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ} :
    IsDimSolutionLiteral μ L T_max lam_m lam_M A E_a R_gas temp c_ref I_ref w I₀ ε_c ε_g c ↔
      ContinuousOn (Function.uncurry c) (Icc 0 L ×ˢ Icc 0 T_max) ∧ (∀ z ∈ Icc 0 L, c z 0 = c_ref) ∧
      ∀ z ∈ Icc 0 L, ∀ t ∈ Icc 0 T_max, HasDerivWithinAt (c z)
        (-A * Real.exp (-E_a / (R_gas * temp)) * w z * c z t * ∫ lam in lam_m..lam_M,
          eilersPeeters
            (dimIntensityLiteral μ I_ref I₀ ε_c ε_g lam (∫ ζ in (0 : ℝ)..z, c ζ t) (c_ref * z)))
        (Icc 0 T_max) t := Iff.rfl
@[simp, grind =]
theorem isDimSolutionLiteral_one (L T_max lam_m lam_M A E_a R_gas temp c_ref I_ref : ℝ)
    (w I₀ ε_c ε_g : ℝ → ℝ) (c : ℝ → ℝ → ℝ) :
    IsDimSolutionLiteral 1 L T_max lam_m lam_M A E_a R_gas temp c_ref I_ref w I₀ ε_c ε_g c ↔
      IsDimSolution L T_max lam_m lam_M A E_a R_gas temp c_ref I_ref w I₀ ε_c ε_g c := by
  simp [isDimSolutionLiteral_def, isDimSolution_def]

private lemma dim_rhs_rescaled_eq
    {μ L T_max lam_m lam_M A E_a R_gas temp c_ref w_ref ε_c_ref ε_g_ref I_ref : ℝ}
    {w I₀ ε_c ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc_ref : c_ref ≠ 0) (hw_ref : w_ref ≠ 0) (hε_c : ε_c_ref ≠ 0) (hε_g : ε_g_ref ≠ 0)
    (z t : ℝ) :
    (-A * Real.exp (-E_a / (R_gas * temp)) * w (z * L) * c (z * L) (t * T_max) *
      ∫ lam in lam_m..lam_M, eilersPeeters (dimIntensityLiteral μ I_ref I₀ ε_c ε_g lam
        (∫ ζ in (0 : ℝ)..(z * L), c ζ (t * T_max)) (c_ref * (z * L)))) * T_max / c_ref =
      -adimXi lam_m lam_M w_ref T_max A E_a R_gas temp *
        adimWater L w_ref w z * adimConc L T_max c_ref c z t *
        ∫ l in (0 : ℝ)..1, eilersPeeters
          (adimIntensity (μ * adimMu L c_ref ε_g_ref) (adimIrradiance lam_m lam_M I_ref I₀)
            (adimAbsorpDiff (adimNu ε_c_ref ε_g_ref) (adimAbsorpC lam_m lam_M ε_c_ref ε_c)
              (adimAbsorpG lam_m lam_M ε_g_ref ε_g))
            (adimAbsorpG lam_m lam_M ε_g_ref ε_g) l z
            (∫ ζ in (0 : ℝ)..z, adimConc L T_max c_ref c ζ t)) := by
  have hspatial : (∫ ζ in (0 : ℝ)..(z * L), c ζ (t * T_max)) =
      L * c_ref * ∫ ζ in (0 : ℝ)..z, adimConc L T_max c_ref c ζ t := by
    have hmul := intervalIntegral.smul_integral_comp_mul_right (a := (0 : ℝ)) (b := z)
      (f := fun ζ ↦ c ζ (t * T_max)) L
    simp only [smul_eq_mul, zero_mul] at hmul
    rw [← hmul]; simp_rw [adimConc_def]; rw [intervalIntegral.integral_div]; field_simp [hc_ref]
  have hC₀ : c_ref * (z * L) = L * c_ref * z := by ring
  have hcomp := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1)
    (f := fun lam ↦ eilersPeeters (dimIntensityLiteral μ I_ref I₀ ε_c ε_g lam
      (∫ ζ in (0 : ℝ)..(z * L), c ζ (t * T_max)) (c_ref * (z * L)))) (lam_M - lam_m) lam_m
  simp only [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel] at hcomp
  rw [← hcomp, adimXi_def, adimWater_def, adimConc_def]
  have hcongr : (∫ x in (0 : ℝ)..1, eilersPeeters (dimIntensityLiteral μ I_ref I₀ ε_c ε_g
      (lam_m + (lam_M - lam_m) * x) (∫ ζ in (0 : ℝ)..(z * L), c ζ (t * T_max))
      (c_ref * (z * L)))) =
      ∫ l in (0 : ℝ)..1, eilersPeeters
        (adimIntensity (μ * adimMu L c_ref ε_g_ref) (adimIrradiance lam_m lam_M I_ref I₀)
          (adimAbsorpDiff (adimNu ε_c_ref ε_g_ref) (adimAbsorpC lam_m lam_M ε_c_ref ε_c)
            (adimAbsorpG lam_m lam_M ε_g_ref ε_g))
          (adimAbsorpG lam_m lam_M ε_g_ref ε_g) l z
          (∫ ζ in (0 : ℝ)..z, adimConc L T_max c_ref c ζ t)) := by
    refine intervalIntegral.integral_congr (fun l _ ↦ ?_)
    have hcomm : lam_m + (lam_M - lam_m) * l = lam_m + l * (lam_M - lam_m) := by ring
    rw [hcomm, hspatial, hC₀, dimIntensityLiteral_eq_adimIntensity hε_c hε_g]
  rw [hcongr]; field_simp [hc_ref, hw_ref]

/-- Exact equivalence between literal dimensional solutions (with parameter `μ` inside the
exponential) and dimensionless solutions with optical depth `μ * adimMu L c_ref ε_g_ref`. -/
theorem isDimSolutionLiteral_iff_isContinuousSolution_adimConc
    {μ L T_max lam_m lam_M A E_a R_gas temp c_ref w_ref ε_c_ref ε_g_ref I_ref : ℝ}
    {w I₀ ε_c ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T_max) (hc_ref : c_ref ≠ 0) (hw_ref : w_ref ≠ 0)
    (hε_c : ε_c_ref ≠ 0) (hε_g : ε_g_ref ≠ 0) :
    IsDimSolutionLiteral μ L T_max lam_m lam_M A E_a R_gas temp c_ref I_ref w I₀ ε_c ε_g c ↔
      IsContinuousSolution (adimXi lam_m lam_M w_ref T_max A E_a R_gas temp)
        (μ * adimMu L c_ref ε_g_ref) (adimWater L w_ref w) (adimIrradiance lam_m lam_M I_ref I₀)
        (adimAbsorpDiff (adimNu ε_c_ref ε_g_ref) (adimAbsorpC lam_m lam_M ε_c_ref ε_c)
          (adimAbsorpG lam_m lam_M ε_g_ref ε_g))
        (adimAbsorpG lam_m lam_M ε_g_ref ε_g) (adimConc L T_max c_ref c) := by
  have hmL : ∀ {z : ℝ}, z ∈ Icc 0 1 → z * L ∈ Icc 0 L := fun hz ↦
    ⟨mul_nonneg hz.1 hL.le, mul_le_of_le_one_left hL.le hz.2⟩
  have hmT : ∀ {t : ℝ}, t ∈ Icc 0 1 → t * T_max ∈ Icc 0 T_max := fun ht ↦
    ⟨mul_nonneg ht.1 hT.le, mul_le_of_le_one_left hT.le ht.2⟩
  have hdL : ∀ {z : ℝ}, z ∈ Icc 0 L → z / L ∈ Icc 0 1 := fun hz ↦
    ⟨div_nonneg hz.1 hL.le, (div_le_one hL).mpr hz.2⟩
  have hdT : ∀ {t : ℝ}, t ∈ Icc 0 T_max → t / T_max ∈ Icc 0 1 := fun ht ↦
    ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
  constructor
  · rintro ⟨hc_cont, hc_init, hc_deriv⟩
    refine ⟨?_, fun z hz ↦ ?_, fun z hz t ht ↦ ?_⟩
    · have hφ : Continuous (fun p : ℝ × ℝ ↦ (p.1 * L, p.2 * T_max)) :=
        (continuous_fst.mul continuous_const).prodMk (continuous_snd.mul continuous_const)
      exact (hc_cont.comp (hφ.continuousOn (s := Icc 0 1 ×ˢ Icc 0 1))
        (fun _ ⟨hz, ht⟩ ↦ ⟨hmL hz, hmT ht⟩)).div_const c_ref
    · rw [adimConc_def, zero_mul, hc_init (z * L) (hmL hz), div_self hc_ref]
    · have hg : HasDerivWithinAt (fun s : ℝ ↦ s * T_max) T_max (Icc 0 1) t := by
        simpa using ((hasDerivAt_id t).mul_const T_max).hasDerivWithinAt
      have hcomp := ((hc_deriv (z * L) (hmL hz) (t * T_max) (hmT ht)).comp t hg
        (fun _ hs ↦ hmT hs)).div_const c_ref
      rwa [dim_rhs_rescaled_eq hc_ref hw_ref hε_c hε_g z t] at hcomp
  · rintro ⟨hc_cont, hc_init, hc_deriv⟩
    refine ⟨?_, fun z hz ↦ ?_, fun z hz t ht ↦ ?_⟩
    · have hψ : Continuous (fun p : ℝ × ℝ ↦ (p.1 / L, p.2 / T_max)) :=
        (continuous_fst.div_const L).prodMk (continuous_snd.div_const T_max)
      refine ((hc_cont.comp (hψ.continuousOn (s := Icc 0 L ×ˢ Icc 0 T_max))
        (fun _ ⟨hz, ht⟩ ↦ ⟨hdL hz, hdT ht⟩)).const_smul c_ref).congr (fun p _ ↦ ?_)
      simp only [Function.comp_apply, Pi.smul_apply, Function.uncurry_apply_pair, smul_eq_mul,
        ← dimConc_def]
      exact (congr_fun (congr_fun (dimConc_adimConc hL.ne' hT.ne' hc_ref c) p.1) p.2).symm
    · have h0 := hc_init (z / L) (hdL hz)
      rwa [adimConc_def, div_mul_cancel₀ z hL.ne', zero_mul, div_eq_one_iff_eq hc_ref] at h0
    · have hg : HasDerivWithinAt (fun τ : ℝ ↦ τ / T_max) (1 / T_max) (Icc 0 T_max) t := by
        simpa using ((hasDerivAt_id t).div_const T_max).hasDerivWithinAt
      have hcomp := ((hc_deriv (z / L) (hdL hz) (t / T_max) (hdT ht)).comp t hg
        (fun _ hτ ↦ hdT hτ)).const_mul c_ref
      rw [← dim_rhs_rescaled_eq hc_ref hw_ref hε_c hε_g (z / L) (t / T_max)] at hcomp
      have hfn :
          (fun y ↦ c_ref * (adimConc L T_max c_ref c (z / L) ∘ fun τ ↦ τ / T_max) y) = c z := by
        ext τ; exact congr_fun (congr_fun (dimConc_adimConc hL.ne' hT.ne' hc_ref c) z) τ
      rw [hfn, div_mul_cancel₀ z hL.ne', div_mul_cancel₀ t hT.ne'] at hcomp
      convert hcomp using 1; have hT_ne : T_max ≠ 0 := hT.ne'; field_simp [hc_ref, hT_ne]

/-- Full rescaling equivalence between `IsDimSolution` and `IsContinuousSolution`. -/
theorem isDimSolution_iff_isContinuousSolution_adimConc
    {L T_max lam_m lam_M A E_a R_gas temp c_ref w_ref ε_c_ref ε_g_ref I_ref : ℝ}
    {w I₀ ε_c ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T_max) (hc_ref : c_ref ≠ 0) (hw_ref : w_ref ≠ 0)
    (hε_c : ε_c_ref ≠ 0) (hε_g : ε_g_ref ≠ 0) :
    IsDimSolution L T_max lam_m lam_M A E_a R_gas temp c_ref I_ref w I₀ ε_c ε_g c ↔
      IsContinuousSolution (adimXi lam_m lam_M w_ref T_max A E_a R_gas temp)
        (adimMu L c_ref ε_g_ref) (adimWater L w_ref w) (adimIrradiance lam_m lam_M I_ref I₀)
        (adimAbsorpDiff (adimNu ε_c_ref ε_g_ref) (adimAbsorpC lam_m lam_M ε_c_ref ε_c)
          (adimAbsorpG lam_m lam_M ε_g_ref ε_g))
        (adimAbsorpG lam_m lam_M ε_g_ref ε_g) (adimConc L T_max c_ref c) := by
  simpa using isDimSolutionLiteral_iff_isContinuousSolution_adimConc (μ := 1)
    hL hT hc_ref hw_ref hε_c hε_g

/-- Dual reconstruction equivalence: `c_tilde` solves `IsContinuousSolution` iff `dimConc` solves
`IsDimSolution`. -/
theorem isContinuousSolution_iff_isDimSolution_dimConc
    {L T_max lam_m lam_M A E_a R_gas temp c_ref w_ref ε_c_ref ε_g_ref I_ref : ℝ}
    {w I₀ ε_c ε_g : ℝ → ℝ} {c_tilde : ℝ → ℝ → ℝ}
    (hL : 0 < L) (hT : 0 < T_max) (hc_ref : c_ref ≠ 0) (hw_ref : w_ref ≠ 0)
    (hε_c : ε_c_ref ≠ 0) (hε_g : ε_g_ref ≠ 0) :
    IsContinuousSolution (adimXi lam_m lam_M w_ref T_max A E_a R_gas temp)
        (adimMu L c_ref ε_g_ref) (adimWater L w_ref w) (adimIrradiance lam_m lam_M I_ref I₀)
        (adimAbsorpDiff (adimNu ε_c_ref ε_g_ref) (adimAbsorpC lam_m lam_M ε_c_ref ε_c)
          (adimAbsorpG lam_m lam_M ε_g_ref ε_g))
        (adimAbsorpG lam_m lam_M ε_g_ref ε_g) c_tilde ↔
      IsDimSolution L T_max lam_m lam_M A E_a R_gas temp c_ref I_ref w I₀ ε_c ε_g
        (dimConc L T_max c_ref c_tilde) := by
  rw [isDimSolution_iff_isContinuousSolution_adimConc hL hT hc_ref hw_ref hε_c hε_g,
    adimConc_dimConc hL.ne' hT.ne' hc_ref]

/-! ### Non-Vacuity Witnesses for Dimensionless and Dimensional Solutions -/

/-- Closed-form spatially and temporally varying positive solution witness
$c(z, t) = \exp(-(1 - z) t)$ for `IsContinuousSolution` with positive parameters $\xi = 1$,
$\mu = 1$, spatially varying water profile $w(z) = 1 - z$, and unit irradiance $I(\lambda) = 1$. -/
theorem isContinuousSolution_exp_witness :
    IsContinuousSolution 1 1 (fun z ↦ 1 - z) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun z t ↦ Real.exp (-(1 - z) * t)) := by
  refine ⟨?_, fun _ _ ↦ by simp, ?_⟩
  · exact (Real.continuous_exp.comp
      (((continuous_const.sub continuous_fst).neg).mul continuous_snd)).continuousOn
  · intro z _ t _
    have hint : (∫ l in (0 : ℝ)..1, eilersPeeters
        (adimIntensity 1 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) l z
          (∫ ζ in (0 : ℝ)..z, Real.exp (-(1 - ζ) * t)))) = 1 := by simp [adimIntensity_def]
    rw [hint]
    exact (((hasDerivAt_id' t).const_mul (-(1 - z))).exp).hasDerivWithinAt.congr_deriv
      (by dsimp only; ring)

/-- Negative witness for `IsContinuousSolution`: the constant function $c(z, t) = 1$ (which is
continuous and satisfies $c(z, 0) = 1$) fails `IsContinuousSolution` under positive degradation
rate $\xi = 1$ and positive surface irradiance $I(\lambda) = 1$. -/
theorem not_isContinuousSolution_const_one :
    ¬ IsContinuousSolution 1 1 (fun z ↦ 1 - z) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ _ ↦ 1) := fun h ↦ by
  have hd := h.hasDerivWithinAt (z := 0) (t := 0) ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩
  have hint : (∫ l in (0 : ℝ)..1, eilersPeeters (adimIntensity 1 (fun _ ↦ 1) (fun _ ↦ 0)
      (fun _ ↦ 0) l 0 (∫ _ in (0 : ℝ)..0, (1 : ℝ)))) = 1 := by simp [adimIntensity_def]
  rw [hint] at hd
  have heq := (uniqueDiffOn_Icc (zero_lt_one' ℝ) 0 ⟨le_rfl, zero_le_one⟩).eq_deriv
    (Icc (0 : ℝ) 1) hd (hasDerivWithinAt_const 0 (Icc (0 : ℝ) 1) (1 : ℝ))
  norm_num at heq

private lemma isDimSolution_unit_iff (c : ℝ → ℝ → ℝ) :
    IsDimSolution 1 1 0 1 1 0 1 1 1 1 (fun z ↦ 1 - z) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) c ↔
      IsContinuousSolution 1 1 (fun z ↦ 1 - z) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) c := by
  rw [isDimSolution_iff_isContinuousSolution_adimConc (w_ref := 1) (ε_c_ref := 1) (ε_g_ref := 1)
    zero_lt_one zero_lt_one one_ne_zero one_ne_zero one_ne_zero one_ne_zero]
  rw [show adimXi 0 1 1 1 1 0 1 1 = 1 by norm_num [adimXi_def],
    show adimMu 1 1 1 = 1 by norm_num [adimMu_def],
    show adimWater 1 1 (fun z ↦ 1 - z) = fun z ↦ 1 - z by ext; simp [adimWater_def],
    show adimIrradiance 0 1 1 (fun _ ↦ 1) = fun _ ↦ 1 by ext; simp [adimIrradiance_def],
    show adimAbsorpG 0 1 1 (fun _ ↦ 0) = fun _ ↦ 0 by ext; simp [adimAbsorpG_def],
    show adimAbsorpC 0 1 1 (fun _ ↦ 0) = fun _ ↦ 0 by ext; simp [adimAbsorpC_def],
    show adimAbsorpDiff (adimNu 1 1) (fun _ ↦ 0) (fun _ ↦ 0) = fun _ ↦ 0 by
      ext; simp [adimAbsorpDiff_def],
    show adimConc 1 1 1 c = c by ext; simp [adimConc_def]]

/-- Closed-form positive witness for `IsDimSolution` with strictly positive physical scales. -/
theorem isDimSolution_exp_witness :
    IsDimSolution 1 1 0 1 1 0 1 1 1 1 (fun z ↦ 1 - z) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun z t ↦ Real.exp (-(1 - z) * t)) :=
  (isDimSolution_unit_iff _).mpr isContinuousSolution_exp_witness

/-- Negative witness for `IsDimSolution`: the constant initial-value profile $c(z, t) = 1$ fails
`IsDimSolution` under positive physical illumination and kinetic parameters. -/
theorem not_isDimSolution_const_one :
    ¬ IsDimSolution 1 1 0 1 1 0 1 1 1 1 (fun z ↦ 1 - z) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ _ ↦ 1) :=
  mt (isDimSolution_unit_iff _).mp not_isContinuousSolution_const_one

end

end Papers.arxiv_2411_06997
