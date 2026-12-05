module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Stefanescu, "The atmospheric Ekman
   spiral for piecewise-uniform eddy viscosity", arXiv:2409.04052,
   https://arxiv.org/abs/2409.04052v1, DOI: https://doi.org/10.1088/1402-4896/ad6d1b. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2409_04052.OneJumpSolution
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Ekman Deflection Angle, Surface Limit, and Extremal Asymptotics

This module formalizes the altitude-dependent wind deflection angle, the surface deflection angle
via L'Hôpital's rule, concrete non-$45^\circ$ atmospheric regimes, extremal single- and
iterated-parameter limits, full achievability of the open range $(0, \pi / 2)$ at the surface, and
high-altitude spiral behavior for one-jump piecewise-uniform eddy viscosity in Eduard Stefanescu,
*The atmospheric Ekman spiral for piecewise-uniform eddy viscosity* (`arXiv:2409.04052v1`).

## Main declarations

* `EkmanSpiral.ekmanDeflectionTan`, `EkmanSpiral.ekmanDeflectionAngle`,
  `EkmanSpiral.tan_ekmanDeflectionAngle`: tangent $\tan(\gamma(z)) =
  \frac{\Im(\psi(z)/\psi_g)}{\Re(\psi(z)/\psi_g)}$ and principal-branch deflection angle
  $\gamma(z) = \arctan(\tan(\gamma(z)))$ between the wind at altitude $z$ and the geostrophic wind.
* `EkmanSpiral.tendsto_ekmanDeflectionTan_nhdsNE_zero`,
  `EkmanSpiral.tendsto_deriv_div_im_div_re_zero`, `EkmanSpiral.ekmanDeflectionTan_lhopital_zero`:
  surface derivative-ratio limit $\lim_{z \to 0} \frac{\Im(\psi(z)/\psi_g)}{\Re(\psi(z)/\psi_g)}
  = \frac{\Im(\psi'(0)/\psi_g)}{\Re(\psi'(0)/\psi_g)}$ when $\psi(0) = 0$ and
  $\Re(\psi'(0)/\psi_g) \ne 0$.
* `EkmanSpiral.surfaceAlpha`, `EkmanSpiral.surfaceBeta`, `EkmanSpiral.surfaceDeflectionNum`,
  `EkmanSpiral.surfaceDeflectionDen`, `EkmanSpiral.surfaceDeflectionTan`,
  `EkmanSpiral.surfaceDeflectionAngle`: closed-form surface parameters $\alpha = (1+l)e^h$,
  $\beta = (1-l)e^{-h}$, numerator, denominator, surface tangent $\tan(\gamma_0)$, and surface
  deflection angle $\gamma_0$.
* `EkmanSpiral.surfaceDeflectionTan_eq_alpha_beta`, `EkmanSpiral.surfaceDeflectionNum_eq_sinh_sin`,
  `EkmanSpiral.surfaceDeflectionDen_eq_sinh_sin`, `EkmanSpiral.sinh_sub_sin_pos`,
  `EkmanSpiral.sinh_add_sin_pos`, `EkmanSpiral.surfaceDeflectionDen_pos`,
  `EkmanSpiral.surfaceDeflectionNum_pos`, `EkmanSpiral.surfaceDeflectionTan_pos`: algebraic
  equivalence of the $(\alpha, \beta)$ and expanded formulas, hyperbolic-trigonometric
  decompositions, and strict positivity for all $h > 0$, $l > 0$.
* `EkmanSpiral.deriv_oneJumpPsi_zero_im_div_re_eq_surfaceDeflectionTan`,
  `EkmanSpiral.tendsto_ekmanDeflectionTan_oneJumpPsi_zero`,
  `EkmanSpiral.tendsto_ekmanDeflectionAngle_oneJumpPsi_zero`: exact bridge connecting the surface
  limit of `oneJumpPsi h l ψ_g` to `surfaceDeflectionTan h l` and `surfaceDeflectionAngle h l`.
* `EkmanSpiral.surfaceDeflectionTan_one`, `EkmanSpiral.surfaceDeflectionAngle_one`,
  `EkmanSpiral.surfaceDeflectionTan_sub_one`,
  `EkmanSpiral.surfaceDeflectionAngle_gt_pi_div_four_iff`,
  `EkmanSpiral.surfaceDeflectionAngle_lt_pi_div_four_iff`,
  `EkmanSpiral.surfaceDeflectionAngle_eq_pi_div_four_iff`: constant-viscosity reduction to $\pi / 4$
  at $l = 1$, exact deviation formula, sharp sign trichotomy around $\pi / 4$, and concrete
  atmospheric benchmarks at $l \in \{0.08, 5\}$ and $h \in \{0.35, 1.1\}$.
* `EkmanSpiral.tendsto_surfaceDeflectionAngle_nhds_zero`,
  `EkmanSpiral.tendsto_surfaceDeflectionAngle_atTop_h`, `EkmanSpiral.smallViscosityLimitTan`,
  `EkmanSpiral.largeViscosityLimitTan`, `EkmanSpiral.tendsto_smallViscosityLimitAngle_zero`,
  `EkmanSpiral.tendsto_largeViscosityLimitAngle_zero`, `EkmanSpiral.surfaceDeflectionAngle_mem_Ioo`,
  `EkmanSpiral.exists_surfaceDeflectionAngle_eq`: single-variable and iterated asymptotic limits,
  confinement of $\gamma_0$ to $(0, \pi / 2)$, and intermediate-value achievability of every angle
  in $(0, \pi / 2)$ with $h > 0$, $l > 0$, $l \ne 1$.
* `EkmanSpiral.tendsto_ekmanDeflectionAngle_oneJumpPsi_atTop`,
  `EkmanSpiral.exists_gt_jump_ekmanDeflectionAngle_notMem_Ioo`,
  `EkmanSpiral.exists_gt_one_ekmanDeflectionAngle_notMem_Ioo`: high-altitude decay $\gamma(z) \to 0$
  as $z \to \infty$ together with positive-altitude sign oscillation of the Ekman spiral above the
  interface height.

## Source correspondence

* `arXiv:2409.04052v1`, Section 4 and Section 4.1, `\label{312}`
  (lines 652–668): `EkmanSpiral.ekmanDeflectionTan`, `EkmanSpiral.ekmanDeflectionAngle`,
  `EkmanSpiral.tendsto_ekmanDeflectionTan_nhdsNE_zero`,
  `EkmanSpiral.tendsto_deriv_div_im_div_re_zero`, `EkmanSpiral.ekmanDeflectionTan_lhopital_zero`,
  `EkmanSpiral.surfaceAlpha`, `EkmanSpiral.surfaceBeta`, `EkmanSpiral.surfaceDeflectionTan`,
  `EkmanSpiral.surfaceDeflectionAngle`, `EkmanSpiral.surfaceDeflectionTan_eq_alpha_beta`,
  `EkmanSpiral.deriv_oneJumpPsi_zero_im_div_re_eq_surfaceDeflectionTan`,
  `EkmanSpiral.tendsto_ekmanDeflectionTan_oneJumpPsi_zero`,
  `EkmanSpiral.tendsto_ekmanDeflectionAngle_oneJumpPsi_zero`.
* `arXiv:2409.04052v1`, Section 5.1 (lines 703–706):
  `EkmanSpiral.surfaceDeflectionTan_one`, `EkmanSpiral.surfaceDeflectionAngle_one`,
  `EkmanSpiral.surfaceDeflectionTan_sub_one`,
  `EkmanSpiral.surfaceDeflectionAngle_gt_pi_div_four_iff`,
  `EkmanSpiral.surfaceDeflectionAngle_lt_pi_div_four_iff`,
  `EkmanSpiral.surfaceDeflectionAngle_eq_pi_div_four_iff`,
  `EkmanSpiral.surfaceDeflectionAngle_gt_pi_div_four_low_visc_high_jump`,
  `EkmanSpiral.surfaceDeflectionAngle_gt_pi_div_four_low_visc_low_jump`,
  `EkmanSpiral.surfaceDeflectionAngle_lt_pi_div_four_high_visc_low_jump`,
  `EkmanSpiral.surfaceDeflectionAngle_lt_pi_div_four_high_visc_high_jump`.
* `arXiv:2409.04052v1`, Abstract (line 215) and Section 5.2 (`\label{anaprop}`,
  lines 753–784): `EkmanSpiral.tendsto_surfaceDeflectionTan_nhds_zero`,
  `EkmanSpiral.tendsto_surfaceDeflectionAngle_nhds_zero`,
  `EkmanSpiral.tendsto_surfaceDeflectionTan_atTop_h`,
  `EkmanSpiral.tendsto_surfaceDeflectionAngle_atTop_h`, `EkmanSpiral.smallViscosityLimitTan`,
  `EkmanSpiral.tendsto_surfaceDeflectionTan_l_zero`,
  `EkmanSpiral.tendsto_smallViscosityLimitTan_zero`,
  `EkmanSpiral.tendsto_smallViscosityLimitAngle_zero`,
  `EkmanSpiral.tendsto_smallViscosityLimitTan_atTop`,
  `EkmanSpiral.tendsto_smallViscosityLimitAngle_atTop`, `EkmanSpiral.largeViscosityLimitTan`,
  `EkmanSpiral.tendsto_surfaceDeflectionTan_l_atTop`,
  `EkmanSpiral.tendsto_largeViscosityLimitTan_zero`,
  `EkmanSpiral.tendsto_largeViscosityLimitAngle_zero`,
  `EkmanSpiral.tendsto_largeViscosityLimitTan_atTop`,
  `EkmanSpiral.tendsto_largeViscosityLimitAngle_atTop`,
  `EkmanSpiral.surfaceDeflectionAngle_mem_Ioo`, `EkmanSpiral.exists_surfaceDeflectionAngle_eq`,
  `EkmanSpiral.tendsto_ekmanDeflectionTan_oneJumpPsi_atTop`,
  `EkmanSpiral.tendsto_ekmanDeflectionAngle_oneJumpPsi_atTop`.

## Formalization Notes

* In `arXiv:2409.04052v1`, Section 4.1, line 664 writes $\psi'(z) = (1+i)(A+B)$ for $0 \le z < h$.
  On the lower layer, $\psi'(z) = (1+i)(A e^{(1+i)z} - B e^{-(1+i)z})$, so at $z = 0$ one has
  $\psi'(0) = (1+i)(A - B)$ (`EkmanSpiral.deriv_oneJumpPsi_zero`), whereas $(1+i)(A+B) =
  -(1+i)\psi_g$ differs from $\psi'(0)$ whenever $B \ne 0$, for instance at $(h, l, \psi_g) =
  (1, 2, 1)$ (`EkmanSpiral.deriv_oneJumpPsi_zero_ne_one_add_I_mul_add`).
* In `arXiv:2409.04052v1`, Section 4.1, line 668 writes $\alpha := (1+i)e^h$ and
  $\beta := (1-i)e^{-h}$, with imaginary unit $i$ printed in place of the real viscosity parameter
  $l$ (as expanded explicitly in `\label{defl}` on line 757). Evaluating the display literally with
  $\alpha_c = (1+i)e^h$ and $\beta_c = (1-i)e^{-h}$ at $(h, l) = (\pi / 8, 2)$ yields a complex
  ratio with strictly negative imaginary part
  (`EkmanSpiral.literal_complex_alpha_beta_ratio_im_ne_zero`,
  `EkmanSpiral.literal_complex_alpha_beta_ratio_ne_surfaceDeflectionTan`).
* In `arXiv:2409.04052v1`, Section 5.2, line 781 writes $\lim_{l \to 0} \tan(\gamma_0) =
  \frac{\sinh(2h)-\sin(2h)}{\sinh(2h)+\sin(2h)}$ inside the $l \to \infty$ derivation (lines
  779–782); the subscript $l \to 0$ is a typographical misprint for $l \to \infty$
  (`EkmanSpiral.tendsto_surfaceDeflectionTan_l_atTop`, contrasted with
  `EkmanSpiral.smallViscosityLimitTan_ne_largeViscosityLimitTan_pi_div_eight`).
* In `arXiv:2409.04052v1`, Section 5.2, line 784 writes "In every case $\gamma(z) \in (0, \pi / 2)$
  which means by Equation `\eqref{311}`, that $\psi_g$ is to the right of $\psi_0$." While the
  surface deflection angle $\gamma_0 = \lim_{z \to 0^+} \gamma(z)$ lies in $(0, \pi / 2)$ for all
  $h > 0$, $l > 0$ (`EkmanSpiral.surfaceDeflectionAngle_mem_Ioo`), for every $h > 0$, $l > 0$, and
  $\psi_g \ne 0$ the altitude-dependent profile $\gamma(z)$ takes strictly negative values at
  heights $z > h$ as the Ekman spiral winds around $\psi_g$
  (`EkmanSpiral.exists_gt_jump_ekmanDeflectionAngle_notMem_Ioo`,
  `EkmanSpiral.exists_gt_one_ekmanDeflectionAngle_notMem_Ioo`).
-/

public section

namespace EkmanSpiral

/-! ### Altitude-dependent deflection angle and surface derivative-ratio limit -/

/-- Tangent $\tan(\gamma(z)) = \frac{\Im(\psi(z) / \psi_g)}{\Re(\psi(z) / \psi_g)}$ of the angle
between the horizontal wind velocity $\psi(z)$ at altitude $z$ and the geostrophic wind $\psi_g$. -/
noncomputable def ekmanDeflectionTan (ψ_g : ℂ) (ψ : ℝ → ℂ) (z : ℝ) : ℝ :=
  (ψ z / ψ_g).im / (ψ z / ψ_g).re

/-- Definitional unfolding of `ekmanDeflectionTan`. -/
theorem ekmanDeflectionTan_def (ψ_g : ℂ) (ψ : ℝ → ℂ) :
    ekmanDeflectionTan ψ_g ψ = fun z ↦ (ψ z / ψ_g).im / (ψ z / ψ_g).re := by rfl

/-- Pointwise evaluation of `ekmanDeflectionTan`. -/
@[grind =]
theorem ekmanDeflectionTan_apply (ψ_g : ℂ) (ψ : ℝ → ℂ) (z : ℝ) :
    ekmanDeflectionTan ψ_g ψ z = (ψ z / ψ_g).im / (ψ z / ψ_g).re := by rfl

/-- Principal-branch deflection angle $\gamma(z) = \arctan(\tan(\gamma(z))) \in (-\pi/2, \pi/2)$
between the horizontal wind velocity $\psi(z)$ at altitude $z$ and the geostrophic wind $\psi_g$. -/
noncomputable def ekmanDeflectionAngle (ψ_g : ℂ) (ψ : ℝ → ℂ) (z : ℝ) : ℝ :=
  Real.arctan (ekmanDeflectionTan ψ_g ψ z)

/-- Definitional unfolding of `ekmanDeflectionAngle`. -/
theorem ekmanDeflectionAngle_def (ψ_g : ℂ) (ψ : ℝ → ℂ) :
    ekmanDeflectionAngle ψ_g ψ = fun z ↦ Real.arctan (ekmanDeflectionTan ψ_g ψ z) := by rfl

/-- Pointwise evaluation of `ekmanDeflectionAngle`. -/
@[grind =]
theorem ekmanDeflectionAngle_apply (ψ_g : ℂ) (ψ : ℝ → ℂ) (z : ℝ) :
    ekmanDeflectionAngle ψ_g ψ z = Real.arctan (ekmanDeflectionTan ψ_g ψ z) := by rfl

/-- Tangent recovery identity $\tan(\gamma(z)) = \mathrm{ekmanDeflectionTan}(\psi_g, \psi, z)$. -/
@[simp, grind =]
theorem tan_ekmanDeflectionAngle (ψ_g : ℂ) (ψ : ℝ → ℂ) (z : ℝ) :
    Real.tan (ekmanDeflectionAngle ψ_g ψ z) = ekmanDeflectionTan ψ_g ψ z :=
  Real.tan_arctan _

/-- Surface derivative-ratio limit: if $\psi(0) = 0$, $\psi$ has derivative $\psi'$ at $0$, and
$\Re(\psi' / \psi_g) \ne 0$, then as $z \to 0$ ($z \ne 0$) the tangent `ekmanDeflectionTan ψ_g ψ z`
converges to $\frac{\Im(\psi' / \psi_g)}{\Re(\psi' / \psi_g)}$. -/
theorem tendsto_ekmanDeflectionTan_nhdsNE_zero {ψ_g ψ' : ℂ} {ψ : ℝ → ℂ}
    (h0 : ψ 0 = 0) (hdiff : HasDerivAt ψ ψ' 0) (hre : (ψ' / ψ_g).re ≠ 0) :
    Filter.Tendsto (ekmanDeflectionTan ψ_g ψ) (nhdsWithin 0 {0}ᶜ)
      (nhds ((ψ' / ψ_g).im / (ψ' / ψ_g).re)) := by
  have hslope : Filter.Tendsto (fun z ↦ slope ψ 0 z / ψ_g) (nhdsWithin 0 {0}ᶜ)
      (nhds (ψ' / ψ_g)) :=
    (hasDerivAt_iff_tendsto_slope.mp hdiff).div_const ψ_g
  have hlim : Filter.Tendsto
      (fun z ↦ (slope ψ 0 z / ψ_g).im / (slope ψ 0 z / ψ_g).re)
      (nhdsWithin 0 {0}ᶜ) (nhds ((ψ' / ψ_g).im / (ψ' / ψ_g).re)) :=
    ((Complex.continuous_im.tendsto _).comp hslope).div
      ((Complex.continuous_re.tendsto _).comp hslope) hre
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  have hψz : ψ z = z • slope ψ 0 z := by
    rw [slope_def_module, h0, sub_zero, sub_zero, smul_inv_smul₀ hz]
  have hdiv : ψ z / ψ_g = z • (slope ψ 0 z / ψ_g) := by
    rw [hψz, Complex.real_smul, Complex.real_smul, mul_div_assoc]
  rw [ekmanDeflectionTan_apply, hdiv, Complex.smul_im, Complex.smul_re, smul_eq_mul, smul_eq_mul,
    mul_div_mul_left _ _ hz]

/-- `DifferentiableAt` form of the surface derivative-ratio limit for `ekmanDeflectionTan`: if
$\psi(0) = 0$, $\psi$ is differentiable at $0$, and $\Re(\psi'(0) / \psi_g) \ne 0$, then
`ekmanDeflectionTan ψ_g ψ z` tends to $\frac{\Im(\psi'(0) / \psi_g)}{\Re(\psi'(0) / \psi_g)}$ as
$z \to 0$ ($z \ne 0$). -/
theorem tendsto_ekmanDeflectionTan_nhdsNE_zero_of_differentiableAt {ψ_g : ℂ} {ψ : ℝ → ℂ}
    (h0 : ψ 0 = 0) (hdiff : DifferentiableAt ℝ ψ 0) (hre : (deriv ψ 0 / ψ_g).re ≠ 0) :
    Filter.Tendsto (ekmanDeflectionTan ψ_g ψ) (nhdsWithin 0 {0}ᶜ)
      (nhds ((deriv ψ 0 / ψ_g).im / (deriv ψ 0 / ψ_g).re)) :=
  tendsto_ekmanDeflectionTan_nhdsNE_zero h0 hdiff.hasDerivAt hre

/-- Surface deflection angle limit under `HasDerivAt`: if $\psi(0) = 0$, `HasDerivAt ψ ψ' 0`, and
$\Re(\psi' / \psi_g) \ne 0$, then `ekmanDeflectionAngle ψ_g ψ z` converges to
$\arctan\left(\frac{\Im(\psi' / \psi_g)}{\Re(\psi' / \psi_g)}\right)$ as $z \to 0$ ($z \ne 0$). -/
theorem tendsto_ekmanDeflectionAngle_nhdsNE_zero {ψ_g ψ' : ℂ} {ψ : ℝ → ℂ}
    (h0 : ψ 0 = 0) (hdiff : HasDerivAt ψ ψ' 0) (hre : (ψ' / ψ_g).re ≠ 0) :
    Filter.Tendsto (ekmanDeflectionAngle ψ_g ψ) (nhdsWithin 0 {0}ᶜ)
      (nhds (Real.arctan ((ψ' / ψ_g).im / (ψ' / ψ_g).re))) :=
  ((Real.continuous_arctan.tendsto _).comp
    (tendsto_ekmanDeflectionTan_nhdsNE_zero h0 hdiff hre)).congr
    fun z ↦ (ekmanDeflectionAngle_apply ψ_g ψ z).symm

/-- Continuity of the differentiated ratio
$\frac{\Im((\psi / \psi_g)'(z))}{\Re((\psi / \psi_g)'(z))}$ at $z = 0$ whenever $\psi'$ is
continuous at $0$ and $\Re(\psi'(0) / \psi_g) \ne 0$. -/
theorem tendsto_deriv_div_im_div_re_zero {ψ_g : ℂ} {ψ : ℝ → ℂ}
    (hcont : ContinuousAt (deriv ψ) 0) (hre : (deriv ψ 0 / ψ_g).re ≠ 0) :
    Filter.Tendsto
      (fun z ↦ (deriv (fun w ↦ ψ w / ψ_g) z).im / (deriv (fun w ↦ ψ w / ψ_g) z).re)
      (nhds 0) (nhds ((deriv ψ 0 / ψ_g).im / (deriv ψ 0 / ψ_g).re)) := by
  have hd : Filter.Tendsto (fun z ↦ deriv ψ z / ψ_g) (nhds 0) (nhds (deriv ψ 0 / ψ_g)) :=
    hcont.tendsto.div_const ψ_g
  have hlim := ((Complex.continuous_im.tendsto _).comp hd).div
    ((Complex.continuous_re.tendsto _).comp hd) hre
  refine hlim.congr fun z ↦ ?_
  dsimp only [Pi.div_apply, Function.comp_apply]
  rw [deriv_div_const]

/-- Surface L'Hôpital identity: if $\psi(0) = 0$, $\psi$ is differentiable at $0$ with `deriv ψ`
continuous at $0$, and $\Re(\psi'(0) / \psi_g) \ne 0$, then both $\frac{\Im(\psi(z) / \psi_g)}
{\Re(\psi(z) / \psi_g)}$ and $\frac{\Im((\psi / \psi_g)'(z))}{\Re((\psi / \psi_g)'(z))}$ converge
along punctured neighborhoods of $0$ to the common value
$\frac{\Im(\psi'(0) / \psi_g)}{\Re(\psi'(0) / \psi_g)}$. -/
theorem ekmanDeflectionTan_lhopital_zero {ψ_g : ℂ} {ψ : ℝ → ℂ}
    (h0 : ψ 0 = 0) (hdiff : DifferentiableAt ℝ ψ 0)
    (hcont : ContinuousAt (deriv ψ) 0) (hre : (deriv ψ 0 / ψ_g).re ≠ 0) :
    Filter.Tendsto (ekmanDeflectionTan ψ_g ψ) (nhdsWithin 0 {0}ᶜ)
        (nhds ((deriv ψ 0 / ψ_g).im / (deriv ψ 0 / ψ_g).re)) ∧
      Filter.Tendsto
        (fun z ↦ (deriv (fun w ↦ ψ w / ψ_g) z).im / (deriv (fun w ↦ ψ w / ψ_g) z).re)
        (nhdsWithin 0 {0}ᶜ) (nhds ((deriv ψ 0 / ψ_g).im / (deriv ψ 0 / ψ_g).re)) :=
  ⟨tendsto_ekmanDeflectionTan_nhdsNE_zero_of_differentiableAt h0 hdiff hre,
    (tendsto_deriv_div_im_div_re_zero hcont hre).mono_left nhdsWithin_le_nhds⟩

/-! ### Closed-form surface deflection formula and positivity -/

/-- Auxiliary surface parameter $\alpha(h, l) = (1 + l) e^h$. -/
noncomputable def surfaceAlpha (h l : ℝ) : ℝ := (1 + l) * Real.exp h

/-- Definitional unfolding of `surfaceAlpha`. -/
theorem surfaceAlpha_def (h l : ℝ) : surfaceAlpha h l = (1 + l) * Real.exp h := by rfl

/-- Auxiliary surface parameter $\beta(h, l) = (1 - l) e^{-h}$. -/
noncomputable def surfaceBeta (h l : ℝ) : ℝ := (1 - l) * Real.exp (-h)

/-- Definitional unfolding of `surfaceBeta`. -/
theorem surfaceBeta_def (h l : ℝ) : surfaceBeta h l = (1 - l) * Real.exp (-h) := by rfl

/-- Closed-form numerator $(1 + l)^2 e^{2h} - (1 - l)^2 e^{-2h} + 2(1 - l^2)\sin(2h)$ of the
one-jump surface deflection tangent $\tan(\gamma_0)$. -/
noncomputable def surfaceDeflectionNum (h l : ℝ) : ℝ :=
  (1 + l) ^ 2 * Real.exp (2 * h) - (1 - l) ^ 2 * Real.exp (-2 * h) +
    2 * (1 - l ^ 2) * Real.sin (2 * h)

/-- Definitional unfolding of `surfaceDeflectionNum`. -/
theorem surfaceDeflectionNum_def (h l : ℝ) :
    surfaceDeflectionNum h l =
      (1 + l) ^ 2 * Real.exp (2 * h) - (1 - l) ^ 2 * Real.exp (-2 * h) +
        2 * (1 - l ^ 2) * Real.sin (2 * h) := by rfl

/-- Closed-form denominator $(1 + l)^2 e^{2h} - (1 - l)^2 e^{-2h} - 2(1 - l^2)\sin(2h)$ of the
one-jump surface deflection tangent $\tan(\gamma_0)$. -/
noncomputable def surfaceDeflectionDen (h l : ℝ) : ℝ :=
  (1 + l) ^ 2 * Real.exp (2 * h) - (1 - l) ^ 2 * Real.exp (-2 * h) -
    2 * (1 - l ^ 2) * Real.sin (2 * h)

/-- Definitional unfolding of `surfaceDeflectionDen`. -/
theorem surfaceDeflectionDen_def (h l : ℝ) :
    surfaceDeflectionDen h l =
      (1 + l) ^ 2 * Real.exp (2 * h) - (1 - l) ^ 2 * Real.exp (-2 * h) -
        2 * (1 - l ^ 2) * Real.sin (2 * h) := by rfl

/-- Closed-form tangent $\tan(\gamma_0)$ of the one-jump surface deflection angle as a function of
jump height $h$ and upper-layer viscosity parameter $l$. -/
noncomputable def surfaceDeflectionTan (h l : ℝ) : ℝ :=
  surfaceDeflectionNum h l / surfaceDeflectionDen h l

/-- Definitional unfolding of `surfaceDeflectionTan`. -/
theorem surfaceDeflectionTan_def (h l : ℝ) :
    surfaceDeflectionTan h l = surfaceDeflectionNum h l / surfaceDeflectionDen h l := by rfl

/-- Closed-form one-jump surface deflection angle $\gamma_0(h, l) = \arctan(\tan(\gamma_0))$. -/
noncomputable def surfaceDeflectionAngle (h l : ℝ) : ℝ :=
  Real.arctan (surfaceDeflectionTan h l)

/-- Definitional unfolding of `surfaceDeflectionAngle`. -/
theorem surfaceDeflectionAngle_def (h l : ℝ) :
    surfaceDeflectionAngle h l = Real.arctan (surfaceDeflectionTan h l) := by rfl

/-- Tangent recovery identity $\tan(\gamma_0(h, l)) = \mathrm{surfaceDeflectionTan}(h, l)$. -/
@[simp, grind =]
theorem tan_surfaceDeflectionAngle (h l : ℝ) :
    Real.tan (surfaceDeflectionAngle h l) = surfaceDeflectionTan h l :=
  Real.tan_arctan _

private lemma surfaceAlpha_sq_sub_surfaceBeta_sq (h l : ℝ) :
    surfaceAlpha h l ^ 2 - surfaceBeta h l ^ 2 =
      (1 + l) ^ 2 * Real.exp (2 * h) - (1 - l) ^ 2 * Real.exp (-2 * h) := by
  have hexp_pos : Real.exp h ^ 2 = Real.exp (2 * h) := by rw [sq, ← Real.exp_add, two_mul]
  have hexp_neg : Real.exp (-h) ^ 2 = Real.exp (-2 * h) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [surfaceAlpha_def, surfaceBeta_def, mul_pow, mul_pow, hexp_pos, hexp_neg]

private lemma surfaceAlpha_mul_surfaceBeta (h l : ℝ) :
    surfaceAlpha h l * surfaceBeta h l = 1 - l ^ 2 := by
  have hexp_mul : Real.exp h * Real.exp (-h) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [surfaceAlpha_def, surfaceBeta_def]
  linear_combination (1 - l ^ 2) * hexp_mul

/-- Representation of `surfaceDeflectionNum h l` in terms of $\alpha = (1 + l)e^h$ and
$\beta = (1 - l)e^{-h}$. -/
theorem surfaceDeflectionNum_eq_alpha_beta (h l : ℝ) :
    surfaceDeflectionNum h l =
      surfaceAlpha h l ^ 2 - surfaceBeta h l ^ 2 +
        2 * surfaceAlpha h l * surfaceBeta h l * Real.sin (2 * h) := by
  rw [surfaceDeflectionNum_def, ← surfaceAlpha_sq_sub_surfaceBeta_sq,
    ← surfaceAlpha_mul_surfaceBeta]
  ring

/-- Representation of `surfaceDeflectionDen h l` in terms of $\alpha = (1 + l)e^h$ and
$\beta = (1 - l)e^{-h}$. -/
theorem surfaceDeflectionDen_eq_alpha_beta (h l : ℝ) :
    surfaceDeflectionDen h l =
      surfaceAlpha h l ^ 2 - surfaceBeta h l ^ 2 -
        2 * surfaceAlpha h l * surfaceBeta h l * Real.sin (2 * h) := by
  rw [surfaceDeflectionDen_def, ← surfaceAlpha_sq_sub_surfaceBeta_sq,
    ← surfaceAlpha_mul_surfaceBeta]
  ring

/-- Equivalence between the expanded closed-form tangent `surfaceDeflectionTan h l` and the
$(\alpha, \beta)$-formula $\frac{\alpha^2 - \beta^2 + 2\alpha\beta\sin(2h)}{\alpha^2 - \beta^2 -
2\alpha\beta\sin(2h)}$ with $\alpha = (1 + l)e^h$ and $\beta = (1 - l)e^{-h}$. -/
theorem surfaceDeflectionTan_eq_alpha_beta (h l : ℝ) :
    surfaceDeflectionTan h l =
      (surfaceAlpha h l ^ 2 - surfaceBeta h l ^ 2 +
          2 * surfaceAlpha h l * surfaceBeta h l * Real.sin (2 * h)) /
        (surfaceAlpha h l ^ 2 - surfaceBeta h l ^ 2 -
          2 * surfaceAlpha h l * surfaceBeta h l * Real.sin (2 * h)) := by
  rw [surfaceDeflectionTan_def, surfaceDeflectionNum_eq_alpha_beta,
    surfaceDeflectionDen_eq_alpha_beta]

/-- Quadratic expansion of `surfaceDeflectionNum h l` in powers of $l$ with hyperbolic and
trigonometric coefficients. -/
theorem surfaceDeflectionNum_eq_sinh_sin (h l : ℝ) :
    surfaceDeflectionNum h l =
      2 * (Real.sinh (2 * h) + Real.sin (2 * h)) + 4 * l * Real.cosh (2 * h) +
        2 * l ^ 2 * (Real.sinh (2 * h) - Real.sin (2 * h)) := by
  rw [surfaceDeflectionNum_def, Real.sinh_eq, Real.cosh_eq, show -(2 * h) = -2 * h by ring]; ring

/-- Quadratic expansion of `surfaceDeflectionDen h l` in powers of $l$ with hyperbolic and
trigonometric coefficients. -/
theorem surfaceDeflectionDen_eq_sinh_sin (h l : ℝ) :
    surfaceDeflectionDen h l =
      2 * (Real.sinh (2 * h) - Real.sin (2 * h)) + 4 * l * Real.cosh (2 * h) +
        2 * l ^ 2 * (Real.sinh (2 * h) + Real.sin (2 * h)) := by
  rw [surfaceDeflectionDen_def, Real.sinh_eq, Real.cosh_eq, show -(2 * h) = -2 * h by ring]; ring

private lemma one_lt_cosh_of_pos {x : ℝ} (hx : 0 < x) : 1 < Real.cosh x := by
  have hexp_gt : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hexp_mul : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hdiff : Real.cosh x - 1 = (Real.exp x - 1) ^ 2 / (2 * Real.exp x) := by
    rw [Real.cosh_eq, eq_div_iff (by positivity)]
    linear_combination hexp_mul
  have hsub : 0 < Real.exp x - 1 := sub_pos.mpr hexp_gt
  have hpos : 0 < (Real.exp x - 1) ^ 2 / (2 * Real.exp x) := by positivity
  linarith

/-- For every $x > 0$, $\sinh x - \sin x > 0$. -/
theorem sinh_sub_sin_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x - Real.sin x := by
  let f : ℝ → ℝ := fun t ↦ Real.sinh t - Real.sin t
  have hmono : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (Real.continuous_sinh.sub Real.continuous_sin).continuousOn fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt f (Real.cosh t - Real.cos t) t :=
      (Real.hasDerivAt_sinh t).sub (Real.hasDerivAt_sin t)
    rw [hd.deriv]
    linarith [one_lt_cosh_of_pos ht, Real.cos_le_one t]
  simpa [f] using hmono (Set.mem_Ici.mpr le_rfl) hx.le hx

/-- For every $x > 0$, $\sinh x + \sin x > 0$. -/
theorem sinh_add_sin_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x + Real.sin x := by
  let f : ℝ → ℝ := fun t ↦ Real.sinh t + Real.sin t
  have hmono : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (Real.continuous_sinh.add Real.continuous_sin).continuousOn fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt f (Real.cosh t + Real.cos t) t :=
      (Real.hasDerivAt_sinh t).add (Real.hasDerivAt_sin t)
    rw [hd.deriv]
    linarith [one_lt_cosh_of_pos ht, Real.neg_one_le_cos t]
  simpa [f] using hmono (Set.mem_Ici.mpr le_rfl) hx.le hx

/-- Strict positivity of the surface deflection denominator `surfaceDeflectionDen h l` for all
$h > 0$ and $l > 0$. -/
theorem surfaceDeflectionDen_pos {h l : ℝ} (hh : 0 < h) (hl : 0 < l) :
    0 < surfaceDeflectionDen h l := by
  have hsub := sinh_sub_sin_pos (mul_pos zero_lt_two hh)
  have hadd := sinh_add_sin_pos (mul_pos zero_lt_two hh)
  have hcosh := Real.cosh_pos (2 * h)
  rw [surfaceDeflectionDen_eq_sinh_sin]
  positivity

/-- Strict positivity of the surface deflection numerator `surfaceDeflectionNum h l` for all
$h > 0$ and $l > 0$. -/
theorem surfaceDeflectionNum_pos {h l : ℝ} (hh : 0 < h) (hl : 0 < l) :
    0 < surfaceDeflectionNum h l := by
  have hsub := sinh_sub_sin_pos (mul_pos zero_lt_two hh)
  have hadd := sinh_add_sin_pos (mul_pos zero_lt_two hh)
  have hcosh := Real.cosh_pos (2 * h)
  rw [surfaceDeflectionNum_eq_sinh_sin]
  positivity

/-- Strict positivity of the surface deflection tangent `surfaceDeflectionTan h l` for all
$h > 0$ and $l > 0$. -/
theorem surfaceDeflectionTan_pos {h l : ℝ} (hh : 0 < h) (hl : 0 < l) :
    0 < surfaceDeflectionTan h l :=
  div_pos (surfaceDeflectionNum_pos hh hl) (surfaceDeflectionDen_pos hh hl)

/-! ### Exact bridge from `oneJumpPsi` to `surfaceDeflectionTan` and `surfaceDeflectionAngle` -/

private lemma cexp_two_add_two_I_re_im (h : ℝ) :
    (Complex.exp ((2 + 2 * Complex.I) * (h : ℂ))).re = Real.exp (2 * h) * Real.cos (2 * h) ∧
      (Complex.exp ((2 + 2 * Complex.I) * (h : ℂ))).im = Real.exp (2 * h) * Real.sin (2 * h) := by
  rw [Complex.exp_re, Complex.exp_im]
  simp

private lemma oneJump_surface_numer_parts (h l : ℝ) :
    let w : ℂ := (1 + Complex.I) *
      (((l : ℂ) - 1) + Complex.exp ((2 + 2 * Complex.I) * (h : ℂ)) * ((l : ℂ) + 1))
    w.re = (l - 1) + Real.exp (2 * h) * (l + 1) * Real.cos (2 * h) -
        Real.exp (2 * h) * (l + 1) * Real.sin (2 * h) ∧
      w.im = (l - 1) + Real.exp (2 * h) * (l + 1) * Real.cos (2 * h) +
        Real.exp (2 * h) * (l + 1) * Real.sin (2 * h) ∧
      (oneJumpDenom h l).re = (1 - l) + Real.exp (2 * h) * (l + 1) * Real.cos (2 * h) ∧
      (oneJumpDenom h l).im = Real.exp (2 * h) * (l + 1) * Real.sin (2 * h) := by
  obtain ⟨hre, him⟩ := cexp_two_add_two_I_re_im h
  intro w
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [w]; simp [hre, him]; ring
  · dsimp [w]; simp [hre, him]; ring
  · rw [oneJumpDenom_def]; simp [hre, him]; ring
  · rw [oneJumpDenom_def]; simp [hre, him]; ring

/-- Explicit real part of the normalized surface shear derivative
`deriv (oneJumpPsi h l ψ_g) 0 / ψ_g` for $h > 0$, $l > 0$, and $\psi_g \ne 0$. -/
theorem deriv_oneJumpPsi_zero_div_re {h l : ℝ} {ψ_g : ℂ}
    (hh : 0 < h) (hl : 0 < l) (hψ_g : ψ_g ≠ 0) :
    (deriv (oneJumpPsi h l ψ_g) 0 / ψ_g).re =
      Real.exp (2 * h) * surfaceDeflectionDen h l / Complex.normSq (oneJumpDenom h l) := by
  let w : ℂ := (1 + Complex.I) *
    (((l : ℂ) - 1) + Complex.exp ((2 + 2 * Complex.I) * (h : ℂ)) * ((l : ℂ) + 1))
  have hquot : deriv (oneJumpPsi h l ψ_g) 0 / ψ_g = w / oneJumpDenom h l := by
    rw [deriv_oneJumpPsi_zero hh ψ_g, oneJumpA_sub_oneJumpB hh hl ψ_g]
    dsimp [w]; field_simp
  obtain ⟨hw_re, hw_im, hd_re, hd_im⟩ := oneJump_surface_numer_parts h l
  have hexp_inv : Real.exp (2 * h) * Real.exp (-2 * h) = 1 := by
    rw [← Real.exp_add, show 2 * h + -2 * h = 0 by ring, Real.exp_zero]
  rw [hquot, Complex.div_re, ← add_div]
  congr 1
  change w.re * (oneJumpDenom h l).re + w.im * (oneJumpDenom h l).im = _
  rw [hw_re, hw_im, hd_re, hd_im, surfaceDeflectionDen_def]
  linear_combination
    (l + 1) ^ 2 * Real.exp (2 * h) ^ 2 * Real.sin_sq_add_cos_sq (2 * h) +
      (1 - l) ^ 2 * hexp_inv

/-- Explicit imaginary part of the normalized surface shear derivative
`deriv (oneJumpPsi h l ψ_g) 0 / ψ_g` for $h > 0$, $l > 0$, and $\psi_g \ne 0$. -/
theorem deriv_oneJumpPsi_zero_div_im {h l : ℝ} {ψ_g : ℂ}
    (hh : 0 < h) (hl : 0 < l) (hψ_g : ψ_g ≠ 0) :
    (deriv (oneJumpPsi h l ψ_g) 0 / ψ_g).im =
      Real.exp (2 * h) * surfaceDeflectionNum h l / Complex.normSq (oneJumpDenom h l) := by
  let w : ℂ := (1 + Complex.I) *
    (((l : ℂ) - 1) + Complex.exp ((2 + 2 * Complex.I) * (h : ℂ)) * ((l : ℂ) + 1))
  have hquot : deriv (oneJumpPsi h l ψ_g) 0 / ψ_g = w / oneJumpDenom h l := by
    rw [deriv_oneJumpPsi_zero hh ψ_g, oneJumpA_sub_oneJumpB hh hl ψ_g]
    dsimp [w]; field_simp
  obtain ⟨hw_re, hw_im, hd_re, hd_im⟩ := oneJump_surface_numer_parts h l
  have hexp_inv : Real.exp (2 * h) * Real.exp (-2 * h) = 1 := by
    rw [← Real.exp_add, show 2 * h + -2 * h = 0 by ring, Real.exp_zero]
  rw [hquot, Complex.div_im, ← sub_div]
  congr 1
  change w.im * (oneJumpDenom h l).re - w.re * (oneJumpDenom h l).im = _
  rw [hw_re, hw_im, hd_re, hd_im, surfaceDeflectionNum_def]
  linear_combination
    (l + 1) ^ 2 * Real.exp (2 * h) ^ 2 * Real.sin_sq_add_cos_sq (2 * h) +
      (1 - l) ^ 2 * hexp_inv

/-- Strict positivity of $\Re(\psi'(0) / \psi_g)$ for `oneJumpPsi h l ψ_g` whenever $h > 0$,
$l > 0$, and $\psi_g \ne 0$. -/
theorem deriv_oneJumpPsi_zero_div_re_pos {h l : ℝ} {ψ_g : ℂ}
    (hh : 0 < h) (hl : 0 < l) (hψ_g : ψ_g ≠ 0) :
    0 < (deriv (oneJumpPsi h l ψ_g) 0 / ψ_g).re := by
  rw [deriv_oneJumpPsi_zero_div_re hh hl hψ_g]
  have hden_pos := surfaceDeflectionDen_pos hh hl
  have hnorm_pos := Complex.normSq_pos.mpr (oneJumpDenom_ne_zero hh hl)
  positivity

/-- Strict positivity of $\Im(\psi'(0) / \psi_g)$ for `oneJumpPsi h l ψ_g` whenever $h > 0$,
$l > 0$, and $\psi_g \ne 0$. -/
theorem deriv_oneJumpPsi_zero_div_im_pos {h l : ℝ} {ψ_g : ℂ}
    (hh : 0 < h) (hl : 0 < l) (hψ_g : ψ_g ≠ 0) :
    0 < (deriv (oneJumpPsi h l ψ_g) 0 / ψ_g).im := by
  rw [deriv_oneJumpPsi_zero_div_im hh hl hψ_g]
  have hnum_pos := surfaceDeflectionNum_pos hh hl
  have hnorm_pos := Complex.normSq_pos.mpr (oneJumpDenom_ne_zero hh hl)
  positivity

/-- Exact identity $\frac{\Im(\psi'(0) / \psi_g)}{\Re(\psi'(0) / \psi_g)} =
\mathrm{surfaceDeflectionTan}(h, l)$ for `oneJumpPsi h l ψ_g` when $h > 0$, $l > 0$, and
$\psi_g \ne 0$. -/
theorem deriv_oneJumpPsi_zero_im_div_re_eq_surfaceDeflectionTan {h l : ℝ} {ψ_g : ℂ}
    (hh : 0 < h) (hl : 0 < l) (hψ_g : ψ_g ≠ 0) :
    (deriv (oneJumpPsi h l ψ_g) 0 / ψ_g).im / (deriv (oneJumpPsi h l ψ_g) 0 / ψ_g).re =
      surfaceDeflectionTan h l := by
  have hexp_ne : Real.exp (2 * h) ≠ 0 := Real.exp_ne_zero (2 * h)
  have hden_ne : surfaceDeflectionDen h l ≠ 0 := (surfaceDeflectionDen_pos hh hl).ne'
  have hnorm_ne : Complex.normSq (oneJumpDenom h l) ≠ 0 :=
    (Complex.normSq_pos.mpr (oneJumpDenom_ne_zero hh hl)).ne'
  rw [deriv_oneJumpPsi_zero_div_im hh hl hψ_g, deriv_oneJumpPsi_zero_div_re hh hl hψ_g,
    surfaceDeflectionTan_def]
  field_simp

/-- Punctured surface limit of `ekmanDeflectionTan` for `oneJumpPsi h l ψ_g` ($h > 0$, $l > 0$,
$\psi_g \ne 0$). -/
theorem tendsto_ekmanDeflectionTan_oneJumpPsi_nhdsNE_zero {h l : ℝ} {ψ_g : ℂ}
    (hh : 0 < h) (hl : 0 < l) (hψ_g : ψ_g ≠ 0) :
    Filter.Tendsto (ekmanDeflectionTan ψ_g (oneJumpPsi h l ψ_g))
      (nhdsWithin 0 {0}ᶜ) (nhds (surfaceDeflectionTan h l)) := by
  rw [← deriv_oneJumpPsi_zero_im_div_re_eq_surfaceDeflectionTan hh hl hψ_g]
  exact tendsto_ekmanDeflectionTan_nhdsNE_zero_of_differentiableAt
    (oneJumpPsi_zero hh hl ψ_g) (hasDerivAt_oneJumpPsi_zero hh ψ_g).differentiableAt
    (deriv_oneJumpPsi_zero_div_re_pos hh hl hψ_g).ne'

/-- Physical positive-altitude surface limit $\lim_{z \to 0^+} \tan(\gamma(z)) =
\mathrm{surfaceDeflectionTan}(h, l)$ for `oneJumpPsi h l ψ_g` ($h > 0$, $l > 0$, $\psi_g \ne 0$). -/
theorem tendsto_ekmanDeflectionTan_oneJumpPsi_zero {h l : ℝ} {ψ_g : ℂ}
    (hh : 0 < h) (hl : 0 < l) (hψ_g : ψ_g ≠ 0) :
    Filter.Tendsto (ekmanDeflectionTan ψ_g (oneJumpPsi h l ψ_g))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (surfaceDeflectionTan h l)) :=
  (tendsto_ekmanDeflectionTan_oneJumpPsi_nhdsNE_zero hh hl hψ_g).mono_left
    (nhdsWithin_mono 0 fun _ (hz : 0 < _) ↦ hz.ne')

/-- Punctured surface limit of `ekmanDeflectionAngle` for `oneJumpPsi h l ψ_g` ($h > 0$, $l > 0$,
$\psi_g \ne 0$). -/
theorem tendsto_ekmanDeflectionAngle_oneJumpPsi_nhdsNE_zero {h l : ℝ} {ψ_g : ℂ}
    (hh : 0 < h) (hl : 0 < l) (hψ_g : ψ_g ≠ 0) :
    Filter.Tendsto (ekmanDeflectionAngle ψ_g (oneJumpPsi h l ψ_g))
      (nhdsWithin 0 {0}ᶜ) (nhds (surfaceDeflectionAngle h l)) := by
  rw [surfaceDeflectionAngle_def]
  exact ((Real.continuous_arctan.tendsto _).comp
    (tendsto_ekmanDeflectionTan_oneJumpPsi_nhdsNE_zero hh hl hψ_g)).congr
    fun z ↦ (ekmanDeflectionAngle_apply ψ_g (oneJumpPsi h l ψ_g) z).symm

/-- Physical positive-altitude surface limit $\lim_{z \to 0^+} \gamma(z) =
\mathrm{surfaceDeflectionAngle}(h, l)$ for `oneJumpPsi h l ψ_g` ($h > 0$, $l > 0$,
$\psi_g \ne 0$). -/
theorem tendsto_ekmanDeflectionAngle_oneJumpPsi_zero {h l : ℝ} {ψ_g : ℂ}
    (hh : 0 < h) (hl : 0 < l) (hψ_g : ψ_g ≠ 0) :
    Filter.Tendsto (ekmanDeflectionAngle ψ_g (oneJumpPsi h l ψ_g))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (surfaceDeflectionAngle h l)) :=
  (tendsto_ekmanDeflectionAngle_oneJumpPsi_nhdsNE_zero hh hl hψ_g).mono_left
    (nhdsWithin_mono 0 fun _ (hz : 0 < _) ↦ hz.ne')

/-! ### Discrepancy witnesses for surface-derivative and complex-parameter misprints -/

/-- At genuine one-jump parameters $(h, l, \psi_g) = (1, 2, 1)$ ($h > 0$, $l > 0$, $l \ne 1$,
$\psi_g \ne 0$), the surface derivative `deriv (oneJumpPsi 1 2 1) 0` does not equal
$(1 + i)(A + B)$. -/
theorem deriv_oneJumpPsi_zero_ne_one_add_I_mul_add :
    deriv (oneJumpPsi 1 2 1) 0 ≠ (1 + Complex.I) * (oneJumpA 1 2 1 + oneJumpB 1 2 1) := by
  rw [deriv_oneJumpPsi_zero zero_lt_one 1]
  intro hEq
  have h1I_ne : (1 : ℂ) + Complex.I ≠ 0 := fun h0 ↦ by
    have hre := congr_arg Complex.re h0; norm_num at hre
  have hsub_eq_add : oneJumpA 1 2 1 - oneJumpB 1 2 1 = oneJumpA 1 2 1 + oneJumpB 1 2 1 :=
    mul_left_cancel₀ h1I_ne hEq
  have h2B : (2 : ℂ) * oneJumpB 1 2 1 = 0 := by linear_combination -hsub_eq_add
  have hB0 : oneJumpB 1 2 1 = 0 := (mul_eq_zero.mp h2B).resolve_left two_ne_zero
  have hB_ne : oneJumpB 1 2 1 ≠ 0 := by
    rw [oneJumpB_def]
    refine div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero one_ne_zero
      (Complex.exp_ne_zero _)) ?_)) (oneJumpDenom_ne_zero zero_lt_one zero_lt_two)
    norm_num
  exact hB_ne hB0

/-- Evaluating $\frac{\alpha_c^2 - \beta_c^2 + 2\alpha_c\beta_c\sin(2h)}{\alpha_c^2 - \beta_c^2 -
2\alpha_c\beta_c\sin(2h)}$ with the literal complex expressions $\alpha_c = (1 + i)e^h$ and
$\beta_c = (1 - i)e^{-h}$ at $h = \pi / 8 > 0$ produces a complex number with strictly nonzero
imaginary part. -/
theorem literal_complex_alpha_beta_ratio_im_ne_zero :
    let α_c : ℂ := (1 + Complex.I) * Complex.exp ((Real.pi / 8 : ℝ) : ℂ)
    let β_c : ℂ := (1 - Complex.I) * Complex.exp (-((Real.pi / 8 : ℝ) : ℂ))
    ((α_c ^ 2 - β_c ^ 2 + 2 * α_c * β_c * Complex.sin (2 * ((Real.pi / 8 : ℝ) : ℂ))) /
      (α_c ^ 2 - β_c ^ 2 - 2 * α_c * β_c * Complex.sin (2 * ((Real.pi / 8 : ℝ) : ℂ)))).im ≠ 0 := by
  intro α_c β_c
  let X : ℝ := 2 * Real.sqrt 2
  let Y : ℝ := 4 * Real.cosh (Real.pi / 4)
  have hα_sq : α_c ^ 2 = (2 * Real.exp (Real.pi / 4) : ℂ) * Complex.I := by
    dsimp [α_c]
    rw [mul_pow, sq (Complex.exp _), ← Complex.exp_add, ← Complex.ofReal_add,
      ← Complex.ofReal_exp, show Real.pi / 8 + Real.pi / 8 = Real.pi / 4 by ring]
    linear_combination (Real.exp (Real.pi / 4) : ℂ) * Complex.I_sq
  have hβ_sq : β_c ^ 2 = -(2 * Real.exp (-(Real.pi / 4)) : ℂ) * Complex.I := by
    dsimp [β_c]
    rw [mul_pow, sq (Complex.exp _), ← Complex.exp_add, ← Complex.ofReal_neg,
      ← Complex.ofReal_add, ← Complex.ofReal_exp,
      show -(Real.pi / 8) + -(Real.pi / 8) = -(Real.pi / 4) by ring]
    linear_combination (Real.exp (-(Real.pi / 4)) : ℂ) * Complex.I_sq
  have hdiff_sq : α_c ^ 2 - β_c ^ 2 = (Y : ℂ) * Complex.I := by
    rw [hα_sq, hβ_sq]; dsimp [Y]; rw [Real.cosh_eq]; push_cast; ring
  have hprod : 2 * α_c * β_c * Complex.sin (2 * ((Real.pi / 8 : ℝ) : ℂ)) = (X : ℂ) := by
    have hexp_mul :
        Complex.exp ((Real.pi / 8 : ℝ) : ℂ) * Complex.exp (-((Real.pi / 8 : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have h1I_prod : (1 + Complex.I) * (1 - Complex.I) = (2 : ℂ) := by
      linear_combination -Complex.I_sq
    have hsin : Complex.sin (2 * ((Real.pi / 8 : ℝ) : ℂ)) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
      rw [show (2 : ℂ) * ((Real.pi / 8 : ℝ) : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_sin, Real.sin_pi_div_four]
    calc
      2 * α_c * β_c * Complex.sin (2 * ((Real.pi / 8 : ℝ) : ℂ)) =
          2 * ((1 + Complex.I) * (1 - Complex.I)) *
            (Complex.exp ((Real.pi / 8 : ℝ) : ℂ) * Complex.exp (-((Real.pi / 8 : ℝ) : ℂ))) *
            Complex.sin (2 * ((Real.pi / 8 : ℝ) : ℂ)) := by dsimp [α_c, β_c]; ring
      _ = (X : ℂ) := by rw [h1I_prod, hexp_mul, hsin]; dsimp [X]; push_cast; ring
  have hX_pos : 0 < X := by dsimp [X]; positivity
  have hY_pos : 0 < Y := by dsimp [Y]; have := Real.cosh_pos (Real.pi / 4); positivity
  have hnum : (((Y : ℂ) * Complex.I + (X : ℂ)).im * ((Y : ℂ) * Complex.I - (X : ℂ)).re -
      ((Y : ℂ) * Complex.I + (X : ℂ)).re * ((Y : ℂ) * Complex.I - (X : ℂ)).im) = -2 * X * Y := by
    simp; ring
  have hden_pos : 0 < Complex.normSq ((Y : ℂ) * Complex.I - (X : ℂ)) := by
    rw [Complex.normSq_apply]; simp; nlinarith
  rw [hdiff_sq, hprod, Complex.div_im, ← sub_div, hnum]
  exact div_ne_zero (by nlinarith) hden_pos.ne'

/-- At genuine non-constant-viscosity parameters $h = \pi / 8 > 0$ and $l = 2 > 0$ ($l \ne 1$), the
literal complex $(\alpha_c, \beta_c)$ expression with $\alpha_c = (1 + i)e^h$ and
$\beta_c = (1 - i)e^{-h}$ does not equal `(surfaceDeflectionTan (Real.pi / 8) 2 : ℂ)`. -/
theorem literal_complex_alpha_beta_ratio_ne_surfaceDeflectionTan :
    let α_c : ℂ := (1 + Complex.I) * Complex.exp ((Real.pi / 8 : ℝ) : ℂ)
    let β_c : ℂ := (1 - Complex.I) * Complex.exp (-((Real.pi / 8 : ℝ) : ℂ))
    (α_c ^ 2 - β_c ^ 2 + 2 * α_c * β_c * Complex.sin (2 * ((Real.pi / 8 : ℝ) : ℂ))) /
      (α_c ^ 2 - β_c ^ 2 - 2 * α_c * β_c * Complex.sin (2 * ((Real.pi / 8 : ℝ) : ℂ))) ≠
      (surfaceDeflectionTan (Real.pi / 8) 2 : ℂ) := by
  intro α_c β_c hEq
  have him := congr_arg Complex.im hEq
  rw [Complex.ofReal_im] at him
  exact literal_complex_alpha_beta_ratio_im_ne_zero him

/-! ### Deviation from $\pi / 4$ and concrete atmospheric examples -/

/-- Constant-viscosity reduction: when $l = 1$, `surfaceDeflectionTan h 1 = 1` for every jump
height $h$. -/
@[simp, grind =]
theorem surfaceDeflectionTan_one (h : ℝ) : surfaceDeflectionTan h 1 = 1 := by
  rw [surfaceDeflectionTan_def, surfaceDeflectionNum_def, surfaceDeflectionDen_def]
  have hnum : (1 + (1 : ℝ)) ^ 2 * Real.exp (2 * h) - (1 - 1) ^ 2 * Real.exp (-2 * h) +
      2 * (1 - 1 ^ 2) * Real.sin (2 * h) = 4 * Real.exp (2 * h) := by ring
  have hden : (1 + (1 : ℝ)) ^ 2 * Real.exp (2 * h) - (1 - 1) ^ 2 * Real.exp (-2 * h) -
      2 * (1 - 1 ^ 2) * Real.sin (2 * h) = 4 * Real.exp (2 * h) := by ring
  rw [hnum, hden, div_self (by positivity)]

/-- Constant-viscosity reduction: when $l = 1$, `surfaceDeflectionAngle h 1 = π / 4` for every jump
height $h$. -/
@[simp, grind =]
theorem surfaceDeflectionAngle_one (h : ℝ) : surfaceDeflectionAngle h 1 = Real.pi / 4 := by
  rw [surfaceDeflectionAngle_def, surfaceDeflectionTan_one, Real.arctan_one]

/-- Exact deviation of `surfaceDeflectionTan h l` from $1$ for $h > 0$ and $l > 0$. -/
theorem surfaceDeflectionTan_sub_one {h l : ℝ} (hh : 0 < h) (hl : 0 < l) :
    surfaceDeflectionTan h l - 1 =
      4 * (1 - l ^ 2) * Real.sin (2 * h) / surfaceDeflectionDen h l := by
  have hden_ne : surfaceDeflectionDen h l ≠ 0 := (surfaceDeflectionDen_pos hh hl).ne'
  rw [surfaceDeflectionTan_def, div_sub_one hden_ne, surfaceDeflectionNum_def,
    surfaceDeflectionDen_def]
  congr 1; ring

/-- For $h > 0$ and $l > 0$, the surface deflection angle strictly exceeds $\pi / 4$ if and only if
$(1 - l^2)\sin(2h) > 0$. -/
theorem surfaceDeflectionAngle_gt_pi_div_four_iff {h l : ℝ} (hh : 0 < h) (hl : 0 < l) :
    Real.pi / 4 < surfaceDeflectionAngle h l ↔ 0 < (1 - l ^ 2) * Real.sin (2 * h) := by
  have hden_pos := surfaceDeflectionDen_pos hh hl
  rw [surfaceDeflectionAngle_def, ← Real.arctan_one, Real.arctan_lt_arctan_iff, ← sub_pos,
    surfaceDeflectionTan_sub_one hh hl, div_pos_iff_of_pos_right hden_pos]
  constructor <;> intro hpos <;> linarith

/-- For $h > 0$ and $l > 0$, the surface deflection angle is strictly less than $\pi / 4$ if and
only if $(1 - l^2)\sin(2h) < 0$. -/
theorem surfaceDeflectionAngle_lt_pi_div_four_iff {h l : ℝ} (hh : 0 < h) (hl : 0 < l) :
    surfaceDeflectionAngle h l < Real.pi / 4 ↔ (1 - l ^ 2) * Real.sin (2 * h) < 0 := by
  have hden_pos := surfaceDeflectionDen_pos hh hl
  rw [surfaceDeflectionAngle_def, ← Real.arctan_one, Real.arctan_lt_arctan_iff, ← sub_neg,
    surfaceDeflectionTan_sub_one hh hl, div_neg_iff]
  constructor
  · rintro (⟨_, hneg_den⟩ | ⟨hneg, _⟩) <;> linarith
  · exact fun hneg ↦ Or.inr ⟨by linarith, hden_pos⟩

/-- For $h > 0$ and $l > 0$, the surface deflection angle equals $\pi / 4$ if and only if $l = 1$
or $\sin(2h) = 0$. -/
theorem surfaceDeflectionAngle_eq_pi_div_four_iff {h l : ℝ} (hh : 0 < h) (hl : 0 < l) :
    surfaceDeflectionAngle h l = Real.pi / 4 ↔ l = 1 ∨ Real.sin (2 * h) = 0 := by
  have hden_ne := (surfaceDeflectionDen_pos hh hl).ne'
  rw [surfaceDeflectionAngle_def, Real.arctan_eq_pi_div_four, ← sub_eq_zero,
    surfaceDeflectionTan_sub_one hh hl, div_eq_zero_iff, or_iff_left hden_ne, mul_eq_zero]
  constructor
  · rintro (h4 | hsin)
    · have hfac : (1 - l) * (1 + l) = 0 := by linear_combination (1 / 4) * h4
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (by linarith)
      · linarith
    · exact Or.inr hsin
  · rintro (rfl | hsin)
    · left; norm_num
    · exact Or.inr hsin

/-- Concrete low-viscosity, high-jump benchmark ($l = 0.08$, $h = 1.1$): the surface deflection
angle strictly exceeds $\pi / 4$. -/
theorem surfaceDeflectionAngle_gt_pi_div_four_low_visc_high_jump :
    Real.pi / 4 < surfaceDeflectionAngle (11 / 10) (8 / 100) := by
  rw [surfaceDeflectionAngle_gt_pi_div_four_iff (by norm_num) (by norm_num)]
  have hsin := Real.sin_pos_of_pos_of_lt_pi (x := 2 * (11 / 10 : ℝ)) (by norm_num)
    (by linarith [Real.pi_gt_three])
  nlinarith

/-- Concrete low-viscosity, low-jump benchmark ($l = 0.08$, $h = 0.35$): the surface deflection
angle strictly exceeds $\pi / 4$. -/
theorem surfaceDeflectionAngle_gt_pi_div_four_low_visc_low_jump :
    Real.pi / 4 < surfaceDeflectionAngle (35 / 100) (8 / 100) := by
  rw [surfaceDeflectionAngle_gt_pi_div_four_iff (by norm_num) (by norm_num)]
  have hsin := Real.sin_pos_of_pos_of_lt_pi (x := 2 * (35 / 100 : ℝ)) (by norm_num)
    (by linarith [Real.pi_gt_three])
  nlinarith

/-- Concrete high-viscosity, low-jump benchmark ($l = 5$, $h = 0.35$): the surface deflection angle
is strictly less than $\pi / 4$. -/
theorem surfaceDeflectionAngle_lt_pi_div_four_high_visc_low_jump :
    surfaceDeflectionAngle (35 / 100) 5 < Real.pi / 4 := by
  rw [surfaceDeflectionAngle_lt_pi_div_four_iff (by norm_num) (by norm_num)]
  have hsin := Real.sin_pos_of_pos_of_lt_pi (x := 2 * (35 / 100 : ℝ)) (by norm_num)
    (by linarith [Real.pi_gt_three])
  nlinarith

/-- Concrete high-viscosity, high-jump benchmark ($l = 5$, $h = 1.1$): the surface deflection angle
is strictly less than $\pi / 4$. -/
theorem surfaceDeflectionAngle_lt_pi_div_four_high_visc_high_jump :
    surfaceDeflectionAngle (11 / 10) 5 < Real.pi / 4 := by
  rw [surfaceDeflectionAngle_lt_pi_div_four_iff (by norm_num) (by norm_num)]
  have hsin := Real.sin_pos_of_pos_of_lt_pi (x := 2 * (11 / 10 : ℝ)) (by norm_num)
    (by linarith [Real.pi_gt_three])
  nlinarith

/-! ### Extremal single-variable and iterated asymptotic limits -/

/-- For fixed $l > 0$, $\lim_{h \to 0} \mathrm{surfaceDeflectionTan}(h, l) = 1$. -/
theorem tendsto_surfaceDeflectionTan_nhds_zero {l : ℝ} (hl : 0 < l) :
    Filter.Tendsto (fun h ↦ surfaceDeflectionTan h l) (nhds 0) (nhds 1) := by
  have hcont_num : Continuous (fun h ↦ surfaceDeflectionNum h l) := by
    rw [funext (fun h ↦ surfaceDeflectionNum_def h l)]; fun_prop
  have hcont_den : Continuous (fun h ↦ surfaceDeflectionDen h l) := by
    rw [funext (fun h ↦ surfaceDeflectionDen_def h l)]; fun_prop
  have hnum0 : surfaceDeflectionNum 0 l = 4 * l := by rw [surfaceDeflectionNum_def]; simp; ring
  have hden0 : surfaceDeflectionDen 0 l = 4 * l := by rw [surfaceDeflectionDen_def]; simp; ring
  have hlim := (hcont_num.tendsto 0).div (hcont_den.tendsto 0) (by rw [hden0]; positivity)
  rw [hnum0, hden0, div_self (by positivity)] at hlim
  exact hlim.congr fun h ↦ (surfaceDeflectionTan_def h l).symm

/-- For fixed $l > 0$, $\lim_{h \to 0} \mathrm{surfaceDeflectionAngle}(h, l) = \pi / 4$. -/
theorem tendsto_surfaceDeflectionAngle_nhds_zero {l : ℝ} (hl : 0 < l) :
    Filter.Tendsto (fun h ↦ surfaceDeflectionAngle h l) (nhds 0) (nhds (Real.pi / 4)) := by
  rw [← Real.arctan_one]
  exact ((Real.continuous_arctan.tendsto 1).comp
    (tendsto_surfaceDeflectionTan_nhds_zero hl)).congr
    fun h ↦ (surfaceDeflectionAngle_def h l).symm

private lemma tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun h : ℝ ↦ Real.exp (-c * h)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun h : ℝ ↦ c * h) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop hc
  have h2 : Filter.Tendsto (fun h : ℝ ↦ -(c * h)) Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp h1
  exact Real.tendsto_exp_atBot.comp (h2.congr fun h ↦ (neg_mul c h).symm)

private lemma tendsto_sin_two_mul_exp_neg_two_atTop :
    Filter.Tendsto (fun h : ℝ ↦ Real.sin (2 * h) * Real.exp (-2 * h)) Filter.atTop (nhds 0) := by
  refine squeeze_zero_norm (fun h ↦ ?_) (tendsto_exp_neg_mul_atTop zero_lt_two)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_sin_le_one _)

private lemma exp_two_mul_identities (h : ℝ) :
    Real.exp (2 * h) * Real.exp (-2 * h) = 1 ∧
      Real.exp (-2 * h) * Real.exp (-2 * h) = Real.exp (-4 * h) :=
  ⟨by rw [← Real.exp_add, show 2 * h + -2 * h = 0 by ring, Real.exp_zero],
   by rw [← Real.exp_add]; congr 1; ring⟩

/-- For fixed $l > 0$, $\lim_{h \to \infty} \mathrm{surfaceDeflectionTan}(h, l) = 1$. -/
theorem tendsto_surfaceDeflectionTan_atTop_h {l : ℝ} (hl : 0 < l) :
    Filter.Tendsto (fun h ↦ surfaceDeflectionTan h l) Filter.atTop (nhds 1) := by
  have hexp4 := tendsto_exp_neg_mul_atTop (c := 4) (by norm_num)
  have hsin_exp := tendsto_sin_two_mul_exp_neg_two_atTop
  have hnum_scaled : Filter.Tendsto
      (fun h ↦ (1 + l) ^ 2 - (1 - l) ^ 2 * Real.exp (-4 * h) +
        2 * (1 - l ^ 2) * (Real.sin (2 * h) * Real.exp (-2 * h)))
      Filter.atTop (nhds ((1 + l) ^ 2)) := by
    simpa using (tendsto_const_nhds.sub (hexp4.const_mul ((1 - l) ^ 2))).add
      (hsin_exp.const_mul (2 * (1 - l ^ 2)))
  have hden_scaled : Filter.Tendsto
      (fun h ↦ (1 + l) ^ 2 - (1 - l) ^ 2 * Real.exp (-4 * h) -
        2 * (1 - l ^ 2) * (Real.sin (2 * h) * Real.exp (-2 * h)))
      Filter.atTop (nhds ((1 + l) ^ 2)) := by
    simpa using (tendsto_const_nhds.sub (hexp4.const_mul ((1 - l) ^ 2))).sub
      (hsin_exp.const_mul (2 * (1 - l ^ 2)))
  have hpos : (1 + l) ^ 2 ≠ 0 := by positivity
  have hquot := hnum_scaled.div hden_scaled hpos
  rw [div_self hpos] at hquot
  refine hquot.congr fun h ↦ ?_
  dsimp only [Pi.div_apply]
  obtain ⟨hexp_mul1, hexp_mul2⟩ := exp_two_mul_identities h
  have hnum_id : surfaceDeflectionNum h l * Real.exp (-2 * h) =
      (1 + l) ^ 2 - (1 - l) ^ 2 * Real.exp (-4 * h) +
        2 * (1 - l ^ 2) * (Real.sin (2 * h) * Real.exp (-2 * h)) := by
    rw [surfaceDeflectionNum_def]
    linear_combination (1 + l) ^ 2 * hexp_mul1 - (1 - l) ^ 2 * hexp_mul2
  have hden_id : surfaceDeflectionDen h l * Real.exp (-2 * h) =
      (1 + l) ^ 2 - (1 - l) ^ 2 * Real.exp (-4 * h) -
        2 * (1 - l ^ 2) * (Real.sin (2 * h) * Real.exp (-2 * h)) := by
    rw [surfaceDeflectionDen_def]
    linear_combination (1 + l) ^ 2 * hexp_mul1 - (1 - l) ^ 2 * hexp_mul2
  rw [← hnum_id, ← hden_id, mul_div_mul_right _ _ (Real.exp_ne_zero (-2 * h)),
    surfaceDeflectionTan_def]

/-- For fixed $l > 0$, $\lim_{h \to \infty} \mathrm{surfaceDeflectionAngle}(h, l) = \pi / 4$. -/
theorem tendsto_surfaceDeflectionAngle_atTop_h {l : ℝ} (hl : 0 < l) :
    Filter.Tendsto (fun h ↦ surfaceDeflectionAngle h l) Filter.atTop (nhds (Real.pi / 4)) := by
  rw [← Real.arctan_one]
  exact ((Real.continuous_arctan.tendsto 1).comp
    (tendsto_surfaceDeflectionTan_atTop_h hl)).congr
    fun h ↦ (surfaceDeflectionAngle_def h l).symm

/-- Small-viscosity limiting tangent $\frac{\sinh(2h) + \sin(2h)}{\sinh(2h) - \sin(2h)}$ obtained as
$l \to 0$ for fixed jump height $h > 0$. -/
noncomputable def smallViscosityLimitTan (h : ℝ) : ℝ :=
  (Real.sinh (2 * h) + Real.sin (2 * h)) / (Real.sinh (2 * h) - Real.sin (2 * h))

/-- Definitional unfolding of `smallViscosityLimitTan`. -/
theorem smallViscosityLimitTan_def (h : ℝ) :
    smallViscosityLimitTan h =
      (Real.sinh (2 * h) + Real.sin (2 * h)) / (Real.sinh (2 * h) - Real.sin (2 * h)) := by rfl

/-- For fixed $h > 0$, $\lim_{l \to 0} \mathrm{surfaceDeflectionTan}(h, l) =
\mathrm{smallViscosityLimitTan}(h)$. -/
theorem tendsto_surfaceDeflectionTan_l_zero {h : ℝ} (hh : 0 < h) :
    Filter.Tendsto (surfaceDeflectionTan h) (nhds 0) (nhds (smallViscosityLimitTan h)) := by
  have hsub_pos := sinh_sub_sin_pos (mul_pos zero_lt_two hh)
  have hcont_num : Continuous (surfaceDeflectionNum h) := by
    rw [funext (surfaceDeflectionNum_def h)]; fun_prop
  have hcont_den : Continuous (surfaceDeflectionDen h) := by
    rw [funext (surfaceDeflectionDen_def h)]; fun_prop
  have hnum0 : surfaceDeflectionNum h 0 = 2 * (Real.sinh (2 * h) + Real.sin (2 * h)) := by
    rw [surfaceDeflectionNum_eq_sinh_sin]; ring
  have hden0 : surfaceDeflectionDen h 0 = 2 * (Real.sinh (2 * h) - Real.sin (2 * h)) := by
    rw [surfaceDeflectionDen_eq_sinh_sin]; ring
  have hlim := (hcont_num.tendsto 0).div (hcont_den.tendsto 0) (by rw [hden0]; positivity)
  rw [hnum0, hden0, mul_div_mul_left _ _ two_ne_zero, ← smallViscosityLimitTan_def] at hlim
  exact hlim.congr fun l ↦ (surfaceDeflectionTan_def h l).symm

/-- For fixed $h > 0$, $\lim_{l \to 0} \mathrm{surfaceDeflectionAngle}(h, l) =
\arctan(\mathrm{smallViscosityLimitTan}(h))$. -/
theorem tendsto_surfaceDeflectionAngle_l_zero {h : ℝ} (hh : 0 < h) :
    Filter.Tendsto (surfaceDeflectionAngle h) (nhds 0)
      (nhds (Real.arctan (smallViscosityLimitTan h))) :=
  ((Real.continuous_arctan.tendsto _).comp
    (tendsto_surfaceDeflectionTan_l_zero hh)).congr
    fun l ↦ (surfaceDeflectionAngle_def h l).symm

private lemma tendsto_sinh_sub_sin_div_nhdsGT_zero :
    Filter.Tendsto (fun x ↦ (Real.sinh x - Real.sin x) / x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
  have hd : HasDerivAt (fun x ↦ Real.sinh x - Real.sin x) 0 0 := by
    convert (Real.hasDerivAt_sinh 0).sub (Real.hasDerivAt_sin 0) using 1
    simp
  have hslope : Filter.Tendsto (slope (fun x ↦ Real.sinh x - Real.sin x) 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono 0 fun _ (hx : 0 < _) ↦ hx.ne')
  have hnhds : Filter.Tendsto (fun x ↦ (Real.sinh x - Real.sin x) / x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    hslope.congr' (by filter_upwards [self_mem_nhdsWithin] with x _; simp [slope_def_field])
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hnhds ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  exact div_pos (sinh_sub_sin_pos hx) hx

private lemma tendsto_sinh_add_sin_div_nhdsGT_zero :
    Filter.Tendsto (fun x ↦ (Real.sinh x + Real.sin x) / x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
  have hd : HasDerivAt (fun x ↦ Real.sinh x + Real.sin x) 2 0 := by
    convert (Real.hasDerivAt_sinh 0).add (Real.hasDerivAt_sin 0) using 1
    simp; norm_num
  have hslope : Filter.Tendsto (slope (fun x ↦ Real.sinh x + Real.sin x) 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono 0 fun _ (hx : 0 < _) ↦ hx.ne')
  exact hslope.congr' (by filter_upwards [self_mem_nhdsWithin] with x _; simp [slope_def_field])

private lemma tendsto_two_mul_nhdsGT_zero :
    Filter.Tendsto (fun h : ℝ ↦ 2 * h) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h0 : Filter.Tendsto (fun h : ℝ ↦ 2 * h) (nhds 0) (nhds (2 * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact mul_pos zero_lt_two hh

/-- Iterated small-viscosity, small-jump limit: as $h \to 0^+$,
`smallViscosityLimitTan h` diverges to $+\infty$. -/
theorem tendsto_smallViscosityLimitTan_zero :
    Filter.Tendsto smallViscosityLimitTan (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hinv := tendsto_inv_nhdsGT_zero.comp tendsto_sinh_sub_sin_div_nhdsGT_zero
  have hprod := tendsto_sinh_add_sin_div_nhdsGT_zero.pos_mul_atTop zero_lt_two hinv
  have hx : Filter.Tendsto (fun x ↦ (Real.sinh x + Real.sin x) / (Real.sinh x - Real.sin x))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    dsimp only [Function.comp_apply]
    have hx_ne : x ≠ 0 := hx.ne'
    have hsub_ne : Real.sinh x - Real.sin x ≠ 0 := (sinh_sub_sin_pos hx).ne'
    field_simp
  exact (hx.comp tendsto_two_mul_nhdsGT_zero).congr fun h ↦ (smallViscosityLimitTan_def h).symm

/-- Iterated small-viscosity, small-jump angle limit: letting first $l \to 0$ and then $h \to 0^+$
sends the surface deflection angle to $\pi / 2$. -/
theorem tendsto_smallViscosityLimitAngle_zero :
    Filter.Tendsto (fun h ↦ Real.arctan (smallViscosityLimitTan h))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / 2)) :=
  (tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atTop).1.comp tendsto_smallViscosityLimitTan_zero

/-- Iterated small-viscosity, high-jump limit: as $h \to \infty$,
`smallViscosityLimitTan h` converges to $1$. -/
theorem tendsto_smallViscosityLimitTan_atTop :
    Filter.Tendsto smallViscosityLimitTan Filter.atTop (nhds 1) := by
  have hexp4 := tendsto_exp_neg_mul_atTop (c := 4) (by norm_num)
  have hsin_exp := tendsto_sin_two_mul_exp_neg_two_atTop
  have hnum : Filter.Tendsto
      (fun h ↦ 1 - Real.exp (-4 * h) + 2 * (Real.sin (2 * h) * Real.exp (-2 * h)))
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds.sub hexp4).add (hsin_exp.const_mul 2)
  have hden : Filter.Tendsto
      (fun h ↦ 1 - Real.exp (-4 * h) - 2 * (Real.sin (2 * h) * Real.exp (-2 * h)))
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds.sub hexp4).sub (hsin_exp.const_mul 2)
  have hquot := hnum.div hden one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr fun h ↦ ?_
  dsimp only [Pi.div_apply]
  obtain ⟨hexp_mul1, hexp_mul2⟩ := exp_two_mul_identities h
  have hsinh : 2 * Real.sinh (2 * h) * Real.exp (-2 * h) = 1 - Real.exp (-4 * h) := by
    rw [Real.sinh_eq, show -(2 * h) = -2 * h by ring]
    linear_combination hexp_mul1 - hexp_mul2
  have h1 : (Real.sinh (2 * h) + Real.sin (2 * h)) * (2 * Real.exp (-2 * h)) =
      1 - Real.exp (-4 * h) + 2 * (Real.sin (2 * h) * Real.exp (-2 * h)) := by
    linear_combination hsinh
  have h2 : (Real.sinh (2 * h) - Real.sin (2 * h)) * (2 * Real.exp (-2 * h)) =
      1 - Real.exp (-4 * h) - 2 * (Real.sin (2 * h) * Real.exp (-2 * h)) := by
    linear_combination hsinh
  have hscale_ne : 2 * Real.exp (-2 * h) ≠ 0 := mul_ne_zero two_ne_zero (Real.exp_ne_zero _)
  rw [← h1, ← h2, mul_div_mul_right _ _ hscale_ne, smallViscosityLimitTan_def]

/-- Iterated small-viscosity, high-jump angle limit: letting first $l \to 0$ and then $h \to \infty$
sends the surface deflection angle to $\pi / 4$. -/
theorem tendsto_smallViscosityLimitAngle_atTop :
    Filter.Tendsto (fun h ↦ Real.arctan (smallViscosityLimitTan h))
      Filter.atTop (nhds (Real.pi / 4)) := by
  rw [← Real.arctan_one]
  exact (Real.continuous_arctan.tendsto 1).comp tendsto_smallViscosityLimitTan_atTop

/-- Large-viscosity limiting tangent $\frac{\sinh(2h) - \sin(2h)}{\sinh(2h) + \sin(2h)}$ obtained as
$l \to \infty$ for fixed jump height $h > 0$. -/
noncomputable def largeViscosityLimitTan (h : ℝ) : ℝ :=
  (Real.sinh (2 * h) - Real.sin (2 * h)) / (Real.sinh (2 * h) + Real.sin (2 * h))

/-- Definitional unfolding of `largeViscosityLimitTan`. -/
theorem largeViscosityLimitTan_def (h : ℝ) :
    largeViscosityLimitTan h =
      (Real.sinh (2 * h) - Real.sin (2 * h)) / (Real.sinh (2 * h) + Real.sin (2 * h)) := by rfl

/-- For fixed $h > 0$, $\lim_{l \to \infty} \mathrm{surfaceDeflectionTan}(h, l) =
\mathrm{largeViscosityLimitTan}(h)$. -/
theorem tendsto_surfaceDeflectionTan_l_atTop {h : ℝ} (hh : 0 < h) :
    Filter.Tendsto (surfaceDeflectionTan h) Filter.atTop (nhds (largeViscosityLimitTan h)) := by
  have hadd_pos := sinh_add_sin_pos (mul_pos zero_lt_two hh)
  have hinv1 : Filter.Tendsto (fun l : ℝ ↦ l⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
  have hinv2 : Filter.Tendsto (fun l : ℝ ↦ (l ^ 2)⁻¹) Filter.atTop (nhds 0) := by
    simpa [inv_pow] using hinv1.pow 2
  have hnum_scaled : Filter.Tendsto
      (fun l : ℝ ↦ (Real.sinh (2 * h) + Real.sin (2 * h)) * (l ^ 2)⁻¹ +
        2 * Real.cosh (2 * h) * l⁻¹ + (Real.sinh (2 * h) - Real.sin (2 * h)))
      Filter.atTop (nhds (Real.sinh (2 * h) - Real.sin (2 * h))) := by
    simpa using ((hinv2.const_mul (Real.sinh (2 * h) + Real.sin (2 * h))).add
      (hinv1.const_mul (2 * Real.cosh (2 * h)))).add tendsto_const_nhds
  have hden_scaled : Filter.Tendsto
      (fun l : ℝ ↦ (Real.sinh (2 * h) - Real.sin (2 * h)) * (l ^ 2)⁻¹ +
        2 * Real.cosh (2 * h) * l⁻¹ + (Real.sinh (2 * h) + Real.sin (2 * h)))
      Filter.atTop (nhds (Real.sinh (2 * h) + Real.sin (2 * h))) := by
    simpa using ((hinv2.const_mul (Real.sinh (2 * h) - Real.sin (2 * h))).add
      (hinv1.const_mul (2 * Real.cosh (2 * h)))).add tendsto_const_nhds
  have hquot := hnum_scaled.div hden_scaled hadd_pos.ne'
  rw [← largeViscosityLimitTan_def] at hquot
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with l hl
  dsimp only [Pi.div_apply]
  have hl_ne : l ≠ 0 := hl.ne'
  have hscale_ne : (2 * l ^ 2)⁻¹ ≠ 0 := by positivity
  have hnum_id : surfaceDeflectionNum h l * (2 * l ^ 2)⁻¹ =
      (Real.sinh (2 * h) + Real.sin (2 * h)) * (l ^ 2)⁻¹ +
        2 * Real.cosh (2 * h) * l⁻¹ + (Real.sinh (2 * h) - Real.sin (2 * h)) := by
    rw [surfaceDeflectionNum_eq_sinh_sin]; field_simp; ring
  have hden_id : surfaceDeflectionDen h l * (2 * l ^ 2)⁻¹ =
      (Real.sinh (2 * h) - Real.sin (2 * h)) * (l ^ 2)⁻¹ +
        2 * Real.cosh (2 * h) * l⁻¹ + (Real.sinh (2 * h) + Real.sin (2 * h)) := by
    rw [surfaceDeflectionDen_eq_sinh_sin]; field_simp; ring
  rw [← hnum_id, ← hden_id, mul_div_mul_right _ _ hscale_ne, surfaceDeflectionTan_def]

/-- For fixed $h > 0$, $\lim_{l \to \infty} \mathrm{surfaceDeflectionAngle}(h, l) =
\arctan(\mathrm{largeViscosityLimitTan}(h))$. -/
theorem tendsto_surfaceDeflectionAngle_l_atTop {h : ℝ} (hh : 0 < h) :
    Filter.Tendsto (surfaceDeflectionAngle h) Filter.atTop
      (nhds (Real.arctan (largeViscosityLimitTan h))) :=
  ((Real.continuous_arctan.tendsto _).comp
    (tendsto_surfaceDeflectionTan_l_atTop hh)).congr
    fun l ↦ (surfaceDeflectionAngle_def h l).symm

/-- At $h = \pi / 8 > 0$, the $l \to 0$ limit `smallViscosityLimitTan (π / 8)` differs from the
$l \to \infty$ limit `largeViscosityLimitTan (π / 8)`. -/
theorem smallViscosityLimitTan_ne_largeViscosityLimitTan_pi_div_eight :
    smallViscosityLimitTan (Real.pi / 8) ≠ largeViscosityLimitTan (Real.pi / 8) := by
  have hsub : 0 < Real.sinh (2 * (Real.pi / 8)) - Real.sin (2 * (Real.pi / 8)) :=
    sinh_sub_sin_pos (by positivity)
  have hadd : 0 < Real.sinh (2 * (Real.pi / 8)) + Real.sin (2 * (Real.pi / 8)) :=
    sinh_add_sin_pos (by positivity)
  have hsin : 0 < Real.sin (2 * (Real.pi / 8)) := by
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.sin_pi_div_four]
    positivity
  have hgt : 1 < smallViscosityLimitTan (Real.pi / 8) := by
    rw [smallViscosityLimitTan_def, one_lt_div hsub]; linarith
  have hlt : largeViscosityLimitTan (Real.pi / 8) < 1 := by
    rw [largeViscosityLimitTan_def, div_lt_one hadd]; linarith
  linarith

/-- Iterated large-viscosity, small-jump limit: as $h \to 0^+$,
`largeViscosityLimitTan h` converges to $0$. -/
theorem tendsto_largeViscosityLimitTan_zero :
    Filter.Tendsto largeViscosityLimitTan (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hsub0 := (tendsto_nhdsWithin_iff.mp tendsto_sinh_sub_sin_div_nhdsGT_zero).1
  have hquot := hsub0.div tendsto_sinh_add_sin_div_nhdsGT_zero two_ne_zero
  rw [zero_div] at hquot
  have hx : Filter.Tendsto (fun x ↦ (Real.sinh x - Real.sin x) / (Real.sinh x + Real.sin x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine hquot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    dsimp only [Pi.div_apply]
    have hx_ne : x ≠ 0 := hx.ne'
    have hadd_ne : Real.sinh x + Real.sin x ≠ 0 := (sinh_add_sin_pos hx).ne'
    field_simp
  exact (hx.comp tendsto_two_mul_nhdsGT_zero).congr fun h ↦ (largeViscosityLimitTan_def h).symm

/-- Iterated large-viscosity, small-jump angle limit: letting first $l \to \infty$ and then
$h \to 0^+$ sends the surface deflection angle to $0$. -/
theorem tendsto_largeViscosityLimitAngle_zero :
    Filter.Tendsto (fun h ↦ Real.arctan (largeViscosityLimitTan h))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h := (Real.continuous_arctan.tendsto 0).comp tendsto_largeViscosityLimitTan_zero
  rwa [Real.arctan_zero] at h

/-- Iterated large-viscosity, high-jump limit: as $h \to \infty$,
`largeViscosityLimitTan h` converges to $1$. -/
theorem tendsto_largeViscosityLimitTan_atTop :
    Filter.Tendsto largeViscosityLimitTan Filter.atTop (nhds 1) := by
  have hinv := tendsto_smallViscosityLimitTan_atTop.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with h _
  rw [smallViscosityLimitTan_def, inv_div, largeViscosityLimitTan_def]

/-- Iterated large-viscosity, high-jump angle limit: letting first $l \to \infty$ and then
$h \to \infty$ sends the surface deflection angle to $\pi / 4$. -/
theorem tendsto_largeViscosityLimitAngle_atTop :
    Filter.Tendsto (fun h ↦ Real.arctan (largeViscosityLimitTan h))
      Filter.atTop (nhds (Real.pi / 4)) := by
  rw [← Real.arctan_one]
  exact (Real.continuous_arctan.tendsto 1).comp tendsto_largeViscosityLimitTan_atTop

/-! ### Surface deflection range $(0, \pi / 2)$ and full achievability -/

/-- For every $h > 0$ and $l > 0$, the surface deflection angle `surfaceDeflectionAngle h l` lies
strictly in the open first-quadrant interval $(0, \pi / 2)$. -/
theorem surfaceDeflectionAngle_mem_Ioo {h l : ℝ} (hh : 0 < h) (hl : 0 < l) :
    surfaceDeflectionAngle h l ∈ Set.Ioo 0 (Real.pi / 2) := by
  rw [surfaceDeflectionAngle_def]
  exact ⟨Real.arctan_pos.mpr (surfaceDeflectionTan_pos hh hl), Real.arctan_lt_pi_div_two _⟩

private lemma continuousOn_surfaceDeflectionAngle_Icc {h a b : ℝ} (hh : 0 < h) (ha : 0 < a) :
    ContinuousOn (surfaceDeflectionAngle h) (Set.Icc a b) := by
  have hcont_num : Continuous (surfaceDeflectionNum h) := by
    rw [funext (surfaceDeflectionNum_def h)]; fun_prop
  have hcont_den : Continuous (surfaceDeflectionDen h) := by
    rw [funext (surfaceDeflectionDen_def h)]; fun_prop
  have hcont_tan : ContinuousOn (surfaceDeflectionTan h) (Set.Icc a b) := by
    rw [funext (surfaceDeflectionTan_def h)]
    exact hcont_num.continuousOn.div hcont_den.continuousOn fun l hl ↦
      (surfaceDeflectionDen_pos hh (lt_of_lt_of_le ha hl.1)).ne'
  rw [funext (surfaceDeflectionAngle_def h)]
  exact Real.continuous_arctan.comp_continuousOn hcont_tan

/-- Full open-range achievability: every angle $\theta \in (0, \pi / 2)$ is realized as the
one-jump surface deflection angle `surfaceDeflectionAngle h l` for genuine non-constant-viscosity
parameters $h > 0$, $l > 0$ with $l \ne 1$. -/
theorem exists_surfaceDeflectionAngle_eq {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    ∃ h > 0, ∃ l > 0, l ≠ 1 ∧ surfaceDeflectionAngle h l = θ := by
  rcases lt_trichotomy θ (Real.pi / 4) with hlt | rfl | hgt
  · obtain ⟨h₀, hh₀_lt, hh₀_pos⟩ :=
      ((tendsto_largeViscosityLimitAngle_zero.eventually (Iio_mem_nhds hθ.1)).and
        self_mem_nhdsWithin).exists
    obtain ⟨l₁, hl₁_lt, hl₁_gt⟩ :=
      (((tendsto_surfaceDeflectionAngle_l_atTop hh₀_pos).eventually
        (Iio_mem_nhds hh₀_lt)).and (Filter.eventually_gt_atTop (1 : ℝ))).exists
    have hmem : θ ∈ Set.Icc (surfaceDeflectionAngle h₀ l₁) (surfaceDeflectionAngle h₀ 1) := by
      rw [surfaceDeflectionAngle_one]; exact ⟨hl₁_lt.le, hlt.le⟩
    obtain ⟨l, hl_mem, hl_eq⟩ := intermediate_value_Icc' hl₁_gt.le
      (continuousOn_surfaceDeflectionAngle_Icc hh₀_pos zero_lt_one) hmem
    refine ⟨h₀, hh₀_pos, l, lt_of_lt_of_le zero_lt_one hl_mem.1, ?_, hl_eq⟩
    rintro rfl; rw [surfaceDeflectionAngle_one] at hl_eq; exact hlt.ne' hl_eq
  · refine ⟨Real.pi / 2, Real.pi_div_two_pos, 2, zero_lt_two, by norm_num, ?_⟩
    rw [surfaceDeflectionAngle_eq_pi_div_four_iff Real.pi_div_two_pos zero_lt_two]
    exact Or.inr (by rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi])
  · obtain ⟨h₀, hh₀_gt, hh₀_pos⟩ :=
      ((tendsto_smallViscosityLimitAngle_zero.eventually (Ioi_mem_nhds hθ.2)).and
        self_mem_nhdsWithin).exists
    have hlim_l0 := (tendsto_surfaceDeflectionAngle_l_zero hh₀_pos).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    obtain ⟨l₀, ⟨hl₀_gt, hl₀_pos⟩, hl₀_lt_one⟩ :=
      (((hlim_l0.eventually (Ioi_mem_nhds hh₀_gt)).and self_mem_nhdsWithin).and
        (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))).exists
    have hmem : θ ∈ Set.Icc (surfaceDeflectionAngle h₀ 1) (surfaceDeflectionAngle h₀ l₀) := by
      rw [surfaceDeflectionAngle_one]; exact ⟨hgt.le, hl₀_gt.le⟩
    obtain ⟨l, hl_mem, hl_eq⟩ := intermediate_value_Icc' hl₀_lt_one.le
      (continuousOn_surfaceDeflectionAngle_Icc hh₀_pos hl₀_pos) hmem
    refine ⟨h₀, hh₀_pos, l, lt_of_lt_of_le hl₀_pos hl_mem.1, ?_, hl_eq⟩
    rintro rfl; rw [surfaceDeflectionAngle_one] at hl_eq; exact hgt.ne hl_eq

/-! ### High-altitude geostrophic decay and positive-altitude spiral sign oscillation -/

/-- High-altitude limit $\lim_{z \to \infty} \tan(\gamma(z)) = 0$ for `oneJumpPsi h l ψ_g` whenever
$l > 0$ and $\psi_g \ne 0$. -/
theorem tendsto_ekmanDeflectionTan_oneJumpPsi_atTop {h l : ℝ} {ψ_g : ℂ}
    (hl : 0 < l) (hψ_g : ψ_g ≠ 0) :
    Filter.Tendsto (ekmanDeflectionTan ψ_g (oneJumpPsi h l ψ_g)) Filter.atTop (nhds 0) := by
  have hdiv : Filter.Tendsto (fun z ↦ oneJumpPsi h l ψ_g z / ψ_g) Filter.atTop (nhds 1) := by
    have h1 := (tendsto_oneJumpPsi_atTop (h := h) hl ψ_g).div_const ψ_g
    rwa [div_self hψ_g] at h1
  have hquot := ((Complex.continuous_im.tendsto (1 : ℂ)).comp hdiv).div
    ((Complex.continuous_re.tendsto (1 : ℂ)).comp hdiv) (by simp)
  simp only [Complex.one_im, Complex.one_re, zero_div] at hquot
  exact hquot.congr fun z ↦ (ekmanDeflectionTan_apply ψ_g (oneJumpPsi h l ψ_g) z).symm

/-- High-altitude limit $\lim_{z \to \infty} \gamma(z) = 0$ for `oneJumpPsi h l ψ_g` whenever
$l > 0$ and $\psi_g \ne 0$. -/
theorem tendsto_ekmanDeflectionAngle_oneJumpPsi_atTop {h l : ℝ} {ψ_g : ℂ}
    (hl : 0 < l) (hψ_g : ψ_g ≠ 0) :
    Filter.Tendsto (ekmanDeflectionAngle ψ_g (oneJumpPsi h l ψ_g)) Filter.atTop (nhds 0) := by
  have hlim := (Real.continuous_arctan.tendsto 0).comp
    (tendsto_ekmanDeflectionTan_oneJumpPsi_atTop (h := h) hl hψ_g)
  rw [Real.arctan_zero] at hlim
  exact hlim.congr fun z ↦ (ekmanDeflectionAngle_apply ψ_g (oneJumpPsi h l ψ_g) z).symm

private lemma exists_nonneg_cardinal_im_neg {q : ℂ} (hq : q ≠ 0) :
    ∃ θ : ℝ, 0 ≤ θ ∧ q.im * Real.cos θ - q.re * Real.sin θ < 0 := by
  rcases lt_trichotomy q.im 0 with him_neg | him_zero | him_pos
  · exact ⟨0, le_rfl, by simp [him_neg]⟩
  · have hre_ne : q.re ≠ 0 := fun hre0 ↦ hq (Complex.ext hre0 him_zero)
    rcases lt_or_gt_of_ne hre_ne with hre_neg | hre_pos
    · refine ⟨3 * Real.pi / 2, by positivity, ?_⟩
      have hcos : Real.cos (3 * Real.pi / 2) = 0 := by
        rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.cos_add_pi_div_two,
          Real.sin_pi, neg_zero]
      have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
        rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.sin_add_pi_div_two,
          Real.cos_pi]
      rw [him_zero, hcos, hsin]; linarith
    · refine ⟨Real.pi / 2, Real.pi_div_two_pos.le, ?_⟩
      rw [him_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]; linarith
  · refine ⟨Real.pi, Real.pi_pos.le, ?_⟩
    rw [Real.cos_pi, Real.sin_pi]; linarith

/-- Spiral sign oscillation above the jump interface: for every $h > 0$, $l > 0$, and
$\psi_g \ne 0$, there exists an altitude $z > h$ where $\Re(\psi(z) / \psi_g) > 0$,
$\Im(\psi(z) / \psi_g) < 0$, $\tan(\gamma(z)) < 0$, and $\gamma(z) \notin (0, \pi / 2)$. -/
theorem exists_gt_jump_ekmanDeflectionAngle_notMem_Ioo {h l : ℝ} {ψ_g : ℂ}
    (hh : 0 < h) (hl : 0 < l) (hψ_g : ψ_g ≠ 0) :
    ∃ z > h,
      0 < (oneJumpPsi h l ψ_g z / ψ_g).re ∧
      (oneJumpPsi h l ψ_g z / ψ_g).im < 0 ∧
      ekmanDeflectionTan ψ_g (oneJumpPsi h l ψ_g) z < 0 ∧
      ekmanDeflectionAngle ψ_g (oneJumpPsi h l ψ_g) z ∉ Set.Ioo 0 (Real.pi / 2) := by
  let q : ℂ := oneJumpD h l ψ_g / ψ_g
  have hD_ne : oneJumpD h l ψ_g ≠ 0 := by
    rw [oneJumpD_def]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero hψ_g)
      (Complex.exp_ne_zero _))) (oneJumpDenom_ne_zero hh hl)
  obtain ⟨θ, hθ_nonneg, hθ_neg⟩ := exists_nonneg_cardinal_im_neg (div_ne_zero hD_ne hψ_g)
  let M : ℝ := max (h / l) ‖q‖
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (M / (2 * Real.pi))
  have hM_lt : M < (k : ℝ) * (2 * Real.pi) := (div_lt_iff₀ h2pi_pos).mp hk
  let x : ℝ := θ + (k : ℝ) * (2 * Real.pi)
  let z : ℝ := l * x
  have hx_gt_M : M < x := by dsimp [x]; linarith
  have hz_gt_h : h < z := by
    have hmul := (div_lt_iff₀ hl).mp (lt_of_le_of_lt (le_max_left _ _) hx_gt_M)
    dsimp [z]; linarith
  have hψ_div : oneJumpPsi h l ψ_g z / ψ_g = 1 + q * ekmanMode l (-z) := by
    rw [oneJumpPsi_of_ge hz_gt_h.le, ekmanLayerAnsatz_def, zero_mul, zero_add]
    dsimp [q]; field_simp; ring
  have hnorm_lt_one : ‖q * ekmanMode l (-z)‖ < 1 := by
    have hq_lt_x : ‖q‖ < x := lt_of_le_of_lt (le_max_right _ _) hx_gt_M
    have hq_lt_exp : ‖q‖ < Real.exp x := lt_of_lt_of_le (by linarith) (Real.add_one_le_exp x)
    have hexp_inv : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hzl : -z / l = -x := by dsimp [z]; field_simp
    rw [norm_mul, norm_ekmanMode, hzl]
    nlinarith [Real.exp_pos (-x)]
  have hre_pos : 0 < (oneJumpPsi h l ψ_g z / ψ_g).re := by
    have habs : |(q * ekmanMode l (-z)).re| < 1 :=
      lt_of_le_of_lt (Complex.abs_re_le_norm _) hnorm_lt_one
    rw [hψ_div, Complex.add_re, Complex.one_re]
    linarith [(abs_lt.mp habs).1]
  have him_neg : (oneJumpPsi h l ψ_g z / ψ_g).im < 0 := by
    have hlC : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
    have harg : ((1 + Complex.I) * ((-z : ℝ) : ℂ)) / (l : ℂ) =
        ((-x : ℝ) : ℂ) + ((-x : ℝ) : ℂ) * Complex.I := by
      dsimp [z]; push_cast; field_simp; ring
    have hre_arg : (((-x : ℝ) : ℂ) + ((-x : ℝ) : ℂ) * Complex.I).re = -x := by simp
    have him_arg : (((-x : ℝ) : ℂ) + ((-x : ℝ) : ℂ) * Complex.I).im = -x := by simp
    have hmode_re : (ekmanMode l (-z)).re = Real.exp (-x) * Real.cos θ := by
      rw [ekmanMode_def, harg, Complex.exp_re, hre_arg, him_arg, Real.cos_neg]
      dsimp [x]
      rw [Real.cos_add_nat_mul_two_pi]
    have hmode_im : (ekmanMode l (-z)).im = -(Real.exp (-x) * Real.sin θ) := by
      rw [ekmanMode_def, harg, Complex.exp_im, hre_arg, him_arg, Real.sin_neg, mul_neg]
      dsimp [x]
      rw [Real.sin_add_nat_mul_two_pi]
    have him_val : (1 + q * ekmanMode l (-z)).im =
        Real.exp (-x) * (q.im * Real.cos θ - q.re * Real.sin θ) := by
      simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, hmode_re, hmode_im]
      ring
    rw [hψ_div, him_val]
    exact mul_neg_of_pos_of_neg (Real.exp_pos (-x)) hθ_neg
  have htan_neg : ekmanDeflectionTan ψ_g (oneJumpPsi h l ψ_g) z < 0 := by
    rw [ekmanDeflectionTan_apply]; exact div_neg_of_neg_of_pos him_neg hre_pos
  have hang_notMem : ekmanDeflectionAngle ψ_g (oneJumpPsi h l ψ_g) z ∉ Set.Ioo 0 (Real.pi / 2) := by
    intro hmem
    have hang_neg : ekmanDeflectionAngle ψ_g (oneJumpPsi h l ψ_g) z < 0 := by
      rw [ekmanDeflectionAngle_apply, ← Real.arctan_zero, Real.arctan_lt_arctan_iff]
      exact htan_neg
    linarith [hmem.1]
  exact ⟨z, hz_gt_h, hre_pos, him_neg, htan_neg, hang_notMem⟩

/-- Concrete specialization at $(h, l, \psi_g) = (1, 2, 1)$ showing that the altitude-dependent
deflection angle `ekmanDeflectionAngle 1 (oneJumpPsi 1 2 1) z` exits $(0, \pi / 2)$ at some height
$z > 1$. -/
theorem exists_gt_one_ekmanDeflectionAngle_notMem_Ioo :
    ∃ z > (1 : ℝ),
      0 < (oneJumpPsi 1 2 1 z / 1).re ∧
      (oneJumpPsi 1 2 1 z / 1).im < 0 ∧
      ekmanDeflectionTan 1 (oneJumpPsi 1 2 1) z < 0 ∧
      ekmanDeflectionAngle 1 (oneJumpPsi 1 2 1) z ∉ Set.Ioo 0 (Real.pi / 2) :=
  exists_gt_jump_ekmanDeflectionAngle_notMem_Ioo zero_lt_one zero_lt_two one_ne_zero

end EkmanSpiral

end
