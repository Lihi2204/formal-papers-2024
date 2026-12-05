module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuming Chen, Vitali Vougalter, "Existence
   of solutions for a class of integro-differential equations with the logarithmic Laplacian and
   transport", arXiv:2404.09019, https://arxiv.org/abs/2404.09019, DOI:
   https://doi.org/10.1007/s44007-024-00129-7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_09019/README.md.
-/

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.PDE.LogarithmicLaplacian.RealMultiplier
public import PaperLib.Analysis.PDE.LogarithmicLaplacian.Symbol

import TauCeti.Analysis.Fourier.Continuous

/-!
# Angular 1D Fourier Estimates and Drift-Logarithmic Symbol (`arXiv:2404.09019`)

This module establishes the one-dimensional $L^1 \to L^\infty$ and $L^1 * L^2$ convolution formulas
for the canonical unitary angular-frequency Fourier carriers `MeasureTheory.bochnerFourier` and
`MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ`, together with the drift-logarithmic Fourier symbol
$\lambda_{a,b}(p) = \ln(|p|/e^a) - i b p$ and its positive uniform lower bound $C_{a,b}$ for
$b \ne 0$:

1. **Angular 1D Fourier bounds and $L^1 * L^2$ convolution** (`bochnerFourier_real_eq_integral`,
   `eLpNorm_bochnerFourier_real_top_le`, `bochnerPlancherelEquivReal_convolutionLp_real`): explicit
   one-dimensional integral formula $\widehat{\varphi}(p) = (2\pi)^{-1/2} \int_{-\infty}^\infty
   e^{-ipx}\varphi(x)\,dx$ for `MeasureTheory.bochnerFourier`, the $L^1 \to L^\infty$ Hausdorff–
   Young bound $\|\widehat{\varphi}\|_{L^\infty(\mathbb{R})} \le (2\pi)^{-1/2} \|\varphi\|_{L^1}$,
   and the $\sqrt{2\pi}$ convolution identity on $L^1(\mathbb{R}) * L^2(\mathbb{R})$ under
   `MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ`.
2. **Drift-logarithmic symbol and uniform spectral lower bound** (`driftLogSymbol`,
   `driftLogLowerBound`): $\lambda_{a,b}(p) = \ln(|p|/e^a) - i b p$ (guarded away from the
   Lebesgue-null branch point $p = 0$), Hermitian conjugation symmetry
   $\lambda_{a,b}(-p) = \overline{\lambda_{a,b}(p)}$, relation to `PDE.logLaplacianSymbol`, explicit
   positive lower bound $C_{a,b} \ge \min(\ln 2, |b| e^a / 2) > 0$ when $b \ne 0$, and
   almost-everywhere lower bound on $\mathbb{R}$.

## Main declarations

* `Papers.arxiv_2404_09019.bochnerFourier_real_eq_integral`,
  `Papers.arxiv_2404_09019.eLpNorm_bochnerFourier_real_top_le`,
  `Papers.arxiv_2404_09019.norm_bochnerFourier_ofReal_l1_le`,
  `Papers.arxiv_2404_09019.coeFn_bochnerPlancherelEquivReal_eq_fourier`,
  `Papers.arxiv_2404_09019.coeFn_fourier_bochnerPlancherelEquivReal_symm`,
  `Papers.arxiv_2404_09019.memLp_bochnerPlancherelEquivReal_iff_fourier`,
  `Papers.arxiv_2404_09019.bochnerPlancherelEquivReal_convolutionLp_real`.
* `Papers.arxiv_2404_09019.driftLogSymbol`,
  `Papers.arxiv_2404_09019.driftLogSymbol_two_pi_mul`,
  `Papers.arxiv_2404_09019.norm_driftLogSymbol`,
  `Papers.arxiv_2404_09019.driftLogLowerBound`,
  `Papers.arxiv_2404_09019.min_le_driftLogLowerBound`,
  `Papers.arxiv_2404_09019.driftLogLowerBound_pos`,
  `Papers.arxiv_2404_09019.driftLogLowerBound_le`,
  `Papers.arxiv_2404_09019.ae_driftLogLowerBound_le`.

## Source correspondence

* `main.tex`:
  * `\label{f}`, `\label{uhpKG}` (Eqs. 2.2–2.4, lines 412–431):
    `bochnerFourier_real_eq_integral`, `eLpNorm_bochnerFourier_real_top_le`,
    `norm_bochnerFourier_ofReal_l1_le`, `bochnerPlancherelEquivReal_convolutionLp_real`.
  * `\label{ess}`, `\label{lbab}` (Eqs. 1.5–1.6, lines 241–254): `driftLogSymbol`,
    `driftLogSymbol_two_pi_mul`, `norm_driftLogSymbol`, `driftLogLowerBound`,
    `min_le_driftLogLowerBound`, `driftLogLowerBound_pos`, `driftLogLowerBound_le`,
    `ae_driftLogLowerBound_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_09019

open MeasureTheory Filter Set TopologicalSpace ContinuousLinearMap PDE
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate Topology

/-! ### 1. 1D Angular Fourier Bounds and Convolution Identity on Canonical Carriers -/

private theorem two_pi_rpow_neg_finrank_div_two :
    (2 * Real.pi : ℝ) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) = (Real.sqrt (2 * Real.pi))⁻¹ := by
  have hpos : (0 : ℝ) ≤ 2 * Real.pi := by positivity [Real.pi_pos]
  rw [Module.finrank_self, Nat.cast_one, neg_div, Real.rpow_neg hpos, ← Real.sqrt_eq_rpow]

private theorem abs_inv_two_pi_rpow_finrank_div_two :
    |(2 * Real.pi : ℝ)⁻¹| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) = (Real.sqrt (2 * Real.pi))⁻¹ := by
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity [Real.pi_pos]
  rw [abs_of_pos (inv_pos.mpr hpos), Module.finrank_self, Nat.cast_one, Real.inv_rpow hpos.le,
    ← Real.sqrt_eq_rpow]

private theorem abs_two_pi_rpow_finrank_div_two :
    |2 * Real.pi| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) = Real.sqrt (2 * Real.pi) := by
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity [Real.pi_pos]
  rw [abs_of_pos hpos, Module.finrank_self, Nat.cast_one, ← Real.sqrt_eq_rpow]

/-- Explicit one-dimensional integral formula for `MeasureTheory.bochnerFourier`:
$\widehat{\varphi}(p) = (2\pi)^{-1/2} \int_{\mathbb{R}} e^{-ipx} \varphi(x)\,dx$. -/
theorem bochnerFourier_real_eq_integral (φ : ℝ → ℂ) (p : ℝ) :
    bochnerFourier φ p =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, Complex.exp (-Complex.I * p * x) * φ x := by
  rw [bochnerFourier_def, two_pi_rpow_neg_finrank_div_two, Complex.real_smul, Complex.ofReal_inv]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply (𝕜 := ℝ), conj_trivial, Complex.ofReal_mul, smul_eq_mul]
  congr 2; ring

private theorem bochnerFourier_real_eq_fourier (φ : ℝ → ℂ) (p : ℝ) :
    bochnerFourier φ p =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * 𝓕 φ (p / (2 * Real.pi)) := by
  rw [bochnerFourier_eq_smul_fourier, two_pi_rpow_neg_finrank_div_two, Complex.real_smul,
    Complex.ofReal_inv, smul_eq_mul, mul_comm (2 * Real.pi)⁻¹, ← div_eq_mul_inv]

/-- Pointwise bound $|\widehat{\varphi}(p)| \le (2\pi)^{-1/2} \int_{\mathbb{R}} \|\varphi(x)\|\,dx$
for `MeasureTheory.bochnerFourier` on $\mathbb{R}$. -/
theorem norm_bochnerFourier_real_le (φ : ℝ → ℂ) (p : ℝ) :
    ‖bochnerFourier φ p‖ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, ‖φ x‖ := by
  rw [bochnerFourier_real_eq_fourier, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity [Real.pi_pos])]
  exact mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm φ _)
    (by positivity [Real.pi_pos])

/-- For $\varphi \in L^1(\mathbb{R}, \mathbb{C})$, `bochnerFourier φ` satisfies
$\|\widehat{\varphi}\|_{L^\infty(\mathbb{R})} \le (2\pi)^{-1/2} \|\varphi\|_{L^1(\mathbb{R})}$. -/
theorem eLpNorm_bochnerFourier_real_top_le {φ : ℝ → ℂ} (hφ : Integrable φ volume) :
    eLpNorm (bochnerFourier φ) ∞ volume ≤
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, ‖φ x‖) := by
  have hcont : Continuous (bochnerFourier φ) := by
    rw [funext (bochnerFourier_real_eq_fourier φ)]
    exact continuous_const.mul (hφ.continuous_fourier.comp (continuous_id.div_const _))
  simpa using eLpNorm_le_of_ae_bound (p := ∞) hcont.aestronglyMeasurable
    (Eventually.of_forall (norm_bochnerFourier_real_le φ))

/-- $L^1(\mathbb{R}, \mathbb{R})$ specialization of `norm_bochnerFourier_real_le`: for
$K \in L^1(\mathbb{R}, \mathbb{R})$, $|\widehat{K}(p)| \le (2\pi)^{-1/2} \|K\|_{L^1}$. -/
theorem norm_bochnerFourier_ofReal_l1_le (K : Lp ℝ 1 (volume : Measure ℝ)) (p : ℝ) :
    ‖bochnerFourier (fun x ↦ ((K : ℝ → ℝ) x : ℂ)) p‖ ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * ‖K‖ := by
  refine (norm_bochnerFourier_real_le _ p).trans_eq ?_
  rw [L1.norm_eq_integral_norm]
  exact congrArg _ (integral_congr_ae (Eventually.of_forall fun _ ↦ Complex.norm_real _))

/-- Pointwise almost-everywhere relation between `Lp.bochnerPlancherelEquivReal ℂ` and the
cycle-frequency $L^2$ Fourier transform `𝓕`:
$(\widehat{u})(p) = (2\pi)^{-1/2} (\mathcal{F} u)(p / (2\pi))$ a.e. -/
theorem coeFn_bochnerPlancherelEquivReal_eq_fourier (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (Lp.bochnerPlancherelEquivReal ℂ u : ℝ → ℂ) =ᵐ[volume]
      fun p : ℝ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        ((𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) (p / (2 * Real.pi)) := by
  have hc : (2 * Real.pi : ℝ)⁻¹ ≠ 0 := by positivity [Real.pi_pos]
  rw [Lp.bochnerPlancherelEquivReal_def, Lp.bochnerPlancherelEquiv_def,
    LinearIsometryEquiv.trans_apply]
  filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (E := ℝ) (H := ℂ) (2 * Real.pi)⁻¹ hc
    (𝓕 u : Lp ℂ 2 (volume : Measure ℝ))] with p hp
  change (Lp.dilateLinearIsometryEquiv ℝ ℂ (2 * Real.pi)⁻¹ hc
    (𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) p = _
  rw [hp, abs_inv_two_pi_rpow_finrank_div_two, Complex.real_smul, Complex.ofReal_inv,
    smul_eq_mul, mul_comm (2 * Real.pi)⁻¹, ← div_eq_mul_inv]

/-- Pointwise almost-everywhere formula for `𝓕 ((Lp.bochnerPlancherelEquivReal ℂ).symm g)`:
$(\mathcal{F}(\mathcal{U}^{-1} g))(\xi) = \sqrt{2\pi}\,g(2\pi\xi)$ a.e. -/
theorem coeFn_fourier_bochnerPlancherelEquivReal_symm (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ((𝓕 ((Lp.bochnerPlancherelEquivReal ℂ).symm g) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ)
      =ᵐ[volume]
      fun ξ : ℝ ↦ (Real.sqrt (2 * Real.pi) : ℂ) * (g : ℝ → ℂ) (2 * Real.pi * ξ) := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity [Real.pi_pos]
  have hsymm : (𝓕 ((Lp.bochnerPlancherelEquivReal ℂ).symm g) : Lp ℂ 2 (volume : Measure ℝ)) =
      Lp.dilateLinearIsometryEquiv ℝ ℂ (2 * Real.pi) h2pi g := by
    have hc : (2 * Real.pi : ℝ)⁻¹ ≠ 0 := inv_ne_zero h2pi
    rw [Lp.bochnerPlancherelEquivReal_def, Lp.bochnerPlancherelEquiv_def]
    change (Lp.fourierTransformₗᵢ ℝ ℂ)
        ((Lp.fourierTransformₗᵢ ℝ ℂ).symm
          ((Lp.dilateLinearIsometryEquiv ℝ ℂ (2 * Real.pi)⁻¹ hc).symm g)) = _
    rw [(Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply, Lp.dilateLinearIsometryEquiv_symm]
    simp only [inv_inv]
  rw [hsymm]
  filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (E := ℝ) (H := ℂ) (2 * Real.pi) h2pi g]
    with ξ hξ
  rw [hξ, abs_two_pi_rpow_finrank_div_two, Complex.real_smul, smul_eq_mul]

/-- Equivalence between $L^2(\mathbb{R}, \mathbb{C})$ membership after multiplication by $m(p)$ on
the angular Fourier side `Lp.bochnerPlancherelEquivReal ℂ` and after multiplication by
$m(2\pi\xi)$ on the cycle Fourier side `𝓕`. -/
theorem memLp_bochnerPlancherelEquivReal_iff_fourier (m : ℝ → ℂ)
    (v : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun p : ℝ ↦ m p * (Lp.bochnerPlancherelEquivReal ℂ v : ℝ → ℂ) p)
        2 (volume : Measure ℝ) ↔
      MemLp (fun ξ : ℝ ↦ m (2 * Real.pi * ξ) *
        ((𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ) 2 (volume : Measure ℝ) := by
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity [Real.pi_pos]
  have hsqrt_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  constructor
  · intro hp
    refine (Lp.memLp (Lp.dilateLinearIsometryEquiv ℝ ℂ (2 * Real.pi) hpos.ne' (hp.toLp _))).ae_eq ?_
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hpos.ne'
    filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (E := ℝ) (H := ℂ) (2 * Real.pi) hpos.ne'
        (hp.toLp _), hqmp.ae_eq_comp hp.coeFn_toLp,
      hqmp.ae_eq_comp (coeFn_bochnerPlancherelEquivReal_eq_fourier v)] with ξ h1 h2 h3
    dsimp only [Function.comp_apply] at h2 h3
    rw [smul_eq_mul] at h1 h2 h3
    rw [h1, abs_two_pi_rpow_finrank_div_two, Complex.real_smul, h2, h3,
      mul_div_cancel_left₀ ξ hpos.ne']
    field_simp [hsqrt_ne]
  · intro hξ
    have hc : (2 * Real.pi : ℝ)⁻¹ ≠ 0 := inv_ne_zero hpos.ne'
    refine (Lp.memLp (Lp.dilateLinearIsometryEquiv ℝ ℂ (2 * Real.pi)⁻¹ hc (hξ.toLp _))).ae_eq ?_
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc
    filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (E := ℝ) (H := ℂ) (2 * Real.pi)⁻¹ hc
        (hξ.toLp _), hqmp.ae_eq_comp hξ.coeFn_toLp,
      coeFn_bochnerPlancherelEquivReal_eq_fourier v] with p h1 h2 h3
    dsimp only [Function.comp_apply] at h2
    rw [smul_eq_mul] at h1 h2
    have hmul : 2 * Real.pi * ((2 * Real.pi)⁻¹ * p) = p := mul_inv_cancel_left₀ hpos.ne' p
    have hdiv : (2 * Real.pi)⁻¹ * p = p / (2 * Real.pi) := by rw [div_eq_mul_inv, mul_comm]
    rw [h1, abs_inv_two_pi_rpow_finrank_div_two, Complex.real_smul, Complex.ofReal_inv, h2, hmul,
      hdiv, h3]
    ring

/-- Angular Fourier convolution theorem on $\mathbb{R}$: for $K \in L^1(\mathbb{R}, \mathbb{R})$
and $G \in L^2(\mathbb{R}, \mathbb{R})$,
$(\mathcal{K} * G)\widehat{\;}(p) = \sqrt{2\pi}\,\widehat{\mathcal{K}}(p)\,\widehat{G}(p)$
almost everywhere for `Lp.bochnerPlancherelEquivReal ℂ` and `bochnerFourier`. -/
theorem bochnerPlancherelEquivReal_convolutionLp_real (K : Lp ℝ 1 (volume : Measure ℝ))
    (G : Lp ℝ 2 (volume : Measure ℝ)) :
    (Lp.bochnerPlancherelEquivReal ℂ (Lp.ofRealL2CLM volume
        (TauCeti.convolutionLp (p := 2) ENNReal.ofNat_ne_top (K : ℝ → ℝ) volume G)) : ℝ → ℂ)
      =ᵐ[volume]
      fun p : ℝ ↦ (Real.sqrt (2 * Real.pi) : ℂ) *
        bochnerFourier (fun x ↦ ((K : ℝ → ℝ) x : ℂ)) p *
        (Lp.bochnerPlancherelEquivReal ℂ (Lp.ofRealL2CLM volume G) : ℝ → ℂ) p := by
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity [Real.pi_pos]
  have hsqrt_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hpos.ne')
  filter_upwards [coeFn_bochnerPlancherelEquivReal_eq_fourier
      (Lp.ofRealL2CLM volume
        (TauCeti.convolutionLp (p := 2) ENNReal.ofNat_ne_top (K : ℝ → ℝ) volume G)),
    coeFn_bochnerPlancherelEquivReal_eq_fourier (Lp.ofRealL2CLM volume G),
    hqmp.ae_eq_comp (Lp.fourier_convolutionLp_real (L1.integrable_coeFn K) G)]
    with p h1 h2 h3
  dsimp only [Function.comp_apply] at h3
  rw [smul_eq_mul, mul_comm (2 * Real.pi)⁻¹, ← div_eq_mul_inv] at h3
  rw [h1, h3, h2, bochnerFourier_real_eq_fourier]
  field_simp [hsqrt_ne]

/-! ### 2. Drift-Logarithmic Symbol $\lambda_{a,b}(p)$ and Sharp Lower Bound $C_{a,b}$ -/

/-- Angular Fourier symbol $\lambda_{a,b}(p) = \ln(|p|/e^a) - i b p$ of the operator
$L_{a,b} = \frac{1}{2}\ln(-d^2/dx^2) - b \frac{d}{dx} - a$ on $L^2(\mathbb{R})$. -/
def driftLogSymbol (a b p : ℝ) : ℂ :=
  (Real.log (|p| / Real.exp a) : ℂ) - Complex.I * (b : ℂ) * (p : ℂ)

/-- Definitional unfolding of `driftLogSymbol`. -/
theorem driftLogSymbol_def (a b p : ℝ) :
    driftLogSymbol a b p =
      (Real.log (|p| / Real.exp a) : ℂ) - Complex.I * (b : ℂ) * (p : ℂ) := by rfl

@[simp, grind =]
theorem driftLogSymbol_zero (a b : ℝ) : driftLogSymbol a b 0 = 0 := by simp [driftLogSymbol]

@[simp]
theorem driftLogSymbol_re (a b p : ℝ) :
    (driftLogSymbol a b p).re = Real.log (|p| / Real.exp a) := by simp [driftLogSymbol]

@[simp]
theorem driftLogSymbol_im (a b p : ℝ) :
    (driftLogSymbol a b p).im = -(b * p) := by simp [driftLogSymbol]

/-- Hermitian conjugation symmetry $\lambda_{a,b}(-p) = \overline{\lambda_{a,b}(p)}$. -/
@[simp, grind =]
theorem driftLogSymbol_neg (a b p : ℝ) :
    driftLogSymbol a b (-p) = star (driftLogSymbol a b p) := by
  apply Complex.ext <;> simp [driftLogSymbol]

/-- Relation between `driftLogSymbol` at angular frequency $p = 2\pi\xi$ and `logLaplacianSymbol`
for $\xi \ne 0$. -/
theorem driftLogSymbol_two_pi_mul (a b : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    driftLogSymbol a b (2 * Real.pi * ξ) =
      (((1 / 2 : ℝ) * logLaplacianSymbol ξ - a : ℝ) : ℂ) -
        2 * Real.pi * Complex.I * (b : ℂ) * (ξ : ℂ) := by
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity [Real.pi_pos]
  have hne : 2 * Real.pi * |ξ| ≠ 0 := mul_ne_zero hpos.ne' (abs_ne_zero.mpr hξ)
  rw [driftLogSymbol_def, logLaplacianSymbol_apply, Real.norm_eq_abs, abs_mul, abs_of_pos hpos,
    Real.log_div hne (Real.exp_ne_zero a), Real.log_exp]
  push_cast; ring

/-- `driftLogSymbol a b` is continuous away from $0$. -/
theorem continuousOn_driftLogSymbol (a b : ℝ) :
    ContinuousOn (driftLogSymbol a b) ({0}ᶜ) := by
  refine ContinuousOn.sub ?_ (by fun_prop)
  refine Complex.continuous_ofReal.comp_continuousOn ?_
  refine ContinuousOn.log (continuous_abs.div_const _).continuousOn fun _ hp ↦ ?_
  exact div_ne_zero (abs_ne_zero.mpr hp) (Real.exp_ne_zero a)

/-- `driftLogSymbol a b` is Borel measurable on $\mathbb{R}$. -/
@[fun_prop]
theorem measurable_driftLogSymbol (a b : ℝ) : Measurable (driftLogSymbol a b) := by
  unfold driftLogSymbol; fun_prop

/-- Explicit modulus formula $|\lambda_{a,b}(p)| = \sqrt{\ln^2(|p|/e^a) + b^2 p^2}$. -/
theorem norm_driftLogSymbol (a b p : ℝ) :
    ‖driftLogSymbol a b p‖ =
      Real.sqrt ((Real.log (|p| / Real.exp a)) ^ 2 + b ^ 2 * p ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply, driftLogSymbol_re, driftLogSymbol_im]
  congr 1; ring

/-- Sharp spectral lower bound $C_{a,b} := \inf_{p \ne 0} |\lambda_{a,b}(p)|$. -/
def driftLogLowerBound (a b : ℝ) : ℝ :=
  sInf ((fun p : ℝ ↦ ‖driftLogSymbol a b p‖) '' ({0}ᶜ))

/-- Definitional unfolding of `driftLogLowerBound`. -/
theorem driftLogLowerBound_def (a b : ℝ) :
    driftLogLowerBound a b = sInf ((fun p : ℝ ↦ ‖driftLogSymbol a b p‖) '' ({0}ᶜ)) := by rfl

/-- Explicit positive lower estimate $\min(\ln 2, |b| e^a / 2) \le C_{a,b}$. -/
theorem min_le_driftLogLowerBound (a b : ℝ) :
    min (Real.log 2) (|b| * Real.exp a / 2) ≤ driftLogLowerBound a b := by
  rw [driftLogLowerBound_def]
  refine le_csInf ⟨‖driftLogSymbol a b 1‖, 1, one_ne_zero, rfl⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  have hp_pos : 0 < |p| := abs_pos.mpr hp
  rcases le_or_gt |p| (Real.exp a / 2) with hle | hgt
  · have hdiv_pos : 0 < |p| / Real.exp a := div_pos hp_pos (Real.exp_pos a)
    have hdiv_le : |p| / Real.exp a ≤ 2⁻¹ := by rw [div_le_iff₀ (Real.exp_pos a)]; linarith
    have hlog_le : Real.log (|p| / Real.exp a) ≤ -Real.log 2 := by
      simpa only [Real.log_inv] using Real.log_le_log hdiv_pos hdiv_le
    have hre : Real.log 2 ≤ |(driftLogSymbol a b p).re| := by
      rw [driftLogSymbol_re, abs_of_nonpos (by linarith [Real.log_pos one_lt_two])]; linarith
    exact (min_le_left _ _).trans (hre.trans (Complex.abs_re_le_norm _))
  · have him : |b| * Real.exp a / 2 ≤ |(driftLogSymbol a b p).im| := by
      rw [driftLogSymbol_im, abs_neg, abs_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (le_of_lt hgt) (abs_nonneg b)
    exact (min_le_right _ _).trans (him.trans (Complex.abs_im_le_norm _))

/-- When $b \ne 0$, the uniform spectral lower bound $C_{a,b}$ is strictly positive. -/
theorem driftLogLowerBound_pos {a b : ℝ} (hb : b ≠ 0) :
    0 < driftLogLowerBound a b := by
  exact lt_of_lt_of_le
    (lt_min (Real.log_pos one_lt_two) (by positivity [abs_pos.mpr hb, Real.exp_pos a]))
    (min_le_driftLogLowerBound a b)

/-- Pointwise spectral lower bound $C_{a,b} \le |\lambda_{a,b}(p)|$ for every $p \ne 0$. -/
theorem driftLogLowerBound_le {a b p : ℝ} (hp : p ≠ 0) :
    driftLogLowerBound a b ≤ ‖driftLogSymbol a b p‖ := by
  rw [driftLogLowerBound_def]
  exact csInf_le ⟨0, by rintro _ ⟨q, _, rfl⟩; exact norm_nonneg _⟩ ⟨p, hp, rfl⟩

/-- Almost-everywhere spectral lower bound $C_{a,b} \le |\lambda_{a,b}(p)|$ on $\mathbb{R}$. -/
theorem ae_driftLogLowerBound_le (a b : ℝ) :
    ∀ᵐ p ∂(volume : Measure ℝ), driftLogLowerBound a b ≤ ‖driftLogSymbol a b p‖ := by
  have hae : ∀ᵐ p : ℝ ∂(volume : Measure ℝ), p ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hae] with _ hp
  exact driftLogLowerBound_le hp

end Papers.arxiv_2404_09019

end
