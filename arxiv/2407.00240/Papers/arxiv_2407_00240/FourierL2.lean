module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Rebecca Morrison and Estelle Basor, "Exact mean and covariance formulas after diagonal
   transformations of a multivariate normal", arXiv:2407.00240 (v1),
   https://arxiv.org/abs/2407.00240v1. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Fourier.PaleyWienerEntire
public import Papers.arxiv_2407_00240.Defs
public import Papers.arxiv_2407_00240.GaussianHermiteTransform
public import Papers.arxiv_2407_00240.IntegralFormulas

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 4.1 (`L²` Carrier): Plancherel Covariance Formula and Real-Valuedness of `F^*_{kj}`

This module establishes the genuine `L²(ℝ)` Fourier transform representation of the transformed
Gaussian covariance `(\ref{tau.fint})` (`paper.tex`, lines 562–573) with **zero `L¹` assumption**
on either `f_i, f_j` or their `L²(ℝ)` inverse Fourier transforms `g_i, g_j`:

1. **`L²` bridges** (`memLp_two_of_integrable_of_norm_le`,
   `angularFourierL2_of_integrable_of_norm_le`,
   `angularFourierL2_of_integrable_of_angularInvFourier_ae`): connect `L¹ ∩ L^∞` transforms and
   `L¹ ∩ L²` functions (such as `χ_{[-1,1]}` whose inverse transform `2 sin y / y` lies in
   `L²(ℝ) \ L¹(ℝ)`) to the unitary Plancherel equivalence `angularFourierL2`.
2. **Section 4.1 Equation `(\ref{tau.fint})` on `L²(ℝ)`**
   (`transformedCovPair_eq_fourier_integral`):
   for `f_1, f_2 ∈ L²(ℝ)` with `angularFourierL2 (hg_m.toLp g_m) = hf_m.toLp f_m` and
   `0 < S i i * S j j - S i j ^ 2`, `τ_{ij}` equals the 2D Gaussian-Fourier integral of `g_1, g_2`.
3. **Real-valuedness of `F^*_{kj}(x)` for `x > 0`** (`fourierFStar_im_eq_zero_of_pos`):
   `(fourierFStar k g x).im = 0` whenever `f : ℝ → ℝ` in `L²(ℝ)` has `L²(ℝ)` inverse transform `g`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators FourierTransform NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2407_00240

/-- Any `g ∈ L¹(ℝ, ℂ)` bounded by `N ≥ 0` belongs to `L²(ℝ, ℂ)`. -/
theorem memLp_two_of_integrable_of_norm_le {g : ℝ → ℂ} (hg_int : Integrable g volume)
    {N : ℝ} (hN : 0 ≤ N) (hg_bd : ∀ y : ℝ, ‖g y‖ ≤ N) :
    MemLp g 2 volume := by
  have _ := hN
  refine (memLp_two_iff_integrable_sq_norm hg_int.aestronglyMeasurable).mpr ?_
  refine (hg_int.norm.const_mul N).mono'
    (hg_int.aestronglyMeasurable.norm.pow 2) (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hg_bd y) (norm_nonneg _)

/-- Bridge from `L¹(ℝ, ℂ) ∩ L^∞(ℝ, ℂ)` pointwise `angularFourierScaled g = f` to the `L²(ℝ)`
Plancherel carrier `angularFourierL2 (hg.toLp g) = hf.toLp f`. -/
theorem angularFourierL2_of_integrable_of_norm_le {g : ℝ → ℂ} (hg_int : Integrable g volume)
    {N : ℝ} (hN : 0 ≤ N) (hg_bd : ∀ y : ℝ, ‖g y‖ ≤ N)
    {f : ℝ → ℝ} (hf_eq : ∀ x : ℝ, angularFourierScaled g x = (f x : ℂ)) :
    ∃ (hf : MemLp (fun x : ℝ ↦ (f x : ℂ)) 2 volume) (hg : MemLp g 2 volume),
      angularFourierL2 (hg.toLp g) = hf.toLp (fun x : ℝ ↦ (f x : ℂ)) := by
  have hg : MemLp g 2 volume := memLp_two_of_integrable_of_norm_le hg_int hN hg_bd
  let L : Lp ℂ 2 (volume : Measure ℝ) := angularFourierL2 (hg.toLp g)
  have hae : (L : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ (f x : ℂ) :=
    (coeFn_angularFourierL2_toLp hg_int hg).trans (.of_forall hf_eq)
  have hf : MemLp (fun x : ℝ ↦ (f x : ℂ)) 2 volume := (Lp.memLp L).ae_eq hae
  exact ⟨hf, hg, Lp.ext (hae.trans hf.coeFn_toLp.symm)⟩

/-- Pointwise relation on `ℝ` between `angularInvFourier` and `angularFourierScaled`:
`angularInvFourier F (y : ℂ) = 2π · angularFourierScaled F (-y)`. -/
theorem angularInvFourier_ofReal_eq_two_pi_mul_angularFourierScaled_neg (F : ℝ → ℂ) (y : ℝ) :
    angularInvFourier F (y : ℂ) = (2 * (Real.pi : ℂ)) * angularFourierScaled F (-y) := by
  rw [angularInvFourier_apply, angularFourierScaled_apply, ← mul_assoc,
    mul_inv_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)),
    one_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  congr 2
  push_cast
  ring

/-- Bridge from `f ∈ L¹(ℝ) ∩ L²(ℝ)` with a.e. inverse transform `angularInvFourier f = g` to the
`L²(ℝ)` Plancherel carrier `angularFourierL2 (hg.toLp g) = hf.toLp f` (accommodating discontinuous
`f` whose inverse transform `g` lies in `L²(ℝ) \ L¹(ℝ)`, such as `χ_{[-1,1]}`). -/
theorem angularFourierL2_of_integrable_of_angularInvFourier_ae {f : ℝ → ℝ}
    (hf_int : Integrable f volume) (hf₂ : MemLp (fun x : ℝ ↦ (f x : ℂ)) 2 volume)
    {g : ℝ → ℂ}
    (hinv : ∀ᵐ (y : ℝ) ∂volume, angularInvFourier (fun x : ℝ ↦ (f x : ℂ)) (y : ℂ) = g y) :
    ∃ hg : MemLp g 2 volume,
      angularFourierL2 (hg.toLp g) = hf₂.toLp (fun x : ℝ ↦ (f x : ℂ)) := by
  let G : Lp ℂ 2 (volume : Measure ℝ) := angularFourierL2.symm (hf₂.toLp (fun x : ℝ ↦ (f x : ℂ)))
  have hae : (G : ℝ → ℂ) =ᵐ[volume] g :=
    (coeFn_angularFourierL2_symm_toLp hf_int.ofReal hf₂).trans hinv
  have hg : MemLp g 2 volume := (Lp.memLp G).ae_eq hae
  have hto : hg.toLp g = G := Lp.ext (hg.coeFn_toLp.trans hae.symm)
  exact ⟨hg, by rw [hto, angularFourierL2.apply_symm_apply]⟩

private lemma angularFourierScaled_gaussianPDF_shift {v : ℝ} (hv : 0 < v) (t y : ℝ) :
    angularFourierScaled
        (fun x : ℝ ↦
          ((1 / Real.sqrt (2 * Real.pi * v) *
            Real.exp (-((x - t) ^ 2 / (2 * v))) : ℝ) : ℂ)) y =
      (2 * (Real.pi : ℂ))⁻¹ *
        Complex.exp (-((y : ℂ) ^ 2 * (v : ℂ) / 2)) *
        Complex.exp (-Complex.I * (y : ℂ) * (t : ℂ)) := by
  rw [angularFourierScaled_apply]
  have hshift := integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun u : ℝ ↦
      ((1 / Real.sqrt (2 * Real.pi * v) *
        Real.exp (-(u ^ 2 / (2 * v))) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (y : ℂ) * (((u + t : ℝ) : ℂ)))) (-t)
  have hshift_eq : (∫ x : ℝ,
        ((1 / Real.sqrt (2 * Real.pi * v) *
          Real.exp (-((x - t) ^ 2 / (2 * v))) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (y : ℂ) * (x : ℂ))) =
      Complex.exp (-Complex.I * (y : ℂ) * (t : ℂ)) *
        ((1 / Real.sqrt (2 * Real.pi * v) : ℝ) : ℂ) *
        ∫ u : ℝ, Complex.exp (-(((1 / (2 * v) : ℝ) : ℂ)) * (u : ℂ) ^ 2 +
          (-Complex.I * (y : ℂ)) * (u : ℂ) + 0) := by
    have h1 : (∫ x : ℝ,
          ((1 / Real.sqrt (2 * Real.pi * v) *
            Real.exp (-((x - t) ^ 2 / (2 * v))) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (y : ℂ) * (x : ℂ))) =
        ∫ u : ℝ,
          ((1 / Real.sqrt (2 * Real.pi * v) *
            Real.exp (-(u ^ 2 / (2 * v))) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (y : ℂ) * (((u + t : ℝ) : ℂ))) := by
      rw [← hshift]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      have hx1 : x + -t = x - t := by ring
      have hx2 : x + -t + t = x := by ring
      rw [hx2, hx1]
    rw [h1, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    rw [Complex.ofReal_mul, Complex.ofReal_exp, add_zero]
    have hexp_u : Complex.exp (-Complex.I * (y : ℂ) * (((u + t : ℝ) : ℂ))) =
        Complex.exp (-Complex.I * (y : ℂ) * (t : ℂ)) *
          Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp_g : Complex.exp (((-(u ^ 2 / (2 * v)) : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)) =
        Complex.exp (-(((1 / (2 * v) : ℝ) : ℂ)) * (u : ℂ) ^ 2 +
          (-Complex.I * (y : ℂ)) * (u : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc ((1 / Real.sqrt (2 * Real.pi * v) : ℝ) : ℂ) *
          Complex.exp (((-(u ^ 2 / (2 * v)) : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (y : ℂ) * (((u + t : ℝ) : ℂ)))
        = (Complex.exp (-Complex.I * (y : ℂ) * (t : ℂ)) *
            ((1 / Real.sqrt (2 * Real.pi * v) : ℝ) : ℂ)) *
              (Complex.exp (((-(u ^ 2 / (2 * v)) : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ))) := by
          rw [hexp_u]; ring
      _ = _ := by rw [hexp_g]
  have hb : (-(((1 / (2 * v) : ℝ) : ℂ))).re < 0 := by
    simpa using hv
  rw [hshift_eq, integral_cexp_quadratic hb (-Complex.I * (y : ℂ)) 0, neg_neg, zero_sub]
  have hpi_v : ((Real.pi : ℂ) / (((1 / (2 * v) : ℝ) : ℂ))) ^ ((1 : ℂ) / 2) =
      ((Real.sqrt (2 * Real.pi * v) : ℝ) : ℂ) := by
    have hdiv : ((Real.pi : ℂ) / (((1 / (2 * v) : ℝ) : ℂ))) =
        (((2 * Real.pi * v : ℝ) : ℂ)) := by
      push_cast; field_simp [hv.ne']
    rw [hdiv, show ((1 : ℂ) / 2) = (((1 / 2 : ℝ) : ℂ)) by norm_num,
      ← Complex.ofReal_cpow (by positivity : 0 ≤ 2 * Real.pi * v),
      ← Real.sqrt_eq_rpow]
  have hexp_y : Complex.exp (-((-Complex.I * (y : ℂ)) ^ 2 /
        (4 * -(((1 / (2 * v) : ℝ) : ℂ))))) =
      Complex.exp (-((y : ℂ) ^ 2 * (v : ℂ) / 2)) := by
    congr 1
    have hi2 : (-Complex.I * (y : ℂ)) ^ 2 = -((y : ℂ) ^ 2) := by
      calc (-Complex.I * (y : ℂ)) ^ 2 = Complex.I ^ 2 * (y : ℂ) ^ 2 := by ring
        _ = -((y : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
    rw [hi2]
    push_cast
    field_simp [hv.ne']
    ring
  have hsq_ne : ((Real.sqrt (2 * Real.pi * v) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [hpi_v, hexp_y]
  push_cast
  field_simp [hsq_ne, Real.pi_ne_zero]

private lemma integrable_gaussianPDF_shift_complex {v : ℝ} (hv : 0 < v) (t : ℝ) :
    Integrable
      (fun x : ℝ ↦
        ((1 / Real.sqrt (2 * Real.pi * v) *
          Real.exp (-((x - t) ^ 2 / (2 * v))) : ℝ) : ℂ)) volume := by
  have hr : Integrable
      (fun x : ℝ ↦ 1 / Real.sqrt (2 * Real.pi * v) *
        Real.exp (-((x - t) ^ 2 / (2 * v)))) volume := by
    have h1 := ((_root_.integrable_exp_neg_mul_sq (by positivity : 0 < (2 * v)⁻¹)).comp_sub_right
      t).const_mul (1 / Real.sqrt (2 * Real.pi * v))
    refine h1.congr (.of_forall fun x ↦ ?_)
    dsimp only
    congr 2; ring
  exact hr.ofReal

private lemma memLp_two_gaussianPDF_shift_complex {v : ℝ} (hv : 0 < v) (t : ℝ) :
    MemLp
      (fun x : ℝ ↦
        ((1 / Real.sqrt (2 * Real.pi * v) *
          Real.exp (-((x - t) ^ 2 / (2 * v))) : ℝ) : ℂ)) 2 volume := by
  refine memLp_two_of_integrable_of_norm_le (integrable_gaussianPDF_shift_complex hv t)
    (by positivity : 0 ≤ 1 / Real.sqrt (2 * Real.pi * v)) fun x ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : 0 < 1 / Real.sqrt (2 * Real.pi * v)),
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity))))

private lemma integral_mul_gaussianPDF_shift_of_angularFourierL2
    {f : ℝ → ℝ} {g : ℝ → ℂ}
    (hf : MemLp (fun x : ℝ ↦ (f x : ℂ)) 2 volume) (hg : MemLp g 2 volume)
    (hfg : angularFourierL2 (hg.toLp g) = hf.toLp (fun x : ℝ ↦ (f x : ℂ)))
    {v : ℝ} (hv : 0 < v) (t : ℝ) :
    ((∫ x : ℝ, f x * (1 / Real.sqrt (2 * Real.pi * v) *
        Real.exp (-((x - t) ^ 2 / (2 * v)))) : ℝ) : ℂ) =
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ y : ℝ, g y * Complex.exp (-((y : ℂ) ^ 2 * (v : ℂ) / 2)) *
          Complex.exp (-Complex.I * (y : ℂ) * (t : ℂ)) := by
  let φ : ℝ → ℂ := fun x ↦
    ((1 / Real.sqrt (2 * Real.pi * v) * Real.exp (-((x - t) ^ 2 / (2 * v))) : ℝ) : ℂ)
  have hφ₁ : Integrable φ volume := integrable_gaussianPDF_shift_complex hv t
  have hφ₂ : MemLp φ 2 volume := memLp_two_gaussianPDF_shift_complex hv t
  have hcast : ((∫ x : ℝ, f x * (1 / Real.sqrt (2 * Real.pi * v) *
        Real.exp (-((x - t) ^ 2 / (2 * v)))) : ℝ) : ℂ) =
      ∫ x : ℝ, (f x : ℂ) * φ x := by
    rw [← RCLike.ofReal_eq_complex_ofReal, ← integral_ofReal]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [φ, RCLike.ofReal_eq_complex_ofReal]
    rw [Complex.ofReal_mul]
  rw [hcast, integral_mul_eq_integral_mul_angularFourierScaled hf hg hfg hφ₁ hφ₂,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only [φ]
  rw [angularFourierScaled_gaussianPDF_shift hv t y]
  ring

private lemma memLp_two_exp_neg_mul_sq_real {a : ℝ} (ha : 0 < a) :
    MemLp (fun y : ℝ ↦ Real.exp (-a * y ^ 2)) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr ?_
  refine (_root_.integrable_exp_neg_mul_sq (by positivity : 0 < 2 * a)).congr
    (.of_forall fun y ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, sq_abs, ← Real.exp_nat_mul]
  congr 1; push_cast; ring

/-- **Section 4.1 Equation `(\ref{tau.fint})` on `L²(ℝ)`** (`paper.tex`, lines 562–573):
for `f_i, f_j ∈ L²(ℝ)` with `L²(ℝ)` inverse Fourier transforms `g_i, g_j`
(`angularFourierL2 (hg_m.toLp g_m) = hf_m.toLp f_m`, with zero `L¹` assumption on `g_i, g_j` or
`f_i, f_j`) and `0 < σ_{ii} σ_{jj} - σ_{ij}^2`,
`τ_{ij} = (4π^2)⁻¹ ∬ g_i(y) g_j(z) (e^{-y z σ_{ij}} - 1) e^{-(y^2 σ_{ii} + z^2 σ_{jj})/2} dy dz`. -/
theorem transformedCovPair_eq_fourier_integral {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {i j : ι}
    (hdet : 0 < S i i * S j j - S i j ^ 2)
    {f₁ f₂ : ℝ → ℝ} {g₁ g₂ : ℝ → ℂ}
    (hf₁ : MemLp (fun x : ℝ ↦ (f₁ x : ℂ)) 2 volume)
    (hf₂ : MemLp (fun x : ℝ ↦ (f₂ x : ℂ)) 2 volume)
    (hg₁ : MemLp g₁ 2 volume) (hg₂ : MemLp g₂ 2 volume)
    (hfg₁ : angularFourierL2 (hg₁.toLp g₁) = hf₁.toLp (fun x : ℝ ↦ (f₁ x : ℂ)))
    (hfg₂ : angularFourierL2 (hg₂.toLp g₂) = hf₂.toLp (fun x : ℝ ↦ (f₂ x : ℂ))) :
    (transformedCovPair S i j f₁ f₂ : ℂ) =
      (4 * (Real.pi : ℂ) ^ 2)⁻¹ *
        ∫ p : ℝ × ℝ, g₁ p.1 * g₂ p.2 *
          (Complex.exp (-((p.1 : ℂ) * (p.2 : ℂ) * (S i j : ℂ))) - 1) *
          Complex.exp (-(((p.1 : ℂ) ^ 2 * (S i i : ℂ) + (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2)) := by
  have hii : 0 < S i i := by
    by_contra hle
    have h0 : S i i = 0 := le_antisymm (not_lt.mp hle) (hS.diag_nonneg (i := i))
    rw [h0, zero_mul, zero_sub] at hdet
    linarith [sq_nonneg (S i j)]
  have hjj : 0 < S j j := by
    by_contra hle
    have h0 : S j j = 0 := le_antisymm (not_lt.mp hle) (hS.diag_nonneg (i := j))
    rw [h0, mul_zero, zero_sub] at hdet
    linarith [sq_nonneg (S i j)]
  let d : ℝ := S i i * S j j - S i j ^ 2
  have hd : 0 < d := hdet
  have hf₁_gauss : HasGaussianIntegrability f₁ := HasGaussianIntegrability.of_memLp_two_ofReal hf₁
  have hf₂_gauss : HasGaussianIntegrability f₂ := HasGaussianIntegrability.of_memLp_two_ofReal hf₂
  rw [transformedCovPair_eq_iterated_integral hS hdet hf₁_gauss hf₂_gauss,
    Complex.ofReal_sub, Complex.ofReal_mul (transformedMean (S i i) f₁)]
  have hmean1 : ((transformedMean (S i i) f₁ : ℝ) : ℂ) =
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ y : ℝ, g₁ y * Complex.exp (-((y : ℂ) ^ 2 * (S i i : ℂ) / 2)) := by
    rw [transformedMean_eq_integral_gaussian hii]
    have h1 := integral_mul_gaussianPDF_shift_of_angularFourierL2 hf₁ hg₁ hfg₁ hii 0
    have hrew : (∫ x : ℝ, f₁ x * (1 / Real.sqrt (2 * Real.pi * S i i) *
          Real.exp (-((x - 0) ^ 2 / (2 * S i i))))) =
        (Real.sqrt (2 * Real.pi * S i i))⁻¹ *
          ∫ x : ℝ, f₁ x * Real.exp (-(x ^ 2) / (2 * S i i)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp [neg_div]; ring
    rw [hrew] at h1
    simpa using h1
  have hmean2 : ((transformedMean (S j j) f₂ : ℝ) : ℂ) =
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ z : ℝ, g₂ z * Complex.exp (-((z : ℂ) ^ 2 * (S j j : ℂ) / 2)) := by
    rw [transformedMean_eq_integral_gaussian hjj]
    have h1 := integral_mul_gaussianPDF_shift_of_angularFourierL2 hf₂ hg₂ hfg₂ hjj 0
    have hrew : (∫ x : ℝ, f₂ x * (1 / Real.sqrt (2 * Real.pi * S j j) *
          Real.exp (-((x - 0) ^ 2 / (2 * S j j))))) =
        (Real.sqrt (2 * Real.pi * S j j))⁻¹ *
          ∫ x : ℝ, f₂ x * Real.exp (-(x ^ 2) / (2 * S j j)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp [neg_div]; ring
    rw [hrew] at h1
    simpa using h1
  have hprod_means :
      ((transformedMean (S i i) f₁ : ℝ) : ℂ) * ((transformedMean (S j j) f₂ : ℝ) : ℂ) =
      (4 * (Real.pi : ℂ) ^ 2)⁻¹ *
        ∫ p : ℝ × ℝ, g₁ p.1 * g₂ p.2 *
          Complex.exp (-(((p.1 : ℂ) ^ 2 * (S i i : ℂ) + (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2)) := by
    rw [hmean1, hmean2]
    have hconst : ((2 * (Real.pi : ℂ))⁻¹ *
          ∫ y : ℝ, g₁ y * Complex.exp (-((y : ℂ) ^ 2 * (S i i : ℂ) / 2))) *
        ((2 * (Real.pi : ℂ))⁻¹ *
          ∫ z : ℝ, g₂ z * Complex.exp (-((z : ℂ) ^ 2 * (S j j : ℂ) / 2))) =
        (4 * (Real.pi : ℂ) ^ 2)⁻¹ *
          ((∫ y : ℝ, g₁ y * Complex.exp (-((y : ℂ) ^ 2 * (S i i : ℂ) / 2))) *
            (∫ z : ℝ, g₂ z * Complex.exp (-((z : ℂ) ^ 2 * (S j j : ℂ) / 2)))) := by ring
    rw [hconst, ← integral_prod_mul (μ := volume) (ν := volume), Measure.volume_eq_prod ℝ ℝ]
    congr 1
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only
    calc g₁ p.1 * Complex.exp (-((p.1 : ℂ) ^ 2 * (S i i : ℂ) / 2)) *
          (g₂ p.2 * Complex.exp (-((p.2 : ℂ) ^ 2 * (S j j : ℂ) / 2)))
        = g₁ p.1 * g₂ p.2 *
            (Complex.exp (-((p.1 : ℂ) ^ 2 * (S i i : ℂ) / 2)) *
              Complex.exp (-((p.2 : ℂ) ^ 2 * (S j j : ℂ) / 2))) := by ring
      _ = g₁ p.1 * g₂ p.2 *
            Complex.exp (-(((p.1 : ℂ) ^ 2 * (S i i : ℂ) + (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2)) := by
            rw [← Complex.exp_add]; congr 2; ring
  let v₂ : ℝ := d / S i i
  have hv₂ : 0 < v₂ := div_pos hd hii
  have hkernel_split : ∀ x w : ℝ,
      (Real.sqrt d * (2 * Real.pi))⁻¹ *
        (f₁ x * f₂ w *
          Real.exp (-(S j j * x ^ 2) / (2 * d)) *
          Real.exp (S i j * x * w / d) *
          Real.exp (-(S i i * w ^ 2) / (2 * d))) =
      (f₁ x * (1 / Real.sqrt (2 * Real.pi * S i i) *
          Real.exp (-((x - 0) ^ 2 / (2 * S i i))))) *
        (f₂ w * (1 / Real.sqrt (2 * Real.pi * v₂) *
          Real.exp (-((w - (S i j / S i i) * x) ^ 2 / (2 * v₂))))) := fun x w ↦ by
    have hsqrt_prod : Real.sqrt (2 * Real.pi * S i i) * Real.sqrt (2 * Real.pi * v₂) =
        Real.sqrt d * (2 * Real.pi) := by
      rw [← Real.sqrt_mul (by positivity)]
      have harg : (2 * Real.pi * S i i) * (2 * Real.pi * v₂) =
          d * (2 * Real.pi) ^ 2 := by
        dsimp only [v₂]
        field_simp [hii.ne']
      rw [harg, Real.sqrt_mul hd.le, Real.sqrt_sq Real.two_pi_pos.le]
    have hexp_prod : Real.exp (-(S j j * x ^ 2) / (2 * d)) *
          Real.exp (S i j * x * w / d) *
          Real.exp (-(S i i * w ^ 2) / (2 * d)) =
        Real.exp (-((x - 0) ^ 2 / (2 * S i i))) *
          Real.exp (-((w - (S i j / S i i) * x) ^ 2 / (2 * v₂))) := by
      simp only [← Real.exp_add]
      congr 1
      dsimp only [v₂]
      field_simp [hii.ne', hd.ne']
      dsimp only [d]
      ring
    have hinv : (Real.sqrt d * (2 * Real.pi))⁻¹ =
        (1 / Real.sqrt (2 * Real.pi * S i i)) * (1 / Real.sqrt (2 * Real.pi * v₂)) := by
      rw [← hsqrt_prod, one_div, one_div, mul_inv]
    calc (Real.sqrt d * (2 * Real.pi))⁻¹ *
          (f₁ x * f₂ w *
            Real.exp (-(S j j * x ^ 2) / (2 * d)) *
            Real.exp (S i j * x * w / d) *
            Real.exp (-(S i i * w ^ 2) / (2 * d)))
        = (Real.sqrt d * (2 * Real.pi))⁻¹ * (f₁ x * f₂ w *
            (Real.exp (-(S j j * x ^ 2) / (2 * d)) *
              Real.exp (S i j * x * w / d) *
              Real.exp (-(S i i * w ^ 2) / (2 * d)))) := by ring
      _ = _ := by rw [hinv, hexp_prod]; ring
  have hint_a : Integrable (fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2 *
      Complex.exp (-(((p.1 : ℂ) ^ 2 * (S i i : ℂ) +
        2 * (p.1 : ℂ) * (p.2 : ℂ) * (S i j : ℂ) + (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2)))
      ((volume : Measure ℝ).prod volume) := by
    let α : ℝ := |S i j| / (Real.sqrt (S i i) * Real.sqrt (S j j))
    have hα_lt : α < 1 := by
      dsimp only [α]
      rw [div_lt_one (by positivity)]
      have hsq : |S i j| ^ 2 < (Real.sqrt (S i i) * Real.sqrt (S j j)) ^ 2 := by
        rw [sq_abs, mul_pow, Real.sq_sqrt hii.le, Real.sq_sqrt hjj.le]
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    have h1_int : Integrable (fun y : ℝ ↦ ‖g₁ y‖ *
        Real.exp (-((1 - α) * S i i / 2) * y ^ 2)) volume :=
      hg₁.norm.integrable_mul (memLp_two_exp_neg_mul_sq_real (by
        have : 0 < 1 - α := sub_pos.mpr hα_lt; positivity))
    have h2_int : Integrable (fun z : ℝ ↦ ‖g₂ z‖ *
        Real.exp (-((1 - α) * S j j / 2) * z ^ 2)) volume :=
      hg₂.norm.integrable_mul (memLp_two_exp_neg_mul_sq_real (by
        have : 0 < 1 - α := sub_pos.mpr hα_lt; positivity))
    refine (h1_int.mul_prod h2_int).mono'
      (((hg₁.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).mul
        (hg₂.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)).mul (by fun_prop)) (.of_forall fun p ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_exp]
    have hre : (-(((p.1 : ℂ) ^ 2 * (S i i : ℂ) +
        2 * (p.1 : ℂ) * (p.2 : ℂ) * (S i j : ℂ) + (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2)).re =
        -((p.1 ^ 2 * S i i + 2 * p.1 * p.2 * S i j + p.2 ^ 2 * S j j) / 2) := by
      norm_cast
    rw [hre]
    have hquad_ge : (1 - α) * (S i i * p.1 ^ 2 + S j j * p.2 ^ 2) ≤
        p.1 ^ 2 * S i i + 2 * p.1 * p.2 * S i j + p.2 ^ 2 * S j j := by
      have hamgm : 2 * (Real.sqrt (S i i) * |p.1|) * (Real.sqrt (S j j) * |p.2|) ≤
          S i i * p.1 ^ 2 + S j j * p.2 ^ 2 := by
        have hsq : 0 ≤ (Real.sqrt (S i i) * |p.1| - Real.sqrt (S j j) * |p.2|) ^ 2 := sq_nonneg _
        have hs1 : (Real.sqrt (S i i) * |p.1|) ^ 2 = S i i * p.1 ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hii.le, sq_abs]
        have hs2 : (Real.sqrt (S j j) * |p.2|) ^ 2 = S j j * p.2 ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hjj.le, sq_abs]
        linarith
      have hprod_le : -(2 * p.1 * p.2 * S i j) ≤
          2 * |S i j| * |p.1| * |p.2| := by
        have habs := neg_le_abs (2 * p.1 * p.2 * S i j)
        rw [abs_mul, abs_mul, abs_mul, Nat.abs_ofNat] at habs
        linarith
      have hα_mul : 2 * |S i j| * |p.1| * |p.2| =
          α * (2 * (Real.sqrt (S i i) * |p.1|) * (Real.sqrt (S j j) * |p.2|)) := by
        dsimp only [α]
        field_simp [(Real.sqrt_pos.mpr hii).ne', (Real.sqrt_pos.mpr hjj).ne']
      have hα_nn : 0 ≤ α := by dsimp only [α]; positivity
      nlinarith [mul_le_mul_of_nonneg_left hamgm hα_nn]
    have hexp_le : Real.exp (-((p.1 ^ 2 * S i i + 2 * p.1 * p.2 * S i j + p.2 ^ 2 * S j j) / 2)) ≤
        Real.exp (-((1 - α) * S i i / 2) * p.1 ^ 2) *
          Real.exp (-((1 - α) * S j j / 2) * p.2 ^ 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc ‖g₁ p.1‖ * ‖g₂ p.2‖ *
          Real.exp (-((p.1 ^ 2 * S i i + 2 * p.1 * p.2 * S i j + p.2 ^ 2 * S j j) / 2))
        ≤ ‖g₁ p.1‖ * ‖g₂ p.2‖ *
            (Real.exp (-((1 - α) * S i i / 2) * p.1 ^ 2) *
              Real.exp (-((1 - α) * S j j / 2) * p.2 ^ 2)) := by gcongr
      _ = (‖g₁ p.1‖ * Real.exp (-((1 - α) * S i i / 2) * p.1 ^ 2)) *
            (‖g₂ p.2‖ * Real.exp (-((1 - α) * S j j / 2) * p.2 ^ 2)) := by ring
  have hint_b : Integrable (fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2 *
      Complex.exp (-(((p.1 : ℂ) ^ 2 * (S i i : ℂ) + (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2)))
      ((volume : Measure ℝ).prod volume) := by
    have h1_int : Integrable (fun y : ℝ ↦ ‖g₁ y‖ * Real.exp (-(S i i / 2) * y ^ 2)) volume :=
      hg₁.norm.integrable_mul (memLp_two_exp_neg_mul_sq_real (half_pos hii))
    have h2_int : Integrable (fun z : ℝ ↦ ‖g₂ z‖ * Real.exp (-(S j j / 2) * z ^ 2)) volume :=
      hg₂.norm.integrable_mul (memLp_two_exp_neg_mul_sq_real (half_pos hjj))
    refine (h1_int.mul_prod h2_int).mono'
      (((hg₁.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).mul
        (hg₂.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)).mul (by fun_prop)) (.of_forall fun p ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_exp]
    have hre : (-(((p.1 : ℂ) ^ 2 * (S i i : ℂ) + (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2)).re =
        -(S i i / 2) * p.1 ^ 2 + -(S j j / 2) * p.2 ^ 2 := by
      norm_cast; ring
    rw [hre, Real.exp_add]
    exact le_of_eq (by ring)
  have hjoint : (((Real.sqrt d * (2 * Real.pi))⁻¹ *
        ∫ x : ℝ, ∫ w : ℝ, f₁ x * f₂ w *
          Real.exp (-(S j j * x ^ 2) / (2 * d)) *
          Real.exp (S i j * x * w / d) *
          Real.exp (-(S i i * w ^ 2) / (2 * d)) : ℝ) : ℂ) =
      (4 * (Real.pi : ℂ) ^ 2)⁻¹ *
        ∫ p : ℝ × ℝ, g₁ p.1 * g₂ p.2 *
          Complex.exp (-(((p.1 : ℂ) ^ 2 * (S i i : ℂ) +
            2 * (p.1 : ℂ) * (p.2 : ℂ) * (S i j : ℂ) + (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2)) := by
    have hiter_rew : (Real.sqrt d * (2 * Real.pi))⁻¹ *
          (∫ x : ℝ, ∫ w : ℝ, f₁ x * f₂ w *
            Real.exp (-(S j j * x ^ 2) / (2 * d)) *
            Real.exp (S i j * x * w / d) *
            Real.exp (-(S i i * w ^ 2) / (2 * d))) =
        ∫ x : ℝ, (f₁ x * (1 / Real.sqrt (2 * Real.pi * S i i) *
            Real.exp (-((x - 0) ^ 2 / (2 * S i i))))) *
          ∫ w : ℝ, f₂ w * (1 / Real.sqrt (2 * Real.pi * v₂) *
            Real.exp (-((w - (S i j / S i i) * x) ^ 2 / (2 * v₂)))) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun w ↦ hkernel_split x w)
    rw [hiter_rew, ← RCLike.ofReal_eq_complex_ofReal, ← integral_ofReal]
    simp only [RCLike.ofReal_eq_complex_ofReal]
    have hstep1 : (∫ x : ℝ, (((f₁ x * (1 / Real.sqrt (2 * Real.pi * S i i) *
            Real.exp (-((x - 0) ^ 2 / (2 * S i i))))) *
          ∫ w : ℝ, f₂ w * (1 / Real.sqrt (2 * Real.pi * v₂) *
            Real.exp (-((w - (S i j / S i i) * x) ^ 2 / (2 * v₂)))) : ℝ) : ℂ)) =
        (2 * (Real.pi : ℂ))⁻¹ *
          ∫ x : ℝ, ((f₁ x : ℂ) *
              ((1 / Real.sqrt (2 * Real.pi * S i i) *
                Real.exp (-((x - 0) ^ 2 / (2 * S i i))) : ℝ) : ℂ)) *
            ∫ z : ℝ, g₂ z * Complex.exp (-((z : ℂ) ^ 2 * (v₂ : ℂ) / 2)) *
              Complex.exp (-Complex.I * (z : ℂ) * (((S i j / S i i) * x : ℝ) : ℂ)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [Complex.ofReal_mul,
        integral_mul_gaussianPDF_shift_of_angularFourierL2 hf₂ hg₂ hfg₂ hv₂ ((S i j / S i i) * x),
        Complex.ofReal_mul]
      ring
    rw [hstep1]
    let M : ℝ × ℝ → ℂ := fun q ↦
      ((f₁ q.1 : ℂ) * ((1 / Real.sqrt (2 * Real.pi * S i i) *
          Real.exp (-((q.1 - 0) ^ 2 / (2 * S i i))) : ℝ) : ℂ)) *
        (g₂ q.2 * Complex.exp (-((q.2 : ℂ) ^ 2 * (v₂ : ℂ) / 2)) *
          Complex.exp (-Complex.I * (q.2 : ℂ) * (((S i j / S i i) * q.1 : ℝ) : ℂ)))
    have hM_int : Integrable M ((volume : Measure ℝ).prod volume) := by
      have hx_int : Integrable (fun x : ℝ ↦ ‖(f₁ x : ℂ)‖ *
          (1 / Real.sqrt (2 * Real.pi * S i i) * Real.exp (-((x - 0) ^ 2 / (2 * S i i)))))
          volume := by
        have hφ_l2 : MemLp (fun x : ℝ ↦ 1 / Real.sqrt (2 * Real.pi * S i i) *
            Real.exp (-((x - 0) ^ 2 / (2 * S i i)))) 2 volume := by
          refine ((memLp_two_exp_neg_mul_sq_real (by positivity : 0 < (2 * S i i)⁻¹)).const_mul
            (1 / Real.sqrt (2 * Real.pi * S i i))).congr_norm (by fun_prop)
            (.of_forall fun x ↦ ?_)
          congr 2
          ring_nf
        exact hf₁.norm.integrable_mul hφ_l2
      have hz_int : Integrable (fun z : ℝ ↦ ‖g₂ z‖ * Real.exp (-(v₂ / 2) * z ^ 2)) volume :=
        hg₂.norm.integrable_mul (memLp_two_exp_neg_mul_sq_real (half_pos hv₂))
      refine (hx_int.mul_prod hz_int).mono'
        (((hf₁.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst).mul (by fun_prop)).mul
          (((hg₂.aestronglyMeasurable.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_snd).mul (by fun_prop)).mul (by fun_prop)))
        (.of_forall fun q ↦ ?_)
      dsimp only [M]
      have hexp_i : ‖Complex.exp (-Complex.I * (q.2 : ℂ) *
          (((S i j / S i i) * q.1 : ℝ) : ℂ))‖ = 1 := by
        rw [show -Complex.I * (q.2 : ℂ) * (((S i j / S i i) * q.1 : ℝ) : ℂ) =
            (((-(q.2 * ((S i j / S i i) * q.1)) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      simp only [norm_mul, hexp_i, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 1 / Real.sqrt (2 * Real.pi * S i i)),
        abs_of_pos (Real.exp_pos _), Complex.norm_exp]
      have hre : (-((q.2 : ℂ) ^ 2 * (v₂ : ℂ) / 2)).re = -(v₂ / 2) * q.2 ^ 2 := by
        norm_cast; ring
      rw [hre]
    have hswap_xz : (∫ x : ℝ, ((f₁ x : ℂ) *
            ((1 / Real.sqrt (2 * Real.pi * S i i) *
              Real.exp (-((x - 0) ^ 2 / (2 * S i i))) : ℝ) : ℂ)) *
          ∫ z : ℝ, g₂ z * Complex.exp (-((z : ℂ) ^ 2 * (v₂ : ℂ) / 2)) *
            Complex.exp (-Complex.I * (z : ℂ) * (((S i j / S i i) * x : ℝ) : ℂ))) =
        ∫ z : ℝ, (g₂ z * Complex.exp (-((z : ℂ) ^ 2 * (v₂ : ℂ) / 2))) *
          ∫ x : ℝ, (f₁ x : ℂ) *
            (((1 / Real.sqrt (2 * Real.pi * S i i) *
              Real.exp (-((x - 0) ^ 2 / (2 * S i i))) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (z : ℂ) * (((S i j / S i i) * x : ℝ) : ℂ))) := by
      have hL : (∫ x : ℝ, ((f₁ x : ℂ) *
              ((1 / Real.sqrt (2 * Real.pi * S i i) *
                Real.exp (-((x - 0) ^ 2 / (2 * S i i))) : ℝ) : ℂ)) *
            ∫ z : ℝ, g₂ z * Complex.exp (-((z : ℂ) ^ 2 * (v₂ : ℂ) / 2)) *
              Complex.exp (-Complex.I * (z : ℂ) * (((S i j / S i i) * x : ℝ) : ℂ))) =
          ∫ q : ℝ × ℝ, M q ∂((volume : Measure ℝ).prod volume) := by
        rw [integral_prod M hM_int]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only [M]
        rw [← integral_const_mul]
      have hR : (∫ z : ℝ, (g₂ z * Complex.exp (-((z : ℂ) ^ 2 * (v₂ : ℂ) / 2))) *
            ∫ x : ℝ, (f₁ x : ℂ) *
              (((1 / Real.sqrt (2 * Real.pi * S i i) *
                Real.exp (-((x - 0) ^ 2 / (2 * S i i))) : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (z : ℂ) * (((S i j / S i i) * x : ℝ) : ℂ)))) =
          ∫ q : ℝ × ℝ, M q ∂((volume : Measure ℝ).prod volume) := by
        rw [integral_prod_symm M hM_int]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        dsimp only [M]
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        ring
      rw [hL, hR]
    rw [hswap_xz]
    have hinner_x : ∀ z : ℝ,
        (∫ x : ℝ, (f₁ x : ℂ) *
          (((1 / Real.sqrt (2 * Real.pi * S i i) *
            Real.exp (-((x - 0) ^ 2 / (2 * S i i))) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (z : ℂ) * (((S i j / S i i) * x : ℝ) : ℂ)))) =
        (2 * (Real.pi : ℂ))⁻¹ *
          ∫ y : ℝ, g₁ y *
            Complex.exp (-((((y + z * (S i j / S i i) : ℝ) : ℂ)) ^ 2 * (S i i : ℂ) / 2)) := by
      intro z
      let hz_fn : ℝ → ℂ := fun x ↦
        ((1 / Real.sqrt (2 * Real.pi * S i i) *
          Real.exp (-((x - 0) ^ 2 / (2 * S i i))) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (z : ℂ) * (((S i j / S i i) * x : ℝ) : ℂ))
      have hhz₁ : Integrable hz_fn volume := by
        refine (integrable_gaussianPDF_shift_complex hii 0).norm.mono' (by fun_prop)
          (.of_forall fun x ↦ ?_)
        dsimp only [hz_fn]
        have hexp : ‖Complex.exp (-Complex.I * (z : ℂ) *
            (((S i j / S i i) * x : ℝ) : ℂ))‖ = 1 := by
          rw [show -Complex.I * (z : ℂ) * (((S i j / S i i) * x : ℝ) : ℂ) =
              (((-(z * ((S i j / S i i) * x)) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, hexp, mul_one]
      have hhz₂ : MemLp hz_fn 2 volume := by
        refine memLp_two_of_integrable_of_norm_le hhz₁
          (by positivity : 0 ≤ 1 / Real.sqrt (2 * Real.pi * S i i)) fun x ↦ ?_
        dsimp only [hz_fn]
        have hexp : ‖Complex.exp (-Complex.I * (z : ℂ) *
            (((S i j / S i i) * x : ℝ) : ℂ))‖ = 1 := by
          rw [show -Complex.I * (z : ℂ) * (((S i j / S i i) * x : ℝ) : ℂ) =
              (((-(z * ((S i j / S i i) * x)) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, hexp, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_pos (by positivity : 0 < 1 / Real.sqrt (2 * Real.pi * S i i)),
          abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity))))
      change (∫ x : ℝ, (f₁ x : ℂ) * hz_fn x) = _
      rw [integral_mul_eq_integral_mul_angularFourierScaled hf₁ hg₁ hfg₁ hhz₁ hhz₂,
        ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [hz_fn]
      have hft_hz : angularFourierScaled hz_fn y =
          angularFourierScaled
            (fun x : ℝ ↦ ((1 / Real.sqrt (2 * Real.pi * S i i) *
              Real.exp (-((x - 0) ^ 2 / (2 * S i i))) : ℝ) : ℂ))
            (y + z * (S i j / S i i)) := by
        rw [angularFourierScaled_apply, angularFourierScaled_apply]
        congr 1
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only [hz_fn]
        rw [mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [hft_hz, angularFourierScaled_gaussianPDF_shift hii 0 (y + z * (S i j / S i i))]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      ring
    simp_rw [hinner_x]
    have h4pi : (2 * (Real.pi : ℂ))⁻¹ * (2 * (Real.pi : ℂ))⁻¹ =
        (4 * (Real.pi : ℂ) ^ 2)⁻¹ := by
      field_simp; ring
    have hpull : (2 * (Real.pi : ℂ))⁻¹ *
          (∫ z : ℝ, (g₂ z * Complex.exp (-((z : ℂ) ^ 2 * (v₂ : ℂ) / 2))) *
            ((2 * (Real.pi : ℂ))⁻¹ *
              ∫ y : ℝ, g₁ y *
                Complex.exp (-((((y + z * (S i j / S i i) : ℝ) : ℂ)) ^ 2 * (S i i : ℂ) / 2)))) =
        (4 * (Real.pi : ℂ) ^ 2)⁻¹ *
          ∫ z : ℝ, ∫ y : ℝ, g₁ y * g₂ z *
            Complex.exp (-(((y : ℂ) ^ 2 * (S i i : ℂ) +
              2 * (y : ℂ) * (z : ℂ) * (S i j : ℂ) + (z : ℂ) ^ 2 * (S j j : ℂ)) / 2)) := by
      rw [← h4pi, mul_assoc]
      congr 1
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only
      have hmove : (g₂ z * Complex.exp (-((z : ℂ) ^ 2 * (v₂ : ℂ) / 2))) *
            ((2 * (Real.pi : ℂ))⁻¹ *
              ∫ y : ℝ, g₁ y *
                Complex.exp
                  (-((((y + z * (S i j / S i i) : ℝ) : ℂ)) ^ 2 * (S i i : ℂ) / 2))) =
          (2 * (Real.pi : ℂ))⁻¹ *
            ((g₂ z * Complex.exp (-((z : ℂ) ^ 2 * (v₂ : ℂ) / 2))) *
              ∫ y : ℝ, g₁ y *
                Complex.exp
                  (-((((y + z * (S i j / S i i) : ℝ) : ℂ)) ^ 2 * (S i i : ℂ) / 2))) := by ring
      rw [hmove]
      congr 1
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      have hexp_comb : Complex.exp (-((z : ℂ) ^ 2 * (v₂ : ℂ) / 2)) *
            Complex.exp (-((((y + z * (S i j / S i i) : ℝ) : ℂ)) ^ 2 * (S i i : ℂ) / 2)) =
          Complex.exp (-(((y : ℂ) ^ 2 * (S i i : ℂ) +
            2 * (y : ℂ) * (z : ℂ) * (S i j : ℂ) + (z : ℂ) ^ 2 * (S j j : ℂ)) / 2)) := by
        rw [← Complex.exp_add]
        congr 1
        dsimp only [v₂, d]
        push_cast
        field_simp [hii.ne']
        ring
      calc (g₂ z * Complex.exp (-((z : ℂ) ^ 2 * (v₂ : ℂ) / 2))) *
            (g₁ y *
              Complex.exp (-((((y + z * (S i j / S i i) : ℝ) : ℂ)) ^ 2 * (S i i : ℂ) / 2)))
          = g₁ y * g₂ z *
              (Complex.exp (-((z : ℂ) ^ 2 * (v₂ : ℂ) / 2)) *
                Complex.exp (-((((y + z * (S i j / S i i) : ℝ) : ℂ)) ^ 2 * (S i i : ℂ) / 2))) := by
            ring
        _ = _ := by rw [hexp_comb]
    rw [hpull, Measure.volume_eq_prod ℝ ℝ, integral_prod_symm _ hint_a]
  rw [← Measure.volume_eq_prod ℝ ℝ] at hint_a hint_b
  change (((Real.sqrt d * (2 * Real.pi))⁻¹ *
      ∫ x : ℝ, ∫ w : ℝ, f₁ x * f₂ w *
        Real.exp (-(S j j * x ^ 2) / (2 * d)) *
        Real.exp (S i j * x * w / d) *
        Real.exp (-(S i i * w ^ 2) / (2 * d)) : ℝ) : ℂ) -
    ((transformedMean (S i i) f₁ : ℝ) : ℂ) * ((transformedMean (S j j) f₂ : ℝ) : ℂ) = _
  rw [hjoint, hprod_means, ← mul_sub, ← integral_sub hint_a hint_b]
  congr 1
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  have hexp_split : Complex.exp (-(((p.1 : ℂ) ^ 2 * (S i i : ℂ) +
        2 * (p.1 : ℂ) * (p.2 : ℂ) * (S i j : ℂ) + (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2)) =
      Complex.exp (-((p.1 : ℂ) * (p.2 : ℂ) * (S i j : ℂ))) *
        Complex.exp (-(((p.1 : ℂ) ^ 2 * (S i i : ℂ) + (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hexp_split]
  ring

/-- Real-valuedness `(fourierFStar k g x).im = 0` for `x > 0` whenever `f : ℝ → ℝ` in `L²(ℝ)` has
`L²(ℝ)` inverse transform `g` (`angularFourierL2 (hg.toLp g) = hf.toLp f`). -/
theorem fourierFStar_im_eq_zero_of_pos {f : ℝ → ℝ} {g : ℝ → ℂ}
    (hf : MemLp (fun t : ℝ ↦ (f t : ℂ)) 2 volume) (hg : MemLp g 2 volume)
    (hfg : angularFourierL2 (hg.toLp g) = hf.toLp (fun t : ℝ ↦ (f t : ℂ)))
    (k : ℕ) {x : ℝ} (hx : 0 < x) :
    (fourierFStar k g x).im = 0 := by
  let Ψ : ℕ → ℝ → ℂ := fun m t ↦
    (2 * (Real.pi : ℂ))⁻¹ * (-Complex.I) ^ m *
      ∫ y : ℝ, g y * (y : ℂ) ^ m * Complex.exp (-((y : ℂ) ^ 2 * (x : ℂ))) *
        Complex.exp (-Complex.I * (t : ℂ) * (y : ℂ))
  have hdom_m : ∀ r : ℕ,
      Integrable (fun y : ℝ ↦ ‖g y‖ * (|y| ^ r * Real.exp (-(x * y ^ 2)))) volume := fun r ↦ by
    have hr_l2 : MemLp (fun y : ℝ ↦ |y| ^ r * Real.exp (-(x * y ^ 2))) 2 volume := by
      refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr ?_
      have h := (_root_.integrable_rpow_mul_exp_neg_mul_sq (by positivity : 0 < 2 * x)
        (by linarith [Nat.cast_nonneg (α := ℝ) (2 * r)] : (-1 : ℝ) < ((2 * r : ℕ) : ℝ))).norm
      refine h.congr (.of_forall fun y ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, Real.rpow_natCast, abs_pow, abs_of_pos (Real.exp_pos _),
        Real.norm_eq_abs, sq_abs, mul_pow, ← pow_mul, mul_comm r 2, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    exact hg.norm.integrable_mul hr_l2
  have hΨ_deriv : ∀ (m : ℕ) (t : ℝ), HasDerivAt (Ψ m) (Ψ (m + 1) t) t := by
    intro m t
    let F : ℝ → ℝ → ℂ := fun s y ↦
      g y * (y : ℂ) ^ m * Complex.exp (-((y : ℂ) ^ 2 * (x : ℂ))) *
        Complex.exp (-Complex.I * (s : ℂ) * (y : ℂ))
    let F' : ℝ → ℝ → ℂ := fun s y ↦
      g y * (y : ℂ) ^ m * Complex.exp (-((y : ℂ) ^ 2 * (x : ℂ))) *
        (Complex.exp (-Complex.I * (s : ℂ) * (y : ℂ)) * (-Complex.I * (y : ℂ)))
    have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume :=
      Eventually.of_forall fun _ ↦
        (((hg.aestronglyMeasurable.mul (by fun_prop)).mul (by fun_prop)).mul (by fun_prop))
    have hF_int : Integrable (F t) volume := by
      refine (hdom_m m).mono'
        (((hg.aestronglyMeasurable.mul (by fun_prop)).mul (by fun_prop)).mul (by fun_prop))
        (.of_forall fun y ↦ ?_)
      dsimp only [F]
      have hexp : ‖Complex.exp (-Complex.I * (t : ℂ) * (y : ℂ))‖ = 1 := by
        rw [show -Complex.I * (t : ℂ) * (y : ℂ) = ((-(t * y) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hexp, mul_one, norm_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_exp]
      have hre : (-((y : ℂ) ^ 2 * (x : ℂ))).re = -(x * y ^ 2) := by norm_cast; ring
      rw [hre, mul_assoc]
    have hF'_meas : AEStronglyMeasurable (F' t) volume :=
      (((hg.aestronglyMeasurable.mul (by fun_prop)).mul (by fun_prop)).mul (by fun_prop))
    have hbound : ∀ᵐ (y : ℝ) ∂volume, ∀ s ∈ Metric.ball t 1,
        ‖F' s y‖ ≤ ‖g y‖ * (|y| ^ (m + 1) * Real.exp (-(x * y ^ 2))) := by
      refine Eventually.of_forall fun y s _ ↦ ?_
      dsimp only [F']
      have hexp : ‖Complex.exp (-Complex.I * (s : ℂ) * (y : ℂ))‖ = 1 := by
        rw [show -Complex.I * (s : ℂ) * (y : ℂ) = ((-(s * y) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      simp only [norm_mul, norm_pow, norm_neg, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, hexp, Complex.norm_exp, one_mul]
      have hre : (-((y : ℂ) ^ 2 * (x : ℂ))).re = -(x * y ^ 2) := by norm_cast; ring
      rw [hre]
      exact le_of_eq (by rw [pow_succ]; ring)
    have hdiff : ∀ᵐ (y : ℝ) ∂volume, ∀ s ∈ Metric.ball t 1, HasDerivAt (F · y) (F' s y) s :=
      Eventually.of_forall fun y s _ ↦ by
        have hlin : HasDerivAt (fun u : ℝ ↦ -Complex.I * (u : ℂ) * (y : ℂ))
            (-Complex.I * (y : ℂ)) s := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-Complex.I)).mul_const
            (y : ℂ)
        exact hlin.cexp.const_mul (g y * (y : ℂ) ^ m * Complex.exp (-((y : ℂ) ^ 2 * (x : ℂ))))
    have hint_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds t zero_lt_one) hF_meas hF_int hF'_meas hbound
      (hdom_m (m + 1)) hdiff).2
    refine (hint_deriv.const_mul ((2 * (Real.pi : ℂ))⁻¹ * (-Complex.I) ^ m)).congr_deriv ?_
    dsimp only [Ψ, F']
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [pow_succ, pow_succ]
    ring
  have hΨ_im : ∀ (m : ℕ) (t : ℝ), (Ψ m t).im = 0 := by
    intro m
    induction m with
    | zero =>
      intro t
      have h0 : Ψ 0 t =
          ((∫ u : ℝ, f u * (1 / Real.sqrt (2 * Real.pi * (2 * x)) *
            Real.exp (-((u - t) ^ 2 / (2 * (2 * x))))) : ℝ) : ℂ) := by
        have h := (integral_mul_gaussianPDF_shift_of_angularFourierL2 hf hg hfg
          (by positivity : 0 < 2 * x) t).symm
        rw [← h]
        dsimp only [Ψ]
        rw [pow_zero, mul_one]
        congr 1
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only
        rw [pow_zero, mul_one]
        have hexp_eq : Complex.exp (-((y : ℂ) ^ 2 * (x : ℂ))) =
            Complex.exp (-((y : ℂ) ^ 2 * (((2 * x : ℝ) : ℂ)) / 2)) := by
          congr 1; push_cast; ring
        have hexp_i : Complex.exp (-Complex.I * (t : ℂ) * (y : ℂ)) =
            Complex.exp (-Complex.I * (y : ℂ) * (t : ℂ)) := by
          congr 1; ring
        rw [hexp_eq, hexp_i]
      rw [h0, Complex.ofReal_im]
    | succ m ih =>
      intro t
      have hd1 : HasDerivAt (fun s : ℝ ↦ (Ψ m s).im) ((Ψ (m + 1) t).im) t :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hΨ_deriv m t)
      have hd0 : HasDerivAt (fun s : ℝ ↦ (Ψ m s).im) 0 t := by
        simpa only [ih] using hasDerivAt_const t (0 : ℝ)
      exact hd1.unique hd0
  have hk0 : fourierFStar k g x = Ψ k 0 := by
    rw [fourierFStar_def]
    dsimp only [Ψ]
    congr 1
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp
  rw [hk0]
  exact hΨ_im k 0

end Papers.arxiv_2407_00240
