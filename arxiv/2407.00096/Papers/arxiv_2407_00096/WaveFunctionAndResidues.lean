module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Alonso-Marroquin, Yaoyue Tang,
   Fatemeh Gharari, M. N. Najafi, "Closed-form solutions for the Salpeter equation",
   arXiv:2407.00096 (v1), https://arxiv.org/abs/2407.00096. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00096.Defs
public import Papers.arxiv_2407_00096.PropagatorBasic
public import TauCeti.Analysis.Contour.Cauchy.PrincipalValue.Basic
public import TauCeti.Analysis.Contour.Cauchy.PrincipalValue.On
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Probability.Distributions.Cauchy

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Salpeter Wave Function, Harmonic Initial Data, and Probability Conservation (`arXiv:2407.00096v1`)

Formalization of the massless Salpeter wave-function evaluation via limiting-absorption
Poisson–Hilbert decomposition ($t \to t - \mathrm{i}0^+$), Lipschitz regularity and instantiation on
the harmonic initial wave packet $\psi_0$, and unitary $L^2(\mathbb{R})$ probability conservation
for the Salpeter propagator on Schwartz space $\mathcal{S}(\mathbb{R}, \mathbb{C})$ and its
density extension to $L^2(\mathbb{R}, \mathbb{C})$ (instantiated on `harmonicInitialWave`). See
`Papers/arxiv_2407_00096/ResidueAudit.lean` for the Appendix D (`appx6`) complex-contour and
residue audit and `README.md#formalization-notes` for all verified source discrepancies.

## Source correspondence

In `arXiv:2407.00096v1`:
* `src/03_Salpeter_Hamiltonian.tex` (lines 276–305): `eq:avantiwave` (repaired limiting-absorption
  form), `eq:wave_initial`, continuity / $L^2$ probability conservation.
* `src/appx1_scaling.tex` (lines 20–36): `Eq:Imzero` ($t \to t - \mathrm{i}0^+$ limit).
-/

public section

noncomputable section

namespace Papers.arxiv_2407_00096

open Complex Filter MeasureTheory Set Topology FourierTransformInv
open scoped NNReal Real FourierTransform SchwartzMap

/-! ### Massless Poisson–Hilbert Decomposition and Limiting Absorption -/

/-- The Poisson / Cauchy kernel $\varepsilon / (\pi (x^2 + \varepsilon^2))$. -/
def poissonKernel (eps x : ℝ) : ℝ :=
  eps / (Real.pi * (x ^ 2 + eps ^ 2))

theorem poissonKernel_def :
    poissonKernel = fun eps x : ℝ ↦ eps / (Real.pi * (x ^ 2 + eps ^ 2)) := by rfl

@[simp]
theorem poissonKernel_apply (eps x : ℝ) :
    poissonKernel eps x = eps / (Real.pi * (x ^ 2 + eps ^ 2)) := by rfl

/-- Continuity of `poissonKernel eps` for `0 < eps`. -/
theorem continuous_poissonKernel {eps : ℝ} (heps : 0 < eps) : Continuous (poissonKernel eps) := by
  rw [poissonKernel_def]
  exact continuous_const.div (continuous_const.mul ((continuous_id.pow 2).add continuous_const))
    fun x ↦ mul_ne_zero Real.pi_ne_zero (by positivity)

/-- Identification of `poissonKernel` with Mathlib's centered Cauchy density. -/
theorem poissonKernel_eq_cauchyPDFReal {eps : ℝ} (heps : 0 < eps) (x : ℝ) :
    poissonKernel eps x = ProbabilityTheory.cauchyPDFReal 0 (NNReal.mk eps heps.le) x := by
  rw [poissonKernel_apply, ProbabilityTheory.cauchyPDFReal_def]
  simp only [sub_zero, NNReal.coe_mk]
  field_simp

/-- Nonnegativity of `poissonKernel` for `0 ≤ eps`. -/
theorem poissonKernel_nonneg {eps : ℝ} (heps : 0 ≤ eps) (x : ℝ) :
    0 ≤ poissonKernel eps x := by
  rw [poissonKernel_apply]; positivity

/-- Normalization of `poissonKernel` over the real line for `0 < eps`. -/
theorem integral_poissonKernel {eps : ℝ} (heps : 0 < eps) (c : ℝ) :
    ∫ y : ℝ, poissonKernel eps (y - c) = 1 := by
  rw [integral_sub_right_eq_self (poissonKernel eps) c]
  simp_rw [poissonKernel_eq_cauchyPDFReal heps]
  exact ProbabilityTheory.integral_cauchyPDFReal_eq_one 0 (ne_of_apply_ne NNReal.toReal heps.ne')

/-- The regularized Hilbert kernel $x / (\pi (x^2 + \varepsilon^2))$. -/
def hilbertRegKernel (eps x : ℝ) : ℝ :=
  x / (Real.pi * (x ^ 2 + eps ^ 2))

theorem hilbertRegKernel_def :
    hilbertRegKernel = fun eps x : ℝ ↦ x / (Real.pi * (x ^ 2 + eps ^ 2)) := by rfl

@[simp]
theorem hilbertRegKernel_apply (eps x : ℝ) :
    hilbertRegKernel eps x = x / (Real.pi * (x ^ 2 + eps ^ 2)) := by rfl

/-- Continuity of `hilbertRegKernel eps` for `0 < eps`. -/
theorem continuous_hilbertRegKernel {eps : ℝ} (heps : 0 < eps) :
    Continuous (hilbertRegKernel eps) := by
  rw [hilbertRegKernel_def]
  exact continuous_id.div (continuous_const.mul ((continuous_id.pow 2).add continuous_const))
    fun x ↦ mul_ne_zero Real.pi_ne_zero (by positivity)

/-- Oddness of `hilbertRegKernel` in its spatial argument. -/
theorem hilbertRegKernel_neg (eps x : ℝ) :
    hilbertRegKernel eps (-x) = -hilbertRegKernel eps x := by
  simp only [hilbertRegKernel_apply, neg_sq]; ring

private lemma integral_Ioi_cexp_neg_mul {c : ℂ} (hc : 0 < c.re) :
    ∫ p in Ioi (0 : ℝ), exp (-c * (p : ℂ)) = 1 / c := by
  have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hc
  have hint : IntegrableOn (fun p : ℝ ↦ exp (-c * (p : ℂ))) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).mono'
      (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [Complex.norm_exp, show (-c * (p : ℂ)).re = -c.re * p by simp, neg_mul]
  have htop : Tendsto (fun p : ℝ ↦ -(exp (-c * (p : ℂ)) / c)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun p ↦ ?_)
      (by simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).div_const ‖c‖)
    rw [norm_neg, norm_div, Complex.norm_exp, show (-c * (p : ℂ)).re = -c.re * p by simp, neg_mul]
  have hd : ∀ p ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(exp (-c * (t : ℂ)) / c)) (exp (-c * (p : ℂ))) p :=
    fun p _ ↦ (((hasDerivAt_id p).ofReal_comp.const_mul (-c)).cexp.div_const c).neg.congr_deriv
      (by simp; field_simp [hc0])
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hd hint htop

private lemma integrable_exp_neg_mul_abs {eps : ℝ} (heps : 0 < eps) :
    Integrable (fun p : ℝ ↦ Real.exp (-eps * |p|)) := by
  have h1 : Integrable ((Ioi (0 : ℝ)).indicator (fun p : ℝ ↦ Real.exp (-eps * p))) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr heps) 0)
  refine (h1.add h1.comp_neg).congr ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with p hp
  rcases lt_trichotomy p 0 with hp0 | rfl | hp0
  · simp [indicator_of_notMem, indicator_of_mem, hp0.not_gt, neg_pos.mpr hp0, abs_of_neg hp0]
  · exact absurd rfl hp
  · simp [indicator_of_mem, indicator_of_notMem, hp0, (neg_lt_zero.mpr hp0).not_gt, abs_of_pos hp0]

/-- Exact Poisson–Hilbert decomposition of the UV-regularized massless Salpeter propagator
for `0 < eps`. -/
theorem salpeterPropagatorReg_zero_eq {eps : ℝ} (heps : 0 < eps) (y t : ℝ) :
    salpeterPropagatorReg 0 eps y t =
      (I / 2) * ((hilbertRegKernel eps (y - t) : ℂ) - (hilbertRegKernel eps (y + t) : ℂ)) +
        (1 / 2) * ((poissonKernel eps (y - t) : ℂ) + (poissonKernel eps (y + t) : ℂ)) := by
  rw [salpeterPropagatorReg_apply, propagatorReg_apply]
  let F : ℝ → ℂ := fun p ↦
    exp (-((eps : ℂ) + I * (t : ℂ)) * ((|p| : ℝ) : ℂ) + I * (p : ℂ) * (y : ℂ))
  have hF_eq : (fun p : ℝ ↦
      exp (-(((eps : ℂ) + I * (t : ℂ)) / ((1 : ℝ) : ℂ)) * (salpeterHamiltonian 0 p : ℂ) +
        I * (p : ℂ) * (y : ℂ) / ((1 : ℝ) : ℂ))) = F := by
    funext p
    rw [salpeterHamiltonian_apply, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs, sub_zero,
      Complex.ofReal_one, div_one, div_one]
  have hint : Integrable F := by
    refine (integrable_exp_neg_mul_abs heps).mono'
      (by fun_prop : Continuous F).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    dsimp only [F]; rw [Complex.norm_exp]
    simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]
    exact le_rfl
  rw [hF_eq, ← integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hint,
    Set.compl_Iic, integral_Iic_eq_integral_Iio]
  have hiio : ∫ p in Iio (0 : ℝ), F p = ∫ q in Ioi (0 : ℝ), F (-q) := by
    rw [← integral_indicator measurableSet_Iio, ← integral_neg_eq_self _ volume,
      ← integral_indicator measurableSet_Ioi]
    congr 1; funext x; by_cases hx : 0 < x <;> simp [indicator, hx]
  have hpos : ∫ p in Ioi (0 : ℝ), F p = 1 / ((eps : ℂ) - I * ((y - t : ℝ) : ℂ)) := by
    trans ∫ p in Ioi (0 : ℝ), exp (-((eps : ℂ) - I * ((y - t : ℝ) : ℂ)) * (p : ℂ))
    · refine setIntegral_congr_fun measurableSet_Ioi fun p (hp : 0 < p) ↦ ?_
      dsimp only [F]; rw [abs_of_pos hp]; congr 1; push_cast; ring
    · exact integral_Ioi_cexp_neg_mul (by simp [Complex.sub_re, Complex.mul_re, heps])
  have hneg : ∫ q in Ioi (0 : ℝ), F (-q) = 1 / ((eps : ℂ) + I * ((y + t : ℝ) : ℂ)) := by
    trans ∫ q in Ioi (0 : ℝ), exp (-((eps : ℂ) + I * ((y + t : ℝ) : ℂ)) * (q : ℂ))
    · refine setIntegral_congr_fun measurableSet_Ioi fun q (hq : 0 < q) ↦ ?_
      dsimp only [F]; rw [abs_of_neg (neg_lt_zero.mpr hq), neg_neg]; congr 1; push_cast; ring
    · exact integral_Ioi_cexp_neg_mul (by simp [Complex.add_re, Complex.mul_re, heps])
  rw [hiio, hpos, hneg]
  have hd1 : (eps : ℂ) - I * ((y : ℂ) - (t : ℂ)) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp [Complex.sub_re, Complex.mul_re] at this; linarith
  have hd2 : (eps : ℂ) + I * ((y : ℂ) + (t : ℂ)) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp [Complex.add_re, Complex.mul_re] at this; linarith
  have hd3 : ((y : ℂ) - (t : ℂ)) ^ 2 + (eps : ℂ) ^ 2 ≠ 0 := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hd4 : ((y : ℂ) + (t : ℂ)) ^ 2 + (eps : ℂ) ^ 2 ≠ 0 := by
    rw [← Complex.ofReal_add, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hr1 : 1 / ((eps : ℂ) - I * ((y - t : ℝ) : ℂ)) =
      ((eps : ℂ) + I * ((y : ℂ) - (t : ℂ))) / (((y : ℂ) - (t : ℂ)) ^ 2 + (eps : ℂ) ^ 2) := by
    push_cast; field_simp [hd1, hd3]; linear_combination ((y : ℂ) - (t : ℂ)) ^ 2 * Complex.I_sq
  have hr2 : 1 / ((eps : ℂ) + I * ((y + t : ℝ) : ℂ)) =
      ((eps : ℂ) - I * ((y : ℂ) + (t : ℂ))) / (((y : ℂ) + (t : ℂ)) ^ 2 + (eps : ℂ) ^ 2) := by
    push_cast; field_simp [hd2, hd4]; linear_combination ((y : ℂ) + (t : ℂ)) ^ 2 * Complex.I_sq
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hr1, hr2]
  simp only [hilbertRegKernel_apply, poissonKernel_apply, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_sub]
  field_simp [hd3, hd4, hpi]; ring

/-- Integrability of `(poissonKernel eps (y - c) : ℂ) * φ y` for bounded continuous `φ`. -/
theorem integrable_poissonKernel_mul {eps : ℝ} (heps : 0 < eps) {φ : ℝ → ℂ}
    (hcont : Continuous φ) {C : ℝ} (hbdd : ∀ y : ℝ, ‖φ y‖ ≤ C) (c : ℝ) :
    Integrable (fun y : ℝ ↦ (poissonKernel eps (y - c) : ℂ) * φ y) := by
  have hk : Integrable (fun y : ℝ ↦ poissonKernel eps (y - c)) := by
    simp_rw [poissonKernel_eq_cauchyPDFReal heps]
    exact (ProbabilityTheory.integrable_cauchyPDFReal (x₀ := 0)
      (γ := NNReal.mk eps heps.le)).comp_sub_right c
  refine (hk.mul_const C).mono' ((continuous_ofReal.comp ((continuous_poissonKernel heps).comp
    (continuous_id.sub continuous_const))).mul hcont).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (poissonKernel_nonneg heps.le _)]
  exact mul_le_mul_of_nonneg_left (hbdd y) (poissonKernel_nonneg heps.le _)

/-- Poisson approximation to the identity: for bounded continuous `φ : ℝ → ℂ`, convolution against
`poissonKernel eps` converges to `φ c` as `eps → 0⁺`. -/
theorem tendsto_integral_poissonKernel_mul {φ : ℝ → ℂ} (hcont : Continuous φ)
    {C : ℝ} (hbdd : ∀ y : ℝ, ‖φ y‖ ≤ C) (c : ℝ) :
    Tendsto (fun eps : ℝ ↦ ∫ y : ℝ, (poissonKernel eps (y - c) : ℂ) * φ y) (𝓝[>] 0) (𝓝 (φ c)) := by
  have hscaled : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      (∫ y : ℝ, (poissonKernel eps (y - c) : ℂ) * φ y) =
        ∫ u : ℝ, (poissonKernel 1 u : ℂ) * φ (c + eps * u) := by
    filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
    rw [← integral_sub_right_eq_self (fun y : ℝ ↦ (poissonKernel eps (y - c) : ℂ) * φ y) (-c)]
    simp_rw [sub_neg_eq_add, add_sub_cancel_right]
    have hmul := Measure.integral_comp_mul_left
      (fun w : ℝ ↦ (poissonKernel eps w : ℂ) * φ (c + w)) eps
    rw [abs_of_pos (inv_pos.mpr heps), Complex.real_smul] at hmul
    have hinv : (eps : ℂ) * ((eps⁻¹ : ℝ) : ℂ) = 1 := by
      push_cast; exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr heps.ne')
    calc ∫ y : ℝ, (poissonKernel eps y : ℂ) * φ (y + c)
        = ∫ y : ℝ, (poissonKernel eps y : ℂ) * φ (c + y) := by simp_rw [add_comm _ c]
      _ = (eps : ℂ) * (((eps⁻¹ : ℝ) : ℂ) * ∫ y : ℝ, (poissonKernel eps y : ℂ) * φ (c + y)) := by
          rw [← mul_assoc, hinv, one_mul]
      _ = (eps : ℂ) * ∫ u : ℝ, (poissonKernel eps (eps * u) : ℂ) * φ (c + eps * u) := by
          rw [hmul, ← integral_const_mul]
      _ = ∫ u : ℝ, (poissonKernel 1 u : ℂ) * φ (c + eps * u) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
          have heq : (eps : ℂ) * (poissonKernel eps (eps * u) : ℂ) = (poissonKernel 1 u : ℂ) := by
            simp only [poissonKernel_apply]; push_cast
            field_simp [Complex.ofReal_ne_zero.mpr heps.ne']
          dsimp only; rw [← mul_assoc, heq]
  have hk1 : Integrable (fun u : ℝ ↦ poissonKernel 1 u * C) := by
    have : Integrable (fun u : ℝ ↦ poissonKernel 1 u) := by
      simp_rw [poissonKernel_eq_cauchyPDFReal zero_lt_one]
      exact ProbabilityTheory.integrable_cauchyPDFReal (x₀ := 0) (γ := NNReal.mk 1 zero_le_one)
    exact this.mul_const C
  have hlim : Tendsto (fun eps : ℝ ↦ ∫ u : ℝ, (poissonKernel 1 u : ℂ) * φ (c + eps * u))
      (𝓝[>] 0) (𝓝 (∫ u : ℝ, (poissonKernel 1 u : ℂ) * φ c)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ poissonKernel 1 u * C)
      (Eventually.of_forall fun eps ↦ ((continuous_ofReal.comp
        (continuous_poissonKernel zero_lt_one)).mul (hcont.comp
          (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun u ↦ ?_) hk1
      (Eventually.of_forall fun u ↦ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (poissonKernel_nonneg zero_le_one u)]
      exact mul_le_mul_of_nonneg_left (hbdd _) (poissonKernel_nonneg zero_le_one u)
    · have hpt : Continuous fun eps : ℝ ↦ (poissonKernel 1 u : ℂ) * φ (c + eps * u) :=
        continuous_const.mul
          (hcont.comp (continuous_const.add (continuous_id.mul continuous_const)))
      simpa using (hpt.tendsto 0).mono_left nhdsWithin_le_nhds
  have hint1 : ∫ u : ℝ, (poissonKernel 1 u : ℂ) = ((∫ u : ℝ, poissonKernel 1 u : ℝ) : ℂ) := by
    simpa using integral_ofReal (𝕜 := ℂ) (f := poissonKernel 1)
  have hval : ∫ u : ℝ, (poissonKernel 1 u : ℂ) * φ c = φ c := by
    rw [integral_mul_const, hint1,
      show (fun u : ℝ ↦ poissonKernel 1 u) = fun u ↦ poissonKernel 1 (u - 0) from
        funext fun u ↦ by rw [sub_zero],
      integral_poissonKernel zero_lt_one 0, Complex.ofReal_one, one_mul]
  exact (hval ▸ hlim).congr' (hscaled.mono fun _ h ↦ h.symm)

private lemma intervalIntegral_odd_eq_zero {a : ℝ} {h : ℝ → ℂ} (hodd : ∀ u : ℝ, h (-u) = -h u) :
    ∫ u in (-a)..a, h u = 0 := by
  have heq : ∫ u in (-a)..a, h u = -∫ u in (-a)..a, h u := calc
    ∫ u in (-a)..a, h u = ∫ u in (-a)..a, -h (-u) :=
      intervalIntegral.integral_congr fun u _ ↦ by rw [hodd u, neg_neg]
    _ = -∫ u in (-a)..a, h (-u) := intervalIntegral.integral_neg
    _ = -∫ u in (-a)..a, h u := by rw [intervalIntegral.integral_comp_neg, neg_neg]
  exact mul_left_cancel₀ (two_ne_zero' ℂ) (by linear_combination heq)

private lemma hilbertKernel_tendsto_inv (y c : ℝ) (hy : y ≠ c) :
    Tendsto (fun eps : ℝ ↦ (hilbertRegKernel eps (y - c) : ℂ)) (𝓝[>] 0)
      (𝓝 ((Real.pi : ℂ) * ((y : ℂ) - (c : ℂ)))⁻¹) := by
  have hcont_k : ContinuousAt (fun eps : ℝ ↦
      (((y - c : ℝ) / (Real.pi * ((y - c) ^ 2 + eps ^ 2)) : ℝ) : ℂ)) 0 :=
    continuous_ofReal.continuousAt.comp <| ContinuousAt.div continuousAt_const
      (continuousAt_const.mul (continuousAt_const.add (continuousAt_id.pow 2)))
      (by positivity [pow_pos (abs_pos.mpr (sub_ne_zero.mpr hy)) 2])
  have h0 : (((y - c : ℝ) / (Real.pi * ((y - c) ^ 2 + (0 : ℝ) ^ 2)) : ℝ) : ℂ) =
      ((Real.pi : ℂ) * ((y : ℂ) - (c : ℂ)))⁻¹ := by
    have hyc : (y : ℂ) - (c : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_inj.ne.mpr hy)
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, hyc]; ring
  have hfn : (fun eps : ℝ ↦ (hilbertRegKernel eps (y - c) : ℂ)) =
      fun eps : ℝ ↦ (((y - c : ℝ) / (Real.pi * ((y - c) ^ 2 + eps ^ 2)) : ℝ) : ℂ) := by
    funext eps; rw [hilbertRegKernel_apply]
  rw [hfn, ← h0]
  exact hcont_k.tendsto.mono_left nhdsWithin_le_nhds

private lemma norm_hilbertRegKernel_le {eps y c : ℝ} (hy : y ≠ c) :
    ‖(hilbertRegKernel eps (y - c) : ℂ)‖ ≤ (Real.pi * |y - c|)⁻¹ := by
  rw [Complex.norm_real, Real.norm_eq_abs, hilbertRegKernel_apply, abs_div,
    abs_of_pos (mul_pos Real.pi_pos (by positivity [sq_nonneg (y - c), sq_nonneg eps]))]
  have hsq : |y - c| ^ 2 ≤ (y - c) ^ 2 + eps ^ 2 := by rw [sq_abs]; linarith [sq_nonneg eps]
  have hpos : 0 < |y - c| := abs_pos.mpr (sub_ne_zero.mpr hy)
  calc |y - c| / (Real.pi * ((y - c) ^ 2 + eps ^ 2))
      ≤ |y - c| / (Real.pi * |y - c| ^ 2) :=
        div_le_div_of_nonneg_left hpos.le (by positivity) (mul_le_mul_of_nonneg_left hsq
          Real.pi_pos.le)
    _ = (Real.pi * |y - c|)⁻¹ := by rw [sq]; field_simp [Real.pi_ne_zero, hpos.ne']

private lemma hilbertRegKernel_lim_of_avoid {φ : ℝ → ℂ} (hcont : Continuous φ) {u v c : ℝ}
    (havoid : ∀ y ∈ uIcc u v, y ≠ c) :
    Tendsto (fun eps : ℝ ↦ ∫ y in u..v, (hilbertRegKernel eps (y - c) : ℂ) * φ y)
      (𝓝[>] 0) (𝓝 (∫ y in u..v, ((Real.pi : ℂ) * ((y : ℂ) - (c : ℂ)))⁻¹ * φ y)) := by
  let f₁ : ℝ → ℂ := fun y ↦ ((Real.pi : ℂ) * ((y : ℂ) - (c : ℂ)))⁻¹ * φ y
  have hf₁ : IntervalIntegrable f₁ volume u v := ContinuousOn.intervalIntegrable fun y hy ↦ by
    have hne : (Real.pi : ℂ) * ((y : ℂ) - (c : ℂ)) ≠ 0 := mul_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      (sub_ne_zero.mpr (Complex.ofReal_inj.ne.mpr (havoid y hy)))
    exact (((continuous_const.mul (continuous_ofReal.sub continuous_const)).continuousAt.inv₀
      hne).comp_continuousWithinAt continuousWithinAt_id).mul hcont.continuousWithinAt
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖f₁ y‖)
    ?_ ?_ hf₁.norm ?_
  · filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
    exact ((continuous_ofReal.comp ((continuous_hilbertRegKernel heps).comp
      (continuous_id.sub continuous_const))).mul hcont).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with eps _
    filter_upwards with y hy
    have hyc : y ≠ c := havoid y (uIoc_subset_uIcc hy)
    rw [norm_mul, show ‖f₁ y‖ = (Real.pi * |y - c|)⁻¹ * ‖φ y‖ by
      dsimp only [f₁]; rw [norm_mul, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]]
    exact mul_le_mul_of_nonneg_right (norm_hilbertRegKernel_le hyc) (norm_nonneg _)
  · filter_upwards with y hy
    exact (hilbertKernel_tendsto_inv y c (havoid y (uIoc_subset_uIcc hy))).mul_const (φ y)

private lemma hilbert_pv_and_reg_limit {φ : ℝ → ℂ} {K : NNReal} {R : ℝ}
    (hlip : LipschitzWith K φ) (hsupp : ∀ y : ℝ, R ≤ |y| → φ y = 0)
    {c : ℝ} (hc : |c| < R) {φ_ext : ℂ → ℂ} (hext : ∀ y : ℝ, φ_ext (y : ℂ) = φ y) :
    ∃ L : ℂ, TauCeti.Contour.HasCauchyPVAt (fun y : ℝ ↦ (y : ℂ)) (-R) R
        (fun z ↦ ((Real.pi : ℂ) * (z - (c : ℂ)))⁻¹ * φ_ext z) (c : ℂ) L ∧
      Tendsto (fun eps : ℝ ↦ ∫ y : ℝ, (hilbertRegKernel eps (y - c) : ℂ) * φ y)
        (𝓝[>] 0) (𝓝 L) := by
  have hcont : Continuous φ := hlip.continuous
  have hc1 : 0 < R + c := by linarith [(abs_lt.mp hc).1]
  have hc2 : 0 < R - c := by linarith [(abs_lt.mp hc).2]
  let a : ℝ := min (R - c) (R + c) / 2
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have ha1 : a ≤ (R + c) / 2 :=
    div_le_div_of_nonneg_right (min_le_right (R - c) (R + c)) zero_le_two
  have ha2 : a ≤ (R - c) / 2 :=
    div_le_div_of_nonneg_right (min_le_left (R - c) (R + c)) zero_le_two
  have hRc1 : -R < c - a := by linarith [ha1, hc1]
  have hRc2 : c + a < R := by linarith [ha2, hc2]
  let f₁ : ℝ → ℂ := fun y ↦ ((Real.pi : ℂ) * ((y : ℂ) - (c : ℂ)))⁻¹ * φ y
  let f₂ : ℝ → ℂ := fun y ↦ ((Real.pi : ℂ) * ((y : ℂ) - (c : ℂ)))⁻¹ * (φ y - φ c)
  have hf₁_int : ∀ u v, (∀ y ∈ uIcc u v, y ≠ c) → IntervalIntegrable f₁ volume u v :=
    fun u v havoid ↦ ContinuousOn.intervalIntegrable fun y hy ↦
      ((continuous_const.mul (continuous_ofReal.sub continuous_const)).continuousAt.inv₀
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
          (sub_ne_zero.mpr (Complex.ofReal_inj.ne.mpr (havoid y hy))))).continuousWithinAt.mul
        hcont.continuousWithinAt
  have hf₁_left := hf₁_int (-R) (c - a) fun y hy ↦ by rw [uIcc_of_le hRc1.le] at hy; linarith [hy.2]
  have hf₁_right := hf₁_int (c + a) R fun y hy ↦ by rw [uIcc_of_le hRc2.le] at hy; linarith [hy.1]
  have hbd_f₂ : ∀ y : ℝ, ‖f₂ y‖ ≤ (K : ℝ) / Real.pi := fun y ↦ by
    dsimp only [f₂]; by_cases hyc : y = c
    · subst hyc; simp [div_nonneg K.coe_nonneg Real.pi_nonneg]
    · rw [norm_mul, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hlip_y : ‖φ y - φ c‖ ≤ (K : ℝ) * |y - c| := by
        simpa [dist_eq_norm, Real.dist_eq] using hlip.dist_le_mul y c
      have hpos : 0 < |y - c| := abs_pos.mpr (sub_ne_zero.mpr hyc)
      calc (Real.pi * |y - c|)⁻¹ * ‖φ y - φ c‖
          ≤ (Real.pi * |y - c|)⁻¹ * ((K : ℝ) * |y - c|) :=
            mul_le_mul_of_nonneg_left hlip_y (by positivity)
        _ = (K : ℝ) / Real.pi := by field_simp [Real.pi_ne_zero, hpos.ne']
  have hf₂_meas : Measurable f₂ :=
    ((continuous_const.mul (continuous_ofReal.sub continuous_const)).measurable.inv).mul
      (hcont.measurable.sub measurable_const)
  have hKpi_nn : 0 ≤ (K : ℝ) / Real.pi := div_nonneg K.coe_nonneg Real.pi_nonneg
  have hcut_meas : ∀ {μ : Measure ℝ} {g : ℝ → ℂ} (_ : Measurable g) (δ : ℝ),
      AEStronglyMeasurable (fun y : ℝ ↦ if |y - c| > δ then g y else 0) μ := fun hg δ ↦
    (Measurable.ite (measurableSet_lt measurable_const
      (continuous_abs.comp (continuous_id.sub continuous_const)).measurable)
      hg measurable_const).aestronglyMeasurable
  let L : ℂ := (∫ y in (-R)..(c - a), f₁ y) + (∫ y in (c - a)..(c + a), f₂ y) +
    (∫ y in (c + a)..R, f₁ y)
  refine ⟨L, ?_, ?_⟩
  · have hderiv : ∀ y : ℝ, deriv (fun t : ℝ ↦ (t : ℂ)) y = 1 := fun y ↦ by
      simpa using (hasDerivAt_id y).ofReal_comp.deriv
    have hlim_mid : Tendsto (fun δ : ℝ ↦ ∫ y in (c - a)..(c + a),
        if |y - c| > δ then f₂ y else 0) (𝓝[>] 0) (𝓝 (∫ y in (c - a)..(c + a), f₂ y)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ (K : ℝ) / Real.pi) (Eventually.of_forall (hcut_meas hf₂_meas))
        (Eventually.of_forall fun _ ↦ Eventually.of_forall fun y _ ↦ by
          split_ifs <;> [exact hbd_f₂ y; exact norm_zero.trans_le hKpi_nn])
        intervalIntegrable_const ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton c)] with y hy _
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [Ioo_mem_nhdsGT (abs_pos.mpr (sub_ne_zero.mpr hy))] with δ hδ
      simp [hδ.2]
    refine TauCeti.Contour.HasCauchyPVAt.of_tendsto (F := fun δ : ℝ ↦
        (∫ y in (-R)..(c - a), f₁ y) + (∫ y in (c - a)..(c + a),
          if |y - c| > δ then f₂ y else 0) + (∫ y in (c + a)..R, f₁ y))
      ((tendsto_const_nhds.add hlim_mid).add tendsto_const_nhds) ?_
    filter_upwards [Ioo_mem_nhdsGT ha_pos] with δ hδ
    let gp : ℝ → ℂ := fun y ↦
      if ‖(y : ℂ) - (c : ℂ)‖ > δ then ((Real.pi : ℂ) * ((y : ℂ) - (c : ℂ)))⁻¹ * φ_ext (y : ℂ) *
        deriv (fun t : ℝ ↦ (t : ℂ)) y else 0
    have hgp_eq : ∀ y : ℝ, gp y = if |y - c| > δ then f₁ y else 0 := fun y ↦ by
      dsimp only [gp, f₁]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hext y, hderiv y, mul_one]
    have hleft_eq : EqOn gp f₁ (uIcc (-R) (c - a)) := fun y hy ↦ by
      rw [uIcc_of_le hRc1.le] at hy
      rw [hgp_eq y, ite_eq_left_iff.mpr fun hnot ↦
        absurd (by rw [abs_of_neg (by linarith [hy.2])]; linarith [hy.2, hδ.2] : δ < |y - c|) hnot]
    have hright_eq : EqOn gp f₁ (uIcc (c + a) R) := fun y hy ↦ by
      rw [uIcc_of_le hRc2.le] at hy
      rw [hgp_eq y, ite_eq_left_iff.mpr fun hnot ↦
        absurd (by rw [abs_of_pos (by linarith [hy.1])]; linarith [hy.1, hδ.2] : δ < |y - c|) hnot]
    let godd : ℝ → ℂ := fun y ↦
      if |y - c| > δ then ((Real.pi : ℂ) * ((y : ℂ) - (c : ℂ)))⁻¹ * φ c else 0
    let gdiff : ℝ → ℂ := fun y ↦ if |y - c| > δ then f₂ y else 0
    have h_godd_int : IntervalIntegrable godd volume (c - a) (c + a) := by
      refine (intervalIntegrable_const (c := (Real.pi * δ)⁻¹ * ‖φ c‖)).mono_fun
        (hcut_meas (g := fun y ↦ ((Real.pi : ℂ) * ((y : ℂ) - (c : ℂ)))⁻¹ * φ c)
          (((continuous_const.mul
            (continuous_ofReal.sub continuous_const)).measurable.inv).mul measurable_const) δ)
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity [hδ.1])]; dsimp only [godd]; split_ifs with hgt
      · rw [norm_mul, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity [hδ.1])
          (mul_le_mul_of_nonneg_left hgt.le Real.pi_pos.le)) (norm_nonneg _)
      · rw [norm_zero]; positivity [hδ.1]
    have h_gdiff_int : IntervalIntegrable gdiff volume (c - a) (c + a) :=
      (intervalIntegrable_const (c := (K : ℝ) / Real.pi)).mono_fun (hcut_meas hf₂_meas δ)
        (Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg hKpi_nn]; dsimp only [gdiff]
          split_ifs <;> [exact hbd_f₂ y; exact norm_zero.trans_le hKpi_nn])
    have hgp_mid_eq : ∀ y : ℝ, gp y = godd y + gdiff y := fun y ↦ by
      rw [hgp_eq y]; dsimp only [godd, gdiff, f₁, f₂]; split_ifs <;> [ring; simp]
    have hint_l : IntervalIntegrable gp volume (-R) (c - a) :=
      hf₁_left.congr (fun y hy ↦ (hleft_eq (uIoc_subset_uIcc hy)).symm)
    have hint_r : IntervalIntegrable gp volume (c + a) R :=
      hf₁_right.congr (fun y hy ↦ (hright_eq (uIoc_subset_uIcc hy)).symm)
    have hint_m : IntervalIntegrable gp volume (c - a) (c + a) := by
      simpa only [funext hgp_mid_eq] using h_godd_int.add h_gdiff_int
    have hgodd_zero : ∫ y in (c - a)..(c + a), godd y = 0 := by
      rw [show c - a = (-a) + c by ring, show c + a = a + c by ring,
        ← intervalIntegral.integral_comp_add_right _ c]
      refine intervalIntegral_odd_eq_zero fun u ↦ ?_
      dsimp only [godd]; push_cast; simp only [add_sub_cancel_right, abs_neg]; split_ifs <;> ring
    refine ⟨(hint_l.trans hint_m).trans hint_r, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_l.trans hint_m) hint_r,
      ← intervalIntegral.integral_add_adjacent_intervals hint_l hint_m,
      intervalIntegral.integral_congr hleft_eq, intervalIntegral.integral_congr hright_eq,
      intervalIntegral.integral_congr (fun y _ ↦ hgp_mid_eq y),
      intervalIntegral.integral_add h_godd_int h_gdiff_int, hgodd_zero, zero_add]
  · have h_eq_int : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
        (∫ y : ℝ, (hilbertRegKernel eps (y - c) : ℂ) * φ y) =
          (∫ y in (-R)..(c - a), (hilbertRegKernel eps (y - c) : ℂ) * φ y) +
            (∫ y in (c - a)..(c + a), (hilbertRegKernel eps (y - c) : ℂ) * (φ y - φ c)) +
            (∫ y in (c + a)..R, (hilbertRegKernel eps (y - c) : ℂ) * φ y) := by
      filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
      have hcomp : ∀ y ∉ Ioc (-R) R, (hilbertRegKernel eps (y - c) : ℂ) * φ y = 0 := fun y hy ↦ by
        rw [hsupp y (by
          rw [mem_Ioc, not_and_or, not_lt, not_le] at hy
          rcases hy with h1 | h2
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith), mul_zero]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcomp,
        ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
      have hck : Continuous fun y : ℝ ↦ (hilbertRegKernel eps (y - c) : ℂ) :=
        continuous_ofReal.comp ((continuous_hilbertRegKernel heps).comp
          (continuous_id.sub continuous_const))
      have hiv : ∀ u v : ℝ, IntervalIntegrable
          (fun y : ℝ ↦ (hilbertRegKernel eps (y - c) : ℂ) * φ y) volume u v :=
        fun u v ↦ (hck.mul hcont).intervalIntegrable u v
      rw [← intervalIntegral.integral_add_adjacent_intervals
          ((hiv (-R) (c - a)).trans (hiv (c - a) (c + a))) (hiv (c + a) R),
        ← intervalIntegral.integral_add_adjacent_intervals (hiv (-R) (c - a)) (hiv (c - a) (c + a))]
      congr 1; congr 1
      have hodd_c : ∫ y in (c - a)..(c + a), (hilbertRegKernel eps (y - c) : ℂ) * φ c = 0 := by
        rw [show c - a = (-a) + c by ring, show c + a = a + c by ring,
          ← intervalIntegral.integral_comp_add_right _ c]
        refine intervalIntegral_odd_eq_zero fun u ↦ ?_
        simp only [add_sub_cancel_right, hilbertRegKernel_neg, Complex.ofReal_neg]; ring
      have hii1 : IntervalIntegrable (fun y : ℝ ↦ (hilbertRegKernel eps (y - c) : ℂ) * φ c)
          volume (c - a) (c + a) := (hck.mul continuous_const).intervalIntegrable _ _
      have hii2 : IntervalIntegrable
          (fun y : ℝ ↦ (hilbertRegKernel eps (y - c) : ℂ) * (φ y - φ c))
          volume (c - a) (c + a) := (hck.mul (hcont.sub continuous_const)).intervalIntegrable _ _
      rw [show (fun y : ℝ ↦ (hilbertRegKernel eps (y - c) : ℂ) * φ y) = fun y ↦
          (hilbertRegKernel eps (y - c) : ℂ) * φ c +
            (hilbertRegKernel eps (y - c) : ℂ) * (φ y - φ c) by funext y; ring,
        intervalIntegral.integral_add hii1 hii2, hodd_c, zero_add]
    have h_lim_left := hilbertRegKernel_lim_of_avoid hcont (u := -R) (v := c - a) (c := c)
      fun y hy ↦ by rw [uIcc_of_le hRc1.le] at hy; linarith [hy.2]
    have h_lim_right := hilbertRegKernel_lim_of_avoid hcont (u := c + a) (v := R) (c := c)
      fun y hy ↦ by rw [uIcc_of_le hRc2.le] at hy; linarith [hy.1]
    have h_lim_mid : Tendsto (fun eps : ℝ ↦ ∫ y in (c - a)..(c + a),
        (hilbertRegKernel eps (y - c) : ℂ) * (φ y - φ c)) (𝓝[>] 0)
        (𝓝 (∫ y in (c - a)..(c + a), f₂ y)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ (K : ℝ) / Real.pi) ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
        exact ((continuous_ofReal.comp ((continuous_hilbertRegKernel heps).comp
          (continuous_id.sub continuous_const))).mul
            (hcont.sub continuous_const)).aestronglyMeasurable
      · refine Eventually.of_forall fun eps ↦ Eventually.of_forall fun y _ ↦ ?_
        by_cases hyc : y = c
        · subst hyc; simp [hKpi_nn]
        · rw [norm_mul]
          have hlip_y : ‖φ y - φ c‖ ≤ (K : ℝ) * |y - c| := by
            simpa [dist_eq_norm, Real.dist_eq] using hlip.dist_le_mul y c
          have hpos : 0 < |y - c| := abs_pos.mpr (sub_ne_zero.mpr hyc)
          calc ‖(hilbertRegKernel eps (y - c) : ℂ)‖ * ‖φ y - φ c‖
              ≤ (Real.pi * |y - c|)⁻¹ * ((K : ℝ) * |y - c|) := mul_le_mul
                (norm_hilbertRegKernel_le hyc) hlip_y (norm_nonneg _) (by positivity)
            _ = (K : ℝ) / Real.pi := by field_simp [Real.pi_ne_zero, hpos.ne']
      · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton c)] with y hy _
        exact (hilbertKernel_tendsto_inv y c hy).mul_const (φ y - φ c)
    exact ((h_lim_left.add h_lim_mid).add h_lim_right).congr' (h_eq_int.mono fun _ h ↦ h.symm)

/-- Existence of the Hilbert Cauchy principal value for compactly supported Lipschitz functions. -/
theorem hasCauchyPVAt_inv_sub_mul_of_lipschitz {φ : ℝ → ℂ} {K : NNReal} {R : ℝ}
    (hlip : LipschitzWith K φ) (hsupp : ∀ y : ℝ, R ≤ |y| → φ y = 0)
    {c : ℝ} (hc : |c| < R) {φ_ext : ℂ → ℂ} (hext : ∀ y : ℝ, φ_ext (y : ℂ) = φ y) :
    TauCeti.Contour.CauchyPVExistsAt (fun y : ℝ ↦ (y : ℂ)) (-R) R
      (fun z ↦ ((Real.pi : ℂ) * (z - (c : ℂ)))⁻¹ * φ_ext z) (c : ℂ) :=
  let ⟨_, hL, _⟩ := hilbert_pv_and_reg_limit hlip hsupp hc hext
  TauCeti.Contour.CauchyPVExistsAt.intro hL

/-- Hilbert principal-value limit of `hilbertRegKernel` for compactly supported Lipschitz
functions as `eps → 0⁺`. -/
theorem tendsto_integral_hilbertRegKernel_mul {φ : ℝ → ℂ} {K : NNReal} {R : ℝ}
    (hlip : LipschitzWith K φ) (hsupp : ∀ y : ℝ, R ≤ |y| → φ y = 0)
    {c : ℝ} (hc : |c| < R) {φ_ext : ℂ → ℂ} (hext : ∀ y : ℝ, φ_ext (y : ℂ) = φ y) :
    Tendsto (fun eps : ℝ ↦ ∫ y : ℝ, (hilbertRegKernel eps (y - c) : ℂ) * φ y)
      (𝓝[>] 0) (𝓝 (TauCeti.Contour.cauchyPV (fun y : ℝ ↦ (y : ℂ)) (-R) R
        (fun z ↦ ((Real.pi : ℂ) * (z - (c : ℂ)))⁻¹ * φ_ext z))) := by
  obtain ⟨L, hL, ht⟩ := hilbert_pv_and_reg_limit hlip hsupp hc hext
  rwa [hL.hasCauchyPV.cauchyPV_eq]

/-- On the real axis, `masslessPropagatorComplex t y` equals `salpeterPropagator 0 y t`. -/
theorem masslessPropagatorComplex_ofReal (y t : ℝ) :
    masslessPropagatorComplex (t : ℂ) (y : ℂ) = salpeterPropagator 0 y t := by
  rw [masslessPropagatorComplex_apply, salpeterPropagator_massless]

private lemma lipschitz_shift {ψ₀ : ℝ → ℂ} {K : NNReal} (hlip : LipschitzWith K ψ₀) (x : ℝ) :
    LipschitzWith K (fun y : ℝ ↦ ψ₀ (x - y)) :=
  LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ (hlip.dist_le_mul (x - y₁) (x - y₂)).trans_eq <| by
    rw [Real.dist_eq, Real.dist_eq, show (x - y₁) - (x - y₂) = -(y₁ - y₂) by ring, abs_neg]

private lemma supp_shift {ψ₀ : ℝ → ℂ} {R₀ x R : ℝ}
    (hsupp : ∀ u : ℝ, R₀ ≤ |u| → ψ₀ u = 0) (hR : |x| + R₀ < R) :
    ∀ y : ℝ, R ≤ |y| → ψ₀ (x - y) = 0 := fun y hy ↦ hsupp (x - y) (by
  have htri : |y| ≤ |x - y| + |x| := by
    calc |y| = |x - (x - y)| := by congr 1; ring
      _ ≤ |x| + |x - y| := abs_sub x (x - y)
      _ = |x - y| + |x| := add_comm _ _
  linarith)

private lemma norm_le_of_lipschitz_supp {φ : ℝ → ℂ} {K : NNReal} {R₀ : ℝ}
    (hlip : LipschitzWith K φ) (hR₀ : 0 ≤ R₀) (hsupp : ∀ u : ℝ, R₀ ≤ |u| → φ u = 0)
    (u : ℝ) : ‖φ u‖ ≤ (K : ℝ) * (2 * R₀) := by
  by_cases hu : R₀ ≤ |u|
  · rw [hsupp u hu, norm_zero]; positivity
  · rw [not_le] at hu
    have hdist : ‖φ u‖ ≤ (K : ℝ) * |u - R₀| := by
      simpa [hsupp R₀ (by rw [abs_of_nonneg hR₀]), dist_eq_norm, Real.dist_eq] using
        hlip.dist_le_mul u R₀
    exact hdist.trans (mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith [(abs_lt.mp hu).1], by linarith [(abs_lt.mp hu).2]⟩)
      K.coe_nonneg)

private lemma massless_pv_and_hilbert_limits {ψ₀ : ℝ → ℂ} {K : NNReal} {R₀ : ℝ}
    (hlip : LipschitzWith K ψ₀) (hsupp : ∀ u : ℝ, R₀ ≤ |u| → ψ₀ u = 0)
    {x t R : ℝ} (ht : 0 < t) (hR : max (|x| + R₀) t < R) {ψ₀_ext : ℂ → ℂ}
    (hext : ∀ u : ℝ, ψ₀_ext (u : ℂ) = ψ₀ u) :
    ∃ L₁ L₂ : ℂ,
      TauCeti.Contour.HasCauchyPV (fun y : ℝ ↦ (y : ℂ)) (-R) R
        (fun z ↦ masslessPropagatorComplex (t : ℂ) z * ψ₀_ext ((x : ℂ) - z))
        ((I / 2) * L₁ - (I / 2) * L₂) ∧
      Tendsto (fun eps : ℝ ↦ ∫ y : ℝ, (hilbertRegKernel eps (y - t) : ℂ) * ψ₀ (x - y))
        (𝓝[>] 0) (𝓝 L₁) ∧
      Tendsto (fun eps : ℝ ↦ ∫ y : ℝ, (hilbertRegKernel eps (y - (-t)) : ℂ) * ψ₀ (x - y))
        (𝓝[>] 0) (𝓝 L₂) := by
  let φ : ℝ → ℂ := fun y ↦ ψ₀ (x - y)
  have hsupp_φ := supp_shift hsupp (lt_of_le_of_lt (le_max_left _ _) hR)
  have hext_φ : ∀ y : ℝ, ψ₀_ext ((x : ℂ) - (y : ℂ)) = φ y := fun y ↦ by
    rw [← Complex.ofReal_sub, hext (x - y)]
  obtain ⟨L₁, hL₁, ht1⟩ := hilbert_pv_and_reg_limit (φ_ext := fun z ↦ ψ₀_ext ((x : ℂ) - z))
    (lipschitz_shift hlip x) hsupp_φ (c := t)
    (by rw [abs_of_pos ht]; exact lt_of_le_of_lt (le_max_right _ _) hR) hext_φ
  obtain ⟨L₂, hL₂, ht2⟩ := hilbert_pv_and_reg_limit (φ_ext := fun z ↦ ψ₀_ext ((x : ℂ) - z))
    (lipschitz_shift hlip x) hsupp_φ (c := -t)
    (by rw [abs_neg, abs_of_pos ht]; exact lt_of_le_of_lt (le_max_right _ _) hR) hext_φ
  have hPV := ((hL₁.hasCauchyPV.const_mul (I / 2)).add
    (hL₂.hasCauchyPV.const_mul (-(I / 2)))).congr_along_curve_off
    (g := fun z ↦ masslessPropagatorComplex (t : ℂ) z * ψ₀_ext ((x : ℂ) - z))
    {(t : ℂ), (-t : ℂ)} fun y _ hnot ↦ by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hyt : (y : ℂ) - (t : ℂ) ≠ 0 := sub_ne_zero.mpr hnot.1
      have hynt : (y : ℂ) - (-t : ℂ) ≠ 0 := sub_ne_zero.mpr hnot.2
      have hy2 : (y : ℂ) ^ 2 - (t : ℂ) ^ 2 ≠ 0 := by
        rw [sq_sub_sq]; exact mul_ne_zero (by simpa [sub_neg_eq_add] using hynt) hyt
      rw [masslessPropagatorComplex_apply]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, hyt, hynt, hy2]; ring
  rw [show (I / 2) * L₁ + -(I / 2) * L₂ = (I / 2) * L₁ - (I / 2) * L₂ by ring] at hPV
  exact ⟨L₁, L₂, hPV, ht1, ht2⟩

/-- Existence of the Cauchy principal value of `masslessPropagatorComplex t z * ψ₀_ext (x - z)`
along `[-R, R]` for compactly supported Lipschitz `ψ₀`. -/
theorem hasCauchyPV_masslessPropagatorComplex_mul {ψ₀ : ℝ → ℂ} {K : NNReal} {R₀ : ℝ}
    (hlip : LipschitzWith K ψ₀) (hsupp : ∀ u : ℝ, R₀ ≤ |u| → ψ₀ u = 0)
    {x t R : ℝ} (ht : 0 < t) (hR : max (|x| + R₀) t < R) {ψ₀_ext : ℂ → ℂ}
    (hext : ∀ u : ℝ, ψ₀_ext (u : ℂ) = ψ₀ u) :
    TauCeti.Contour.CauchyPVExists (fun y : ℝ ↦ (y : ℂ)) (-R) R
      (fun z ↦ masslessPropagatorComplex (t : ℂ) z * ψ₀_ext ((x : ℂ) - z)) :=
  let ⟨_, _, hPV, _, _⟩ := massless_pv_and_hilbert_limits hlip hsupp ht hR hext
  TauCeti.Contour.CauchyPVExists.intro hPV

/-- Repaired limiting-absorption (`t → t - i0⁺`) evaluation of the massless Salpeter wave
function for compactly supported Lipschitz initial data `ψ₀ : ℝ → ℂ`. -/
theorem tendsto_integral_salpeterPropagatorReg_zero_mul
    {ψ₀ : ℝ → ℂ} {K : NNReal} {R₀ : ℝ} (hlip : LipschitzWith K ψ₀) (hR₀ : 0 ≤ R₀)
    (hsupp : ∀ u : ℝ, R₀ ≤ |u| → ψ₀ u = 0) {x t R : ℝ} (ht : 0 < t)
    (hR : max (|x| + R₀) t < R) {ψ₀_ext : ℂ → ℂ}
    (hext : ∀ u : ℝ, ψ₀_ext (u : ℂ) = ψ₀ u) :
    Tendsto (fun eps : ℝ ↦ ∫ y : ℝ, salpeterPropagatorReg 0 eps y t * ψ₀ (x - y))
      (𝓝[>] 0)
      (𝓝 (TauCeti.Contour.cauchyPV (fun y : ℝ ↦ (y : ℂ)) (-R) R
          (fun z ↦ masslessPropagatorComplex (t : ℂ) z * ψ₀_ext ((x : ℂ) - z)) +
        (1 / 2 : ℂ) * ψ₀ (x - t) + (1 / 2 : ℂ) * ψ₀ (x + t))) := by
  let φ : ℝ → ℂ := fun y ↦ ψ₀ (x - y)
  have hcont_φ : Continuous φ := (lipschitz_shift hlip x).continuous
  have hbdd_φ : ∀ y : ℝ, ‖φ y‖ ≤ (K : ℝ) * (2 * R₀) :=
    fun y ↦ norm_le_of_lipschitz_supp hlip hR₀ hsupp (x - y)
  have hR_pos : 0 < R := ht.trans (lt_of_le_of_lt (le_max_right _ _) hR)
  have hsupp_φ := supp_shift hsupp (lt_of_le_of_lt (le_max_left _ _) hR)
  obtain ⟨L₁, L₂, hPV, ht_h1, ht_h2⟩ := massless_pv_and_hilbert_limits hlip hsupp ht hR hext
  have ht_p1 := (tendsto_integral_poissonKernel_mul hcont_φ hbdd_φ t).const_mul (1 / 2 : ℂ)
  have ht_p2 := (tendsto_integral_poissonKernel_mul hcont_φ hbdd_φ (-t)).const_mul (1 / 2 : ℂ)
  have h_eq : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      (∫ y : ℝ, salpeterPropagatorReg 0 eps y t * ψ₀ (x - y)) =
        ((I / 2) * ∫ y : ℝ, (hilbertRegKernel eps (y - t) : ℂ) * φ y) -
          ((I / 2) * ∫ y : ℝ, (hilbertRegKernel eps (y - (-t)) : ℂ) * φ y) +
          ((1 / 2 : ℂ) * ∫ y : ℝ, (poissonKernel eps (y - t) : ℂ) * φ y) +
          ((1 / 2 : ℂ) * ∫ y : ℝ, (poissonKernel eps (y - (-t)) : ℂ) * φ y) := by
    filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
    have hint_hilb : ∀ c : ℝ, Integrable (fun y : ℝ ↦ (hilbertRegKernel eps (y - c) : ℂ) * φ y) :=
      fun c ↦ by
        have hcomp : ∀ y ∉ Icc (-R) R, (hilbertRegKernel eps (y - c) : ℂ) * φ y = 0 := fun y hy ↦ by
          rw [show φ y = 0 from hsupp_φ y (by
            rw [mem_Icc, not_and_or, not_le, not_le] at hy
            rcases hy with h1 | h2
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith), mul_zero]
        have h1 : IntegrableOn (fun y : ℝ ↦ (hilbertRegKernel eps (y - c) : ℂ) * φ y)
            (Icc (-R) R) :=
          ((continuous_ofReal.comp ((continuous_hilbertRegKernel heps).comp
            (continuous_id.sub continuous_const))).mul hcont_φ).continuousOn.integrableOn_Icc
        have h2 : IntegrableOn (fun y : ℝ ↦ (hilbertRegKernel eps (y - c) : ℂ) * φ y)
            (Icc (-R) R)ᶜ :=
          integrableOn_zero.congr_fun (fun y hy ↦ (hcomp y hy).symm) measurableSet_Icc.compl
        rw [← integrableOn_univ, ← Set.union_compl_self (Icc (-R) R)]
        exact h1.union h2
    have h1 := (hint_hilb t).const_mul (I / 2)
    have h2 := (hint_hilb (-t)).const_mul (I / 2)
    have h3 := (integrable_poissonKernel_mul heps hcont_φ hbdd_φ t).const_mul (1 / 2 : ℂ)
    have h4 := (integrable_poissonKernel_mul heps hcont_φ hbdd_φ (-t)).const_mul (1 / 2 : ℂ)
    have h12 : Integrable (fun y : ℝ ↦
        (I / 2) * ((hilbertRegKernel eps (y - t) : ℂ) * φ y) -
          (I / 2) * ((hilbertRegKernel eps (y - (-t)) : ℂ) * φ y)) := h1.sub h2
    have h34 : Integrable (fun y : ℝ ↦
        (1 / 2 : ℂ) * ((poissonKernel eps (y - t) : ℂ) * φ y) +
          (1 / 2 : ℂ) * ((poissonKernel eps (y - (-t)) : ℂ) * φ y)) := h3.add h4
    calc ∫ y : ℝ, salpeterPropagatorReg 0 eps y t * ψ₀ (x - y)
        = ∫ y : ℝ, ((I / 2) * ((hilbertRegKernel eps (y - t) : ℂ) * φ y) -
            (I / 2) * ((hilbertRegKernel eps (y - (-t)) : ℂ) * φ y)) +
            ((1 / 2 : ℂ) * ((poissonKernel eps (y - t) : ℂ) * φ y) +
            (1 / 2 : ℂ) * ((poissonKernel eps (y - (-t)) : ℂ) * φ y)) := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only; rw [salpeterPropagatorReg_zero_eq heps y t]; dsimp only [φ]
          rw [sub_neg_eq_add]; ring
      _ = ((I / 2) * ∫ y : ℝ, (hilbertRegKernel eps (y - t) : ℂ) * φ y) -
            ((I / 2) * ∫ y : ℝ, (hilbertRegKernel eps (y - (-t)) : ℂ) * φ y) +
            ((1 / 2 : ℂ) * ∫ y : ℝ, (poissonKernel eps (y - t) : ℂ) * φ y) +
            ((1 / 2 : ℂ) * ∫ y : ℝ, (poissonKernel eps (y - (-t)) : ℂ) * φ y) := by
          rw [integral_add h12 h34, integral_sub h1 h2, integral_add h3 h4,
            integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]; ring
  have h_tend := (((ht_h1.const_mul (I / 2)).sub (ht_h2.const_mul (I / 2))).add ht_p1).add ht_p2
  rw [show (I / 2) * L₁ - (I / 2) * L₂ + (1 / 2 : ℂ) * φ t + (1 / 2 : ℂ) * φ (-t) =
      TauCeti.Contour.cauchyPV (fun y : ℝ ↦ (y : ℂ)) (-R) R
        (fun z ↦ masslessPropagatorComplex (t : ℂ) z * ψ₀_ext ((x : ℂ) - z)) +
        (1 / 2 : ℂ) * ψ₀ (x - t) + (1 / 2 : ℂ) * ψ₀ (x + t) by
    rw [hPV.cauchyPV_eq]; simp only [φ, sub_neg_eq_add]] at h_tend
  exact h_tend.congr' (h_eq.mono fun _ h ↦ h.symm)

/-! ### Harmonic Initial Wave Regularity and Massless Instantiation -/

/-- Global Lipschitz continuity of `harmonicInitialWave delta` for `0 < delta`. -/
theorem lipschitzWith_harmonicInitialWave {delta : ℝ} (hd : 0 < delta) :
    LipschitzWith ⟨Real.sqrt (2 / delta) * (Real.pi / delta), by positivity⟩
      (harmonicInitialWave delta) := by
  let clamp : ℝ → ℝ := fun u ↦ max (-(delta / 2)) (min (delta / 2) u)
  have hclamp_eq : ∀ u : ℝ, harmonicInitialWave delta u =
      ((Real.sqrt (2 / delta) * Real.cos (Real.pi * clamp u / delta) : ℝ) : ℂ) := by
    intro u; rw [harmonicInitialWave_apply]; by_cases hu : |u| < delta / 2
    · obtain ⟨h1, h2⟩ := abs_lt.mp hu
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h, show clamp u = u by
        dsimp only [clamp]; rw [min_eq_right h2.le, max_eq_right h1.le]]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu]; symm; rw [Complex.ofReal_eq_zero]
      rcases le_abs.mp (not_lt.mp hu) with hpos | hneg
      · have hc : clamp u = delta / 2 := by
          dsimp only [clamp]; rw [min_eq_left hpos, max_eq_right (by linarith)]
        rw [hc, show Real.pi * (delta / 2) / delta = Real.pi / 2 by field_simp [hd.ne'],
          Real.cos_pi_div_two, mul_zero]
      · have hle : u ≤ -(delta / 2) := by linarith
        have hc : clamp u = -(delta / 2) := by
          dsimp only [clamp]; rw [min_eq_right (hle.trans (by linarith)), max_eq_left hle]
        rw [hc, show Real.pi * (-(delta / 2)) / delta = -(Real.pi / 2) by field_simp [hd.ne'],
          Real.cos_neg, Real.cos_pi_div_two, mul_zero]
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, Real.dist_eq, hclamp_eq u, hclamp_eq v, ← Complex.ofReal_sub,
    ← mul_sub, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg (2 / delta))]
  have hcos : |Real.cos (Real.pi * clamp u / delta) - Real.cos (Real.pi * clamp v / delta)| ≤
      (Real.pi / delta) * |clamp u - clamp v| := by
    refine (Real.abs_cos_sub_cos_le _ _).trans_eq ?_
    rw [show Real.pi * clamp u / delta - Real.pi * clamp v / delta =
      (Real.pi / delta) * (clamp u - clamp v) by ring, abs_mul,
      abs_of_pos (div_pos Real.pi_pos hd)]
  have hmin : |min (delta / 2) u - min (delta / 2) v| ≤ |u - v| := by
    have hmeq : ∀ w : ℝ, min (delta / 2) w = -max (-w) (-(delta / 2)) := fun w ↦ by
      rcases le_total (delta / 2) w with h | h <;>
        [rw [min_eq_left h, max_eq_right (neg_le_neg h), neg_neg];
         rw [min_eq_right h, max_eq_left (neg_le_neg h), neg_neg]]
    rw [hmeq u, hmeq v, neg_sub_neg, abs_sub_comm]
    have hneg := abs_max_sub_max_le_abs (-u) (-v) (-(delta / 2))
    rw [show -u - -v = -(u - v) by ring, abs_neg] at hneg
    exact hneg
  have hcl : |clamp u - clamp v| ≤ |u - v| := by
    have h1 := abs_max_sub_max_le_abs (min (delta / 2) u) (min (delta / 2) v) (-(delta / 2))
    simpa only [clamp, max_comm (-(delta / 2))] using h1.trans hmin
  calc Real.sqrt (2 / delta) *
        |Real.cos (Real.pi * clamp u / delta) - Real.cos (Real.pi * clamp v / delta)|
      ≤ Real.sqrt (2 / delta) * ((Real.pi / delta) * |clamp u - clamp v|) :=
        mul_le_mul_of_nonneg_left hcos (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (2 / delta) * ((Real.pi / delta) * |u - v|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcl (by positivity))
          (Real.sqrt_nonneg _)
    _ = ↑(⟨Real.sqrt (2 / delta) * (Real.pi / delta), by positivity⟩ : ℝ≥0) * |u - v| := by
        dsimp only [NNReal.coe_mk]; ring

/-- Limiting-absorption (`t → t - i0⁺`) evaluation of the massless Salpeter wave function
specialized to the harmonic initial wave packet `harmonicInitialWave delta`. -/
theorem tendsto_integral_salpeterPropagatorReg_zero_harmonicInitialWave {delta x t R : ℝ}
    (hd : 0 < delta) (ht : 0 < t) (hR : max (|x| + delta / 2) t < R) :
    Tendsto (fun eps : ℝ ↦
        ∫ y : ℝ, salpeterPropagatorReg 0 eps y t * harmonicInitialWave delta (x - y))
      (𝓝[>] 0)
      (𝓝 (TauCeti.Contour.cauchyPV (fun y : ℝ ↦ (y : ℂ)) (-R) R
          (fun z ↦ masslessPropagatorComplex (t : ℂ) z *
            harmonicInitialWave delta (x - z.re)) +
        (1 / 2 : ℂ) * harmonicInitialWave delta (x - t) +
        (1 / 2 : ℂ) * harmonicInitialWave delta (x + t))) := by
  have hres := tendsto_integral_salpeterPropagatorReg_zero_mul
    (ψ₀ := harmonicInitialWave delta) (R₀ := delta / 2)
    (lipschitzWith_harmonicInitialWave hd) (by positivity)
    (fun u hu ↦ by
      rw [harmonicInitialWave_apply, ite_eq_right_iff]
      exact fun h ↦ absurd hu (not_le.mpr h))
    ht hR (ψ₀_ext := fun w : ℂ ↦ harmonicInitialWave delta w.re) (fun u ↦ by simp)
  simpa only [Complex.sub_re, Complex.ofReal_re] using hres

/-! ### Unitary $L^2$ Probability Conservation on Schwartz Space (`03:302-305`) -/

/-- Exact unitary Salpeter wave evolution of a Schwartz initial datum `ψ₀ : 𝓢(ℝ, ℂ)`:
$\psi(t, x) = \mathcal{F}^{-1}\bigl(u \mapsto \mathrm{e}^{-\mathrm{i} H_S(m, 2\pi u) t}
(\mathcal{F}\psi_0)(u)\bigr)(x)$. -/
def salpeterSchwartzWave (m t : ℝ) (ψ₀ : 𝓢(ℝ, ℂ)) (x : ℝ) : ℂ :=
  fourierInv (fun u : ℝ ↦
    exp (-I * (salpeterHamiltonian m (2 * Real.pi * u) : ℂ) * (t : ℂ)) * 𝓕 (ψ₀ : ℝ → ℂ) u) x

theorem salpeterSchwartzWave_def :
    salpeterSchwartzWave = fun (m t : ℝ) (ψ₀ : 𝓢(ℝ, ℂ)) (x : ℝ) ↦
      fourierInv (fun u : ℝ ↦
        exp (-I * (salpeterHamiltonian m (2 * Real.pi * u) : ℂ) * (t : ℂ)) *
          𝓕 (ψ₀ : ℝ → ℂ) u) x := by rfl

@[simp]
theorem salpeterSchwartzWave_apply (m t : ℝ) (ψ₀ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    salpeterSchwartzWave m t ψ₀ x =
      fourierInv (fun u : ℝ ↦
        exp (-I * (salpeterHamiltonian m (2 * Real.pi * u) : ℂ) * (t : ℂ)) *
          𝓕 (ψ₀ : ℝ → ℂ) u) x := by rfl

/-- At `t = 0`, `salpeterSchwartzWave` recovers the initial Schwartz datum `ψ₀`. -/
theorem salpeterSchwartzWave_zero (m : ℝ) (ψ₀ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    salpeterSchwartzWave m 0 ψ₀ x = ψ₀ x := by
  have hfour_int : Integrable (𝓕 (ψ₀ : ℝ → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 ψ₀).integrable
  simpa [salpeterSchwartzWave_apply] using
    congrFun (ψ₀.continuous.fourierInv_fourier_eq ψ₀.integrable hfour_int) x

/-- Pointwise convergence of the UV-regularized spatial convolution to `salpeterSchwartzWave`
as `ε → 0⁺` for every `m, x, t : ℝ` and Schwartz initial datum `ψ₀ : 𝓢(ℝ, ℂ)`. -/
theorem tendsto_propagatorReg_salpeterSchwartzWave (m x t : ℝ) (ψ₀ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun eps : ℝ ↦ ∫ x₀ : ℝ, salpeterPropagatorReg m eps (x - x₀) t * ψ₀ x₀)
      (𝓝[>] 0) (𝓝 (salpeterSchwartzWave m t ψ₀ x)) := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by positivity
  let G : ℝ → ℂ := fun u ↦ exp (((c * u * x : ℝ) : ℂ) * I) *
    (exp (-I * (salpeterHamiltonian m (c * u) : ℂ) * (t : ℂ)) * 𝓕 (ψ₀ : ℝ → ℂ) u)
  have hfour_int : Integrable (𝓕 (ψ₀ : ℝ → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 ψ₀).integrable
  have hcontH : Continuous (salpeterHamiltonian m) := by
    rw [salpeterHamiltonian_def]; fun_prop
  have hcontG : Continuous G := by
    refine (Complex.continuous_exp.comp (by fun_prop)).mul
      ((Complex.continuous_exp.comp ?_).mul
        (by rw [← SchwartzMap.fourier_coe]; exact (𝓕 ψ₀).continuous))
    exact Continuous.mul (Continuous.mul continuous_const
      (Complex.continuous_ofReal.comp (hcontH.comp (continuous_const.mul continuous_id))))
      continuous_const
  have hG_int : Integrable G := hfour_int.norm.mono' hcontG.aestronglyMeasurable
    (Eventually.of_forall fun u ↦ by
      dsimp only [G]
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        show -I * (salpeterHamiltonian m (c * u) : ℂ) * (t : ℂ) =
          ((-salpeterHamiltonian m (c * u) * t : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul])
  have hev : (fun eps : ℝ ↦ ∫ x₀ : ℝ, salpeterPropagatorReg m eps (x - x₀) t * ψ₀ x₀) =ᶠ[𝓝[>] 0]
      fun eps : ℝ ↦ ∫ u : ℝ, ((Real.exp (-eps * salpeterHamiltonian m (c * u)) : ℝ) : ℂ) * G u := by
    filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
    rw [show (∫ x₀ : ℝ, salpeterPropagatorReg m eps (x - x₀) t * ψ₀ x₀) =
        ∫ x₀ : ℝ, propagatorReg (salpeterHamiltonian m) 1 eps (x - x₀) t * ψ₀ x₀ by
      simp_rw [salpeterPropagatorReg_apply],
      propagatorReg_convolution_schwartz zero_lt_one eps x t hcontH.aestronglyMeasurable
        (by simpa using integrable_exp_neg_mul_salpeterHamiltonian heps m) ψ₀]
    simp only [Complex.ofReal_one, div_one]
    have hcomp := Measure.integral_comp_mul_left (fun p : ℝ ↦
      exp (-((eps : ℂ) + I * (t : ℂ)) * (salpeterHamiltonian m p : ℂ) +
        I * (p : ℂ) * (x : ℂ)) * ∫ x₀ : ℝ, exp (-I * (p : ℂ) * (x₀ : ℂ)) * ψ₀ x₀) c
    rw [Complex.real_smul, abs_of_pos (inv_pos.mpr hc), Complex.ofReal_inv] at hcomp
    rw [show (1 / (2 * (Real.pi : ℂ))) = (c : ℂ)⁻¹ by simp [c], ← hcomp]
    congr 1 with u; dsimp only [G]
    rw [Real.fourier_real_eq_integral_exp_smul, Complex.ofReal_exp, ← mul_assoc, ← mul_assoc,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · congr 1; simp only [c]; push_cast; ring
    · congr 1 with x₀; rw [smul_eq_mul]; congr 2; simp only [c]; push_cast; ring
  have hval : ∫ u : ℝ, (1 : ℂ) * G u = salpeterSchwartzWave m t ψ₀ x := by
    rw [salpeterSchwartzWave_apply, Real.fourierInv_eq']
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only [G]; rw [one_mul, smul_eq_mul, mul_assoc]; congr 1
    rw [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    simp only [c]; push_cast; ring
  refine (hval ▸ tendsto_integral_filter_of_dominated_convergence
      (F := fun eps u ↦ ((Real.exp (-eps * salpeterHamiltonian m (c * u)) : ℝ) : ℂ) * G u)
      (fun u ↦ Real.exp (max m 0) * ‖𝓕 (ψ₀ : ℝ → ℂ) u‖) ?_ ?_
      (hfour_int.norm.const_mul (Real.exp (max m 0))) ?_).congr' hev.symm
  · exact eventually_of_mem self_mem_nhdsWithin fun eps _ ↦
      ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (hcontH.comp (continuous_const.mul continuous_id))))).mul
          hcontG).aestronglyMeasurable
  · refine eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun eps hε ↦
      Eventually.of_forall fun u ↦ ?_
    have hHge : -m ≤ salpeterHamiltonian m (c * u) := by
      rw [salpeterHamiltonian_apply]; linarith [Real.sqrt_nonneg (m ^ 2 + (c * u) ^ 2)]
    have hle : Real.exp (-eps * salpeterHamiltonian m (c * u)) ≤ Real.exp (max m 0) :=
      Real.exp_le_exp.mpr <| by
        nlinarith [hε.1, hε.2, le_max_left m 0, le_max_right m 0]
    have hGu : ‖G u‖ = ‖𝓕 (ψ₀ : ℝ → ℂ) u‖ := by
      dsimp only [G]
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        show -I * (salpeterHamiltonian m (c * u) : ℂ) * (t : ℂ) =
          ((-salpeterHamiltonian m (c * u) * t : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hGu]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  · exact Eventually.of_forall fun u ↦ by
      simpa using ((by fun_prop : Continuous fun eps : ℝ ↦
        ((Real.exp (-eps * salpeterHamiltonian m (c * u)) : ℝ) : ℂ) * G u).tendsto 0).mono_left
          nhdsWithin_le_nhds

/-- Unitary $L^2$ probability conservation for `salpeterSchwartzWave` (`03:302-305`):
$\psi(t, \cdot) \in L^2(\mathbb{R})$ and $\int_{\mathbb{R}} \|\psi(t, x)\|^2\,\mathrm{d}x =
\int_{\mathbb{R}} \|\psi_0(x)\|^2\,\mathrm{d}x$ for all $m, t \in \mathbb{R}$. -/
theorem memLp_and_integral_norm_sq_salpeterSchwartzWave (m t : ℝ) (ψ₀ : 𝓢(ℝ, ℂ)) :
    MemLp (salpeterSchwartzWave m t ψ₀) 2 volume ∧
      (∫ x : ℝ, ‖salpeterSchwartzWave m t ψ₀ x‖ ^ 2) = ∫ x : ℝ, ‖ψ₀ x‖ ^ 2 := by
  let U : ℝ → ℂ := fun u ↦
    exp (-I * (salpeterHamiltonian m (2 * Real.pi * u) : ℂ) * (t : ℂ))
  let g : ℝ → ℂ := fun u ↦ U u * 𝓕 (ψ₀ : ℝ → ℂ) u
  have hUnorm : ∀ u : ℝ, ‖U u‖ = 1 := fun u ↦ by
    dsimp only [U]
    rw [show -I * (salpeterHamiltonian m (2 * Real.pi * u) : ℂ) * (t : ℂ) =
      ((-salpeterHamiltonian m (2 * Real.pi * u) * t : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hcontU : Continuous U := by
    refine Complex.continuous_exp.comp ?_
    exact Continuous.mul (Continuous.mul continuous_const
      (Complex.continuous_ofReal.comp ((by rw [salpeterHamiltonian_def]; fun_prop :
        Continuous (salpeterHamiltonian m)).comp (continuous_const.mul continuous_id))))
      continuous_const
  have hfour_int : Integrable (𝓕 (ψ₀ : ℝ → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 ψ₀).integrable
  have hfour_mem : MemLp (𝓕 (ψ₀ : ℝ → ℂ)) 2 volume := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 ψ₀).memLp 2
  have hg_meas : AEStronglyMeasurable g volume :=
    hcontU.aestronglyMeasurable.mul hfour_int.aestronglyMeasurable
  have hgnorm : ∀ u : ℝ, ‖g u‖ = ‖𝓕 (ψ₀ : ℝ → ℂ) u‖ := fun u ↦ by
    dsimp only [g]; rw [norm_mul, hUnorm u, one_mul]
  have hg_int : Integrable g :=
    hfour_int.norm.mono' hg_meas (Eventually.of_forall fun u ↦ (hgnorm u).le)
  have hg_mem : MemLp g 2 volume :=
    hfour_mem.mono hg_meas (Eventually.of_forall fun u ↦ (hgnorm u).le)
  have hfg_mem : MemLp (𝓕 g) 2 volume := hg_int.memLp_fourier_two hg_mem
  have hmp : MeasurePreserving (fun x : ℝ ↦ -x) volume volume :=
    Measure.measurePreserving_neg volume
  have hwave_eq : salpeterSchwartzWave m t ψ₀ = (𝓕 g) ∘ fun x : ℝ ↦ -x := by
    ext x; rw [salpeterSchwartzWave_apply, Function.comp_apply, Real.fourierInv_eq_fourier_neg]
  have hwave_mem : MemLp (salpeterSchwartzWave m t ψ₀) 2 volume := by
    rw [hwave_eq]; exact hfg_mem.comp_measurePreserving hmp
  refine ⟨hwave_mem, ?_⟩
  have heLp_g : eLpNorm g 2 volume = eLpNorm (𝓕 (ψ₀ : ℝ → ℂ)) 2 volume :=
    eLpNorm_congr_norm_ae hg_meas hfour_int.aestronglyMeasurable (Eventually.of_forall hgnorm)
  have heLp_eq : eLpNorm (salpeterSchwartzWave m t ψ₀) 2 volume = eLpNorm (ψ₀ : ℝ → ℂ) 2 volume :=
    calc eLpNorm (salpeterSchwartzWave m t ψ₀) 2 volume
        = eLpNorm (𝓕 g) 2 volume := by
          rw [hwave_eq, eLpNorm_comp_measurePreserving hfg_mem.aestronglyMeasurable hmp]
      _ = eLpNorm g 2 volume := hg_int.eLpNorm_fourier_two_eq hg_mem
      _ = eLpNorm (𝓕 (ψ₀ : ℝ → ℂ)) 2 volume := heLp_g
      _ = eLpNorm (ψ₀ : ℝ → ℂ) 2 volume :=
          ψ₀.integrable.eLpNorm_fourier_two_eq (ψ₀.memLp 2 volume)
  rw [hwave_mem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    (ψ₀.memLp 2 volume).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top] at heLp_eq
  have hnn₁ : 0 ≤ (∫ x : ℝ, ‖salpeterSchwartzWave m t ψ₀ x‖ ^ (2 : ENNReal).toReal) ^
      (2 : ENNReal).toReal⁻¹ :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
  have hnn₂ : 0 ≤ (∫ x : ℝ, ‖ψ₀ x‖ ^ (2 : ENNReal).toReal) ^ (2 : ENNReal).toReal⁻¹ :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
  have hpow := congrArg (fun r : ℝ ↦ r ^ (2 : ℝ))
    ((ENNReal.ofReal_eq_ofReal_iff hnn₁ hnn₂).mp heLp_eq)
  simp only [ENNReal.toReal_ofNat] at hpow
  rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    inv_mul_cancel₀ two_ne_zero, Real.rpow_one,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    inv_mul_cancel₀ two_ne_zero, Real.rpow_one] at hpow
  simpa only [Real.rpow_two] using hpow

/-- Convenience corollary: $L^2$-norm-squared conservation
$\int_{\mathbb{R}} \|\psi(t, x)\|^2\,\mathrm{d}x =
\int_{\mathbb{R}} \|\psi_0(x)\|^2\,\mathrm{d}x$. -/
theorem integral_norm_sq_salpeterSchwartzWave (m t : ℝ) (ψ₀ : 𝓢(ℝ, ℂ)) :
    (∫ x : ℝ, ‖salpeterSchwartzWave m t ψ₀ x‖ ^ 2) = ∫ x : ℝ, ‖ψ₀ x‖ ^ 2 :=
  (memLp_and_integral_norm_sq_salpeterSchwartzWave m t ψ₀).2

/-! ### Unitary $L^2(\mathbb{R})$ Extension by Density and `harmonicInitialWave` Instantiation -/

private def salpeterPhaseSymbol (m t u : ℝ) : ℂ :=
  exp (-I * (salpeterHamiltonian m (2 * Real.pi * u) : ℂ) * (t : ℂ))

private lemma continuous_salpeterPhaseSymbol (m t : ℝ) :
    Continuous (salpeterPhaseSymbol m t) := by
  refine Complex.continuous_exp.comp ?_
  exact Continuous.mul (Continuous.mul continuous_const
    (Complex.continuous_ofReal.comp ((by rw [salpeterHamiltonian_def]; fun_prop :
      Continuous (salpeterHamiltonian m)).comp (continuous_const.mul continuous_id))))
    continuous_const

private lemma norm_salpeterPhaseSymbol (m t u : ℝ) :
    ‖salpeterPhaseSymbol m t u‖ = 1 := by
  dsimp only [salpeterPhaseSymbol]
  rw [show -I * (salpeterHamiltonian m (2 * Real.pi * u) : ℂ) * (t : ℂ) =
    ((-salpeterHamiltonian m (2 * Real.pi * u) * t : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma salpeterPhaseSymbol_add (m t₁ t₂ u : ℝ) :
    salpeterPhaseSymbol m (t₁ + t₂) u =
      salpeterPhaseSymbol m t₁ u * salpeterPhaseSymbol m t₂ u := by
  dsimp only [salpeterPhaseSymbol]
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private lemma salpeterPhaseSymbol_zero (m u : ℝ) :
    salpeterPhaseSymbol m 0 u = 1 := by
  simp [salpeterPhaseSymbol]

private lemma memLp_salpeterPhaseSymbol_mul (m t : ℝ) (g : Lp (α := ℝ) ℂ 2) :
    MemLp (fun u : ℝ ↦ salpeterPhaseSymbol m t u * (g : ℝ → ℂ) u) 2 volume := by
  have hg := Lp.memLp g
  refine hg.mono ((continuous_salpeterPhaseSymbol m t).aestronglyMeasurable.mul
    hg.aestronglyMeasurable) (Eventually.of_forall fun u ↦ ?_)
  rw [norm_mul, norm_salpeterPhaseSymbol, one_mul]

private def salpeterPhaseMulMap (m t : ℝ) :
    Lp (α := ℝ) ℂ 2 →ₗ[ℂ] Lp (α := ℝ) ℂ 2 where
  toFun g := (memLp_salpeterPhaseSymbol_mul m t g).toLp
    (fun u : ℝ ↦ salpeterPhaseSymbol m t u * (g : ℝ → ℂ) u)
  map_add' g₁ g₂ := by
    refine Lp.ext ?_
    filter_upwards [(memLp_salpeterPhaseSymbol_mul m t (g₁ + g₂)).coeFn_toLp,
      (memLp_salpeterPhaseSymbol_mul m t g₁).coeFn_toLp,
      (memLp_salpeterPhaseSymbol_mul m t g₂).coeFn_toLp,
      Lp.coeFn_add ((memLp_salpeterPhaseSymbol_mul m t g₁).toLp
          (fun u : ℝ ↦ salpeterPhaseSymbol m t u * (g₁ : ℝ → ℂ) u))
        ((memLp_salpeterPhaseSymbol_mul m t g₂).toLp
          (fun u : ℝ ↦ salpeterPhaseSymbol m t u * (g₂ : ℝ → ℂ) u)),
      Lp.coeFn_add g₁ g₂] with u h12 h1 h2 hsum hgsum
    rw [h12, hsum, Pi.add_apply, h1, h2, hgsum, Pi.add_apply, mul_add]
  map_smul' c g := by
    refine Lp.ext ?_
    filter_upwards [(memLp_salpeterPhaseSymbol_mul m t (c • g)).coeFn_toLp,
      (memLp_salpeterPhaseSymbol_mul m t g).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_salpeterPhaseSymbol_mul m t g).toLp
        (fun u : ℝ ↦ salpeterPhaseSymbol m t u * (g : ℝ → ℂ) u)),
      Lp.coeFn_smul c g] with u hcg hg hsmul hcg'
    rw [RingHom.id_apply, hcg, hsmul, Pi.smul_apply, hcg', Pi.smul_apply, hg, smul_eq_mul,
      smul_eq_mul]
    ring

private lemma salpeterPhaseMulMap_ae_eq (m t : ℝ) (g : Lp (α := ℝ) ℂ 2) :
    (salpeterPhaseMulMap m t g : ℝ → ℂ) =ᵐ[volume]
      fun u : ℝ ↦ salpeterPhaseSymbol m t u * (g : ℝ → ℂ) u :=
  (memLp_salpeterPhaseSymbol_mul m t g).coeFn_toLp

private lemma salpeterPhaseMulMap_comp (m t₁ t₂ : ℝ) (g : Lp (α := ℝ) ℂ 2) :
    salpeterPhaseMulMap m (t₁ + t₂) g =
      salpeterPhaseMulMap m t₁ (salpeterPhaseMulMap m t₂ g) := by
  refine Lp.ext ?_
  filter_upwards [salpeterPhaseMulMap_ae_eq m (t₁ + t₂) g,
    salpeterPhaseMulMap_ae_eq m t₁ (salpeterPhaseMulMap m t₂ g),
    salpeterPhaseMulMap_ae_eq m t₂ g] with u h12 h1 h2
  rw [h12, h1, h2, salpeterPhaseSymbol_add, mul_assoc]

private lemma salpeterPhaseMulMap_zero (m : ℝ) (g : Lp (α := ℝ) ℂ 2) :
    salpeterPhaseMulMap m 0 g = g := by
  refine Lp.ext ?_
  filter_upwards [salpeterPhaseMulMap_ae_eq m 0 g] with u hu
  rw [hu, salpeterPhaseSymbol_zero, one_mul]

private def salpeterPhaseMultiplier (m t : ℝ) :
    Lp (α := ℝ) ℂ 2 ≃ₗᵢ[ℂ] Lp (α := ℝ) ℂ 2 where
  toLinearMap := salpeterPhaseMulMap m t
  invFun := salpeterPhaseMulMap m (-t)
  left_inv g := by
    change salpeterPhaseMulMap m (-t) (salpeterPhaseMulMap m t g) = g
    rw [← salpeterPhaseMulMap_comp, neg_add_cancel, salpeterPhaseMulMap_zero]
  right_inv g := by
    change salpeterPhaseMulMap m t (salpeterPhaseMulMap m (-t) g) = g
    rw [← salpeterPhaseMulMap_comp, add_neg_cancel, salpeterPhaseMulMap_zero]
  norm_map' g := by
    change ‖salpeterPhaseMulMap m t g‖ = ‖g‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    rw [eLpNorm_congr_norm_ae (Lp.memLp _).aestronglyMeasurable (Lp.memLp g).aestronglyMeasurable]
    filter_upwards [salpeterPhaseMulMap_ae_eq m t g] with u hu
    rw [hu, norm_mul, norm_salpeterPhaseSymbol, one_mul]

/-- Unitary Salpeter evolution operator on $L^2(\mathbb{R}, \mathbb{C})$ obtained by extending
the Fourier-multiplier evolution from Schwartz space $\mathcal{S}(\mathbb{R}, \mathbb{C})$
by density and isometry (`03:302-305`). -/
def salpeterWaveL2 (m t : ℝ) : Lp (α := ℝ) ℂ 2 ≃ₗᵢ[ℂ] Lp (α := ℝ) ℂ 2 :=
  (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).trans
    ((salpeterPhaseMultiplier m t).trans (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm)

theorem salpeterWaveL2_apply (m t : ℝ) (ψ₀ : Lp (α := ℝ) ℂ 2) :
    ((MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ) (salpeterWaveL2 m t ψ₀) : ℝ → ℂ) =ᵐ[volume]
      fun u : ℝ ↦ exp (-I * (salpeterHamiltonian m (2 * Real.pi * u) : ℂ) * (t : ℂ)) *
        ((MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ ψ₀ : Lp (α := ℝ) ℂ 2) : ℝ → ℂ) u := by
  simpa [salpeterWaveL2, salpeterPhaseMultiplier, salpeterPhaseSymbol] using
    salpeterPhaseMulMap_ae_eq m t ((MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ) ψ₀)

theorem salpeterWaveL2_zero (m : ℝ) (ψ₀ : Lp (α := ℝ) ℂ 2) :
    salpeterWaveL2 m 0 ψ₀ = ψ₀ := by
  simp [salpeterWaveL2, salpeterPhaseMultiplier, salpeterPhaseMulMap_zero]

theorem salpeterWaveL2_add (m t₁ t₂ : ℝ) (ψ₀ : Lp (α := ℝ) ℂ 2) :
    salpeterWaveL2 m (t₁ + t₂) ψ₀ = salpeterWaveL2 m t₁ (salpeterWaveL2 m t₂ ψ₀) := by
  simp only [salpeterWaveL2, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]
  congr 1
  exact salpeterPhaseMulMap_comp m t₁ t₂ _

/-- Exact $L^2$-norm conservation for every $\psi_0 \in L^2(\mathbb{R}, \mathbb{C})$. -/
theorem norm_salpeterWaveL2 (m t : ℝ) (ψ₀ : Lp (α := ℝ) ℂ 2) :
    ‖salpeterWaveL2 m t ψ₀‖ = ‖ψ₀‖ :=
  (salpeterWaveL2 m t).norm_map ψ₀

private lemma lp_norm_sq_eq_integral (f : Lp (α := ℝ) ℂ 2) :
    ‖f‖ ^ 2 = ∫ x : ℝ, ‖(f : ℝ → ℂ) x‖ ^ 2 := by
  have he := (Lp.memLp f).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  have hnn : 0 ≤ (∫ x : ℝ, ‖(f : ℝ → ℂ) x‖ ^ (2 : ENNReal).toReal) ^ (2 : ENNReal).toReal⁻¹ :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
  rw [Lp.norm_def, he, ENNReal.toReal_ofReal hnn]
  simp only [ENNReal.toReal_ofNat]
  rw [← Real.rpow_two, ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    inv_mul_cancel₀ two_ne_zero, Real.rpow_one]
  simp only [Real.rpow_two]

/-- Unitary $L^2$ probability conservation for all $\psi_0 \in L^2(\mathbb{R}, \mathbb{C})$:
$\int_{\mathbb{R}} \|(U(t)\psi_0)(x)\|^2\,\mathrm{d}x =
\int_{\mathbb{R}} \|\psi_0(x)\|^2\,\mathrm{d}x$. -/
theorem integral_norm_sq_salpeterWaveL2 (m t : ℝ) (ψ₀ : Lp (α := ℝ) ℂ 2) :
    (∫ x : ℝ, ‖(salpeterWaveL2 m t ψ₀ : ℝ → ℂ) x‖ ^ 2) =
      ∫ x : ℝ, ‖(ψ₀ : ℝ → ℂ) x‖ ^ 2 := by
  rw [← lp_norm_sq_eq_integral, ← lp_norm_sq_eq_integral, norm_salpeterWaveL2]

private lemma fourierInv_lp_eq_neg_fourier (y : Lp (α := ℝ) ℂ 2) :
    (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm y =
      Lp.compMeasurePreserving (fun x : ℝ ↦ -x) (Measure.measurePreserving_neg volume)
        ((MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ) y) := by
  let L₁ : Lp (α := ℝ) ℂ 2 →L[ℂ] Lp (α := ℝ) ℂ 2 :=
    (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm.toLinearIsometry.toContinuousLinearMap
  let L₂lin : Lp (α := ℝ) ℂ 2 →ₗ[ℂ] Lp (α := ℝ) ℂ 2 :=
    { toFun := fun z ↦ Lp.compMeasurePreserving (fun x : ℝ ↦ -x)
        (Measure.measurePreserving_neg volume) ((MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ) z)
      map_add' := fun z₁ z₂ ↦ by simp
      map_smul' := fun c z ↦ by
        rw [map_smul]
        refine Lp.ext ?_
        filter_upwards [Lp.coeFn_compMeasurePreserving (c • (Lp.fourierTransformₗᵢ ℝ ℂ) z)
            (Measure.measurePreserving_neg volume),
          Lp.coeFn_smul c (Lp.compMeasurePreserving (fun x : ℝ ↦ -x)
            (Measure.measurePreserving_neg volume) ((Lp.fourierTransformₗᵢ ℝ ℂ) z)),
          Lp.coeFn_compMeasurePreserving ((Lp.fourierTransformₗᵢ ℝ ℂ) z)
            (Measure.measurePreserving_neg volume),
          (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
            (Lp.coeFn_smul c ((Lp.fourierTransformₗᵢ ℝ ℂ) z))] with x hcz hsmul hz hsm
        simp only [Function.comp_apply, Pi.smul_apply, RingHom.id_apply] at hcz hsmul hz hsm ⊢
        change ((Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg volume)
            (c • (Lp.fourierTransformₗᵢ ℝ ℂ) z) : Lp (α := ℝ) ℂ 2) : ℝ → ℂ) x =
          ((c • Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg volume)
            ((Lp.fourierTransformₗᵢ ℝ ℂ) z) : Lp (α := ℝ) ℂ 2) : ℝ → ℂ) x
        rw [hcz, hsm, hsmul, hz] }
  let L₂ : Lp (α := ℝ) ℂ 2 →L[ℂ] Lp (α := ℝ) ℂ 2 :=
    L₂lin.mkContinuous 1 fun z ↦ by
      dsimp only [L₂lin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_compMeasurePreserving, (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map, one_mul]
  have heq : L₁ = L₂ := DFunLike.coe_injective <|
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := volume) (p := 2)
      ENNReal.ofNat_ne_top).equalizer L₁.continuous L₂.continuous <| funext fun f ↦ by
        change (Lp.fourierTransformₗᵢ ℝ ℂ).symm (f.toLp 2) =
          Lp.compMeasurePreserving (fun x : ℝ ↦ -x) (Measure.measurePreserving_neg volume)
            ((Lp.fourierTransformₗᵢ ℝ ℂ) (f.toLp 2))
        have hinv : (Lp.fourierTransformₗᵢ ℝ ℂ).symm (f.toLp 2) = (𝓕⁻ f).toLp 2 :=
          SchwartzMap.toLp_fourierInv_eq f
        have hfour : (Lp.fourierTransformₗᵢ ℝ ℂ) (f.toLp 2) = (𝓕 f).toLp 2 :=
          SchwartzMap.toLp_fourier_eq f
        rw [hinv, hfour]
        refine Lp.ext ?_
        filter_upwards [(𝓕⁻ f).coeFn_toLp 2 volume,
          Lp.coeFn_compMeasurePreserving ((𝓕 f).toLp 2) (Measure.measurePreserving_neg volume),
          (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
            ((𝓕 f).coeFn_toLp 2 volume)] with x hx1 hx2 hx3
        rw [hx1, hx2, Function.comp_apply, hx3, SchwartzMap.fourierInv_coe,
          Real.fourierInv_eq_fourier_neg, SchwartzMap.fourier_coe]
  exact congrArg (fun T : Lp (α := ℝ) ℂ 2 →L[ℂ] Lp (α := ℝ) ℂ 2 ↦ T y) heq

/-- Compatibility of `salpeterWaveL2` with `salpeterSchwartzWave` on Schwartz initial data. -/
theorem salpeterWaveL2_toLp_schwartz (m t : ℝ) (ψ₀ : 𝓢(ℝ, ℂ)) :
    salpeterWaveL2 m t (ψ₀.toLp 2) =
      (memLp_and_integral_norm_sq_salpeterSchwartzWave m t ψ₀).1.toLp
        (salpeterSchwartzWave m t ψ₀) := by
  let g : ℝ → ℂ := fun u ↦ salpeterPhaseSymbol m t u * 𝓕 (ψ₀ : ℝ → ℂ) u
  have hfour_int : Integrable (𝓕 (ψ₀ : ℝ → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 ψ₀).integrable
  have hfour_mem : MemLp (𝓕 (ψ₀ : ℝ → ℂ)) 2 volume := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 ψ₀).memLp 2
  have hg_meas : AEStronglyMeasurable g volume :=
    (continuous_salpeterPhaseSymbol m t).aestronglyMeasurable.mul hfour_int.aestronglyMeasurable
  have hgnorm : ∀ u : ℝ, ‖g u‖ = ‖𝓕 (ψ₀ : ℝ → ℂ) u‖ := fun u ↦ by
    dsimp only [g]; rw [norm_mul, norm_salpeterPhaseSymbol, one_mul]
  have hg_int : Integrable g :=
    hfour_int.norm.mono' hg_meas (Eventually.of_forall fun u ↦ (hgnorm u).le)
  have hg_mem : MemLp g 2 volume :=
    hfour_mem.mono hg_meas (Eventually.of_forall fun u ↦ (hgnorm u).le)
  have hmul_eq : salpeterPhaseMultiplier m t ((Lp.fourierTransformₗᵢ ℝ ℂ) (ψ₀.toLp 2)) =
      hg_mem.toLp g := by
    have hfour : (Lp.fourierTransformₗᵢ ℝ ℂ) (ψ₀.toLp 2) = (𝓕 ψ₀).toLp 2 :=
      SchwartzMap.toLp_fourier_eq ψ₀
    rw [hfour]
    refine Lp.ext ?_
    filter_upwards [salpeterPhaseMulMap_ae_eq m t ((𝓕 ψ₀).toLp 2), hg_mem.coeFn_toLp,
      (𝓕 ψ₀).coeFn_toLp 2 volume] with u hu1 hu2 hu3
    change (salpeterPhaseMulMap m t ((𝓕 ψ₀).toLp 2) : ℝ → ℂ) u = (hg_mem.toLp g : ℝ → ℂ) u
    rw [hu1, hu2, hu3, SchwartzMap.fourier_coe]
  rw [salpeterWaveL2, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, hmul_eq,
    fourierInv_lp_eq_neg_fourier]
  refine Lp.ext ?_
  have hfourier_ae : ⇑((Lp.fourierTransformₗᵢ ℝ ℂ) (hg_mem.toLp g)) =ᵐ[volume] 𝓕 g :=
    hg_int.coeFn_fourier_toLp hg_mem
  filter_upwards [Lp.coeFn_compMeasurePreserving ((Lp.fourierTransformₗᵢ ℝ ℂ) (hg_mem.toLp g))
      (Measure.measurePreserving_neg volume),
    (memLp_and_integral_norm_sq_salpeterSchwartzWave m t ψ₀).1.coeFn_toLp,
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hfourier_ae] with x hx1 hx2 hx3
  rw [hx1, Function.comp_apply, hx2, hx3, salpeterSchwartzWave_apply,
    Real.fourierInv_eq_fourier_neg]
  rfl

/-- Density approximation: every $L^2(\mathbb{R})$ initial datum and its Salpeter evolution are
approximated in $L^2(\mathbb{R})$ by Schwartz data and `salpeterSchwartzWave`. -/
theorem exists_schwartz_tendsto_salpeterWaveL2 (m t : ℝ) (ψ₀ : Lp (α := ℝ) ℂ 2) :
    ∃ ψ : ℕ → 𝓢(ℝ, ℂ),
      Tendsto (fun n : ℕ ↦ (ψ n).toLp 2) atTop (𝓝 ψ₀) ∧
      Tendsto (fun n : ℕ ↦ (memLp_and_integral_norm_sq_salpeterSchwartzWave m t (ψ n)).1.toLp
        (salpeterSchwartzWave m t (ψ n))) atTop (𝓝 (salpeterWaveL2 m t ψ₀)) := by
  have hdense := SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := volume) (p := 2)
    ENNReal.ofNat_ne_top
  have hmem (n : ℕ) : ∃ φ : 𝓢(ℝ, ℂ), ‖φ.toLp 2 volume - ψ₀‖ < 1 / ((n : ℝ) + 1) := by
    have hball : ψ₀ ∈ closure (Set.range (SchwartzMap.toLpCLM ℝ ℂ 2 volume)) := hdense ψ₀
    rw [Metric.mem_closure_iff] at hball
    obtain ⟨y, ⟨φ, rfl⟩, hy⟩ := hball (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨φ, by rw [← dist_eq_norm, dist_comm]; simpa [SchwartzMap.toLpCLM_apply] using hy⟩
  choose ψ hψ_bd using hmem
  have hψ : Tendsto (fun n : ℕ ↦ (ψ n).toLp 2) atTop (𝓝 ψ₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    exact (hψ_bd n).trans_le (hN.le.trans' (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hn)))
  refine ⟨ψ, hψ, ?_⟩
  have ht := ((salpeterWaveL2 m t).continuous.tendsto ψ₀).comp hψ
  exact ht.congr fun n ↦ salpeterWaveL2_toLp_schwartz m t (ψ n)

/-- Square-integrability of the cornered compactly supported `harmonicInitialWave delta`. -/
theorem memLp_harmonicInitialWave {delta : ℝ} (hd : 0 < delta) :
    MemLp (harmonicInitialWave delta) 2 volume := by
  have hsupp : HasCompactSupport (harmonicInitialWave delta) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      ((harmonicInitialWave_support delta).trans fun x ⟨hx1, hx2⟩ ↦ ⟨hx1.le, hx2.le⟩)
  exact (continuous_harmonicInitialWave hd).memLp_of_hasCompactSupport hsupp

/-- Direct instantiation of unitary $L^2$ probability conservation on `harmonicInitialWave delta`:
$\int_{\mathbb{R}} \|(U(t)\psi_0)(x)\|^2\,\mathrm{d}x = 1$ for all $m, t \in \mathbb{R}$ and
$\delta > 0$. -/
theorem integral_norm_sq_salpeterWaveL2_harmonicInitialWave (m t : ℝ) {delta : ℝ}
    (hd : 0 < delta) :
    (∫ x : ℝ, ‖(salpeterWaveL2 m t
        ((memLp_harmonicInitialWave hd).toLp (harmonicInitialWave delta)) : ℝ → ℂ) x‖ ^ 2) = 1 := by
  rw [integral_norm_sq_salpeterWaveL2]
  have hcongr : ∫ x : ℝ, ‖((memLp_harmonicInitialWave hd).toLp (harmonicInitialWave delta) :
      ℝ → ℂ) x‖ ^ 2 = ∫ x : ℝ, ‖harmonicInitialWave delta x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_harmonicInitialWave hd).coeFn_toLp] with x hx
    rw [hx]
  rw [hcongr, integral_norm_sq_harmonicInitialWave hd]

end Papers.arxiv_2407_00096

end
