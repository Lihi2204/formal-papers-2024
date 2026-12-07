module

/- Source paper attribution (adapted work):
   Adapted from: Fabián Crocce and Ernesto Mordecki, "Optimal stopping for Markov processes with
   positive jumps", arXiv:2411.08796 (v1), https://arxiv.org/abs/2411.08796. Copyright (c) 2024
   Fabián Crocce and Ernesto Mordecki, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.SpecialFunctions.Mehler
public import Papers.arxiv_2411_08796.LevyOUSDE.CharFun

/-!
# Explicit Complex Error-Function Green Fourier Transforms for Ornstein–Uhlenbeck Examples

Explicit closed-form evaluations in terms of the entire complex error function `Complex.erf` for
the Fourier transform $\widehat{G}_\alpha(x, z) = \int_0^\infty e^{-\alpha t}
\mathbb{E}_x[e^{i z X_t}]\,dt$ of the Green kernel in the two worked Ornstein–Uhlenbeck examples
of Section 4 (`lines 909–956` of `arXiv:2411.08796v1`):

1. **Complex Gaussian–error-function antiderivatives**: exact interval integrals of
   $e^{i \zeta x + \zeta^2 / 4}$ and $e^{i \zeta x + \zeta^2 / 4} (\beta - i \zeta)$ along `[0, z]`
   expressed via `Complex.erf ((x : ℂ) - Complex.I * (z : ℂ) / 2) - Complex.erf (x : ℂ)`.
2. **Jump-diffusion Ornstein–Uhlenbeck example** ($\alpha = \gamma = \lambda = 1$, $\sigma = 1$,
   symbolic $\beta > 0$ and specialized $\beta = 1$, `lines 909–916`): closed-form expression
   `exampleJumpOUGreenFourierFormula`, sign-cancelling identity with the integral representation
   for all nonzero real frequencies $z \neq 0$, equality with the Laplace–Fourier integral of
   `levyOUCharFun 1 1 1 β x t z`, and punctured-origin limit $1$ as $z \to 0$.
3. **Pure-diffusion Ornstein–Uhlenbeck example** ($\alpha = \gamma = 1$, $\sigma = 1$,
   $\lambda = 0$, `lines 937–944`): closed-form expression
   `exampleDiffusionOUGreenFourierFormula`, sign-cancelling identity with the integral
   representation for all $z \neq 0$, equality with the Laplace–Fourier integral of
   `levyOUCharFun 1 1 0 β x t z`, and punctured-origin limit $1$ as $z \to 0$.

## Main declarations

* `Papers.«arxiv-2411.08796».intervalIntegral_exp_I_mul_add_quarter_sq`,
  `Papers.«arxiv-2411.08796».intervalIntegral_exp_I_mul_add_quarter_sq_mul_sub`.
* `Papers.«arxiv-2411.08796».exampleJumpOUGreenFourierFormula`,
  `Papers.«arxiv-2411.08796».exampleJumpOUGreenFourierFormula_def`,
  `Papers.«arxiv-2411.08796».exampleJumpOUGreenFourierFormula_apply`,
  `Papers.«arxiv-2411.08796».exampleJumpOUGreenIntegral_eq_erf`,
  `Papers.«arxiv-2411.08796».integral_exp_neg_mul_levyOUCharFun_one_eq_erf`,
  `Papers.«arxiv-2411.08796».integral_exp_neg_mul_levyOUCharFun_all_one_eq_erf`,
  `Papers.«arxiv-2411.08796».tendsto_exampleJumpOUGreenFourierFormula_zero`.
* `Papers.«arxiv-2411.08796».exampleDiffusionOUGreenFourierFormula`,
  `Papers.«arxiv-2411.08796».exampleDiffusionOUGreenFourierFormula_def`,
  `Papers.«arxiv-2411.08796».exampleDiffusionOUGreenFourierFormula_apply`,
  `Papers.«arxiv-2411.08796».exampleDiffusionOUGreenIntegral_eq_erf`,
  `Papers.«arxiv-2411.08796».integral_exp_neg_mul_levyOUCharFun_zero_jump_eq_erf`,
  `Papers.«arxiv-2411.08796».tendsto_exampleDiffusionOUGreenFourierFormula_zero`.

## Source correspondence

* `crocce_mordecki_OSP_jumps.tex` (`arXiv:2411.08796v1`, Section 4, `Eq. (24)`):
  * Jump Ornstein–Uhlenbeck example (`lines 909–916`):
    `intervalIntegral_exp_I_mul_add_quarter_sq_mul_sub`,
    `exampleJumpOUGreenFourierFormula`, `exampleJumpOUGreenIntegral_eq_erf`,
    `integral_exp_neg_mul_levyOUCharFun_one_eq_erf`,
    `integral_exp_neg_mul_levyOUCharFun_all_one_eq_erf`,
    `tendsto_exampleJumpOUGreenFourierFormula_zero`.
  * Diffusion Ornstein–Uhlenbeck example (`lines 937–944`):
    `intervalIntegral_exp_I_mul_add_quarter_sq`,
    `exampleDiffusionOUGreenFourierFormula`, `exampleDiffusionOUGreenIntegral_eq_erf`,
    `integral_exp_neg_mul_levyOUCharFun_zero_jump_eq_erf`,
    `tendsto_exampleDiffusionOUGreenFourierFormula_zero`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2411_08796

/-! ### Complex Gaussian–error-function antiderivatives -/

section ComplexErfAntiderivatives

private lemma hasDerivAt_erf_antideriv (x ζ : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ Complex.I * (Real.sqrt Real.pi : ℂ) * Complex.exp ((x : ℂ) ^ 2) *
        Complex.erf ((x : ℂ) - Complex.I * (u : ℂ) / 2))
      (Complex.exp (Complex.I * (ζ : ℂ) * (x : ℂ) + (ζ : ℂ) ^ 2 / 4)) ζ := by
  have hγ : HasDerivAt (fun u : ℝ ↦ (x : ℂ) - Complex.I * (u : ℂ) / 2) (-Complex.I / 2) ζ := by
    have hid : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 ζ := Complex.ofRealCLM.hasDerivAt
    have hm := (hid.const_mul Complex.I).div_const (2 : ℂ)
    exact ((hasDerivAt_const ζ (x : ℂ)).sub hm).congr_deriv (by ring)
  have herf := ((Complex.hasDerivAt_erf ((x : ℂ) - Complex.I * (ζ : ℂ) / 2)).comp ζ hγ).const_mul
    (Complex.I * (Real.sqrt Real.pi : ℂ) * Complex.exp ((x : ℂ) ^ 2))
  refine herf.congr_deriv ?_
  have hsq : -((x : ℂ) - Complex.I * (ζ : ℂ) / 2) ^ 2 =
      -(x : ℂ) ^ 2 + (Complex.I * (ζ : ℂ) * (x : ℂ) + (ζ : ℂ) ^ 2 / 4) := by
    linear_combination (-(ζ : ℂ) ^ 2 / 4) * Complex.I_sq
  have hexp_cancel : Complex.exp ((x : ℂ) ^ 2) * Complex.exp (-(x : ℂ) ^ 2) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hsq, Complex.exp_add]
  have hcoeff : Complex.I * (Real.sqrt Real.pi : ℂ) * (2 / (Real.sqrt Real.pi : ℂ)) *
      (-Complex.I / 2) = 1 := by
    field_simp [hpi]
    linear_combination -Complex.I_sq
  calc
    Complex.I * (Real.sqrt Real.pi : ℂ) * Complex.exp ((x : ℂ) ^ 2) *
        ((2 / (Real.sqrt Real.pi : ℂ) *
          (Complex.exp (-(x : ℂ) ^ 2) *
            Complex.exp (Complex.I * (ζ : ℂ) * (x : ℂ) + (ζ : ℂ) ^ 2 / 4))) *
          (-Complex.I / 2))
      = (Complex.I * (Real.sqrt Real.pi : ℂ) * (2 / (Real.sqrt Real.pi : ℂ)) * (-Complex.I / 2)) *
          (Complex.exp ((x : ℂ) ^ 2) * Complex.exp (-(x : ℂ) ^ 2)) *
          Complex.exp (Complex.I * (ζ : ℂ) * (x : ℂ) + (ζ : ℂ) ^ 2 / 4) := by ring
    _ = Complex.exp (Complex.I * (ζ : ℂ) * (x : ℂ) + (ζ : ℂ) ^ 2 / 4) := by
        rw [hcoeff, hexp_cancel, one_mul, one_mul]

private lemma hasDerivAt_erf_mul_sub_antideriv (β x ζ : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ Complex.I * (Real.sqrt Real.pi : ℂ) * Complex.exp ((x : ℂ) ^ 2) *
          ((β : ℂ) - 2 * (x : ℂ)) * Complex.erf ((x : ℂ) - Complex.I * (u : ℂ) / 2) -
        2 * Complex.I * Complex.exp (Complex.I * (u : ℂ) * (x : ℂ) + (u : ℂ) ^ 2 / 4))
      (Complex.exp (Complex.I * (ζ : ℂ) * (x : ℂ) + (ζ : ℂ) ^ 2 / 4) *
        ((β : ℂ) - Complex.I * (ζ : ℂ))) ζ := by
  have h1 : HasDerivAt
      (fun u : ℝ ↦ Complex.I * (Real.sqrt Real.pi : ℂ) * Complex.exp ((x : ℂ) ^ 2) *
        ((β : ℂ) - 2 * (x : ℂ)) * Complex.erf ((x : ℂ) - Complex.I * (u : ℂ) / 2))
      (Complex.exp (Complex.I * (ζ : ℂ) * (x : ℂ) + (ζ : ℂ) ^ 2 / 4) *
        ((β : ℂ) - 2 * (x : ℂ))) ζ := by
    have hm := (hasDerivAt_erf_antideriv x ζ).mul_const ((β : ℂ) - 2 * (x : ℂ))
    exact hm.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by dsimp; ring)
  have hid : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 ζ := Complex.ofRealCLM.hasDerivAt
  have hsq : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ 2 / 4) ((ζ : ℂ) / 2) ζ := by
    have hp : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * (u : ℂ)) (1 * (ζ : ℂ) + (ζ : ℂ) * 1) ζ :=
      hid.mul hid
    exact (hp.div_const (4 : ℂ)).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by dsimp; ring) |>.congr_deriv (by ring)
  have hlin : HasDerivAt (fun u : ℝ ↦ Complex.I * (u : ℂ) * (x : ℂ))
      (Complex.I * (x : ℂ)) ζ := by
    simpa using (hid.const_mul Complex.I).mul_const (x : ℂ)
  have h2 : HasDerivAt
      (fun u : ℝ ↦ 2 * Complex.I * Complex.exp (Complex.I * (u : ℂ) * (x : ℂ) + (u : ℂ) ^ 2 / 4))
      (2 * Complex.I * (Complex.exp (Complex.I * (ζ : ℂ) * (x : ℂ) + (ζ : ℂ) ^ 2 / 4) *
        (Complex.I * (x : ℂ) + (ζ : ℂ) / 2))) ζ :=
    ((hlin.add hsq).cexp).const_mul (2 * Complex.I)
  refine (h1.sub h2).congr_deriv ?_
  linear_combination
    (-2 * (x : ℂ) * Complex.exp (Complex.I * (ζ : ℂ) * (x : ℂ) + (ζ : ℂ) ^ 2 / 4)) *
      Complex.I_sq

/-- Exact interval integral of $\zeta \mapsto \exp(i \zeta x + \zeta^2 / 4)$ on `[0, z]` in terms
of `Complex.erf`, valid for all `x z : ℝ`. -/
theorem intervalIntegral_exp_I_mul_add_quarter_sq (x z : ℝ) :
    (∫ ζ in (0 : ℝ)..z, Complex.exp (Complex.I * (ζ : ℂ) * (x : ℂ) + (ζ : ℂ) ^ 2 / 4)) =
      Complex.I * (Real.sqrt Real.pi : ℂ) * Complex.exp ((x : ℂ) ^ 2) *
        (Complex.erf ((x : ℂ) - Complex.I * (z : ℂ) / 2) - Complex.erf (x : ℂ)) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun ζ _ ↦ hasDerivAt_erf_antideriv x ζ)
    (Continuous.intervalIntegrable (by fun_prop) 0 z)
  rw [hftc]
  simp only [Complex.ofReal_zero, mul_zero, zero_div, sub_zero]
  ring

/-- Exact interval integral of $\zeta \mapsto \exp(i \zeta x + \zeta^2 / 4) (\beta - i \zeta)$ on
`[0, z]` in terms of `Complex.erf`, valid for all `β x z : ℝ`. -/
theorem intervalIntegral_exp_I_mul_add_quarter_sq_mul_sub (β x z : ℝ) :
    (∫ ζ in (0 : ℝ)..z,
        Complex.exp (Complex.I * (ζ : ℂ) * (x : ℂ) + (ζ : ℂ) ^ 2 / 4) *
          ((β : ℂ) - Complex.I * (ζ : ℂ))) =
      Complex.I * (Real.sqrt Real.pi : ℂ) * Complex.exp ((x : ℂ) ^ 2) *
          ((β : ℂ) - 2 * (x : ℂ)) *
          (Complex.erf ((x : ℂ) - Complex.I * (z : ℂ) / 2) - Complex.erf (x : ℂ)) -
        2 * Complex.I * (Complex.exp (Complex.I * (z : ℂ) * (x : ℂ) + (z : ℂ) ^ 2 / 4) - 1) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun ζ _ ↦ hasDerivAt_erf_mul_sub_antideriv β x ζ)
    (Continuous.intervalIntegrable (by fun_prop) 0 z)
  rw [hftc]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, add_zero, sub_zero, Complex.exp_zero]
  ring

end ComplexErfAntiderivatives

/-! ### Shared sign-cancellation, improper-integral, and slope helpers -/

section SharedHelpers

private lemma ofReal_abs_inv_mul_intervalIntegral_abs_div (g : ℝ → ℂ) {z : ℝ} (hz : z ≠ 0) :
    ((|z|⁻¹ : ℝ) : ℂ) *
        (∫ ζ in (0 : ℝ)..z, g ζ * (((|ζ| / ζ) : ℝ) : ℂ)) =
      (z : ℂ)⁻¹ * ∫ ζ in (0 : ℝ)..z, g ζ := by
  rcases lt_or_gt_of_ne hz with hz_neg | hz_pos
  · have hcongr : (∫ ζ in (0 : ℝ)..z, g ζ * (((|ζ| / ζ) : ℝ) : ℂ)) =
        ∫ ζ in (0 : ℝ)..z, -g ζ := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae0 : ∀ᵐ ζ : ℝ ∂volume, ζ ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [hae0] with ζ hζ0 hζ_mem
      rw [uIoc_comm, uIoc_of_le hz_neg.le] at hζ_mem
      have hζ_neg : ζ < 0 := lt_of_le_of_ne hζ_mem.2 hζ0
      rw [abs_of_neg hζ_neg, neg_div, div_self hζ0, Complex.ofReal_neg, Complex.ofReal_one,
        mul_neg, mul_one]
    rw [abs_of_neg hz_neg, inv_neg, Complex.ofReal_neg, Complex.ofReal_inv, hcongr,
      intervalIntegral.integral_neg, neg_mul_neg]
  · have hcongr : (∫ ζ in (0 : ℝ)..z, g ζ * (((|ζ| / ζ) : ℝ) : ℂ)) =
        ∫ ζ in (0 : ℝ)..z, g ζ := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun ζ hζ_mem ↦ ?_)
      rw [uIoc_of_le hz_pos.le] at hζ_mem
      rw [abs_of_pos hζ_mem.1, div_self hζ_mem.1.ne', Complex.ofReal_one, mul_one]
    rw [abs_of_pos hz_pos, Complex.ofReal_inv, hcongr]

private lemma integral_Ioi_exp_neg_mul_comp_eq {F f : ℝ → ℂ} (hf_cont : Continuous f)
    (hderiv : ∀ ζ : ℝ, HasDerivAt F (f ζ) ζ) {z : ℝ} (hz : z ≠ 0) :
    (∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * f (z * Real.exp (-t))) =
      (z : ℂ)⁻¹ * (F z - F 0) := by
  have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  let G : ℝ → ℂ := fun t ↦ -(z : ℂ)⁻¹ * F (z * Real.exp (-t))
  have hG_deriv : ∀ t : ℝ, HasDerivAt G ((Real.exp (-t) : ℂ) * f (z * Real.exp (-t))) t := by
    intro t
    have hinner : HasDerivAt (fun u : ℝ ↦ z * Real.exp (-u)) (-z * Real.exp (-t)) t := by
      simpa [mul_neg, neg_mul] using ((hasDerivAt_id t).neg.exp.const_mul z)
    have hcomp := ((hderiv (z * Real.exp (-t))).scomp t hinner).const_mul (-(z : ℂ)⁻¹)
    refine hcomp.congr_deriv ?_
    rw [Complex.real_smul]
    push_cast
    field_simp [hzC]
  obtain ⟨C, hC⟩ := isCompact_uIcc.bddAbove_image
    (hf_cont.norm.continuousOn : ContinuousOn (fun u ↦ ‖f u‖) (uIcc 0 z))
  have hint : IntegrableOn (fun t : ℝ ↦ (Real.exp (-t) : ℂ) * f (z * Real.exp (-t)))
      (Ioi (0 : ℝ)) volume := by
    have hexp_int : IntegrableOn (fun t : ℝ ↦ max C 0 * Real.exp (-1 * t))
        (Ioi (0 : ℝ)) volume :=
      (exp_neg_integrableOn_Ioi 0 zero_lt_one).const_mul (max C 0)
    refine hexp_int.mono'
      ((Complex.continuous_ofReal.comp (by fun_prop)).mul
        (hf_cont.comp (by fun_prop))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hmem : z * Real.exp (-t) ∈ uIcc (0 : ℝ) z := by
      rcases le_total 0 z with hz0 | hz0
      · rw [uIcc_of_le hz0]
        exact ⟨mul_nonneg hz0 (Real.exp_nonneg _),
          mul_le_of_le_one_right hz0 hexp_le⟩
      · rw [uIcc_of_ge hz0]
        exact ⟨le_mul_of_le_one_right hz0 hexp_le,
          mul_nonpos_of_nonpos_of_nonneg hz0 (Real.exp_nonneg _)⟩
    have hf_le : ‖f (z * Real.exp (-t))‖ ≤ max C 0 :=
      (hC (mem_image_of_mem _ hmem)).trans (le_max_left _ _)
    rw [norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _), neg_one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hf_le (Real.exp_nonneg _)
  have hlim_int : Tendsto
      (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, (Real.exp (-t) : ℂ) * f (z * Real.exp (-t)))
      atTop (𝓝 (∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * f (z * Real.exp (-t)))) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have heval : ∀ T : ℝ,
      (∫ t in (0 : ℝ)..T, (Real.exp (-t) : ℂ) * f (z * Real.exp (-t))) =
        (z : ℂ)⁻¹ * (F z - F (z * Real.exp (-T))) := fun T ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hG_deriv t)
      (Continuous.intervalIntegrable
        ((Complex.continuous_ofReal.comp (by fun_prop)).mul (hf_cont.comp (by fun_prop))) 0 T)
    rw [hftc]
    dsimp [G]
    rw [neg_zero, Real.exp_zero, mul_one]
    ring
  have hlim_rhs : Tendsto (fun T : ℝ ↦ (z : ℂ)⁻¹ * (F z - F (z * Real.exp (-T))))
      atTop (𝓝 ((z : ℂ)⁻¹ * (F z - F 0))) := by
    have hexp0 : Tendsto (fun T : ℝ ↦ z * Real.exp (-T)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul z
    have hF0 : Tendsto (fun T : ℝ ↦ F (z * Real.exp (-T))) atTop (𝓝 (F 0)) :=
      (hderiv 0).continuousAt.tendsto.comp hexp0
    exact (tendsto_const_nhds.sub hF0).const_mul (z : ℂ)⁻¹
  exact tendsto_nhds_unique hlim_int (hlim_rhs.congr' (Eventually.of_forall fun T ↦ (heval T).symm))

private lemma tendsto_inv_mul_sub_zero {F : ℝ → ℂ} {w : ℂ} (h : HasDerivAt F w 0) :
    Tendsto (fun z : ℝ ↦ (z : ℂ)⁻¹ * (F z - F 0)) (𝓝[≠] 0) (𝓝 w) := by
  have hsl := h.tendsto_slope_zero
  refine hsl.congr fun z ↦ ?_
  rw [zero_add, Complex.real_smul, Complex.ofReal_inv]

private lemma exp_charFun_arg_split (x z t : ℝ) :
    Complex.exp (Complex.I * (z : ℂ) * (x : ℂ) * Complex.exp (-((1 : ℝ) : ℂ) * (t : ℂ)) -
        ((1 ^ 2 * z ^ 2 / (4 * 1) * (1 - Real.exp (-2 * 1 * t)) : ℝ) : ℂ)) =
      Complex.exp (-(z : ℂ) ^ 2 / 4) *
        Complex.exp (Complex.I * ((z * Real.exp (-t) : ℝ) : ℂ) * (x : ℂ) +
          ((z * Real.exp (-t) : ℝ) : ℂ) ^ 2 / 4) := by
  have he1 : Complex.exp (-((1 : ℝ) : ℂ) * (t : ℂ)) = (Real.exp (-t) : ℂ) := by
    rw [show -((1 : ℝ) : ℂ) * (t : ℂ) = ((-t : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_exp]
  have he2 : Real.exp (-2 * 1 * t) = Real.exp (-t) ^ 2 := by
    rw [show -2 * 1 * t = (2 : ℕ) * (-t) by push_cast; ring, Real.exp_nat_mul]
  rw [he1, he2, ← Complex.exp_add]
  congr 1
  push_cast
  ring

end SharedHelpers

/-! ### Jump-diffusion Ornstein–Uhlenbeck example (`α = γ = λ = 1`) -/

section JumpOUExample

/-- Explicit complex error-function formula for the Green-kernel Fourier transform
$\widehat{G}_1(x, z)$ of the Lévy-driven Ornstein–Uhlenbeck process with unit discount rate, mean
reversion, volatility, and jump arrival rate (`α = γ = σ = λ = 1`) and jump decay parameter `β`. -/
def exampleJumpOUGreenFourierFormula (β x z : ℝ) : ℂ :=
  (Complex.exp (-(z : ℂ) ^ 2 / 4) * (z : ℂ)⁻¹ * ((β : ℂ) - Complex.I * (z : ℂ))⁻¹) *
    (Complex.I * (Real.sqrt Real.pi : ℂ) * Complex.exp ((x : ℂ) ^ 2) * ((β : ℂ) - 2 * (x : ℂ)) *
        (Complex.erf ((x : ℂ) - Complex.I * (z : ℂ) / 2) - Complex.erf (x : ℂ)) -
      2 * Complex.I * (Complex.exp (Complex.I * (z : ℂ) * (x : ℂ) + (z : ℂ) ^ 2 / 4) - 1))

/-- Definitional unfolding of `ProbabilityTheory.exampleJumpOUGreenFourierFormula`. -/
theorem exampleJumpOUGreenFourierFormula_def (β x z : ℝ) :
    exampleJumpOUGreenFourierFormula β x z =
      (Complex.exp (-(z : ℂ) ^ 2 / 4) * (z : ℂ)⁻¹ * ((β : ℂ) - Complex.I * (z : ℂ))⁻¹) *
        (Complex.I * (Real.sqrt Real.pi : ℂ) * Complex.exp ((x : ℂ) ^ 2) *
            ((β : ℂ) - 2 * (x : ℂ)) *
            (Complex.erf ((x : ℂ) - Complex.I * (z : ℂ) / 2) - Complex.erf (x : ℂ)) -
          2 * Complex.I *
            (Complex.exp (Complex.I * (z : ℂ) * (x : ℂ) + (z : ℂ) ^ 2 / 4) - 1)) := by
  rw [exampleJumpOUGreenFourierFormula]

@[simp, grind =]
theorem exampleJumpOUGreenFourierFormula_apply (β x z : ℝ) :
    exampleJumpOUGreenFourierFormula β x z =
      (Complex.exp (-(z : ℂ) ^ 2 / 4) * (z : ℂ)⁻¹ * ((β : ℂ) - Complex.I * (z : ℂ))⁻¹) *
        (Complex.I * (Real.sqrt Real.pi : ℂ) * Complex.exp ((x : ℂ) ^ 2) *
            ((β : ℂ) - 2 * (x : ℂ)) *
            (Complex.erf ((x : ℂ) - Complex.I * (z : ℂ) / 2) - Complex.erf (x : ℂ)) -
          2 * Complex.I *
            (Complex.exp (Complex.I * (z : ℂ) * (x : ℂ) + (z : ℂ) ^ 2 / 4) - 1)) := by
  rw [exampleJumpOUGreenFourierFormula]

/-- For all `β x : ℝ` and `z ≠ 0` (both `z > 0` and `z < 0`), the Green-kernel Fourier integral
representation with factors `|z|⁻¹` and `|ζ| / ζ` reduces by sign cancellation and complex error
function integration to `exampleJumpOUGreenFourierFormula β x z`. -/
theorem exampleJumpOUGreenIntegral_eq_erf (β x : ℝ) {z : ℝ} (hz : z ≠ 0) :
    (Complex.exp (-(z : ℂ) ^ 2 / 4) * ((|z|⁻¹ : ℝ) : ℂ) * ((β : ℂ) - Complex.I * (z : ℂ))⁻¹) *
        (∫ ζ in (0 : ℝ)..z,
          Complex.exp (Complex.I * (ζ : ℂ) * (x : ℂ)) * Complex.exp ((ζ : ℂ) ^ 2 / 4) *
            (((|ζ| / ζ) : ℝ) : ℂ) * ((β : ℂ) - Complex.I * (ζ : ℂ))) =
      exampleJumpOUGreenFourierFormula β x z := by
  let g : ℝ → ℂ := fun ζ ↦
    Complex.exp (Complex.I * (ζ : ℂ) * (x : ℂ) + (ζ : ℂ) ^ 2 / 4) *
      ((β : ℂ) - Complex.I * (ζ : ℂ))
  have hcongr : (∫ ζ in (0 : ℝ)..z,
      Complex.exp (Complex.I * (ζ : ℂ) * (x : ℂ)) * Complex.exp ((ζ : ℂ) ^ 2 / 4) *
        (((|ζ| / ζ) : ℝ) : ℂ) * ((β : ℂ) - Complex.I * (ζ : ℂ))) =
      ∫ ζ in (0 : ℝ)..z, g ζ * (((|ζ| / ζ) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun ζ _ ↦ ?_
    dsimp [g]
    rw [Complex.exp_add]
    ring
  rw [hcongr,
    show (Complex.exp (-(z : ℂ) ^ 2 / 4) * ((|z|⁻¹ : ℝ) : ℂ) *
        ((β : ℂ) - Complex.I * (z : ℂ))⁻¹) *
        (∫ ζ in (0 : ℝ)..z, g ζ * (((|ζ| / ζ) : ℝ) : ℂ)) =
      (Complex.exp (-(z : ℂ) ^ 2 / 4) * ((β : ℂ) - Complex.I * (z : ℂ))⁻¹) *
        (((|z|⁻¹ : ℝ) : ℂ) * (∫ ζ in (0 : ℝ)..z, g ζ * (((|ζ| / ζ) : ℝ) : ℂ))) by ring,
    ofReal_abs_inv_mul_intervalIntegral_abs_div g hz]
  dsimp only [g]
  rw [intervalIntegral_exp_I_mul_add_quarter_sq_mul_sub, exampleJumpOUGreenFourierFormula_def]
  ring

/-- For `0 < β`, `x : ℝ`, and `z ≠ 0`, the unit-discount Laplace transform on `(0, ∞)` of the
characteristic function `levyOUCharFun 1 1 1 β x t z` equals
`exampleJumpOUGreenFourierFormula β x z`. -/
theorem integral_exp_neg_mul_levyOUCharFun_one_eq_erf {β : ℝ} (hβ : 0 < β) (x : ℝ) {z : ℝ}
    (hz : z ≠ 0) :
    (∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * levyOUCharFun 1 1 1 β x t z) =
      exampleJumpOUGreenFourierFormula β x z := by
  let f : ℝ → ℂ := fun ζ ↦
    Complex.exp (Complex.I * (ζ : ℂ) * (x : ℂ) + (ζ : ℂ) ^ 2 / 4) *
      ((β : ℂ) - Complex.I * (ζ : ℂ))
  have hcongr : (∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * levyOUCharFun 1 1 1 β x t z) =
      ∫ t in Ioi (0 : ℝ),
        (Complex.exp (-(z : ℂ) ^ 2 / 4) * ((β : ℂ) - Complex.I * (z : ℂ))⁻¹) *
          ((Real.exp (-t) : ℂ) * f (z * Real.exp (-t))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [levyOUCharFun_eq zero_lt_one zero_le_one hβ 1 x ht.le z, exp_charFun_arg_split]
    have hexp_t : Complex.exp (-((1 : ℝ) : ℂ) * (t : ℂ)) = (Real.exp (-t) : ℂ) := by
      rw [show -((1 : ℝ) : ℂ) * (t : ℂ) = ((-t : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_exp]
    rw [show ((1 / 1 : ℝ) : ℂ) = 1 by norm_num, Complex.cpow_one, hexp_t, div_eq_mul_inv]
    dsimp only [f]
    push_cast
    ring
  rw [hcongr, integral_const_mul,
    integral_Ioi_exp_neg_mul_comp_eq (by fun_prop) (hasDerivAt_erf_mul_sub_antideriv β x) hz,
    exampleJumpOUGreenFourierFormula_def]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, add_zero, sub_zero, Complex.exp_zero]
  ring

/-- Unit-parameter specialization (`α = β = γ = σ = λ = 1`): for all `x : ℝ` and `z ≠ 0`, the
Laplace transform on `(0, ∞)` of `levyOUCharFun 1 1 1 1 x t z` equals
`exampleJumpOUGreenFourierFormula 1 x z`. -/
theorem integral_exp_neg_mul_levyOUCharFun_all_one_eq_erf (x : ℝ) {z : ℝ} (hz : z ≠ 0) :
    (∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * levyOUCharFun 1 1 1 1 x t z) =
      exampleJumpOUGreenFourierFormula 1 x z :=
  integral_exp_neg_mul_levyOUCharFun_one_eq_erf zero_lt_one x hz

/-- For `0 < β` and `x : ℝ`, `exampleJumpOUGreenFourierFormula β x z` converges to `1` as
`z → 0` through nonzero real frequencies (`𝓝[≠] 0`). -/
theorem tendsto_exampleJumpOUGreenFourierFormula_zero {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    Tendsto (exampleJumpOUGreenFourierFormula β x) (𝓝[≠] 0) (𝓝 1) := by
  let F : ℝ → ℂ := fun u ↦
    Complex.I * (Real.sqrt Real.pi : ℂ) * Complex.exp ((x : ℂ) ^ 2) * ((β : ℂ) - 2 * (x : ℂ)) *
        Complex.erf ((x : ℂ) - Complex.I * (u : ℂ) / 2) -
      2 * Complex.I * Complex.exp (Complex.I * (u : ℂ) * (x : ℂ) + (u : ℂ) ^ 2 / 4)
  have hβ0 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hF_deriv : HasDerivAt F (β : ℂ) 0 := by
    simpa [F] using hasDerivAt_erf_mul_sub_antideriv β x 0
  have hsl : Tendsto (fun z : ℝ ↦ (z : ℂ)⁻¹ * (F z - F 0)) (𝓝[≠] 0) (𝓝 (β : ℂ)) :=
    tendsto_inv_mul_sub_zero hF_deriv
  have hpref_cont : ContinuousAt
      (fun z : ℝ ↦ Complex.exp (-(z : ℂ) ^ 2 / 4) * ((β : ℂ) - Complex.I * (z : ℂ))⁻¹) 0 := by
    refine ContinuousAt.mul (Continuous.continuousAt (by fun_prop)) ?_
    exact ContinuousAt.inv₀ (Continuous.continuousAt (by fun_prop)) (by simpa using hβ0)
  have hpref : Tendsto
      (fun z : ℝ ↦ Complex.exp (-(z : ℂ) ^ 2 / 4) * ((β : ℂ) - Complex.I * (z : ℂ))⁻¹)
      (𝓝[≠] 0) (𝓝 ((β : ℂ)⁻¹)) := by
    simpa using hpref_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto
      (fun z : ℝ ↦ (Complex.exp (-(z : ℂ) ^ 2 / 4) * ((β : ℂ) - Complex.I * (z : ℂ))⁻¹) *
        ((z : ℂ)⁻¹ * (F z - F 0)))
      (𝓝[≠] 0) (𝓝 1) := by
    simpa [inv_mul_cancel₀ hβ0] using hpref.mul hsl
  refine hprod.congr fun z ↦ ?_
  rw [exampleJumpOUGreenFourierFormula_def]
  dsimp only [F]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, add_zero, sub_zero, Complex.exp_zero]
  ring

end JumpOUExample

/-! ### Pure-diffusion Ornstein–Uhlenbeck example (`α = γ = 1`, `λ = 0`) -/

section DiffusionOUExample

/-- Explicit complex error-function formula for the Green-kernel Fourier transform
$\widehat{G}_1(x, z)$ of the pure-diffusion Ornstein–Uhlenbeck process (`α = γ = σ = 1`,
`λ = 0`). -/
def exampleDiffusionOUGreenFourierFormula (x z : ℝ) : ℂ :=
  Complex.I * (Real.sqrt Real.pi : ℂ) * Complex.exp (-(z : ℂ) ^ 2 / 4) * (z : ℂ)⁻¹ *
    Complex.exp ((x : ℂ) ^ 2) *
    (Complex.erf ((x : ℂ) - Complex.I * (z : ℂ) / 2) - Complex.erf (x : ℂ))

/-- Definitional unfolding of `ProbabilityTheory.exampleDiffusionOUGreenFourierFormula`. -/
theorem exampleDiffusionOUGreenFourierFormula_def (x z : ℝ) :
    exampleDiffusionOUGreenFourierFormula x z =
      Complex.I * (Real.sqrt Real.pi : ℂ) * Complex.exp (-(z : ℂ) ^ 2 / 4) * (z : ℂ)⁻¹ *
        Complex.exp ((x : ℂ) ^ 2) *
        (Complex.erf ((x : ℂ) - Complex.I * (z : ℂ) / 2) - Complex.erf (x : ℂ)) := by
  rw [exampleDiffusionOUGreenFourierFormula]

@[simp, grind =]
theorem exampleDiffusionOUGreenFourierFormula_apply (x z : ℝ) :
    exampleDiffusionOUGreenFourierFormula x z =
      Complex.I * (Real.sqrt Real.pi : ℂ) * Complex.exp (-(z : ℂ) ^ 2 / 4) * (z : ℂ)⁻¹ *
        Complex.exp ((x : ℂ) ^ 2) *
        (Complex.erf ((x : ℂ) - Complex.I * (z : ℂ) / 2) - Complex.erf (x : ℂ)) := by
  rw [exampleDiffusionOUGreenFourierFormula]

/-- For all `x : ℝ` and `z ≠ 0` (both `z > 0` and `z < 0`), the pure-diffusion Green-kernel
Fourier integral representation with factors `|z|⁻¹` and `|ζ| / ζ` reduces by sign cancellation
and complex error function integration to `exampleDiffusionOUGreenFourierFormula x z`. -/
theorem exampleDiffusionOUGreenIntegral_eq_erf (x : ℝ) {z : ℝ} (hz : z ≠ 0) :
    (Complex.exp (-(z : ℂ) ^ 2 / 4) * ((|z|⁻¹ : ℝ) : ℂ)) *
        (∫ ζ in (0 : ℝ)..z,
          Complex.exp (Complex.I * (ζ : ℂ) * (x : ℂ)) *
            (((|ζ| : ℝ) : ℂ) * Complex.exp ((ζ : ℂ) ^ 2 / 4) / (ζ : ℂ))) =
      exampleDiffusionOUGreenFourierFormula x z := by
  let g : ℝ → ℂ := fun ζ ↦ Complex.exp (Complex.I * (ζ : ℂ) * (x : ℂ) + (ζ : ℂ) ^ 2 / 4)
  have hcongr : (∫ ζ in (0 : ℝ)..z,
      Complex.exp (Complex.I * (ζ : ℂ) * (x : ℂ)) *
        (((|ζ| : ℝ) : ℂ) * Complex.exp ((ζ : ℂ) ^ 2 / 4) / (ζ : ℂ))) =
      ∫ ζ in (0 : ℝ)..z, g ζ * (((|ζ| / ζ) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun ζ _ ↦ ?_
    dsimp [g]
    rw [Complex.exp_add, Complex.ofReal_div]
    ring
  rw [hcongr, mul_assoc, ofReal_abs_inv_mul_intervalIntegral_abs_div g hz]
  dsimp only [g]
  rw [intervalIntegral_exp_I_mul_add_quarter_sq, exampleDiffusionOUGreenFourierFormula_def]
  ring

/-- For `0 < β`, `x : ℝ`, and `z ≠ 0`, the unit-discount Laplace transform on `(0, ∞)` of the
zero-jump characteristic function `levyOUCharFun 1 1 0 β x t z` equals
`exampleDiffusionOUGreenFourierFormula x z`. -/
theorem integral_exp_neg_mul_levyOUCharFun_zero_jump_eq_erf {β : ℝ} (hβ : 0 < β) (x : ℝ) {z : ℝ}
    (hz : z ≠ 0) :
    (∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * levyOUCharFun 1 1 0 β x t z) =
      exampleDiffusionOUGreenFourierFormula x z := by
  let f : ℝ → ℂ := fun ζ ↦ Complex.exp (Complex.I * (ζ : ℂ) * (x : ℂ) + (ζ : ℂ) ^ 2 / 4)
  have hcongr : (∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * levyOUCharFun 1 1 0 β x t z) =
      ∫ t in Ioi (0 : ℝ),
        Complex.exp (-(z : ℂ) ^ 2 / 4) * ((Real.exp (-t) : ℂ) * f (z * Real.exp (-t))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [levyOUCharFun_eq zero_lt_one le_rfl hβ 1 x ht.le z, exp_charFun_arg_split]
    rw [show ((0 / 1 : ℝ) : ℂ) = 0 by norm_num, Complex.cpow_zero, mul_one]
    dsimp only [f]
    ring
  rw [hcongr, integral_const_mul,
    integral_Ioi_exp_neg_mul_comp_eq (by fun_prop) (hasDerivAt_erf_antideriv x) hz,
    exampleDiffusionOUGreenFourierFormula_def]
  simp only [Complex.ofReal_zero, mul_zero, zero_div, sub_zero]
  ring

/-- For every `x : ℝ`, `exampleDiffusionOUGreenFourierFormula x z` converges to `1` as `z → 0`
through nonzero real frequencies (`𝓝[≠] 0`). -/
theorem tendsto_exampleDiffusionOUGreenFourierFormula_zero (x : ℝ) :
    Tendsto (exampleDiffusionOUGreenFourierFormula x) (𝓝[≠] 0) (𝓝 1) := by
  let F : ℝ → ℂ := fun u ↦
    Complex.I * (Real.sqrt Real.pi : ℂ) * Complex.exp ((x : ℂ) ^ 2) *
      Complex.erf ((x : ℂ) - Complex.I * (u : ℂ) / 2)
  have hF_deriv : HasDerivAt F 1 0 := by
    simpa [F] using hasDerivAt_erf_antideriv x 0
  have hsl : Tendsto (fun z : ℝ ↦ (z : ℂ)⁻¹ * (F z - F 0)) (𝓝[≠] 0) (𝓝 1) :=
    tendsto_inv_mul_sub_zero hF_deriv
  have hexp : Tendsto (fun z : ℝ ↦ Complex.exp (-(z : ℂ) ^ 2 / 4)) (𝓝[≠] 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun z : ℝ ↦ Complex.exp (-(z : ℂ) ^ 2 / 4)) 0 :=
      Continuous.continuousAt (by fun_prop)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto
      (fun z : ℝ ↦ Complex.exp (-(z : ℂ) ^ 2 / 4) * ((z : ℂ)⁻¹ * (F z - F 0)))
      (𝓝[≠] 0) (𝓝 1) := by
    simpa using hexp.mul hsl
  refine hprod.congr fun z ↦ ?_
  rw [exampleDiffusionOUGreenFourierFormula_def]
  dsimp only [F]
  simp only [Complex.ofReal_zero, mul_zero, zero_div, sub_zero]
  ring

end DiffusionOUExample

end Papers.arxiv_2411_08796
