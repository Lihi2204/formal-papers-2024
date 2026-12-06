module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "Sharp pointwise estimate of
   $\alpha-$harmonic functions", arXiv:2402.16062, https://arxiv.org/abs/2402.16062. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16062.Basic
public import Papers.arxiv_2402_16062.KernelPDE
public import Papers.arxiv_2402_16062.HypergeometricMeans

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2402_16062.MobiusChange

/-!
# Angular Fourier Modes and Kernel Multipliers for $\alpha$-Poisson Integrals

Angular Fourier coefficients on the unit circle, radial Fourier multipliers of the $\alpha$-Poisson
kernel, positivity and uniform bounds on $(0, 1)$, boundary limit as $r \to 1^-$, and convolution
diagonalization for $P_\alpha[f^\ast]$ in David Kalaj, *Sharp pointwise estimate of
$\alpha$-harmonic functions* (`arXiv:2402.16062`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_16062.circleFourierCoeff`,
  `Papers.arxiv_2402_16062.radialFourierCoeff`,
  `Papers.arxiv_2402_16062.alphaKernelFourierMode`.
* `Papers.arxiv_2402_16062.circleFourierCoeff_zpow_self`,
  `Papers.arxiv_2402_16062.alphaKernelFourierMode_zero_eq`,
  `Papers.arxiv_2402_16062.alphaKernelFourierMode_zero_eq_mean`,
  `Papers.arxiv_2402_16062.alphaKernelFourierMode_zero_le_one`,
  `Papers.arxiv_2402_16062.abs_alphaKernelFourierMode_le_one`,
  `Papers.arxiv_2402_16062.alphaKernelFourierMode_pos`,
  `Papers.arxiv_2402_16062.tendsto_alphaKernelFourierMode_one`.
* `Papers.arxiv_2402_16062.radialFourierCoeff_alphaPoissonIntegral`,
  `Papers.arxiv_2402_16062.alphaPoissonIntegral_zpow_mode`,
  `Papers.arxiv_2402_16062.radialFourierCoeff_alphaPoissonIntegral_zpow`.

## Source correspondence

* `main.tex` (`arXiv:2402.16062`):
  - Section 1: Fourier-mode diagonalization and
    radial kernel multipliers underlying Olofsson's representation.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

namespace Papers.arxiv_2402_16062

/-! ### 1. Angular Fourier Modes and Kernel Radial Multipliers -/

section FourierModes

/-- The $n$-th angular Fourier coefficient of $f : \mathbb{C} \to \mathbb{C}$ on $\mathbb{T}$:
$$\hat{f}(n) = \frac{1}{2\pi}\int_0^{2\pi} f(e^{it}) e^{-int}\,dt.$$ -/
def circleFourierCoeff (f : ℂ → ℂ) (n : ℤ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), f (unitCircleParam t) * unitCircleParam (-(n * t))

/-- Definitional expansion of `circleFourierCoeff`. -/
theorem circleFourierCoeff_def (f : ℂ → ℂ) (n : ℤ) :
    circleFourierCoeff f n =
      (2 * π : ℂ)⁻¹ *
        ∫ t in (0 : ℝ)..(2 * π), f (unitCircleParam t) * unitCircleParam (-(n * t)) := by rfl

/-- The $n$-th angular Fourier coefficient of the radial slice $t \mapsto f(r e^{it})$:
$$a_n(f, r) = \frac{1}{2\pi}\int_0^{2\pi} f(r e^{it}) e^{-int}\,dt.$$ -/
def radialFourierCoeff (f : ℂ → ℂ) (n : ℤ) (r : ℝ) : ℂ :=
  (2 * π : ℂ)⁻¹ *
    ∫ t in (0 : ℝ)..(2 * π), f ((r : ℂ) * unitCircleParam t) * unitCircleParam (-(n * t))

/-- Definitional expansion of `radialFourierCoeff`. -/
theorem radialFourierCoeff_def (f : ℂ → ℂ) (n : ℤ) (r : ℝ) :
    radialFourierCoeff f n r =
      (2 * π : ℂ)⁻¹ *
        ∫ t in (0 : ℝ)..(2 * π),
          f ((r : ℂ) * unitCircleParam t) * unitCircleParam (-(n * t)) := by rfl

/-- The $k$-th radial Fourier mode of the $\alpha$-Poisson kernel $K_\alpha$:
$$p_{\alpha, k}(r) = \frac{1}{2\pi}\int_0^{2\pi} K_\alpha(r e^{it}) \cos(kt)\,dt.$$ -/
def alphaKernelFourierMode (α : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  (2 * π)⁻¹ *
    ∫ t in (0 : ℝ)..(2 * π), alphaPoissonKernel α ((r : ℂ) * unitCircleParam t) * Real.cos (k * t)

/-- Definitional expansion of `alphaKernelFourierMode`. -/
theorem alphaKernelFourierMode_def (α : ℝ) (k : ℕ) (r : ℝ) :
    alphaKernelFourierMode α k r =
      (2 * π)⁻¹ *
        ∫ t in (0 : ℝ)..(2 * π),
          alphaPoissonKernel α ((r : ℂ) * unitCircleParam t) * Real.cos (k * t) := by rfl

private lemma unitCircleParam_add (s t : ℝ) :
    unitCircleParam (s + t) = unitCircleParam s * unitCircleParam t := by
  rw [unitCircleParam_def, unitCircleParam_def, unitCircleParam_def, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma unitCircleParam_sub (s t : ℝ) :
    unitCircleParam (s - t) = unitCircleParam s * unitCircleParam (-t) := by
  rw [sub_eq_add_neg, unitCircleParam_add]

private lemma unitCircleParam_zpow (t : ℝ) (n : ℤ) :
    unitCircleParam t ^ n = unitCircleParam ((n : ℝ) * t) := by
  rw [unitCircleParam_def, unitCircleParam_def, ← Complex.exp_int_mul]
  congr 1; push_cast; ring

private lemma unitCircleParam_periodic_two_pi : Function.Periodic unitCircleParam (2 * π) := by
  intro t
  have h2pi : unitCircleParam (2 * π) = 1 := by
    rw [unitCircleParam_def, show I * ((2 * π : ℝ) : ℂ) = 2 * π * I by push_cast; ring,
      Complex.exp_two_pi_mul_I]
  rw [unitCircleParam_add, h2pi, mul_one]

private lemma unitCircleParam_neg_int_mul_periodic (n : ℤ) :
    Function.Periodic (fun t : ℝ ↦ unitCircleParam (-((n : ℝ) * t))) (2 * π) := fun t ↦ by
  have h : Function.Periodic (fun x : ℝ ↦ unitCircleParam (((-n : ℤ) : ℝ) * x)) (2 * π) :=
    fun x ↦ by simp_rw [← unitCircleParam_zpow]; rw [unitCircleParam_periodic_two_pi x]
  simpa [Int.cast_neg, neg_mul] using h t

private lemma radial_mem_openUnitDisk {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    (r : ℂ) * unitCircleParam t ∈ openUnitDisk := by
  rw [mem_openUnitDisk_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    norm_unitCircleParam, mul_one]
  exact hr1

private lemma periodic_reduce_Icc {g : ℝ → ℝ} (hg : Function.Periodic g (2 * π)) (t : ℝ) :
    ∃ t₀ ∈ Icc (0 : ℝ) (2 * π), g t = g t₀ := by
  refine ⟨t - ⌊t / (2 * π)⌋ * (2 * π), ⟨?_, ?_⟩, ?_⟩
  · nlinarith [(le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (t / (2 * π)))]
  · nlinarith [(div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (t / (2 * π)))]
  · have h1 := hg.int_mul ⌊t / (2 * π)⌋ (t - ⌊t / (2 * π)⌋ * (2 * π))
    rwa [sub_add_cancel] at h1

private lemma integral_zero_two_pi_add_shift_complex {g : ℝ → ℂ}
    (hg : Function.Periodic g (2 * π)) (s : ℝ) :
    ∫ t in (0 : ℝ)..(2 * π), g (t + s) = ∫ t in (0 : ℝ)..(2 * π), g t := by
  rw [intervalIntegral.integral_comp_add_right g s]
  simpa [zero_add, add_comm] using hg.intervalIntegral_add_eq s 0

private lemma integral_zero_two_pi_unitCircleParam_int (d : ℤ) :
    (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), unitCircleParam ((d : ℝ) * t) =
      if d = 0 then 1 else 0 := by
  have h2pi : (2 * π : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  split_ifs with hd
  · subst hd
    simp only [Int.cast_zero, zero_mul, unitCircleParam_def, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    push_cast; exact inv_mul_cancel₀ h2pi
  · have hderiv : ∀ t ∈ uIcc (0 : ℝ) (2 * π),
        HasDerivAt (fun x : ℝ ↦ (I * (d : ℂ))⁻¹ * unitCircleParam ((d : ℝ) * x))
          (unitCircleParam ((d : ℝ) * t)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ I * (((d : ℝ) * x : ℝ) : ℂ)) (I * (d : ℂ)) t := by
        simpa using ((hasDerivAt_id t).const_mul (d : ℝ)).ofReal_comp.const_mul I
      have hexp : HasDerivAt (fun x : ℝ ↦ unitCircleParam ((d : ℝ) * x))
          (unitCircleParam ((d : ℝ) * t) * (I * (d : ℂ))) t := by
        simpa only [unitCircleParam_def] using h1.cexp
      have hid : I * (d : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (Int.cast_ne_zero.mpr hd)
      have hmul := hexp.const_mul (I * (d : ℂ))⁻¹
      convert hmul using 1; field_simp [hid]
    have hint : IntervalIntegrable (fun t : ℝ ↦ unitCircleParam ((d : ℝ) * t)) volume 0 (2 * π) :=
      (continuous_unitCircleParam.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    have hper : unitCircleParam ((d : ℝ) * (2 * π)) = unitCircleParam ((d : ℝ) * 0) := by
      have h1 : Function.Periodic (fun t : ℝ ↦ unitCircleParam ((d : ℝ) * t)) (2 * π) :=
        fun t ↦ by simp_rw [← unitCircleParam_zpow]; rw [unitCircleParam_periodic_two_pi t]
      simpa [zero_add] using h1 0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hper, sub_self, mul_zero]

private lemma alphaPoissonKernel_mul_unitCircleParam_even (α r t : ℝ) :
    alphaPoissonKernel α ((r : ℂ) * unitCircleParam (-t)) =
      alphaPoissonKernel α ((r : ℂ) * unitCircleParam t) := by
  have hstar : star ((r : ℂ) * unitCircleParam t) = (r : ℂ) * unitCircleParam (-t) := by
    rw [star_mul', star_unitCircleParam, RCLike.star_def, Complex.conj_ofReal, mul_comm]
  rw [alphaPoissonKernel_def, alphaPoissonKernel_def, ← hstar, norm_star,
    show 1 - star ((r : ℂ) * unitCircleParam t) = star (1 - (r : ℂ) * unitCircleParam t) by simp,
    norm_star]

private lemma alphaPoissonKernel_mul_unitCircleParam_periodic (α r : ℝ) :
    Function.Periodic (fun t : ℝ ↦ alphaPoissonKernel α ((r : ℂ) * unitCircleParam t)) (2 * π) :=
  fun t ↦ by dsimp only; rw [unitCircleParam_periodic_two_pi]

private lemma continuous_alphaPoissonKernel_radial (α : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (fun t : ℝ ↦ alphaPoissonKernel α ((r : ℂ) * unitCircleParam t)) := by
  have hcont : ContinuousOn (fun z : ℂ ↦ (alphaPoissonKernel α z : ℂ)) openUnitDisk :=
    (contDiffOn_alphaPoissonKernel α).continuousOn
  exact Complex.continuous_re.comp (continuousOn_univ.mp (hcont.comp
    (continuous_const.mul continuous_unitCircleParam).continuousOn
    fun t _ ↦ radial_mem_openUnitDisk hr0 hr1 t))

private lemma complex_kernel_fourierMode_eq (α : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℤ) :
    (2 * π : ℂ)⁻¹ *
      ∫ t in (0 : ℝ)..(2 * π),
        (alphaPoissonKernel α ((r : ℂ) * unitCircleParam t) : ℂ) *
          unitCircleParam (-((n : ℝ) * t)) =
      (alphaKernelFourierMode α n.natAbs r : ℂ) := by
  have hKcont := continuous_alphaPoissonKernel_radial α hr0 hr1
  have hsplit : ∀ t : ℝ,
      (alphaPoissonKernel α ((r : ℂ) * unitCircleParam t) : ℂ) *
        unitCircleParam (-((n : ℝ) * t)) =
      ((alphaPoissonKernel α ((r : ℂ) * unitCircleParam t) *
        Real.cos ((n.natAbs : ℝ) * t) : ℝ) : ℂ) +
      (-I) * ((alphaPoissonKernel α ((r : ℂ) * unitCircleParam t) *
        Real.sin ((n : ℝ) * t) : ℝ) : ℂ) := fun t ↦ by
    have hcos : Real.cos (-((n : ℝ) * t)) = Real.cos ((n.natAbs : ℝ) * t) := by
      rw [Real.cos_neg]
      rcases Int.natAbs_eq n with hn | hn
      · rw [hn]; simp
      · rw [show (n : ℝ) = -((n.natAbs : ℝ)) by exact_mod_cast hn, neg_mul, Real.cos_neg]
    have hexp : unitCircleParam (-((n : ℝ) * t)) =
        ((Real.cos ((n.natAbs : ℝ) * t) : ℝ) : ℂ) +
        (-I) * ((Real.sin ((n : ℝ) * t) : ℝ) : ℂ) := by
      rw [unitCircleParam_def, show I * ((-((n : ℝ) * t) : ℝ) : ℂ) =
          ((-((n : ℝ) * t) : ℝ) : ℂ) * I by ring, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, hcos, Real.sin_neg, Complex.ofReal_neg]
      ring
    rw [hexp]; push_cast; ring
  simp_rw [hsplit]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ ((alphaPoissonKernel α
      ((r : ℂ) * unitCircleParam t) * Real.cos ((n.natAbs : ℝ) * t) : ℝ) : ℂ)) volume 0 (2 * π) :=
    (Complex.continuous_ofReal.comp (hKcont.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (-I) * ((alphaPoissonKernel α
      ((r : ℂ) * unitCircleParam t) * Real.sin ((n : ℝ) * t) : ℝ) : ℂ)) volume 0 (2 * π) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (hKcont.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have hodd_zero : ∫ t in (0 : ℝ)..(2 * π),
      alphaPoissonKernel α ((r : ℂ) * unitCircleParam t) * Real.sin ((n : ℝ) * t) = 0 := by
    let g : ℝ → ℝ := fun t ↦
      alphaPoissonKernel α ((r : ℂ) * unitCircleParam t) * Real.sin ((n : ℝ) * t)
    have hper : Function.Periodic g (2 * π) := fun t ↦ by
      dsimp only [g]
      have hk := alphaPoissonKernel_mul_unitCircleParam_periodic α r t
      dsimp only at hk
      rw [hk, show (n : ℝ) * (t + 2 * π) = (n : ℝ) * t + (n : ℤ) * (2 * π) by ring,
        Real.sin_add_int_mul_two_pi]
    have hneg : ∫ t in (0 : ℝ)..(2 * π), g (-t) = ∫ t in (0 : ℝ)..(2 * π), g t :=
      integral_zero_two_pi_neg hper
    have hodd : (fun t : ℝ ↦ g (-t)) = fun t : ℝ ↦ -g t := by
      ext t; dsimp only [g]
      rw [alphaPoissonKernel_mul_unitCircleParam_even, mul_neg, Real.sin_neg, mul_neg]
    rw [hodd, intervalIntegral.integral_neg] at hneg
    linarith
  rw [hodd_zero, Complex.ofReal_zero, mul_zero, add_zero, alphaKernelFourierMode_def]
  push_cast; rfl

/-- The $0$-th kernel Fourier mode equals the normalized circular mean of $K_\alpha(r e^{it})$. -/
theorem alphaKernelFourierMode_zero_eq (α r : ℝ) :
    alphaKernelFourierMode α 0 r =
      (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), alphaPoissonKernel α ((r : ℂ) * unitCircleParam t) := by
  simp [alphaKernelFourierMode_def]

/-- Expression of the $0$-th kernel Fourier mode via the Möbius circular mean for $\alpha > -1$
and $r \in [0, 1)$. -/
theorem alphaKernelFourierMode_zero_eq_mean {α r : ℝ} (hα : -1 < α) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    alphaKernelFourierMode α 0 r =
      alphaPoissonNormConst α *
        ((2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π), (1 + r ^ 2 + 2 * r * Real.cos s) ^ (α / 2)) := by
  rw [alphaKernelFourierMode_zero_eq]
  have hz : (r : ℂ) ∈ openUnitDisk := by
    rw [mem_openUnitDisk_iff, Complex.norm_real, Real.norm_of_nonneg hr0]; exact hr1
  have heven : ∫ t in (0 : ℝ)..(2 * π), alphaPoissonKernel α ((r : ℂ) * unitCircleParam t) =
      ∫ t in (0 : ℝ)..(2 * π), alphaPoissonKernel α ((r : ℂ) * unitCircleParam (-t)) := by
    congr 1; ext t; exact (alphaPoissonKernel_mul_unitCircleParam_even α r t).symm
  rw [heven]
  simpa [Complex.norm_real, Real.norm_of_nonneg hr0] using integral_alphaPoissonKernel_eq hα hz

/-- Uniform upper bound $p_{\alpha, 0}(r) \le 1$ for $\alpha > -1$ and $r \in [0, 1)$. -/
theorem alphaKernelFourierMode_zero_le_one {α r : ℝ} (hα : -1 < α) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    alphaKernelFourierMode α 0 r ≤ 1 := by
  rw [alphaKernelFourierMode_zero_eq_mean hα hr0 hr1]
  exact alphaPoissonNormConst_mul_integral_le_one hα hr0 hr1.le

/-- Uniform bound $|p_{\alpha, k}(r)| \le 1$ for all $\alpha > -1$, $k \in \mathbb{N}$, and
$r \in [0, 1)$. -/
theorem abs_alphaKernelFourierMode_le_one {α r : ℝ} (hα : -1 < α) (k : ℕ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    |alphaKernelFourierMode α k r| ≤ 1 := by
  rw [alphaKernelFourierMode_def, abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
  have hKnn : ∀ t : ℝ, 0 ≤ alphaPoissonKernel α ((r : ℂ) * unitCircleParam t) := fun t ↦
    alphaPoissonKernel_nonneg hα (radial_mem_openUnitDisk hr0 hr1 t)
  have hbound : |∫ t in (0 : ℝ)..(2 * π),
      alphaPoissonKernel α ((r : ℂ) * unitCircleParam t) * Real.cos (k * t)| ≤
      ∫ t in (0 : ℝ)..(2 * π), alphaPoissonKernel α ((r : ℂ) * unitCircleParam t) := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le Real.two_pi_pos.le
      (Eventually.of_forall fun t _ ↦ ?_)
      ((continuous_alphaPoissonKernel_radial α hr0 hr1).intervalIntegrable _ _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hKnn t)]
    exact mul_le_of_le_one_right (hKnn t) (Real.abs_cos_le_one _)
  calc (2 * π)⁻¹ * |∫ t in (0 : ℝ)..(2 * π),
        alphaPoissonKernel α ((r : ℂ) * unitCircleParam t) * Real.cos (k * t)|
      ≤ (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π),
          alphaPoissonKernel α ((r : ℂ) * unitCircleParam t) :=
        mul_le_mul_of_nonneg_left hbound (inv_pos.mpr Real.two_pi_pos).le
    _ = alphaKernelFourierMode α 0 r := (alphaKernelFourierMode_zero_eq α r).symm
    _ ≤ 1 := alphaKernelFourierMode_zero_le_one hα hr0 hr1

/-- Strict positivity $p_{\alpha, k}(r) > 0$ for all $\alpha > -1$, $k \in \mathbb{N}$, and
$r \in (0, 1)$, proved via the negative-binomial series expansion of $|1 - r e^{it}|^{-\alpha - 2}$
and termwise Fourier integration. -/
theorem alphaKernelFourierMode_pos {α r : ℝ} (hα : -1 < α) (k : ℕ)
    (hr0 : 0 < r) (hr1 : r < 1) :
    0 < alphaKernelFourierMode α k r := by
  let a : ℝ := α / 2 + 1
  have ha : 0 < a := by dsimp only [a]; linarith
  let b : ℕ → ℝ := fun m ↦ Real.Gamma (a + m) / (Real.Gamma a * (Nat.factorial m : ℝ))
  have hb_pos : ∀ m : ℕ, 0 < b m := fun m ↦ by
    dsimp only [b]; rw [div_mul_eq_div_div]
    exact div_pos (Real.Gamma_add_nat_div_pos ha m) (Nat.cast_pos.mpr (Nat.factorial_pos m))
  have hsum_r : Summable fun m : ℕ ↦ b m * r ^ m := (Real.hasSum_negBinom ha hr0.le hr1).summable
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  let u : ℕ → ℝ → ℂ := fun m t ↦ (b m : ℂ) * (r : ℂ) ^ m * unitCircleParam ((m : ℝ) * t)
  let F : ℕ × ℕ → ℝ → ℂ := fun p t ↦ u p.1 t * star (u p.2 t) * unitCircleParam (-((k : ℝ) * t))
  let B : ℕ × ℕ → ℝ := fun p ↦ (b p.1 * r ^ p.1) * (b p.2 * r ^ p.2)
  have hu_norm : ∀ m t, ‖u m t‖ = b m * r ^ m := fun m t ↦ by
    dsimp only [u]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb_pos m).le, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_unitCircleParam, mul_one]
  have hF_meas : ∀ p : ℕ × ℕ, AEStronglyMeasurable (F p) μ := fun p ↦ by
    have hc : ∀ m : ℕ, Continuous (u m) := fun m ↦
      continuous_const.mul (continuous_unitCircleParam.comp (continuous_const.mul continuous_id))
    exact (((hc p.1).mul (continuous_star.comp (hc p.2))).mul
      (continuous_unitCircleParam.comp
        (continuous_const.mul continuous_id).neg)).aestronglyMeasurable
  have h_bound : ∀ p : ℕ × ℕ, ∀ᵐ t ∂μ, ‖F p t‖ ≤ B p := fun p ↦ Eventually.of_forall fun t ↦ by
    dsimp only [F, B]; rw [norm_mul, norm_mul, norm_star, hu_norm, hu_norm, norm_unitCircleParam,
      mul_one]
  have h_hasSum_pt : ∀ᵐ t ∂μ, HasSum (fun p : ℕ × ℕ ↦ F p t)
      (((‖1 - (r : ℂ) * unitCircleParam t‖ ^ (-(α + 2)) : ℝ) : ℂ) *
        unitCircleParam (-((k : ℝ) * t))) := Eventually.of_forall fun t ↦ by
    set z : ℂ := (r : ℂ) * unitCircleParam t
    have hz : ‖z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_unitCircleParam, mul_one]
      exact hr1
    have hhs_u : HasSum (fun m : ℕ ↦ u m t) ((1 - z) ^ (-(a : ℂ))) := by
      refine (Complex.hasSum_negBinom ha hz).congr_fun fun m ↦ ?_
      dsimp only [u, b, z]
      rw [mul_pow, ← zpow_natCast (unitCircleParam t), unitCircleParam_zpow t (m : ℤ)]
      simp [mul_assoc]
    have hhs_v : HasSum (fun j : ℕ ↦ star (u j t)) ((1 - star z) ^ (-(a : ℂ))) := by
      refine (Complex.hasSum_negBinom ha (by simpa using hz)).congr_fun fun j ↦ ?_
      dsimp only [u, z]
      have hr_st : star (r : ℂ) = (r : ℂ) := by rw [RCLike.star_def, Complex.conj_ofReal]
      have hb_st : star (b j : ℂ) = (b j : ℂ) := by rw [RCLike.star_def, Complex.conj_ofReal]
      rw [star_mul', star_mul', star_pow, hr_st, hb_st, star_unitCircleParam,
        star_mul', hr_st, star_unitCircleParam, mul_pow,
        ← zpow_natCast (unitCircleParam (-t)), unitCircleParam_zpow (-t) (j : ℤ)]
      simp only [Int.cast_natCast, mul_neg]; dsimp only [b]; ring
    have hnu : Summable fun m : ℕ ↦ ‖u m t‖ := by simpa only [hu_norm] using hsum_r
    have hnv : Summable fun j : ℕ ↦ ‖star (u j t)‖ := by
      simpa only [norm_star, hu_norm] using hsum_r
    have hpeq := tsum_mul_tsum_of_summable_norm hnu hnv
    rw [hhs_u.tsum_eq, hhs_v.tsum_eq] at hpeq
    rw [show -(α + 2) = -2 * a by dsimp only [a]; ring,
      Complex.norm_one_sub_rpow_neg_two_mul hz, hpeq]
    exact (summable_mul_of_summable_norm hnu hnv).hasSum.mul_right _
  have hsum_int := MeasureTheory.hasSum_integral_of_dominated_convergence
    (fun p _ ↦ B p) hF_meas h_bound
    (Eventually.of_forall fun _ ↦ hsum_r.mul_of_nonneg hsum_r (fun _ ↦ by positivity)
      (fun _ ↦ by positivity))
    (integrable_const _) h_hasSum_pt
  have hpref_pos : 0 < alphaPoissonNormConst α * (1 - r ^ 2) ^ (α + 1) :=
    mul_pos (alphaPoissonNormConst_pos hα) (Real.rpow_pos_of_pos (by nlinarith) _)
  set C : ℝ := alphaPoissonNormConst α * (1 - r ^ 2) ^ (α + 1)
  have hsum_scaled : HasSum
      (fun p : ℕ × ℕ ↦ (C : ℂ) * ((2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), F p t))
      (alphaKernelFourierMode α k r : ℂ) := by
    have h1 := (hsum_int.mul_left (2 * π : ℂ)⁻¹).mul_left (C : ℂ)
    convert h1 using 1
    · ext p; rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    · have hmode := complex_kernel_fourierMode_eq α hr0.le hr1 (k : ℤ)
      simp only [Int.natAbs_natCast, Int.cast_natCast] at hmode
      have hker : ∀ t : ℝ, (alphaPoissonKernel α ((r : ℂ) * unitCircleParam t) : ℂ) =
          (C : ℂ) * ((‖1 - (r : ℂ) * unitCircleParam t‖ ^ (-(α + 2)) : ℝ) : ℂ) := fun t ↦ by
        rw [alphaPoissonKernel_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
          norm_unitCircleParam, mul_one, Real.rpow_neg (norm_nonneg _), div_eq_mul_inv]
        dsimp only [C]; push_cast; ring
      have hint_eq : (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * π),
          (alphaPoissonKernel α ((r : ℂ) * unitCircleParam t) : ℂ) *
            unitCircleParam (-((k : ℝ) * t)) =
          (C : ℂ) * ((2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * π),
            (((‖1 - (r : ℂ) * unitCircleParam t‖ ^ (-(α + 2)) : ℝ) : ℂ) *
              unitCircleParam (-((k : ℝ) * t)))) := by
        simp_rw [hker, mul_assoc, intervalIntegral.integral_const_mul]
        ring
      rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le, ← hint_eq, hmode]
  have hterm : ∀ p : ℕ × ℕ,
      (C : ℂ) * ((2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), F p t) =
        if p.1 = p.2 + k then ((C * (b p.1 * b p.2 * r ^ (p.1 + p.2)) : ℝ) : ℂ) else 0 := by
    rintro ⟨m, j⟩
    have hF_eq : ∀ t : ℝ, F (m, j) t = ((b m * b j * r ^ (m + j) : ℝ) : ℂ) *
        unitCircleParam ((((m : ℤ) - (j : ℤ) - (k : ℤ) : ℤ) : ℝ) * t) := fun t ↦ by
      dsimp only [F, u]
      rw [star_mul', star_mul', star_pow, RCLike.star_def, Complex.conj_ofReal,
        Complex.conj_ofReal, ← RCLike.star_def, star_unitCircleParam]
      have hexp : unitCircleParam ((m : ℝ) * t) * unitCircleParam (-((j : ℝ) * t)) *
          unitCircleParam (-((k : ℝ) * t)) =
          unitCircleParam ((((m : ℤ) - (j : ℤ) - (k : ℤ) : ℤ) : ℝ) * t) := by
        rw [← unitCircleParam_add, ← unitCircleParam_add]; congr 1; push_cast; ring
      rw [show (b m : ℂ) * (r : ℂ) ^ m * unitCircleParam ((m : ℝ) * t) *
          ((b j : ℂ) * (r : ℂ) ^ j * unitCircleParam (-((j : ℝ) * t))) *
          unitCircleParam (-((k : ℝ) * t)) =
          ((b m * b j * r ^ (m + j) : ℝ) : ℂ) * (unitCircleParam ((m : ℝ) * t) *
          unitCircleParam (-((j : ℝ) * t)) * unitCircleParam (-((k : ℝ) * t))) by
        rw [pow_add]; push_cast; ring, hexp]
    simp_rw [hF_eq, intervalIntegral.integral_const_mul]
    rw [mul_left_comm (2 * π : ℂ)⁻¹ ((b m * b j * r ^ (m + j) : ℝ) : ℂ),
      integral_zero_two_pi_unitCircleParam_int]
    have hcond : ((m : ℤ) - (j : ℤ) - (k : ℤ) = 0) ↔ m = j + k := by omega
    by_cases h1 : (m : ℤ) - (j : ℤ) - (k : ℤ) = 0
    · have h2 := hcond.mp h1
      rw [ite_eq_left_iff.mpr (fun hc ↦ absurd h1 hc), ite_eq_left_iff.mpr (fun hc ↦ absurd h2 hc)]
      push_cast; ring
    · have h2 : m ≠ j + k := fun h ↦ h1 (hcond.mpr h)
      rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc h1),
        ite_eq_right_iff.mpr (fun hc ↦ absurd hc h2), mul_zero, mul_zero]
  have hreal_sum : HasSum
      (fun p : ℕ × ℕ ↦ if p.1 = p.2 + k then C * (b p.1 * b p.2 * r ^ (p.1 + p.2)) else 0)
      (alphaKernelFourierMode α k r) := by
    refine (hsum_scaled.map Complex.reCLM Complex.reCLM.continuous).congr_fun fun p ↦ ?_
    dsimp only [Function.comp_def]; rw [hterm p]
    split_ifs <;> simp only [Complex.reCLM_apply, Complex.ofReal_re, Complex.zero_re]
  have hterm_nn : ∀ p : ℕ × ℕ,
      0 ≤ (if p.1 = p.2 + k then C * (b p.1 * b p.2 * r ^ (p.1 + p.2)) else 0) := fun p ↦ by
    split_ifs
    · exact mul_nonneg hpref_pos.le
        (mul_nonneg (mul_nonneg (hb_pos _).le (hb_pos _).le) (pow_nonneg hr0.le _))
    · exact le_rfl
  have h0_pos : 0 < (if (k, 0).1 = (k, 0).2 + k then
      C * (b (k, 0).1 * b (k, 0).2 * r ^ ((k, 0).1 + (k, 0).2)) else 0) := by
    simp only [zero_add, ↓reduceIte]
    exact mul_pos hpref_pos (mul_pos (mul_pos (hb_pos k) (hb_pos 0)) (pow_pos hr0 k))
  exact h0_pos.trans_le (le_hasSum hreal_sum (k, 0) (fun p _ ↦ hterm_nn p))

/-- Boundary limit $\lim_{r \to 1^-} p_{\alpha, k}(r) = 1$ for every $\alpha > -1$ and
$k \in \mathbb{N}$. -/
theorem tendsto_alphaKernelFourierMode_one {α : ℝ} (hα : -1 < α) (k : ℕ) :
    Tendsto (alphaKernelFourierMode α k) (𝓝[<] 1) (𝓝 1) := by
  have h0_lim : Tendsto (alphaKernelFourierMode α 0) (𝓝[<] 1) (𝓝 1) := by
    refine (tendsto_alphaPoissonNormConst_mul_integral_one hα).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact (alphaKernelFourierMode_zero_eq_mean hα hr.1.le hr.2).symm
  have hdiff_lim : Tendsto
      (fun r : ℝ ↦ alphaKernelFourierMode α 0 r - alphaKernelFourierMode α k r)
      (𝓝[<] 1) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hcont0 : ContinuousAt (fun t : ℝ ↦ 1 - Real.cos ((k : ℝ) * t)) 0 := by fun_prop
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont0 (ε / 2) (half_pos hε)
    set δ : ℝ := min (δ₀ / 2) (π / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (half_pos Real.pi_pos)
    have hδ_lt_pi : δ < π := (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)
    have hsmall : ∀ t : ℝ, |t| ≤ δ → 1 - Real.cos ((k : ℝ) * t) ≤ ε / 2 := fun t ht ↦ by
      have hdist : dist t 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero]
        exact ht.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₀_pos))
      have hlt := hδ₀ hdist
      rw [mul_zero, Real.cos_zero, sub_self, Real.dist_eq, sub_zero] at hlt
      exact (le_abs_self _).trans hlt.le
    set m : ℝ := 1 - Real.cos δ
    have hm_pos : 0 < m := sub_pos.mpr <| by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le) ⟨hδ_pos.le, hδ_lt_pi.le⟩ hδ_pos
    set Ctail : ℝ := 2 * alphaPoissonNormConst α / (Real.sqrt m) ^ (α + 2)
    have hCtail_pos : 0 < Ctail := div_pos (mul_pos two_pos (alphaPoissonNormConst_pos hα))
      (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hm_pos) _)
    have htail_lim : Tendsto (fun r : ℝ ↦ Ctail * (1 - r ^ 2) ^ (α + 1)) (𝓝[<] 1) (𝓝 0) := by
      have h1r : Tendsto (fun r : ℝ ↦ 1 - r ^ 2) (𝓝[<] 1) (𝓝 0) := by
        have hcont : Continuous (fun r : ℝ ↦ 1 - r ^ 2) := continuous_const.sub (continuous_pow 2)
        simpa using (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have hrp := (Real.continuousAt_rpow_const 0 (α + 1) (Or.inr (by linarith))).tendsto.comp h1r
      rw [Real.zero_rpow (by linarith : α + 1 ≠ 0)] at hrp
      simpa using hrp.const_mul Ctail
    filter_upwards [htail_lim.eventually (Iio_mem_nhds (half_pos hε)),
      Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r htail hr
    have hr0 : 0 ≤ r := by linarith [hr.1]
    have hr1 : r < 1 := hr.2
    have hKcont := continuous_alphaPoissonKernel_radial α hr0 hr1
    have hKnn : ∀ t : ℝ, 0 ≤ alphaPoissonKernel α ((r : ℂ) * unitCircleParam t) := fun t ↦
      alphaPoissonKernel_nonneg hα (radial_mem_openUnitDisk hr0 hr1 t)
    let g : ℝ → ℝ := fun t ↦
      alphaPoissonKernel α ((r : ℂ) * unitCircleParam t) * (1 - Real.cos ((k : ℝ) * t))
    have hg_cont : Continuous g := hKcont.mul
      (continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    have hg_per : Function.Periodic g (2 * π) := fun t ↦ by
      dsimp only [g]
      have hk := alphaPoissonKernel_mul_unitCircleParam_periodic α r t
      dsimp only at hk
      rw [hk, show (k : ℝ) * (t + 2 * π) = (k : ℝ) * t + (k : ℕ) * (2 * π) by ring,
        Real.cos_add_nat_mul_two_pi]
    have hdiff_eq : alphaKernelFourierMode α 0 r - alphaKernelFourierMode α k r =
        (2 * π)⁻¹ * ∫ t in (-π)..π, g t := by
      have hi1 : IntervalIntegrable
          (fun t : ℝ ↦ alphaPoissonKernel α ((r : ℂ) * unitCircleParam t)) volume 0 (2 * π) :=
        hKcont.intervalIntegrable _ _
      have hi2 : IntervalIntegrable
          (fun t : ℝ ↦ alphaPoissonKernel α ((r : ℂ) * unitCircleParam t) *
            Real.cos ((k : ℝ) * t)) volume 0 (2 * π) :=
        (hKcont.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).intervalIntegrable _ _
      rw [alphaKernelFourierMode_zero_eq, alphaKernelFourierMode_def, ← mul_sub,
        ← intervalIntegral.integral_sub hi1 hi2]
      rw [show (fun t : ℝ ↦ alphaPoissonKernel α ((r : ℂ) * unitCircleParam t) -
        alphaPoissonKernel α ((r : ℂ) * unitCircleParam t) * Real.cos ((k : ℝ) * t)) = g by
        ext t; dsimp only [g]; ring]
      congr 1
      simpa [show -π + 2 * π = π by ring, zero_add] using hg_per.intervalIntegral_add_eq 0 (-π)
    have hdiff_nn : 0 ≤ alphaKernelFourierMode α 0 r - alphaKernelFourierMode α k r := by
      rw [hdiff_eq]
      exact mul_nonneg (inv_pos.mpr Real.two_pi_pos).le
        (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun t _ ↦
          mul_nonneg (hKnn t) (sub_nonneg.mpr (Real.cos_le_one _)))
    have hsplit_int : ∫ t in (-π)..π, g t =
        (∫ t in (-π)..(-δ), g t) + (∫ t in (-δ)..δ, g t) + (∫ t in δ..π, g t) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
            (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _),
          intervalIntegral.integral_add_adjacent_intervals
            (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)]
    have hmid_le : (2 * π)⁻¹ * ∫ t in (-δ)..δ, g t ≤ ε / 2 := by
      have h1 : ∫ t in (-δ)..δ, g t ≤
          (ε / 2) * ∫ t in (-δ)..δ, alphaPoissonKernel α ((r : ℂ) * unitCircleParam t) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by linarith) (hg_cont.intervalIntegrable _ _)
          ((continuous_const.mul hKcont).intervalIntegrable _ _) fun t ht ↦ ?_
        dsimp only [g]; rw [mul_comm (ε / 2)]
        exact mul_le_mul_of_nonneg_left (hsmall t (abs_le.mpr ht)) (hKnn t)
      have h2 : ∫ t in (-δ)..δ, alphaPoissonKernel α ((r : ℂ) * unitCircleParam t) ≤
          ∫ t in (-π)..π, alphaPoissonKernel α ((r : ℂ) * unitCircleParam t) := by
        have hI : ∫ t in (-π)..π, alphaPoissonKernel α ((r : ℂ) * unitCircleParam t) =
            (∫ t in (-π)..(-δ), alphaPoissonKernel α ((r : ℂ) * unitCircleParam t)) +
            (∫ t in (-δ)..δ, alphaPoissonKernel α ((r : ℂ) * unitCircleParam t)) +
            (∫ t in δ..π, alphaPoissonKernel α ((r : ℂ) * unitCircleParam t)) := by
          rw [intervalIntegral.integral_add_adjacent_intervals
                (hKcont.intervalIntegrable _ _) (hKcont.intervalIntegrable _ _),
              intervalIntegral.integral_add_adjacent_intervals
                (hKcont.intervalIntegrable _ _) (hKcont.intervalIntegrable _ _)]
        linarith [intervalIntegral.integral_nonneg (μ := volume) (by linarith : -π ≤ -δ)
            (fun t _ ↦ hKnn t),
          intervalIntegral.integral_nonneg (μ := volume) hδ_lt_pi.le (fun t _ ↦ hKnn t)]
      have hKper : ∫ t in (-π)..π, alphaPoissonKernel α ((r : ℂ) * unitCircleParam t) =
          ∫ t in (0 : ℝ)..(2 * π), alphaPoissonKernel α ((r : ℂ) * unitCircleParam t) := by
        simpa [show -π + 2 * π = π by ring, zero_add] using
          (alphaPoissonKernel_mul_unitCircleParam_periodic α r).intervalIntegral_add_eq (-π) 0
      calc (2 * π)⁻¹ * ∫ t in (-δ)..δ, g t
          ≤ (2 * π)⁻¹ * ((ε / 2) * ∫ t in (-δ)..δ,
              alphaPoissonKernel α ((r : ℂ) * unitCircleParam t)) :=
            mul_le_mul_of_nonneg_left h1 (inv_pos.mpr Real.two_pi_pos).le
        _ ≤ (2 * π)⁻¹ * ((ε / 2) * ∫ t in (-π)..π,
              alphaPoissonKernel α ((r : ℂ) * unitCircleParam t)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (half_pos hε).le)
              (inv_pos.mpr Real.two_pi_pos).le
        _ = (ε / 2) * alphaKernelFourierMode α 0 r := by
            rw [hKper, alphaKernelFourierMode_zero_eq]; ring
        _ ≤ (ε / 2) * 1 :=
            mul_le_mul_of_nonneg_left (alphaKernelFourierMode_zero_le_one hα hr0 hr1)
              (half_pos hε).le
        _ = ε / 2 := mul_one _
    have htail_pt : ∀ t : ℝ, δ ≤ |t| → |t| ≤ π → g t ≤ Ctail * (1 - r ^ 2) ^ (α + 1) := by
      intro t ht1 ht2
      have hcos_le : Real.cos t ≤ Real.cos δ := by
        rw [← Real.cos_abs t]
        exact Real.strictAntiOn_cos.antitoneOn ⟨hδ_pos.le, hδ_lt_pi.le⟩ ⟨abs_nonneg t, ht2⟩ ht1
      have hnorm_sq : m ≤ ‖1 - (r : ℂ) * unitCircleParam t‖ ^ 2 := by
        have hsq : ‖1 - (r : ℂ) * unitCircleParam t‖ ^ 2 =
            (1 - r) ^ 2 + 2 * r * (1 - Real.cos t) := by
          rw [unitCircleParam_def, mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos,
            ← Complex.ofReal_sin, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
            Complex.add_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
            Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_im, zero_mul, add_zero,
            zero_sub, mul_one, mul_neg]
          nlinarith [Real.sin_sq_add_cos_sq t]
        rw [hsq]; nlinarith [hr.1, sq_nonneg (1 - r), hcos_le]
      have hpow_le : (Real.sqrt m) ^ (α + 2) ≤ ‖1 - (r : ℂ) * unitCircleParam t‖ ^ (α + 2) :=
        Real.rpow_le_rpow (Real.sqrt_nonneg _)
          ((Real.sqrt_le_sqrt hnorm_sq).trans_eq (Real.sqrt_sq (norm_nonneg _))) (by linarith)
      have hK_le : alphaPoissonKernel α ((r : ℂ) * unitCircleParam t) ≤
          alphaPoissonNormConst α * (1 - r ^ 2) ^ (α + 1) / (Real.sqrt m) ^ (α + 2) := by
        rw [alphaPoissonKernel_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
          norm_unitCircleParam, mul_one]
        exact div_le_div_of_nonneg_left
          (mul_nonneg (alphaPoissonNormConst_pos hα).le (Real.rpow_nonneg (by nlinarith) _))
          (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hm_pos) _) hpow_le
      calc g t ≤ (alphaPoissonNormConst α * (1 - r ^ 2) ^ (α + 1) / (Real.sqrt m) ^ (α + 2)) * 2 :=
            mul_le_mul hK_le (by linarith [Real.neg_one_le_cos ((k : ℝ) * t)])
              (sub_nonneg.mpr (Real.cos_le_one _))
              (div_nonneg (mul_nonneg (alphaPoissonNormConst_pos hα).le
                (Real.rpow_nonneg (by nlinarith) _)) (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
        _ = Ctail * (1 - r ^ 2) ^ (α + 1) := by dsimp only [Ctail]; ring
    have hleft_le : ∫ t in (-π)..(-δ), g t ≤ (π - δ) * (Ctail * (1 - r ^ 2) ^ (α + 1)) := by
      have h1 : ∫ t in (-π)..(-δ), g t ≤
          ∫ _ in (-π)..(-δ), (Ctail * (1 - r ^ 2) ^ (α + 1)) :=
        intervalIntegral.integral_mono_on (by linarith [hδ_lt_pi]) (hg_cont.intervalIntegrable _ _)
          intervalIntegrable_const fun t ht ↦ htail_pt t
            (by rw [abs_of_nonpos (by linarith [ht.2, hδ_pos])]; linarith [ht.2])
            (by rw [abs_of_nonpos (by linarith [ht.2, hδ_pos])]; linarith [ht.1])
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      linarith
    have hright_le : ∫ t in δ..π, g t ≤ (π - δ) * (Ctail * (1 - r ^ 2) ^ (α + 1)) := by
      have h1 : ∫ t in δ..π, g t ≤
          ∫ _ in δ..π, (Ctail * (1 - r ^ 2) ^ (α + 1)) :=
        intervalIntegral.integral_mono_on hδ_lt_pi.le (hg_cont.intervalIntegrable _ _)
          intervalIntegrable_const fun t ht ↦ htail_pt t
            (by rw [abs_of_nonneg (by linarith [ht.1, hδ_pos])]; exact ht.1)
            (by rw [abs_of_nonneg (by linarith [ht.1, hδ_pos])]; exact ht.2)
      rwa [intervalIntegral.integral_const, smul_eq_mul] at h1
    have htails_le : (2 * π)⁻¹ * ((∫ t in (-π)..(-δ), g t) + ∫ t in δ..π, g t) < ε / 2 := by
      have hfactor : (2 * π)⁻¹ * (2 * (π - δ)) ≤ 1 := by
        rw [inv_mul_le_iff₀ Real.two_pi_pos]; linarith [hδ_pos]
      calc (2 * π)⁻¹ * ((∫ t in (-π)..(-δ), g t) + ∫ t in δ..π, g t)
          ≤ (2 * π)⁻¹ * (2 * (π - δ) * (Ctail * (1 - r ^ 2) ^ (α + 1))) := by gcongr; linarith
        _ = ((2 * π)⁻¹ * (2 * (π - δ))) * (Ctail * (1 - r ^ 2) ^ (α + 1)) := by ring
        _ ≤ 1 * (Ctail * (1 - r ^ 2) ^ (α + 1)) := mul_le_mul_of_nonneg_right hfactor
            (mul_nonneg hCtail_pos.le (Real.rpow_nonneg (by nlinarith) _))
        _ < ε / 2 := by simpa using htail
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiff_nn, hdiff_eq, hsplit_int]
    linarith
  simpa using h0_lim.sub hdiff_lim

/-- Diagonalization of radial Fourier modes for the $\alpha$-Poisson integral: for every
$f^\ast \in L^1(\mathbb{T})$, $n \in \mathbb{Z}$, and $r \in [0, 1)$,
$$a_n(P_\alpha[f^\ast], r) = p_{\alpha, |n|}(r) \cdot \hat{f^\ast}(n).$$ -/
theorem radialFourierCoeff_alphaPoissonIntegral {α : ℝ} {fStar : ℂ → ℂ}
    (hfStar : Integrable fStar unitCircleMeasure) (n : ℤ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    radialFourierCoeff (alphaPoissonIntegral α fStar) n r =
      (alphaKernelFourierMode α n.natAbs r : ℂ) * circleFourierCoeff fStar n := by
  rw [radialFourierCoeff_def]
  have hKcont := continuous_alphaPoissonKernel_radial α hr0 hr1
  have hf_int : IntegrableOn (fun s : ℝ ↦ fStar (unitCircleParam s)) (Ioc 0 (2 * π)) volume :=
    integrable_unitCircleMeasure_iff.mp hfStar
  have hinner : ∀ t : ℝ, alphaPoissonIntegral α fStar ((r : ℂ) * unitCircleParam t) *
        unitCircleParam (-((n : ℝ) * t)) =
      (2 * π : ℂ)⁻¹ * ∫ s in (0 : ℝ)..(2 * π),
        (alphaPoissonKernel α ((r : ℂ) * unitCircleParam (t - s)) : ℂ) *
          fStar (unitCircleParam s) * unitCircleParam (-((n : ℝ) * t)) := fun t ↦ by
    rw [alphaPoissonIntegral_eq_intervalIntegral, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc, ← intervalIntegral.integral_mul_const]
    congr 2; ext s; rw [mul_assoc, mul_assoc, ← unitCircleParam_sub t s, mul_assoc]
  simp_rw [hinner, intervalIntegral.integral_const_mul]
  let G : ℝ → ℝ → ℂ := fun t s ↦ (alphaPoissonKernel α ((r : ℂ) * unitCircleParam (t - s)) : ℂ) *
    fStar (unitCircleParam s) * unitCircleParam (-((n : ℝ) * t))
  have hG_int : IntegrableOn G.uncurry (uIoc 0 (2 * π) ×ˢ uIoc 0 (2 * π)) := by
    rw [uIoc_of_le Real.two_pi_pos.le]
    have hcomp_cont : Continuous (fun p : ℝ × ℝ ↦
        (alphaPoissonKernel α ((r : ℂ) * unitCircleParam (p.1 - p.2)) : ℂ) *
          unitCircleParam (-((n : ℝ) * p.1))) :=
      (Complex.continuous_ofReal.comp (hKcont.comp (continuous_fst.sub continuous_snd))).mul
        (continuous_unitCircleParam.comp (continuous_const.mul continuous_fst).neg)
    obtain ⟨M, hM⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 2 * π) |>.exists_bound_of_continuousOn
      hKcont.continuousOn
    have hKbdd : ∀ t : ℝ, ‖alphaPoissonKernel α ((r : ℂ) * unitCircleParam t)‖ ≤ M := fun t ↦ by
      obtain ⟨t₀, ht0_mem, heq⟩ :=
        periodic_reduce_Icc (alphaPoissonKernel_mul_unitCircleParam_periodic α r) t
      rw [heq]; exact hM t₀ ht0_mem
    have hdom : Integrable (fun p : ℝ × ℝ ↦ M * ‖fStar (unitCircleParam p.2)‖)
        ((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod (volume.restrict (Ioc (0 : ℝ) (2 * π)))) :=
      (hf_int.norm.const_mul M).comp_snd _
    have hmem_int : Integrable (Function.uncurry G)
        ((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod (volume.restrict (Ioc (0 : ℝ) (2 * π)))) := by
      refine hdom.mono' ?_ (Eventually.of_forall fun p ↦ ?_)
      · rw [show G.uncurry = fun p : ℝ × ℝ ↦
            ((alphaPoissonKernel α ((r : ℂ) * unitCircleParam (p.1 - p.2)) : ℂ) *
              unitCircleParam (-((n : ℝ) * p.1))) * fStar (unitCircleParam p.2) by
          ext ⟨t, s⟩; dsimp only [G, Function.uncurry]; ring]
        exact hcomp_cont.aestronglyMeasurable.mul hf_int.aestronglyMeasurable.comp_snd
      · dsimp only [Function.uncurry, G]
        rw [norm_mul, norm_mul, Complex.norm_real, norm_unitCircleParam, mul_one]
        exact mul_le_mul_of_nonneg_right (hKbdd _) (norm_nonneg _)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hmem_int
  have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap (F := G) hG_int
  change (2 * π : ℂ)⁻¹ * ((2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), ∫ s in (0 : ℝ)..(2 * π),
    G t s) = _
  rw [hswap]
  have hinner_s : ∀ s : ℝ, (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), G t s =
      (alphaKernelFourierMode α n.natAbs r : ℂ) *
        (fStar (unitCircleParam s) * unitCircleParam (-((n : ℝ) * s))) := fun s ↦ by
    have hfactor : ∀ t : ℝ, G t s =
        (fStar (unitCircleParam s) * unitCircleParam (-((n : ℝ) * s))) *
          ((alphaPoissonKernel α ((r : ℂ) * unitCircleParam (t - s)) : ℂ) *
            unitCircleParam (-((n : ℝ) * (t - s)))) := fun t ↦ by
      dsimp only [G]
      rw [show unitCircleParam (-((n : ℝ) * t)) = unitCircleParam (-((n : ℝ) * s)) *
        unitCircleParam (-((n : ℝ) * (t - s))) by rw [← unitCircleParam_add]; congr 1; ring]
      ring
    simp_rw [hfactor, intervalIntegral.integral_const_mul]
    have hper : Function.Periodic (fun u : ℝ ↦
        (alphaPoissonKernel α ((r : ℂ) * unitCircleParam u) : ℂ) *
          unitCircleParam (-((n : ℝ) * u))) (2 * π) := fun u ↦ by
      have hk := alphaPoissonKernel_mul_unitCircleParam_periodic α r u
      dsimp only at hk ⊢
      have hn := unitCircleParam_neg_int_mul_periodic n u
      dsimp only at hn
      rw [hk, hn]
    have hshift : ∫ t in (0 : ℝ)..(2 * π),
        (alphaPoissonKernel α ((r : ℂ) * unitCircleParam (t - s)) : ℂ) *
          unitCircleParam (-((n : ℝ) * (t - s))) =
        ∫ t in (0 : ℝ)..(2 * π),
          (alphaPoissonKernel α ((r : ℂ) * unitCircleParam t) : ℂ) *
            unitCircleParam (-((n : ℝ) * t)) := by
      simpa [sub_eq_add_neg] using integral_zero_two_pi_add_shift_complex hper (-s)
    rw [hshift, ← mul_assoc, mul_comm (2 * π : ℂ)⁻¹, mul_assoc,
      complex_kernel_fourierMode_eq α hr0 hr1 n, mul_comm]
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [hinner_s, intervalIntegral.integral_const_mul, circleFourierCoeff_def]; ring

/-- Evaluation of the $\alpha$-Poisson integral of the character $\zeta \mapsto \zeta^n$ on the
nonnegative real radius: $P_\alpha[\zeta \mapsto \zeta^n](r) = p_{\alpha, |n|}(r)$ for
$r \in [0, 1)$. -/
theorem alphaPoissonIntegral_zpow_mode (α : ℝ) (n : ℤ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    alphaPoissonIntegral α (fun ζ : ℂ ↦ ζ ^ n) (r : ℂ) =
      (alphaKernelFourierMode α n.natAbs r : ℂ) := by
  rw [alphaPoissonIntegral_eq_intervalIntegral, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hrew : (fun t : ℝ ↦ (alphaPoissonKernel α ((r : ℂ) * unitCircleParam (-t)) : ℂ) *
        unitCircleParam t ^ n) =
      fun t : ℝ ↦ (alphaPoissonKernel α ((r : ℂ) * unitCircleParam t) : ℂ) *
        unitCircleParam (-(((-n : ℤ) : ℝ) * t)) := by
    ext t; rw [alphaPoissonKernel_mul_unitCircleParam_even, unitCircleParam_zpow]
    simp [Int.cast_neg, neg_mul]
  rw [hrew]; simpa [Int.natAbs_neg] using complex_kernel_fourierMode_eq α hr0 hr1 (-n)

/-- The $n$-th circle Fourier coefficient of the character $\zeta \mapsto \zeta^n$ equals $1$. -/
theorem circleFourierCoeff_zpow_self (n : ℤ) :
    circleFourierCoeff (fun ζ : ℂ ↦ ζ ^ n) n = 1 := by
  rw [circleFourierCoeff_def]
  simp_rw [show ∀ t : ℝ, unitCircleParam t ^ n * unitCircleParam (-((n : ℝ) * t)) = 1 by
    intro t; rw [unitCircleParam_zpow, ← unitCircleParam_add, add_neg_cancel, unitCircleParam_def]
    simp]
  have h2pi : (2 * π : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
  push_cast; exact inv_mul_cancel₀ h2pi

/-- Integrability of the character $\zeta \mapsto \zeta^n$ with respect to
`Complex.unitCircleMeasure`. -/
theorem integrable_zpow_unitCircleMeasure (n : ℤ) :
    Integrable (fun ζ : ℂ ↦ ζ ^ n) unitCircleMeasure := by
  rw [integrable_unitCircleMeasure_iff]
  have hcont : Continuous (fun t : ℝ ↦ unitCircleParam t ^ n) := by
    simp_rw [unitCircleParam_zpow]
    exact continuous_unitCircleParam.comp (continuous_const.mul continuous_id)
  exact hcont.integrableOn_Ioc

/-- The $n$-th radial Fourier mode of $P_\alpha[\zeta \mapsto \zeta^n]$ equals
$p_{\alpha, |n|}(r)$ for all $r \in [0, 1)$. -/
theorem radialFourierCoeff_alphaPoissonIntegral_zpow (α : ℝ) (n : ℤ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    radialFourierCoeff (alphaPoissonIntegral α (fun ζ : ℂ ↦ ζ ^ n)) n r =
      (alphaKernelFourierMode α n.natAbs r : ℂ) := by
  rw [radialFourierCoeff_alphaPoissonIntegral (integrable_zpow_unitCircleMeasure n) n hr0 hr1,
    circleFourierCoeff_zpow_self, mul_one]

end FourierModes

end Papers.arxiv_2402_16062
