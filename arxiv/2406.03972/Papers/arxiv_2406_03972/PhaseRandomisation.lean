module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cunningham, Jérémie Roland,
   "Eigenpath traversal by Poisson-distributed phase randomisation", arXiv:2406.03972,
   https://arxiv.org/abs/2406.03972, DOI: https://doi.org/10.4230/LIPIcs.TQC.2024.7. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03972.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Papers.arxiv_2406_03972.PhaseRandomisationKernel
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Fourier.LpSpace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition

/-!
# Phase Randomisation Measure and Channel (Proposition 1)

This module constructs an explicit probability measure `phaseRandomisationMeasure Δ` on `ℝ`
satisfying Proposition 1 (`\label{phaseRandomisation}`, `main.tex:144-150`) of Cunningham and
Roland (`arXiv:2406.03972`) with exact expected cost `2.32132 / Δ`, completely unconditionally
under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2406_03972.phaseRandomisationMeasure`: Explicit probability measure `μ_Δ` on `ℝ`
  whose characteristic function vanishes for all frequencies `|ω| ≥ Δ` and whose first absolute
  moment equals `2.32132 / Δ`.
* `Papers.arxiv_2406_03972.phaseRandomisationChannel`: The phase-randomisation quantum channel
  `ρ ↦ ∫ τ, exp(-i τ H) ρ exp(i τ H) dμ_Δ`.

## Main results

* `Papers.arxiv_2406_03972.proposition_phaseRandomisation`: Proposition 1 of `arXiv:2406.03972`.
* `Papers.arxiv_2406_03972.phaseRandomisationChannel_dephasing`: Dephasing identity
  `Φ(ρ) = P ρ P + Q Φ(ρ) Q`.
* CPTP properties and continuity of `phaseRandomisationChannel` along continuous Hamiltonian paths.
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder BigOperators FourierTransform
  Convolution ENNReal NNReal
open MeasureTheory Filter Topology Real

namespace Papers.arxiv_2406_03972

section BaseDensityAndMeasure

/-- Scaled complex window function `g(x) = winF(2 x)` supported in `[-1/2, 1/2]`. -/
private noncomputable def winG (x : ℝ) : ℂ := (winF (2 * x) : ℂ)

private lemma winG_continuous : Continuous winG :=
  Complex.continuous_ofReal.comp (winF_continuous.comp (continuous_const.mul continuous_id))

private lemma winG_even (x : ℝ) : winG (-x) = winG x := by
  simp only [winG, mul_neg, winF_even]

private lemma winG_eq_zero_of_half_le_abs {x : ℝ} (hx : 1 / 2 ≤ |x|) : winG x = 0 := by
  have h2x : 1 ≤ |2 * x| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  simp [winG, winF_eq_zero_of_one_le_abs h2x]

private lemma winG_hasCompactSupport : HasCompactSupport winG := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1 / 2) (b := 1 / 2)) ?_
  intro x hx
  by_contra hnot
  have hgt : 1 / 2 < |x| := by
    rw [Set.mem_Icc] at hnot; rw [lt_abs]; push Not at hnot
    by_cases h1 : -1 / 2 ≤ x
    · left; exact hnot h1
    · right; linarith
  exact hx (winG_eq_zero_of_half_le_abs (le_of_lt hgt))

private lemma winG_integrable : Integrable winG volume :=
  winG_continuous.integrable_of_hasCompactSupport winG_hasCompactSupport

private lemma winG_memLp_two : MemLp winG 2 volume :=
  winG_continuous.memLp_of_hasCompactSupport winG_hasCompactSupport

private lemma integral_norm_winG_sq : ∫ x : ℝ, ‖winG x‖ ^ 2 = 3667 / 5250 := by
  have hnorm : ∀ x : ℝ, ‖winG x‖ ^ 2 = winF (2 * x) ^ 2 := fun x => by
    simp [winG, Complex.norm_real]
  simp_rw [hnorm]
  rw [Measure.integral_comp_mul_left (g := fun y => winF y ^ 2) (2 : ℝ),
    abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), smul_eq_mul, integral_winF_sq]
  norm_num

/-- `𝓕 winG ξ` is real-valued because `winG` is real-valued and even. -/
private lemma fourier_winG_conj (ξ : ℝ) : starRingEnd ℂ (𝓕 winG ξ) = 𝓕 winG ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_conj]
  have hneg :
      ∫ v : ℝ, starRingEnd ℂ (Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • winG v) =
      ∫ v : ℝ,
        starRingEnd ℂ (Complex.exp (↑(-2 * Real.pi * (-v) * ξ) * Complex.I) • winG (-v)) := by
    have h := Measure.integral_comp_mul_left
      (g := fun v : ℝ =>
        starRingEnd ℂ (Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • winG v))
      (-1 : ℝ)
    simpa [abs_neg, abs_one] using h.symm
  rw [hneg]
  congr 1; ext v
  rw [smul_eq_mul, smul_eq_mul, map_mul, ← Complex.exp_conj, winG_even]
  simp only [winG, Complex.conj_ofReal]
  congr 2
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

private lemma fourier_winG_continuous : Continuous (𝓕 winG) := by
  have hmem : MemLp winG 1 volume := memLp_one_iff_integrable.mpr winG_integrable
  rw [← Real.fourierTransform_toLp hmem]
  exact (Real.Lp.fourierTransform hmem.toLp).continuous

/-- Base probability density `q₀(ξ) = (5250 / 3667) * ‖𝓕 winG ξ‖²` on `ℝ`. -/
private noncomputable def baseDensity (ξ : ℝ) : ℝ :=
  (5250 / 3667 : ℝ) * ‖𝓕 winG ξ‖ ^ 2

private lemma baseDensity_nonneg (ξ : ℝ) : 0 ≤ baseDensity ξ := by
  unfold baseDensity; positivity

private lemma baseDensity_continuous : Continuous baseDensity := by
  unfold baseDensity
  exact continuous_const.mul (fourier_winG_continuous.norm.pow 2)

private lemma lintegral_norm_fourier_sq {f : ℝ → ℂ} (hf : Integrable f volume)
    (hf₂ : MemLp f 2 volume) :
    ∫⁻ ξ : ℝ, ENNReal.ofReal (‖𝓕 f ξ‖ ^ 2) = ∫⁻ x : ℝ, ENNReal.ofReal (‖f x‖ ^ 2) := by
  have heq := hf.eLpNorm_fourier_two_eq hf₂
  have hf_meas : AEStronglyMeasurable (𝓕 f) volume :=
    (hf.memLp_fourier_two hf₂).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf_meas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf₂.aestronglyMeasurable]
    at heq
  have hpow := congrArg (fun z : ℝ≥0∞ => z ^ (2 : ℝ)) heq
  simp only [ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at hpow
  have hcast : ∀ g : ℝ → ℂ, (fun x => ENNReal.ofReal (‖g x‖ ^ 2)) =
      (fun x => ‖g x‖ₑ ^ (2 : ℝ)) := fun g => by
    ext x
    rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hcast (𝓕 f), hcast f]
  exact hpow

private lemma baseDensity_integrable : Integrable baseDensity volume := by
  have h2 : MemLp (fun ξ => ‖𝓕 winG ξ‖) 2 volume :=
    (winG_integrable.memLp_fourier_two winG_memLp_two).norm
  exact h2.integrable_sq.const_mul (5250 / 3667 : ℝ)

private lemma integral_baseDensity : ∫ ξ : ℝ, baseDensity ξ = 1 := by
  have hL := lintegral_norm_fourier_sq winG_integrable winG_memLp_two
  have h1 : Integrable (fun ξ : ℝ => ‖𝓕 winG ξ‖ ^ 2) volume :=
    (winG_integrable.memLp_fourier_two winG_memLp_two).norm.integrable_sq
  have h2 : Integrable (fun x : ℝ => ‖winG x‖ ^ 2) volume := winG_memLp_two.norm.integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun _ => sq_nonneg _)] at hL
  have hint_eq : ∫ ξ : ℝ, ‖𝓕 winG ξ‖ ^ 2 = ∫ x : ℝ, ‖winG x‖ ^ 2 :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _)).mp hL
  unfold baseDensity
  rw [integral_const_mul, hint_eq, integral_norm_winG_sq]
  norm_num

/-- Characteristic function of `baseDensity` vanishes for all `|x| ≥ 1`. -/
private lemma baseDensity_charFun_eq_zero {x : ℝ} (hx : 1 ≤ |x|) :
    ∫ ξ : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) *
      (baseDensity ξ : ℂ) = 0 := by
  let convG : ℝ → ℂ := winG ⋆[ContinuousLinearMap.mul ℂ ℂ] winG
  have hconv_eq : ∀ ξ : ℝ, 𝓕 convG ξ = ((‖𝓕 winG ξ‖ ^ 2 : ℝ) : ℂ) := by
    intro ξ
    rw [Real.fourier_mul_convolution_eq winG_integrable winG_integrable ξ]
    have hsq : ((‖𝓕 winG ξ‖ ^ 2 : ℝ) : ℂ) = 𝓕 winG ξ * starRingEnd ℂ (𝓕 winG ξ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hsq, fourier_winG_conj ξ]
  have hconv_int : Integrable convG volume :=
    winG_integrable.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) winG_integrable
  have hconv_cont : Continuous convG :=
    winG_hasCompactSupport.continuous_convolution_left (ContinuousLinearMap.mul ℂ ℂ)
      winG_continuous winG_continuous.locallyIntegrable
  have hf_conv_int : Integrable (𝓕 convG) volume := by
    have h1 : Integrable (fun ξ : ℝ => ((‖𝓕 winG ξ‖ ^ 2 : ℝ) : ℂ)) volume :=
      (winG_integrable.memLp_fourier_two winG_memLp_two).norm.integrable_sq.ofReal
    exact h1.congr (ae_of_all _ fun ξ => (hconv_eq ξ).symm)
  have hinv := congrFun (hconv_cont.fourierInv_fourier_eq hconv_int hf_conv_int) (-x)
  have hconv_zero : convG (-x) = 0 := by
    change ∫ y : ℝ, winG y * winG (-x - y) = 0
    have hzero : ∀ y : ℝ, winG y * winG (-x - y) = 0 := by
      intro y
      by_cases hy : 1 / 2 ≤ |y|
      · rw [winG_eq_zero_of_half_le_abs hy, zero_mul]
      · have hy' : |y| < 1 / 2 := not_le.mp hy
        have hxy : 1 / 2 ≤ |-x - y| := by
          have htri : |x| ≤ |-x - y| + |y| := by
            have := abs_add_le (-x - y) y
            simpa [sub_add_cancel, abs_neg] using this
          linarith
        rw [winG_eq_zero_of_half_le_abs hxy, mul_zero]
    simp [hzero]
  rw [hconv_zero, Real.fourierInv_eq_fourier_neg, neg_neg,
    Real.fourier_real_eq_integral_exp_smul] at hinv
  have hstep : ∫ ξ : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) *
      ((‖𝓕 winG ξ‖ ^ 2 : ℝ) : ℂ) = 0 := by
    convert hinv using 1
    congr 1; ext ξ
    rw [hconv_eq ξ, smul_eq_mul]
    congr 2; push_cast; ring
  have hscale : (fun ξ : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) *
      (baseDensity ξ : ℂ)) =
      fun ξ : ℝ => ((5250 / 3667 : ℝ) : ℂ) *
        (Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) *
          ((‖𝓕 winG ξ‖ ^ 2 : ℝ) : ℂ)) := by
    ext ξ; unfold baseDensity; push_cast; ring
  rw [hscale, integral_const_mul, hstep, mul_zero]

/-- Fourier transform of the shifted difference `x ↦ winG (x - h) - winG x`. -/
private lemma fourier_winG_shift_sub (h ξ : ℝ) :
    𝓕 (fun x : ℝ => winG (x - h) - winG x) ξ =
      (Complex.exp (-2 * Real.pi * Complex.I * ξ * h) - 1) * 𝓕 winG ξ := by
  have hint_shift : Integrable (fun x : ℝ => winG (x - h)) volume :=
    winG_integrable.comp_sub_right h
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  have h1 : Integrable (fun v : ℝ =>
      Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • winG (v - h)) volume := by
    have hnorm : ∀ v : ℝ,
        ‖Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • winG (v - h)‖ = ‖winG (v - h)‖ :=
      fun v => by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine Integrable.mono' hint_shift.norm ?_ (ae_of_all _ fun v => le_of_eq (hnorm v))
    exact ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)).smul
      (winG_continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
  have h2 : Integrable (fun v : ℝ =>
      Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • winG v) volume := by
    have hnorm : ∀ v : ℝ,
        ‖Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • winG v‖ = ‖winG v‖ :=
      fun v => by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine Integrable.mono' winG_integrable.norm ?_ (ae_of_all _ fun v => le_of_eq (hnorm v))
    exact ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)).smul
      winG_continuous).aestronglyMeasurable
  have hsub : ∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • (winG (v - h) - winG v) =
      (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • winG (v - h)) -
      ∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • winG v := by
    simp_rw [smul_sub]
    exact integral_sub h1 h2
  rw [hsub]
  have hshift : ∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • winG (v - h) =
      Complex.exp (-2 * Real.pi * Complex.I * ξ * h) *
        ∫ u : ℝ, Complex.exp (↑(-2 * Real.pi * u * ξ) * Complex.I) • winG u := by
    rw [← integral_const_mul]
    have hcomp : ∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • winG (v - h) =
        ∫ u : ℝ, Complex.exp (↑(-2 * Real.pi * (u + h) * ξ) * Complex.I) • winG u := by
      simpa [add_sub_cancel_right] using
        (integral_add_right_eq_self
          (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • winG (v - h)) h).symm
    rw [hcomp]
    congr 1; ext u
    rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hshift]; ring

/-- First absolute moment of `baseDensity`: `∫ ξ, |2π ξ| * baseDensity ξ = 10815 * π / 14668`. -/
private lemma baseDensity_first_moment :
    Integrable (fun ξ : ℝ => |2 * Real.pi * ξ| * baseDensity ξ) volume ∧
      ∫ ξ : ℝ, |2 * Real.pi * ξ| * baseDensity ξ = 10815 * Real.pi / 14668 := by
  have hlint : ∫⁻ ξ : ℝ, ENNReal.ofReal (|2 * Real.pi * ξ| * ‖𝓕 winG ξ‖ ^ 2) =
      ENNReal.ofReal (103 / 200 * Real.pi) := by
    have h1 : ∀ ξ : ℝ, ENNReal.ofReal (|2 * Real.pi * ξ| * ‖𝓕 winG ξ‖ ^ 2) =
        ENNReal.ofReal (1 / (2 * Real.pi)) *
          ∫⁻ h : ℝ, ENNReal.ofReal
            (‖(Complex.exp (-2 * Real.pi * Complex.I * ξ * h) - 1) * 𝓕 winG ξ‖ ^ 2 / h ^ 2) := by
      intro ξ
      rw [ENNReal.ofReal_mul (abs_nonneg _), ofReal_abs_two_pi_mul_eq_lintegral ξ,
        mul_assoc, mul_comm (∫⁻ h, _), ← lintegral_const_mul' _ _ (by simp)]
      congr 1; refine lintegral_congr fun h => ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg _), norm_mul, mul_pow]; congr 1; ring
    simp_rw [h1]
    rw [lintegral_const_mul' _ _ (by simp)]
    have hmeas_2d : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (‖(Complex.exp (-2 * Real.pi * Complex.I * p.1 * p.2) - 1) *
          𝓕 winG p.1‖ ^ 2 / p.2 ^ 2)) := by
      refine ENNReal.continuous_ofReal.measurable.comp ?_
      have hcont_f : Continuous (𝓕 winG) := fourier_winG_continuous
      have hnum : Continuous (fun p : ℝ × ℝ =>
          ‖(Complex.exp (-2 * Real.pi * Complex.I * p.1 * p.2) - 1) * 𝓕 winG p.1‖ ^ 2) := by
        fun_prop
      exact hnum.measurable.div ((continuous_snd.pow 2).measurable)
    rw [lintegral_lintegral_swap hmeas_2d.aemeasurable]
    have hplanch : ∀ h : ℝ,
        ∫⁻ ξ : ℝ, ENNReal.ofReal
          (‖(Complex.exp (-2 * Real.pi * Complex.I * ξ * h) - 1) * 𝓕 winG ξ‖ ^ 2 / h ^ 2) =
        ENNReal.ofReal (1 / h ^ 2) *
          ∫⁻ x : ℝ, ENNReal.ofReal (‖winG (x - h) - winG x‖ ^ 2) := by
      intro h
      have hpull : ∀ ξ : ℝ,
          ENNReal.ofReal (‖(Complex.exp (-2 * Real.pi * Complex.I * ξ * h) - 1) *
            𝓕 winG ξ‖ ^ 2 / h ^ 2) =
          ENNReal.ofReal (1 / h ^ 2) *
            ENNReal.ofReal (‖𝓕 (fun x => winG (x - h) - winG x) ξ‖ ^ 2) := fun ξ => by
        rw [fourier_winG_shift_sub h ξ, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      simp_rw [hpull]
      rw [lintegral_const_mul' _ _ (by simp)]
      congr 1
      have hshift_lp : MemLp (fun x : ℝ => winG (x - h)) 2 volume :=
        winG_memLp_two.comp_measurePreserving (measurePreserving_sub_right volume h)
      exact lintegral_norm_fourier_sq
        ((winG_integrable.comp_sub_right h).sub winG_integrable) (hshift_lp.sub winG_memLp_two)
    simp_rw [hplanch]
    have hscale :
        ∫⁻ h : ℝ, ENNReal.ofReal (1 / h ^ 2) *
          ∫⁻ x : ℝ, ENNReal.ofReal (‖winG (x - h) - winG x‖ ^ 2) =
        ∫⁻ y : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal ((winF y - winF z) ^ 2 / (y - z) ^ 2) := by
      have hinner_x : ∀ h : ℝ,
          ∫⁻ x : ℝ, ENNReal.ofReal (‖winG (x - h) - winG x‖ ^ 2) =
            ENNReal.ofReal (1 / 2) *
              ∫⁻ u : ℝ, ENNReal.ofReal ((winF (u - 2 * h) - winF u) ^ 2) := by
        intro h
        have hnorm : ∀ x : ℝ, ‖winG (x - h) - winG x‖ ^ 2 =
            (winF (2 * x - 2 * h) - winF (2 * x)) ^ 2 := fun x => by
          simp only [winG, ← Complex.ofReal_sub, Complex.norm_real]
          rw [Real.norm_eq_abs, sq_abs, mul_sub]
        simp_rw [hnorm]
        have himg : (fun x : ℝ => 2 * x) '' Set.univ = Set.univ := by
          ext u; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]; exact ⟨u / 2, by ring⟩
        have hsub := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
          (f := fun x : ℝ => 2 * x) (f' := fun _ => (2 : ℝ) * 1)
          (fun x _ => ((hasDerivAt_id' x).const_mul (2 : ℝ)).hasDerivWithinAt)
          (fun _ _ _ _ h => by linarith)
          (fun u => ENNReal.ofReal ((winF (u - 2 * h) - winF u) ^ 2))
        rw [himg, Measure.restrict_univ] at hsub
        simp only [mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat] at hsub
        rw [lintegral_const_mul' _ _ (by simp)] at hsub
        rw [hsub, ← mul_assoc, ← ENNReal.ofReal_ofNat (n := 2),
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        norm_num
      simp_rw [hinner_x]
      have houter_h :
          ∫⁻ h : ℝ, ENNReal.ofReal (1 / h ^ 2) *
            (ENNReal.ofReal (1 / 2) * ∫⁻ u : ℝ, ENNReal.ofReal ((winF (u - 2 * h) - winF u) ^ 2)) =
          ∫⁻ v : ℝ, ENNReal.ofReal (1 / v ^ 2) *
            ∫⁻ u : ℝ, ENNReal.ofReal ((winF (u - v) - winF u) ^ 2) := by
        have himg : (fun h : ℝ => 2 * h) '' Set.univ = Set.univ := by
          ext v; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]; exact ⟨v / 2, by ring⟩
        have hsub := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
          (f := fun h : ℝ => 2 * h) (f' := fun _ => (2 : ℝ) * 1)
          (fun h _ => ((hasDerivAt_id' h).const_mul (2 : ℝ)).hasDerivWithinAt)
          (fun _ _ _ _ h => by linarith)
          (fun v => ENNReal.ofReal (1 / v ^ 2) *
            ∫⁻ u : ℝ, ENNReal.ofReal ((winF (u - v) - winF u) ^ 2))
        rw [himg, Measure.restrict_univ] at hsub
        rw [hsub]
        refine lintegral_congr fun h => ?_
        rw [mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← mul_assoc, ← mul_assoc]
        congr 1
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      rw [houter_h]
      have hmeas_vu : Measurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal (1 / p.1 ^ 2) * ENNReal.ofReal ((winF (p.2 - p.1) - winF p.2) ^ 2)) := by
        refine (ENNReal.continuous_ofReal.measurable.comp
          (measurable_const.div (continuous_fst.pow 2).measurable)).mul ?_
        exact ENNReal.continuous_ofReal.measurable.comp
          (((winF_continuous.comp (continuous_snd.sub continuous_fst)).sub
            (winF_continuous.comp continuous_snd)).pow 2).measurable
      have hpush : ∀ v : ℝ,
          ENNReal.ofReal (1 / v ^ 2) * ∫⁻ u : ℝ, ENNReal.ofReal ((winF (u - v) - winF u) ^ 2) =
            ∫⁻ u : ℝ, ENNReal.ofReal (1 / v ^ 2) *
              ENNReal.ofReal ((winF (u - v) - winF u) ^ 2) := fun v =>
        (lintegral_const_mul' _ _ (by simp)).symm
      simp_rw [hpush]
      rw [lintegral_lintegral_swap hmeas_vu.aemeasurable]
      refine lintegral_congr fun y => ?_
      have himg : (fun z : ℝ => y - z) '' Set.univ = Set.univ := by
        ext v; simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]; exact ⟨y - v, by ring⟩
      have hsub := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
        (f := fun z : ℝ => y - z) (f' := fun _ => (-1 : ℝ))
        (fun z _ => ((hasDerivAt_id' z).const_sub y).hasDerivWithinAt)
        (fun _ _ _ _ h => by linarith)
        (fun v => ENNReal.ofReal (1 / v ^ 2) * ENNReal.ofReal ((winF (y - v) - winF y) ^ 2))
      rw [himg, Measure.restrict_univ] at hsub
      rw [hsub]
      refine lintegral_congr fun z => ?_
      simp only [abs_neg, abs_one, ENNReal.ofReal_one, one_mul, sub_sub_cancel]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    rw [hscale, lintegral_total_gagliardo, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [Real.pi_ne_zero]; ring
  have hlint_bd : ∫⁻ ξ : ℝ, ENNReal.ofReal (|2 * Real.pi * ξ| * baseDensity ξ) =
      ENNReal.ofReal (10815 * Real.pi / 14668) := by
    have hfun : (fun ξ : ℝ => ENNReal.ofReal (|2 * Real.pi * ξ| * baseDensity ξ)) =
        fun ξ => ENNReal.ofReal (5250 / 3667 : ℝ) *
          ENNReal.ofReal (|2 * Real.pi * ξ| * ‖𝓕 winG ξ‖ ^ 2) := by
      ext ξ
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5250 / 3667)]
      unfold baseDensity; congr 1; ring
    rw [hfun, lintegral_const_mul' _ _ (by simp), hlint,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5250 / 3667)]
    congr 1; ring
  have hcont_m : Continuous (fun ξ : ℝ => |2 * Real.pi * ξ| * baseDensity ξ) :=
    ((continuous_const.mul continuous_id).abs).mul baseDensity_continuous
  have hnonneg_m : ∀ ξ : ℝ, 0 ≤ |2 * Real.pi * ξ| * baseDensity ξ := fun ξ =>
    mul_nonneg (abs_nonneg _) (baseDensity_nonneg ξ)
  have hfin : HasFiniteIntegral (fun ξ : ℝ => |2 * Real.pi * ξ| * baseDensity ξ) volume := by
    rw [HasFiniteIntegral]
    have heq : (fun ξ : ℝ => ‖|2 * Real.pi * ξ| * baseDensity ξ‖ₑ) =
        fun ξ => ENNReal.ofReal (|2 * Real.pi * ξ| * baseDensity ξ) := by
      ext ξ; rw [← ofReal_norm, Real.norm_of_nonneg (hnonneg_m ξ)]
    rw [heq, hlint_bd]
    exact ENNReal.ofReal_lt_top
  have hint_m : Integrable (fun ξ : ℝ => |2 * Real.pi * ξ| * baseDensity ξ) volume :=
    ⟨hcont_m.aestronglyMeasurable, hfin⟩
  refine ⟨hint_m, ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hint_m (ae_of_all _ hnonneg_m)
  rw [hlint_bd] at hof
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnonneg_m) (by positivity)).mp hof

/-- Base probability measure `baseMeasure` with density `baseDensity` on `ℝ`. -/
private noncomputable def baseMeasure : Measure ℝ :=
  volume.withDensity (fun ξ => ENNReal.ofReal (baseDensity ξ))

private lemma baseMeasure_isProbabilityMeasure : IsProbabilityMeasure baseMeasure := by
  constructor
  rw [baseMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal baseDensity_integrable
      (ae_of_all _ baseDensity_nonneg), integral_baseDensity, ENNReal.ofReal_one]

/-- Exact rescaling factor `c₀ = 2.32132 / (10815 π / 14668) > 1`. -/
private noncomputable def rescaleFactor : ℝ :=
  phaseRandomisationConst / (10815 * Real.pi / 14668)

private lemma one_lt_rescaleFactor : 1 < rescaleFactor := by
  unfold rescaleFactor
  rw [phaseRandomisationConst_eq_val, one_lt_div (by positivity : 0 < 10815 * Real.pi / 14668)]
  linarith [Real.pi_lt_d4]

end BaseDensityAndMeasure

public section

/-- Explicit probability measure `μ_Δ` on `ℝ` for Proposition 1:
the pushforward of `baseMeasure` by `ξ ↦ (2π c₀ / Δ) ξ`, achieving exact expected cost
`2.32132 / Δ` and vanishing characteristic function for all frequencies `|ω| ≥ Δ`. -/
noncomputable def phaseRandomisationMeasure (Δ : ℝ) : Measure ℝ :=
  baseMeasure.map (fun ξ : ℝ => (2 * Real.pi * rescaleFactor / Δ) * ξ)

/-- `phaseRandomisationMeasure Δ` is a probability measure on `ℝ` for every `Δ : ℝ`. -/
theorem phaseRandomisationMeasure_isProbabilityMeasure (Δ : ℝ) :
    IsProbabilityMeasure (phaseRandomisationMeasure Δ) :=
  (Measure.isProbabilityMeasure_map_iff
    (continuous_const.mul continuous_id).aemeasurable).mpr baseMeasure_isProbabilityMeasure

/-- `|τ|` is integrable with respect to `phaseRandomisationMeasure Δ` for `Δ > 0`. -/
theorem phaseRandomisationMeasure_integrable_abs {Δ : ℝ} (hΔ : 0 < Δ) :
    Integrable (fun τ : ℝ => |τ|) (phaseRandomisationMeasure Δ) := by
  have hlin : Measurable (fun ξ : ℝ => (2 * Real.pi * rescaleFactor / Δ) * ξ) :=
    (continuous_const.mul continuous_id).measurable
  have hdens : Measurable (fun ξ : ℝ => ENNReal.ofReal (baseDensity ξ)) :=
    (ENNReal.continuous_ofReal.comp baseDensity_continuous).measurable
  rw [phaseRandomisationMeasure, integrable_map_measure continuous_abs.aestronglyMeasurable
    hlin.aemeasurable, baseMeasure,
    integrable_withDensity_iff hdens (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hc : 0 < rescaleFactor / Δ := div_pos (lt_trans zero_lt_one one_lt_rescaleFactor) hΔ
  have hfun : (fun ξ : ℝ => |(2 * Real.pi * rescaleFactor / Δ) * ξ| *
      (ENNReal.ofReal (baseDensity ξ)).toReal) =
      fun ξ => (rescaleFactor / Δ) * (|2 * Real.pi * ξ| * baseDensity ξ) := by
    ext ξ
    rw [ENNReal.toReal_ofReal (baseDensity_nonneg ξ),
      show (2 * Real.pi * rescaleFactor / Δ) * ξ = (rescaleFactor / Δ) * (2 * Real.pi * ξ) by ring,
      abs_mul, abs_of_pos hc]; ring
  change Integrable (fun ξ : ℝ => |(2 * Real.pi * rescaleFactor / Δ) * ξ| *
      (ENNReal.ofReal (baseDensity ξ)).toReal) volume
  rw [hfun]
  exact baseDensity_first_moment.1.const_mul (rescaleFactor / Δ)

/-- Exact expected evolution cost `∫ |τ| dμ_Δ = 2.32132 / Δ` for `Δ > 0`. -/
theorem phaseRandomisationMeasure_expected_abs {Δ : ℝ} (hΔ : 0 < Δ) :
    ∫ τ : ℝ, |τ| ∂(phaseRandomisationMeasure Δ) = phaseRandomisationConst / Δ := by
  have hlin : Measurable (fun ξ : ℝ => (2 * Real.pi * rescaleFactor / Δ) * ξ) :=
    (continuous_const.mul continuous_id).measurable
  have hdens : Measurable (fun ξ : ℝ => ENNReal.ofReal (baseDensity ξ)) :=
    (ENNReal.continuous_ofReal.comp baseDensity_continuous).measurable
  rw [phaseRandomisationMeasure, integral_map hlin.aemeasurable
    continuous_abs.aestronglyMeasurable, baseMeasure,
    integral_withDensity_eq_integral_toReal_smul hdens
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hc : 0 < rescaleFactor / Δ := div_pos (lt_trans zero_lt_one one_lt_rescaleFactor) hΔ
  have hfun : (fun ξ : ℝ => (ENNReal.ofReal (baseDensity ξ)).toReal •
      |(2 * Real.pi * rescaleFactor / Δ) * ξ|) =
      fun ξ => (rescaleFactor / Δ) * (|2 * Real.pi * ξ| * baseDensity ξ) := by
    ext ξ
    rw [ENNReal.toReal_ofReal (baseDensity_nonneg ξ), smul_eq_mul,
      show (2 * Real.pi * rescaleFactor / Δ) * ξ = (rescaleFactor / Δ) * (2 * Real.pi * ξ) by ring,
      abs_mul, abs_of_pos hc]; ring
  rw [hfun, integral_const_mul, baseDensity_first_moment.2]
  unfold rescaleFactor
  have hne : 10815 * Real.pi / 14668 ≠ 0 := by positivity
  field_simp [hne, ne_of_gt hΔ]

/-- Vanishing of the characteristic function: `∫ e^{-i τ ω} dμ_Δ = 0` for all `|ω| ≥ Δ > 0`. -/
theorem phaseRandomisationMeasure_charFun_eq_zero {Δ : ℝ} (hΔ : 0 < Δ) {ω : ℝ}
    (hω : Δ ≤ |ω|) :
    ∫ τ : ℝ, Complex.exp (-Complex.I * (τ : ℂ) * (ω : ℂ)) ∂(phaseRandomisationMeasure Δ) = 0 := by
  have hlin : Measurable (fun ξ : ℝ => (2 * Real.pi * rescaleFactor / Δ) * ξ) :=
    (continuous_const.mul continuous_id).measurable
  have hdens : Measurable (fun ξ : ℝ => ENNReal.ofReal (baseDensity ξ)) :=
    (ENNReal.continuous_ofReal.comp baseDensity_continuous).measurable
  have hcont : Continuous (fun τ : ℝ => Complex.exp (-Complex.I * (τ : ℂ) * (ω : ℂ))) := by
    fun_prop
  rw [phaseRandomisationMeasure, integral_map hlin.aemeasurable hcont.aestronglyMeasurable,
    baseMeasure, integral_withDensity_eq_integral_toReal_smul hdens
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hx : 1 ≤ |rescaleFactor * ω / Δ| := by
    have hc : 1 < rescaleFactor := one_lt_rescaleFactor
    rw [abs_div, abs_mul, abs_of_pos (lt_trans zero_lt_one hc), abs_of_pos hΔ, le_div_iff₀ hΔ]
    nlinarith
  have hfun : (fun ξ : ℝ => (ENNReal.ofReal (baseDensity ξ)).toReal •
      Complex.exp (-Complex.I * (((2 * Real.pi * rescaleFactor / Δ) * ξ : ℝ) : ℂ) * (ω : ℂ))) =
      fun ξ : ℝ => Complex.exp (-2 * Real.pi * Complex.I * ((rescaleFactor * ω / Δ : ℝ) : ℂ) *
        (ξ : ℂ)) * (baseDensity ξ : ℂ) := by
    ext ξ
    rw [ENNReal.toReal_ofReal (baseDensity_nonneg ξ), Complex.real_smul, mul_comm]
    congr 2; push_cast; ring
  rw [hfun]
  exact baseDensity_charFun_eq_zero hx

section ChannelAndProposition1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Local `NormedAlgebra ℝ` instance on `Matrix ι ι ℂ` with the `ℓ²` operator norm. -/
noncomputable local instance instL2OpNormedAlgebraRealPR : NormedAlgebra ℝ (Matrix ι ι ℂ) :=
  Matrix.l2OpNormedAlgebraReal

/-- Local `NormedAlgebra ℚ` instance on `Matrix ι ι ℂ` with the `ℓ²` operator norm. -/
noncomputable local instance instL2OpNormedAlgebraRatPR : NormedAlgebra ℚ (Matrix ι ι ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Matrix ι ι ℂ)

/-- The phase-randomisation channel `Φ_{Δ, H}(ρ) = ∫ e^{-i τ H} ρ e^{i τ H} dμ_Δ`. -/
noncomputable def phaseRandomisationChannel (Δ : ℝ) (H ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∫ τ : ℝ, NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H) * ρ *
    NormedSpace.exp ((Complex.I * (τ : ℂ)) • H) ∂(phaseRandomisationMeasure Δ)

/-- Defining integral formula for `phaseRandomisationChannel`. -/
theorem phaseRandomisationChannel_eq_integral (Δ : ℝ) (H ρ : Matrix ι ι ℂ) :
    phaseRandomisationChannel Δ H ρ =
      ∫ τ : ℝ, NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H) * ρ *
        NormedSpace.exp ((Complex.I * (τ : ℂ)) • H) ∂(phaseRandomisationMeasure Δ) := by
  rfl

/-- Helper: `exp((i τ) • H)` is unitary for Hermitian `H` and real `τ`. -/
private lemma exp_I_mul_mem_unitaryGroup {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (τ : ℝ) :
    NormedSpace.exp ((Complex.I * (τ : ℂ)) • H) ∈ Matrix.unitaryGroup ι ℂ := by
  have h := matrixExp_hermitian_mem_unitaryGroup hH (-τ)
  have heq : ((-Complex.I * ((-τ : ℝ) : ℂ)) • H) = (Complex.I * (τ : ℂ)) • H := by
    congr 1; push_cast; ring
  rwa [heq] at h

/-- Helper: `exp((i τ) • H) * exp((-i τ) • H) = 1`. -/
private lemma exp_I_mul_mul_exp_neg_I_mul (H : Matrix ι ι ℂ) (τ : ℝ) :
    NormedSpace.exp ((Complex.I * (τ : ℂ)) • H) *
      NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H) = 1 := by
  have hcomm : Commute ((Complex.I * (τ : ℂ)) • H) ((-Complex.I * (τ : ℂ)) • H) := by
    simp [Commute, SemiconjBy, smul_smul, mul_comm]
  rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul]
  simp

/-- Helper: `(exp((i τ) • H))ᴴ = exp((-i τ) • H)` for Hermitian `H`. -/
private lemma exp_I_mul_conjTranspose {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (τ : ℝ) :
    (NormedSpace.exp ((Complex.I * (τ : ℂ)) • H))ᴴ =
      NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H) := by
  have h' : (NormedSpace.exp ((Complex.I * (τ : ℂ)) • H))ᴴ *
      NormedSpace.exp ((Complex.I * (τ : ℂ)) • H) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (exp_I_mul_mem_unitaryGroup hH τ)
  calc
    (NormedSpace.exp ((Complex.I * (τ : ℂ)) • H))ᴴ
        = (NormedSpace.exp ((Complex.I * (τ : ℂ)) • H))ᴴ *
          (NormedSpace.exp ((Complex.I * (τ : ℂ)) • H) *
            NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H)) := by
            rw [exp_I_mul_mul_exp_neg_I_mul, Matrix.mul_one]
    _ = NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H) := by
          rw [← Matrix.mul_assoc, h', Matrix.one_mul]

/-- Integrability of the unitary conjugation integrand under any finite measure on `ℝ`. -/
theorem integrable_unitaryConj_of_isHermitian {μ : Measure ℝ} [IsFiniteMeasure μ]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (ρ : Matrix ι ι ℂ) :
    Integrable (fun τ : ℝ => NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H) * ρ *
      NormedSpace.exp ((Complex.I * (τ : ℂ)) • H)) μ := by
  have hcont : Continuous (fun τ : ℝ => NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H) * ρ *
      NormedSpace.exp ((Complex.I * (τ : ℂ)) • H)) := by
    have h1 : Continuous (fun τ : ℝ => ((-Complex.I * (τ : ℂ)) • H : Matrix ι ι ℂ)) := by
      have hsmul : (fun τ : ℝ => ((-Complex.I * (τ : ℂ)) • H : Matrix ι ι ℂ)) =
          fun τ => τ • ((-Complex.I) • H) := by
        ext τ i j; simp [Complex.real_smul]; ring
      rw [hsmul]; exact continuous_id.smul continuous_const
    have h2 : Continuous (fun τ : ℝ => ((Complex.I * (τ : ℂ)) • H : Matrix ι ι ℂ)) := by
      have hsmul : (fun τ : ℝ => ((Complex.I * (τ : ℂ)) • H : Matrix ι ι ℂ)) =
          fun τ => τ • (Complex.I • H) := by
        ext τ i j; simp [Complex.real_smul]; ring
      rw [hsmul]; exact continuous_id.smul continuous_const
    exact (((NormedSpace.exp_continuous (𝔸 := Matrix ι ι ℂ)).comp h1).mul continuous_const).mul
      ((NormedSpace.exp_continuous (𝔸 := Matrix ι ι ℂ)).comp h2)
  refine Integrable.mono' (integrable_const (‖ρ‖ : ℝ)) hcont.aestronglyMeasurable ?_
  filter_upwards with τ
  exact le_of_eq ((l2_opNorm_mul_unitary _ _ (exp_I_mul_mem_unitaryGroup hH τ)).trans
    (l2_opNorm_unitary_mul _ (matrixExp_hermitian_mem_unitaryGroup hH τ) ρ))

/-- Spectral entrywise evaluation of the phase-randomisation channel. -/
private lemma unitary_conj_phaseRandomisationChannel_apply {Δ : ℝ}
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (ρ : Matrix ι ι ℂ) (i j : ι) :
    let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
    (Uᴴ * phaseRandomisationChannel Δ H ρ * U) i j =
      (∫ τ : ℝ, Complex.exp (-Complex.I * (τ : ℂ) *
        ((hH.eigenvalues i - hH.eigenvalues j : ℝ) : ℂ)) ∂(phaseRandomisationMeasure Δ)) *
        (Uᴴ * ρ * U) i j := by
  have : IsProbabilityMeasure (phaseRandomisationMeasure Δ) :=
    phaseRandomisationMeasure_isProbabilityMeasure Δ
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  let Llin : Matrix ι ι ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M => (Uᴴ * M * U) i j
      map_add' := fun A B => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r A => by simp }
  let L : Matrix ι ι ℂ →L[ℝ] ℂ := ⟨Llin, Llin.continuous_of_finiteDimensional⟩
  have hint := integrable_unitaryConj_of_isHermitian (μ := phaseRandomisationMeasure Δ) hH ρ
  have hcomm := L.integral_comp_comm hint
  change L (phaseRandomisationChannel Δ H ρ) = _
  rw [phaseRandomisationChannel_eq_integral, ← hcomm]
  have hspec : ∀ τ : ℝ,
      L (NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H) * ρ *
        NormedSpace.exp ((Complex.I * (τ : ℂ)) • H)) =
        Complex.exp (-Complex.I * (τ : ℂ) *
          ((hH.eigenvalues i - hH.eigenvalues j : ℝ) : ℂ)) * (Uᴴ * ρ * U) i j := by
    intro τ
    change (Uᴴ * (NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H) * ρ *
      NormedSpace.exp ((Complex.I * (τ : ℂ)) • H)) * U) i j = _
    have hexp1 : NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H) =
        U * Matrix.diagonal
          (fun k => Complex.exp (-Complex.I * (τ : ℂ) * hH.eigenvalues k)) * Uᴴ :=
      matrixExp_hermitian_spectral hH τ
    have hexp2 : NormedSpace.exp ((Complex.I * (τ : ℂ)) • H) =
        U * Matrix.diagonal
          (fun k => Complex.exp (Complex.I * (τ : ℂ) * hH.eigenvalues k)) * Uᴴ := by
      have h := matrixExp_hermitian_spectral hH (-τ)
      have heq : ((-Complex.I * ((-τ : ℝ) : ℂ)) • H) = (Complex.I * (τ : ℂ)) • H := by
        congr 1; push_cast; ring
      have hdiag : (fun k => Complex.exp (-Complex.I * ((-τ : ℝ) : ℂ) * hH.eigenvalues k)) =
          (fun k => Complex.exp (Complex.I * (τ : ℂ) * hH.eigenvalues k)) := by
        ext k; congr 1; push_cast; ring
      rwa [heq, hdiag] at h
    have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    have hcalc : Uᴴ * (NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H) * ρ *
        NormedSpace.exp ((Complex.I * (τ : ℂ)) • H)) * U =
        Matrix.diagonal (fun k => Complex.exp (-Complex.I * (τ : ℂ) * hH.eigenvalues k)) *
          (Uᴴ * ρ * U) *
          Matrix.diagonal (fun k => Complex.exp (Complex.I * (τ : ℂ) * hH.eigenvalues k)) := by
      rw [hexp1, hexp2]
      let D₁ := Matrix.diagonal (fun k => Complex.exp (-Complex.I * (τ : ℂ) * hH.eigenvalues k))
      let D₂ := Matrix.diagonal (fun k => Complex.exp (Complex.I * (τ : ℂ) * hH.eigenvalues k))
      calc
        Uᴴ * (U * D₁ * Uᴴ * ρ * (U * D₂ * Uᴴ)) * U
            = (Uᴴ * U) * D₁ * (Uᴴ * ρ * U) * D₂ * (Uᴴ * U) := by simp [Matrix.mul_assoc]
        _ = _ := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
    rw [hcalc, Matrix.mul_diagonal, Matrix.diagonal_mul]
    calc
      Complex.exp (-Complex.I * (τ : ℂ) * hH.eigenvalues i) * (Uᴴ * ρ * U) i j *
          Complex.exp (Complex.I * (τ : ℂ) * hH.eigenvalues j)
          = (Complex.exp (-Complex.I * (τ : ℂ) * hH.eigenvalues i) *
              Complex.exp (Complex.I * (τ : ℂ) * hH.eigenvalues j)) * (Uᴴ * ρ * U) i j := by ring
      _ = Complex.exp (-Complex.I * (τ : ℂ) * ((hH.eigenvalues i - hH.eigenvalues j : ℝ) : ℂ)) *
            (Uᴴ * ρ * U) i j := by rw [← Complex.exp_add]; congr 2; push_cast; ring
  simp_rw [hspec]
  rw [integral_mul_const]

/-- Dephasing identity for `phaseRandomisationChannel`:
`Φ(ρ) = P ρ P + Q Φ(ρ) Q` whenever `|ω - ω₀| ≥ Δ` for every eigenvalue `ω ≠ ω₀` of `H`. -/
theorem phaseRandomisationChannel_dephasing {Δ ω₀ : ℝ} (hΔ : 0 < Δ)
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hgap : ∀ i : ι, hH.eigenvalues i ≠ ω₀ → Δ ≤ |hH.eigenvalues i - ω₀|)
    (ρ : Matrix ι ι ℂ) :
    let P := eigenprojector H hH ω₀
    let Q := eigenprojectorCompl H hH ω₀
    phaseRandomisationChannel Δ H ρ =
      P * ρ * P + Q * phaseRandomisationChannel Δ H ρ * Q := by
  have : IsProbabilityMeasure (phaseRandomisationMeasure Δ) :=
    phaseRandomisationMeasure_isProbabilityMeasure Δ
  dsimp only
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  let Φρ := phaseRandomisationChannel Δ H ρ
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  suffices hconj : Uᴴ * Φρ * U =
      Uᴴ * (eigenprojector H hH ω₀ * ρ * eigenprojector H hH ω₀ +
        eigenprojectorCompl H hH ω₀ * Φρ * eigenprojectorCompl H hH ω₀) * U by
    calc
      Φρ = (U * Uᴴ) * Φρ * (U * Uᴴ) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * Φρ * U) * Uᴴ := by simp [Matrix.mul_assoc]
      _ = U * (Uᴴ * (eigenprojector H hH ω₀ * ρ * eigenprojector H hH ω₀ +
            eigenprojectorCompl H hH ω₀ * Φρ * eigenprojectorCompl H hH ω₀) * U) * Uᴴ := by
            rw [hconj]
      _ = (U * Uᴴ) * (eigenprojector H hH ω₀ * ρ * eigenprojector H hH ω₀ +
            eigenprojectorCompl H hH ω₀ * Φρ * eigenprojectorCompl H hH ω₀) * (U * Uᴴ) := by
            simp [Matrix.mul_assoc]
      _ = _ := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
  have hPdiag : Uᴴ * eigenprojector H hH ω₀ * U =
      Matrix.diagonal (fun i => if hH.eigenvalues i = ω₀ then (1 : ℂ) else 0) := by
    rw [eigenprojector_eq_conj_diagonal]
    calc
      Uᴴ * (U * Matrix.diagonal (fun i => if hH.eigenvalues i = ω₀ then (1 : ℂ) else 0) * Uᴴ) * U
          = (Uᴴ * U) * Matrix.diagonal (fun i => if hH.eigenvalues i = ω₀ then (1 : ℂ) else 0) *
            (Uᴴ * U) := by simp [Matrix.mul_assoc]
      _ = _ := by rw [hU'U, Matrix.one_mul, Matrix.mul_one]
  have hQdiag : Uᴴ * eigenprojectorCompl H hH ω₀ * U =
      Matrix.diagonal (fun i => if hH.eigenvalues i = ω₀ then (0 : ℂ) else 1) := by
    rw [eigenprojectorCompl_eq_conj_diagonal]
    calc
      Uᴴ * (U * Matrix.diagonal (fun i => if hH.eigenvalues i = ω₀ then (0 : ℂ) else 1) * Uᴴ) * U
          = (Uᴴ * U) * Matrix.diagonal (fun i => if hH.eigenvalues i = ω₀ then (0 : ℂ) else 1) *
            (Uᴴ * U) := by simp [Matrix.mul_assoc]
      _ = _ := by rw [hU'U, Matrix.one_mul, Matrix.mul_one]
  have hRHS_eq : Uᴴ * (eigenprojector H hH ω₀ * ρ * eigenprojector H hH ω₀ +
        eigenprojectorCompl H hH ω₀ * Φρ * eigenprojectorCompl H hH ω₀) * U =
      Matrix.diagonal (fun i => if hH.eigenvalues i = ω₀ then (1 : ℂ) else 0) * (Uᴴ * ρ * U) *
        Matrix.diagonal (fun i => if hH.eigenvalues i = ω₀ then (1 : ℂ) else 0) +
      Matrix.diagonal (fun i => if hH.eigenvalues i = ω₀ then (0 : ℂ) else 1) * (Uᴴ * Φρ * U) *
        Matrix.diagonal (fun i => if hH.eigenvalues i = ω₀ then (0 : ℂ) else 1) := by
    rw [Matrix.mul_add, Matrix.add_mul]
    congr 1
    · calc
        Uᴴ * (eigenprojector H hH ω₀ * ρ * eigenprojector H hH ω₀) * U
            = (Uᴴ * eigenprojector H hH ω₀ * (U * Uᴴ) * ρ * (U * Uᴴ) *
                eigenprojector H hH ω₀ * U) := by rw [hUU]; simp [Matrix.mul_assoc]
        _ = (Uᴴ * eigenprojector H hH ω₀ * U) * (Uᴴ * ρ * U) *
              (Uᴴ * eigenprojector H hH ω₀ * U) := by simp [Matrix.mul_assoc]
        _ = _ := by rw [hPdiag]
    · calc
        Uᴴ * (eigenprojectorCompl H hH ω₀ * Φρ * eigenprojectorCompl H hH ω₀) * U
            = (Uᴴ * eigenprojectorCompl H hH ω₀ * (U * Uᴴ) * Φρ * (U * Uᴴ) *
                eigenprojectorCompl H hH ω₀ * U) := by rw [hUU]; simp [Matrix.mul_assoc]
        _ = (Uᴴ * eigenprojectorCompl H hH ω₀ * U) * (Uᴴ * Φρ * U) *
              (Uᴴ * eigenprojectorCompl H hH ω₀ * U) := by simp [Matrix.mul_assoc]
        _ = _ := by rw [hQdiag]
  rw [hRHS_eq]
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hi : hH.eigenvalues i = ω₀ <;> by_cases hj : hH.eigenvalues j = ω₀
  · simp only [hi, hj, ↓reduceIte, one_mul, mul_one, zero_mul, mul_zero, add_zero]
    have hval := unitary_conj_phaseRandomisationChannel_apply (Δ := Δ) hH ρ i j
    dsimp only at hval
    rw [hval, hi, hj, sub_self]
    simp [U]
  · simp only [hi, hj, ↓reduceIte, one_mul, mul_zero, zero_mul, add_zero]
    have hval := unitary_conj_phaseRandomisationChannel_apply (Δ := Δ) hH ρ i j
    dsimp only at hval
    rw [hval, phaseRandomisationMeasure_charFun_eq_zero hΔ
      (by rw [hi, abs_sub_comm]; exact hgap j hj), zero_mul]
  · simp only [hi, hj, ↓reduceIte, zero_mul, mul_zero, add_zero]
    have hval := unitary_conj_phaseRandomisationChannel_apply (Δ := Δ) hH ρ i j
    dsimp only at hval
    rw [hval, phaseRandomisationMeasure_charFun_eq_zero hΔ (by rw [hj]; exact hgap i hi), zero_mul]
  · simp only [hi, hj, ↓reduceIte, zero_mul, mul_zero, zero_add, one_mul, mul_one]

/-- **Proposition 1** (`\label{phaseRandomisation}`, `main.tex:144-150`):
For any Hermitian Hamiltonian `H`, eigenvalue `ω₀`, and spectral gap lower bound `Δ > 0`
(every eigenvalue `ω ≠ ω₀` of `H` satisfies `|ω - ω₀| ≥ Δ`), there exists a probability measure
`μ` on `ℝ` (witnessed by `phaseRandomisationMeasure Δ`) with expected evolution time
`∫ |τ| dμ = t₀ / Δ` (`t₀ = 2.32132`) such that for every state `ρ`,
`⟨e^{-i τ H} ρ e^{i τ H}⟩ = P ρ P + Q ⟨e^{-i τ H} ρ e^{i τ H}⟩ Q`. -/
theorem proposition_phaseRandomisation {Δ ω₀ : ℝ} (hΔ : 0 < Δ)
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hgap : ∀ i : ι, hH.eigenvalues i ≠ ω₀ → Δ ≤ |hH.eigenvalues i - ω₀|) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      Integrable (fun τ : ℝ => |τ|) μ ∧
      (∫ τ : ℝ, |τ| ∂μ) = phaseRandomisationConst / Δ ∧
      ∀ ρ : Matrix ι ι ℂ,
        let P := eigenprojector H hH ω₀
        let Q := eigenprojectorCompl H hH ω₀
        (∫ τ : ℝ, NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H) * ρ *
            NormedSpace.exp ((Complex.I * (τ : ℂ)) • H) ∂μ) =
          P * ρ * P +
          Q * (∫ τ : ℝ, NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H) * ρ *
            NormedSpace.exp ((Complex.I * (τ : ℂ)) • H) ∂μ) * Q := by
  refine ⟨phaseRandomisationMeasure Δ, phaseRandomisationMeasure_isProbabilityMeasure Δ,
    phaseRandomisationMeasure_integrable_abs hΔ, phaseRandomisationMeasure_expected_abs hΔ, ?_⟩
  intro ρ
  exact phaseRandomisationChannel_dephasing hΔ hH hgap ρ

/-- `phaseRandomisationChannel` is additive in `ρ`. -/
theorem phaseRandomisationChannel_add {Δ : ℝ} {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (A B : Matrix ι ι ℂ) :
    phaseRandomisationChannel Δ H (A + B) =
      phaseRandomisationChannel Δ H A + phaseRandomisationChannel Δ H B := by
  have : IsProbabilityMeasure (phaseRandomisationMeasure Δ) :=
    phaseRandomisationMeasure_isProbabilityMeasure Δ
  rw [phaseRandomisationChannel_eq_integral, phaseRandomisationChannel_eq_integral,
    phaseRandomisationChannel_eq_integral,
    ← integral_add (integrable_unitaryConj_of_isHermitian hH A)
      (integrable_unitaryConj_of_isHermitian hH B)]
  congr 1; ext τ; simp [Matrix.mul_add, Matrix.add_mul]

/-- `phaseRandomisationChannel` is `ℂ`-homogeneous in `ρ`. -/
theorem phaseRandomisationChannel_smul {Δ : ℝ} {H : Matrix ι ι ℂ} (c : ℂ) (A : Matrix ι ι ℂ) :
    phaseRandomisationChannel Δ H (c • A) = c • phaseRandomisationChannel Δ H A := by
  rw [phaseRandomisationChannel_eq_integral, phaseRandomisationChannel_eq_integral,
    ← integral_smul]
  congr 1; ext τ; simp

/-- `phaseRandomisationChannel` maps `0` to `0`. -/
theorem phaseRandomisationChannel_zero (Δ : ℝ) (H : Matrix ι ι ℂ) :
    phaseRandomisationChannel Δ H 0 = 0 := by
  simp [phaseRandomisationChannel_eq_integral]

/-- `phaseRandomisationChannel` preserves Hermitianness. -/
theorem phaseRandomisationChannel_isHermitian {Δ : ℝ} {H ρ : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (hρ : ρ.IsHermitian) :
    (phaseRandomisationChannel Δ H ρ).IsHermitian := by
  have : IsProbabilityMeasure (phaseRandomisationMeasure Δ) :=
    phaseRandomisationMeasure_isProbabilityMeasure Δ
  let Llin : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ :=
    { toFun := fun M => Mᴴ
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r M => by
        ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul] }
  let L : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ := ⟨Llin, Llin.continuous_of_finiteDimensional⟩
  have hcomm := L.integral_comp_comm
    (integrable_unitaryConj_of_isHermitian (μ := phaseRandomisationMeasure Δ) hH ρ)
  change L (phaseRandomisationChannel Δ H ρ) = phaseRandomisationChannel Δ H ρ
  rw [phaseRandomisationChannel_eq_integral, ← hcomm]
  refine congrArg (fun f : ℝ → Matrix ι ι ℂ => ∫ τ : ℝ, f τ ∂(phaseRandomisationMeasure Δ))
    (funext fun τ => ?_)
  change (NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H) * ρ *
    NormedSpace.exp ((Complex.I * (τ : ℂ)) • H))ᴴ = _
  have hU2 := exp_I_mul_conjTranspose hH τ
  have hU1 : (NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H))ᴴ =
      NormedSpace.exp ((Complex.I * (τ : ℂ)) • H) := by
    rw [← hU2, Matrix.conjTranspose_conjTranspose]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hU1, hU2, hρ.eq, Matrix.mul_assoc]

/-- `phaseRandomisationChannel` preserves positive semidefiniteness. -/
theorem phaseRandomisationChannel_posSemidef {Δ : ℝ} {H ρ : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (hρ : ρ.PosSemidef) :
    (phaseRandomisationChannel Δ H ρ).PosSemidef := by
  have : IsProbabilityMeasure (phaseRandomisationMeasure Δ) :=
    phaseRandomisationMeasure_isProbabilityMeasure Δ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨phaseRandomisationChannel_isHermitian hH hρ.isHermitian, fun x => ?_⟩
  let Llin : Matrix ι ι ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M => star x ⬝ᵥ M *ᵥ x
      map_add' := fun A B => by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun r A => by simp [Matrix.smul_mulVec, dotProduct_smul] }
  let L : Matrix ι ι ℂ →L[ℝ] ℂ := ⟨Llin, Llin.continuous_of_finiteDimensional⟩
  have hint := integrable_unitaryConj_of_isHermitian (μ := phaseRandomisationMeasure Δ) hH ρ
  have hcomm := L.integral_comp_comm hint
  change 0 ≤ L (phaseRandomisationChannel Δ H ρ)
  rw [phaseRandomisationChannel_eq_integral, ← hcomm]
  have hreal_nonneg : ∀ τ : ℝ,
      0 ≤ (L (NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H) * ρ *
        NormedSpace.exp ((Complex.I * (τ : ℂ)) • H))).re ∧
      (L (NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H) * ρ *
        NormedSpace.exp ((Complex.I * (τ : ℂ)) • H))).im = 0 := by
    intro τ
    change 0 ≤ (star x ⬝ᵥ (NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H) * ρ *
      NormedSpace.exp ((Complex.I * (τ : ℂ)) • H)) *ᵥ x).re ∧
      (star x ⬝ᵥ (NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H) * ρ *
      NormedSpace.exp ((Complex.I * (τ : ℂ)) • H)) *ᵥ x).im = 0
    rw [← exp_I_mul_conjTranspose hH τ]
    have hpsd := hρ.conjTranspose_mul_mul_same (NormedSpace.exp ((Complex.I * (τ : ℂ)) • H))
    have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 x
    exact ⟨(Complex.le_def.mp h0).1, (Complex.le_def.mp h0).2.symm⟩
  have hint_L := L.integrable_comp hint
  rw [Complex.le_def]
  constructor
  · change 0 ≤ (∫ τ, L _ ∂_).re
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint_L]
    exact integral_nonneg fun τ => (hreal_nonneg τ).1
  · change 0 = (∫ τ, L _ ∂_).im
    rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint_L]
    have hz : ∀ τ : ℝ, Complex.imCLM (L (NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H) * ρ *
        NormedSpace.exp ((Complex.I * (τ : ℂ)) • H))) = 0 := fun τ => (hreal_nonneg τ).2
    simp_rw [hz]
    simp

/-- `phaseRandomisationChannel` is trace-preserving. -/
theorem phaseRandomisationChannel_trace {Δ : ℝ} {H ρ : Matrix ι ι ℂ}
    (hH : H.IsHermitian) :
    Matrix.trace (phaseRandomisationChannel Δ H ρ) = Matrix.trace ρ := by
  have : IsProbabilityMeasure (phaseRandomisationMeasure Δ) :=
    phaseRandomisationMeasure_isProbabilityMeasure Δ
  let Llin : Matrix ι ι ℂ →ₗ[ℝ] ℂ :=
    { toFun := Matrix.trace
      map_add' := Matrix.trace_add
      map_smul' := fun r M => by simp [Matrix.trace_smul] }
  let L : Matrix ι ι ℂ →L[ℝ] ℂ := ⟨Llin, Llin.continuous_of_finiteDimensional⟩
  have hcomm := L.integral_comp_comm
    (integrable_unitaryConj_of_isHermitian (μ := phaseRandomisationMeasure Δ) hH ρ)
  change L (phaseRandomisationChannel Δ H ρ) = Matrix.trace ρ
  rw [phaseRandomisationChannel_eq_integral, ← hcomm]
  have htr : ∀ τ : ℝ, L (NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H) * ρ *
      NormedSpace.exp ((Complex.I * (τ : ℂ)) • H)) = Matrix.trace ρ := fun τ => by
    change Matrix.trace (NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H) * ρ *
      NormedSpace.exp ((Complex.I * (τ : ℂ)) • H)) = Matrix.trace ρ
    rw [Matrix.trace_mul_cycle, exp_I_mul_mul_exp_neg_I_mul, Matrix.one_mul]
  simp_rw [htr]
  simp

/-- `phaseRandomisationChannel` preserves density matrices. -/
theorem phaseRandomisationChannel_isDensityMatrix {Δ : ℝ} {H ρ : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix (phaseRandomisationChannel Δ H ρ) :=
  ⟨phaseRandomisationChannel_posSemidef hH hρ.1,
    (phaseRandomisationChannel_trace hH).trans hρ.2⟩

/-- Operator-norm contractivity of `phaseRandomisationChannel`. -/
theorem phaseRandomisationChannel_l2_opNorm_le {Δ : ℝ} {H A : Matrix ι ι ℂ}
    (hH : H.IsHermitian) :
    ‖phaseRandomisationChannel Δ H A‖ ≤ ‖A‖ := by
  have : IsProbabilityMeasure (phaseRandomisationMeasure Δ) :=
    phaseRandomisationMeasure_isProbabilityMeasure Δ
  rw [phaseRandomisationChannel_eq_integral]
  calc
    ‖∫ τ : ℝ, NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H) * A *
        NormedSpace.exp ((Complex.I * (τ : ℂ)) • H) ∂(phaseRandomisationMeasure Δ)‖
        ≤ ∫ τ : ℝ, ‖NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H) * A *
            NormedSpace.exp ((Complex.I * (τ : ℂ)) • H)‖ ∂(phaseRandomisationMeasure Δ) :=
          norm_integral_le_integral_norm _
    _ = ∫ _ : ℝ, ‖A‖ ∂(phaseRandomisationMeasure Δ) := by
          congr 1; ext τ
          exact (l2_opNorm_mul_unitary _ _ (exp_I_mul_mem_unitaryGroup hH τ)).trans
            (l2_opNorm_unitary_mul _ (matrixExp_hermitian_mem_unitaryGroup hH τ) A)
    _ = ‖A‖ := by simp

/-- Trace-norm contractivity of `phaseRandomisationChannel`. -/
theorem phaseRandomisationChannel_traceNorm_le {Δ : ℝ} {H A : Matrix ι ι ℂ}
    (hH : H.IsHermitian) :
    Matrix.traceNorm (phaseRandomisationChannel Δ H A) ≤ Matrix.traceNorm A := by
  have : IsProbabilityMeasure (phaseRandomisationMeasure Δ) :=
    phaseRandomisationMeasure_isProbabilityMeasure Δ
  obtain ⟨W, hW_mem, hW_eq, _⟩ := Matrix.traceNorm_eq_max_re_trace (phaseRandomisationChannel Δ H A)
  obtain ⟨U₀, _, hU₀_eq, hU₀_max⟩ := Matrix.traceNorm_eq_max_re_trace A
  let Llin : Matrix ι ι ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun M => (Matrix.trace (Wᴴ * M)).re
      map_add' := fun X Y => by simp [Matrix.mul_add]
      map_smul' := fun r X => by simp [Complex.real_smul] }
  let L : Matrix ι ι ℂ →L[ℝ] ℝ := ⟨Llin, Llin.continuous_of_finiteDimensional⟩
  have hint := integrable_unitaryConj_of_isHermitian (μ := phaseRandomisationMeasure Δ) hH A
  have hcomm := L.integral_comp_comm hint
  rw [← hW_eq]
  change L (phaseRandomisationChannel Δ H A) ≤ Matrix.traceNorm A
  rw [phaseRandomisationChannel_eq_integral, ← hcomm]
  have hle : ∀ τ : ℝ, L (NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H) * A *
      NormedSpace.exp ((Complex.I * (τ : ℂ)) • H)) ≤ Matrix.traceNorm A := by
    intro τ
    change (Matrix.trace (Wᴴ * (NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H) * A *
      NormedSpace.exp ((Complex.I * (τ : ℂ)) • H)))).re ≤ Matrix.traceNorm A
    let U1 : Matrix ι ι ℂ := NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H)
    let U2 : Matrix ι ι ℂ := NormedSpace.exp ((Complex.I * (τ : ℂ)) • H)
    let V : Matrix ι ι ℂ := U2 * W * U1
    have hV_mem : V ∈ Matrix.unitaryGroup ι ℂ :=
      Submonoid.mul_mem _
        (Submonoid.mul_mem _ (exp_I_mul_mem_unitaryGroup hH τ) hW_mem)
        (matrixExp_hermitian_mem_unitaryGroup hH τ)
    have hU2_adj : U2ᴴ = U1 := exp_I_mul_conjTranspose hH τ
    have hU1_adj : U1ᴴ = U2 := by rw [← hU2_adj, Matrix.conjTranspose_conjTranspose]
    have hV_adj : Vᴴ = U2 * Wᴴ * U1 := by
      dsimp only [V]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hU1_adj, hU2_adj, Matrix.mul_assoc]
    have htr : Matrix.trace (Wᴴ * (U1 * A * U2)) = Matrix.trace (Vᴴ * A) := by
      rw [hV_adj]
      calc
        Matrix.trace (Wᴴ * (U1 * A * U2))
            = Matrix.trace ((Wᴴ * U1 * A) * U2) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (U2 * (Wᴴ * U1 * A)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (U2 * Wᴴ * U1 * A) := by simp only [Matrix.mul_assoc]
    rw [htr, ← hU₀_eq]
    exact hU₀_max V hV_mem
  calc
    ∫ τ : ℝ, L (NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H) * A *
        NormedSpace.exp ((Complex.I * (τ : ℂ)) • H)) ∂(phaseRandomisationMeasure Δ)
        ≤ ∫ _ : ℝ, Matrix.traceNorm A ∂(phaseRandomisationMeasure Δ) :=
          integral_mono (L.integrable_comp hint) (integrable_const _) hle
    _ = Matrix.traceNorm A := by simp

/-- Continuity of `s ↦ phaseRandomisationChannel (Δ s) (H s) (ρ s)` along a continuous path
of positive gaps, Hermitian Hamiltonians, and matrices on `S`. -/
theorem continuousOn_phaseRandomisationChannel {S : Set ℝ}
    {Δ : ℝ → ℝ} {H ρ : ℝ → Matrix ι ι ℂ}
    (hΔ_cont : ContinuousOn Δ S) (hΔ_pos : ∀ s ∈ S, 0 < Δ s)
    (hH_cont : ContinuousOn H S) (hH_herm : ∀ s ∈ S, (H s).IsHermitian)
    (hρ_cont : ContinuousOn ρ S) (hρ_bdd : ∃ M : ℝ, ∀ s ∈ S, ‖ρ s‖ ≤ M) :
    ContinuousOn (fun s => phaseRandomisationChannel (Δ s) (H s) (ρ s)) S := by
  have : IsProbabilityMeasure baseMeasure := baseMeasure_isProbabilityMeasure
  rcases hρ_bdd with ⟨M, hM⟩
  have hrew : ∀ s ∈ S, phaseRandomisationChannel (Δ s) (H s) (ρ s) =
      ∫ ξ : ℝ, NormedSpace.exp ((-Complex.I *
          (((2 * Real.pi * rescaleFactor / Δ s) * ξ : ℝ) : ℂ)) • H s) * ρ s *
        NormedSpace.exp ((Complex.I *
          (((2 * Real.pi * rescaleFactor / Δ s) * ξ : ℝ) : ℂ)) • H s) ∂baseMeasure := by
    intro s _
    rw [phaseRandomisationChannel_eq_integral, phaseRandomisationMeasure]
    have hcont_τ : Continuous (fun τ : ℝ => NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H s) * ρ s *
        NormedSpace.exp ((Complex.I * (τ : ℂ)) • H s)) := by
      have h1 : Continuous (fun τ : ℝ => ((-Complex.I * (τ : ℂ)) • H s : Matrix ι ι ℂ)) := by
        have hsmul : (fun τ : ℝ => ((-Complex.I * (τ : ℂ)) • H s : Matrix ι ι ℂ)) =
            fun τ => τ • ((-Complex.I) • H s) := by
          ext τ i j; simp [Complex.real_smul]; ring
        rw [hsmul]; exact continuous_id.smul continuous_const
      have h2 : Continuous (fun τ : ℝ => ((Complex.I * (τ : ℂ)) • H s : Matrix ι ι ℂ)) := by
        have hsmul : (fun τ : ℝ => ((Complex.I * (τ : ℂ)) • H s : Matrix ι ι ℂ)) =
            fun τ => τ • (Complex.I • H s) := by
          ext τ i j; simp [Complex.real_smul]; ring
        rw [hsmul]; exact continuous_id.smul continuous_const
      exact (((NormedSpace.exp_continuous (𝔸 := Matrix ι ι ℂ)).comp h1).mul continuous_const).mul
        ((NormedSpace.exp_continuous (𝔸 := Matrix ι ι ℂ)).comp h2)
    exact integral_map (continuous_const.mul continuous_id).aemeasurable
      hcont_τ.aestronglyMeasurable
  refine ContinuousOn.congr ?_ hrew
  refine continuousOn_of_dominated (bound := fun _ => max M 0) ?_ ?_ (integrable_const _) ?_
  · intro s _
    have hcont_ξ : Continuous (fun ξ : ℝ =>
        NormedSpace.exp ((-Complex.I *
            (((2 * Real.pi * rescaleFactor / Δ s) * ξ : ℝ) : ℂ)) • H s) * ρ s *
          NormedSpace.exp ((Complex.I *
            (((2 * Real.pi * rescaleFactor / Δ s) * ξ : ℝ) : ℂ)) • H s)) := by
      have h1 : Continuous (fun ξ : ℝ =>
          ((-Complex.I * (((2 * Real.pi * rescaleFactor / Δ s) * ξ : ℝ) : ℂ)) • H s :
            Matrix ι ι ℂ)) := by
        have hsmul : (fun ξ : ℝ =>
            ((-Complex.I * (((2 * Real.pi * rescaleFactor / Δ s) * ξ : ℝ) : ℂ)) • H s :
              Matrix ι ι ℂ)) =
            fun ξ => ((2 * Real.pi * rescaleFactor / Δ s) * ξ) • ((-Complex.I) • H s) := by
          ext ξ i j; simp [Complex.real_smul]; ring
        rw [hsmul]; exact (continuous_const.mul continuous_id).smul continuous_const
      have h2 : Continuous (fun ξ : ℝ =>
          ((Complex.I * (((2 * Real.pi * rescaleFactor / Δ s) * ξ : ℝ) : ℂ)) • H s :
            Matrix ι ι ℂ)) := by
        have hsmul : (fun ξ : ℝ =>
            ((Complex.I * (((2 * Real.pi * rescaleFactor / Δ s) * ξ : ℝ) : ℂ)) • H s :
              Matrix ι ι ℂ)) =
            fun ξ => ((2 * Real.pi * rescaleFactor / Δ s) * ξ) • (Complex.I • H s) := by
          ext ξ i j; simp [Complex.real_smul]; ring
        rw [hsmul]; exact (continuous_const.mul continuous_id).smul continuous_const
      exact (((NormedSpace.exp_continuous (𝔸 := Matrix ι ι ℂ)).comp h1).mul continuous_const).mul
        ((NormedSpace.exp_continuous (𝔸 := Matrix ι ι ℂ)).comp h2)
    exact hcont_ξ.aestronglyMeasurable
  · intro s hs
    filter_upwards with ξ
    let τ : ℝ := (2 * Real.pi * rescaleFactor / Δ s) * ξ
    have hnorm : ‖NormedSpace.exp ((-Complex.I * (τ : ℂ)) • H s) * ρ s *
        NormedSpace.exp ((Complex.I * (τ : ℂ)) • H s)‖ = ‖ρ s‖ :=
      (l2_opNorm_mul_unitary _ _ (exp_I_mul_mem_unitaryGroup (hH_herm s hs) τ)).trans
        (l2_opNorm_unitary_mul _ (matrixExp_hermitian_mem_unitaryGroup (hH_herm s hs) τ) (ρ s))
    exact (le_of_eq hnorm).trans ((hM s hs).trans (le_max_left _ _))
  · filter_upwards with ξ
    have hsc : ContinuousOn (fun s : ℝ => (2 * Real.pi * rescaleFactor / Δ s) * ξ) S :=
      (continuousOn_const.div hΔ_cont fun s hs => ne_of_gt (hΔ_pos s hs)).mul continuousOn_const
    have hnegI : ContinuousOn (fun s : ℝ => (-Complex.I) • H s) S :=
      ContinuousOn.smul (f := fun _ => (-Complex.I : ℂ)) continuousOn_const hH_cont
    have hposI : ContinuousOn (fun s : ℝ => Complex.I • H s) S :=
      ContinuousOn.smul (f := fun _ => (Complex.I : ℂ)) continuousOn_const hH_cont
    have h1 : ContinuousOn (fun s : ℝ =>
        ((-Complex.I * (((2 * Real.pi * rescaleFactor / Δ s) * ξ : ℝ) : ℂ)) • H s :
          Matrix ι ι ℂ)) S := by
      have hsmul : (fun s : ℝ =>
          ((-Complex.I * (((2 * Real.pi * rescaleFactor / Δ s) * ξ : ℝ) : ℂ)) • H s :
            Matrix ι ι ℂ)) =
          fun s => ((2 * Real.pi * rescaleFactor / Δ s) * ξ) • ((-Complex.I) • H s) := by
        ext s i j; simp [Complex.real_smul]; ring
      rw [hsmul]; exact hsc.smul hnegI
    have h2 : ContinuousOn (fun s : ℝ =>
        ((Complex.I * (((2 * Real.pi * rescaleFactor / Δ s) * ξ : ℝ) : ℂ)) • H s :
          Matrix ι ι ℂ)) S := by
      have hsmul : (fun s : ℝ =>
          ((Complex.I * (((2 * Real.pi * rescaleFactor / Δ s) * ξ : ℝ) : ℂ)) • H s :
            Matrix ι ι ℂ)) =
          fun s => ((2 * Real.pi * rescaleFactor / Δ s) * ξ) • (Complex.I • H s) := by
        ext s i j; simp [Complex.real_smul]; ring
      rw [hsmul]; exact hsc.smul hposI
    exact (((NormedSpace.exp_continuous (𝔸 := Matrix ι ι ℂ)).comp_continuousOn h1).mul hρ_cont).mul
      ((NormedSpace.exp_continuous (𝔸 := Matrix ι ι ℂ)).comp_continuousOn h2)

end ChannelAndProposition1

end

end Papers.arxiv_2406_03972
