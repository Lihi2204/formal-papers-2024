module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, Vitaly Volpert,
   "Existence of stationary solutions for some integro-differential equations with the double
   scale anomalous diffusion", arXiv:2411.19383, https://arxiv.org/abs/2411.19383. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_19383/README.md.
-/

public import Papers.arxiv_2411_19383.Defs

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Solvability and Sequential Stability for the Linear Double-Scale Poisson Problem in ℝ³

This module establishes the linear solvability and sequential stability theory for the double-scale
anomalous diffusion Poisson problem `[(-Δ)^{s₁} + (-Δ)^{s₂}] u = f` in `ℝ³` (`0 < s₁ < s₂ < 1`):

1. **First-moment `L¹` integrability and Lipschitz bound at `0` for `bochnerFourier`**:
   `integrable_of_memLp_two_of_integrable_norm_mul` shows `f ∈ L²(ℝ³)` and `|x| f(x) ∈ L¹(ℝ³)` imply
   `f ∈ L¹(ℝ³)`, while `bochnerFourier_ofReal_zero` and `norm_bochnerFourier_ofReal_sub_zero_le`
   establish `f̂(0) = (2π)^{-3/2} ∫ f(x) dx` and `|f̂(p) - f̂(0)| ≤ (2π)^{-3/2} ‖x f‖_{L¹} |p|`.
2. **Existence and uniqueness of `H^{2 s₂}(ℝ³)` solutions (Lemma 4.1)**:
   * `linearDoubleScale_existsUnique_of_lt_three_quarters`: when `s₁ ∈ (0, 3/4)` and `f ∈ L¹ ∩ L²`,
     a unique solution `u ∈ H^{2 s₂}(ℝ³)` exists unconditionally.
   * `exists_linearDoubleScaleSolution_iff_integral_eq_zero` and
     `linearDoubleScale_existsUnique_iff_integral_eq_zero`: when `s₁ ∈ [3/4, 1)`, `f ∈ L²`, and
     `|x| f(x) ∈ L¹`, a unique solution `u ∈ H^{2 s₂}(ℝ³)` exists if and only if `∫ f(x) dx = 0`.
3. **Solvability in the sense of sequences (Lemma 4.2)**:
   `norm_sub_realFracSobolev_two_s2_le`, `tendsto_linearDoubleScaleSolution_of_lt_three_quarters`,
   `existsUnique_tendsto_linearDoubleScale_of_lt_three_quarters`,
   `tendsto_linearDoubleScaleSolution_of_ge_three_quarters`, and
   `existsUnique_tendsto_linearDoubleScale_of_ge_three_quarters` prove `H^{2 s₂}(ℝ³)`
   convergence `u_n → u` under `L²` convergence `f_n → f` coupled with `L¹` convergence (for
   `s₁ < 3/4`) or weighted first-moment `L¹` convergence and orthogonality `(f_n, 1)_{L²} = 0` (for
   `s₁ ≥ 3/4`).

## Main declarations

* `Papers.arxiv_2411_19383.integrable_of_memLp_two_of_integrable_norm_mul`,
  `Papers.arxiv_2411_19383.bochnerFourier_ofReal_zero`,
  `Papers.arxiv_2411_19383.norm_bochnerFourier_ofReal_sub_zero_le`.
* `Papers.arxiv_2411_19383.linearDoubleScale_existsUnique_of_lt_three_quarters`,
  `Papers.arxiv_2411_19383.exists_linearDoubleScaleSolution_iff_integral_eq_zero`,
  `Papers.arxiv_2411_19383.linearDoubleScale_existsUnique_iff_integral_eq_zero`.
* `Papers.arxiv_2411_19383.norm_sub_realFracSobolev_two_s2_le`,
  `Papers.arxiv_2411_19383.tendsto_linearDoubleScaleSolution_of_lt_three_quarters`,
  `Papers.arxiv_2411_19383.existsUnique_tendsto_linearDoubleScale_of_lt_three_quarters`,
  `Papers.arxiv_2411_19383.integral_eq_zero_of_tendsto_norm_mul`,
  `Papers.arxiv_2411_19383.tendsto_linearDoubleScaleSolution_of_ge_three_quarters`,
  `Papers.arxiv_2411_19383.existsUnique_tendsto_linearDoubleScale_of_ge_three_quarters`.

## Source correspondence

* `main.tex` (`arXiv:2411.19383v1`):
  * Lemma 4.1 (`\label{oc1}`, eqs. `(4.2)–(4.9)`, lines `1169–1299`):
    `integrable_of_memLp_two_of_integrable_norm_mul`, `bochnerFourier_ofReal_zero`,
    `norm_bochnerFourier_ofReal_sub_zero_le`, `linearDoubleScale_existsUnique_of_lt_three_quarters`,
    `exists_linearDoubleScaleSolution_iff_integral_eq_zero`,
    `linearDoubleScale_existsUnique_iff_integral_eq_zero`.
  * Lemma 4.2 (`\label{oc2}`, eqs. `(4.10)–(4.15)`, lines `1341–1522`):
    `norm_sub_realFracSobolev_two_s2_le`, `tendsto_linearDoubleScaleSolution_of_lt_three_quarters`,
    `existsUnique_tendsto_linearDoubleScale_of_lt_three_quarters`,
    `integral_eq_zero_of_tendsto_norm_mul`,
    `tendsto_linearDoubleScaleSolution_of_ge_three_quarters`,
    `existsUnique_tendsto_linearDoubleScale_of_ge_three_quarters`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_19383

open Filter MeasureTheory Metric Set TauCeti TauCeti.RealFracSobolev
open PaperLib PaperLib.RealFracSobolev
open scoped ENNReal FourierTransform InnerProductSpace Real Topology

section FirstMomentFourier

private lemma ae_ne_zero_r3 : ∀ᵐ p : EuclideanSpace ℝ (Fin 3) ∂volume, p ≠ 0 :=
  compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin 3)))

private lemma integrableOn_ball_of_memLp_two
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg₂ : MemLp g 2 volume) :
    IntegrableOn g (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) volume := by
  let _ : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
    ⟨by simp [measure_ball_lt_top]⟩
  exact MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) (hg₂.restrict _)

private lemma integrable_norm_sq_lp_complex
    (G : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦ ‖G p‖ ^ 2) volume := by
  have h := MemLp.integrable_norm_rpow (Lp.memLp G) two_ne_zero ENNReal.ofNat_ne_top
  simpa [ENNReal.toReal_ofNat] using h

private lemma memLp_ofReal_two
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf₂ : MemLp f 2 volume) :
    MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) 2 volume := by
  refine (Lp.memLp (Complex.ofRealCLM.compLp (hf₂.toLp f))).ae_eq ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (hf₂.toLp f), hf₂.coeFn_toLp] with x h1 h2
  simp [h1, h2]

/-- If `f ∈ L²(ℝ³)` and `x ↦ ‖x‖ * |f x|` is integrable on `ℝ³`, then `f` is integrable on `ℝ³`
(by splitting into the unit ball, where `L² ⊆ L¹`, and its complement, where `1 ≤ ‖x‖`). -/
theorem integrable_of_memLp_two_of_integrable_norm_mul
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf₂ : MemLp f 2 volume)
    (hxf : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ * |f x|) volume) :
    Integrable f volume := by
  have hball_meas : MeasurableSet (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isOpen_ball.measurableSet
  have hcompl : IntegrableOn f (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ volume := by
    refine hxf.integrableOn.mono' hf₂.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem hball_meas.compl] with x hx
    rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
    rw [Real.norm_eq_abs]
    calc |f x| = 1 * |f x| := (one_mul _).symm
      _ ≤ ‖x‖ * |f x| := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hunion := IntegrableOn.union (integrableOn_ball_of_memLp_two hf₂) hcompl
  rwa [union_compl_self, integrableOn_univ] at hunion

/-- At the origin `p = 0`, the unitary Bochner–Fourier transform of a real `L¹(ℝ³)` function equals
`(2π)^{-3/2} ∫_{ℝ³} f(x) dx`. -/
theorem bochnerFourier_ofReal_zero
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Integrable f volume) :
    MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) 0 =
      (((2 * Real.pi) ^ (-(3 : ℝ) / 2) * ∫ x : EuclideanSpace ℝ (Fin 3), f x : ℝ) : ℂ) := by
  rw [MeasureTheory.bochnerFourier_def, finrank_euclideanSpace_fin, Nat.cast_ofNat]
  have hint : ∫ x : EuclideanSpace ℝ (Fin 3),
      Complex.exp (-(⟪x, (0 : EuclideanSpace ℝ (Fin 3))⟫_ℝ : ℂ) * Complex.I) • (f x : ℂ) =
      ((∫ x : EuclideanSpace ℝ (Fin 3), f x : ℝ) : ℂ) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦
        Complex.exp (-(⟪x, (0 : EuclideanSpace ℝ (Fin 3))⟫_ℝ : ℂ) * Complex.I) • (f x : ℂ)) =
        fun x ↦ Complex.ofRealCLM (f x) := by
      ext x
      simp [Complex.ofRealCLM_apply]
    rw [heq, Complex.ofRealCLM.integral_comp_comm hf, Complex.ofRealCLM_apply]
  rw [hint, Complex.real_smul, Complex.ofReal_mul]

private lemma norm_exp_ofReal_mul_I_sub_one_le (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := by
  let g : ℝ → ℂ := fun s ↦ Complex.exp ((s : ℂ) * ((t : ℂ) * Complex.I))
  let g' : ℝ → ℂ := fun s ↦ ((t : ℂ) * Complex.I) * Complex.exp ((s : ℂ) * ((t : ℂ) * Complex.I))
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' s) (Icc 0 1) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * ((t : ℂ) * Complex.I))
        ((t : ℂ) * Complex.I) s := by
      simpa [Complex.ofRealCLM_apply] using
        (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const ((t : ℂ) * Complex.I)
    exact (h1.cexp.congr_deriv (by simp [g', mul_comm])).hasDerivWithinAt
  have hbound : ∀ s ∈ Icc (0 : ℝ) 1, ‖g' s‖ ≤ |t| := fun s _ ↦ by
    dsimp only [g']
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      show (s : ℂ) * ((t : ℂ) * Complex.I) = (((s * t : ℝ) : ℂ) * Complex.I) by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [g] using hmv

private lemma integrable_exp_inner_mul_ofReal
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Integrable f volume)
    (p : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) • (f x : ℂ)) volume := by
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) • (f x : ℂ)) volume := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦
        Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I)) := by fun_prop
    exact hcont.aestronglyMeasurable.smul
      (Complex.ofRealCLM.integrable_comp hf).aestronglyMeasurable
  refine hf.norm.mono' hmeas (.of_forall fun x ↦ ?_)
  rw [norm_smul, show -(⟪x, p⟫_ℝ : ℂ) * Complex.I = (((-⟪x, p⟫_ℝ : ℝ) : ℂ) * Complex.I) by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- First-moment Lipschitz bound at `0` for the Bochner–Fourier transform of a real function
`f ∈ L¹(ℝ³)` with `‖x‖ * |f x| ∈ L¹(ℝ³)`:
`‖f̂(p) - f̂(0)‖ ≤ (2π)^{-3/2} (∫_{ℝ³} ‖x‖ |f(x)| dx) ‖p‖`. -/
theorem norm_bochnerFourier_ofReal_sub_zero_le
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Integrable f volume)
    (hxf : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ * |f x|) volume)
    (p : EuclideanSpace ℝ (Fin 3)) :
    ‖MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) p -
      MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) 0‖ ≤
      (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (∫ x : EuclideanSpace ℝ (Fin 3), ‖x‖ * |f x|) * ‖p‖ := by
  rw [MeasureTheory.bochnerFourier_def, MeasureTheory.bochnerFourier_def,
    finrank_euclideanSpace_fin, Nat.cast_ofNat, ← smul_sub, norm_smul]
  have hc_nn : 0 ≤ (2 * Real.pi) ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  rw [Real.norm_of_nonneg hc_nn, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc_nn
  have hint_p := integrable_exp_inner_mul_ofReal hf p
  have hint_0 := integrable_exp_inner_mul_ofReal hf 0
  rw [← integral_sub hint_p hint_0]
  have hpoint : ∀ x : EuclideanSpace ℝ (Fin 3),
      ‖Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) • (f x : ℂ) -
        Complex.exp (-(⟪x, (0 : EuclideanSpace ℝ (Fin 3))⟫_ℝ : ℂ) * Complex.I) • (f x : ℂ)‖ ≤
        (‖x‖ * |f x|) * ‖p‖ := by
    intro x
    have hrew : Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) • (f x : ℂ) -
        Complex.exp (-(⟪x, (0 : EuclideanSpace ℝ (Fin 3))⟫_ℝ : ℂ) * Complex.I) • (f x : ℂ) =
        (Complex.exp (((-⟪x, p⟫_ℝ : ℝ) : ℂ) * Complex.I) - 1) * (f x : ℂ) := by
      simp only [inner_zero_right, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero,
        smul_eq_mul, Complex.ofReal_neg]
      ring
    rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hexp : ‖Complex.exp (((-⟪x, p⟫_ℝ : ℝ) : ℂ) * Complex.I) - 1‖ ≤ ‖x‖ * ‖p‖ :=
      (norm_exp_ofReal_mul_I_sub_one_le (-⟪x, p⟫_ℝ)).trans
        ((abs_neg _).le.trans (abs_real_inner_le_norm x p))
    calc ‖Complex.exp (((-⟪x, p⟫_ℝ : ℝ) : ℂ) * Complex.I) - 1‖ * |f x|
        ≤ (‖x‖ * ‖p‖) * |f x| := mul_le_mul_of_nonneg_right hexp (abs_nonneg _)
      _ = (‖x‖ * |f x|) * ‖p‖ := by ring
  calc ‖∫ x : EuclideanSpace ℝ (Fin 3),
          (Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) • (f x : ℂ) -
            Complex.exp (-(⟪x, (0 : EuclideanSpace ℝ (Fin 3))⟫_ℝ : ℂ) * Complex.I) • (f x : ℂ))‖
      ≤ ∫ x : EuclideanSpace ℝ (Fin 3),
          ‖Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) • (f x : ℂ) -
            Complex.exp (-(⟪x, (0 : EuclideanSpace ℝ (Fin 3))⟫_ℝ : ℂ) * Complex.I) • (f x : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x : EuclideanSpace ℝ (Fin 3), (‖x‖ * |f x|) * ‖p‖ :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (hxf.mul_const ‖p‖)
          (.of_forall hpoint)
    _ = (∫ x : EuclideanSpace ℝ (Fin 3), ‖x‖ * |f x|) * ‖p‖ := integral_mul_const _ _

end FirstMomentFourier

section Lemma41

private lemma bochnerPlancherel_ofReal_compLp_toLp_ae
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
        (Complex.ofRealCLM.compLp (hf₂.toLp f)) :
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) =ᵐ[volume]
      MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) := by
  have hf_ℂ : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hf
  have hf₂_ℂ : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) 2 volume :=
    memLp_ofReal_two hf₂
  have hcomp : Complex.ofRealCLM.compLp (hf₂.toLp f) =
      hf₂_ℂ.toLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) := by
    refine Lp.ext ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (hf₂.toLp f), hf₂.coeFn_toLp,
      hf₂_ℂ.coeFn_toLp] with x h1 h2 h3
    simp [h1, h2, h3]
  rw [hcomp]
  exact hf_ℂ.coeFn_bochnerPlancherelEquiv_toLp hf₂_ℂ

private lemma aestronglyMeasurable_bochnerFourier_ofReal
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Integrable f volume) :
    AEStronglyMeasurable
      (MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ))) volume := by
  have hf_ℂ : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hf
  have heq : MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) =
      fun p : EuclideanSpace ℝ (Fin 3) ↦
        ((2 * Real.pi) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / 2) : ℝ) •
          𝓕 (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) (((2 * Real.pi : ℝ)⁻¹) • p) :=
    funext (MeasureTheory.bochnerFourier_eq_smul_fourier _)
  rw [heq]
  exact ((hf_ℂ.continuous_fourier.comp
    (continuous_const_smul ((2 * Real.pi : ℝ)⁻¹))).const_smul
      ((2 * Real.pi) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / 2) : ℝ)
    ).aestronglyMeasurable

private lemma aestronglyMeasurable_doubleScaleMultiplier (s₁ s₂ : ℝ) :
    AEStronglyMeasurable (doubleScaleMultiplier s₁ s₂) volume := by
  rw [funext (doubleScaleMultiplier_def s₁ s₂)]
  fun_prop

private lemma doubleScaleMultiplier_le_rpow_neg {s₁ s₂ : ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ 0) :
    doubleScaleMultiplier s₁ s₂ p ≤ ‖p‖ ^ (-2 * s₁) := by
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have h1 : 0 < ‖p‖ ^ (2 * s₁) := Real.rpow_pos_of_pos hp_pos _
  have h2 : 0 ≤ ‖p‖ ^ (2 * s₂) := Real.rpow_nonneg hp_pos.le _
  rw [doubleScaleMultiplier_apply, show -2 * s₁ = -(2 * s₁) by ring, Real.rpow_neg hp_pos.le]
  exact inv_anti₀ h1 (le_add_of_nonneg_right h2)

private lemma doubleScaleMultiplier_le_half_of_notMem_ball
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    doubleScaleMultiplier s₁ s₂ p ≤ 1 / 2 := by
  rw [Metric.mem_ball, dist_zero_right, not_lt] at hp
  have h1 : 1 ≤ ‖p‖ ^ (2 * s₁) := Real.one_le_rpow hp (by linarith)
  have h2 : 1 ≤ ‖p‖ ^ (2 * s₂) := Real.one_le_rpow hp (by linarith)
  rw [doubleScaleMultiplier_apply, one_div]
  exact inv_anti₀ zero_lt_two (by linarith)

private lemma norm_bochnerFourier_ofReal_le
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) p‖ ≤
      (2 * Real.pi) ^ (-(3 : ℝ) / 2) * ∫ x : EuclideanSpace ℝ (Fin 3), |f x| := by
  rw [MeasureTheory.bochnerFourier_def, finrank_euclideanSpace_fin, Nat.cast_ofNat, norm_smul]
  have hc_nn : 0 ≤ (2 * Real.pi) ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  rw [Real.norm_of_nonneg hc_nn]
  refine mul_le_mul_of_nonneg_left ?_ hc_nn
  calc ‖∫ x : EuclideanSpace ℝ (Fin 3),
          Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) • (f x : ℂ)‖
      ≤ ∫ x : EuclideanSpace ℝ (Fin 3),
          ‖Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) • (f x : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x : EuclideanSpace ℝ (Fin 3), |f x| := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [norm_smul,
          show -(⟪x, p⟫_ℝ : ℂ) * Complex.I = (((-⟪x, p⟫_ℝ : ℝ) : ℂ) * Complex.I) by
            push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma memLp_doubleScaleMultiplier_smul_compl_ball
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (doubleScaleMultiplier s₁ s₂ p : ℝ) •
        MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) p)
      2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ) := by
  have hf_ℂ : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hf
  have hf₂_ℂ : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) 2 volume :=
    memLp_ofReal_two hf₂
  have hF_lp : MemLp (MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)))
      2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ) :=
    (hf_ℂ.memLp_bochnerFourier_two hf₂_ℂ).restrict _
  have hmeas : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (doubleScaleMultiplier s₁ s₂ p : ℝ) •
        MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) p)
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ) :=
    ((aestronglyMeasurable_doubleScaleMultiplier s₁ s₂).smul
      (aestronglyMeasurable_bochnerFourier_ofReal hf)).restrict
  refine hF_lp.of_le_mul (c := 1) hmeas ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet.compl] with p hp
  rw [norm_smul, Real.norm_of_nonneg (doubleScaleMultiplier_nonneg s₁ s₂ p), one_mul]
  have hm_le : doubleScaleMultiplier s₁ s₂ p ≤ 1 :=
    (doubleScaleMultiplier_le_half_of_notMem_ball hs₁ hs₂ hp).trans (by norm_num)
  exact mul_le_of_le_one_left (norm_nonneg _) hm_le

private lemma memLp_of_memLp_ball_and_compl {H : Type*} [NormedAddCommGroup H]
    {g : EuclideanSpace ℝ (Fin 3) → H}
    (h1 : MemLp g 2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)))
    (h2 : MemLp g 2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ)) :
    MemLp g 2 volume := by
  have hball_meas : MeasurableSet (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isOpen_ball.measurableSet
  have h1' : MemLp ((ball (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator g) 2 volume :=
    (memLp_indicator_iff_restrict hball_meas.nullMeasurableSet).mpr h1
  have h2' : MemLp ((ball (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ.indicator g) 2 volume :=
    (memLp_indicator_iff_restrict hball_meas.compl.nullMeasurableSet).mpr h2
  rw [← Set.indicator_self_add_compl (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) g]
  exact h1'.add h2'

/-- **Lemma 4.1(a)**: when `0 < s₁ < 3 / 4` and `s₁ < s₂ < 1`, for every `f ∈ L¹(ℝ³) ∩ L²(ℝ³)` the
linear double-scale Poisson equation `[(-Δ)^{s₁} + (-Δ)^{s₂}] u = f` admits a unique solution
`u ∈ H^{2 s₂}(ℝ³)`. -/
theorem linearDoubleScale_existsUnique_of_lt_three_quarters
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁_lt : s₁ < 3 / 4) (hle : s₁ < s₂) (hs₂ : s₂ < 1)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ∃! u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂),
      IsLinearDoubleScaleSolution s₁ s₂ f u := by
  have hs₂_pos : 0 < s₂ := hs₁.trans hle
  have hs₂_lt : s₂ < 1 := hs₂
  suffices hex : ∃ u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂),
      IsLinearDoubleScaleSolution s₁ s₂ f u from
    existsUnique_of_exists_of_unique hex fun _ _ h₁ h₂ ↦ h₁.unique h₂
  rw [exists_linearDoubleScaleSolution_iff_memLp_multiplier hs₁.le hs₂_pos hle.le hf₂]
  have hae : (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (doubleScaleMultiplier s₁ s₂ p : ℝ) •
        (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
          (Complex.ofRealCLM.compLp (hf₂.toLp f)) :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p) =ᵐ[volume]
      fun p : EuclideanSpace ℝ (Fin 3) ↦
        (doubleScaleMultiplier s₁ s₂ p : ℝ) •
          MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) p :=
    (bochnerPlancherel_ofReal_compLp_toLp_ae hf hf₂).mono fun p hp ↦ by dsimp only; rw [hp]
  refine (memLp_congr_ae hae).mpr ?_
  refine memLp_of_memLp_ball_and_compl ?_
    (memLp_doubleScaleMultiplier_smul_compl_ball hs₁.le hs₂_pos.le hf hf₂)
  set C₁ : ℝ := (2 * Real.pi) ^ (-(3 : ℝ) / 2) * ∫ x : EuclideanSpace ℝ (Fin 3), |f x|
  have hdom_sq : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (C₁ * ‖p‖ ^ (-2 * s₁)) ^ 2) (ball 0 1) volume := by
    have heq : (fun p : EuclideanSpace ℝ (Fin 3) ↦ (C₁ * ‖p‖ ^ (-2 * s₁)) ^ 2) =
        fun p : EuclideanSpace ℝ (Fin 3) ↦ C₁ ^ 2 * ‖p‖ ^ (-4 * s₁) := by
      ext p
      rw [mul_pow, ← Real.rpow_natCast (‖p‖ ^ _), ← Real.rpow_mul (norm_nonneg p)]
      congr 2; norm_num; ring
    rw [heq]
    exact (integrableOn_norm_rpow_ball_r3 (by linarith : -3 < -4 * s₁) 1).const_mul (C₁ ^ 2)
  have hdom_meas : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 3) ↦ C₁ * ‖p‖ ^ (-2 * s₁))
      (volume.restrict (ball 0 1)) :=
    (continuous_const.aestronglyMeasurable.mul
      (continuous_norm.measurable.pow_const _).aestronglyMeasurable).restrict
  have hdom_lp : MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦ C₁ * ‖p‖ ^ (-2 * s₁))
      2 (volume.restrict (ball 0 1)) :=
    (memLp_two_iff_integrable_sq hdom_meas).mpr hdom_sq
  have hmeas : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (doubleScaleMultiplier s₁ s₂ p : ℝ) •
        MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) p)
      (volume.restrict (ball 0 1)) :=
    ((aestronglyMeasurable_doubleScaleMultiplier s₁ s₂).smul
      (aestronglyMeasurable_bochnerFourier_ofReal hf)).restrict
  refine hdom_lp.of_le_mul (c := 1) hmeas ?_
  filter_upwards [ae_restrict_of_ae ae_ne_zero_r3] with p hp
  rw [norm_smul, Real.norm_of_nonneg (doubleScaleMultiplier_nonneg s₁ s₂ p), one_mul]
  calc doubleScaleMultiplier s₁ s₂ p *
          ‖MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) p‖
      ≤ ‖p‖ ^ (-2 * s₁) * C₁ :=
        mul_le_mul (doubleScaleMultiplier_le_rpow_neg hp) (norm_bochnerFourier_ofReal_le f p)
          (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg p) _)
    _ = C₁ * ‖p‖ ^ (-2 * s₁) := mul_comm _ _
    _ ≤ ‖C₁ * ‖p‖ ^ (-2 * s₁)‖ := le_abs_self _

private lemma memLp_doubleScaleMultiplier_sub_zero_ball
    {s₁ s₂ : ℝ} (hs₁_lt_one : s₁ < 1)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Integrable f volume)
    (hxf : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ * |f x|) volume) :
    MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (doubleScaleMultiplier s₁ s₂ p : ℝ) •
        (MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) p -
          MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) 0))
      2 (volume.restrict (ball 0 1)) := by
  set C₂ : ℝ := (2 * Real.pi) ^ (-(3 : ℝ) / 2) * ∫ x : EuclideanSpace ℝ (Fin 3), ‖x‖ * |f x|
  have hdom_sq : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (C₂ * ‖p‖ ^ (1 - 2 * s₁)) ^ 2) (ball 0 1) volume := by
    have heq : (fun p : EuclideanSpace ℝ (Fin 3) ↦ (C₂ * ‖p‖ ^ (1 - 2 * s₁)) ^ 2) =
        fun p : EuclideanSpace ℝ (Fin 3) ↦ C₂ ^ 2 * ‖p‖ ^ (2 - 4 * s₁) := by
      ext p
      rw [mul_pow, ← Real.rpow_natCast (‖p‖ ^ _), ← Real.rpow_mul (norm_nonneg p)]
      congr 2; norm_num; ring
    rw [heq]
    exact (integrableOn_norm_rpow_ball_r3 (by linarith : -3 < 2 - 4 * s₁) 1).const_mul (C₂ ^ 2)
  have hdom_meas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 3) ↦ C₂ * ‖p‖ ^ (1 - 2 * s₁))
      (volume.restrict (ball 0 1)) :=
    (continuous_const.aestronglyMeasurable.mul
      (continuous_norm.measurable.pow_const _).aestronglyMeasurable).restrict
  have hdom_lp : MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦ C₂ * ‖p‖ ^ (1 - 2 * s₁))
      2 (volume.restrict (ball 0 1)) :=
    (memLp_two_iff_integrable_sq hdom_meas).mpr hdom_sq
  have hmeas : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (doubleScaleMultiplier s₁ s₂ p : ℝ) •
        (MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) p -
          MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) 0))
      (volume.restrict (ball 0 1)) :=
    ((aestronglyMeasurable_doubleScaleMultiplier s₁ s₂).smul
      ((aestronglyMeasurable_bochnerFourier_ofReal hf).sub aestronglyMeasurable_const)).restrict
  refine hdom_lp.of_le_mul (c := 1) hmeas ?_
  filter_upwards [ae_restrict_of_ae ae_ne_zero_r3] with p hp
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  rw [norm_smul, Real.norm_of_nonneg (doubleScaleMultiplier_nonneg s₁ s₂ p), one_mul]
  calc doubleScaleMultiplier s₁ s₂ p *
          ‖MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) p -
            MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) 0‖
      ≤ ‖p‖ ^ (-2 * s₁) * (C₂ * ‖p‖) :=
        mul_le_mul (doubleScaleMultiplier_le_rpow_neg hp)
          (norm_bochnerFourier_ofReal_sub_zero_le hf hxf p)
          (norm_nonneg _) (Real.rpow_nonneg hp_pos.le _)
    _ = C₂ * (‖p‖ ^ (-2 * s₁) * ‖p‖ ^ (1 : ℝ)) := by simp only [Real.rpow_one]; ring
    _ = C₂ * ‖p‖ ^ (1 - 2 * s₁) := by
        rw [← Real.rpow_add hp_pos, show -2 * s₁ + 1 = 1 - 2 * s₁ by ring]
    _ ≤ ‖C₂ * ‖p‖ ^ (1 - 2 * s₁)‖ :=
        le_abs_self (C₂ * ‖p‖ ^ (1 - 2 * s₁))

/-- **Lemma 4.1(b) (existence equivalence)**: when `3 / 4 ≤ s₁ < s₂ < 1`, `f ∈ L²(ℝ³)`, and
`x ↦ ‖x‖ * |f x|` is integrable on `ℝ³`, a solution `u ∈ H^{2 s₂}(ℝ³)` to
`[(-Δ)^{s₁} + (-Δ)^{s₂}] u = f` exists if and only if `∫_{ℝ³} f(x) dx = 0`. -/
theorem exists_linearDoubleScaleSolution_iff_integral_eq_zero
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁_ge : 3 / 4 ≤ s₁) (hle : s₁ < s₂) (hs₂ : s₂ < 1)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf₂ : MemLp f 2 volume)
    (hxf : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ * |f x|) volume) :
    (∃ u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂),
        IsLinearDoubleScaleSolution s₁ s₂ f u) ↔
      ∫ x : EuclideanSpace ℝ (Fin 3), f x = 0 := by
  have hs₂_pos : 0 < s₂ := hs₁.trans hle
  have hf : Integrable f volume := integrable_of_memLp_two_of_integrable_norm_mul hf₂ hxf
  rw [exists_linearDoubleScaleSolution_iff_memLp_multiplier hs₁.le hs₂_pos hle.le hf₂]
  have hae : (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (doubleScaleMultiplier s₁ s₂ p : ℝ) •
        (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
          (Complex.ofRealCLM.compLp (hf₂.toLp f)) :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p) =ᵐ[volume]
      fun p : EuclideanSpace ℝ (Fin 3) ↦
        (doubleScaleMultiplier s₁ s₂ p : ℝ) •
          MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) p :=
    (bochnerPlancherel_ofReal_compLp_toLp_ae hf hf₂).mono fun p hp ↦ by dsimp only; rw [hp]
  have hcongr : MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (doubleScaleMultiplier s₁ s₂ p : ℝ) •
        (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
          (Complex.ofRealCLM.compLp (hf₂.toLp f)) :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p) 2 volume ↔
      MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
        (doubleScaleMultiplier s₁ s₂ p : ℝ) •
          MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) p)
        2 volume :=
    memLp_congr_ae hae
  rw [hcongr]
  have hdiff_ball := memLp_doubleScaleMultiplier_sub_zero_ball (s₂ := s₂) (hle.trans hs₂) hf hxf
  constructor
  · intro hm_all
    by_contra hint_ne
    have hf0_ne :
        MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) 0 ≠ 0 := by
      rw [bochnerFourier_ofReal_zero hf, Complex.ofReal_ne_zero]
      have hpow_ne : (2 * Real.pi) ^ (-(3 : ℝ) / 2) ≠ 0 :=
        (Real.rpow_ne_zero (by positivity) (by norm_num)).mpr (by positivity)
      exact mul_ne_zero hpow_ne hint_ne
    set c₀ : ℝ :=
      ‖MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) 0‖
    have hc₀_pos : 0 < c₀ := norm_pos_iff.mpr hf0_ne
    have h0_mem : MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
        (doubleScaleMultiplier s₁ s₂ p : ℝ) •
          MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) 0)
        2 (volume.restrict (ball 0 1)) := by
      have heq : (fun p : EuclideanSpace ℝ (Fin 3) ↦
          (doubleScaleMultiplier s₁ s₂ p : ℝ) •
            MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) 0) =
          (fun p : EuclideanSpace ℝ (Fin 3) ↦
            (doubleScaleMultiplier s₁ s₂ p : ℝ) •
              MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) p) -
          (fun p : EuclideanSpace ℝ (Fin 3) ↦
            (doubleScaleMultiplier s₁ s₂ p : ℝ) •
              (MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) p -
                MeasureTheory.bochnerFourier
                  (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) 0)) := by
        ext p; simp [smul_sub]
      rw [heq]
      exact (hm_all.restrict _).sub hdiff_ball
    have hsq_int : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 3) ↦
        ‖(doubleScaleMultiplier s₁ s₂ p : ℝ) •
          MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) 0‖ ^ 2)
        (ball 0 1) volume := by
      have h := MemLp.integrable_norm_rpow h0_mem two_ne_zero ENNReal.ofNat_ne_top
      simpa [IntegrableOn, ENNReal.toReal_ofNat] using h
    have hrpow_int : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 3) ↦ ‖p‖ ^ (-4 * s₁))
        (ball 0 1) volume := by
      have hscale : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 3) ↦
          (c₀ / 2) ^ 2 * ‖p‖ ^ (-4 * s₁)) (ball 0 1) volume := by
        refine hsq_int.mono'
          (continuous_const.aestronglyMeasurable.mul
            (continuous_norm.measurable.pow_const _).aestronglyMeasurable).restrict ?_
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,
          ae_restrict_of_ae ae_ne_zero_r3] with p hp_ball hp_ne
        rw [Metric.mem_ball, dist_zero_right] at hp_ball
        have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp_ne
        have hs_le : ‖p‖ ^ (2 * s₂) ≤ ‖p‖ ^ (2 * s₁) :=
          Real.rpow_le_rpow_of_exponent_ge hp_pos hp_ball.le (by linarith)
        have hsym_le : ‖p‖ ^ (2 * s₁) + ‖p‖ ^ (2 * s₂) ≤ 2 * ‖p‖ ^ (2 * s₁) := by linarith
        have hmul_ge : (1 / 2) * ‖p‖ ^ (-2 * s₁) ≤ doubleScaleMultiplier s₁ s₂ p := by
          rw [doubleScaleMultiplier_apply, show -2 * s₁ = -(2 * s₁) by ring,
            Real.rpow_neg hp_pos.le,
            show (1 / 2 : ℝ) * (‖p‖ ^ (2 * s₁))⁻¹ = (2 * ‖p‖ ^ (2 * s₁))⁻¹ by ring]
          exact inv_anti₀ (doubleScaleSymbol_apply s₁ s₂ p ▸ doubleScaleSymbol_pos hp_ne) hsym_le
        have hnorm_ge : (c₀ / 2) * ‖p‖ ^ (-2 * s₁) ≤
            ‖(doubleScaleMultiplier s₁ s₂ p : ℝ) •
              MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) 0‖ := by
          rw [norm_smul, Real.norm_of_nonneg (doubleScaleMultiplier_nonneg s₁ s₂ p)]
          calc (c₀ / 2) * ‖p‖ ^ (-2 * s₁)
              = ((1 / 2) * ‖p‖ ^ (-2 * s₁)) * c₀ := by ring
            _ ≤ doubleScaleMultiplier s₁ s₂ p * c₀ :=
                mul_le_mul_of_nonneg_right hmul_ge hc₀_pos.le
        have hnn : 0 ≤ (c₀ / 2) ^ 2 * ‖p‖ ^ (-4 * s₁) :=
          mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hp_pos.le _)
        rw [Real.norm_of_nonneg hnn]
        calc (c₀ / 2) ^ 2 * ‖p‖ ^ (-4 * s₁)
            = ((c₀ / 2) * ‖p‖ ^ (-2 * s₁)) ^ 2 := by
              rw [mul_pow, ← Real.rpow_natCast (‖p‖ ^ _), ← Real.rpow_mul hp_pos.le]
              congr 2; norm_num; ring
          _ ≤ ‖(doubleScaleMultiplier s₁ s₂ p : ℝ) •
                MeasureTheory.bochnerFourier
                  (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) 0‖ ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg (by positivity) (Real.rpow_nonneg hp_pos.le _))
                hnorm_ge 2
      have hc_ne : (c₀ / 2) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
      refine (hscale.const_mul (((c₀ / 2) ^ 2)⁻¹)).congr (.of_forall fun p ↦ ?_)
      dsimp only
      field_simp [hc_ne]
    have hlt := (integrableOn_norm_rpow_ball_r3_iff zero_lt_one).mp hrpow_int
    linarith
  · intro hint_zero
    have hf0_zero :
        MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) 0 = 0 := by
      rw [bochnerFourier_ofReal_zero hf, hint_zero, mul_zero, Complex.ofReal_zero]
    refine memLp_of_memLp_ball_and_compl ?_
      (memLp_doubleScaleMultiplier_smul_compl_ball hs₁.le hs₂_pos.le hf hf₂)
    have heq : (fun p : EuclideanSpace ℝ (Fin 3) ↦
        (doubleScaleMultiplier s₁ s₂ p : ℝ) •
          MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) p) =
        fun p : EuclideanSpace ℝ (Fin 3) ↦
          (doubleScaleMultiplier s₁ s₂ p : ℝ) •
            (MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) p -
              MeasureTheory.bochnerFourier (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) 0) := by
      ext p
      rw [hf0_zero, sub_zero]
    rw [heq]
    exact hdiff_ball

/-- **Lemma 4.1(b) (existence and uniqueness)**: when `3 / 4 ≤ s₁ < s₂ < 1`, `f ∈ L²(ℝ³)`, and
`x ↦ ‖x‖ * |f x|` is integrable on `ℝ³`, `[(-Δ)^{s₁} + (-Δ)^{s₂}] u = f` admits a unique solution
`u ∈ H^{2 s₂}(ℝ³)` if and only if `∫_{ℝ³} f(x) dx = 0`. -/
theorem linearDoubleScale_existsUnique_iff_integral_eq_zero
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁_ge : 3 / 4 ≤ s₁) (hle : s₁ < s₂) (hs₂ : s₂ < 1)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf₂ : MemLp f 2 volume)
    (hxf : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ * |f x|) volume) :
    (∃! u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂),
        IsLinearDoubleScaleSolution s₁ s₂ f u) ↔
      ∫ x : EuclideanSpace ℝ (Fin 3), f x = 0 := by
  rw [← exists_linearDoubleScaleSolution_iff_integral_eq_zero hs₁ hs₁_ge hle hs₂ hf₂ hxf]
  exact ⟨fun ⟨u, hu, _⟩ ↦ ⟨u, hu⟩,
    fun hex ↦ existsUnique_of_exists_of_unique hex fun _ _ h₁ h₂ ↦ h₁.unique h₂⟩

end Lemma41

section Lemma42

private lemma isLinearDoubleScaleSolution_sub
    {s₁ s₂ : ℝ} {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {u₁ u₂ : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂)}
    (hu₁ : IsLinearDoubleScaleSolution s₁ s₂ f₁ u₁)
    (hu₂ : IsLinearDoubleScaleSolution s₁ s₂ f₂ u₂) :
    IsLinearDoubleScaleSolution s₁ s₂ (f₁ - f₂) (u₁ - u₂) := by
  rcases (isLinearDoubleScaleSolution_def _ _ _ _).mp hu₁ with ⟨hs₁, hle, hf₁, h₁⟩
  rcases (isLinearDoubleScaleSolution_def _ _ _ _).mp hu₂ with ⟨_, _, hf₂, _⟩
  have h₂ := (isLinearDoubleScaleSolution_iff hs₁ hle hf₂).mp hu₂
  refine (isLinearDoubleScaleSolution_def _ _ _ _).mpr ⟨hs₁, hle, hf₁.sub hf₂, ?_⟩
  rw [map_sub, h₁, h₂, MemLp.toLp_sub hf₁ hf₂]

private lemma norm_ofReal_compLp_eq
    (g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    ‖Complex.ofRealCLM.compLp g‖ = ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp g] with x hx
  simp [hx]

private lemma lp_complex_norm_sq_eq_integral
    (G : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    ‖G‖ ^ 2 = ∫ p : EuclideanSpace ℝ (Fin 3), ‖G p‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, RCLike.re_to_complex]
  change Complex.reCLM (∫ p : EuclideanSpace ℝ (Fin 3), ⟪G p, G p⟫_ℂ) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner G G)]
  exact integral_congr_ae (.of_forall fun p ↦ by simp [Complex.reCLM_apply, ← Complex.ofReal_pow])

private lemma norm_toLp_sq_of_solution
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hle : s₁ ≤ s₂)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg₂ : MemLp g 2 volume)
    {w : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂)}
    (hw : IsLinearDoubleScaleSolution s₁ s₂ g w) :
    ‖w.toLp‖ ^ 2 =
      ∫ p : EuclideanSpace ℝ (Fin 3),
        (doubleScaleMultiplier s₁ s₂ p) ^ 2 *
          ‖(Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
            (Complex.ofRealCLM.compLp (hg₂.toLp g)) :
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p‖ ^ 2 := by
  let W := Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
    (Complex.ofRealCLM.compLp w.toLp)
  have hW_norm : ‖w.toLp‖ ^ 2 = ∫ p : EuclideanSpace ℝ (Fin 3), ‖W p‖ ^ 2 := by
    rw [← norm_ofReal_compLp_eq w.toLp, ← Lp.norm_bochnerPlancherelEquiv]
    exact lp_complex_norm_sq_eq_integral W
  rw [hW_norm]
  have hae := (isLinearDoubleScaleSolution_iff_bochnerPlancherel hs₁ hle hg₂).mp hw
  refine integral_congr_ae ?_
  filter_upwards [hae] with p hp
  rw [hp, norm_smul, Real.norm_of_nonneg (doubleScaleMultiplier_nonneg s₁ s₂ p), mul_pow]

private lemma norm_fracLapLp_le_of_solution
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 < s₂) (hle : s₁ ≤ s₂)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg₂ : MemLp g 2 volume)
    {w : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂)}
    (hw : IsLinearDoubleScaleSolution s₁ s₂ g w) :
    ‖fracLapLp (hs₁.trans hle) w‖ ≤ ‖hg₂.toLp g‖ := by
  let L := Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
    (Complex.ofRealCLM.compLp (fracLapLp (hs₁.trans hle) w))
  let G := Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
    (Complex.ofRealCLM.compLp (hg₂.toLp g))
  have hL_norm : ‖fracLapLp (hs₁.trans hle) w‖ = ‖L‖ := by
    rw [← norm_ofReal_compLp_eq, ← Lp.norm_bochnerPlancherelEquiv]
  have hG_norm : ‖hg₂.toLp g‖ = ‖G‖ := by
    rw [← norm_ofReal_compLp_eq, ← Lp.norm_bochnerPlancherelEquiv]
  rw [hL_norm, hG_norm]
  have hae_w := (isLinearDoubleScaleSolution_iff_bochnerPlancherel hs₁ hle hg₂).mp hw
  have hae_L := bochnerPlancherel_fracLapLp_ae (hs₁.trans hle) w
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [hae_L, hae_w] with p hLp hWp
  rw [hLp, hWp, smul_smul, norm_smul]
  have hnn : 0 ≤ ‖p‖ ^ (2 * s₂) * doubleScaleMultiplier s₁ s₂ p :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg p) _) (doubleScaleMultiplier_nonneg s₁ s₂ p)
  rw [Real.norm_of_nonneg hnn]
  exact mul_le_of_le_one_left (norm_nonneg _) (rpow_two_mul_doubleScaleMultiplier_le_one hs₂ p)

private lemma bochnerPlancherel_ofReal_compLp_sub
    (g₁ g₂ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
        (Complex.ofRealCLM.compLp (g₁ - g₂)) =
      Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
          (Complex.ofRealCLM.compLp g₁) -
        Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
          (Complex.ofRealCLM.compLp g₂) := by
  have h1 : Complex.ofRealCLM.compLp (g₁ - g₂) =
      Complex.ofRealCLM.compLp g₁ - Complex.ofRealCLM.compLp g₂ :=
    map_sub (Complex.ofRealCLM.compLpL 2 volume) g₁ g₂
  rw [h1, map_sub]

/-- Energy and Fourier-multiplier stability estimate for differences of solutions in
`H^{2 s₂}(ℝ³)`:
`‖u₁ - u₂‖_{H^{2 s₂}}² ≤ ∫_{ℝ³} (|p|^{2 s₁} + |p|^{2 s₂})⁻² ‖f̂₁(p) - f̂₂(p)‖² dp +
  ‖f₁ - f₂‖_{L²}²`. -/
theorem norm_sub_realFracSobolev_two_s2_le
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hle : s₁ ≤ s₂)
    {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℝ} (hf₁ : MemLp f₁ 2 volume) (hf₂ : MemLp f₂ 2 volume)
    {u₁ u₂ : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂)}
    (hu₁ : IsLinearDoubleScaleSolution s₁ s₂ f₁ u₁)
    (hu₂ : IsLinearDoubleScaleSolution s₁ s₂ f₂ u₂) :
    ‖u₁ - u₂‖ ^ 2 ≤
      (∫ p : EuclideanSpace ℝ (Fin 3),
        (doubleScaleMultiplier s₁ s₂ p) ^ 2 *
          ‖(Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
              (Complex.ofRealCLM.compLp (hf₁.toLp f₁)) :
                Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p -
            (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
              (Complex.ofRealCLM.compLp (hf₂.toLp f₂)) :
                Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p‖ ^ 2) +
        ‖hf₁.toLp f₁ - hf₂.toLp f₂‖ ^ 2 := by
  have hsub := isLinearDoubleScaleSolution_sub hu₁ hu₂
  rw [norm_sq_eq_add_norm_sq_fracLapLp (hs₁.le.trans hle) (u₁ - u₂), toLp_sub]
  have h1 : ‖u₁.toLp - u₂.toLp‖ ^ 2 =
      ∫ p : EuclideanSpace ℝ (Fin 3),
        (doubleScaleMultiplier s₁ s₂ p) ^ 2 *
          ‖(Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
              (Complex.ofRealCLM.compLp (hf₁.toLp f₁)) :
                Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p -
            (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
              (Complex.ofRealCLM.compLp (hf₂.toLp f₂)) :
                Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p‖ ^ 2 := by
    rw [← toLp_sub, norm_toLp_sq_of_solution hs₁.le hle (hf₁.sub hf₂) hsub]
    have hG_eq : Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
        (Complex.ofRealCLM.compLp ((hf₁.sub hf₂).toLp (f₁ - f₂))) =
        Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
          (Complex.ofRealCLM.compLp (hf₁.toLp f₁)) -
        Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
          (Complex.ofRealCLM.compLp (hf₂.toLp f₂)) := by
      rw [MemLp.toLp_sub hf₁ hf₂]
      exact bochnerPlancherel_ofReal_compLp_sub (hf₁.toLp f₁) (hf₂.toLp f₂)
    refine integral_congr_ae ?_
    filter_upwards [Lp.ext_iff.mp hG_eq,
      Lp.coeFn_sub
        (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
          (Complex.ofRealCLM.compLp (hf₁.toLp f₁)))
        (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
          (Complex.ofRealCLM.compLp (hf₂.toLp f₂)))] with p hp1 hp2
    rw [hp1, hp2, Pi.sub_apply]
  have h2 : ‖fracLapLp (hs₁.le.trans hle) (u₁ - u₂)‖ ^ 2 ≤ ‖hf₁.toLp f₁ - hf₂.toLp f₂‖ ^ 2 := by
    have hle_norm :=
      norm_fracLapLp_le_of_solution hs₁.le (hs₁.trans_le hle) hle (hf₁.sub hf₂) hsub
    rw [MemLp.toLp_sub hf₁ hf₂] at hle_norm
    exact pow_le_pow_left₀ (norm_nonneg _) hle_norm 2
  linarith

private lemma integral_multiplier_sq_norm_sub_bochnerPlancherel_compl_ball_le
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℝ} (hf₁ : MemLp f₁ 2 volume) (hf₂ : MemLp f₂ 2 volume) :
    (∫ p in (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ,
      (doubleScaleMultiplier s₁ s₂ p) ^ 2 *
        ‖(Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
            (Complex.ofRealCLM.compLp (hf₁.toLp f₁)) :
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p -
          (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
            (Complex.ofRealCLM.compLp (hf₂.toLp f₂)) :
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p‖ ^ 2) ≤
      (1 / 4) * ‖hf₁.toLp f₁ - hf₂.toLp f₂‖ ^ 2 := by
  let D := Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
    (Complex.ofRealCLM.compLp (hf₁.toLp f₁ - hf₂.toLp f₂))
  have hD_eq := bochnerPlancherel_ofReal_compLp_sub (hf₁.toLp f₁) (hf₂.toLp f₂)
  have hD_norm :
      ∫ p : EuclideanSpace ℝ (Fin 3), ‖D p‖ ^ 2 = ‖hf₁.toLp f₁ - hf₂.toLp f₂‖ ^ 2 := by
    rw [← lp_complex_norm_sq_eq_integral D, Lp.norm_bochnerPlancherelEquiv, norm_ofReal_compLp_eq]
  have hint_D : Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦ ‖D p‖ ^ 2) volume :=
    integrable_norm_sq_lp_complex D
  have hae_D : (fun p : EuclideanSpace ℝ (Fin 3) ↦
      ‖(Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
          (Complex.ofRealCLM.compLp (hf₁.toLp f₁)) :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p -
        (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
          (Complex.ofRealCLM.compLp (hf₂.toLp f₂)) :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p‖ ^ 2) =ᵐ[volume]
      fun p : EuclideanSpace ℝ (Fin 3) ↦ ‖D p‖ ^ 2 := by
    filter_upwards [Lp.ext_iff.mp hD_eq,
      Lp.coeFn_sub
        (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
          (Complex.ofRealCLM.compLp (hf₁.toLp f₁)))
        (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
          (Complex.ofRealCLM.compLp (hf₂.toLp f₂)))] with p hp1 hp2
    rw [hp1, hp2, Pi.sub_apply]
  have hcongr : (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (doubleScaleMultiplier s₁ s₂ p) ^ 2 *
        ‖(Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
            (Complex.ofRealCLM.compLp (hf₁.toLp f₁)) :
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p -
          (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
            (Complex.ofRealCLM.compLp (hf₂.toLp f₂)) :
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p‖ ^ 2) =ᵐ[volume]
      fun p ↦ (doubleScaleMultiplier s₁ s₂ p) ^ 2 * ‖D p‖ ^ 2 :=
    hae_D.mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp]
  rw [setIntegral_congr_ae isOpen_ball.measurableSet.compl (hcongr.mono fun p hp _ ↦ hp)]
  calc ∫ p in (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ,
          (doubleScaleMultiplier s₁ s₂ p) ^ 2 * ‖D p‖ ^ 2
      ≤ ∫ p in (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ, (1 / 4 : ℝ) * ‖D p‖ ^ 2 := by
        refine setIntegral_mono_ae_restrict ?_ (hint_D.const_mul (1 / 4)).integrableOn ?_
        · refine (hint_D.const_mul (1 / 4)).integrableOn.mono' ?_ ?_
          · exact (((aestronglyMeasurable_doubleScaleMultiplier s₁ s₂).pow 2).mul
              hint_D.aestronglyMeasurable).restrict
          · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet.compl] with p hp
            have hnn : 0 ≤ (doubleScaleMultiplier s₁ s₂ p) ^ 2 * ‖D p‖ ^ 2 :=
              mul_nonneg (sq_nonneg _) (sq_nonneg _)
            rw [Real.norm_of_nonneg hnn]
            have hm_sq : (doubleScaleMultiplier s₁ s₂ p) ^ 2 ≤ 1 / 4 := by
              calc (doubleScaleMultiplier s₁ s₂ p) ^ 2
                  ≤ (1 / 2 : ℝ) ^ 2 :=
                    pow_le_pow_left₀ (doubleScaleMultiplier_nonneg s₁ s₂ p)
                      (doubleScaleMultiplier_le_half_of_notMem_ball hs₁ hs₂ hp) 2
                _ = 1 / 4 := by norm_num
            exact mul_le_mul_of_nonneg_right hm_sq (sq_nonneg _)
        · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet.compl] with p hp
          have hm_sq : (doubleScaleMultiplier s₁ s₂ p) ^ 2 ≤ 1 / 4 := by
            calc (doubleScaleMultiplier s₁ s₂ p) ^ 2
                ≤ (1 / 2 : ℝ) ^ 2 :=
                  pow_le_pow_left₀ (doubleScaleMultiplier_nonneg s₁ s₂ p)
                    (doubleScaleMultiplier_le_half_of_notMem_ball hs₁ hs₂ hp) 2
              _ = 1 / 4 := by norm_num
          exact mul_le_mul_of_nonneg_right hm_sq (sq_nonneg _)
    _ = (1 / 4) * ∫ p in (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ, ‖D p‖ ^ 2 :=
        integral_const_mul _ _
    _ ≤ (1 / 4) * ∫ p : EuclideanSpace ℝ (Fin 3), ‖D p‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hint_D (.of_forall fun _ ↦ sq_nonneg _)) (by norm_num)
    _ = (1 / 4) * ‖hf₁.toLp f₁ - hf₂.toLp f₂‖ ^ 2 := by rw [hD_norm]

private lemma integrable_multiplier_sq_norm_sub_bochnerPlancherel
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hle : s₁ ≤ s₂)
    {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℝ} (hf₁ : MemLp f₁ 2 volume) (hf₂ : MemLp f₂ 2 volume)
    {u₁ u₂ : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂)}
    (hu₁ : IsLinearDoubleScaleSolution s₁ s₂ f₁ u₁)
    (hu₂ : IsLinearDoubleScaleSolution s₁ s₂ f₂ u₂) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (doubleScaleMultiplier s₁ s₂ p) ^ 2 *
        ‖(Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
            (Complex.ofRealCLM.compLp (hf₁.toLp f₁)) :
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p -
          (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
            (Complex.ofRealCLM.compLp (hf₂.toLp f₂)) :
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p‖ ^ 2) volume := by
  have hsub := isLinearDoubleScaleSolution_sub hu₁ hu₂
  have hae := (isLinearDoubleScaleSolution_iff_bochnerPlancherel hs₁ hle (hf₁.sub hf₂)).mp hsub
  have hG_eq : Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
      (Complex.ofRealCLM.compLp ((hf₁.sub hf₂).toLp (f₁ - f₂))) =
      Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
        (Complex.ofRealCLM.compLp (hf₁.toLp f₁)) -
      Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
        (Complex.ofRealCLM.compLp (hf₂.toLp f₂)) := by
    rw [MemLp.toLp_sub hf₁ hf₂]
    exact bochnerPlancherel_ofReal_compLp_sub (hf₁.toLp f₁) (hf₂.toLp f₂)
  have hint_W := integrable_norm_sq_lp_complex
    (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
      (Complex.ofRealCLM.compLp (u₁ - u₂).toLp))
  refine hint_W.congr ?_
  filter_upwards [hae, Lp.ext_iff.mp hG_eq,
    Lp.coeFn_sub
      (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
        (Complex.ofRealCLM.compLp (hf₁.toLp f₁)))
      (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
        (Complex.ofRealCLM.compLp (hf₂.toLp f₂)))] with p hp1 hp2 hp3
  rw [hp1, norm_smul, Real.norm_of_nonneg (doubleScaleMultiplier_nonneg s₁ s₂ p), mul_pow,
    hp2, hp3, Pi.sub_apply]

private lemma tendsto_of_norm_sub_sq_tendsto_zero {s₂ : ℝ}
    {u_n : ℕ → RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂)}
    {u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂)}
    (h : Tendsto (fun n ↦ ‖u_n n - u‖ ^ 2) atTop (𝓝 0)) :
    Tendsto u_n atTop (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt : Tendsto (fun n ↦ Real.sqrt (‖u_n n - u‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp h
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- **Lemma 4.2(a)**: for `0 < s₁ < 3 / 4` and `s₁ < s₂ < 1`, if `f_n → f` in `L¹(ℝ³) ∩ L²(ℝ³)`,
then the unique solutions `u_n, u ∈ H^{2 s₂}(ℝ³)` satisfy `u_n → u` in `H^{2 s₂}(ℝ³)`. -/
theorem tendsto_linearDoubleScaleSolution_of_lt_three_quarters
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁_lt : s₁ < 3 / 4) (hle : s₁ < s₂) (hs₂ : s₂ < 1)
    {f_n : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_n : ∀ n, Integrable (f_n n) volume) (hf₂n : ∀ n, MemLp (f_n n) 2 volume)
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hL2 : Tendsto (fun n ↦ (hf₂n n).toLp (f_n n)) atTop (𝓝 (hf₂.toLp f)))
    (hL1 : Tendsto (fun n ↦ ∫ x : EuclideanSpace ℝ (Fin 3), |f_n n x - f x|) atTop (𝓝 0))
    {u_n : ℕ → RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂)}
    {u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂)}
    (hu_n : ∀ n, IsLinearDoubleScaleSolution s₁ s₂ (f_n n) (u_n n))
    (hu : IsLinearDoubleScaleSolution s₁ s₂ f u) :
    Tendsto u_n atTop (𝓝 u) := by
  have hs₂_pos : 0 < s₂ := hs₁.trans hle
  have hs₂_lt : s₂ < 1 := hs₂
  have hball_meas : MeasurableSet (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isOpen_ball.measurableSet
  refine tendsto_of_norm_sub_sq_tendsto_zero ?_
  set c : ℝ := (2 * Real.pi) ^ (-(3 : ℝ) / 2)
  have hc_nn : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  set I_ball : ℝ := ∫ p in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, ‖p‖ ^ (-4 * s₁)
  have hint_rpow := integrableOn_norm_rpow_ball_r3 (by linarith : -3 < -4 * s₁) 1
  set rhs : ℕ → ℝ := fun n ↦
    (c * ∫ x : EuclideanSpace ℝ (Fin 3), |f_n n x - f x|) ^ 2 * I_ball +
      (5 / 4) * ‖(hf₂n n).toLp (f_n n) - hf₂.toLp f‖ ^ 2
  have hrhs_tendsto : Tendsto rhs atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ (c * ∫ x : EuclideanSpace ℝ (Fin 3), |f_n n x - f x|) ^ 2 * I_ball)
        atTop (𝓝 ((c * 0) ^ 2 * I_ball)) :=
      (((tendsto_const_nhds.mul hL1).pow 2).mul tendsto_const_nhds)
    have h2 : Tendsto (fun n ↦ (5 / 4 : ℝ) * ‖(hf₂n n).toLp (f_n n) - hf₂.toLp f‖ ^ 2)
        atTop (𝓝 ((5 / 4 : ℝ) * 0 ^ 2)) :=
      tendsto_const_nhds.mul ((tendsto_iff_norm_sub_tendsto_zero.mp hL2).pow 2)
    simpa [rhs] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_tendsto
    (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
  have hbound := norm_sub_realFracSobolev_two_s2_le hs₁ hle.le (hf₂n n) hf₂ (hu_n n) hu
  have hint_all := integrable_multiplier_sq_norm_sub_bochnerPlancherel
    hs₁.le hle.le (hf₂n n) hf₂ (hu_n n) hu
  rw [← integral_add_compl hball_meas hint_all] at hbound
  have hcompl := integral_multiplier_sq_norm_sub_bochnerPlancherel_compl_ball_le
    hs₁.le hs₂_pos.le (hf₂n n) hf₂
  have hball : (∫ p in ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (doubleScaleMultiplier s₁ s₂ p) ^ 2 *
        ‖(Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
            (Complex.ofRealCLM.compLp ((hf₂n n).toLp (f_n n))) :
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p -
          (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
            (Complex.ofRealCLM.compLp (hf₂.toLp f)) :
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p‖ ^ 2) ≤
      (c * ∫ x : EuclideanSpace ℝ (Fin 3), |f_n n x - f x|) ^ 2 * I_ball := by
    have hae_sub : (fun p : EuclideanSpace ℝ (Fin 3) ↦
        (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
            (Complex.ofRealCLM.compLp ((hf₂n n).toLp (f_n n))) :
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p -
          (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
            (Complex.ofRealCLM.compLp (hf₂.toLp f)) :
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p) =ᵐ[volume]
        MeasureTheory.bochnerFourier
          (fun x : EuclideanSpace ℝ (Fin 3) ↦ ((f_n n x - f x : ℝ) : ℂ)) := by
      filter_upwards [bochnerPlancherel_ofReal_compLp_toLp_ae (hf_n n) (hf₂n n),
        bochnerPlancherel_ofReal_compLp_toLp_ae hf hf₂] with p h1 h2
      rw [h1, h2, MeasureTheory.bochnerFourier_def, MeasureTheory.bochnerFourier_def,
        MeasureTheory.bochnerFourier_def, ← smul_sub,
        ← integral_sub (integrable_exp_inner_mul_ofReal (hf_n n) p)
          (integrable_exp_inner_mul_ofReal hf p)]
      congr 2
      ext x
      simp [smul_eq_mul, mul_sub]
    have hcongr : (fun p : EuclideanSpace ℝ (Fin 3) ↦
        (doubleScaleMultiplier s₁ s₂ p) ^ 2 *
          ‖(Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
              (Complex.ofRealCLM.compLp ((hf₂n n).toLp (f_n n))) :
                Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p -
            (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
              (Complex.ofRealCLM.compLp (hf₂.toLp f)) :
                Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p‖ ^ 2) =ᵐ[volume]
        fun p ↦ (doubleScaleMultiplier s₁ s₂ p) ^ 2 *
          ‖MeasureTheory.bochnerFourier
            (fun x : EuclideanSpace ℝ (Fin 3) ↦ ((f_n n x - f x : ℝ) : ℂ)) p‖ ^ 2 :=
      hae_sub.mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp]
    rw [setIntegral_congr_ae hball_meas (hcongr.mono fun p hp _ ↦ hp)]
    set M : ℝ := c * ∫ x : EuclideanSpace ℝ (Fin 3), |f_n n x - f x|
    have hM_nn : 0 ≤ M := mul_nonneg hc_nn (integral_nonneg fun _ ↦ abs_nonneg _)
    calc ∫ p in ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
            (doubleScaleMultiplier s₁ s₂ p) ^ 2 *
              ‖MeasureTheory.bochnerFourier
                (fun x : EuclideanSpace ℝ (Fin 3) ↦ ((f_n n x - f x : ℝ) : ℂ)) p‖ ^ 2
        ≤ ∫ p in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, M ^ 2 * ‖p‖ ^ (-4 * s₁) := by
          refine setIntegral_mono_ae_restrict
            (hint_all.congr hcongr).integrableOn (hint_rpow.const_mul (M ^ 2)) ?_
          filter_upwards [ae_restrict_of_ae ae_ne_zero_r3] with p hp
          have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
          have hm_sq : (doubleScaleMultiplier s₁ s₂ p) ^ 2 ≤ ‖p‖ ^ (-4 * s₁) := by
            calc (doubleScaleMultiplier s₁ s₂ p) ^ 2
                ≤ (‖p‖ ^ (-2 * s₁)) ^ 2 :=
                  pow_le_pow_left₀ (doubleScaleMultiplier_nonneg s₁ s₂ p)
                    (doubleScaleMultiplier_le_rpow_neg hp) 2
              _ = ‖p‖ ^ (-4 * s₁) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; congr 1; norm_num; ring
          have hf_sq : ‖MeasureTheory.bochnerFourier
              (fun x : EuclideanSpace ℝ (Fin 3) ↦ ((f_n n x - f x : ℝ) : ℂ)) p‖ ^ 2 ≤ M ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _)
              (norm_bochnerFourier_ofReal_le (fun x ↦ f_n n x - f x) p) 2
          calc (doubleScaleMultiplier s₁ s₂ p) ^ 2 *
                  ‖MeasureTheory.bochnerFourier
                    (fun x : EuclideanSpace ℝ (Fin 3) ↦ ((f_n n x - f x : ℝ) : ℂ)) p‖ ^ 2
              ≤ ‖p‖ ^ (-4 * s₁) * M ^ 2 :=
                mul_le_mul hm_sq hf_sq (sq_nonneg _) (Real.rpow_nonneg hp_pos.le _)
            _ = M ^ 2 * ‖p‖ ^ (-4 * s₁) := mul_comm _ _
      _ = M ^ 2 * I_ball := integral_const_mul _ _
  dsimp only [rhs]
  linarith

/-- Bundled existence, uniqueness, and convergence statement for **Lemma 4.2(a)**: when
`0 < s₁ < 3 / 4`, `s₁ < s₂ < 1`, and `f_n → f` in `L¹(ℝ³) ∩ L²(ℝ³)`, unique solutions
`u_n, u ∈ H^{2 s₂}(ℝ³)` exist and satisfy `u_n → u` in `H^{2 s₂}(ℝ³)`. -/
theorem existsUnique_tendsto_linearDoubleScale_of_lt_three_quarters
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁_lt : s₁ < 3 / 4) (hle : s₁ < s₂) (hs₂ : s₂ < 1)
    {f_n : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_n : ∀ n, Integrable (f_n n) volume) (hf₂n : ∀ n, MemLp (f_n n) 2 volume)
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hL2 : Tendsto (fun n ↦ (hf₂n n).toLp (f_n n)) atTop (𝓝 (hf₂.toLp f)))
    (hL1 : Tendsto (fun n ↦ ∫ x : EuclideanSpace ℝ (Fin 3), |f_n n x - f x|) atTop (𝓝 0)) :
    (∃! u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂),
        IsLinearDoubleScaleSolution s₁ s₂ f u) ∧
      (∀ n, ∃! uₙ : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂),
        IsLinearDoubleScaleSolution s₁ s₂ (f_n n) uₙ) ∧
      ∀ {u_n : ℕ → RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂)}
        {u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂)},
        (∀ n, IsLinearDoubleScaleSolution s₁ s₂ (f_n n) (u_n n)) →
        IsLinearDoubleScaleSolution s₁ s₂ f u →
        Tendsto u_n atTop (𝓝 u) :=
  ⟨linearDoubleScale_existsUnique_of_lt_three_quarters hs₁ hs₁_lt hle hs₂ hf hf₂,
   fun n ↦ linearDoubleScale_existsUnique_of_lt_three_quarters
     hs₁ hs₁_lt hle hs₂ (hf_n n) (hf₂n n),
   fun hu_n hu ↦ tendsto_linearDoubleScaleSolution_of_lt_three_quarters
     hs₁ hs₁_lt hle hs₂ hf_n hf₂n hf hf₂ hL2 hL1 hu_n hu⟩

private lemma setIntegral_abs_ball_sq_le
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg₂ : MemLp g 2 volume) :
    (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, |g x|) ^ 2 ≤
      (4 * Real.pi / 3) * ‖hg₂.toLp g‖ ^ 2 := by
  let s := ball (0 : EuclideanSpace ℝ (Fin 3)) 1
  have hs : MeasurableSet s := isOpen_ball.measurableSet
  have hg1 : IntegrableOn (fun x ↦ |g x|) s volume :=
    (integrableOn_ball_of_memLp_two hg₂).norm
  have hg2 : IntegrableOn (fun x ↦ |g x| ^ 2) s volume := by
    simpa [sq_abs] using (MemLp.integrable_sq hg₂).integrableOn
  have hg12 : IntegrableOn (fun x ↦ |g x| ^ 2 - 2 *
      ((∫ x in s, |g x|) / (volume : Measure (EuclideanSpace ℝ (Fin 3))).real s) * |g x|)
      s volume :=
    hg2.sub (hg1.const_mul _)
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real s = 4 * Real.pi / 3 :=
    volume_real_unitBall_r3
  have hvol_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 3))).real s := by
    rw [hvol]; positivity
  set m : ℝ := (∫ x in s, |g x|) / (volume : Measure (EuclideanSpace ℝ (Fin 3))).real s
  have hsq_nn : 0 ≤ ∫ x in s, (|g x| - m) ^ 2 :=
    setIntegral_nonneg hs fun _ _ ↦ sq_nonneg _
  have hexp : (fun x : EuclideanSpace ℝ (Fin 3) ↦ (|g x| - m) ^ 2) =
      fun x ↦ (|g x| ^ 2 - 2 * m * |g x|) + m ^ 2 := by
    ext x; ring
  rw [hexp] at hsq_nn
  have hint_const : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦ m ^ 2) s volume :=
    integrableOn_const measure_ball_lt_top.ne
  rw [integral_add hg12 hint_const, integral_sub hg2 (hg1.const_mul (2 * m)),
    integral_const_mul, setIntegral_const, smul_eq_mul] at hsq_nn
  have hm_mul : m * (volume : Measure (EuclideanSpace ℝ (Fin 3))).real s = ∫ x in s, |g x| :=
    div_mul_cancel₀ _ hvol_pos.ne'
  have hcs : (∫ x in s, |g x|) ^ 2 ≤
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).real s * ∫ x in s, |g x| ^ 2 := by
    have hsub_eq : ((∫ x in s, |g x| ^ 2) - 2 * m * ∫ x in s, |g x|) +
        (volume : Measure (EuclideanSpace ℝ (Fin 3))).real s * m ^ 2 =
        (∫ x in s, |g x| ^ 2) - m ^ 2 * (volume : Measure (EuclideanSpace ℝ (Fin 3))).real s := by
      rw [← hm_mul]; ring
    rw [hsub_eq] at hsq_nn
    have h1 :
        m ^ 2 * (volume : Measure (EuclideanSpace ℝ (Fin 3))).real s ≤ ∫ x in s, |g x| ^ 2 := by
      linarith
    calc (∫ x in s, |g x|) ^ 2
        = (m * (volume : Measure (EuclideanSpace ℝ (Fin 3))).real s) ^ 2 := by rw [hm_mul]
      _ = (volume : Measure (EuclideanSpace ℝ (Fin 3))).real s *
            (m ^ 2 * (volume : Measure (EuclideanSpace ℝ (Fin 3))).real s) := by ring
      _ ≤ (volume : Measure (EuclideanSpace ℝ (Fin 3))).real s * ∫ x in s, |g x| ^ 2 :=
          mul_le_mul_of_nonneg_left h1 hvol_pos.le
  have hnorm_sq : ‖hg₂.toLp g‖ ^ 2 = ∫ x : EuclideanSpace ℝ (Fin 3), |g x| ^ 2 := by
    have hre : ‖hg₂.toLp g‖ ^ 2 = ⟪hg₂.toLp g, hg₂.toLp g⟫_ℝ :=
      (real_inner_self_eq_norm_sq (hg₂.toLp g)).symm
    rw [hre, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg₂.coeFn_toLp] with x hx
    simp [hx, sq_abs]
  rw [hvol] at hcs
  rw [hnorm_sq]
  exact hcs.trans (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral (by simpa [sq_abs] using MemLp.integrable_sq hg₂)
      (.of_forall fun _ ↦ sq_nonneg _)) (by positivity))

private lemma tendsto_integral_abs_sub_of_tendsto_L2_and_norm_mul
    {f_n : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf₂n : ∀ n, MemLp (f_n n) 2 volume) (hf₂ : MemLp f 2 volume)
    (hL2 : Tendsto (fun n ↦ (hf₂n n).toLp (f_n n)) atTop (𝓝 (hf₂.toLp f)))
    (hxf_n : ∀ n, Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ * |f_n n x|) volume)
    (hxf : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ * |f x|) volume)
    (hxL1 : Tendsto (fun n ↦ ∫ x : EuclideanSpace ℝ (Fin 3), ‖x‖ * |f_n n x - f x|)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x : EuclideanSpace ℝ (Fin 3), |f_n n x - f x|) atTop (𝓝 0) := by
  have hball_meas : MeasurableSet (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isOpen_ball.measurableSet
  have hf_n : ∀ n, Integrable (f_n n) volume := fun n ↦
    integrable_of_memLp_two_of_integrable_norm_mul (hf₂n n) (hxf_n n)
  have hf : Integrable f volume := integrable_of_memLp_two_of_integrable_norm_mul hf₂ hxf
  set rhs : ℕ → ℝ := fun n ↦
    Real.sqrt ((4 * Real.pi / 3) * ‖(hf₂n n).toLp (f_n n) - hf₂.toLp f‖ ^ 2) +
      ∫ x : EuclideanSpace ℝ (Fin 3), ‖x‖ * |f_n n x - f x|
  have hrhs_tendsto : Tendsto rhs atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦
        Real.sqrt ((4 * Real.pi / 3) * ‖(hf₂n n).toLp (f_n n) - hf₂.toLp f‖ ^ 2))
        atTop (𝓝 (Real.sqrt ((4 * Real.pi / 3) * 0 ^ 2))) :=
      (Real.continuous_sqrt.tendsto _).comp
        (tendsto_const_nhds.mul ((tendsto_iff_norm_sub_tendsto_zero.mp hL2).pow 2))
    simpa [rhs] using h1.add hxL1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_tendsto
    (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
  have hint_abs : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ |f_n n x - f x|) volume :=
    ((hf_n n).sub hf).norm
  rw [← integral_add_compl hball_meas hint_abs]
  have hball : (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, |f_n n x - f x|) ≤
      Real.sqrt ((4 * Real.pi / 3) * ‖(hf₂n n).toLp (f_n n) - hf₂.toLp f‖ ^ 2) := by
    have hcs := setIntegral_abs_ball_sq_le ((hf₂n n).sub hf₂)
    rw [MemLp.toLp_sub (hf₂n n) hf₂] at hcs
    calc (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, |f_n n x - f x|)
        = Real.sqrt ((∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, |f_n n x - f x|) ^ 2) :=
          (Real.sqrt_sq (setIntegral_nonneg hball_meas fun _ _ ↦ abs_nonneg _)).symm
      _ ≤ Real.sqrt ((4 * Real.pi / 3) * ‖(hf₂n n).toLp (f_n n) - hf₂.toLp f‖ ^ 2) :=
          Real.sqrt_le_sqrt hcs
  have hcompl : (∫ x in (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ, |f_n n x - f x|) ≤
      ∫ x : EuclideanSpace ℝ (Fin 3), ‖x‖ * |f_n n x - f x| := by
    have hx_sub : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ * |f_n n x - f x|) volume := by
      refine ((hxf_n n).add hxf).mono' ?_ (.of_forall fun x ↦ ?_)
      · exact continuous_norm.aestronglyMeasurable.mul
          ((hf₂n n).sub hf₂).aestronglyMeasurable.norm
      · rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg x) (abs_nonneg _))]
        calc ‖x‖ * |f_n n x - f x| ≤ ‖x‖ * (|f_n n x| + |f x|) :=
              mul_le_mul_of_nonneg_left (abs_sub _ _) (norm_nonneg x)
          _ = ‖x‖ * |f_n n x| + ‖x‖ * |f x| := by ring
    calc (∫ x in (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ, |f_n n x - f x|)
        ≤ ∫ x in (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ, ‖x‖ * |f_n n x - f x| := by
          refine setIntegral_mono_ae_restrict hint_abs.integrableOn hx_sub.integrableOn ?_
          filter_upwards [ae_restrict_mem hball_meas.compl] with x hx
          rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
          calc |f_n n x - f x| = 1 * |f_n n x - f x| := (one_mul _).symm
            _ ≤ ‖x‖ * |f_n n x - f x| := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      _ ≤ ∫ x : EuclideanSpace ℝ (Fin 3), ‖x‖ * |f_n n x - f x| :=
          setIntegral_le_integral hx_sub (.of_forall fun x ↦
            mul_nonneg (norm_nonneg x) (abs_nonneg _))
  dsimp only [rhs]
  linarith

/-- Preservation of the orthogonality condition `(f, 1)_{L²(ℝ³)} = ∫ f(x) dx = 0` under `L²` and
first-moment `L¹` convergence (eq. `(4.12)` in `arXiv:2411.19383v1`). -/
theorem integral_eq_zero_of_tendsto_norm_mul
    {f_n : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf₂n : ∀ n, MemLp (f_n n) 2 volume) (hf₂ : MemLp f 2 volume)
    (hL2 : Tendsto (fun n ↦ (hf₂n n).toLp (f_n n)) atTop (𝓝 (hf₂.toLp f)))
    (hxf_n : ∀ n, Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ * |f_n n x|) volume)
    (hxf : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ * |f x|) volume)
    (hxL1 : Tendsto (fun n ↦ ∫ x : EuclideanSpace ℝ (Fin 3), ‖x‖ * |f_n n x - f x|)
      atTop (𝓝 0))
    (horth : ∀ n, ∫ x : EuclideanSpace ℝ (Fin 3), f_n n x = 0) :
    ∫ x : EuclideanSpace ℝ (Fin 3), f x = 0 := by
  have hf_n : ∀ n, Integrable (f_n n) volume := fun n ↦
    integrable_of_memLp_two_of_integrable_norm_mul (hf₂n n) (hxf_n n)
  have hf : Integrable f volume := integrable_of_memLp_two_of_integrable_norm_mul hf₂ hxf
  have hL1 := tendsto_integral_abs_sub_of_tendsto_L2_and_norm_mul hf₂n hf₂ hL2 hxf_n hxf hxL1
  have habs_le : ∀ n, |∫ x : EuclideanSpace ℝ (Fin 3), f x| ≤
      ∫ x : EuclideanSpace ℝ (Fin 3), |f_n n x - f x| := fun n ↦ by
    have heq : ∫ x : EuclideanSpace ℝ (Fin 3), f x =
        ∫ x : EuclideanSpace ℝ (Fin 3), (f x - f_n n x) := by
      rw [integral_sub hf (hf_n n), horth n, sub_zero]
    rw [heq]
    calc |∫ x : EuclideanSpace ℝ (Fin 3), (f x - f_n n x)|
        ≤ ∫ x : EuclideanSpace ℝ (Fin 3), |f x - f_n n x| :=
          abs_integral_le_integral_abs
      _ = ∫ x : EuclideanSpace ℝ (Fin 3), |f_n n x - f x| := by
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          exact abs_sub_comm _ _
  have hle_zero : |∫ x : EuclideanSpace ℝ (Fin 3), f x| ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hL1 habs_le
  exact abs_eq_zero.mp (le_antisymm hle_zero (abs_nonneg _))

/-- **Lemma 4.2(b)**: for `3 / 4 ≤ s₁ < s₂ < 1`, if `f_n → f` in `L²(ℝ³)`, `‖x‖ |f_n x - f x| → 0`
in `L¹(ℝ³)`, and `∫ f_n(x) dx = 0` for all `n`, then `∫ f(x) dx = 0` and the unique solutions
`u_n, u ∈ H^{2 s₂}(ℝ³)` satisfy `u_n → u` in `H^{2 s₂}(ℝ³)`. -/
theorem tendsto_linearDoubleScaleSolution_of_ge_three_quarters
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁_ge : 3 / 4 ≤ s₁) (hle : s₁ < s₂) (hs₂ : s₂ < 1)
    {f_n : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf₂n : ∀ n, MemLp (f_n n) 2 volume) (hf₂ : MemLp f 2 volume)
    (hL2 : Tendsto (fun n ↦ (hf₂n n).toLp (f_n n)) atTop (𝓝 (hf₂.toLp f)))
    (hxf_n : ∀ n, Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ * |f_n n x|) volume)
    (hxf : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ * |f x|) volume)
    (hxL1 : Tendsto (fun n ↦ ∫ x : EuclideanSpace ℝ (Fin 3), ‖x‖ * |f_n n x - f x|)
      atTop (𝓝 0))
    (horth : ∀ n, ∫ x : EuclideanSpace ℝ (Fin 3), f_n n x = 0)
    {u_n : ℕ → RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂)}
    {u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂)}
    (hu_n : ∀ n, IsLinearDoubleScaleSolution s₁ s₂ (f_n n) (u_n n))
    (hu : IsLinearDoubleScaleSolution s₁ s₂ f u) :
    Tendsto u_n atTop (𝓝 u) := by
  have hs₂_pos : 0 < s₂ := hs₁.trans hle
  have h1_le : 3 / 4 ≤ s₁ := hs₁_ge
  have hball_meas : MeasurableSet (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isOpen_ball.measurableSet
  have hf_n : ∀ n, Integrable (f_n n) volume := fun n ↦
    integrable_of_memLp_two_of_integrable_norm_mul (hf₂n n) (hxf_n n)
  have hf : Integrable f volume := integrable_of_memLp_two_of_integrable_norm_mul hf₂ hxf
  have horth_f : ∫ x : EuclideanSpace ℝ (Fin 3), f x = 0 :=
    integral_eq_zero_of_tendsto_norm_mul hf₂n hf₂ hL2 hxf_n hxf hxL1 horth
  refine tendsto_of_norm_sub_sq_tendsto_zero ?_
  set c : ℝ := (2 * Real.pi) ^ (-(3 : ℝ) / 2)
  have hc_nn : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  set I_ball : ℝ := ∫ p in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, ‖p‖ ^ (2 - 4 * s₁)
  have hint_rpow := integrableOn_norm_rpow_ball_r3 (by linarith : -3 < 2 - 4 * s₁) 1
  set rhs : ℕ → ℝ := fun n ↦
    (c * ∫ x : EuclideanSpace ℝ (Fin 3), ‖x‖ * |f_n n x - f x|) ^ 2 * I_ball +
      (5 / 4) * ‖(hf₂n n).toLp (f_n n) - hf₂.toLp f‖ ^ 2
  have hrhs_tendsto : Tendsto rhs atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦
        (c * ∫ x : EuclideanSpace ℝ (Fin 3), ‖x‖ * |f_n n x - f x|) ^ 2 * I_ball)
        atTop (𝓝 ((c * 0) ^ 2 * I_ball)) :=
      (((tendsto_const_nhds.mul hxL1).pow 2).mul tendsto_const_nhds)
    have h2 : Tendsto (fun n ↦ (5 / 4 : ℝ) * ‖(hf₂n n).toLp (f_n n) - hf₂.toLp f‖ ^ 2)
        atTop (𝓝 ((5 / 4 : ℝ) * 0 ^ 2)) :=
      tendsto_const_nhds.mul ((tendsto_iff_norm_sub_tendsto_zero.mp hL2).pow 2)
    simpa [rhs] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_tendsto
    (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
  have hbound := norm_sub_realFracSobolev_two_s2_le hs₁ hle.le (hf₂n n) hf₂ (hu_n n) hu
  have hint_all := integrable_multiplier_sq_norm_sub_bochnerPlancherel
    hs₁.le hle.le (hf₂n n) hf₂ (hu_n n) hu
  rw [← integral_add_compl hball_meas hint_all] at hbound
  have hcompl := integral_multiplier_sq_norm_sub_bochnerPlancherel_compl_ball_le
    hs₁.le hs₂_pos.le (hf₂n n) hf₂
  have hdiff_int : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ f_n n x - f x) volume :=
    (hf_n n).sub hf
  have hx_sub : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ * |f_n n x - f x|) volume := by
    refine ((hxf_n n).add hxf).mono' ?_ (.of_forall fun x ↦ ?_)
    · exact continuous_norm.aestronglyMeasurable.mul
        ((hf₂n n).sub hf₂).aestronglyMeasurable.norm
    · rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg x) (abs_nonneg _))]
      calc ‖x‖ * |f_n n x - f x| ≤ ‖x‖ * (|f_n n x| + |f x|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _) (norm_nonneg x)
        _ = ‖x‖ * |f_n n x| + ‖x‖ * |f x| := by ring
  have hsub_zero : MeasureTheory.bochnerFourier
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ ((f_n n x - f x : ℝ) : ℂ)) 0 = 0 := by
    rw [bochnerFourier_ofReal_zero hdiff_int,
      integral_sub (hf_n n) hf, horth n, horth_f, sub_self, mul_zero, Complex.ofReal_zero]
  have hball : (∫ p in ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (doubleScaleMultiplier s₁ s₂ p) ^ 2 *
        ‖(Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
            (Complex.ofRealCLM.compLp ((hf₂n n).toLp (f_n n))) :
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p -
          (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
            (Complex.ofRealCLM.compLp (hf₂.toLp f)) :
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p‖ ^ 2) ≤
      (c * ∫ x : EuclideanSpace ℝ (Fin 3), ‖x‖ * |f_n n x - f x|) ^ 2 * I_ball := by
    have hae_sub : (fun p : EuclideanSpace ℝ (Fin 3) ↦
        (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
            (Complex.ofRealCLM.compLp ((hf₂n n).toLp (f_n n))) :
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p -
          (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
            (Complex.ofRealCLM.compLp (hf₂.toLp f)) :
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p) =ᵐ[volume]
        MeasureTheory.bochnerFourier
          (fun x : EuclideanSpace ℝ (Fin 3) ↦ ((f_n n x - f x : ℝ) : ℂ)) := by
      filter_upwards [bochnerPlancherel_ofReal_compLp_toLp_ae (hf_n n) (hf₂n n),
        bochnerPlancherel_ofReal_compLp_toLp_ae hf hf₂] with p h1 h2
      rw [h1, h2, MeasureTheory.bochnerFourier_def, MeasureTheory.bochnerFourier_def,
        MeasureTheory.bochnerFourier_def, ← smul_sub,
        ← integral_sub (integrable_exp_inner_mul_ofReal (hf_n n) p)
          (integrable_exp_inner_mul_ofReal hf p)]
      congr 2
      ext x
      simp [smul_eq_mul, mul_sub]
    have hcongr : (fun p : EuclideanSpace ℝ (Fin 3) ↦
        (doubleScaleMultiplier s₁ s₂ p) ^ 2 *
          ‖(Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
              (Complex.ofRealCLM.compLp ((hf₂n n).toLp (f_n n))) :
                Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p -
            (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
              (Complex.ofRealCLM.compLp (hf₂.toLp f)) :
                Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p‖ ^ 2) =ᵐ[volume]
        fun p ↦ (doubleScaleMultiplier s₁ s₂ p) ^ 2 *
          ‖MeasureTheory.bochnerFourier
            (fun x : EuclideanSpace ℝ (Fin 3) ↦ ((f_n n x - f x : ℝ) : ℂ)) p‖ ^ 2 :=
      hae_sub.mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp]
    rw [setIntegral_congr_ae hball_meas (hcongr.mono fun p hp _ ↦ hp)]
    set M : ℝ := c * ∫ x : EuclideanSpace ℝ (Fin 3), ‖x‖ * |f_n n x - f x|
    have hM_nn : 0 ≤ M := mul_nonneg hc_nn
      (integral_nonneg fun x ↦ mul_nonneg (norm_nonneg x) (abs_nonneg _))
    calc ∫ p in ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
            (doubleScaleMultiplier s₁ s₂ p) ^ 2 *
              ‖MeasureTheory.bochnerFourier
                (fun x : EuclideanSpace ℝ (Fin 3) ↦ ((f_n n x - f x : ℝ) : ℂ)) p‖ ^ 2
        ≤ ∫ p in ball (0 : EuclideanSpace ℝ (Fin 3)) 1, M ^ 2 * ‖p‖ ^ (2 - 4 * s₁) := by
          refine setIntegral_mono_ae_restrict
            (hint_all.congr hcongr).integrableOn (hint_rpow.const_mul (M ^ 2)) ?_
          filter_upwards [ae_restrict_of_ae ae_ne_zero_r3] with p hp
          have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
          have hlip : ‖MeasureTheory.bochnerFourier
              (fun x : EuclideanSpace ℝ (Fin 3) ↦ ((f_n n x - f x : ℝ) : ℂ)) p‖ ≤ M * ‖p‖ := by
            have h0 := norm_bochnerFourier_ofReal_sub_zero_le hdiff_int hx_sub p
            rw [hsub_zero, sub_zero] at h0
            exact h0
          calc (doubleScaleMultiplier s₁ s₂ p) ^ 2 *
                  ‖MeasureTheory.bochnerFourier
                    (fun x : EuclideanSpace ℝ (Fin 3) ↦ ((f_n n x - f x : ℝ) : ℂ)) p‖ ^ 2
              ≤ (‖p‖ ^ (-2 * s₁)) ^ 2 * (M * ‖p‖) ^ 2 :=
                mul_le_mul
                  (pow_le_pow_left₀ (doubleScaleMultiplier_nonneg s₁ s₂ p)
                    (doubleScaleMultiplier_le_rpow_neg hp) 2)
                  (pow_le_pow_left₀ (norm_nonneg _) hlip 2)
                  (sq_nonneg _) (sq_nonneg _)
            _ = M ^ 2 * (‖p‖ ^ (-2 * s₁) * ‖p‖ ^ (1 : ℝ)) ^ 2 := by
                simp only [Real.rpow_one, mul_pow]; ring
            _ = M ^ 2 * ‖p‖ ^ (2 - 4 * s₁) := by
                rw [← Real.rpow_add hp_pos, ← Real.rpow_natCast (‖p‖ ^ _),
                  ← Real.rpow_mul hp_pos.le]
                congr 2; norm_num; ring
      _ = M ^ 2 * I_ball := integral_const_mul _ _
  dsimp only [rhs]
  linarith

/-- Bundled orthogonality, existence, uniqueness, and convergence statement for **Lemma 4.2(b)**:
when `3 / 4 ≤ s₁ < s₂ < 1`, `f_n → f` in `L²(ℝ³)`, `‖x‖ |f_n x - f x| → 0` in `L¹(ℝ³)`, and
`∫ f_n(x) dx = 0`, we obtain `∫ f(x) dx = 0`, unique solutions `u_n, u ∈ H^{2 s₂}(ℝ³)`, and
`u_n → u` in `H^{2 s₂}(ℝ³)`. -/
theorem existsUnique_tendsto_linearDoubleScale_of_ge_three_quarters
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁_ge : 3 / 4 ≤ s₁) (hle : s₁ < s₂) (hs₂ : s₂ < 1)
    {f_n : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf₂n : ∀ n, MemLp (f_n n) 2 volume) (hf₂ : MemLp f 2 volume)
    (hL2 : Tendsto (fun n ↦ (hf₂n n).toLp (f_n n)) atTop (𝓝 (hf₂.toLp f)))
    (hxf_n : ∀ n, Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ * |f_n n x|) volume)
    (hxf : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ * |f x|) volume)
    (hxL1 : Tendsto (fun n ↦ ∫ x : EuclideanSpace ℝ (Fin 3), ‖x‖ * |f_n n x - f x|)
      atTop (𝓝 0))
    (horth : ∀ n, ∫ x : EuclideanSpace ℝ (Fin 3), f_n n x = 0) :
    (∫ x : EuclideanSpace ℝ (Fin 3), f x = 0) ∧
      (∃! u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂),
        IsLinearDoubleScaleSolution s₁ s₂ f u) ∧
      (∀ n, ∃! uₙ : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂),
        IsLinearDoubleScaleSolution s₁ s₂ (f_n n) uₙ) ∧
      ∀ {u_n : ℕ → RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂)}
        {u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂)},
        (∀ n, IsLinearDoubleScaleSolution s₁ s₂ (f_n n) (u_n n)) →
        IsLinearDoubleScaleSolution s₁ s₂ f u →
        Tendsto u_n atTop (𝓝 u) := by
  have horth_f : ∫ x : EuclideanSpace ℝ (Fin 3), f x = 0 :=
    integral_eq_zero_of_tendsto_norm_mul hf₂n hf₂ hL2 hxf_n hxf hxL1 horth
  exact ⟨horth_f,
    (linearDoubleScale_existsUnique_iff_integral_eq_zero hs₁ hs₁_ge hle hs₂ hf₂ hxf).mpr horth_f,
    fun n ↦ (linearDoubleScale_existsUnique_iff_integral_eq_zero
      hs₁ hs₁_ge hle hs₂ (hf₂n n) (hxf_n n)).mpr (horth n),
    fun hu_n hu ↦ tendsto_linearDoubleScaleSolution_of_ge_three_quarters
      hs₁ hs₁_ge hle hs₂ hf₂n hf₂ hL2 hxf_n hxf hxL1 horth hu_n hu⟩

end Lemma42

end Papers.arxiv_2411_19383
