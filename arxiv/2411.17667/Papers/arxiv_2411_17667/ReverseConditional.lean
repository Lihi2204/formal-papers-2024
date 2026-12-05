module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis McDonald, Andrew R. Barron, "Rapid
   Bayesian Computation and Estimation for Neural Networks via Log-Concave Coupling",
   arXiv:2411.17667, https://arxiv.org/abs/2411.17667, DOI: https://doi.org/10.4171/MSL/59.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17667.NormalizerSecondDerivBounds

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Constrained Reverse Conditional Log-Concavity (Theorem 3)

Formalizes **Theorem 3 (`\label{rev_coup_thm_2}`, Section 4.2 eqs. 477--491 & Appendix Section 7.2
lines 1013--1074)** of `arXiv:2411.17667` (`McDonald_Barron_Log_Concave_arxiv_august_2026.tex`):

- `Papers.«arxiv-2411.17667».revH1`, `revH2`, `revH`, `revHStar`, `rhoDelta`:
  Hessian perturbation coefficients `H₁(δ), H₂(δ), H(δ), H*(δ)` and coupling threshold `ρ_δ`
  (`eqs. 482--486, 1065, 1071`).
- `Papers.«arxiv-2411.17667».isLogConcaveDensity_constrainedReverseDensity_of_revHStar`,
  `Papers.«arxiv-2411.17667».isLogConcaveDensity_constrainedReverseDensity_of_rhoDelta`, and
  `Papers.«arxiv-2411.17667».isLogConcaveDensity_constrainedReverseDensity`:
  **Theorem 3 (`\label{rev_coup_thm_2}`, eq. 477 & line 1073)** establishing log-concavity of
  `p*(w | ξ)` on `(S^d_1)^K` for every `ξ ∈ B`.

## Source correspondence

- Section 4.2 & Appendix Section 7.2, Theorem 3 (`\label{rev_coup_thm_2}`, eqs. 482--491 &
  lines 1013--1074).

## Formalization notes

None for Theorem 3.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ContDiff ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2411_17667

/-! ### 3. Theorem 3 (`\label{rev_coup_thm_2}`, eq. 477 & lines 1013--1074) -/

/-- First Hessian perturbation coefficient `H₁(δ) = (δ / (1 - δ)) * (2 log(2 / δ) + 1)`
(`eq. 482`). -/
def revH1 (δ : ℝ) : ℝ :=
  (δ / (1 - δ)) * (2 * Real.log (2 / δ) + 1)

/-- Second Hessian perturbation coefficient `H₂(δ) = (δ^2 / (1 - δ)^2) * (2 log(1 / δ) + 3)`
(`eq. 484`). -/
def revH2 (δ : ℝ) : ℝ :=
  (δ ^ 2 / (1 - δ) ^ 2) * (2 * Real.log (1 / δ) + 3)

/-- Combined Hessian perturbation coefficient `H(δ) = H₁(δ) + H₂(δ)` (`eq. 486`). -/
def revH (δ : ℝ) : ℝ :=
  revH1 δ + revH2 δ

/-- Refined quantile Hessian perturbation coefficient `H*(δ)` (`eq. 1071`). -/
def revHStar (δ : ℝ) : ℝ :=
  (1 / (1 - δ)) * (2 * stdGaussianUpperQuantile (δ / 2) *
      gaussianPDFReal 0 1 (stdGaussianUpperQuantile (δ / 2)) +
    (1 / (1 - δ)) * gaussianPDFReal 0 1 (stdGaussianUpperQuantile δ) ^ 2)

/-- Refined inverse-variance threshold `ρ_δ = ρ_0 / (1 - H(δ))` (`eq. 1065`). -/
def rhoDelta (a₂ β C_N V δ : ℝ) (K : ℕ) : ℝ :=
  rhoBase a₂ β C_N V K / (1 - revH δ)

theorem revH1_def (δ : ℝ) :
    revH1 δ = (δ / (1 - δ)) * (2 * Real.log (2 / δ) + 1) := rfl

theorem revH2_def (δ : ℝ) :
    revH2 δ = (δ ^ 2 / (1 - δ) ^ 2) * (2 * Real.log (1 / δ) + 3) := rfl

theorem revH_def (δ : ℝ) : revH δ = revH1 δ + revH2 δ := rfl

theorem revHStar_def (δ : ℝ) :
    revHStar δ =
      (1 / (1 - δ)) * (2 * stdGaussianUpperQuantile (δ / 2) *
          gaussianPDFReal 0 1 (stdGaussianUpperQuantile (δ / 2)) +
        (1 / (1 - δ)) * gaussianPDFReal 0 1 (stdGaussianUpperQuantile δ) ^ 2) := rfl

theorem rhoDelta_def (a₂ β C_N V δ : ℝ) (K : ℕ) :
    rhoDelta a₂ β C_N V δ K = rhoBase a₂ β C_N V K / (1 - revH δ) := rfl

theorem revH1_nonneg {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : 0 ≤ revH1 δ := by
  have hlog : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  have h1d : 0 < 1 - δ := sub_pos.mpr hδ1
  rw [revH1]; positivity

theorem revH2_nonneg {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : 0 ≤ revH2 δ := by
  have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith)
  rw [revH2]; positivity

theorem revH_nonneg {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : 0 ≤ revH δ :=
  add_nonneg (revH1_nonneg hδ0 hδ1) (revH2_nonneg hδ0 hδ1)

theorem revHStar_le_revH {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 0.158) :
    revHStar δ ≤ revH δ := by
  have hδ1 : δ < 1 := by linarith
  set z := stdGaussianUpperQuantile δ
  set z₂ := stdGaussianUpperQuantile (δ / 2)
  have hz1 : 1 ≤ z := one_le_stdGaussianUpperQuantile hδ0 hδ
  have hz_pos : 0 < z := zero_lt_one.trans_le hz1
  have hgor := div_le_one_sub_cdf_gaussianReal hz_pos
  rw [one_sub_cdf_stdGaussianUpperQuantile hδ0 hδ1] at hgor
  have hphi_le : gaussianPDFReal 0 1 z ≤ δ * (z + 1 / z) :=
    (div_le_iff₀ (by positivity)).mp hgor
  have hsq_add := add_inv_sq_stdGaussianUpperQuantile_le hδ0 hδ
  have hphi_sq : gaussianPDFReal 0 1 z ^ 2 ≤ δ ^ 2 * (2 * Real.log (1 / δ) + 3) := by
    calc gaussianPDFReal 0 1 z ^ 2
        ≤ (δ * (z + 1 / z)) ^ 2 :=
          (sq_le_sq₀ (gaussianPDFReal_nonneg 0 1 _) (by positivity)).mpr hphi_le
      _ = δ ^ 2 * (z + 1 / z) ^ 2 := by ring
      _ ≤ δ ^ 2 * (2 * Real.log (1 / δ) + 3) := by gcongr
  have hzphi := mul_gaussianPDFReal_stdGaussianUpperQuantile_half_le hδ0 hδ
  have h1d_nn : 0 ≤ 1 / (1 - δ) := by positivity
  have hterm1 : (1 / (1 - δ)) * (2 * z₂ * gaussianPDFReal 0 1 z₂) ≤ revH1 δ := by
    rw [revH1]
    calc (1 / (1 - δ)) * (2 * z₂ * gaussianPDFReal 0 1 z₂)
        = (1 / (1 - δ)) * (2 * (z₂ * gaussianPDFReal 0 1 z₂)) := by ring
      _ ≤ (1 / (1 - δ)) * (2 * ((δ / 2) * (2 * Real.log (2 / δ) + 1))) :=
          mul_le_mul_of_nonneg_left (by linarith) h1d_nn
      _ = (δ / (1 - δ)) * (2 * Real.log (2 / δ) + 1) := by ring
  have hterm2 : (1 / (1 - δ)) ^ 2 * gaussianPDFReal 0 1 z ^ 2 ≤ revH2 δ := by
    rw [revH2]
    calc (1 / (1 - δ)) ^ 2 * gaussianPDFReal 0 1 z ^ 2
        ≤ (1 / (1 - δ)) ^ 2 * (δ ^ 2 * (2 * Real.log (1 / δ) + 3)) := by gcongr
      _ = (δ ^ 2 / (1 - δ) ^ 2) * (2 * Real.log (1 / δ) + 3) := by
          rw [one_div, inv_pow, div_eq_mul_inv]; ring
  rw [revH, revHStar]
  calc (1 / (1 - δ)) * (2 * z₂ * gaussianPDFReal 0 1 z₂ +
          (1 / (1 - δ)) * gaussianPDFReal 0 1 z ^ 2)
      = (1 / (1 - δ)) * (2 * z₂ * gaussianPDFReal 0 1 z₂) +
          (1 / (1 - δ)) ^ 2 * gaussianPDFReal 0 1 z ^ 2 := by ring
    _ ≤ revH1 δ + revH2 δ := add_le_add hterm1 hterm2

/-- For `0 < δ ≤ 0.054`, `H(δ) ≤ 1 / 2` (`eq. 486`, `line 1059`). -/
theorem revH_le_half {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 0.054) : revH δ ≤ 1 / 2 := by
  have hδ1 : δ < 1 := by linarith
  have hmono : MonotoneOn (fun t : ℝ ↦ -t * Real.log t) (Set.Icc δ 0.054) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc δ 0.054)
      ((continuousOn_id.neg).mul (Real.continuousOn_log.mono fun t ht ↦
        (hδ0.trans_le ht.1).ne'))
      (fun t ht ↦ ((hasDerivAt_id' t).fun_neg.fun_mul
        (Real.hasDerivAt_log
          (hδ0.trans_le (interior_subset ht).1).ne')).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht_pos : 0 < t := hδ0.trans_le (interior_subset ht).1
    have hd : HasDerivAt (fun s : ℝ ↦ -s * Real.log s) (-Real.log t - 1) t := by
      convert ((hasDerivAt_id' t).fun_neg.fun_mul (Real.hasDerivAt_log ht_pos.ne')) using 1
      field_simp [ht_pos.ne']
      ring
    rw [hd.deriv]
    have ht_le : t ≤ 0.054 := (interior_subset ht).2
    have hlog_ub : Real.log t ≤ Real.log 0.054 := Real.log_le_log ht_pos ht_le
    have hlog_054 : Real.log 0.054 ≤ -2 := by
      have hexp : (0.054 : ℝ) ≤ Real.exp (-2) := by
        rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 2)]
        have he1 : Real.exp 1 ≤ 2.7183 := Real.exp_one_lt_d9.le.trans (by norm_num)
        have he2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        rw [he2]
        calc (Real.exp 1) ^ 2 ≤ (2.7183 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 2
          _ ≤ (0.054 : ℝ)⁻¹ := by norm_num
      exact (Real.log_le_log (by norm_num) hexp).trans_eq (Real.log_exp (-2))
    linarith
  have hdlog_le : δ * Real.log (1 / δ) ≤ 0.054 * Real.log (1 / 0.054) := by
    have hm := hmono (Set.left_mem_Icc.mpr hδ) (Set.right_mem_Icc.mpr hδ) hδ
    simpa [one_div, Real.log_inv] using hm
  have hlog054_ub : Real.log (1 / 0.054) ≤ 2.9265 := by
    have hle : (1 : ℝ) / 0.054 ≤ 2 ^ 4 * (14 / 13) ^ 2 := by norm_num
    have hlog_le := Real.log_le_log (by norm_num) hle
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at hlog_le
    have hlog2 := Real.log_two_lt_d9
    have hrem := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 14 / 13)
    push_cast at hlog_le
    linarith
  have hlog2_ub : Real.log 2 ≤ 0.69315 := Real.log_two_lt_d9.le.trans (by norm_num)
  have h1_le : revH1 δ ≤ (2 * (0.054 * 2.9265) + (2 * 0.69315 + 1) * 0.054) / (1 - 0.054) := by
    rw [revH1]
    have hnum_eq : δ * (2 * Real.log (2 / δ) + 1) =
        2 * (δ * Real.log (1 / δ)) + (2 * Real.log 2 + 1) * δ := by
      have h2d : (2 : ℝ) / δ = 2 * (1 / δ) := by ring
      rw [h2d, Real.log_mul two_ne_zero (by positivity)]
      ring
    rw [div_mul_eq_mul_div, hnum_eq]
    refine div_le_div₀ (by positivity) ?_ (by norm_num) (by linarith)
    have hlog2_nn : 0 ≤ 2 * Real.log 2 + 1 := by linarith [Real.log_nonneg one_le_two]
    nlinarith [mul_le_mul_of_nonneg_left hlog054_ub (by norm_num : (0 : ℝ) ≤ 0.054)]
  have h2_le : revH2 δ ≤
      (2 * 0.054 * (0.054 * 2.9265) + 3 * 0.054 ^ 2) / (1 - 0.054) ^ 2 := by
    rw [revH2]
    have hnum_eq : δ ^ 2 * (2 * Real.log (1 / δ) + 3) =
        2 * δ * (δ * Real.log (1 / δ)) + 3 * δ ^ 2 := by ring
    rw [div_mul_eq_mul_div, hnum_eq]
    refine div_le_div₀ (by positivity) ?_ (by norm_num) ?_
    · have hdlog_nn : 0 ≤ δ * Real.log (1 / δ) :=
        mul_nonneg hδ0.le (Real.log_nonneg (by rw [one_le_div hδ0]; linarith))
      nlinarith [mul_le_mul_of_nonneg_left hlog054_ub (by norm_num : (0 : ℝ) ≤ 0.054)]
    · nlinarith
  rw [revH]
  linarith

/-- **Refined Theorem 3 (`line 1071--1073`)**: For `0 < δ ≤ 1/2` with `H*(δ) < 1` and
`ρ ≥ ρ_0 / (1 - H*(δ))` (with no need to impose `z_δ ≥ 1`), the constrained reverse conditional
density `p*(w | ξ)` is log-concave for every `ξ ∈ B`. -/
theorem isLogConcaveDensity_constrainedReverseDensity_of_revHStar {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {y : Fin N → ℝ} {c : Fin K → ℝ}
    {ψ : ℝ → ℝ} {a₀ a₂ β V ρ δ : ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hβ : 0 < β) (hV : 0 ≤ V) (hρ : 0 < ρ)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hH : revHStar δ < 1)
    (hx : ∀ (i : Fin N) (j : Fin d), |x i j| ≤ 1)
    (hc : ∀ k : Fin K, |c k| ≤ V / (K : ℝ))
    (hψ₀ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |ψ t| ≤ a₀)
    (hψ₂ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |iteratedDeriv 2 ψ t| ≤ a₂)
    (hρ_ge : rhoBase a₂ β (residualBound y a₀ V) V K / (1 - revHStar δ) ≤ ρ)
    {ξ : EuclideanSpace ℝ (Fin N × Fin K)} (hξ : ξ ∈ constraintSetB x ρ δ) :
    IsLogConcaveDensity (constrainedReverseDensity x y c ψ β ρ δ ξ) := by
  classical
  have ha₀ : 0 ≤ a₀ := (abs_nonneg (ψ 0)).trans (hψ₀ 0 ⟨by norm_num, by norm_num⟩)
  have hδ1 : δ < 1 := by linarith
  have hψ_cont : Continuous ψ := hψ.continuous
  have := isProbabilityMeasure_posteriorMeasure x y c hψ_cont β
  have hZ_c2 : ContDiff ℝ 2 (logCouplingNormConst x ρ δ) :=
    contDiff_logCouplingNormConst hN hK h₁ x hρ hδ0 hδ1.le
  let g : EuclideanSpace ℝ (Fin K × Fin d) → ℝ :=
    fun w ↦ -β * sqLoss x y c ψ w - (ρ / 2) * ‖ξ - dataLinearMap x w‖ ^ 2 -
      logCouplingNormConst x ρ δ w
  let g_post : EuclideanSpace ℝ (Fin K × Fin d) → ℝ :=
    fun w ↦ -(ρ / 2) * ‖ξ - dataLinearMap x w‖ ^ 2 - logCouplingNormConst x ρ δ w
  have hg_c2 : ContDiff ℝ 2 g :=
    ((contDiff_const.mul (contDiff_sqLoss x y c hψ)).sub
      (contDiff_const.mul ((contDiff_const.sub (dataLinearMap x).contDiff).norm_sq ℝ))).sub hZ_c2
  have hg_post_cont : Continuous g_post :=
    (continuous_const.mul ((continuous_const.sub (dataLinearMap x).continuous).norm.pow 2)).sub
      hZ_c2.continuous
  have hg_post_int : Integrable (fun w ↦ Real.exp (g_post w)) (posteriorMeasure x y c ψ β) := by
    obtain ⟨M, hM⟩ := (isCompact_productL1Ball K d).exists_bound_of_continuousOn
      (Real.continuous_exp.comp hg_post_cont).continuousOn
    refine Integrable.of_mem_Icc (-M) M
      (Real.continuous_exp.comp hg_post_cont).measurable.aemeasurable ?_
    filter_upwards [ae_mem_productL1Ball_posteriorMeasure x y c ψ β] with w hw
    exact abs_le.mp (by simpa [Real.norm_eq_abs] using hM w hw)
  let Zξ : ℝ := ∫ w, Real.exp (g_post w) ∂posteriorMeasure x y c ψ β
  have hZξ_pos : 0 < Zξ := integral_exp_pos hg_post_int
  have hZ_pos (w : EuclideanSpace ℝ (Fin K × Fin d)) : 0 < couplingNormConst x ρ δ w :=
    couplingNormConst_pos hN hK h₁ x hρ hδ0 hδ1.le w
  have heq_g_post (w : EuclideanSpace ℝ (Fin K × Fin d)) :
      Real.exp (g_post w) =
        Real.exp (-(ρ / 2) * ‖ξ - dataLinearMap x w‖ ^ 2) / couplingNormConst x ρ δ w := by
    dsimp only [g_post]
    rw [Real.exp_sub, logCouplingNormConst_def, Real.exp_log (hZ_pos w)]
  have heq_g (w : EuclideanSpace ℝ (Fin K × Fin d)) :
      Real.exp (g w) =
        Real.exp (-β * sqLoss x y c ψ w) *
          (Real.exp (-(ρ / 2) * ‖ξ - dataLinearMap x w‖ ^ 2) / couplingNormConst x ρ δ w) := by
    rw [show g w = -β * sqLoss x y c ψ w + g_post w by dsimp only [g, g_post]; ring,
      Real.exp_add, heq_g_post w]
  have hZξ_eq : constrainedMarginalDensity x y c ψ β ρ δ ξ =
      (ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) * Zξ := by
    dsimp only [Zξ]
    rw [constrainedMarginalDensity_def, posteriorMeasure_def, integral_tilted]
    simp_rw [smul_eq_mul, ← posteriorNormConst_eq_integral_prior]
    rw [continuousPriorMeasure_def, Convex.integral_uniformBodyMeasure_eq, smul_eq_mul,
      ← integral_const_mul, ← integral_indicator (measurableSet_productL1Ball K d),
      ← integral_const_mul]
    congr 1; ext w
    by_cases hw : w ∈ productL1Ball K d
    · rw [Set.indicator_of_mem hw, posteriorDensity_of_mem x y c ψ β hw,
        constrainedForwardDensity_def, Set.indicator_of_mem hξ,
        forwardGaussianDensity_eq_rpow_exp x hρ w ξ, heq_g_post w]
      ring
    · rw [Set.indicator_of_notMem hw, posteriorDensity_of_notMem x y c ψ β hw,
        zero_mul, mul_zero]
  have hm_pos : 0 < constrainedMarginalDensity x y c ψ β ρ δ ξ := by
    rw [hZξ_eq]; positivity
  have hrev_eq (w : EuclideanSpace ℝ (Fin K × Fin d)) :
      constrainedReverseDensity x y c ψ β ρ δ ξ w =
        if w ∈ productL1Ball K d then
          ((volume.real (productL1Ball K d))⁻¹ / (posteriorNormConst x y c ψ β * Zξ)) *
            Real.exp (g w)
        else 0 := by
    rw [constrainedReverseDensity_def, hZξ_eq]
    by_cases hw : w ∈ productL1Ball K d
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h, posteriorDensity_of_mem x y c ψ β hw,
        constrainedForwardDensity_def, Set.indicator_of_mem hξ,
        forwardGaussianDensity_eq_rpow_exp x hρ w ξ, heq_g w]
      have hpow_ne : (ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) ≠ 0 := by positivity
      field_simp [hpow_ne, (posteriorNormConst_pos x y c hψ_cont β).ne', hZξ_pos.ne',
        (hZ_pos w).ne']
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw, posteriorDensity_of_notMem x y c ψ β hw,
        zero_mul, zero_div]
  have hprob_dens : InformationTheory.IsProbabilityDensity
      (constrainedReverseDensity x y c ψ β ρ δ ξ) := by
    refine ⟨fun w ↦ ?_, ?_, ?_⟩
    · rw [hrev_eq]; split_ifs
      · exact mul_nonneg (div_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
          (mul_nonneg (posteriorNormConst_pos x y c hψ_cont β).le hZξ_pos.le)) (Real.exp_pos _).le
      · exact le_rfl
    · have hind : constrainedReverseDensity x y c ψ β ρ δ ξ =
          (productL1Ball K d).indicator (fun w ↦
            ((volume.real (productL1Ball K d))⁻¹ / (posteriorNormConst x y c ψ β * Zξ)) *
              Real.exp (g w)) := by
        ext w; rw [hrev_eq]; by_cases hw : w ∈ productL1Ball K d <;> simp [hw]
      rw [hind, integrable_indicator_iff (measurableSet_productL1Ball K d)]
      exact (continuous_const.mul (Real.continuous_exp.comp
        hg_c2.continuous)).continuousOn.integrableOn_compact
        (isCompact_productL1Ball K d)
    · rw [show constrainedReverseDensity x y c ψ β ρ δ ξ = fun w ↦
          (posteriorDensity x y c ψ β w * constrainedForwardDensity x ρ δ w ξ) /
            constrainedMarginalDensity x y c ψ β ρ δ ξ from funext fun w ↦ rfl,
        integral_div, ← constrainedMarginalDensity_def]
      exact div_self hm_pos.ne'
  rw [isLogConcaveDensity_iff_concaveOn_log]
  have hsupp : Function.support (constrainedReverseDensity x y c ψ β ρ δ ξ) =
    productL1Ball K d := by
    ext w
    rw [Function.mem_support, hrev_eq]
    by_cases hw : w ∈ productL1Ball K d
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h]
      simp only [ne_eq, mul_eq_zero, div_eq_zero_iff, inv_eq_zero,
        (volume_real_pos_productL1Ball K d).ne', (posteriorNormConst_pos x y c hψ_cont β).ne',
        hZξ_pos.ne', (Real.exp_pos _).ne', or_self, not_false_eq_true, true_iff]
      exact hw
    · simp [hw]
  refine ⟨hprob_dens, hsupp ▸ convex_productL1Ball K d, ?_⟩
  rw [hsupp]
  have hd2_int : ∀ w ∈ interior (productL1Ball K d), ∀ u : EuclideanSpace ℝ (Fin K × Fin d),
      fderiv ℝ (fderiv ℝ g) w u u ≤ 0 := by
    intro w hw u
    have hw_ball : w ∈ productL1Ball K d := interior_subset hw
    let g₁ : EuclideanSpace ℝ (Fin K × Fin d) → ℝ :=
      fun v ↦ -β * sqLoss x y c ψ v - (ρ / 2) * ‖ξ - dataLinearMap x v‖ ^ 2
    have hg₁_c2 : ContDiff ℝ 2 g₁ :=
      (contDiff_const.mul (contDiff_sqLoss x y c hψ)).sub
        (contDiff_const.mul ((contDiff_const.sub (dataLinearMap x).contDiff).norm_sq ℝ))
    have hev_d1 : fderiv ℝ g =ᶠ[𝓝 w]
        fun v ↦ fderiv ℝ g₁ v - fderiv ℝ (logCouplingNormConst x ρ δ) v :=
      Filter.Eventually.of_forall fun v ↦ fderiv_sub (hg₁_c2.differentiable (by norm_num) v)
        (hZ_c2.differentiable (by norm_num) v)
    have hd2_sub : fderiv ℝ (fderiv ℝ g) w u u =
        fderiv ℝ (fderiv ℝ g₁) w u u -
          fderiv ℝ (fderiv ℝ (logCouplingNormConst x ρ δ)) w u u := by
      have hsub_fn : (fun v ↦ fderiv ℝ g₁ v - fderiv ℝ (logCouplingNormConst x ρ δ) v) =
          fderiv ℝ g₁ - fderiv ℝ (logCouplingNormConst x ρ δ) := rfl
      rw [hev_d1.fderiv_eq, hsub_fn,
        fderiv_sub (hg₁_c2.contDiffAt.hasFDerivAt_fderiv le_rfl).differentiableAt
          (hZ_c2.contDiffAt.hasFDerivAt_fderiv le_rfl).differentiableAt]
      simp
    have hc2_a : ContDiff ℝ 2 (fun v ↦ -β * sqLoss x y c ψ v) :=
      contDiff_const.mul (contDiff_sqLoss x y c hψ)
    have hc2_b : ContDiff ℝ 2 (fun v ↦ -(ρ / 2) * ‖ξ - dataLinearMap x v‖ ^ 2) :=
      contDiff_const.mul ((contDiff_const.sub (dataLinearMap x).contDiff).norm_sq ℝ)
    have hev_g₁ : fderiv ℝ g₁ =ᶠ[𝓝 w]
        fun v ↦ fderiv ℝ (fun z ↦ -β * sqLoss x y c ψ z) v +
          fderiv ℝ (fun z ↦ -(ρ / 2) * ‖ξ - dataLinearMap x z‖ ^ 2) v :=
      Filter.Eventually.of_forall fun v ↦ by
        have : g₁ = (fun z ↦ -β * sqLoss x y c ψ z) +
            (fun z ↦ -(ρ / 2) * ‖ξ - dataLinearMap x z‖ ^ 2) := by
          ext z; simp [g₁, sub_eq_add_neg]
        rw [this]
        exact fderiv_add (hc2_a.differentiable (by norm_num) v)
          (hc2_b.differentiable (by norm_num) v)
    have hd2_g₁ : fderiv ℝ (fderiv ℝ g₁) w u u =
        fderiv ℝ (fderiv ℝ (fun z ↦ -β * sqLoss x y c ψ z)) w u u +
          fderiv ℝ (fderiv ℝ (fun z ↦ -(ρ / 2) * ‖ξ - dataLinearMap x z‖ ^ 2)) w u u := by
      have hadd_fn : (fun v ↦ fderiv ℝ (fun z ↦ -β * sqLoss x y c ψ z) v +
            fderiv ℝ (fun z ↦ -(ρ / 2) * ‖ξ - dataLinearMap x z‖ ^ 2) v) =
          (fderiv ℝ fun z ↦ -β * sqLoss x y c ψ z) +
            (fderiv ℝ fun z ↦ -(ρ / 2) * ‖ξ - dataLinearMap x z‖ ^ 2) := rfl
      rw [hev_g₁.fderiv_eq, hadd_fn,
        fderiv_add (hc2_a.contDiffAt.hasFDerivAt_fderiv le_rfl).differentiableAt
          (hc2_b.contDiffAt.hasFDerivAt_fderiv le_rfl).differentiableAt]
      simp
    rw [hd2_sub, hd2_g₁, fderiv_fderiv_neg_mul_sqLoss_apply x y c hψ β w u,
      fderiv_fderiv_neg_half_mul_norm_sq_apply x ρ ξ w u]
    have hZ_lb := fderiv_fderiv_logCouplingNormConst_ge_revHStar hN hK h₁ hx hρ hδ0 hδ hw_ball u
    have hZ_ub : -fderiv ℝ (fderiv ℝ (logCouplingNormConst x ρ δ)) w u u ≤
        ρ ^ 2 * dirNoiseVar x ρ u * revHStar δ := by
      rw [revHStar_def]
      linarith
    have hterm1 : -β * ∑ i : Fin N,
        (∑ k : Fin K, c k * deriv ψ ⟪neuronBlock k w, x i⟫ * ⟪neuronBlock k u, x i⟫) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hquad_le : β * ∑ i : Fin N, residual x y c ψ w i *
        ∑ k : Fin K, c k * iteratedDeriv 2 ψ ⟪neuronBlock k w, x i⟫ * ⟪neuronBlock k u, x i⟫ ^ 2 +
        -ρ * ∑ k : Fin K, ∑ i : Fin N, ⟪neuronBlock k u, x i⟫ ^ 2 ≤
        (rhoBase a₂ β (residualBound y a₀ V) V K - ρ) * (ρ * dirNoiseVar x ρ u) := by
      have hswap : ∑ i : Fin N, residual x y c ψ w i *
          ∑ k : Fin K, c k * iteratedDeriv 2 ψ ⟪neuronBlock k w, x i⟫ * ⟪neuronBlock k u, x i⟫ ^ 2 =
          ∑ k : Fin K, ∑ i : Fin N,
            residual x y c ψ w i * c k * iteratedDeriv 2 ψ ⟪neuronBlock k w, x i⟫ *
              ⟪neuronBlock k u, x i⟫ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hsum_dir : ∑ k : Fin K, ∑ i : Fin N, ⟪neuronBlock k u, x i⟫ ^ 2 =
          ρ * dirNoiseVar x ρ u := by
        rw [dirNoiseVar_def, Finset.sum_comm, mul_div_cancel₀ _ hρ.ne']
      rw [hswap, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← hsum_dir,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hinner_mem : ⟪neuronBlock k w, x i⟫ ∈ Set.Icc (-1 : ℝ) 1 :=
        abs_le.mp (abs_inner_le_one_of_mem_productL1Ball hw_ball k (hx i))
      have hres : |residual x y c ψ w i| ≤ residualBound y a₀ V :=
        abs_residual_le_residualBound y hw_ball hx hV hc hψ₀ i
      have hd2_bound : |iteratedDeriv 2 ψ ⟪neuronBlock k w, x i⟫| ≤ a₂ := hψ₂ _ hinner_mem
      have ha₂ : 0 ≤ a₂ := (abs_nonneg _).trans hd2_bound
      have hprod_le : β * (residual x y c ψ w i * c k * iteratedDeriv 2 ψ ⟪neuronBlock k w, x i⟫) ≤
          rhoBase a₂ β (residualBound y a₀ V) V K := by
        have habs : |residual x y c ψ w i * c k * iteratedDeriv 2 ψ ⟪neuronBlock k w, x i⟫| ≤
            residualBound y a₀ V * (V / (K : ℝ)) * a₂ := by
          rw [abs_mul, abs_mul]
          have hKN : (0 : ℝ) ≤ V / (K : ℝ) := by positivity
          exact mul_le_mul (mul_le_mul hres (hc k) (abs_nonneg _) (residualBound_nonneg y ha₀ hV))
            hd2_bound (abs_nonneg _) (mul_nonneg (residualBound_nonneg y ha₀ hV) hKN)
        calc β * (residual x y c ψ w i * c k * iteratedDeriv 2 ψ ⟪neuronBlock k w, x i⟫)
            ≤ β * |residual x y c ψ w i * c k * iteratedDeriv 2 ψ ⟪neuronBlock k w, x i⟫| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hβ.le
          _ ≤ β * (residualBound y a₀ V * (V / (K : ℝ)) * a₂) :=
              mul_le_mul_of_nonneg_left habs hβ.le
          _ = rhoBase a₂ β (residualBound y a₀ V) V K := by rw [rhoBase_def]; ring
      nlinarith [sq_nonneg ⟪neuronBlock k u, x i⟫]
    have hcoeff_nonpos : rhoBase a₂ β (residualBound y a₀ V) V K - (1 - revHStar δ) * ρ ≤ 0 := by
      rw [div_le_iff₀ (by linarith)] at hρ_ge
      linarith
    have hdir_nn : 0 ≤ ρ * dirNoiseVar x ρ u :=
      mul_nonneg hρ.le (dirNoiseVar_nonneg x hρ.le u)
    nlinarith
  have hg_conc : ConcaveOn ℝ (productL1Ball K d) g :=
    concaveOn_of_interior (convex_productL1Ball K d) ⟨0, zero_mem_interior_productL1Ball K d⟩
      hg_c2.continuous.continuousOn
      (concaveOn_of_fderiv2_nonpos isOpen_interior (convex_productL1Ball K d).interior
        hg_c2.contDiffOn hd2_int)
  let C₀ : ℝ := Real.log ((volume.real (productL1Ball K d))⁻¹ / (posteriorNormConst x y c ψ β * Zξ))
  have hlog_eq : Set.EqOn (Real.log ∘ constrainedReverseDensity x y c ψ β ρ δ ξ)
      (fun w ↦ g w + C₀) (productL1Ball K d) := fun w hw ↦ by
    rw [Function.comp_apply, hrev_eq w, ite_eq_left_iff.mpr fun h ↦ absurd hw h]
    have hpos_c : 0 < (volume.real (productL1Ball K d))⁻¹ / (posteriorNormConst x y c ψ β * Zξ) :=
      div_pos (inv_pos.mpr (volume_real_pos_productL1Ball K d))
        (mul_pos (posteriorNormConst_pos x y c hψ_cont β) hZξ_pos)
    rw [Real.log_mul hpos_c.ne' (Real.exp_pos _).ne', Real.log_exp, add_comm]
  exact (hg_conc.add (concaveOn_const C₀ (convex_productL1Ball K d))).congr hlog_eq.symm

/-- **Refined Theorem 3 (`eq. 1065`)**: For `0 < δ ≤ 0.158` with `H(δ) < 1` and `ρ ≥ ρ_δ`,
the constrained reverse conditional density `p*(w | ξ)` is log-concave for every `ξ ∈ B`. -/
theorem isLogConcaveDensity_constrainedReverseDensity_of_rhoDelta {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {y : Fin N → ℝ} {c : Fin K → ℝ}
    {ψ : ℝ → ℝ} {a₀ a₂ β V ρ δ : ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hβ : 0 < β) (hV : 0 ≤ V) (hρ : 0 < ρ)
    (hδ0 : 0 < δ) (hδ : δ ≤ 0.158) (hH : revH δ < 1)
    (hx : ∀ (i : Fin N) (j : Fin d), |x i j| ≤ 1)
    (hc : ∀ k : Fin K, |c k| ≤ V / (K : ℝ))
    (hψ₀ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |ψ t| ≤ a₀)
    (hψ₂ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |iteratedDeriv 2 ψ t| ≤ a₂)
    (hρ_ge : rhoDelta a₂ β (residualBound y a₀ V) V δ K ≤ ρ)
    {ξ : EuclideanSpace ℝ (Fin N × Fin K)} (hξ : ξ ∈ constraintSetB x ρ δ) :
    IsLogConcaveDensity (constrainedReverseDensity x y c ψ β ρ δ ξ) := by
  have ha₀ : 0 ≤ a₀ := (abs_nonneg (ψ 0)).trans (hψ₀ 0 ⟨by norm_num, by norm_num⟩)
  have ha₂ : 0 ≤ a₂ := (abs_nonneg (iteratedDeriv 2 ψ 0)).trans (hψ₂ 0 ⟨by norm_num, by norm_num⟩)
  have hbase_nn : 0 ≤ rhoBase a₂ β (residualBound y a₀ V) V K :=
    rhoBase_nonneg ha₂ hβ.le (residualBound_nonneg y ha₀ hV) hV K
  have hstar_le : revHStar δ ≤ revH δ := revHStar_le_revH hδ0 hδ
  have hHstar : revHStar δ < 1 := hstar_le.trans_lt hH
  have hρ_star : rhoBase a₂ β (residualBound y a₀ V) V K / (1 - revHStar δ) ≤ ρ := by
    refine le_trans (div_le_div_of_nonneg_left hbase_nn (sub_pos.mpr hH)
      (sub_le_sub_left hstar_le 1)) ?_
    rwa [← rhoDelta_def]
  exact isLogConcaveDensity_constrainedReverseDensity_of_revHStar hN hK h₁ hψ hβ hV hρ hδ0
    (hδ.trans (by norm_num)) hHstar hx hc hψ₀ hψ₂ hρ_star hξ

/-- **Theorem 3 (`\label{rev_coup_thm_2}`, eq. 477)**: For `ρ = 2 * ρ_0 = rhoChoice a₂ β C_N V K`
and `0 < δ ≤ 0.054`, the constrained reverse conditional density `p*(w | ξ)` is log-concave on
`(S^d_1)^K` for every `ξ ∈ B`. -/
theorem isLogConcaveDensity_constrainedReverseDensity {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {y : Fin N → ℝ} {c : Fin K → ℝ}
    {ψ : ℝ → ℝ} {a₀ a₂ β V δ : ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hβ : 0 < β) (hV : 0 < V) (ha₀ : 0 < a₀) (ha₂ : 0 < a₂)
    (hδ0 : 0 < δ) (hδ : δ ≤ 0.054)
    (hx : ∀ (i : Fin N) (j : Fin d), |x i j| ≤ 1)
    (hc : ∀ k : Fin K, |c k| ≤ V / (K : ℝ))
    (hψ₀ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |ψ t| ≤ a₀)
    (hψ₂ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |iteratedDeriv 2 ψ t| ≤ a₂)
    {ξ : EuclideanSpace ℝ (Fin N × Fin K)}
    (hξ : ξ ∈ constraintSetB x (rhoChoice a₂ β (residualBound y a₀ V) V K) δ) :
    IsLogConcaveDensity
      (constrainedReverseDensity x y c ψ β (rhoChoice a₂ β (residualBound y a₀ V) V K) δ ξ) := by
  have hCN_pos : 0 < residualBound y a₀ V := residualBound_pos y ha₀ hV
  have hρ_pos : 0 < rhoChoice a₂ β (residualBound y a₀ V) V K :=
    rhoChoice_pos ha₂ hβ hCN_pos hV hK
  have hH_half : revH δ ≤ 1 / 2 := revH_le_half hδ0 hδ
  have hρ_ge : rhoDelta a₂ β (residualBound y a₀ V) V δ K ≤
      rhoChoice a₂ β (residualBound y a₀ V) V K := by
    rw [rhoDelta_def, rhoChoice_def, div_le_iff₀ (by linarith)]
    have hbase_nn := rhoBase_nonneg ha₂.le hβ.le hCN_pos.le hV.le K
    nlinarith
  exact isLogConcaveDensity_constrainedReverseDensity_of_rhoDelta hN hK h₁ hψ hβ hV.le hρ_pos
    hδ0 (hδ.trans (by norm_num)) (by linarith) hx hc hψ₀ hψ₂ hρ_ge hξ


end Papers.arxiv_2411_17667

end
