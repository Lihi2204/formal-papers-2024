module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. S. Abril-Bermúdez, C. J. Quimbay, J. E.
   Trinidad-Segovia, M. A Sánchez-Granero, "Path Integral for Multiplicative Noise: Generalized
   Fokker-Planck Equation and Entropy Production Rate in Stochastic Processes With Threshold",
   arXiv:2410.01387 (v1), https://arxiv.org/abs/2410.01387. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Differential
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2410_01387.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2410_01387.RenyiEntropy
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Shannon Entropy Production Rates and Notes for `arXiv:2410.01387v1`

This module formalizes Section 5.2 (`Eq. Entropy Production 19`–`20` and `apssamp.tex:577-606`)
of `arXiv:2410.01387v1` under standard Lean axioms:

- **Repaired Shannon entropy production rates (`Eq. Entropy Production 19`–`20`)**:
  exact time derivatives of `bmShannonEntropyFormula`, `gbmShannonEntropyFormula`, and the
  differential Shannon entropies of `thresholdBMPDF` and `thresholdGBMPDF`.
- **Discrepancy 4a (literal `Eq. Entropy Production 19`–`20` vs. exact derivatives)**: exact
  difference formulas between `exactBMRate` / `exactGBMRate` and the literal paper expressions
  `paperBMRateRHS` / `paperGBMRateRHS`, general non-equality theorems, and concrete witnesses
  at the `Fig_1.0`/`Fig_1.4` and `Fig_1.1`/`Fig_1.5` parameters.
- **Threshold-free limits (`apssamp.tex:586`)**: convergence of `exactBMRate` to `(2 * τ)⁻¹` as
  $x_V \to -\infty$ and of `exactGBMRate` to `(2 * τ)⁻¹ + μ₀` as $x_V \to 0^+$.
- **Discrepancy 4b (sign under negative drift, BM positivity, and large-time asymptotics)**:
  negative-drift counterexamples to unconditional non-negativity (`apssamp.tex:605`), strict
  positivity of `exactBMRate` for all `μ₀ ≥ 0`, `O(τ⁻¹)` decay `τ * exactBMRate → 1 / 2` for
  `μ₀ ≥ 0`, and `Θ(1)` convergence `exactGBMRate → μ₀` for positive-drift GBM (`μ₀ > 0`).
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace Papers.arxiv_2410_01387

/-! ### 1. Private Calculus, Algebra, and Gaussian-Tail Asymptotic Helpers -/

private lemma rpow_three_halves {τ : ℝ} (hτ : 0 < τ) :
    τ ^ ((3 : ℝ) / 2) = τ * Real.sqrt τ := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hτ, Real.rpow_one,
    Real.sqrt_eq_rpow]

private lemma rpow_five_halves {τ : ℝ} (hτ : 0 < τ) :
    τ ^ ((5 : ℝ) / 2) = τ ^ 2 * Real.sqrt τ := by
  rw [show (5 : ℝ) / 2 = 2 + 1 / 2 by norm_num, Real.rpow_add hτ, Real.rpow_two,
    Real.sqrt_eq_rpow]

private lemma hasDerivAt_log_bmSurvival (u : ℝ) :
    HasDerivAt (fun x ↦ Real.log (bmSurvival x)) (-(ProbabilityTheory.millsRatio u)⁻¹) u := by
  have hQ : HasDerivAt bmSurvival (-ProbabilityTheory.gaussianPDFReal 0 1 u) u := by
    rw [funext bmSurvival_def]; exact ProbabilityTheory.hasDerivAt_gaussianQ u
  refine (hQ.log (by rw [bmSurvival_def]
                     exact ProbabilityTheory.gaussianQ_ne_zero u)).congr_deriv ?_
  rw [bmSurvival_def, ProbabilityTheory.millsRatio_def]
  field_simp [ProbabilityTheory.gaussianQ_ne_zero u,
    (ProbabilityTheory.gaussianPDFReal_pos 0 1 u one_ne_zero).ne']

private lemma hasDerivAt_inv_millsRatio (u : ℝ) :
    HasDerivAt (fun x ↦ (ProbabilityTheory.millsRatio x)⁻¹)
      ((ProbabilityTheory.millsRatio u)⁻¹ ^ 2 - u * (ProbabilityTheory.millsRatio u)⁻¹) u := by
  have hR_ne : ProbabilityTheory.millsRatio u ≠ 0 := ProbabilityTheory.millsRatio_ne_zero u
  refine ((ProbabilityTheory.hasDerivAt_millsRatio u).inv hR_ne).congr_deriv ?_
  field_simp [hR_ne]; ring

private lemma hasDerivAt_affine_div_sqrt {a c t₀ t : ℝ} (ht : t₀ < t) :
    HasDerivAt (fun s ↦ (a - c * (s - t₀)) / Real.sqrt (s - t₀))
      (-(a + c * (t - t₀)) / (2 * (t - t₀) ^ ((3 : ℝ) / 2))) t := by
  have hτ : 0 < t - t₀ := sub_pos.mpr ht; have hs : 0 < Real.sqrt (t - t₀) := Real.sqrt_pos.mpr hτ
  have hsub : HasDerivAt (fun s : ℝ ↦ s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
  have hnum : HasDerivAt (fun s ↦ a - c * (s - t₀)) (-c) t :=
    ((hasDerivAt_const t a).fun_sub (hsub.const_mul c)).congr_deriv (by ring)
  refine (hnum.fun_div (((Real.hasDerivAt_sqrt hτ.ne').comp t hsub).congr_deriv (mul_one _))
    hs.ne').congr_deriv ?_
  dsimp only [Function.comp_def]; rw [rpow_three_halves hτ]
  field_simp [hs.ne', hτ.ne']; rw [Real.sq_sqrt hτ.le]; ring

private lemma hasDerivAt_log_sqrt_const_mul {K t₀ t : ℝ} (hK : 0 < K) (ht : t₀ < t) :
    HasDerivAt (fun s ↦ Real.log (Real.sqrt (K * (s - t₀)))) (1 / (2 * (t - t₀))) t := by
  have hτ : 0 < t - t₀ := sub_pos.mpr ht; have hKτ : 0 < K * (t - t₀) := mul_pos hK hτ
  have hlin : HasDerivAt (fun s ↦ K * (s - t₀)) K t :=
    (((hasDerivAt_id t).sub_const t₀).const_mul K).congr_deriv (mul_one K)
  refine (((Real.hasDerivAt_sqrt hKτ.ne').comp t hlin).log
    (Real.sqrt_pos.mpr hKτ).ne').congr_deriv ?_
  dsimp only [Function.comp_def]
  field_simp [(Real.sqrt_pos.mpr hKτ).ne', hK.ne', hτ.ne']; rw [Real.sq_sqrt hKτ.le]

private lemma tendsto_sqrt_atTop :
    Filter.Tendsto Real.sqrt Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦
    ⟨(max b 0) ^ 2, fun _ hx ↦ (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hx)⟩

private lemma tendsto_const_mul_sqrt_atTop {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun τ : ℝ ↦ c * Real.sqrt τ) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨(max (b / c) 0) ^ 2, fun _ hx ↦
    ((div_le_iff₀ hc).mp ((le_max_left _ _).trans (Real.le_sqrt_of_sq_le hx))).trans_eq
      (mul_comm _ _)⟩

private lemma tendsto_div_sqrt_atTop (c : ℝ) :
    Filter.Tendsto (fun τ : ℝ ↦ c / Real.sqrt τ) Filter.atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_sqrt_atTop

private lemma tendsto_div_sqrt_sub_mul_sqrt_atBot (A : ℝ) {B : ℝ} (hB : 0 < B) :
    Filter.Tendsto (fun τ : ℝ ↦ A / Real.sqrt τ - B * Real.sqrt τ) Filter.atTop Filter.atBot := by
  rw [Filter.tendsto_atTop_atBot]; intro b
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_div_sqrt_atTop A).eventually (Iio_mem_nhds zero_lt_one))
  obtain ⟨M₂, hM₂⟩ := Filter.tendsto_atTop_atTop.mp (tendsto_const_mul_sqrt_atTop hB) (1 - b)
  exact ⟨max M₁ M₂, fun τ hτ ↦ by
    linarith [hM₁ τ (le_trans (le_max_left _ _) hτ), hM₂ τ (le_trans (le_max_right _ _) hτ)]⟩

private lemma tendsto_pow_mul_inv_millsRatio_atBot (n : ℕ) :
    Filter.Tendsto (fun u : ℝ ↦ u ^ n * (ProbabilityTheory.millsRatio u)⁻¹)
      Filter.atBot (𝓝 0) := by
  have hsq : Filter.Tendsto (fun u : ℝ ↦ u ^ 2 / 2) Filter.atBot Filter.atTop :=
    Filter.tendsto_atBot_atTop.mpr fun b ↦ ⟨-Real.sqrt (max (2 * b) 0) - 1, fun u hu ↦ by
      have hsq_le : max (2 * b) 0 ≤ (-u) ^ 2 := by
        simpa only [← sq, Real.sq_sqrt (le_max_right _ _)] using
          mul_self_le_mul_self (Real.sqrt_nonneg _) (by linarith : Real.sqrt (max (2 * b) 0) ≤ -u)
      nlinarith [le_max_left (2 * b) 0]⟩
  have hmaj : Filter.Tendsto
      (fun u : ℝ ↦ (2 : ℝ) ^ n * ((u ^ 2 / 2) ^ n * Real.exp (-(u ^ 2 / 2))))
      Filter.atBot (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp hsq).const_mul ((2 : ℝ) ^ n)
  have hpow_exp : Filter.Tendsto (fun u : ℝ ↦ u ^ n * Real.exp (-(u ^ 2 / 2)))
      Filter.atBot (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with u hu
    have hu1 : (1 : ℝ) ≤ ‖u‖ := by rw [Real.norm_of_nonpos (by linarith)]; linarith
    have hpow_le : ‖u‖ ^ n ≤ (2 : ℝ) ^ n * (u ^ 2 / 2) ^ n := by
      rw [← mul_pow, show (2 : ℝ) * (u ^ 2 / 2) = ‖u‖ ^ 2 by rw [Real.norm_eq_abs, sq_abs]; ring]
      exact pow_le_pow_left₀ (norm_nonneg u) (by nlinarith) n
    rw [norm_mul, norm_pow, Real.norm_of_nonneg (Real.exp_pos (-(u ^ 2 / 2))).le]
    exact (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le).trans_eq (mul_assoc _ _ _)
  have hpdf : Filter.Tendsto (fun u : ℝ ↦ u ^ n * ProbabilityTheory.gaussianPDFReal 0 1 u)
      Filter.atBot (𝓝 0) := by
    simpa only [mul_zero] using (hpow_exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr
      fun u ↦ by rw [TauCeti.Probability.gaussianPDFReal_zero_one]; ring
  simpa only [zero_div] using
    (hpdf.div ProbabilityTheory.tendsto_gaussianQ_atBot one_ne_zero).congr fun u ↦ by
      dsimp only [Pi.div_apply]; rw [ProbabilityTheory.millsRatio_def, inv_div, mul_div_assoc]

private lemma tendsto_cubic_inv_millsRatio_atBot (a₀ a₁ a₂ a₃ b₀ b₁ b₂ : ℝ) :
    Filter.Tendsto (fun u : ℝ ↦
      a₀ * (ProbabilityTheory.millsRatio u)⁻¹ + a₁ * (u * (ProbabilityTheory.millsRatio u)⁻¹) +
        a₂ * (u ^ 2 * (ProbabilityTheory.millsRatio u)⁻¹) +
        a₃ * (u ^ 3 * (ProbabilityTheory.millsRatio u)⁻¹) +
        b₀ * ((ProbabilityTheory.millsRatio u)⁻¹) ^ 2 +
        b₁ * (u * (ProbabilityTheory.millsRatio u)⁻¹ * (ProbabilityTheory.millsRatio u)⁻¹) +
        b₂ * (u * (ProbabilityTheory.millsRatio u)⁻¹) ^ 2) Filter.atBot (𝓝 0) := by
  have h0 := tendsto_pow_mul_inv_millsRatio_atBot 0
  have h1 := tendsto_pow_mul_inv_millsRatio_atBot 1
  have h2 := tendsto_pow_mul_inv_millsRatio_atBot 2
  have h3 := tendsto_pow_mul_inv_millsRatio_atBot 3
  simp only [pow_zero, one_mul, pow_one] at h0 h1 h2 h3
  simpa only [mul_zero, zero_pow two_ne_zero, add_zero] using
    ((((((h0.const_mul a₀).add (h1.const_mul a₁)).add (h2.const_mul a₂)).add
      (h3.const_mul a₃)).add ((h0.pow 2).const_mul b₀)).add
        ((h1.mul h0).const_mul b₁)).add ((h1.pow 2).const_mul b₂)

private lemma tendsto_bmU_atBot {x₀ t₀ μ₀ σ₀ t : ℝ} (hσ : 0 < σ₀) (ht : t₀ < t) :
    Filter.Tendsto (fun xV ↦ bmRescaledZ x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀))
      Filter.atBot Filter.atBot := by
  rw [show (fun xV ↦ bmRescaledZ x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀)) =
    fun xV ↦ (xV + -(x₀ + μ₀ * (t - t₀))) / σ₀ / Real.sqrt (t - t₀) from
    funext fun xV ↦ by rw [bmRescaledZ_def]; ring]
  exact (((tendsto_id (α := ℝ)).atBot_add tendsto_const_nhds).atBot_div_const hσ).atBot_div_const
    (Real.sqrt_pos.mpr (sub_pos.mpr ht))

private lemma tendsto_gbmU_zero {x₀ t₀ μ₀ σ₀ t : ℝ} (hσ : 0 < σ₀) (ht : t₀ < t) :
    Filter.Tendsto (fun xV ↦ gbmRescaledW x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀))
      (𝓝[>] 0) Filter.atBot := by
  rw [show (fun xV ↦ gbmRescaledW x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀)) =
    fun xV ↦ (Real.log xV + -(Real.log x₀ + μ₀ * (t - t₀))) / σ₀ / Real.sqrt (t - t₀) from
    funext fun xV ↦ by rw [gbmRescaledW_def]; ring]
  exact ((Real.tendsto_log_nhdsGT_zero.atBot_add tendsto_const_nhds).atBot_div_const
    hσ).atBot_div_const (Real.sqrt_pos.mpr (sub_pos.mpr ht))

/-! ### 2. Repaired Shannon Entropy Production Rates (`Eq. Entropy Production 19`–`20`) -/

/-- Exact time derivative of the closed-form BM Shannon differential entropy (`Eq. EP 19`
repaired) for `σ₀ > 0` and `t₀ < t`. -/
theorem hasDerivAt_bmShannonEntropyFormula
    {b₁ x₀ t₀ μ₀ σ₀ xV t : ℝ} (hσ : 0 < σ₀) (ht : t₀ < t) :
    HasDerivAt (fun s ↦ bmShannonEntropyFormula b₁ x₀ t₀ μ₀ σ₀ xV s)
      (exactBMRate x₀ t₀ μ₀ σ₀ xV t) t := by
  let τ := t - t₀; let zV := bmRescaledZ x₀ t₀ μ₀ σ₀ xV t; let z1 := bmZ1 x₀ t₀ μ₀ σ₀ xV t
  let u₀ := zV / Real.sqrt τ; let r := (ProbabilityTheory.millsRatio u₀)⁻¹
  let u : ℝ → ℝ := fun s ↦ bmRescaledZ x₀ t₀ μ₀ σ₀ xV s / Real.sqrt (s - t₀)
  have hτ : 0 < τ := sub_pos.mpr ht; have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hu : HasDerivAt u (-z1 / (2 * τ ^ ((3 : ℝ) / 2))) t := by
    have h0 := hasDerivAt_affine_div_sqrt (a := (xV - x₀) / σ₀) (c := μ₀ / σ₀) ht
    rw [show (fun s ↦ ((xV - x₀) / σ₀ - μ₀ / σ₀ * (s - t₀)) / Real.sqrt (s - t₀)) = u from
      funext fun s ↦ by dsimp only [u]; rw [bmRescaledZ_def]; ring] at h0
    exact h0.congr_deriv (by dsimp only [z1, τ]; rw [bmZ1_def]; ring)
  have hlog_sqrt : HasDerivAt (fun s ↦ Real.log (Real.sqrt (2 * Real.pi * σ₀ ^ 2 * (s - t₀))))
      (1 / (2 * τ)) t := hasDerivAt_log_sqrt_const_mul (by positivity) ht
  have hsum := (((hasDerivAt_const t (b₁ + 1 / 2)).fun_add hlog_sqrt).fun_add
    ((hasDerivAt_log_bmSurvival (u t)).comp t hu)).fun_add
    ((hu.div_const 2).fun_mul ((hasDerivAt_inv_millsRatio (u t)).comp t hu))
  dsimp only [Function.comp_def] at hsum
  rw [show (fun s ↦ b₁ + 1 / 2 + Real.log (Real.sqrt (2 * Real.pi * σ₀ ^ 2 * (s - t₀))) +
      Real.log (bmSurvival (u s)) + (u s / 2) * (ProbabilityTheory.millsRatio (u s))⁻¹) =
      fun s ↦ bmShannonEntropyFormula b₁ x₀ t₀ μ₀ σ₀ xV s from
    funext fun s ↦ (bmShannonEntropyFormula_def b₁ x₀ t₀ μ₀ σ₀ xV s).symm] at hsum
  refine hsum.congr_deriv ?_
  rw [exactBMRate_def]; dsimp only
  rw [rpow_three_halves hτ, rpow_five_halves hτ]; dsimp only [u, u₀, r, zV, z1, τ]
  generalize (ProbabilityTheory.millsRatio
    (bmRescaledZ x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀)))⁻¹ = r₀
  generalize bmZ1 x₀ t₀ μ₀ σ₀ xV t = z1₀; generalize bmRescaledZ x₀ t₀ μ₀ σ₀ xV t = zV₀
  generalize hs_eq : Real.sqrt (t - t₀) = s₀; have hs₀ : s₀ ≠ 0 := hs_eq ▸ hs.ne'
  rw [show t - t₀ = s₀ ^ 2 by rw [← hs_eq, Real.sq_sqrt hτ.le]]; field_simp [hs₀]; ring

/-- Pointwise `deriv` form of the repaired BM Shannon entropy production rate (`Eq. EP 19`
repaired) for `σ₀ > 0` and `t₀ < t`. -/
theorem deriv_bmShannonEntropyFormula {b₁ x₀ t₀ μ₀ σ₀ xV t : ℝ} (hσ : 0 < σ₀) (ht : t₀ < t) :
    deriv (fun s ↦ bmShannonEntropyFormula b₁ x₀ t₀ μ₀ σ₀ xV s) t =
      exactBMRate x₀ t₀ μ₀ σ₀ xV t :=
  (hasDerivAt_bmShannonEntropyFormula hσ ht).deriv

/-- Exact time derivative of the gauged Shannon differential entropy
$b_1 + \mathbb{H}(\Psi_{BM}(\cdot, s))$ of restricted Brownian motion (`Eq. EP 19` repaired). -/
theorem hasDerivAt_shannonDiffEntropy_thresholdBMPDF
    {b₁ x₀ t₀ μ₀ σ₀ xV t : ℝ} (hσ : 0 < σ₀) (ht : t₀ < t) :
    HasDerivAt (fun s ↦ b₁ + InformationTheory.shannonDiffEntropy
        (fun x ↦ thresholdBMPDF x₀ t₀ μ₀ σ₀ xV x s)) (exactBMRate x₀ t₀ μ₀ σ₀ xV t) t :=
  (hasDerivAt_bmShannonEntropyFormula (b₁ := b₁) hσ ht).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun _ hs ↦
      shannonDiffEntropy_thresholdBMPDF b₁ hσ hs)

/-- Pointwise `deriv` form for $b_1 + \mathbb{H}(\Psi_{BM}(\cdot, s))$ (`Eq. EP 19` repaired). -/
theorem deriv_shannonDiffEntropy_thresholdBMPDF
    {b₁ x₀ t₀ μ₀ σ₀ xV t : ℝ} (hσ : 0 < σ₀) (ht : t₀ < t) :
    deriv (fun s ↦ b₁ + InformationTheory.shannonDiffEntropy
      (fun x ↦ thresholdBMPDF x₀ t₀ μ₀ σ₀ xV x s)) t = exactBMRate x₀ t₀ μ₀ σ₀ xV t :=
  (hasDerivAt_shannonDiffEntropy_thresholdBMPDF hσ ht).deriv

/-- Exact time derivative of the closed-form GBM Shannon differential entropy (`Eq. EP 20`
repaired) for `x₀ > 0`, `xV > 0`, `σ₀ > 0`, and `t₀ < t`. -/
theorem hasDerivAt_gbmShannonEntropyFormula
    {d₁ x₀ t₀ μ₀ σ₀ xV t : ℝ} (hx₀ : 0 < x₀) (_hxV : 0 < xV) (hσ : 0 < σ₀) (ht : t₀ < t) :
    HasDerivAt (fun s ↦ gbmShannonEntropyFormula d₁ x₀ t₀ μ₀ σ₀ xV s)
      (exactGBMRate x₀ t₀ μ₀ σ₀ xV t) t := by
  let τ := t - t₀; let wV := gbmRescaledW x₀ t₀ μ₀ σ₀ xV t; let w2 := gbmW2 x₀ t₀ μ₀ σ₀ xV t
  let u₀ := wV / Real.sqrt τ; let r := (ProbabilityTheory.millsRatio u₀)⁻¹
  let u : ℝ → ℝ := fun s ↦ gbmRescaledW x₀ t₀ μ₀ σ₀ xV s / Real.sqrt (s - t₀)
  have hτ : 0 < τ := sub_pos.mpr ht; have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hu : HasDerivAt u (-w2 / (2 * τ ^ ((3 : ℝ) / 2))) t := by
    have h0 := hasDerivAt_affine_div_sqrt (a := (Real.log xV - Real.log x₀) / σ₀)
      (c := μ₀ / σ₀) ht
    rw [show (fun s ↦ ((Real.log xV - Real.log x₀) / σ₀ - μ₀ / σ₀ * (s - t₀)) /
      Real.sqrt (s - t₀)) = u from
      funext fun s ↦ by dsimp only [u]; rw [gbmRescaledW_def]; ring] at h0
    exact h0.congr_deriv (by dsimp only [w2, τ]; rw [gbmW2_def]; ring)
  have hlog_sqrt : HasDerivAt (fun s ↦
      Real.log (Real.sqrt (2 * Real.pi * σ₀ ^ 2 * x₀ ^ 2 * (s - t₀)))) (1 / (2 * τ)) t :=
    hasDerivAt_log_sqrt_const_mul (by positivity) ht
  have hdrift : HasDerivAt (fun s ↦ μ₀ * (s - t₀)) μ₀ t :=
    (((hasDerivAt_id t).sub_const t₀).const_mul μ₀).congr_deriv (mul_one μ₀)
  have hsqrt_term : HasDerivAt (fun s ↦ σ₀ * Real.sqrt (s - t₀))
      (σ₀ * (1 / (2 * Real.sqrt τ))) t := (((Real.hasDerivAt_sqrt hτ.ne').comp t
        ((hasDerivAt_id t).sub_const t₀)).const_mul σ₀).congr_deriv (by ring)
  have hsum := (((((hasDerivAt_const t (d₁ + 1 / 2)).fun_add hlog_sqrt).fun_add hdrift).fun_add
    ((hasDerivAt_log_bmSurvival (u t)).comp t hu)).fun_add
    (((hu.div_const 2).fun_add hsqrt_term).fun_mul ((hasDerivAt_inv_millsRatio (u t)).comp t hu)))
  dsimp only [Function.comp_def] at hsum
  rw [show (fun s ↦ d₁ + 1 / 2 +
      Real.log (Real.sqrt (2 * Real.pi * σ₀ ^ 2 * x₀ ^ 2 * (s - t₀))) + μ₀ * (s - t₀) +
      Real.log (bmSurvival (u s)) +
      (u s / 2 + σ₀ * Real.sqrt (s - t₀)) * (ProbabilityTheory.millsRatio (u s))⁻¹) =
      fun s ↦ gbmShannonEntropyFormula d₁ x₀ t₀ μ₀ σ₀ xV s from
    funext fun s ↦ (gbmShannonEntropyFormula_def d₁ x₀ t₀ μ₀ σ₀ xV s).symm] at hsum
  refine hsum.congr_deriv ?_; rw [exactGBMRate_def]; dsimp only
  rw [rpow_three_halves hτ, rpow_five_halves hτ]; dsimp only [u, u₀, r, wV, w2, τ]
  generalize (ProbabilityTheory.millsRatio
    (gbmRescaledW x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀)))⁻¹ = r₀
  generalize gbmW2 x₀ t₀ μ₀ σ₀ xV t = w2₀; generalize gbmRescaledW x₀ t₀ μ₀ σ₀ xV t = wV₀
  generalize hs_eq : Real.sqrt (t - t₀) = s₀; have hs₀ : s₀ ≠ 0 := hs_eq ▸ hs.ne'
  rw [show t - t₀ = s₀ ^ 2 by rw [← hs_eq, Real.sq_sqrt hτ.le]]; field_simp [hs₀]; ring

/-- Pointwise `deriv` form of the repaired GBM Shannon entropy production rate (`Eq. EP 20`
repaired) for `x₀ > 0`, `xV > 0`, `σ₀ > 0`, and `t₀ < t`. -/
theorem deriv_gbmShannonEntropyFormula {d₁ x₀ t₀ μ₀ σ₀ xV t : ℝ}
    (hx₀ : 0 < x₀) (hxV : 0 < xV) (hσ : 0 < σ₀) (ht : t₀ < t) :
    deriv (fun s ↦ gbmShannonEntropyFormula d₁ x₀ t₀ μ₀ σ₀ xV s) t =
      exactGBMRate x₀ t₀ μ₀ σ₀ xV t :=
  (hasDerivAt_gbmShannonEntropyFormula hx₀ hxV hσ ht).deriv

/-- Exact time derivative of the gauged Shannon differential entropy
$d_1 + \mathbb{H}(\Psi_{GBM}(\cdot, s))$ of restricted geometric Brownian motion (`Eq. EP 20`
repaired). -/
theorem hasDerivAt_shannonDiffEntropy_thresholdGBMPDF {d₁ x₀ t₀ μ₀ σ₀ xV t : ℝ}
    (hx₀ : 0 < x₀) (hxV : 0 < xV) (hσ : 0 < σ₀) (ht : t₀ < t) :
    HasDerivAt (fun s ↦ d₁ + InformationTheory.shannonDiffEntropy
        (fun x ↦ thresholdGBMPDF x₀ t₀ μ₀ σ₀ xV x s)) (exactGBMRate x₀ t₀ μ₀ σ₀ xV t) t :=
  (hasDerivAt_gbmShannonEntropyFormula (d₁ := d₁) hx₀ hxV hσ ht).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun _ hs ↦
      shannonDiffEntropy_thresholdGBMPDF d₁ hx₀ hxV hσ hs)

/-- Pointwise `deriv` form for $d_1 + \mathbb{H}(\Psi_{GBM}(\cdot, s))$ (`Eq. EP 20` repaired). -/
theorem deriv_shannonDiffEntropy_thresholdGBMPDF {d₁ x₀ t₀ μ₀ σ₀ xV t : ℝ}
    (hx₀ : 0 < x₀) (hxV : 0 < xV) (hσ : 0 < σ₀) (ht : t₀ < t) :
    deriv (fun s ↦ d₁ + InformationTheory.shannonDiffEntropy
      (fun x ↦ thresholdGBMPDF x₀ t₀ μ₀ σ₀ xV x s)) t = exactGBMRate x₀ t₀ μ₀ σ₀ xV t :=
  (hasDerivAt_shannonDiffEntropy_thresholdGBMPDF hx₀ hxV hσ ht).deriv

/-! ### 3. Discrepancy 4a: Disproofs of Literal `Eq. Entropy Production 19` and `20` -/

/-- Exact discrepancy between the true BM Shannon entropy production rate and the literal RHS
printed in `Eq. Entropy Production 19` (`apssamp.tex:581`) for `t₀ < t`. -/
theorem exactBMRate_sub_paperBMRateRHS {x₀ t₀ μ₀ σ₀ xV t : ℝ} (ht : t₀ < t) :
    exactBMRate x₀ t₀ μ₀ σ₀ xV t - paperBMRateRHS x₀ t₀ μ₀ σ₀ xV t =
      bmRescaledZ x₀ t₀ μ₀ σ₀ xV t * (ProbabilityTheory.millsRatio
        (bmRescaledZ x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀)))⁻¹ /
        (4 * (t - t₀) ^ ((3 : ℝ) / 2)) := by
  have hτ : 0 < t - t₀ := sub_pos.mpr ht
  rw [exactBMRate_def, paperBMRateRHS_def]; dsimp only
  rw [rpow_three_halves hτ, rpow_five_halves hτ]
  field_simp [hτ.ne', (Real.sqrt_pos.mpr hτ).ne']; ring

/-- General disproof of literal `Eq. Entropy Production 19` (`apssamp.tex:581`) whenever
`σ₀ > 0`, `t₀ < t`, and `bmRescaledZ x₀ t₀ μ₀ σ₀ xV t ≠ 0`. -/
theorem deriv_bmShannonEntropyFormula_ne_paperBMRateRHS
    {b₁ x₀ t₀ μ₀ σ₀ xV t : ℝ} (hσ : 0 < σ₀) (ht : t₀ < t)
    (hz : bmRescaledZ x₀ t₀ μ₀ σ₀ xV t ≠ 0) :
    deriv (fun s ↦ bmShannonEntropyFormula b₁ x₀ t₀ μ₀ σ₀ xV s) t ≠
      paperBMRateRHS x₀ t₀ μ₀ σ₀ xV t := by
  rw [deriv_bmShannonEntropyFormula hσ ht]; intro heq
  have hdiff := exactBMRate_sub_paperBMRateRHS (x₀ := x₀) (t₀ := t₀) (μ₀ := μ₀) (σ₀ := σ₀)
    (xV := xV) ht
  rw [sub_eq_zero.mpr heq] at hdiff; have hτ : 0 < t - t₀ := sub_pos.mpr ht
  have hr := inv_ne_zero (ProbabilityTheory.millsRatio_ne_zero
    (bmRescaledZ x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀)))
  exact absurd hdiff.symm (div_ne_zero (mul_ne_zero hz hr) (by positivity))

/-- Concrete refutation of literal `Eq. Entropy Production 19` at the parameter choice
`x₀ = 2, t₀ = 0, μ₀ = 1 / 10, σ₀ = 3, xV = 1, t = 1` from `Fig_1.0`/`Fig_1.4` (`apssamp.tex:593`).
-/
theorem deriv_bmShannonEntropyFormula_ne_paperBMRateRHS_example (b₁ : ℝ) :
    deriv (fun s ↦ bmShannonEntropyFormula b₁ 2 0 (1 / 10) 3 1 s) 1 ≠
      paperBMRateRHS 2 0 (1 / 10) 3 1 1 :=
  deriv_bmShannonEntropyFormula_ne_paperBMRateRHS (by norm_num) (by norm_num)
    (by rw [bmRescaledZ_def]; norm_num)

/-- General disproof of literal `Eq. Entropy Production 19` in terms of `shannonDiffEntropy` of
`thresholdBMPDF`. -/
theorem deriv_shannonDiffEntropy_thresholdBMPDF_ne_paperBMRateRHS
    {b₁ x₀ t₀ μ₀ σ₀ xV t : ℝ} (hσ : 0 < σ₀) (ht : t₀ < t)
    (hz : bmRescaledZ x₀ t₀ μ₀ σ₀ xV t ≠ 0) :
    deriv (fun s ↦ b₁ + InformationTheory.shannonDiffEntropy
      (fun x ↦ thresholdBMPDF x₀ t₀ μ₀ σ₀ xV x s)) t ≠ paperBMRateRHS x₀ t₀ μ₀ σ₀ xV t := by
  rw [deriv_shannonDiffEntropy_thresholdBMPDF hσ ht,
    ← deriv_bmShannonEntropyFormula (b₁ := b₁) hσ ht]
  exact deriv_bmShannonEntropyFormula_ne_paperBMRateRHS (b₁ := b₁) hσ ht hz

/-- Exact discrepancy between the true GBM Shannon entropy production rate and the literal RHS
printed in `Eq. Entropy Production 20` (`apssamp.tex:583`) for `t₀ < t`. -/
theorem exactGBMRate_sub_paperGBMRateRHS {x₀ t₀ μ₀ σ₀ xV t : ℝ} (ht : t₀ < t) :
    exactGBMRate x₀ t₀ μ₀ σ₀ xV t - paperGBMRateRHS x₀ t₀ μ₀ σ₀ xV t =
      (gbmRescaledW x₀ t₀ μ₀ σ₀ xV t + 2 * σ₀ * (t - t₀)) * (ProbabilityTheory.millsRatio
        (gbmRescaledW x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀)))⁻¹ /
        (4 * (t - t₀) ^ ((3 : ℝ) / 2)) := by
  have hτ : 0 < t - t₀ := sub_pos.mpr ht
  rw [exactGBMRate_def, paperGBMRateRHS_def]; dsimp only
  rw [rpow_three_halves hτ, rpow_five_halves hτ]
  field_simp [hτ.ne', (Real.sqrt_pos.mpr hτ).ne']; ring

/-- General disproof of literal `Eq. Entropy Production 20` (`apssamp.tex:583`) whenever
`x₀ > 0`, `xV > 0`, `σ₀ > 0`, `t₀ < t`, and `w₃ = wV + 2 * σ₀ * (t - t₀) ≠ 0`. -/
theorem deriv_gbmShannonEntropyFormula_ne_paperGBMRateRHS
    {d₁ x₀ t₀ μ₀ σ₀ xV t : ℝ} (hx₀ : 0 < x₀) (hxV : 0 < xV) (hσ : 0 < σ₀) (ht : t₀ < t)
    (hw : gbmRescaledW x₀ t₀ μ₀ σ₀ xV t + 2 * σ₀ * (t - t₀) ≠ 0) :
    deriv (fun s ↦ gbmShannonEntropyFormula d₁ x₀ t₀ μ₀ σ₀ xV s) t ≠
      paperGBMRateRHS x₀ t₀ μ₀ σ₀ xV t := by
  rw [deriv_gbmShannonEntropyFormula hx₀ hxV hσ ht]; intro heq
  have hdiff := exactGBMRate_sub_paperGBMRateRHS (x₀ := x₀) (t₀ := t₀) (μ₀ := μ₀) (σ₀ := σ₀)
    (xV := xV) ht
  rw [sub_eq_zero.mpr heq] at hdiff; have hτ : 0 < t - t₀ := sub_pos.mpr ht
  have hr := inv_ne_zero (ProbabilityTheory.millsRatio_ne_zero
    (gbmRescaledW x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀)))
  exact absurd hdiff.symm (div_ne_zero (mul_ne_zero hw hr) (by positivity))

/-- Concrete refutation of literal `Eq. Entropy Production 20` at the parameter choice
`x₀ = 60, t₀ = 0, μ₀ = 205 / 1000, σ₀ = 8 / 100, xV = 1, t = 1` from `Fig_1.1`/`Fig_1.5`
(`apssamp.tex:601`). -/
theorem deriv_gbmShannonEntropyFormula_ne_paperGBMRateRHS_example (d₁ : ℝ) :
    deriv (fun s ↦ gbmShannonEntropyFormula d₁ 60 0 (205 / 1000) (8 / 100) 1 s) 1 ≠
      paperGBMRateRHS 60 0 (205 / 1000) (8 / 100) 1 1 := by
  refine deriv_gbmShannonEntropyFormula_ne_paperGBMRateRHS
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  have hlog : 0 < Real.log 60 := Real.log_pos (by norm_num)
  rw [gbmRescaledW_def, Real.log_one]; linarith

/-- General disproof of literal `Eq. Entropy Production 20` in terms of `shannonDiffEntropy` of
`thresholdGBMPDF`. -/
theorem deriv_shannonDiffEntropy_thresholdGBMPDF_ne_paperGBMRateRHS
    {d₁ x₀ t₀ μ₀ σ₀ xV t : ℝ} (hx₀ : 0 < x₀) (hxV : 0 < xV) (hσ : 0 < σ₀) (ht : t₀ < t)
    (hw : gbmRescaledW x₀ t₀ μ₀ σ₀ xV t + 2 * σ₀ * (t - t₀) ≠ 0) :
    deriv (fun s ↦ d₁ + InformationTheory.shannonDiffEntropy
      (fun x ↦ thresholdGBMPDF x₀ t₀ μ₀ σ₀ xV x s)) t ≠ paperGBMRateRHS x₀ t₀ μ₀ σ₀ xV t := by
  rw [deriv_shannonDiffEntropy_thresholdGBMPDF hx₀ hxV hσ ht,
    ← deriv_gbmShannonEntropyFormula (d₁ := d₁) hx₀ hxV hσ ht]
  exact deriv_gbmShannonEntropyFormula_ne_paperGBMRateRHS (d₁ := d₁) hx₀ hxV hσ ht hw

/-! ### 4. Threshold-Free Rate Limits (`apssamp.tex:586`) -/

/-- Threshold-free limit ($x_V \to -\infty$) of the exact BM Shannon entropy production rate:
$\frac{d\mathbb{H}_1}{dt}[\Psi_{BM}, t] \to \frac{1}{2(t - t_0)}$ (`apssamp.tex:586`). -/
theorem tendsto_exactBMRate_atBot {x₀ t₀ μ₀ σ₀ t : ℝ} (hσ : 0 < σ₀) (ht : t₀ < t) :
    Filter.Tendsto (fun xV ↦ exactBMRate x₀ t₀ μ₀ σ₀ xV t)
      Filter.atBot (𝓝 ((2 * (t - t₀))⁻¹)) := by
  let τ := t - t₀; let s := Real.sqrt τ; let C := 2 * μ₀ * τ / σ₀
  have hτ : 0 < τ := sub_pos.mpr ht; have hs : 0 < s := Real.sqrt_pos.mpr hτ
  have hlim := (tendsto_const_nhds (x := (2 * τ)⁻¹)).add ((tendsto_cubic_inv_millsRatio_atBot
    (C / (4 * τ * s)) (1 / (4 * τ)) (C / (4 * τ * s)) (1 / (4 * τ))
    0 (-C / (4 * τ * s)) (-1 / (4 * τ))).comp
    (tendsto_bmU_atBot (x₀ := x₀) (t₀ := t₀) (μ₀ := μ₀) (t := t) hσ ht))
  rw [add_zero] at hlim; refine hlim.congr fun xV ↦ ?_
  dsimp only [Function.comp_def]; rw [exactBMRate_def]; dsimp only
  rw [rpow_three_halves hτ, rpow_five_halves hτ]
  generalize (ProbabilityTheory.millsRatio (bmRescaledZ x₀ t₀ μ₀ σ₀ xV t / s))⁻¹ = r₀
  rw [bmZ1_def, bmRescaledZ_def]; dsimp only [τ, s, C]
  generalize hs_eq : Real.sqrt (t - t₀) = s₀; have hs₀ : s₀ ≠ 0 := hs_eq ▸ hs.ne'
  rw [show t - t₀ = s₀ ^ 2 by rw [← hs_eq, Real.sq_sqrt hτ.le]]; field_simp [hσ.ne', hs₀]; ring

/-- Threshold-free limit ($x_V \to 0^+$) of the exact GBM Shannon entropy production rate:
$\frac{d\mathbb{H}_1}{dt}[\Psi_{GBM}, t] \to \frac{1}{2(t - t_0)} + \mu_0$ (`apssamp.tex:586`). -/
theorem tendsto_exactGBMRate_zero
    {x₀ t₀ μ₀ σ₀ t : ℝ} (_hx₀ : 0 < x₀) (hσ : 0 < σ₀) (ht : t₀ < t) :
    Filter.Tendsto (fun xV ↦ exactGBMRate x₀ t₀ μ₀ σ₀ xV t)
      (𝓝[>] 0) (𝓝 ((2 * (t - t₀))⁻¹ + μ₀)) := by
  let τ := t - t₀; let s := Real.sqrt τ; let C := 2 * μ₀ * τ / σ₀; let S := 2 * σ₀ * τ
  have hτ : 0 < τ := sub_pos.mpr ht; have hs : 0 < s := Real.sqrt_pos.mpr hτ
  have hlim := (tendsto_const_nhds (x := (2 * τ)⁻¹ + μ₀)).add ((tendsto_cubic_inv_millsRatio_atBot
    ((C + S) / (4 * τ * s)) (1 / (4 * τ) + C * S / (4 * τ ^ 2))
    ((C + S) / (4 * τ * s)) (1 / (4 * τ))
    (-C * S / (4 * τ ^ 2)) (-(C + S) / (4 * τ * s)) (-1 / (4 * τ))).comp
    (tendsto_gbmU_zero (x₀ := x₀) (t₀ := t₀) (μ₀ := μ₀) (t := t) hσ ht))
  rw [add_zero] at hlim; refine hlim.congr fun xV ↦ ?_
  dsimp only [Function.comp_def]; rw [exactGBMRate_def]; dsimp only
  rw [rpow_three_halves hτ, rpow_five_halves hτ]
  generalize (ProbabilityTheory.millsRatio (gbmRescaledW x₀ t₀ μ₀ σ₀ xV t / s))⁻¹ = r₀
  rw [gbmW2_def, gbmRescaledW_def]; dsimp only [τ, s, C, S]
  generalize hs_eq : Real.sqrt (t - t₀) = s₀; have hs₀ : s₀ ≠ 0 := hs_eq ▸ hs.ne'
  rw [show t - t₀ = s₀ ^ 2 by rw [← hs_eq, Real.sq_sqrt hτ.le]]; field_simp [hσ.ne', hs₀]; ring

/-! ### 5. Discrepancy 4b: Negative-Drift Counterexamples, BM Positivity, and Large-Time Behavior -/

/-- Counterexample refuting unconditional non-negativity of the BM entropy production rate
(`apssamp.tex:605`) under negative drift: at `x₀ = 2, t₀ = 0, μ₀ = -2, σ₀ = 1, xV = 0, t = 1`,
`exactBMRate < 0`. -/
theorem exactBMRate_neg_example : exactBMRate 2 0 (-2) 1 0 1 < 0 := by
  rw [exactBMRate_def]
  simp only [sub_zero, Real.sqrt_one, Real.one_rpow, bmRescaledZ_def, bmZ1_def]
  rw [show (0 - 2 - (-2) * (1 : ℝ)) / 1 = 0 by norm_num, zero_div,
    ProbabilityTheory.millsRatio_zero, ← Real.sqrt_inv, inv_div]
  have hgt : (1 / 2 : ℝ) < Real.sqrt (2 / Real.pi) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num)
      ((lt_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four]))
  norm_num at *; linarith

/-- The literal `Eq. Entropy Production 19` RHS is also strictly negative at the same
negative-drift parameters `x₀ = 2, t₀ = 0, μ₀ = -2, σ₀ = 1, xV = 0, t = 1`. -/
theorem paperBMRateRHS_neg_example : paperBMRateRHS 2 0 (-2) 1 0 1 < 0 := by
  have hdiff := exactBMRate_sub_paperBMRateRHS (x₀ := 2) (t₀ := 0) (μ₀ := -2) (σ₀ := 1)
    (xV := 0) (t := 1) (by norm_num)
  rw [show bmRescaledZ 2 0 (-2) 1 0 1 = 0 by rw [bmRescaledZ_def]; norm_num, zero_mul,
    zero_div, sub_eq_zero] at hdiff
  simpa [hdiff] using exactBMRate_neg_example

/-- Counterexample refuting unconditional non-negativity of the GBM entropy production rate
(`apssamp.tex:605`) under negative drift: at `x₀ = exp 4, t₀ = 0, μ₀ = -2, σ₀ = 1, xV = 1, t = 1`,
`exactGBMRate < 0`. -/
theorem exactGBMRate_neg_example : exactGBMRate (Real.exp 4) 0 (-2) 1 1 1 < 0 := by
  rw [exactGBMRate_def]
  simp only [sub_zero, Real.sqrt_one, Real.one_rpow, gbmRescaledW_def, gbmW2_def, Real.log_one,
    Real.log_exp]
  have hr : 0 < (ProbabilityTheory.millsRatio (-2))⁻¹ :=
    inv_pos.mpr (ProbabilityTheory.millsRatio_pos (-2))
  norm_num; linarith

/-- The literal `Eq. Entropy Production 20` RHS is also strictly negative at the same
negative-drift parameters `x₀ = exp 4, t₀ = 0, μ₀ = -2, σ₀ = 1, xV = 1, t = 1`. -/
theorem paperGBMRateRHS_neg_example :
    paperGBMRateRHS (Real.exp 4) 0 (-2) 1 1 1 < 0 := by
  have hdiff := exactGBMRate_sub_paperGBMRateRHS (x₀ := Real.exp 4) (t₀ := 0) (μ₀ := -2)
    (σ₀ := 1) (xV := 1) (t := 1) (by norm_num)
  rw [show gbmRescaledW (Real.exp 4) 0 (-2) 1 1 1 + 2 * 1 * (1 - 0) = 0 by
    rw [gbmRescaledW_def, Real.log_one, Real.log_exp]; norm_num, zero_mul, zero_div,
    sub_eq_zero] at hdiff
  simpa [hdiff] using exactGBMRate_neg_example

private lemma exactBMRate_eq_factor {x₀ t₀ μ₀ σ₀ xV t : ℝ} (ht : t₀ < t) :
    let τ := t - t₀; let u := bmRescaledZ x₀ t₀ μ₀ σ₀ xV t / Real.sqrt τ
    let v := bmZ1 x₀ t₀ μ₀ σ₀ xV t / Real.sqrt τ; let r := (ProbabilityTheory.millsRatio u)⁻¹
    exactBMRate x₀ t₀ μ₀ σ₀ xV t = (2 + v * r * (1 - u * r + u ^ 2)) / (4 * τ) := by
  have hτ : 0 < t - t₀ := sub_pos.mpr ht
  rw [exactBMRate_def]; dsimp only; rw [rpow_three_halves hτ, rpow_five_halves hτ]
  generalize (ProbabilityTheory.millsRatio
    (bmRescaledZ x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀)))⁻¹ = r₀
  generalize bmZ1 x₀ t₀ μ₀ σ₀ xV t = z1₀; generalize bmRescaledZ x₀ t₀ μ₀ σ₀ xV t = zV₀
  generalize hs_eq : Real.sqrt (t - t₀) = s₀
  have hs₀ : s₀ ≠ 0 := hs_eq ▸ (Real.sqrt_pos.mpr hτ).ne'
  rw [show t - t₀ = s₀ ^ 2 by rw [← hs_eq, Real.sq_sqrt hτ.le]]; field_simp [hs₀]; ring

/-- Positivity of the repaired BM Shannon entropy production rate for all nonnegative drifts
`0 ≤ μ₀`, `0 < σ₀`, and `t₀ < t`. -/
theorem exactBMRate_pos_of_nonneg
    {x₀ t₀ μ₀ σ₀ xV t : ℝ} (hμ : 0 ≤ μ₀) (hσ : 0 < σ₀) (ht : t₀ < t) :
    0 < exactBMRate x₀ t₀ μ₀ σ₀ xV t := by
  let τ := t - t₀; let u := bmRescaledZ x₀ t₀ μ₀ σ₀ xV t / Real.sqrt τ
  let v := bmZ1 x₀ t₀ μ₀ σ₀ xV t / Real.sqrt τ; let r := (ProbabilityTheory.millsRatio u)⁻¹
  have hτ : 0 < τ := sub_pos.mpr ht
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hr : 0 < r := inv_pos.mpr (ProbabilityTheory.millsRatio_pos u)
  have huv : u ≤ v := by
    have hdiff : v - u = 2 * μ₀ * Real.sqrt τ / σ₀ := by
      dsimp only [u, v, τ]; have hs' : Real.sqrt (t - t₀) ≠ 0 := hs.ne'
      rw [bmZ1_def, bmRescaledZ_def]; field_simp [hσ.ne', hs']; rw [Real.sq_sqrt hτ.le]; ring
    linarith [show 0 ≤ 2 * μ₀ * Real.sqrt τ / σ₀ by positivity]
  have hquad : 0 < 1 - u * r + u ^ 2 := by
    by_cases hu : u ≤ 0
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hu hr.le, sq_nonneg u]
    · have hg := (div_lt_iff₀ (by positivity : 0 < u ^ 2 + 1)).mp
        (ProbabilityTheory.div_add_one_lt_millsRatio u)
      have hur : u * r < u ^ 2 + 1 := by
        dsimp only [r]; rw [← div_eq_mul_inv]
        exact (div_lt_iff₀ (ProbabilityTheory.millsRatio_pos u)).mpr (by linarith)
      linarith
  rw [exactBMRate_eq_factor ht]; refine div_pos ?_ (by positivity)
  by_cases hv : 0 ≤ v
  · exact add_pos_of_pos_of_nonneg two_pos (mul_nonneg (mul_nonneg hv hr.le) hquad.le)
  · have hu_neg : u < 0 := lt_of_le_of_lt huv (lt_of_not_ge hv)
    have hvr : u * r * (1 - u * r + u ^ 2) ≤ v * r * (1 - u * r + u ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right huv hr.le) hquad.le
    suffices h : 0 < 2 + u * r * (1 - u * r + u ^ 2) by linarith
    let s := -u; let D := 1 + s ^ 2 / 2 + s ^ 4 / 8
    have hs_pos : 0 < s := neg_pos.mpr hu_neg
    have hD_pos : 0 < D := by dsimp only [D]; positivity
    have hsp_inv : (Real.sqrt (2 * Real.pi))⁻¹ < 2 / 5 := by
      have hlb : (5 : ℝ) / 2 < Real.sqrt (2 * Real.pi) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_d2])
      have hsp : 0 < Real.sqrt (2 * Real.pi) := by positivity
      nlinarith [inv_pos.mpr hsp, inv_mul_cancel₀ hsp.ne']
    have hexp_ub : Real.exp (-(s ^ 2 / 2)) ≤ D⁻¹ := by
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ s ^ 2 / 2) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at hsum
      rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) hD_pos]
      dsimp only [D]; linarith [show (s ^ 2 / 2) ^ 2 / 2 = s ^ 4 / 8 by ring]
    have hQ_r : r < 2 * ProbabilityTheory.gaussianPDFReal 0 1 u := by
      dsimp only [r]; rw [ProbabilityTheory.millsRatio_def, inv_div,
        div_lt_iff₀ (ProbabilityTheory.gaussianQ_pos u)]
      linarith [mul_lt_mul_of_pos_left (ProbabilityTheory.half_lt_gaussianQ_of_neg hu_neg)
        (ProbabilityTheory.gaussianPDFReal_pos 0 1 u one_ne_zero)]
    have hpdf : ProbabilityTheory.gaussianPDFReal 0 1 u < 2 / 5 * D⁻¹ := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one,
        show u ^ 2 / 2 = s ^ 2 / 2 by dsimp only [s]; ring]
      exact (mul_lt_mul_of_pos_right hsp_inv (Real.exp_pos _)).trans_le (by linarith)
    have hr_ub : r < 4 / (5 * D) := by
      have h2 : r < 2 * (2 / 5 * D⁻¹) := hQ_r.trans (by linarith)
      rwa [show 2 * (2 / 5 * D⁻¹) = 4 / (5 * D) by field_simp [hD_pos.ne']; ring] at h2
    have h2 : s * r * (1 + s * r + s ^ 2) <
        s * (4 / (5 * D)) * (1 + s * (4 / (5 * D)) + s ^ 2) :=
      mul_lt_mul' (mul_le_mul_of_nonneg_left hr_ub.le hs_pos.le) (by nlinarith)
        (by positivity) (mul_pos hs_pos (by positivity))
    have hid : 32 * (2 * 25 * D ^ 2 - (20 * s * D * (1 + s ^ 2) + 16 * s ^ 2)) =
        (5 * s ^ 4 - 8 * s ^ 3) ^ 2 + (10 * s ^ 3 - 20 * s ^ 2) ^ 2 + 36 * s ^ 6 +
          (20 * s ^ 2 - 24 * s) ^ 2 + (16 * s - 20) ^ 2 + 256 * s ^ 2 + 1200 := by
      dsimp only [D]; ring
    have hlt2 : s * (4 / (5 * D)) * (1 + s * (4 / (5 * D)) + s ^ 2) < 2 := by
      rw [show s * (4 / (5 * D)) * (1 + s * (4 / (5 * D)) + s ^ 2) =
        (20 * s * D * (1 + s ^ 2) + 16 * s ^ 2) / (25 * D ^ 2) by
        field_simp [hD_pos.ne']; ring, div_lt_iff₀ (by positivity)]
      linarith [sq_nonneg (5 * s ^ 4 - 8 * s ^ 3), sq_nonneg (10 * s ^ 3 - 20 * s ^ 2),
        sq_nonneg (s ^ 3), sq_nonneg (20 * s ^ 2 - 24 * s), sq_nonneg (16 * s - 20), sq_nonneg s]
    nlinarith [show u * r * (1 - u * r + u ^ 2) = -(s * r * (1 + s * r + s ^ 2)) by
      dsimp only [s]; ring]

/-- Large-time $O(\tau^{-1})$ asymptotic for nonnegative-drift BM:
$\tau \cdot \frac{d\mathbb{H}_1}{dt}[\Psi_{BM}, t_0 + \tau] \to 1 / 2$ as $\tau \to +\infty$. -/
theorem tendsto_mul_exactBMRate_atTop_of_nonneg
    {x₀ t₀ μ₀ σ₀ xV : ℝ} (hμ : 0 ≤ μ₀) (hσ : 0 < σ₀) :
    Filter.Tendsto (fun τ ↦ τ * exactBMRate x₀ t₀ μ₀ σ₀ xV (t₀ + τ))
      Filter.atTop (𝓝 (1 / 2)) := by
  let u : ℝ → ℝ := fun τ ↦ bmRescaledZ x₀ t₀ μ₀ σ₀ xV (t₀ + τ) / Real.sqrt τ
  let v : ℝ → ℝ := fun τ ↦ bmZ1 x₀ t₀ μ₀ σ₀ xV (t₀ + τ) / Real.sqrt τ
  let r : ℝ → ℝ := fun τ ↦ (ProbabilityTheory.millsRatio (u τ))⁻¹
  have hev : ∀ᶠ τ : ℝ in Filter.atTop, τ * exactBMRate x₀ t₀ μ₀ σ₀ xV (t₀ + τ) =
      1 / 2 + (1 / 4) * v τ * r τ * (1 - u τ * r τ + u τ ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    have hf := exactBMRate_eq_factor (x₀ := x₀) (t₀ := t₀) (μ₀ := μ₀) (σ₀ := σ₀)
      (xV := xV) (t := t₀ + τ) (lt_add_of_pos_right t₀ hτ)
    rw [add_sub_cancel_left] at hf; dsimp only at hf; dsimp only [u, v, r]
    rw [hf]; field_simp [hτ.ne']; ring
  refine Filter.Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  rcases hμ.eq_or_lt with rfl | hμ_pos
  · have hdiv0 := tendsto_div_sqrt_atTop ((xV - x₀) / σ₀)
    have hu0 : Filter.Tendsto u Filter.atTop (𝓝 0) :=
      hdiv0.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun τ _ ↦ by
        dsimp only [u]; rw [bmRescaledZ_def, add_sub_cancel_left, zero_mul, sub_zero, div_div,
          mul_comm σ₀, ← div_div])
    have hv0 : Filter.Tendsto v Filter.atTop (𝓝 0) :=
      hdiv0.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun τ _ ↦ by
        dsimp only [v]; rw [bmZ1_def, add_sub_cancel_left, zero_mul, add_zero, div_div,
          mul_comm σ₀, ← div_div])
    have hr0 : Filter.Tendsto r Filter.atTop (𝓝 (ProbabilityTheory.millsRatio 0)⁻¹) :=
      ((ProbabilityTheory.continuous_millsRatio.continuousAt.inv₀
        (ProbabilityTheory.millsRatio_ne_zero 0)).tendsto).comp hu0
    have htail : Filter.Tendsto (fun τ ↦ (1 / 4) * v τ * r τ * (1 - u τ * r τ + u τ ^ 2))
        Filter.atTop (𝓝 0) := by
      simpa using (((tendsto_const_nhds (x := (1 / 4 : ℝ))).mul hv0).mul hr0).mul
        ((tendsto_const_nhds (x := (1 : ℝ)).sub (hu0.mul hr0)).add (hu0.pow 2))
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add htail
  · have hu_bot : Filter.Tendsto u Filter.atTop Filter.atBot :=
      (tendsto_div_sqrt_sub_mul_sqrt_atBot ((xV - x₀) / σ₀) (div_pos hμ_pos hσ)).congr'
        (eventually_gt_atTop (0 : ℝ) |>.mono fun τ hτ ↦ by
          dsimp only [u]; rw [bmRescaledZ_def, add_sub_cancel_left]
          field_simp [hσ.ne', (Real.sqrt_pos.mpr hτ).ne']; rw [Real.sq_sqrt hτ.le]; ring)
    have h0 := (((tendsto_cubic_inv_millsRatio_atBot 0 (-1) 0 (-1) 0 0 1).comp hu_bot).add
      (((tendsto_const_nhds (x := 2 * (xV - x₀))).div_atTop
        (tendsto_const_mul_sqrt_atTop hσ)).mul
        ((tendsto_cubic_inv_millsRatio_atBot 1 0 1 0 0 (-1) 0).comp hu_bot))).const_mul
      (1 / 4 : ℝ)
    simp only [add_zero, mul_zero] at h0
    have htail : Filter.Tendsto (fun τ ↦ (1 / 4) * v τ * r τ * (1 - u τ * r τ + u τ ^ 2))
        Filter.atTop (𝓝 0) :=
      h0.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun τ hτ ↦ by
        dsimp only [Function.comp_def, r]
        rw [show v τ = -u τ + 2 * (xV - x₀) / (σ₀ * Real.sqrt τ) by
          dsimp only [u, v]; rw [bmZ1_def, bmRescaledZ_def, add_sub_cancel_left]
          field_simp [hσ.ne', (Real.sqrt_pos.mpr hτ).ne']; ring]; ring)
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add htail

/-- Corollary of `tendsto_mul_exactBMRate_atTop_of_nonneg`: for nonnegative drift, the BM
Shannon entropy production rate decays to `0` as $\tau \to +\infty$. -/
theorem tendsto_exactBMRate_atTop_of_nonneg {x₀ t₀ μ₀ σ₀ xV : ℝ} (hμ : 0 ≤ μ₀) (hσ : 0 < σ₀) :
    Filter.Tendsto (fun τ ↦ exactBMRate x₀ t₀ μ₀ σ₀ xV (t₀ + τ)) Filter.atTop (𝓝 0) := by
  have hprod := (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul
    (tendsto_mul_exactBMRate_atTop_of_nonneg (x₀ := x₀) (t₀ := t₀) (xV := xV) hμ hσ)
  rw [zero_mul] at hprod
  exact hprod.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun τ hτ ↦ by
    rw [← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul])

/-- Large-time $\Theta(1)$ asymptotic for positive-drift GBM (`apssamp.tex:605`): for `0 < μ₀`,
`0 < σ₀`, `0 < x₀`, `0 < xV`, `exactGBMRate x₀ t₀ μ₀ σ₀ xV (t₀ + τ) → μ₀` as `τ → +∞`
(contrasting with the $O(\tau^{-1})$ claim at `apssamp.tex:605`). -/
theorem tendsto_exactGBMRate_atTop_of_pos
    {x₀ t₀ μ₀ σ₀ xV : ℝ} (_hx₀ : 0 < x₀) (_hxV : 0 < xV) (hμ : 0 < μ₀) (hσ : 0 < σ₀) :
    Filter.Tendsto (fun τ ↦ exactGBMRate x₀ t₀ μ₀ σ₀ xV (t₀ + τ)) Filter.atTop (𝓝 μ₀) := by
  let L := Real.log xV - Real.log x₀
  let u : ℝ → ℝ := fun τ ↦ gbmRescaledW x₀ t₀ μ₀ σ₀ xV (t₀ + τ) / Real.sqrt τ
  let r : ℝ → ℝ := fun τ ↦ (ProbabilityTheory.millsRatio (u τ))⁻¹
  let a₂ : ℝ → ℝ := fun τ ↦ gbmW2 x₀ t₀ μ₀ σ₀ xV (t₀ + τ) / τ
  let a₃ : ℝ → ℝ := fun τ ↦ (gbmRescaledW x₀ t₀ μ₀ σ₀ xV (t₀ + τ) + 2 * σ₀ * τ) / τ
  let a₄ : ℝ → ℝ :=
    fun τ ↦ (gbmW2 x₀ t₀ μ₀ σ₀ xV (t₀ + τ) + 2 * σ₀ * τ) / (4 * τ * Real.sqrt τ)
  have hu_bot : Filter.Tendsto u Filter.atTop Filter.atBot :=
    (tendsto_div_sqrt_sub_mul_sqrt_atBot (L / σ₀) (div_pos hμ hσ)).congr'
      (eventually_gt_atTop (0 : ℝ) |>.mono fun τ hτ ↦ by
        dsimp only [u, L]; rw [gbmRescaledW_def, add_sub_cancel_left]
        field_simp [hσ.ne', (Real.sqrt_pos.mpr hτ).ne']; rw [Real.sq_sqrt hτ.le]; ring)
  have hr0 := (tendsto_pow_mul_inv_millsRatio_atBot 0).comp hu_bot
  have hr1 := (tendsto_pow_mul_inv_millsRatio_atBot 1).comp hu_bot
  simp only [Function.comp_def, pow_zero, one_mul, pow_one] at hr0 hr1
  have ha₂ : Filter.Tendsto a₂ Filter.atTop (𝓝 (μ₀ / σ₀)) := by
    simpa only [zero_add] using (((tendsto_const_nhds (x := L / σ₀)).div_atTop tendsto_id).add
      (tendsto_const_nhds (x := μ₀ / σ₀))).congr' (eventually_gt_atTop (0 : ℝ)
        |>.mono fun τ hτ ↦ by
        dsimp only [a₂, L, id]; rw [gbmW2_def, add_sub_cancel_left]; field_simp [hσ.ne', hτ.ne'])
  have ha₃ : Filter.Tendsto a₃ Filter.atTop (𝓝 ((2 * σ₀ ^ 2 - μ₀) / σ₀)) := by
    simpa only [zero_add] using (((tendsto_const_nhds (x := L / σ₀)).div_atTop tendsto_id).add
      (tendsto_const_nhds (x := (2 * σ₀ ^ 2 - μ₀) / σ₀))).congr' (eventually_gt_atTop (0 : ℝ)
        |>.mono fun τ hτ ↦ by
          dsimp only [a₃, L, id]; rw [gbmRescaledW_def, add_sub_cancel_left]
          field_simp [hσ.ne', hτ.ne']; ring)
  have ha₄ : Filter.Tendsto a₄ Filter.atTop (𝓝 0) := by
    have hmul_top : Filter.Tendsto (fun τ : ℝ ↦ τ * Real.sqrt τ) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨max b 1, fun τ hτ ↦ by
        have h1 : 1 ≤ Real.sqrt τ := Real.le_sqrt_of_sq_le (by linarith [le_max_right b 1])
        nlinarith [le_max_left b 1, le_max_right b 1]⟩
    simpa only [add_zero] using (((tendsto_const_nhds (x := L / (4 * σ₀))).div_atTop hmul_top).add
      (tendsto_div_sqrt_atTop ((2 * σ₀ ^ 2 + μ₀) / (4 * σ₀)))).congr'
        (eventually_gt_atTop (0 : ℝ) |>.mono fun τ hτ ↦ by
          dsimp only [a₄, L]; rw [gbmW2_def, add_sub_cancel_left]
          field_simp [hσ.ne', hτ.ne', (Real.sqrt_pos.mpr hτ).ne']; ring)
  have hhalf : Filter.Tendsto (fun τ : ℝ ↦ (2 * τ)⁻¹) Filter.atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b / 2, fun _ hτ ↦ by linarith⟩)
  have hsum := (((hhalf.add (tendsto_const_nhds (x := μ₀))).add (ha₄.mul hr0)).sub
    (((ha₂.mul ha₃).div_const 4).mul (hr0.pow 2))).add (((ha₂.mul ha₃).div_const 4).mul hr1)
  simp only [zero_add, add_zero, sub_zero, mul_zero, zero_pow two_ne_zero] at hsum
  refine hsum.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun τ hτ ↦ ?_)
  dsimp only; rw [exactGBMRate_def, add_sub_cancel_left]; dsimp only
  rw [rpow_three_halves hτ, rpow_five_halves hτ]; dsimp only [a₂, a₃, a₄, u, r]
  generalize (ProbabilityTheory.millsRatio
    (gbmRescaledW x₀ t₀ μ₀ σ₀ xV (t₀ + τ) / Real.sqrt τ))⁻¹ = r₀
  generalize gbmW2 x₀ t₀ μ₀ σ₀ xV (t₀ + τ) = w2₀
  generalize gbmRescaledW x₀ t₀ μ₀ σ₀ xV (t₀ + τ) = wV₀
  generalize hs_eq : Real.sqrt τ = s₀; have hs₀ : s₀ ≠ 0 := hs_eq ▸ (Real.sqrt_pos.mpr hτ).ne'
  rw [show τ = s₀ ^ 2 by rw [← hs_eq, Real.sq_sqrt hτ.le]]; field_simp [hs₀]

/-- For positive-drift GBM (`μ₀ > 0`), `exactGBMRate` remains bounded away from zero
(specifically `> μ₀ / 2`) for all sufficiently large times $\tau$. -/
theorem eventually_pos_exactGBMRate_atTop_of_pos
    {x₀ t₀ μ₀ σ₀ xV : ℝ} (hx₀ : 0 < x₀) (hxV : 0 < xV) (hμ : 0 < μ₀) (hσ : 0 < σ₀) :
    ∀ᶠ τ in Filter.atTop, μ₀ / 2 < exactGBMRate x₀ t₀ μ₀ σ₀ xV (t₀ + τ) :=
  (tendsto_exactGBMRate_atTop_of_pos hx₀ hxV hμ hσ).eventually (Ioi_mem_nhds (half_lt_self hμ))

end Papers.arxiv_2410_01387
