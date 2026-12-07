module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Starnes, Guannan Zhang, Viktor
   Reshniak, Clayton Webster, "Anisotropic Gaussian Smoothing for Gradient-based Optimization",
   arXiv:2411.11747, https://arxiv.org/abs/2411.11747. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.SilverStepsize
public import Papers.arxiv_2411_11747.Adam
public import Papers.arxiv_2411_11747.GaussianDifferentiation
public import Papers.arxiv_2411_11747.GaussianMoments
public import Papers.arxiv_2411_11747.SmoothingProperties
public import Papers.arxiv_2411_11747.StochasticGradientDescent

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import PaperLib.Probability.StochasticApproximation.StepSize
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Convergence Analysis of Anisotropic Gaussian Smoothing Adam (AGS-Adam)

Non-asymptotic finite-horizon convergence rate (Theorem D.2), almost-sure `o(1 / ∑ η_t)` rate
(Theorem D.3), Lemma 21 trajectory limit criterion, almost-sure and `L^2` stationary-point
convergence (Theorem 5.1), `gradSq`-bound direct formulations, and a non-quadratic 2D
intended-domain non-vacuity witness for Anisotropic Gaussian Smoothing Adam (AGS-Adam).

## Main declarations

* `Papers.arxiv_2411_11747.agsadam_weighted_sum_le`,
  `Papers.arxiv_2411_11747.agsadam_rate`: finite-horizon weighted expected squared smoothed
  gradient bound and best-iterate convergence rate.
* `Papers.arxiv_2411_11747.not_summable_of_not_summable_div_sum_range`,
  `Papers.arxiv_2411_11747.agsadam_almost_sure_rate`,
  `Papers.arxiv_2411_11747.agsadam_almost_sure_rate_of_gradSq_le`: almost-sure summability of
  weighted squared smoothed gradients and `o(1 / ∑ η_t)` minimum rate.
* `Papers.arxiv_2411_11747.tendsto_zero_of_summable_mul_sq_of_abs_sub_le`: elementary
  down-crossing proof of Lemma 21 of He et al. (2023).
* `Papers.arxiv_2411_11747.agsadam_convergence`,
  `Papers.arxiv_2411_11747.agsadam_convergence_of_gradSq_le`,
  `Papers.arxiv_2411_11747.agsadam_convergence_of_norm_sub_le`,
  `Papers.arxiv_2411_11747.agsadam_convergence_of_finAvg_smooth`: almost-sure and expected
  stationary-point convergence `‖∇ f(x_t)‖^2 → 0`.
* `Papers.arxiv_2411_11747.agsadam_witness`: complete non-quadratic asymmetric Huber
  intended-domain witness on `EuclideanSpace ℝ (Fin 2)` invoking `agsadam_convergence`.

## Source correspondence

From `main.tex` (`arXiv:2411.11747v1`), Section 5 and Appendix D:

* Theorem D.2 (`main.tex:1854`): `agsadam_weighted_sum_le`, `agsadam_rate`.
* Theorem D.3 (`main.tex:2152`): `agsadam_almost_sure_rate`,
  `agsadam_almost_sure_rate_of_gradSq_le`.
* Theorem 5.1 (`main.tex:574`): `tendsto_zero_of_summable_mul_sq_of_abs_sub_le`,
  `agsadam_convergence`, `agsadam_convergence_of_gradSq_le`,
  `agsadam_convergence_of_norm_sub_le`, `agsadam_convergence_of_finAvg_smooth`, `agsadam_witness`.

## Formalization Notes

* In Theorem D.2 (`main.tex:1854-1877`), `C_1` is printed with `- ∑_{t=1}^T B(Σ_t, Σ_{t-1})` instead
  of `+ ∑_{t=1}^T B(Σ_t, Σ_{t-1})` (refuted by `agsadam_c1_sign_counterexample` in
  `ErrataCounterexamples.lean`), and `C_3` replaces the `M * M_tilde * β / √eps` term from the
  proof with `M^2 * L * M_tilde / eps` (and writes `C_0^2 / C_0^2` in place of `C̃_0^2 / C_0^2`).
  Here `C_1` carries `+ ∑ B` and `C_3` carries `2 * M^2 * L + M * √eps * M_tilde` in the
  numerator, proved directly via AM–GM without needing a `C̃_0^2 / C_0^2` factor. A further
  counterexample for `M ≥ 𝔼[‖∇ f_k‖²]` lives in `ErrataCounterexamples.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_11747

section AdamRate

variable {d K : ℕ}

private lemma prod_Ico_le_pow {beta : ℕ → ℝ} {betaMax : ℝ}
    (hbeta : ∀ t, 0 ≤ beta t ∧ beta t ≤ betaMax) {a b : ℕ} :
    ∏ j ∈ Finset.Ico a b, beta j ≤ betaMax ^ (b - a) := by
  have h1 : ∏ j ∈ Finset.Ico a b, beta j ≤ ∏ _j ∈ Finset.Ico a b, betaMax := by
    gcongr with j
    · exact fun i _ ↦ (hbeta i).1
    · exact (hbeta j).2
  simpa [Finset.prod_const, Nat.card_Ico] using h1

private lemma prod_Ico_mul_beta_eq {beta : ℕ → ℝ} {i t : ℕ} (hit : i ≤ t) :
    (∏ j ∈ Finset.Ico (i + 1) (t + 1), beta j) * beta i = ∏ j ∈ Finset.Ico i (t + 1), beta j := by
  have hmem : i ∈ Finset.Ico i (t + 1) := Finset.left_mem_Ico.2 (by omega)
  have hsdiff : Finset.Ico i (t + 1) \ {i} = Finset.Ico (i + 1) (t + 1) := by
    ext j; simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_singleton]; omega
  rw [Finset.prod_eq_mul_prod_sdiff_singleton i beta (fun h ↦ absurd hmem h), hsdiff, mul_comm]

/-- Finite-horizon weighted expected squared smoothed gradient bound for AGS-Adam: for any
horizon `T : ℕ`, `∑ t ∈ Finset.range T, eta t * 𝔼[‖∇ f_{S t}(x_t)‖^2] ≤
  C1 + C2 * ∑ t ∈ Finset.range T, eta t * (1 - theta t) + C3 * ∑ t ∈ Finset.range T, eta t ^ 2`,
where `C1` carries `+ ∑ B (S0 (t + 1)) (S0 t)` and `C3` carries
`(2 * M^2 * L + M * √eps * M_tilde) * √(M^2 + eps) / (eps * (1 - betaMax)^2)`. -/
theorem agsadam_weighted_sum_le (hK : 1 ≤ K) {L M eps betaMax C0 Ctilde0 M_tilde : ℝ}
    (heps : 0 < eps) (hbetaMax_lt : betaMax < 1) (hC0 : 0 < C0) (hC0_le : C0 ≤ Ctilde0)
    (hM_tilde : 0 ≤ M_tilde)
    {f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ k : Fin K, ∀ x, HasGradientAt (f k) (gradf k x) x)
    (hfBar : TauCeti.HasLipschitzGrad L
      (fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y)
      (fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y))
    {fStar : ℝ} (hfStar : ∀ x, fStar ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, f k x)
    (hM : ∀ k x, ‖gradf k x‖ ≤ M)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (beta : ℕ → ℝ) (hbeta : ∀ t, 0 ≤ beta t ∧ beta t ≤ betaMax)
    (theta : ℕ → ℝ) (htheta : ∀ t, 0 ≤ theta t ∧ theta t ≤ 1)
    (eta alpha : ℕ → ℝ) (heta_nn : ∀ t, 0 ≤ eta t) (halpha_anti : Antitone alpha)
    (heta_alpha : ∀ t, C0 * alpha t ≤ eta t ∧ eta t ≤ Ctilde0 * alpha t)
    (x0 : EuclideanSpace ℝ (Fin d))
    (B : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (hB : let S0 : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
      let fBar := fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y
      ∀ s t x, |gaussianSmooth (S0 s) fBar x - gaussianSmooth (S0 t) fBar x| ≤
        B (S0 s) (S0 t))
    (B_tilde : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (hB_tilde : let gradfBar := fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y
      ∀ S₁ S₂ x, ‖gaussianSmoothGrad S₁ gradfBar x - gaussianSmoothGrad S₂ gradfBar x‖ ≤
        B_tilde S₁ S₂)
    (hB_tilde_le : ∀ t, B_tilde (S (t + 1)) (S t) ≤ M_tilde * eta t)
    (T : ℕ) :
    let P := unifSampleMeasure K hK
    let st := agsadamIter S f beta theta eps eta x0
    let S0 : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
    let fBar := fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y
    let gradfBar := fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y
    let C1 := (Real.sqrt (M ^ 2 + eps) / (1 - betaMax)) *
      ((fBar x0 - fStar) + ∑ t ∈ Finset.range T, B (S0 (t + 1)) (S0 t))
    let C2 := (Real.sqrt (d : ℝ) * M ^ 4 * Ctilde0 * Real.sqrt (M ^ 2 + eps)) /
      (eps ^ ((3 : ℝ) / 2) * C0 * (1 - betaMax) ^ 2)
    let C3 := ((2 * M ^ 2 * L + M * Real.sqrt eps * M_tilde) * Real.sqrt (M ^ 2 + eps)) /
      (eps * (1 - betaMax) ^ 2)
    ∑ t ∈ Finset.range T, eta t * ∫ ω, ‖gaussianSmoothGrad (S t) gradfBar (st ω t).x‖ ^ 2 ∂P ≤
      C1 + C2 * ∑ t ∈ Finset.range T, eta t * (1 - theta t) +
        C3 * ∑ t ∈ Finset.range T, eta t ^ 2 := by
  intro P st S0 fBar gradfBar C1 C2 C3
  have hbeta_one : ∀ t, 0 ≤ beta t ∧ beta t ≤ 1 := fun t ↦
    ⟨(hbeta t).1, (hbeta t).2.trans hbetaMax_lt.le⟩
  have hbetaMax_nn : 0 ≤ betaMax := (hbeta 0).1.trans (hbeta 0).2
  have h1b_pos : 0 < 1 - betaMax := sub_pos.2 hbetaMax_lt
  have hM_nn : 0 ≤ M := (norm_nonneg (gradf ⟨0, hK⟩ x0)).trans (hM ⟨0, hK⟩ x0)
  have hL_nn : 0 ≤ L := hfBar.nonneg
  have hsqrt_pos : 0 < Real.sqrt (M ^ 2 + eps) := Real.sqrt_pos.2 (by positivity)
  have heps_sqrt_pos : 0 < Real.sqrt eps := Real.sqrt_pos.2 heps
  have hm_bd : ∀ n ω, ‖(st ω n).m‖ ≤ M := fun n ω ↦
    agsadamIter_m_norm_le hf hM hM_nn S beta theta hbeta_one eps eta x0 ω n
  have hv_bd : ∀ n ω j, 0 ≤ (st ω n).v j ∧ (st ω n).v j ≤ M ^ 2 := fun n ω j ↦
    agsadamIter_v_bounds hf hM S beta theta htheta eps eta x0 ω n j
  have hu_sq_bd : ∀ n ω, ‖adamDir (st ω n).m (st ω n).v eps‖ ^ 2 ≤ M ^ 2 / eps := fun n ω ↦ by
    have hnorm := (norm_adamDir_le (st ω n).m (st ω n).v heps (fun j ↦ (hv_bd n ω j).1)).trans
      (div_le_div_of_nonneg_right (hm_bd n ω) heps_sqrt_pos.le)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rwa [div_pow, Real.sq_sqrt heps.le] at hsq
  have hint_pref : ∀ (n : ℕ) (ψ : AgsAdamState d → ℝ),
      Integrable (fun ω ↦ ψ (st ω n)) P := fun n ψ ↦ by
    obtain ⟨g, hg⟩ := agsadamIter_prefix S f beta theta eps eta x0 n
    exact integrable_of_prefix_fun hK n _ ⟨fun p ↦ ψ (g p), fun ω ↦ congrArg ψ (hg ω)⟩
  have hu_int_bd : ∀ n, ∫ ω, ‖adamDir (st ω n).m (st ω n).v eps‖ ^ 2 ∂P ≤ M ^ 2 / eps := fun n ↦ by
    have hmono := integral_mono (hint_pref n fun s ↦ ‖adamDir s.m s.v eps‖ ^ 2)
      (integrable_const (M ^ 2 / eps)) (hu_sq_bd n)
    rwa [integral_const, probReal_univ, one_smul] at hmono
  have hstep_desc : ∀ t : ℕ,
      ∫ ω, gaussianSmooth (S t) fBar (st ω (t + 1)).x ∂P ≤
        ∫ ω, gaussianSmooth (S t) fBar (st ω t).x ∂P -
          eta t * agsadamTheta hK S f gradf beta theta eps eta x0 (t + 1) +
          (L * eta t ^ 2 / 2) * (M ^ 2 / eps) := fun t ↦ by
    have hS_smooth := gaussianSmooth_hasLipschitzGrad hfBar (S t)
    have hpt : ∀ ω, gaussianSmooth (S t) fBar (st ω (t + 1)).x ≤
        gaussianSmooth (S t) fBar (st ω t).x -
          eta t * ⟪gaussianSmoothGrad (S t) gradfBar (st ω t).x,
            adamDir (st ω (t + 1)).m (st ω (t + 1)).v eps⟫ +
          (L * eta t ^ 2 / 2) * (M ^ 2 / eps) := fun ω ↦ by
      have hdesc := hS_smooth.apply_le_add_inner_add_div_norm_sq (st ω t).x (st ω (t + 1)).x
      have hdiff : (st ω (t + 1)).x - (st ω t).x =
          (-eta t) • adamDir (st ω (t + 1)).m (st ω (t + 1)).v eps := by
        dsimp only [st]; rw [agsadamIter_succ_x, neg_smul]; abel
      change gaussianSmooth (S t) fBar (st ω (t + 1)).x ≤
        gaussianSmooth (S t) fBar (st ω t).x +
          ⟪gaussianSmoothGrad (S t) gradfBar (st ω t).x, (st ω (t + 1)).x - (st ω t).x⟫ +
          L / 2 * ‖(st ω (t + 1)).x - (st ω t).x‖ ^ 2 at hdesc
      rw [hdiff, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (heta_nn t), mul_pow] at hdesc
      have hquad : (L / 2) * (eta t ^ 2 * ‖adamDir (st ω (t + 1)).m (st ω (t + 1)).v eps‖ ^ 2) ≤
          (L * eta t ^ 2 / 2) * (M ^ 2 / eps) := by
        have h1 : (L / 2) * (eta t ^ 2 * ‖adamDir (st ω (t + 1)).m (st ω (t + 1)).v eps‖ ^ 2) =
            (L * eta t ^ 2 / 2) * ‖adamDir (st ω (t + 1)).m (st ω (t + 1)).v eps‖ ^ 2 := by ring
        rw [h1]
        exact mul_le_mul_of_nonneg_left (hu_sq_bd (t + 1) ω) (by positivity)
      linarith
    obtain ⟨g0, hg0⟩ := agsadamIter_prefix S f beta theta eps eta x0 t
    obtain ⟨g1, hg1⟩ := agsadamIter_prefix S f beta theta eps eta x0 (t + 1)
    have hinner_int : Integrable (fun ω ↦ ⟪gaussianSmoothGrad (S t) gradfBar (st ω t).x,
        adamDir (st ω (t + 1)).m (st ω (t + 1)).v eps⟫) P :=
      integrable_of_prefix_fun hK (t + 1) _
        ⟨fun p ↦ ⟪gaussianSmoothGrad (S t) gradfBar
            (g0 fun i : Fin t ↦ p ⟨i.1, Nat.lt_succ_of_lt i.2⟩).x,
            adamDir (g1 p).m (g1 p).v eps⟫,
          fun ω ↦ by dsimp only [st]; rw [hg0 ω, hg1 ω]⟩
    have hf_int : Integrable (fun ω ↦ gaussianSmooth (S t) fBar (st ω t).x) P :=
      hint_pref t fun s ↦ gaussianSmooth (S t) fBar s.x
    have hsub_int : Integrable (fun ω ↦ gaussianSmooth (S t) fBar (st ω t).x -
        eta t * ⟪gaussianSmoothGrad (S t) gradfBar (st ω t).x,
          adamDir (st ω (t + 1)).m (st ω (t + 1)).v eps⟫) P :=
      hf_int.sub (hinner_int.const_mul (eta t))
    have hmono := integral_mono (hint_pref (t + 1) fun s ↦ gaussianSmooth (S t) fBar s.x)
      (hsub_int.add (integrable_const ((L * eta t ^ 2 / 2) * (M ^ 2 / eps)))) hpt
    have heq_rhs : (∫ ω, (gaussianSmooth (S t) fBar (st ω t).x -
        eta t * ⟪gaussianSmoothGrad (S t) gradfBar (st ω t).x,
          adamDir (st ω (t + 1)).m (st ω (t + 1)).v eps⟫ +
        (L * eta t ^ 2 / 2) * (M ^ 2 / eps)) ∂P) =
        ∫ ω, gaussianSmooth (S t) fBar (st ω t).x ∂P -
          eta t * agsadamTheta hK S f gradf beta theta eps eta x0 (t + 1) +
          (L * eta t ^ 2 / 2) * (M ^ 2 / eps) := by
      rw [integral_add hsub_int (integrable_const _),
        integral_sub hf_int (hinner_int.const_mul (eta t)),
        integral_const_mul, integral_const, probReal_univ, one_smul]
      rw [agsadamTheta_succ]
    exact hmono.trans_eq heq_rhs
  have htheta_lower : ∀ t : ℕ,
      ((1 - betaMax) / Real.sqrt (M ^ 2 + eps)) *
          (∫ ω, ‖gaussianSmoothGrad (S t) gradfBar (st ω t).x‖ ^ 2 ∂P) -
        (L * M ^ 2 / eps) * ∑ i ∈ Finset.range t, betaMax ^ (t - i) * eta i -
        (Real.sqrt (d : ℝ) * M ^ 4 / eps ^ ((3 : ℝ) / 2)) *
          ∑ i ∈ Finset.range (t + 1), betaMax ^ (t - i) * (1 - theta i) -
        (M * M_tilde / Real.sqrt eps) * ∑ i ∈ Finset.range t, betaMax ^ (t - i) * eta i ≤
        agsadamTheta hK S f gradf beta theta eps eta x0 (t + 1) := fun t ↦ by
    have hlow := agsadam_inner_prod_lower_bound hK heps hf hfBar hM S beta hbeta_one theta htheta
      eta heta_nn x0 B_tilde hB_tilde t
    dsimp only at hlow
    let D := agsadamD hK L M S f gradf beta theta eps eta x0
    have hD_mid : ((1 - betaMax) / Real.sqrt (M ^ 2 + eps)) *
          (∫ ω, ‖gaussianSmoothGrad (S t) gradfBar (st ω t).x‖ ^ 2 ∂P) ≤
        ∑ i ∈ Finset.range (t + 1), (∏ j ∈ Finset.Ico (i + 1) (t + 1), beta j) *
          (((1 - beta i) / Real.sqrt (M ^ 2 + eps)) *
            (∫ ω, ‖gaussianSmoothGrad (S i) gradfBar (st ω i).x‖ ^ 2 ∂P)) := by
      have hterm_nn : ∀ i : ℕ, 0 ≤ (∏ j ∈ Finset.Ico (i + 1) (t + 1), beta j) *
          (((1 - beta i) / Real.sqrt (M ^ 2 + eps)) *
            (∫ ω, ‖gaussianSmoothGrad (S i) gradfBar (st ω i).x‖ ^ 2 ∂P)) := fun i ↦
        mul_nonneg (Finset.prod_nonneg fun j _ ↦ (hbeta j).1)
          (mul_nonneg (div_nonneg (sub_nonneg.2 (hbeta_one i).2) hsqrt_pos.le)
            (integral_nonneg fun ω ↦ sq_nonneg _))
      have hsingle := Finset.single_le_sum (fun i _ ↦ hterm_nn i) (Finset.self_mem_range_succ t)
      simp only [Finset.Ico_self, Finset.prod_empty, one_mul] at hsingle
      have hb_le : (1 - betaMax) / Real.sqrt (M ^ 2 + eps) ≤
          (1 - beta t) / Real.sqrt (M ^ 2 + eps) :=
        div_le_div_of_nonneg_right (sub_le_sub_left (hbeta t).2 1) hsqrt_pos.le
      exact (mul_le_mul_of_nonneg_right hb_le (integral_nonneg fun ω ↦ sq_nonneg _)).trans hsingle
    have hD_mom : -(L * M ^ 2 / eps) * ∑ i ∈ Finset.range t, betaMax ^ (t - i) * eta i ≤
        ∑ i ∈ Finset.range (t + 1), (∏ j ∈ Finset.Ico (i + 1) (t + 1), beta j) *
          ((-L) * beta i * (if i = 0 then (0 : ℝ) else eta (i - 1)) *
            (∫ ω, ‖adamDir (st ω i).m (st ω i).v eps‖ ^ 2 ∂P)) := by
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, mul_zero, zero_mul, add_zero]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_lt : k < t := Finset.mem_range.1 hk
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_one_sub_one]
      have hprod_eq : (∏ j ∈ Finset.Ico (k + 1 + 1) (t + 1), beta j) * beta (k + 1) =
          ∏ j ∈ Finset.Ico (k + 1) (t + 1), beta j := prod_Ico_mul_beta_eq hk_lt
      have hprod_bd : ∏ j ∈ Finset.Ico (k + 1) (t + 1), beta j ≤ betaMax ^ (t - k) := by
        simpa [show t + 1 - (k + 1) = t - k by omega] using
          prod_Ico_le_pow hbeta (a := k + 1) (b := t + 1)
      have h_eq : (∏ j ∈ Finset.Ico (k + 1 + 1) (t + 1), beta j) *
            ((-L) * beta (k + 1) * eta k *
              ∫ ω, ‖adamDir (st ω (k + 1)).m (st ω (k + 1)).v eps‖ ^ 2 ∂P) =
          -((∏ j ∈ Finset.Ico (k + 1) (t + 1), beta j) *
            (L * eta k * ∫ ω, ‖adamDir (st ω (k + 1)).m (st ω (k + 1)).v eps‖ ^ 2 ∂P)) := by
        rw [← hprod_eq]; ring
      rw [h_eq]
      have hpos_bd : (∏ j ∈ Finset.Ico (k + 1) (t + 1), beta j) *
            (L * eta k * ∫ ω, ‖adamDir (st ω (k + 1)).m (st ω (k + 1)).v eps‖ ^ 2 ∂P) ≤
          (L * M ^ 2 / eps) * (betaMax ^ (t - k) * eta k) := by
        have hinner : L * eta k * ∫ ω, ‖adamDir (st ω (k + 1)).m (st ω (k + 1)).v eps‖ ^ 2 ∂P ≤
            L * eta k * (M ^ 2 / eps) :=
          mul_le_mul_of_nonneg_left (hu_int_bd (k + 1)) (mul_nonneg hL_nn (heta_nn k))
        calc (∏ j ∈ Finset.Ico (k + 1) (t + 1), beta j) *
              (L * eta k * ∫ ω, ‖adamDir (st ω (k + 1)).m (st ω (k + 1)).v eps‖ ^ 2 ∂P)
            ≤ betaMax ^ (t - k) * (L * eta k * (M ^ 2 / eps)) :=
              mul_le_mul hprod_bd hinner
                (mul_nonneg (mul_nonneg hL_nn (heta_nn k)) (integral_nonneg fun _ ↦ sq_nonneg _))
                (pow_nonneg hbetaMax_nn _)
          _ = (L * M ^ 2 / eps) * (betaMax ^ (t - k) * eta k) := by ring
      linarith
    have hD_th : -(Real.sqrt (d : ℝ) * M ^ 4 / eps ^ ((3 : ℝ) / 2)) *
          ∑ i ∈ Finset.range (t + 1), betaMax ^ (t - i) * (1 - theta i) ≤
        ∑ i ∈ Finset.range (t + 1), (∏ j ∈ Finset.Ico (i + 1) (t + 1), beta j) *
          (-(Real.sqrt (d : ℝ) * M ^ 4 / eps ^ ((3 : ℝ) / 2) * (1 - theta i))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hit : i ≤ t := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hprod_bd : ∏ j ∈ Finset.Ico (i + 1) (t + 1), beta j ≤ betaMax ^ (t - i) := by
        simpa [show t + 1 - (i + 1) = t - i by omega] using
          prod_Ico_le_pow hbeta (a := i + 1) (b := t + 1)
      have hc_nn : 0 ≤ Real.sqrt (d : ℝ) * M ^ 4 / eps ^ ((3 : ℝ) / 2) := by positivity
      have hw_nn : 0 ≤ 1 - theta i := sub_nonneg.2 (htheta i).2
      have hpos : (∏ j ∈ Finset.Ico (i + 1) (t + 1), beta j) *
            (Real.sqrt (d : ℝ) * M ^ 4 / eps ^ ((3 : ℝ) / 2) * (1 - theta i)) ≤
          betaMax ^ (t - i) * (Real.sqrt (d : ℝ) * M ^ 4 / eps ^ ((3 : ℝ) / 2) * (1 - theta i)) :=
        mul_le_mul_of_nonneg_right hprod_bd (mul_nonneg hc_nn hw_nn)
      linarith
    have hD_split : ∑ i ∈ Finset.range (t + 1), (∏ j ∈ Finset.Ico (i + 1) (t + 1), beta j) * D i =
        (∑ i ∈ Finset.range (t + 1), (∏ j ∈ Finset.Ico (i + 1) (t + 1), beta j) *
          ((-L) * beta i * (if i = 0 then (0 : ℝ) else eta (i - 1)) *
            (∫ ω, ‖adamDir (st ω i).m (st ω i).v eps‖ ^ 2 ∂P))) +
        (∑ i ∈ Finset.range (t + 1), (∏ j ∈ Finset.Ico (i + 1) (t + 1), beta j) *
          (((1 - beta i) / Real.sqrt (M ^ 2 + eps)) *
            (∫ ω, ‖gaussianSmoothGrad (S i) gradfBar (st ω i).x‖ ^ 2 ∂P))) +
        (∑ i ∈ Finset.range (t + 1), (∏ j ∈ Finset.Ico (i + 1) (t + 1), beta j) *
          (-(Real.sqrt (d : ℝ) * M ^ 4 / eps ^ ((3 : ℝ) / 2) * (1 - theta i)))) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [D, st, P, gradfBar]
      rw [agsadamD_def]
      ring
    have hBt_bd : (M / Real.sqrt eps) * ∑ i ∈ Finset.range t,
          (∏ j ∈ Finset.Ico (i + 1) (t + 1), beta j) * B_tilde (S (i + 1)) (S i) ≤
        (M * M_tilde / Real.sqrt eps) * ∑ i ∈ Finset.range t, betaMax ^ (t - i) * eta i := by
      have hterm : ∑ i ∈ Finset.range t,
            (∏ j ∈ Finset.Ico (i + 1) (t + 1), beta j) * B_tilde (S (i + 1)) (S i) ≤
          ∑ i ∈ Finset.range t, betaMax ^ (t - i) * (M_tilde * eta i) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hit : i < t := Finset.mem_range.1 hi
        have hprod_bd : ∏ j ∈ Finset.Ico (i + 1) (t + 1), beta j ≤ betaMax ^ (t - i) := by
          simpa [show t + 1 - (i + 1) = t - i by omega] using
            prod_Ico_le_pow hbeta (a := i + 1) (b := t + 1)
        have hBnn : 0 ≤ B_tilde (S (i + 1)) (S i) :=
          (norm_nonneg _).trans (hB_tilde (S (i + 1)) (S i) x0)
        exact mul_le_mul hprod_bd (hB_tilde_le i) hBnn (pow_nonneg hbetaMax_nn _)
      calc (M / Real.sqrt eps) * ∑ i ∈ Finset.range t,
            (∏ j ∈ Finset.Ico (i + 1) (t + 1), beta j) * B_tilde (S (i + 1)) (S i)
          ≤ (M / Real.sqrt eps) * ∑ i ∈ Finset.range t, betaMax ^ (t - i) * (M_tilde * eta i) :=
            mul_le_mul_of_nonneg_left hterm (div_nonneg hM_nn heps_sqrt_pos.le)
        _ = (M * M_tilde / Real.sqrt eps) * ∑ i ∈ Finset.range t, betaMax ^ (t - i) * eta i := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith [hlow, hD_split, hD_mid, hD_mom, hD_th, hBt_bd]
  have hstep_comb : ∀ t : ℕ,
      ((1 - betaMax) / Real.sqrt (M ^ 2 + eps)) *
          (eta t * ∫ ω, ‖gaussianSmoothGrad (S t) gradfBar (st ω t).x‖ ^ 2 ∂P) ≤
        (∫ ω, gaussianSmooth (S0 t) fBar (st ω t).x ∂P -
          ∫ ω, gaussianSmooth (S0 (t + 1)) fBar (st ω (t + 1)).x ∂P) +
        B (S0 (t + 1)) (S0 t) +
        (L * M ^ 2 / eps) * (eta t * ∑ i ∈ Finset.range t, betaMax ^ (t - i) * eta i) +
        (L * M ^ 2 / (2 * eps)) * eta t ^ 2 +
        (Real.sqrt (d : ℝ) * M ^ 4 / eps ^ ((3 : ℝ) / 2)) *
          (eta t * ∑ i ∈ Finset.range (t + 1), betaMax ^ (t - i) * (1 - theta i)) +
        (M * M_tilde / Real.sqrt eps) *
          (eta t * ∑ i ∈ Finset.range t, betaMax ^ (t - i) * eta i) := fun t ↦ by
    have hsw : ∫ ω, gaussianSmooth (S0 (t + 1)) fBar (st ω t).x ∂P ≤
        ∫ ω, gaussianSmooth (S0 t) fBar (st ω t).x ∂P + B (S0 (t + 1)) (S0 t) := by
      have hf0_int := hint_pref t fun s ↦ gaussianSmooth (S0 t) fBar s.x
      have hmono : ∫ ω, gaussianSmooth (S0 (t + 1)) fBar (st ω t).x ∂P ≤
          ∫ ω, (gaussianSmooth (S0 t) fBar (st ω t).x + B (S0 (t + 1)) (S0 t)) ∂P :=
        integral_mono (hint_pref t fun s ↦ gaussianSmooth (S0 (t + 1)) fBar s.x)
          (hf0_int.add (integrable_const (B (S0 (t + 1)) (S0 t)))) fun ω ↦ by
          dsimp only
          linarith [(le_abs_self _).trans (hB (t + 1) t (st ω t).x)]
      rwa [integral_add hf0_int (integrable_const _), integral_const, probReal_univ,
        one_smul] at hmono
    have hS0_succ : S0 (t + 1) = S t := rfl
    have hdesc := hstep_desc t
    rw [← hS0_succ] at hdesc
    have hquad_eq : L * eta t ^ 2 / 2 * (M ^ 2 / eps) = (L * M ^ 2 / (2 * eps)) * eta t ^ 2 := by
      ring
    rw [hquad_eq] at hdesc
    have hmul_th := mul_le_mul_of_nonneg_left (htheta_lower t) (heta_nn t)
    have hmul_th_eq : eta t *
        ((1 - betaMax) / Real.sqrt (M ^ 2 + eps) *
            ∫ ω, ‖gaussianSmoothGrad (S t) gradfBar (st ω t).x‖ ^ 2 ∂P -
          L * M ^ 2 / eps * ∑ i ∈ Finset.range t, betaMax ^ (t - i) * eta i -
          Real.sqrt (d : ℝ) * M ^ 4 / eps ^ ((3 : ℝ) / 2) *
            ∑ i ∈ Finset.range (t + 1), betaMax ^ (t - i) * (1 - theta i) -
          M * M_tilde / Real.sqrt eps * ∑ i ∈ Finset.range t, betaMax ^ (t - i) * eta i) =
        ((1 - betaMax) / Real.sqrt (M ^ 2 + eps)) *
            (eta t * ∫ ω, ‖gaussianSmoothGrad (S t) gradfBar (st ω t).x‖ ^ 2 ∂P) -
          (L * M ^ 2 / eps) * (eta t * ∑ i ∈ Finset.range t, betaMax ^ (t - i) * eta i) -
          (Real.sqrt (d : ℝ) * M ^ 4 / eps ^ ((3 : ℝ) / 2)) *
            (eta t * ∑ i ∈ Finset.range (t + 1), betaMax ^ (t - i) * (1 - theta i)) -
          (M * M_tilde / Real.sqrt eps) *
            (eta t * ∑ i ∈ Finset.range t, betaMax ^ (t - i) * eta i) := by ring
    rw [hmul_th_eq] at hmul_th
    linarith
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hstep_comb t
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [Finset.sum_range_sub' (fun t ↦ ∫ ω, gaussianSmooth (S0 t) fBar (st ω t).x ∂P) T] at hsum
  have h0 : ∫ ω, gaussianSmooth (S0 0) fBar (st ω 0).x ∂P = fBar x0 := by
    have hfn : (fun ω ↦ gaussianSmooth (S0 0) fBar (st ω 0).x) = fun _ ↦ fBar x0 := by
      ext ω; dsimp only [st]; rw [agsadamIter_zero_x]; exact gaussianSmooth_zero_matrix fBar x0
    rw [hfn, integral_const, probReal_univ, one_smul]
  have hT_ge : fStar ≤ ∫ ω, gaussianSmooth (S0 T) fBar (st ω T).x ∂P := by
    have hpt : ∀ ω, fStar ≤ gaussianSmooth (S0 T) fBar (st ω T).x := fun ω ↦ by
      rw [← gaussianSmooth_const (S0 T) fStar (st ω T).x,
        gaussianSmooth_eq_integral_gaussianWeightMeasure,
        gaussianSmooth_eq_integral_gaussianWeightMeasure]
      exact integral_mono (integrable_const fStar)
        (integrable_gaussianWeight_of_mul_exp_neg_norm_sq
          (integrable_gaussianSmooth_of_hasLipschitzGrad hfBar (S0 T) (st ω T).x))
        fun u ↦ hfStar _
    have h1 := integral_mono (integrable_const fStar)
      (hint_pref T fun s ↦ gaussianSmooth (S0 T) fBar s.x) hpt
    rwa [integral_const, probReal_univ, one_smul] at h1
  have hdsum1 := sum_eta_mul_geom_sum_lt_le hbetaMax_nn hbetaMax_lt (eta := eta) T
  have hdsum2 := sum_eta_mul_geom_sum_le_of_antitone hbetaMax_nn hbetaMax_lt hC0 hC0_le heta_nn
    halpha_anti heta_alpha (fun t ↦ sub_nonneg.2 (htheta t).2) T
  have hcoef1 : (L * M ^ 2 / eps) * (betaMax / (1 - betaMax)) + L * M ^ 2 / (2 * eps) ≤
      (2 * L * M ^ 2 / eps) / (1 - betaMax) := by
    have hgeom_bd : betaMax / (1 - betaMax) + 1 / 2 ≤ 2 / (1 - betaMax) := by
      rw [div_add_div _ _ h1b_pos.ne' (by norm_num : (2 : ℝ) ≠ 0),
        div_le_div_iff₀ (mul_pos h1b_pos zero_lt_two) h1b_pos]
      nlinarith
    have hrew : (L * M ^ 2 / eps) * (betaMax / (1 - betaMax)) + L * M ^ 2 / (2 * eps) =
        (L * M ^ 2 / eps) * (betaMax / (1 - betaMax) + 1 / 2) := by ring
    have hrew2 : (L * M ^ 2 / eps) * (2 / (1 - betaMax)) =
        (2 * L * M ^ 2 / eps) / (1 - betaMax) := by ring
    rw [hrew, ← hrew2]
    exact mul_le_mul_of_nonneg_left hgeom_bd (by positivity)
  have hcoef2 : (M * M_tilde / Real.sqrt eps) * (betaMax / (1 - betaMax)) ≤
      (M * M_tilde / Real.sqrt eps) / (1 - betaMax) := by
    have hgeom_bd : betaMax / (1 - betaMax) ≤ 1 / (1 - betaMax) :=
      div_le_div_of_nonneg_right hbetaMax_lt.le h1b_pos.le
    calc (M * M_tilde / Real.sqrt eps) * (betaMax / (1 - betaMax))
        ≤ (M * M_tilde / Real.sqrt eps) * (1 / (1 - betaMax)) :=
          mul_le_mul_of_nonneg_left hgeom_bd (by positivity)
      _ = (M * M_tilde / Real.sqrt eps) / (1 - betaMax) := by ring
  have hsum_bd : ((1 - betaMax) / Real.sqrt (M ^ 2 + eps)) *
        ∑ t ∈ Finset.range T, eta t * ∫ ω, ‖gaussianSmoothGrad (S t) gradfBar (st ω t).x‖ ^ 2 ∂P ≤
      ((fBar x0 - fStar) + ∑ t ∈ Finset.range T, B (S0 (t + 1)) (S0 t)) +
      (Real.sqrt (d : ℝ) * M ^ 4 * Ctilde0 / (eps ^ ((3 : ℝ) / 2) * C0 * (1 - betaMax))) *
        ∑ t ∈ Finset.range T, eta t * (1 - theta t) +
      ((2 * L * M ^ 2 / eps + M * M_tilde / Real.sqrt eps) / (1 - betaMax)) *
        ∑ t ∈ Finset.range T, eta t ^ 2 := by
    have hη_sq_nn : 0 ≤ ∑ t ∈ Finset.range T, eta t ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hT_sub : ∫ ω, gaussianSmooth (S0 0) fBar (st ω 0).x ∂P -
        ∫ ω, gaussianSmooth (S0 T) fBar (st ω T).x ∂P ≤ fBar x0 - fStar := by linarith [h0, hT_ge]
    have h1 := mul_le_mul_of_nonneg_left hdsum1 (by positivity : 0 ≤ L * M ^ 2 / eps)
    have h2 := mul_le_mul_of_nonneg_left hdsum2
      (by positivity : 0 ≤ Real.sqrt (d : ℝ) * M ^ 4 / eps ^ ((3 : ℝ) / 2))
    have h3 := mul_le_mul_of_nonneg_left hdsum1 (by positivity : 0 ≤ M * M_tilde / Real.sqrt eps)
    have h4 := mul_le_mul_of_nonneg_right hcoef1 hη_sq_nn
    have h5 := mul_le_mul_of_nonneg_right hcoef2 hη_sq_nn
    have heq_th : (Real.sqrt (d : ℝ) * M ^ 4 / eps ^ ((3 : ℝ) / 2)) *
          (Ctilde0 / (C0 * (1 - betaMax)) * ∑ i ∈ Finset.range T, eta i * (1 - theta i)) =
        (Real.sqrt (d : ℝ) * M ^ 4 * Ctilde0 / (eps ^ ((3 : ℝ) / 2) * C0 * (1 - betaMax))) *
          ∑ i ∈ Finset.range T, eta i * (1 - theta i) := by
      have heps_rpow_ne : eps ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos heps _).ne'
      field_simp [heps_rpow_ne, hC0.ne', h1b_pos.ne']
    rw [heq_th] at h2
    have heq_η : ((2 * L * M ^ 2 / eps) / (1 - betaMax)) * ∑ t ∈ Finset.range T, eta t ^ 2 +
          ((M * M_tilde / Real.sqrt eps) / (1 - betaMax)) * ∑ t ∈ Finset.range T, eta t ^ 2 =
        ((2 * L * M ^ 2 / eps + M * M_tilde / Real.sqrt eps) / (1 - betaMax)) *
          ∑ t ∈ Finset.range T, eta t ^ 2 := by ring
    linarith
  have hmul_scale := mul_le_mul_of_nonneg_left hsum_bd
    (by positivity : 0 ≤ Real.sqrt (M ^ 2 + eps) / (1 - betaMax))
  have hcancel : (Real.sqrt (M ^ 2 + eps) / (1 - betaMax)) *
      ((1 - betaMax) / Real.sqrt (M ^ 2 + eps)) = 1 := by
    field_simp [hsqrt_pos.ne', h1b_pos.ne']
  rw [← mul_assoc, hcancel, one_mul] at hmul_scale
  refine hmul_scale.trans_eq ?_
  dsimp only [C1, C2, C3]
  have heps_rpow_ne : eps ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos heps _).ne'
  have heq1 : (Real.sqrt (M ^ 2 + eps) / (1 - betaMax)) *
        ((Real.sqrt (d : ℝ) * M ^ 4 * Ctilde0) / (eps ^ ((3 : ℝ) / 2) * C0 * (1 - betaMax))) =
      C2 := by
    dsimp only [C2]
    field_simp [heps_rpow_ne, hC0.ne', h1b_pos.ne']
  have heq2 : (Real.sqrt (M ^ 2 + eps) / (1 - betaMax)) *
        ((2 * L * M ^ 2 / eps + M * M_tilde / Real.sqrt eps) / (1 - betaMax)) =
      C3 := by
    dsimp only [C3]
    have hinner : 2 * L * M ^ 2 / eps + M * M_tilde / Real.sqrt eps =
        (2 * M ^ 2 * L + M * Real.sqrt eps * M_tilde) / eps := by
      have hrt : M * M_tilde / Real.sqrt eps = M * Real.sqrt eps * M_tilde / eps := by
        rw [div_eq_div_iff heps_sqrt_pos.ne' heps.ne']
        have hsq : Real.sqrt eps * Real.sqrt eps = eps := Real.mul_self_sqrt heps.le
        linear_combination M * M_tilde * hsq.symm
      rw [hrt]
      ring
    rw [hinner]
    field_simp [heps.ne', h1b_pos.ne']
  rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, heq1, heq2]

/-- Non-asymptotic best-iterate convergence rate for AGS-Adam: dividing
`agsadam_weighted_sum_le` by `∑ t ∈ Finset.range T, eta t > 0` yields an iterate `t < T`
satisfying the stated convergence bound. -/
theorem agsadam_rate (hK : 1 ≤ K) {L M eps betaMax C0 Ctilde0 M_tilde : ℝ}
    (heps : 0 < eps) (hbetaMax_lt : betaMax < 1) (hC0 : 0 < C0) (hC0_le : C0 ≤ Ctilde0)
    (hM_tilde : 0 ≤ M_tilde)
    {f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ k : Fin K, ∀ x, HasGradientAt (f k) (gradf k x) x)
    (hfBar : TauCeti.HasLipschitzGrad L
      (fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y)
      (fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y))
    {fStar : ℝ} (hfStar : ∀ x, fStar ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, f k x)
    (hM : ∀ k x, ‖gradf k x‖ ≤ M)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (beta : ℕ → ℝ) (hbeta : ∀ t, 0 ≤ beta t ∧ beta t ≤ betaMax)
    (theta : ℕ → ℝ) (htheta : ∀ t, 0 ≤ theta t ∧ theta t ≤ 1)
    (eta alpha : ℕ → ℝ) (heta_nn : ∀ t, 0 ≤ eta t) (halpha_anti : Antitone alpha)
    (heta_alpha : ∀ t, C0 * alpha t ≤ eta t ∧ eta t ≤ Ctilde0 * alpha t)
    (x0 : EuclideanSpace ℝ (Fin d))
    (B : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (hB : let S0 : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
      let fBar := fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y
      ∀ s t x, |gaussianSmooth (S0 s) fBar x - gaussianSmooth (S0 t) fBar x| ≤
        B (S0 s) (S0 t))
    (B_tilde : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (hB_tilde : let gradfBar := fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y
      ∀ S₁ S₂ x, ‖gaussianSmoothGrad S₁ gradfBar x - gaussianSmoothGrad S₂ gradfBar x‖ ≤
        B_tilde S₁ S₂)
    (hB_tilde_le : ∀ t, B_tilde (S (t + 1)) (S t) ≤ M_tilde * eta t)
    {T : ℕ} (hT : 0 < T) (heta_sum : 0 < ∑ t ∈ Finset.range T, eta t) :
    let P := unifSampleMeasure K hK
    let st := agsadamIter S f beta theta eps eta x0
    let S0 : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
    let fBar := fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y
    let gradfBar := fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y
    let C1 := (Real.sqrt (M ^ 2 + eps) / (1 - betaMax)) *
      ((fBar x0 - fStar) + ∑ t ∈ Finset.range T, B (S0 (t + 1)) (S0 t))
    let C2 := (Real.sqrt (d : ℝ) * M ^ 4 * Ctilde0 * Real.sqrt (M ^ 2 + eps)) /
      (eps ^ ((3 : ℝ) / 2) * C0 * (1 - betaMax) ^ 2)
    let C3 := ((2 * M ^ 2 * L + M * Real.sqrt eps * M_tilde) * Real.sqrt (M ^ 2 + eps)) /
      (eps * (1 - betaMax) ^ 2)
    ∃ t < T, ∫ ω, ‖gaussianSmoothGrad (S t) gradfBar (st ω t).x‖ ^ 2 ∂P ≤
      (C1 + C2 * ∑ t ∈ Finset.range T, eta t * (1 - theta t) +
        C3 * ∑ t ∈ Finset.range T, eta t ^ 2) / ∑ t ∈ Finset.range T, eta t := by
  intro P st S0 fBar gradfBar C1 C2 C3
  let phi : ℕ → ℝ := fun t ↦ ∫ ω, ‖gaussianSmoothGrad (S t) gradfBar (st ω t).x‖ ^ 2 ∂P
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    Finset.exists_min_image (Finset.range T) phi ⟨0, Finset.mem_range.2 hT⟩
  have hmul : (∑ t ∈ Finset.range T, eta t) * phi t₀ ≤ ∑ t ∈ Finset.range T, eta t * phi t := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left (ht₀_min t ht) (heta_nn t)
  have hsum := agsadam_weighted_sum_le hK heps hbetaMax_lt hC0 hC0_le hM_tilde hf hfBar hfStar hM
    S beta hbeta theta htheta eta alpha heta_nn halpha_anti heta_alpha x0 B hB B_tilde hB_tilde
    hB_tilde_le T
  have hdiv := div_le_div_of_nonneg_right (hmul.trans hsum) heta_sum.le
  rw [mul_div_cancel_left₀ _ heta_sum.ne'] at hdiv
  exact ⟨t₀, Finset.mem_range.1 ht₀_mem, hdiv⟩

end AdamRate

section AlmostSureRate

variable {d K : ℕ}

/-- Divergence of `∑ t, eta t / ∑_{i < t} eta i` implies divergence of `∑ t, eta t` when
`0 < eta 0` and `0 ≤ eta t`. -/
theorem not_summable_of_not_summable_div_sum_range {eta : ℕ → ℝ} (heta0 : 0 < eta 0)
    (heta_nn : ∀ t, 0 ≤ eta t)
    (hdiv : ¬ Summable (fun t ↦ eta t / ∑ i ∈ Finset.range t, eta i)) :
    ¬ Summable eta := by
  intro hs
  apply hdiv
  refine Summable.of_nonneg_of_le
    (fun t ↦ div_nonneg (heta_nn t) (Finset.sum_nonneg fun i _ ↦ heta_nn i))
    (fun t ↦ ?_) (hs.mul_left (eta 0)⁻¹)
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp only [Finset.range_zero, Finset.sum_empty, div_zero]
    positivity
  · have hge : eta 0 ≤ ∑ i ∈ Finset.range t, eta i :=
      Finset.single_le_sum (fun i _ ↦ heta_nn i) (Finset.mem_range.2 ht)
    rw [div_eq_mul_inv, mul_comm (eta 0)⁻¹]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ heta0 hge) (heta_nn t)

private lemma isLittleO_inv_sum_of_summable_mul {eta a : ℕ → ℝ}
    (heta_nn : ∀ t, 0 ≤ eta t) (ha_nn : ∀ t, 0 ≤ a t)
    (hnsum : ¬ Summable eta) (hsum : Summable (fun t ↦ eta t * a t)) :
    Tendsto (fun T ↦ (∑ t ∈ Finset.range (T + 1), eta t) *
        (Finset.range (T + 1)).inf' (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero T)) a)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hprod_nn : ∀ t, 0 ≤ eta t * a t := fun t ↦ mul_nonneg (heta_nn t) (ha_nn t)
  have htend_tsum : Tendsto (fun N ↦ ∑ t ∈ Finset.range N, eta t * a t) atTop
      (𝓝 (∑' t, eta t * a t)) := hsum.hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend_tsum (ε / 2) (half_pos hε)
  have htail : ∀ T ≥ N, ∑ t ∈ Finset.Ico N T, eta t * a t < ε / 2 := fun T hTN ↦ by
    have hsub : ∑ t ∈ Finset.Ico N T, eta t * a t =
        (∑ t ∈ Finset.range T, eta t * a t) - ∑ t ∈ Finset.range N, eta t * a t :=
      Finset.sum_Ico_eq_sub _ hTN
    have hT_le : ∑ t ∈ Finset.range T, eta t * a t ≤ ∑' t, eta t * a t :=
      hsum.sum_le_tsum (Finset.range T) fun t _ ↦ hprod_nn t
    have hdist : (∑' t, eta t * a t) - ∑ t ∈ Finset.range N, eta t * a t < ε / 2 := by
      have h := hN N le_rfl
      rw [Real.dist_eq, abs_sub_comm] at h
      exact (le_abs_self _).trans_lt h
    linarith
  have hdiv : Tendsto (fun T ↦ ∑ t ∈ Finset.range T, eta t) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg heta_nn).1 hnsum
  have hthresh := (tendsto_atTop.1 hdiv) (max 1 (2 * ∑ t ∈ Finset.range N, eta t))
  rw [eventually_atTop] at hthresh ⊢
  obtain ⟨M, hM⟩ := hthresh
  refine ⟨max M N, fun T hTMN ↦ ?_⟩
  have hTM : M ≤ T + 1 := (le_max_left M N).trans (hTMN.trans (Nat.le_succ T))
  have hTN : N ≤ T + 1 := (le_max_right M N).trans (hTMN.trans (Nat.le_succ T))
  have hS_ge := hM (T + 1) hTM
  have hS_pos : 0 < ∑ t ∈ Finset.range (T + 1), eta t :=
    lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hS_ge)
  have hS_half : (1 / 2 : ℝ) * ∑ t ∈ Finset.range (T + 1), eta t ≤
      ∑ t ∈ Finset.Ico N (T + 1), eta t := by
    rw [Finset.sum_Ico_eq_sub _ hTN]
    linarith [(le_max_right 1 _).trans hS_ge]
  let m := (Finset.range (T + 1)).inf' (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero T)) a
  have hm_nn : 0 ≤ m := Finset.le_inf' _ _ fun t _ ↦ ha_nn t
  have hm_le : ∀ t ∈ Finset.Ico N (T + 1), m ≤ a t := fun t ht ↦
    Finset.inf'_le a (Finset.mem_range.2 (Finset.mem_Ico.1 ht).2)
  have hmul_tail : (∑ t ∈ Finset.Ico N (T + 1), eta t) * m ≤
      ∑ t ∈ Finset.Ico N (T + 1), eta t * a t := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left (hm_le t ht) (heta_nn t)
  have hprod_lt : (∑ t ∈ Finset.range (T + 1), eta t) * m < ε := by
    have h1 : (1 / 2 : ℝ) * ((∑ t ∈ Finset.range (T + 1), eta t) * m) ≤
        (∑ t ∈ Finset.Ico N (T + 1), eta t) * m := by
      have h2 := mul_le_mul_of_nonneg_right hS_half hm_nn
      linarith
    linarith [htail (T + 1) hTN]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hS_pos.le hm_nn)]
  exact hprod_lt

private lemma inf'_Icc_one_succ_eq {α : Type*} [LinearOrder α] (T : ℕ) (a : ℕ → α) :
    (Finset.Icc 1 (T + 1)).inf' ⟨1, Finset.mem_Icc.2 ⟨le_rfl, Nat.succ_pos T⟩⟩ a =
      (Finset.range (T + 1)).inf' (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero T))
        (fun t ↦ a (t + 1)) := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun t ht ↦ ?_
    exact Finset.inf'_le a (Finset.mem_Icc.2 ⟨Nat.succ_pos t, Nat.succ_le_succ
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht))⟩)
  · refine Finset.le_inf' _ _ fun t ht ↦ ?_
    rcases Finset.mem_Icc.1 ht with ⟨ht1, ht2⟩
    have hmem : t - 1 ∈ Finset.range (T + 1) := Finset.mem_range.2 (by omega)
    have hle := Finset.inf'_le (fun s ↦ a (s + 1)) hmem
    rwa [show t - 1 + 1 = t by omega] at hle

private lemma isLittleO_inv_sum_Icc_of_summable_mul {eta a : ℕ → ℝ}
    (heta_nn : ∀ t, 0 ≤ eta t) (ha_nn : ∀ t, 0 ≤ a t)
    (hnsum : ¬ Summable eta) (hsum : Summable (fun t ↦ eta t * a t)) :
    Tendsto (fun T ↦ (∑ t ∈ Finset.range (T + 1), eta t) *
        (Finset.Icc 1 (T + 1)).inf' ⟨1, Finset.mem_Icc.2 ⟨le_rfl, Nat.succ_pos T⟩⟩ a)
      atTop (𝓝 0) := by
  have heta'_nn : ∀ t, 0 ≤ eta (t + 1) := fun t ↦ heta_nn (t + 1)
  have ha'_nn : ∀ t, 0 ≤ a (t + 1) := fun t ↦ ha_nn (t + 1)
  have hnsum' : ¬ Summable (fun t ↦ eta (t + 1)) := fun hs ↦
    hnsum ((summable_nat_add_iff 1).1 hs)
  have hsum' : Summable (fun t ↦ eta (t + 1) * a (t + 1)) :=
    hsum.comp_injective Nat.succ_injective
  have htend' := isLittleO_inv_sum_of_summable_mul heta'_nn ha'_nn hnsum' hsum'
  have hdiv' : Tendsto (fun T ↦ ∑ t ∈ Finset.range (T + 1), eta (t + 1)) atTop atTop :=
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg heta'_nn).1 hnsum').comp
      (tendsto_add_atTop_nat 1)
  have hev : ∀ᶠ T in atTop, eta 0 ≤ ∑ t ∈ Finset.range (T + 1), eta (t + 1) :=
    tendsto_atTop.1 hdiv' (eta 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using htend'.const_mul 2) (.of_forall fun T ↦ ?_) ?_
  · exact mul_nonneg (Finset.sum_nonneg fun t _ ↦ heta_nn t)
      (Finset.le_inf' _ _ fun t _ ↦ ha_nn t)
  · filter_upwards [hev] with T hT
    have hm_nn : 0 ≤ (Finset.Icc 1 (T + 1)).inf'
        ⟨1, Finset.mem_Icc.2 ⟨le_rfl, Nat.succ_pos T⟩⟩ a :=
      Finset.le_inf' _ _ fun t _ ↦ ha_nn t
    have hsum_le : ∑ t ∈ Finset.range (T + 1), eta t ≤
        2 * ∑ t ∈ Finset.range (T + 1), eta (t + 1) := by
      rw [Finset.sum_range_succ']
      have hlast : ∑ t ∈ Finset.range T, eta (t + 1) ≤
          ∑ t ∈ Finset.range (T + 1), eta (t + 1) := by
        rw [Finset.sum_range_succ]
        linarith [heta'_nn T]
      linarith
    calc (∑ t ∈ Finset.range (T + 1), eta t) *
          (Finset.Icc 1 (T + 1)).inf' ⟨1, Finset.mem_Icc.2 ⟨le_rfl, Nat.succ_pos T⟩⟩ a
        ≤ (2 * ∑ t ∈ Finset.range (T + 1), eta (t + 1)) *
            (Finset.Icc 1 (T + 1)).inf' ⟨1, Finset.mem_Icc.2 ⟨le_rfl, Nat.succ_pos T⟩⟩ a :=
          mul_le_mul_of_nonneg_right hsum_le hm_nn
      _ = 2 * ((∑ t ∈ Finset.range (T + 1), eta (t + 1)) *
            (Finset.range (T + 1)).inf' (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero T))
              (fun t ↦ a (t + 1))) := by
          rw [inf'_Icc_one_succ_eq]; ring

/-- Almost-sure `o(1 / ∑ η_t)` convergence rate for AGS-Adam: under
`∑ η_t / ∑_{i<t} η_i = ∞`, `∑ η_t^2 < ∞`, `∑ η_t (1 - θ_t) < ∞`, decreasing positive `η_t`,
`∑ B(S0 (t+1), S0 t) < ∞`, and `B_tilde(S (t+1), S t) ≤ M_tilde η_t`, we have
`∑_t η_t ‖∇ f_{S t}(x_t)‖^2 < ∞` a.s. and
`min_{1 ≤ t ≤ T + 1} ‖∇ f_{S t}(x_t)‖^2 = o((∑_{t ≤ T} η_t)⁻¹)` almost surely. -/
theorem agsadam_almost_sure_rate (hK : 1 ≤ K) {L M eps betaMax M_tilde : ℝ}
    (heps : 0 < eps) (hbetaMax_lt : betaMax < 1) (hM_tilde : 0 ≤ M_tilde)
    {f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ k : Fin K, ∀ x, HasGradientAt (f k) (gradf k x) x)
    (hfBar : TauCeti.HasLipschitzGrad L
      (fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y)
      (fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y))
    {fStar : ℝ} (hfStar : ∀ x, fStar ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, f k x)
    (hM : ∀ k x, ‖gradf k x‖ ≤ M)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (beta : ℕ → ℝ) (hbeta : ∀ t, 0 ≤ beta t ∧ beta t ≤ betaMax)
    (theta : ℕ → ℝ) (htheta : ∀ t, 0 ≤ theta t ∧ theta t ≤ 1)
    (eta : ℕ → ℝ) (heta_pos : ∀ t, 0 < eta t) (heta_anti : Antitone eta)
    (heta_div : ¬ Summable (fun t ↦ eta t / ∑ i ∈ Finset.range t, eta i))
    (heta_sq_sum : Summable (fun t ↦ eta t ^ 2))
    (heta_theta_sum : Summable (fun t ↦ eta t * (1 - theta t)))
    (x0 : EuclideanSpace ℝ (Fin d))
    (B : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (hB : let S0 : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
      let fBar := fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y
      ∀ s t x, |gaussianSmooth (S0 s) fBar x - gaussianSmooth (S0 t) fBar x| ≤
        B (S0 s) (S0 t))
    (hB_sum : let S0 : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
      Summable (fun t ↦ B (S0 (t + 1)) (S0 t)))
    (B_tilde : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (hB_tilde : let gradfBar := fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y
      ∀ S₁ S₂ x, ‖gaussianSmoothGrad S₁ gradfBar x - gaussianSmoothGrad S₂ gradfBar x‖ ≤
        B_tilde S₁ S₂)
    (hB_tilde_le : ∀ t, B_tilde (S (t + 1)) (S t) ≤ M_tilde * eta t) :
    let P := unifSampleMeasure K hK
    let st := agsadamIter S f beta theta eps eta x0
    let gradfBar := fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y
    (∀ᵐ ω ∂P, Summable (fun t ↦ eta t * ‖gaussianSmoothGrad (S t) gradfBar (st ω t).x‖ ^ 2)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun T ↦ (∑ t ∈ Finset.range (T + 1), eta t) *
        (Finset.Icc 1 (T + 1)).inf' ⟨1, Finset.mem_Icc.2 ⟨le_rfl, Nat.succ_pos T⟩⟩
          (fun t ↦ ‖gaussianSmoothGrad (S t) gradfBar (st ω t).x‖ ^ 2)) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, (fun T ↦ (Finset.Icc 1 (T + 1)).inf'
          ⟨1, Finset.mem_Icc.2 ⟨le_rfl, Nat.succ_pos T⟩⟩
          (fun t ↦ ‖gaussianSmoothGrad (S t) gradfBar (st ω t).x‖ ^ 2)) =o[atTop]
        (fun T ↦ (∑ t ∈ Finset.range (T + 1), eta t)⁻¹)) := by
  intro P st gradfBar
  let S0 : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
  let fBar := fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y
  have heta_nn : ∀ t, 0 ≤ eta t := fun t ↦ (heta_pos t).le
  have hnsum : ¬ Summable eta :=
    not_summable_of_not_summable_div_sum_range (heta_pos 0) heta_nn heta_div
  have hB_nn : ∀ t, 0 ≤ B (S0 (t + 1)) (S0 t) := fun t ↦
    (abs_nonneg _).trans (hB (t + 1) t x0)
  have hsqrt_nn : 0 ≤ Real.sqrt (M ^ 2 + eps) := Real.sqrt_nonneg _
  have h1b_pos : 0 < 1 - betaMax := sub_pos.2 hbetaMax_lt
  let Ctot : ℝ := (Real.sqrt (M ^ 2 + eps) / (1 - betaMax)) *
      ((fBar x0 - fStar) + ∑' t, B (S0 (t + 1)) (S0 t)) +
    ((Real.sqrt (d : ℝ) * M ^ 4 * Real.sqrt (M ^ 2 + eps)) /
      (eps ^ ((3 : ℝ) / 2) * (1 - betaMax) ^ 2)) * ∑' t, eta t * (1 - theta t) +
    (((2 * M ^ 2 * L + M * Real.sqrt eps * M_tilde) * Real.sqrt (M ^ 2 + eps)) /
      (eps * (1 - betaMax) ^ 2)) * ∑' t, eta t ^ 2
  have hsum_int : Summable (fun t ↦
      ∫ ω, eta t * ‖gaussianSmoothGrad (S t) gradfBar (st ω t).x‖ ^ 2 ∂P) := by
    refine summable_of_sum_range_le
      (fun t ↦ integral_nonneg fun ω ↦ mul_nonneg (heta_nn t) (sq_nonneg _)) (c := Ctot)
      fun T ↦ ?_
    have hbd := agsadam_weighted_sum_le hK heps hbetaMax_lt zero_lt_one le_rfl hM_tilde hf hfBar
      hfStar hM S beta hbeta theta htheta eta eta heta_nn heta_anti (fun t ↦ ⟨by ring_nf; rfl, by
        ring_nf; rfl⟩) x0 B hB B_tilde hB_tilde hB_tilde_le T
    simp_rw [integral_const_mul]
    have hB_tsum : ∑ t ∈ Finset.range T, B (S0 (t + 1)) (S0 t) ≤ ∑' t, B (S0 (t + 1)) (S0 t) :=
      hB_sum.sum_le_tsum (Finset.range T) fun t _ ↦ hB_nn t
    have hth_tsum : ∑ t ∈ Finset.range T, eta t * (1 - theta t) ≤
        ∑' t, eta t * (1 - theta t) :=
      heta_theta_sum.sum_le_tsum (Finset.range T) fun t _ ↦
        mul_nonneg (heta_nn t) (sub_nonneg.2 (htheta t).2)
    have heta_tsum : ∑ t ∈ Finset.range T, eta t ^ 2 ≤ ∑' t, eta t ^ 2 :=
      heta_sq_sum.sum_le_tsum (Finset.range T) fun t _ ↦ sq_nonneg _
    have hM_nn : 0 ≤ M := (norm_nonneg (gradf ⟨0, hK⟩ x0)).trans (hM ⟨0, hK⟩ x0)
    have hL_nn : 0 ≤ L := hfBar.nonneg
    calc ∑ t ∈ Finset.range T,
          eta t * ∫ ω, ‖gaussianSmoothGrad (S t) gradfBar (st ω t).x‖ ^ 2 ∂P
        ≤ (Real.sqrt (M ^ 2 + eps) / (1 - betaMax)) *
            ((fBar x0 - fStar) + ∑ t ∈ Finset.range T, B (S0 (t + 1)) (S0 t)) +
          ((Real.sqrt (d : ℝ) * M ^ 4 * 1 * Real.sqrt (M ^ 2 + eps)) /
            (eps ^ ((3 : ℝ) / 2) * 1 * (1 - betaMax) ^ 2)) *
            ∑ t ∈ Finset.range T, eta t * (1 - theta t) +
          (((2 * M ^ 2 * L + M * Real.sqrt eps * M_tilde) * Real.sqrt (M ^ 2 + eps)) /
            (eps * (1 - betaMax) ^ 2)) * ∑ t ∈ Finset.range T, eta t ^ 2 := hbd
      _ ≤ Ctot := by
          dsimp only [Ctot]
          simp only [mul_one]
          gcongr
  have hint_g : ∀ t, Integrable (fun ω ↦
      eta t * ‖gaussianSmoothGrad (S t) gradfBar (st ω t).x‖ ^ 2) P := fun t ↦ by
    obtain ⟨g, hg⟩ := agsadamIter_prefix S f beta theta eps eta x0 t
    exact integrable_of_prefix_fun hK t _
      ⟨fun p ↦ eta t * ‖gaussianSmoothGrad (S t) gradfBar (g p).x‖ ^ 2,
        fun ω ↦ by dsimp only [st]; rw [hg ω]⟩
  have hae_sum : ∀ᵐ ω ∂P,
      Summable (fun t ↦ eta t * ‖gaussianSmoothGrad (S t) gradfBar (st ω t).x‖ ^ 2) :=
    MeasureTheory.ae_summable_of_nonneg_of_summable_integral hint_g
      (fun t ↦ .of_forall fun ω ↦ mul_nonneg (heta_nn t) (sq_nonneg _)) hsum_int
  have hae_tendsto : ∀ᵐ ω ∂P, Tendsto (fun T ↦ (∑ t ∈ Finset.range (T + 1), eta t) *
      (Finset.Icc 1 (T + 1)).inf' ⟨1, Finset.mem_Icc.2 ⟨le_rfl, Nat.succ_pos T⟩⟩
        (fun t ↦ ‖gaussianSmoothGrad (S t) gradfBar (st ω t).x‖ ^ 2)) atTop (𝓝 0) := by
    filter_upwards [hae_sum] with ω hω
    exact isLittleO_inv_sum_Icc_of_summable_mul heta_nn (fun t ↦ sq_nonneg _) hnsum hω
  have hae_o : ∀ᵐ ω ∂P, (fun T ↦ (Finset.Icc 1 (T + 1)).inf'
        ⟨1, Finset.mem_Icc.2 ⟨le_rfl, Nat.succ_pos T⟩⟩
        (fun t ↦ ‖gaussianSmoothGrad (S t) gradfBar (st ω t).x‖ ^ 2)) =o[atTop]
      (fun T ↦ (∑ t ∈ Finset.range (T + 1), eta t)⁻¹) := by
    filter_upwards [hae_tendsto] with ω hω
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.tendsto_nhds.1 hω c hc] with T hT
    have hS_pos : 0 < ∑ t ∈ Finset.range (T + 1), eta t :=
      Finset.sum_pos (fun t _ ↦ heta_pos t) (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero T))
    have hm_nn : 0 ≤ (Finset.Icc 1 (T + 1)).inf'
        ⟨1, Finset.mem_Icc.2 ⟨le_rfl, Nat.succ_pos T⟩⟩
        (fun t ↦ ‖gaussianSmoothGrad (S t) gradfBar (st ω t).x‖ ^ 2) :=
      Finset.le_inf' _ _ fun t _ ↦ sq_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hS_pos.le hm_nn)] at hT
    rw [Real.norm_of_nonneg hm_nn, Real.norm_of_nonneg (inv_nonneg.2 hS_pos.le)]
    exact (le_div_iff₀' hS_pos).2 hT.le |>.trans_eq (div_eq_mul_inv _ _)
  exact ⟨hae_sum, hae_tendsto, hae_o⟩

/-- Direct formulation of `agsadam_almost_sure_rate` assuming the finite-sum second-moment
hypothesis `K⁻¹ * ∑ k, ‖gradf k x‖ ^ 2 ≤ lam` (deriving `M = √(K * lam)` automatically). -/
theorem agsadam_almost_sure_rate_of_gradSq_le (hK : 1 ≤ K) {L lam eps betaMax M_tilde : ℝ}
    (heps : 0 < eps) (hbetaMax_lt : betaMax < 1) (hM_tilde : 0 ≤ M_tilde)
    {f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ k : Fin K, ∀ x, HasGradientAt (f k) (gradf k x) x)
    (hfBar : TauCeti.HasLipschitzGrad L
      (fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y)
      (fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y))
    {fStar : ℝ} (hfStar : ∀ x, fStar ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, f k x)
    (hgrad_bd : ∀ x, (K : ℝ)⁻¹ * ∑ k : Fin K, ‖gradf k x‖ ^ 2 ≤ lam)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (beta : ℕ → ℝ) (hbeta : ∀ t, 0 ≤ beta t ∧ beta t ≤ betaMax)
    (theta : ℕ → ℝ) (htheta : ∀ t, 0 ≤ theta t ∧ theta t ≤ 1)
    (eta : ℕ → ℝ) (heta_pos : ∀ t, 0 < eta t) (heta_anti : Antitone eta)
    (heta_div : ¬ Summable (fun t ↦ eta t / ∑ i ∈ Finset.range t, eta i))
    (heta_sq_sum : Summable (fun t ↦ eta t ^ 2))
    (heta_theta_sum : Summable (fun t ↦ eta t * (1 - theta t)))
    (x0 : EuclideanSpace ℝ (Fin d))
    (B : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (hB : let S0 : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
      let fBar := fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y
      ∀ s t x, |gaussianSmooth (S0 s) fBar x - gaussianSmooth (S0 t) fBar x| ≤
        B (S0 s) (S0 t))
    (hB_sum : let S0 : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
      Summable (fun t ↦ B (S0 (t + 1)) (S0 t)))
    (B_tilde : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (hB_tilde : let gradfBar := fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y
      ∀ S₁ S₂ x, ‖gaussianSmoothGrad S₁ gradfBar x - gaussianSmoothGrad S₂ gradfBar x‖ ≤
        B_tilde S₁ S₂)
    (hB_tilde_le : ∀ t, B_tilde (S (t + 1)) (S t) ≤ M_tilde * eta t) :
    let P := unifSampleMeasure K hK
    let st := agsadamIter S f beta theta eps eta x0
    let gradfBar := fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y
    (∀ᵐ ω ∂P, Summable (fun t ↦ eta t * ‖gaussianSmoothGrad (S t) gradfBar (st ω t).x‖ ^ 2)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun T ↦ (∑ t ∈ Finset.range (T + 1), eta t) *
        (Finset.Icc 1 (T + 1)).inf' ⟨1, Finset.mem_Icc.2 ⟨le_rfl, Nat.succ_pos T⟩⟩
          (fun t ↦ ‖gaussianSmoothGrad (S t) gradfBar (st ω t).x‖ ^ 2)) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, (fun T ↦ (Finset.Icc 1 (T + 1)).inf'
          ⟨1, Finset.mem_Icc.2 ⟨le_rfl, Nat.succ_pos T⟩⟩
          (fun t ↦ ‖gaussianSmoothGrad (S t) gradfBar (st ω t).x‖ ^ 2)) =o[atTop]
        (fun T ↦ (∑ t ∈ Finset.range (T + 1), eta t)⁻¹)) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have hM : ∀ k x, ‖gradf k x‖ ≤ Real.sqrt ((K : ℝ) * lam) := fun k x ↦ by
    have hsingle : ‖gradf k x‖ ^ 2 ≤ ∑ j : Fin K, ‖gradf j x‖ ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin K ↦ ‖gradf j x‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
    have h1 := mul_le_mul_of_nonneg_left (hgrad_bd x) hK_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul] at h1
    exact (Real.le_sqrt_of_sq_le (hsingle.trans h1))
  exact agsadam_almost_sure_rate hK heps hbetaMax_lt hM_tilde hf hfBar hfStar hM
    S beta hbeta theta htheta eta heta_pos heta_anti heta_div heta_sq_sum heta_theta_sum
    x0 B hB hB_sum B_tilde hB_tilde hB_tilde_le

end AlmostSureRate

section Theorem51

variable {d K : ℕ}

/-- Deterministic limit criterion of He et al. (2023): if `eta t ≥ 0` is non-summable,
`a t ≥ 0`, `∑ t, eta t * a t ^ 2 < ∞`, and `|a (t + 1) - a t| ≤ K * eta t`, then `a t → 0`. -/
theorem tendsto_zero_of_summable_mul_sq_of_abs_sub_le {eta a : ℕ → ℝ} {C : ℝ}
    (heta : ∀ t, 0 ≤ eta t) (ha : ∀ t, 0 ≤ a t)
    (hnsum : ¬ Summable eta) (hsum : Summable (fun t ↦ eta t * a t ^ 2))
    (hstep : ∀ t, |a (t + 1) - a t| ≤ C * eta t) :
    Tendsto a atTop (𝓝 0) := by
  by_contra hntend
  have hnot_nhds : ¬ ∀ ε > 0, ∃ N, ∀ t ≥ N, a t < ε := by
    intro h
    apply hntend
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha t)]
    exact hN t ht
  push Not at hnot_nhds
  obtain ⟨ε, hε, hfreq⟩ := hnot_nhds
  let K' : ℝ := max C 1
  have hK'_pos : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hstep' : ∀ t, |a (t + 1) - a t| ≤ K' * eta t := fun t ↦
    (hstep t).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (heta t))
  let δ : ℝ := (ε / 2) ^ 2 * (ε / (2 * K'))
  have hδ : 0 < δ := by positivity
  have hprod_nn : ∀ t, 0 ≤ eta t * a t ^ 2 := fun t ↦ mul_nonneg (heta t) (sq_nonneg _)
  have htend_tsum : Tendsto (fun N ↦ ∑ t ∈ Finset.range N, eta t * a t ^ 2) atTop
      (𝓝 (∑' t, eta t * a t ^ 2)) := hsum.hasSum.tendsto_sum_nat
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 htend_tsum δ hδ
  have htail : ∀ q r, N₀ ≤ q → q ≤ r → ∑ t ∈ Finset.Ico q r, eta t * a t ^ 2 < δ := by
    intro q r hNq hqr
    have hsub : ∑ t ∈ Finset.Ico q r, eta t * a t ^ 2 =
        (∑ t ∈ Finset.range r, eta t * a t ^ 2) - ∑ t ∈ Finset.range q, eta t * a t ^ 2 :=
      Finset.sum_Ico_eq_sub _ hqr
    have hr_le : ∑ t ∈ Finset.range r, eta t * a t ^ 2 ≤ ∑' t, eta t * a t ^ 2 :=
      hsum.sum_le_tsum (Finset.range r) fun t _ ↦ hprod_nn t
    have hq_dist : (∑' t, eta t * a t ^ 2) - ∑ t ∈ Finset.range N₀, eta t * a t ^ 2 < δ := by
      have h := hN₀ N₀ le_rfl
      rw [Real.dist_eq, abs_sub_comm] at h
      exact (le_abs_self _).trans_lt h
    have hN₀_q : ∑ t ∈ Finset.range N₀, eta t * a t ^ 2 ≤ ∑ t ∈ Finset.range q, eta t * a t ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNq) fun t _ _ ↦ hprod_nn t
    linarith
  obtain ⟨q, hNq, hq_ge⟩ := hfreq N₀
  have hbelow : ∃ R > q, a R < ε / 2 := by
    by_contra hno
    push Not at hno
    apply hnsum
    rw [← summable_nat_add_iff (q + 1)]
    refine Summable.of_nonneg_of_le (fun t ↦ heta (t + (q + 1))) (fun t ↦ ?_)
      (((summable_nat_add_iff (q + 1)).2 hsum).mul_left ((ε / 2) ^ 2)⁻¹)
    have hge : ε / 2 ≤ a (t + (q + 1)) := hno (t + (q + 1)) (by omega)
    have hsq : (ε / 2) ^ 2 ≤ a (t + (q + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) hge 2
    have hmul : (ε / 2) ^ 2 * eta (t + (q + 1)) ≤ eta (t + (q + 1)) * a (t + (q + 1)) ^ 2 := by
      rw [mul_comm (eta _)]
      exact mul_le_mul_of_nonneg_right hsq (heta _)
    rw [mul_comm ((ε / 2) ^ 2)⁻¹]
    exact (le_mul_inv_iff₀ (by positivity : 0 < (ε / 2) ^ 2)).2 (by linarith)
  obtain ⟨R, hqR, hR_lt⟩ := hbelow
  let cand : Finset ℕ := (Finset.Ico (q + 1) (R + 1)).filter (fun t ↦ a t < ε / 2)
  have hcand_ne : cand.Nonempty :=
    ⟨R, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hqR, Nat.lt_succ_self R⟩, hR_lt⟩⟩
  let r := cand.min' hcand_ne
  have hr_mem := Finset.mem_filter.1 (Finset.min'_mem cand hcand_ne)
  have hqr : q < r := (Finset.mem_Ico.1 hr_mem.1).1
  have hr_lt : a r < ε / 2 := hr_mem.2
  have hge_Ico : ∀ t ∈ Finset.Ico q r, ε / 2 ≤ a t := by
    intro t ht
    rcases Finset.mem_Ico.1 ht with ⟨hqt, htr⟩
    rcases eq_or_lt_of_le hqt with rfl | hqt'
    · linarith
    · by_contra hlt
      push Not at hlt
      have ht_cand : t ∈ cand := Finset.mem_filter.2
        ⟨Finset.mem_Ico.2 ⟨hqt', lt_trans htr (Finset.mem_Ico.1 hr_mem.1).2⟩, hlt⟩
      exact absurd (Finset.min'_le cand t ht_cand) (not_le.2 htr)
  have hdiff_sum : a q - a r ≤ K' * ∑ t ∈ Finset.Ico q r, eta t := by
    have htele_aux : ∀ m : ℕ, ∑ t ∈ Finset.Ico q (q + m), (a t - a (t + 1)) = a q - a (q + m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.add_succ, Finset.sum_Ico_succ_top (Nat.le_add_right q m), ih]
        ring
    have htele : a q - a r = ∑ t ∈ Finset.Ico q r, (a t - a (t + 1)) := by
      have hqr_eq : q + (r - q) = r := Nat.add_sub_of_le hqr.le
      simpa [hqr_eq] using (htele_aux (r - q)).symm
    rw [htele, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    calc a t - a (t + 1) ≤ |a (t + 1) - a t| := by
          rw [abs_sub_comm]; exact le_abs_self _
      _ ≤ K' * eta t := hstep' t
  have heta_Ico_ge : ε / (2 * K') < ∑ t ∈ Finset.Ico q r, eta t := by
    have hdiff_gt : ε / 2 < a q - a r := by linarith
    simpa [div_div] using (div_lt_iff₀' hK'_pos).2 (hdiff_gt.trans_le hdiff_sum)
  have hsum_Ico_ge : δ < ∑ t ∈ Finset.Ico q r, eta t * a t ^ 2 := by
    have hterm : ∀ t ∈ Finset.Ico q r, eta t * (ε / 2) ^ 2 ≤ eta t * a t ^ 2 := fun t ht ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hge_Ico t ht) 2) (heta t)
    calc δ = (ε / (2 * K')) * (ε / 2) ^ 2 := by dsimp only [δ]; ring
      _ < (∑ t ∈ Finset.Ico q r, eta t) * (ε / 2) ^ 2 :=
          mul_lt_mul_of_pos_right heta_Ico_ge (by positivity)
      _ = ∑ t ∈ Finset.Ico q r, eta t * (ε / 2) ^ 2 := Finset.sum_mul ..
      _ ≤ ∑ t ∈ Finset.Ico q r, eta t * a t ^ 2 := Finset.sum_le_sum hterm
  exact lt_irrefl _ (hsum_Ico_ge.trans (htail q r hNq hqr.le))

/-- Almost-sure and `L^2` stationary-point convergence of AGS-Adam: under differentiable
bounded-gradient components `f_k`, `L`-smooth average `f` bounded below by `fStar`, step sizes
`eta` with `¬ Summable eta`, `Summable (eta^2)`, `Summable (eta * (1 - theta))`,
`eta = Θ(alpha)` for antitone `alpha`, `Summable (B (S0 (t+1)) (S0 t))`,
`B_tilde (S (t+1)) (S t) ≤ M_tilde * eta t`, and `‖S t‖ → 0`, the iterates `x_t` satisfy
`‖∇ f(x_t)‖^2 → 0` almost surely and `𝔼[‖∇ f(x_t)‖^2] → 0`. -/
theorem agsadam_convergence (hK : 1 ≤ K) {L M eps betaMax C0 Ctilde0 M_tilde : ℝ}
    (heps : 0 < eps) (hbetaMax_lt : betaMax < 1) (hC0 : 0 < C0) (hC0_le : C0 ≤ Ctilde0)
    (hM_tilde : 0 ≤ M_tilde)
    {f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ k : Fin K, ∀ x, HasGradientAt (f k) (gradf k x) x)
    (hfBar : TauCeti.HasLipschitzGrad L
      (fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y)
      (fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y))
    {fStar : ℝ} (hfStar : ∀ x, fStar ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, f k x)
    (hM : ∀ k x, ‖gradf k x‖ ≤ M)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ) (hS_tendsto : Tendsto (fun t ↦ ‖S t‖) atTop (𝓝 0))
    (beta : ℕ → ℝ) (hbeta : ∀ t, 0 ≤ beta t ∧ beta t ≤ betaMax)
    (theta : ℕ → ℝ) (htheta : ∀ t, 0 ≤ theta t ∧ theta t ≤ 1)
    (eta alpha : ℕ → ℝ) (heta_nn : ∀ t, 0 ≤ eta t) (halpha_anti : Antitone alpha)
    (heta_alpha : ∀ t, C0 * alpha t ≤ eta t ∧ eta t ≤ Ctilde0 * alpha t)
    (heta_nsum : ¬ Summable eta)
    (heta_sq_sum : Summable (fun t ↦ eta t ^ 2))
    (heta_theta_sum : Summable (fun t ↦ eta t * (1 - theta t)))
    (x0 : EuclideanSpace ℝ (Fin d))
    (B : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (hB : let S0 : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
      let fBar := fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y
      ∀ s t x, |gaussianSmooth (S0 s) fBar x - gaussianSmooth (S0 t) fBar x| ≤
        B (S0 s) (S0 t))
    (hB_sum : let S0 : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
      Summable (fun t ↦ B (S0 (t + 1)) (S0 t)))
    (B_tilde : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (hB_tilde : let gradfBar := fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y
      ∀ S₁ S₂ x, ‖gaussianSmoothGrad S₁ gradfBar x - gaussianSmoothGrad S₂ gradfBar x‖ ≤
        B_tilde S₁ S₂)
    (hB_tilde_le : ∀ t, B_tilde (S (t + 1)) (S t) ≤ M_tilde * eta t) :
    let P := unifSampleMeasure K hK; let st := agsadamIter S f beta theta eps eta x0
    let gradfBar := fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y
    (∀ᵐ ω ∂P, Tendsto (fun t ↦ ‖gradfBar (st ω t).x‖ ^ 2) atTop (𝓝 0)) ∧
      Tendsto (fun t ↦ ∫ ω, ‖gradfBar (st ω t).x‖ ^ 2 ∂P) atTop (𝓝 0) := by
  intro P st gradfBar
  let S0 : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
  let fBar := fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have hM_nn : 0 ≤ M := (norm_nonneg (gradf ⟨0, hK⟩ x0)).trans (hM ⟨0, hK⟩ x0)
  have hL_nn : 0 ≤ L := hfBar.nonneg
  have hbeta_one : ∀ t, 0 ≤ beta t ∧ beta t ≤ 1 := fun t ↦
    ⟨(hbeta t).1, (hbeta t).2.trans hbetaMax_lt.le⟩
  have h1b_pos : 0 < 1 - betaMax := sub_pos.2 hbetaMax_lt
  have hB_nn : ∀ t, 0 ≤ B (S0 (t + 1)) (S0 t) := fun t ↦ (abs_nonneg _).trans (hB (t + 1) t x0)
  have hgradBar_bd : ∀ z, ‖gradfBar z‖ ≤ M := fun z ↦ by
    dsimp only [gradfBar]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hK_pos.le)]
    calc (K : ℝ)⁻¹ * ‖∑ k : Fin K, gradf k z‖
        ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, ‖gradf k z‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hK_pos.le)
      _ ≤ (K : ℝ)⁻¹ * ∑ _k : Fin K, M :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hM k z) (inv_nonneg.2 hK_pos.le)
      _ = M := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ hK_pos.ne']
  let Ctot : ℝ := (Real.sqrt (M ^ 2 + eps) / (1 - betaMax)) *
      ((fBar x0 - fStar) + ∑' t, B (S0 (t + 1)) (S0 t)) +
    ((Real.sqrt (d : ℝ) * M ^ 4 * Ctilde0 * Real.sqrt (M ^ 2 + eps)) /
      (eps ^ ((3 : ℝ) / 2) * C0 * (1 - betaMax) ^ 2)) * ∑' t, eta t * (1 - theta t) +
    (((2 * M ^ 2 * L + M * Real.sqrt eps * M_tilde) * Real.sqrt (M ^ 2 + eps)) /
      (eps * (1 - betaMax) ^ 2)) * ∑' t, eta t ^ 2
  have hsum_int : Summable (fun t ↦
      ∫ ω, eta t * ‖gaussianSmoothGrad (S t) gradfBar (st ω t).x‖ ^ 2 ∂P) := by
    refine summable_of_sum_range_le
      (fun t ↦ integral_nonneg fun ω ↦ mul_nonneg (heta_nn t) (sq_nonneg _)) (c := Ctot)
      fun T ↦ ?_
    have hbd := agsadam_weighted_sum_le hK heps hbetaMax_lt hC0 hC0_le hM_tilde hf hfBar hfStar hM
      S beta hbeta theta htheta eta alpha heta_nn halpha_anti heta_alpha x0 B hB B_tilde hB_tilde
      hB_tilde_le T
    simp_rw [integral_const_mul]
    have hB_tsum : ∑ t ∈ Finset.range T, B (S0 (t + 1)) (S0 t) ≤ ∑' t, B (S0 (t + 1)) (S0 t) :=
      hB_sum.sum_le_tsum (Finset.range T) fun t _ ↦ hB_nn t
    have hth_tsum : ∑ t ∈ Finset.range T, eta t * (1 - theta t) ≤
        ∑' t, eta t * (1 - theta t) :=
      heta_theta_sum.sum_le_tsum (Finset.range T) fun t _ ↦
        mul_nonneg (heta_nn t) (sub_nonneg.2 (htheta t).2)
    have heta_tsum : ∑ t ∈ Finset.range T, eta t ^ 2 ≤ ∑' t, eta t ^ 2 :=
      heta_sq_sum.sum_le_tsum (Finset.range T) fun t _ ↦ sq_nonneg _
    have hCtilde_nn : 0 ≤ Ctilde0 := hC0.le.trans hC0_le
    refine hbd.trans ?_
    dsimp only [Ctot]
    gcongr
  have hint_g : ∀ t, Integrable (fun ω ↦
      eta t * ‖gaussianSmoothGrad (S t) gradfBar (st ω t).x‖ ^ 2) P := fun t ↦ by
    obtain ⟨g, hg⟩ := agsadamIter_prefix S f beta theta eps eta x0 t
    exact integrable_of_prefix_fun hK t _
      ⟨fun p ↦ eta t * ‖gaussianSmoothGrad (S t) gradfBar (g p).x‖ ^ 2,
        fun ω ↦ by dsimp only [st]; rw [hg ω]⟩
  have hae_sum : ∀ᵐ ω ∂P,
      Summable (fun t ↦ eta t * ‖gaussianSmoothGrad (S t) gradfBar (st ω t).x‖ ^ 2) :=
    MeasureTheory.ae_summable_of_nonneg_of_summable_integral hint_g
      (fun t ↦ .of_forall fun ω ↦ mul_nonneg (heta_nn t) (sq_nonneg _)) hsum_int
  have hstep_norm : ∀ ω t,
      |‖gaussianSmoothGrad (S (t + 1)) gradfBar (st ω (t + 1)).x‖ -
        ‖gaussianSmoothGrad (S t) gradfBar (st ω t).x‖| ≤
        (L * M / Real.sqrt eps + M_tilde) * eta t := fun ω t ↦ by
    have hm_bd := agsadamIter_m_norm_le hf hM hM_nn S beta theta hbeta_one eps eta x0 ω (t + 1)
    have hv_bd := agsadamIter_v_bounds hf hM S beta theta htheta eps eta x0 ω (t + 1)
    have hu_bd : ‖adamDir (st ω (t + 1)).m (st ω (t + 1)).v eps‖ ≤ M / Real.sqrt eps :=
      (norm_adamDir_le _ _ heps (fun j ↦ (hv_bd j).1)).trans
        (div_le_div_of_nonneg_right hm_bd (Real.sqrt_pos.2 heps).le)
    have hS_smooth := gaussianSmooth_hasLipschitzGrad hfBar (S t)
    have hx_diff : (st ω (t + 1)).x - (st ω t).x =
        -(eta t • adamDir (st ω (t + 1)).m (st ω (t + 1)).v eps) := by
      dsimp only [st]; rw [agsadamIter_succ_x]; abel
    have hlip : ‖gaussianSmoothGrad (S t) gradfBar (st ω (t + 1)).x -
          gaussianSmoothGrad (S t) gradfBar (st ω t).x‖ ≤
        (L * M / Real.sqrt eps) * eta t := by
      calc ‖gaussianSmoothGrad (S t) gradfBar (st ω (t + 1)).x -
            gaussianSmoothGrad (S t) gradfBar (st ω t).x‖
          ≤ L * ‖(st ω (t + 1)).x - (st ω t).x‖ := hS_smooth.lipschitz _ _
        _ = L * (eta t * ‖adamDir (st ω (t + 1)).m (st ω (t + 1)).v eps‖) := by
            rw [hx_diff, norm_neg, norm_smul, Real.norm_of_nonneg (heta_nn t)]
        _ ≤ L * (eta t * (M / Real.sqrt eps)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hu_bd (heta_nn t)) hL_nn
        _ = (L * M / Real.sqrt eps) * eta t := by ring
    have hsw : ‖gaussianSmoothGrad (S (t + 1)) gradfBar (st ω (t + 1)).x -
          gaussianSmoothGrad (S t) gradfBar (st ω (t + 1)).x‖ ≤ M_tilde * eta t :=
      (hB_tilde (S (t + 1)) (S t) (st ω (t + 1)).x).trans (hB_tilde_le t)
    have htri : ‖gaussianSmoothGrad (S (t + 1)) gradfBar (st ω (t + 1)).x -
          gaussianSmoothGrad (S t) gradfBar (st ω t).x‖ ≤
        (L * M / Real.sqrt eps + M_tilde) * eta t := by
      have h1 : ‖gaussianSmoothGrad (S (t + 1)) gradfBar (st ω (t + 1)).x -
            gaussianSmoothGrad (S t) gradfBar (st ω t).x‖ ≤
          ‖gaussianSmoothGrad (S t) gradfBar (st ω (t + 1)).x -
            gaussianSmoothGrad (S t) gradfBar (st ω t).x‖ +
          ‖gaussianSmoothGrad (S (t + 1)) gradfBar (st ω (t + 1)).x -
            gaussianSmoothGrad (S t) gradfBar (st ω (t + 1)).x‖ := by
        simpa using norm_add_le
          (gaussianSmoothGrad (S t) gradfBar (st ω (t + 1)).x -
            gaussianSmoothGrad (S t) gradfBar (st ω t).x)
          (gaussianSmoothGrad (S (t + 1)) gradfBar (st ω (t + 1)).x -
            gaussianSmoothGrad (S t) gradfBar (st ω (t + 1)).x)
      linarith
    exact (abs_norm_sub_norm_le _ _).trans htri
  have hae_grad : ∀ᵐ ω ∂P, Tendsto (fun t ↦ ‖gradfBar (st ω t).x‖ ^ 2) atTop (𝓝 0) := by
    filter_upwards [hae_sum] with ω hω
    have hsm_zero : Tendsto (fun t ↦ ‖gaussianSmoothGrad (S t) gradfBar (st ω t).x‖)
        atTop (𝓝 0) :=
      tendsto_zero_of_summable_mul_sq_of_abs_sub_le heta_nn (fun _ ↦ norm_nonneg _) heta_nsum hω
        (hstep_norm ω)
    have hdiff_zero : Tendsto (fun t ↦
        L * ‖S t‖ * Real.sqrt ((d : ℝ) / 2)) atTop (𝓝 0) := by
      have h1 := (hS_tendsto.const_mul L).mul_const (Real.sqrt ((d : ℝ) / 2))
      simpa using h1
    have hnorm_zero : Tendsto (fun t ↦ ‖gradfBar (st ω t).x‖) atTop (𝓝 0) := by
      have hrhs_zero : Tendsto (fun t ↦ ‖gaussianSmoothGrad (S t) gradfBar (st ω t).x‖ +
          L * ‖S t‖ * Real.sqrt ((d : ℝ) / 2)) atTop (𝓝 0) := by
        simpa [add_zero] using hsm_zero.add hdiff_zero
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hrhs_zero
      have htri := norm_sub_le (gaussianSmoothGrad (S t) gradfBar (st ω t).x)
        (gaussianSmoothGrad (S t) gradfBar (st ω t).x - gradfBar (st ω t).x)
      rw [sub_sub_cancel] at htri
      exact htri.trans (add_le_add le_rfl
        (norm_gaussianSmoothGrad_sub_le_firstOrder hfBar (S t) (st ω t).x))
    simpa using hnorm_zero.pow 2
  have hexp_grad : Tendsto (fun t ↦ ∫ ω, ‖gradfBar (st ω t).x‖ ^ 2 ∂P) atTop (𝓝 0) := by
    have hmeas : ∀ t, AEStronglyMeasurable (fun ω ↦ ‖gradfBar (st ω t).x‖ ^ 2) P := fun t ↦ by
      obtain ⟨g, hg⟩ := agsadamIter_prefix S f beta theta eps eta x0 t
      exact (integrable_of_prefix_fun hK t _
        ⟨fun p ↦ ‖gradfBar (g p).x‖ ^ 2,
          fun ω ↦ by dsimp only [st]; rw [hg ω]⟩).aestronglyMeasurable
    have hbd : ∀ t, ∀ᵐ ω ∂P, ‖‖gradfBar (st ω t).x‖ ^ 2‖ ≤ M ^ 2 := fun t ↦ .of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hgradBar_bd _) 2
    simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ M ^ 2) hmeas
      (integrable_const (M ^ 2)) hbd hae_grad
  exact ⟨hae_grad, hexp_grad⟩

/-- Direct formulation of `agsadam_convergence` assuming the finite-sum second-moment hypothesis
`K⁻¹ * ∑ k, ‖gradf k x‖ ^ 2 ≤ lam` (deriving `M = √(K * lam)` automatically). -/
theorem agsadam_convergence_of_gradSq_le (hK : 1 ≤ K) {L lam eps betaMax C0 Ctilde0 M_tilde : ℝ}
    (heps : 0 < eps) (hbetaMax_lt : betaMax < 1) (hC0 : 0 < C0) (hC0_le : C0 ≤ Ctilde0)
    (hM_tilde : 0 ≤ M_tilde)
    {f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ k : Fin K, ∀ x, HasGradientAt (f k) (gradf k x) x)
    (hfBar : TauCeti.HasLipschitzGrad L
      (fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y)
      (fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y))
    {fStar : ℝ} (hfStar : ∀ x, fStar ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, f k x)
    (hgrad_bd : ∀ x, (K : ℝ)⁻¹ * ∑ k : Fin K, ‖gradf k x‖ ^ 2 ≤ lam)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ) (hS_tendsto : Tendsto (fun t ↦ ‖S t‖) atTop (𝓝 0))
    (beta : ℕ → ℝ) (hbeta : ∀ t, 0 ≤ beta t ∧ beta t ≤ betaMax)
    (theta : ℕ → ℝ) (htheta : ∀ t, 0 ≤ theta t ∧ theta t ≤ 1)
    (eta alpha : ℕ → ℝ) (heta_nn : ∀ t, 0 ≤ eta t) (halpha_anti : Antitone alpha)
    (heta_alpha : ∀ t, C0 * alpha t ≤ eta t ∧ eta t ≤ Ctilde0 * alpha t)
    (heta_nsum : ¬ Summable eta)
    (heta_sq_sum : Summable (fun t ↦ eta t ^ 2))
    (heta_theta_sum : Summable (fun t ↦ eta t * (1 - theta t)))
    (x0 : EuclideanSpace ℝ (Fin d))
    (B : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (hB : let S0 : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
      let fBar := fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y
      ∀ s t x, |gaussianSmooth (S0 s) fBar x - gaussianSmooth (S0 t) fBar x| ≤
        B (S0 s) (S0 t))
    (hB_sum : let S0 : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
      Summable (fun t ↦ B (S0 (t + 1)) (S0 t)))
    (B_tilde : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (hB_tilde : let gradfBar := fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y
      ∀ S₁ S₂ x, ‖gaussianSmoothGrad S₁ gradfBar x - gaussianSmoothGrad S₂ gradfBar x‖ ≤
        B_tilde S₁ S₂)
    (hB_tilde_le : ∀ t, B_tilde (S (t + 1)) (S t) ≤ M_tilde * eta t) :
    let P := unifSampleMeasure K hK; let st := agsadamIter S f beta theta eps eta x0
    let gradfBar := fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y
    (∀ᵐ ω ∂P, Tendsto (fun t ↦ ‖gradfBar (st ω t).x‖ ^ 2) atTop (𝓝 0)) ∧
      Tendsto (fun t ↦ ∫ ω, ‖gradfBar (st ω t).x‖ ^ 2 ∂P) atTop (𝓝 0) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have hM : ∀ k x, ‖gradf k x‖ ≤ Real.sqrt ((K : ℝ) * lam) := fun k x ↦ by
    have hsingle : ‖gradf k x‖ ^ 2 ≤ ∑ j : Fin K, ‖gradf j x‖ ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin K ↦ ‖gradf j x‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
    have h1 := mul_le_mul_of_nonneg_left (hgrad_bd x) hK_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul] at h1
    exact (Real.le_sqrt_of_sq_le (hsingle.trans h1))
  exact agsadam_convergence hK heps hbetaMax_lt hC0 hC0_le hM_tilde hf hfBar hfStar hM
    S hS_tendsto beta hbeta theta htheta eta alpha heta_nn halpha_anti heta_alpha heta_nsum
    heta_sq_sum heta_theta_sum x0 B hB hB_sum B_tilde hB_tilde hB_tilde_le

/-- Specialization of `agsadam_convergence` using the canonical `B` and `B_tilde` smoothing
bounds and first-order matrix-difference Lipschitz continuity (`‖S (t+1) - S t‖ ≤ c * eta t`
and `Summable (‖S t‖ ^ 2)`). -/
theorem agsadam_convergence_of_norm_sub_le (hK : 1 ≤ K) {L M eps betaMax C0 Ctilde0 c : ℝ}
    (heps : 0 < eps) (hbetaMax_lt : betaMax < 1) (hC0 : 0 < C0) (hC0_le : C0 ≤ Ctilde0)
    (hc : 0 ≤ c)
    {f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ k : Fin K, ∀ x, HasGradientAt (f k) (gradf k x) x)
    (hfBar : TauCeti.HasLipschitzGrad L
      (fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y)
      (fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y))
    {fStar : ℝ} (hfStar : ∀ x, fStar ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, f k x)
    (hM : ∀ k x, ‖gradf k x‖ ≤ M)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ) {eta : ℕ → ℝ}
    (hS_sq_sum : Summable (fun t ↦ ‖S t‖ ^ 2))
    (hS_step : ∀ t, ‖S (t + 1) - S t‖ ≤ c * eta t)
    (beta : ℕ → ℝ) (hbeta : ∀ t, 0 ≤ beta t ∧ beta t ≤ betaMax)
    (theta : ℕ → ℝ) (htheta : ∀ t, 0 ≤ theta t ∧ theta t ≤ 1)
    (alpha : ℕ → ℝ) (heta_nn : ∀ t, 0 ≤ eta t) (halpha_anti : Antitone alpha)
    (heta_alpha : ∀ t, C0 * alpha t ≤ eta t ∧ eta t ≤ Ctilde0 * alpha t)
    (heta_nsum : ¬ Summable eta)
    (heta_sq_sum : Summable (fun t ↦ eta t ^ 2))
    (heta_theta_sum : Summable (fun t ↦ eta t * (1 - theta t)))
    (x0 : EuclideanSpace ℝ (Fin d)) :
    let P := unifSampleMeasure K hK; let st := agsadamIter S f beta theta eps eta x0
    let gradfBar := fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y
    (∀ᵐ ω ∂P, Tendsto (fun t ↦ ‖gradfBar (st ω t).x‖ ^ 2) atTop (𝓝 0)) ∧
      Tendsto (fun t ↦ ∫ ω, ‖gradfBar (st ω t).x‖ ^ 2 ∂P) atTop (𝓝 0) := by
  have hL_nn : 0 ≤ L := hfBar.nonneg
  have hS_tendsto : Tendsto (fun t ↦ ‖S t‖) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hS_sq_sum.tendsto_atTop_zero
  let B : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ :=
    fun S₁ S₂ ↦ (L * (d : ℝ) / 4) * (‖S₁‖ ^ 2 + ‖S₂‖ ^ 2)
  let B_tilde : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ :=
    fun S₁ S₂ ↦ L * ‖S₁ - S₂‖ * Real.sqrt ((d : ℝ) / 2)
  let S0 : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ if t = 0 then 0 else S (t - 1)
  have hB : ∀ s t x,
      |gaussianSmooth (S0 s) (fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y) x -
        gaussianSmooth (S0 t) (fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y) x| ≤
        B (S0 s) (S0 t) := fun s t x ↦ by
    have hs := abs_gaussianSmooth_sub_le hfBar (S0 s) x
    have ht := abs_gaussianSmooth_sub_le hfBar (S0 t) x
    have htri := abs_sub_le (gaussianSmooth (S0 s) (fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y) x)
      ((K : ℝ)⁻¹ * ∑ k : Fin K, f k x)
      (gaussianSmooth (S0 t) (fun y ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, f k y) x)
    rw [abs_sub_comm ((K : ℝ)⁻¹ * ∑ k : Fin K, f k x)] at htri
    dsimp only [B]; linarith
  have hS0_sq_sum : Summable (fun t ↦ ‖S0 t‖ ^ 2) :=
    (summable_nat_add_iff 1).1 (hS_sq_sum.congr fun t ↦ by simp [S0])
  have hB_sum : Summable (fun t ↦ B (S0 (t + 1)) (S0 t)) :=
    (((summable_nat_add_iff 1).2 hS0_sq_sum).add hS0_sq_sum).mul_left (L * (d : ℝ) / 4)
  have hB_tilde : ∀ S₁ S₂ x,
      ‖gaussianSmoothGrad S₁ (fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y) x -
        gaussianSmoothGrad S₂ (fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y) x‖ ≤
        B_tilde S₁ S₂ :=
    norm_gaussianSmoothGrad_sub_gaussianSmoothGrad_le_firstOrder hfBar
  have hB_tilde_le : ∀ t, B_tilde (S (t + 1)) (S t) ≤
      (L * c * Real.sqrt ((d : ℝ) / 2)) * eta t := fun t ↦ by
    dsimp only [B_tilde]
    calc L * ‖S (t + 1) - S t‖ * Real.sqrt ((d : ℝ) / 2)
        ≤ L * (c * eta t) * Real.sqrt ((d : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hS_step t) hL_nn) (by positivity)
      _ = (L * c * Real.sqrt ((d : ℝ) / 2)) * eta t := by ring
  exact agsadam_convergence hK heps hbetaMax_lt hC0 hC0_le (by positivity) hf hfBar hfStar hM S
    hS_tendsto beta hbeta theta htheta eta alpha heta_nn halpha_anti heta_alpha heta_nsum
    heta_sq_sum heta_theta_sum x0 B hB hB_sum B_tilde hB_tilde hB_tilde_le

/-- Specialization of `agsadam_convergence_of_norm_sub_le` when every component `f_k` is itself
`L`-smooth (`TauCeti.HasLipschitzGrad L (f k) (gradf k)`). -/
theorem agsadam_convergence_of_finAvg_smooth (hK : 1 ≤ K) {L M eps betaMax C0 Ctilde0 c : ℝ}
    (heps : 0 < eps) (hbetaMax_lt : betaMax < 1) (hC0 : 0 < C0) (hC0_le : C0 ≤ Ctilde0)
    (hc : 0 ≤ c)
    {f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradf k))
    {fStar : ℝ} (hfStar : ∀ x, fStar ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, f k x)
    (hM : ∀ k x, ‖gradf k x‖ ≤ M)
    (S : ℕ → Matrix (Fin d) (Fin d) ℝ) {eta : ℕ → ℝ}
    (hS_sq_sum : Summable (fun t ↦ ‖S t‖ ^ 2))
    (hS_step : ∀ t, ‖S (t + 1) - S t‖ ≤ c * eta t)
    (beta : ℕ → ℝ) (hbeta : ∀ t, 0 ≤ beta t ∧ beta t ≤ betaMax)
    (theta : ℕ → ℝ) (htheta : ∀ t, 0 ≤ theta t ∧ theta t ≤ 1)
    (alpha : ℕ → ℝ) (heta_nn : ∀ t, 0 ≤ eta t) (halpha_anti : Antitone alpha)
    (heta_alpha : ∀ t, C0 * alpha t ≤ eta t ∧ eta t ≤ Ctilde0 * alpha t)
    (heta_nsum : ¬ Summable eta)
    (heta_sq_sum : Summable (fun t ↦ eta t ^ 2))
    (heta_theta_sum : Summable (fun t ↦ eta t * (1 - theta t)))
    (x0 : EuclideanSpace ℝ (Fin d)) :
    let P := unifSampleMeasure K hK; let st := agsadamIter S f beta theta eps eta x0
    let gradfBar := fun y ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, gradf k y
    (∀ᵐ ω ∂P, Tendsto (fun t ↦ ‖gradfBar (st ω t).x‖ ^ 2) atTop (𝓝 0)) ∧
      Tendsto (fun t ↦ ∫ ω, ‖gradfBar (st ω t).x‖ ^ 2 ∂P) atTop (𝓝 0) :=
  agsadam_convergence_of_norm_sub_le hK heps hbetaMax_lt hC0 hC0_le hc
    (fun k x ↦ hasGradientAt_iff_hasFDerivAt.2
      (((hf k).hasFDerivAt x).congr_fderiv (by ext v; simp)))
    (hasLipschitzGrad_finAvg hK hf) hfStar hM S hS_sq_sum
    hS_step beta hbeta theta htheta alpha heta_nn halpha_anti heta_alpha heta_nsum heta_sq_sum
    heta_theta_sum x0

private lemma norm_diagonal_fin2_le {a b c : ℝ} (hc : 0 ≤ c) (ha : |a| ≤ c) (hb : |b| ≤ c) :
    ‖Matrix.diagonal ![a, b]‖ ≤ c := by
  rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hc]
  intro i
  fin_cases i
  · simpa [Real.norm_eq_abs] using ha
  · simpa [Real.norm_eq_abs] using hb

private lemma abs_huberDeriv_one_le_adam (t : ℝ) : |Optimization.huberDeriv 1 t| ≤ 1 := by
  rw [Optimization.huberDeriv_def]
  exact abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Intended-domain non-vacuity witness for `agsadam_convergence` on `EuclideanSpace ℝ (Fin 2)`
with `K = 2` non-quadratic asymmetric Huber components, non-scalar anisotropic diagonal smoothing
`S t = diag(1/(t+2), 1/(t+3))` (symmetric positive-definite, non-isotropic), `eta t = 1/(t+1)`,
`theta t = 1 - 1/(t+2)`, `beta t = 1/2`, `eps = 1`, and nontrivial initial state `x0 = (1, -1)`. -/
theorem agsadam_witness :
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun k x ↦
      if k = 0 then 2 * Optimization.huber 1 (x 0) + 1 * Optimization.huber 1 (x 1)
      else 1 * Optimization.huber 1 (x 0) + 2 * Optimization.huber 1 (x 1)
    let gradf : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun k x ↦
      if k = 0 then
        WithLp.toLp 2 ![2 * Optimization.huberDeriv 1 (x 0), 1 * Optimization.huberDeriv 1 (x 1)]
      else
        WithLp.toLp 2 ![1 * Optimization.huberDeriv 1 (x 0), 2 * Optimization.huberDeriv 1 (x 1)]
    let S : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
      Matrix.diagonal ![((t : ℝ) + 2)⁻¹, ((t : ℝ) + 3)⁻¹]
    let beta : ℕ → ℝ := fun _ ↦ 1 / 2
    let theta : ℕ → ℝ := fun t ↦ 1 - ((t : ℝ) + 2)⁻¹
    let eta : ℕ → ℝ := fun t ↦ 1 / ((t : ℝ) + 1)
    let eps : ℝ := 1
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let P := unifSampleMeasure 2 (by norm_num)
    let st := agsadamIter S f beta theta eps eta x0
    let gradfBar := fun y ↦ (2 : ℝ)⁻¹ • ∑ k : Fin 2, gradf k y
    (∀ t, (S t).PosDef ∧ S t 0 0 ≠ S t 1 1) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ ‖gradfBar (st ω t).x‖ ^ 2) atTop (𝓝 0)) ∧
      Tendsto (fun t ↦ ∫ ω, ‖gradfBar (st ω t).x‖ ^ 2 ∂P) atTop (𝓝 0) := by
  intro f gradf S beta theta eta eps x0 P st gradfBar
  have hS_aniso : ∀ t, (S t).PosDef ∧ S t 0 0 ≠ S t 1 1 := fun t ↦ by
    refine ⟨Matrix.posDef_diagonal_iff.2 fun i ↦ ?_, ?_⟩
    · rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
      · simp only [Fin.isValue, Matrix.cons_val_zero]; positivity
      · simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]; positivity
    · simp only [S, Fin.isValue, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, ne_eq, inv_inj]
      linarith
  have hf_smooth : ∀ k : Fin 2, TauCeti.HasLipschitzGrad 2 (f k) (gradf k) := fun k ↦ by
    fin_cases k <;>
      exact huber2D_hasLipschitzGrad (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hfStar : ∀ x, (0 : ℝ) ≤ (2 : ℝ)⁻¹ * ∑ k : Fin 2, f k x := fun x ↦ by
    rw [Fin.sum_univ_two]; dsimp only [f]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    linarith [Optimization.huber_nonneg zero_le_one (x 0),
      Optimization.huber_nonneg zero_le_one (x 1)]
  have hM : ∀ k x, ‖gradf k x‖ ≤ 3 := fun k x ↦ by
    have hsq : ‖gradf k x‖ ^ 2 ≤ (3 : ℝ) ^ 2 := by
      have h0 : Optimization.huberDeriv 1 (x 0) ^ 2 ≤ 1 := by
        simpa [sq_abs] using sq_le_sq' (abs_le.1 (abs_huberDeriv_one_le_adam (x 0))).1
          (abs_le.1 (abs_huberDeriv_one_le_adam (x 0))).2
      have h1 : Optimization.huberDeriv 1 (x 1) ^ 2 ≤ 1 := by
        simpa [sq_abs] using sq_le_sq' (abs_le.1 (abs_huberDeriv_one_le_adam (x 1))).1
          (abs_le.1 (abs_huberDeriv_one_le_adam (x 1))).2
      rcases Fin.exists_fin_two.1 ⟨k, rfl⟩ with rfl | rfl
      · have hg0 : gradf 0 x = WithLp.toLp 2
            ![2 * Optimization.huberDeriv 1 (x 0), 1 * Optimization.huberDeriv 1 (x 1)] := rfl
        rw [hg0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Fin.isValue, Real.norm_eq_abs, sq_abs,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        nlinarith
      · have hg1 : gradf 1 x = WithLp.toLp 2
            ![1 * Optimization.huberDeriv 1 (x 0), 2 * Optimization.huberDeriv 1 (x 1)] := rfl
        rw [hg1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Fin.isValue, Real.norm_eq_abs, sq_abs,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        nlinarith
    exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
  have hrm_iff := ProbabilityTheory.isRobbinsMonroStepSize_iff.1
    ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ
  have hS_norm_le : ∀ t, ‖S t‖ ≤ eta t := fun t ↦ by
    dsimp only [S, eta]; rw [one_div]
    refine norm_diagonal_fin2_le (by positivity) ?_ ?_ <;>
      · rw [abs_of_nonneg (by positivity)]
        exact inv_anti₀ (by positivity) (by linarith)
  have hS_sq_sum : Summable (fun t ↦ ‖S t‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun t ↦ pow_le_pow_left₀ (norm_nonneg _) (hS_norm_le t) 2) hrm_iff.2.2
  have hS_step : ∀ t, ‖S (t + 1) - S t‖ ≤ 1 * eta t := fun t ↦ by
    have hdiag : S (t + 1) - S t = Matrix.diagonal
        ![(((t : ℝ) + 1 + 2)⁻¹ - ((t : ℝ) + 2)⁻¹),
          (((t : ℝ) + 1 + 3)⁻¹ - ((t : ℝ) + 3)⁻¹)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S, Nat.cast_add, Nat.cast_one]
    rw [hdiag, one_mul]; dsimp only [eta]; rw [one_div]
    refine norm_diagonal_fin2_le (by positivity) ?_ ?_
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (inv_anti₀ (by positivity) (by linarith)))]
      linarith [inv_pos.2 (by positivity : (0 : ℝ) < (t : ℝ) + 1 + 2),
        inv_anti₀ (by positivity : (0 : ℝ) < (t : ℝ) + 1)
          (by linarith : (t : ℝ) + 1 ≤ (t : ℝ) + 2)]
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (inv_anti₀ (by positivity) (by linarith)))]
      linarith [inv_pos.2 (by positivity : (0 : ℝ) < (t : ℝ) + 1 + 3),
        inv_anti₀ (by positivity : (0 : ℝ) < (t : ℝ) + 1)
          (by linarith : (t : ℝ) + 1 ≤ (t : ℝ) + 3)]
  have heta_anti : Antitone eta := fun m n hmn ↦ by
    dsimp only [eta]; rw [one_div, one_div]
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have htheta_bd : ∀ t, 0 ≤ theta t ∧ theta t ≤ 1 := fun t ↦ by
    dsimp only [theta]
    exact ⟨by linarith [inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ (t : ℝ) + 2)],
      by linarith [inv_pos.2 (by positivity : (0 : ℝ) < (t : ℝ) + 2)]⟩
  have heta_theta_sum : Summable (fun t ↦ eta t * (1 - theta t)) := by
    refine Summable.of_nonneg_of_le
      (fun t ↦ mul_nonneg (hrm_iff.1 t) (sub_nonneg.2 (htheta_bd t).2))
      (fun t ↦ ?_) hrm_iff.2.2
    dsimp only [eta, theta]; rw [one_div, sub_sub_cancel, sq]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by linarith)) (by positivity)
  have hconv := agsadam_convergence_of_finAvg_smooth (by norm_num : 1 ≤ 2)
    (heps := zero_lt_one) (hbetaMax_lt := (by norm_num : (1 / 2 : ℝ) < 1))
    (hC0 := zero_lt_one) (hC0_le := le_rfl) (hc := zero_le_one)
    hf_smooth hfStar hM S hS_sq_sum hS_step
    beta (fun _ ↦ ⟨by norm_num, le_rfl⟩) theta htheta_bd eta hrm_iff.1 heta_anti
    (fun _ ↦ ⟨by ring_nf; rfl, by ring_nf; rfl⟩) hrm_iff.2.1 hrm_iff.2.2 heta_theta_sum x0
  exact ⟨hS_aniso, hconv.1, hconv.2⟩

end Theorem51

end Papers.arxiv_2411_11747

end
