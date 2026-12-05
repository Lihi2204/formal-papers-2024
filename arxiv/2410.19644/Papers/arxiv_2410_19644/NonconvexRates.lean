module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Chayti, Nikita Doikov, Martin
   Jaggi, "Improving Stochastic Cubic Newton with Momentum", arXiv:2410.19644,
   https://arxiv.org/abs/2410.19644. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19644.CubicStep
public import Papers.arxiv_2410_19644.MomentumBounds

/-!
# Nonconvex Convergence Rates for Stochastic Cubic Newton with Momentum

Non-asymptotic second-order stationarity convergence rates and iteration complexity bounds for
general nonconvex optimization with Lipschitz continuous Hessian from Chayti, Doikov, and Jaggi,
*Improving Stochastic Cubic Newton with Momentum* (`arXiv:2410.19644`), together with a concrete
nontrivial stochastic execution witness establishing joint intended-domain non-vacuity. All proofs
use standard Lean axioms only.

## Main declarations and source correspondence

* Section 2.1 (`\eqref{PreviousRes}`): `avg_cubic_newton_progress_le`, `plain_scn_nonconvex_rate`.
* Section 3.2 & Appendix C.3: `nonconvex_convergence_rate`,
  `nonconvex_rate_alpha_beta_one`.
* Section 3.2 & Appendix C.3 (`\eqref{ChoiceOfParams}`):
  `scnm_default_params_algebraic_bound`, `nonconvex_convergence_rate_default_params`.
* Section 3.2 (`\eqref{NCVrate}`) & Appendix C.3: `ncvHessEffCubeT`, `ncvOptM`,
  `ncv_opt_M_algebraic_bound`, `nonconvex_convergence_rate_opt_M` (repaired per
  `README.md#formalization-notes`: exponent `2 / 7` on the effective cubic Hessian variance
  in `ncvOptM` and `F0 ^ (3 / 4)` in the initial Hessian noise rate term).
* Section 1 (Table 1): `ncvIterComplexity`, `ncvIterComplexity_zero_init`,
  `nonconvex_iteration_complexity`.
* Joint non-vacuity witness: `exists_nontrivial_nonconvex_scnm_run`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_19644

open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### 1. Averaged One-Step Telescoping and Baseline SCN Rate -/

section Telescoping

variable {d : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}

private lemma one_step_scaled_pointwise {L M : ℝ} (hM : 0 < M) (hLM : L ≤ M)
    (hf : TauCeti.HasLipschitzHessian L f) {g0 : EuclideanSpace ℝ (Fin d)}
    {H0 : Matrix (Fin d) (Fin d) ℝ} (hH : H0.IsSymm)
    {x0 xNext : EuclideanSpace ℝ (Fin d)} (hstep : IsCubicStep M g0 H0 x0 xNext) :
    (1 / 1008 : ℝ) * accuracyMeasure f M xNext +
        (M ^ ((3 : ℝ) / 2) / 72) * ‖xNext - x0‖ ^ (3 : ℕ) ≤
      Real.sqrt M * (f x0 - f xNext) + 4 * ‖g0 - gradient f x0‖ ^ ((3 : ℝ) / 2) +
        (73 / M ^ ((3 : ℝ) / 2)) * ‖H0 - hessianMatrix f x0‖ ^ (3 : ℕ) := by
  have hsqrtM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hM32 : 0 < M ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hM _
  have hmul := mul_le_mul_of_nonneg_left
    (one_step_cubic_newton_progress hM hLM hf hH hstep) hsqrtM.le
  have hsqrtM_mul_M : Real.sqrt M * M = M ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]; conv_lhs => rhs; rw [← Real.rpow_one M]
    rw [← Real.rpow_add hM]; norm_num
  have hsqrtM_div_M2 : Real.sqrt M / M ^ (2 : ℕ) = 1 / M ^ ((3 : ℝ) / 2) := by
    have hM2 : Real.sqrt M * M ^ ((3 : ℝ) / 2) = M ^ (2 : ℕ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hM, ← Real.rpow_natCast M 2]; norm_num
    rw [← hM2]; field_simp [hsqrtM.ne', hM32.ne']
  rw [mul_sub, mul_sub, mul_add,
    show Real.sqrt M * ((1 / (1008 * Real.sqrt M)) * accuracyMeasure f M xNext) =
      (1 / 1008 : ℝ) * accuracyMeasure f M xNext by field_simp [hsqrtM.ne'],
    show Real.sqrt M * (M * ‖x0 - xNext‖ ^ (3 : ℕ) / 72) =
      (M ^ ((3 : ℝ) / 2) / 72) * ‖xNext - x0‖ ^ (3 : ℕ) by
      rw [norm_sub_rev x0 xNext, ← hsqrtM_mul_M]; ring,
    show Real.sqrt M * (4 * ‖gradient f x0 - g0‖ ^ ((3 : ℝ) / 2) / Real.sqrt M) =
      4 * ‖g0 - gradient f x0‖ ^ ((3 : ℝ) / 2) by
      rw [norm_sub_rev (gradient f x0) g0]; field_simp [hsqrtM.ne'],
    show Real.sqrt M * (73 * ‖hessianMatrix f x0 - H0‖ ^ (3 : ℕ) / M ^ (2 : ℕ)) =
      (73 / M ^ ((3 : ℝ) / 2)) * ‖H0 - hessianMatrix f x0‖ ^ (3 : ℕ) by
      rw [norm_sub_rev (hessianMatrix f x0) H0,
        show Real.sqrt M * (73 * ‖H0 - hessianMatrix f x0‖ ^ (3 : ℕ) / M ^ (2 : ℕ)) =
          73 * (Real.sqrt M / M ^ (2 : ℕ)) * ‖H0 - hessianMatrix f x0‖ ^ (3 : ℕ) by ring,
        hsqrtM_div_M2]; ring] at hmul
  linarith

/-- Time-averaged telescoping progress inequality for inexact Stochastic Cubic Newton over `T ≥ 1`
steps. -/
theorem avg_cubic_newton_progress_le [IsFiniteMeasure μ] {L M fStar F0 : ℝ} {T : ℕ}
    (hM : 0 < M) (hLM : L ≤ M) (hf : TauCeti.HasLipschitzHessian L f)
    (hf_lb : ∀ z, fStar ≤ f z) (hF0 : ∫ ω, (f (x 0 ω) - fStar) ∂μ ≤ F0)
    (hH_symm : ∀ t < T, ∀ ω, (H t ω).IsSymm)
    (hstep : ∀ t < T, ∀ ω, IsCubicStep M (g t ω) (H t ω) (x t ω) (x (t + 1) ω))
    (hf_int : ∀ t ≤ T, Integrable (fun ω ↦ f (x t ω)) μ)
    (hmu_int : ∀ t < T, Integrable (fun ω ↦ accuracyMeasure f M (x (t + 1) ω)) μ)
    (hr_int : ∀ t < T, Integrable (fun ω ↦ ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ)) μ)
    (hg_int : ∀ t < T, Integrable (fun ω ↦ ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2)) μ)
    (hH_int : ∀ t < T, Integrable (fun ω ↦ ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ)) μ)
    (hT : 1 ≤ T) :
    (1 / 1008 : ℝ) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, accuracyMeasure f M (x (t + 1) ω) ∂μ) ≤
      Real.sqrt M * F0 / (T : ℝ) -
        (M ^ ((3 : ℝ) / 2) / 72) *
          ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ) +
        4 * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ) +
        (73 / M ^ ((3 : ℝ) / 2)) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          ∫ ω, ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) ∂μ) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsum := Finset.sum_le_sum fun t ht ↦ by
    have htT : t < T := Finset.mem_range.mp ht
    have hft := hf_int t (le_of_lt htT); have hft1 := hf_int (t + 1) (Nat.succ_le_of_lt htT)
    have hdiff : Integrable (fun ω ↦ f (x t ω) - f (x (t + 1) ω)) μ := hft.sub hft1
    have hL_int : Integrable (fun ω ↦ (1 / 1008 : ℝ) * accuracyMeasure f M (x (t + 1) ω) +
        (M ^ ((3 : ℝ) / 2) / 72) * ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ)) μ :=
      ((hmu_int t htT).const_mul _).add ((hr_int t htT).const_mul _)
    have hR1_int : Integrable (fun ω ↦ Real.sqrt M * (f (x t ω) - f (x (t + 1) ω)) +
        4 * ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2)) μ :=
      (hdiff.const_mul _).add ((hg_int t htT).const_mul _)
    have hR_int : Integrable (fun ω ↦ Real.sqrt M * (f (x t ω) - f (x (t + 1) ω)) +
        4 * ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) +
        (73 / M ^ ((3 : ℝ) / 2)) * ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ)) μ :=
      hR1_int.add ((hH_int t htT).const_mul _)
    have hm := integral_mono hL_int hR_int fun ω ↦
      one_step_scaled_pointwise hM hLM hf (hH_symm t htT ω) (hstep t htT ω)
    rw [integral_add ((hmu_int t htT).const_mul _) ((hr_int t htT).const_mul _),
      integral_add hR1_int ((hH_int t htT).const_mul _),
      integral_add (hdiff.const_mul _) ((hg_int t htT).const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_sub hft hft1] at hm
    exact hm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_range_sub' (fun t ↦ ∫ ω, f (x t ω) ∂μ) T] at hsum
  have hgap : (∫ ω, f (x 0 ω) ∂μ) - ∫ ω, f (x T ω) ∂μ ≤ F0 := by
    rw [← integral_sub (hf_int 0 (Nat.zero_le T)) (hf_int T le_rfl)]
    exact (integral_mono ((hf_int 0 (Nat.zero_le T)).sub (hf_int T le_rfl))
      ((hf_int 0 (Nat.zero_le T)).sub (integrable_const fStar))
      fun ω ↦ sub_le_sub_left (hf_lb (x T ω)) (f (x 0 ω))).trans hF0
  have hdiv := mul_le_mul_of_nonneg_left
    (show (1 / 1008 : ℝ) * ∑ t ∈ Finset.range T, ∫ ω, accuracyMeasure f M (x (t + 1) ω) ∂μ +
          (M ^ ((3 : ℝ) / 2) / 72) * ∑ t ∈ Finset.range T,
            ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ ≤
        Real.sqrt M * F0 +
          4 * ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ +
          (73 / M ^ ((3 : ℝ) / 2)) * ∑ t ∈ Finset.range T,
            ∫ ω, ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) ∂μ by
      linarith [mul_le_mul_of_nonneg_left hgap (Real.sqrt_nonneg M)])
    (show (0 : ℝ) ≤ 1 / (T : ℝ) by positivity)
  rw [mul_add, mul_add, mul_add] at hdiv
  linarith [hdiv, show (1 / (T : ℝ)) * (Real.sqrt M * F0) = Real.sqrt M * F0 / (T : ℝ) by ring]

/-- Baseline nonconvex rate for Stochastic Cubic Newton without momentum: dropping the negative
step-norm term yields an upper bound in terms of per-step gradient and Hessian error bounds. -/
theorem plain_scn_nonconvex_rate [IsFiniteMeasure μ] {L M fStar F0 E_g E_h : ℝ} {T : ℕ}
    (hM : 0 < M) (hLM : L ≤ M) (hf : TauCeti.HasLipschitzHessian L f)
    (hf_lb : ∀ z, fStar ≤ f z) (hF0 : ∫ ω, (f (x 0 ω) - fStar) ∂μ ≤ F0)
    (hH_symm : ∀ t < T, ∀ ω, (H t ω).IsSymm)
    (hstep : ∀ t < T, ∀ ω, IsCubicStep M (g t ω) (H t ω) (x t ω) (x (t + 1) ω))
    (hf_int : ∀ t ≤ T, Integrable (fun ω ↦ f (x t ω)) μ)
    (hmu_int : ∀ t < T, Integrable (fun ω ↦ accuracyMeasure f M (x (t + 1) ω)) μ)
    (hr_int : ∀ t < T, Integrable (fun ω ↦ ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ)) μ)
    (hg_int : ∀ t < T, Integrable (fun ω ↦ ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2)) μ)
    (hH_int : ∀ t < T, Integrable (fun ω ↦ ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ)) μ)
    (hEg : ∀ t < T, ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤ E_g)
    (hEh : ∀ t < T, ∫ ω, ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) ∂μ ≤ E_h)
    (hT : 1 ≤ T) :
    (1 / 1008 : ℝ) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, accuracyMeasure f M (x (t + 1) ω) ∂μ) ≤
      Real.sqrt M * F0 / (T : ℝ) + 4 * E_g + (73 / M ^ ((3 : ℝ) / 2)) * E_h := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hprog := avg_cubic_newton_progress_le hM hLM hf hf_lb hF0 hH_symm hstep hf_int hmu_int
    hr_int hg_int hH_int hT
  have hr_drop : 0 ≤ (M ^ ((3 : ℝ) / 2) / 72) *
      ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ) :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg hM.le _) (by norm_num)) (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3))
  have havg {φ : ℕ → ℝ} {C : ℝ} (hφ : ∀ t < T, φ t ≤ C) :
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, φ t ≤ C :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦ hφ t (Finset.mem_range.mp ht))
      (by positivity)).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hT_pos.ne'])
  linarith [mul_le_mul_of_nonneg_left (havg hEg) (by norm_num : (0 : ℝ) ≤ 4),
    mul_le_mul_of_nonneg_left (havg hEh)
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 73) (Real.rpow_nonneg hM.le ((3 : ℝ) / 2)))]

end Telescoping

/-! ### 2. General Nonconvex Convergence Rate for Momentum SCN -/

section NonconvexRates

variable {d : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
  {gradOracle : ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
  {hessOracle : ℕ → EuclideanSpace ℝ (Fin d) → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- General nonconvex convergence rate for Stochastic Cubic Newton with Implicit-Transport
gradient momentum and Heavy-Ball Hessian momentum under `scnmCondition L M α β`. -/
theorem nonconvex_convergence_rate {L M α β σ_g0 σ_g σ_h0 σ_h δ_h fStar F0 : ℝ} {T : ℕ}
    (hM : 0 < M) (hLM : L ≤ M) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hcond : scnmCondition L M α β)
    (hσg0 : 0 ≤ σ_g0) (hσg : 0 ≤ σ_g) (hσh0 : 0 ≤ σ_h0) (hσh : 0 ≤ σ_h) (hδh : 0 ≤ δ_h)
    (hf : TauCeti.HasLipschitzHessian L f) (hf_lb : ∀ z, fStar ≤ f z)
    (hF0 : ∫ ω, (f (x 0 ω) - fStar) ∂μ ≤ F0)
    (hg : IsITGradMomentum α x g gradOracle) (hH : IsHBHessMomentum β x H hessOracle)
    (hH_symm : ∀ t < T, ∀ ω, (H t ω).IsSymm)
    (hstep : ∀ t < T, ∀ ω, IsCubicStep M (g t ω) (H t ω) (x t ω) (x (t + 1) ω))
    (hx_meas : ∀ s, AEStronglyMeasurable (x s) μ)
    (hg0_meas : AEStronglyMeasurable (g 0) μ) (hH0_meas : AEStronglyMeasurable (H 0) μ)
    (hf_int : ∀ t ≤ T, Integrable (fun ω ↦ f (x t ω)) μ)
    (hmu_int : ∀ t < T, Integrable (fun ω ↦ accuracyMeasure f M (x (t + 1) ω)) μ)
    (hr_int : ∀ k, Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ)) μ)
    (hn0_int : Integrable (fun ω ↦ ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2)) μ)
    (hn0_bound : ∫ ω, ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤ σ_g0 ^ ((3 : ℝ) / 2))
    (hn : IsMartingaleDifference
      (fun k ω ↦ gradOracle (k + 1) (transportPoint α (x k ω) (x (k + 1) ω)) ω -
        gradient f (transportPoint α (x k ω) (x (k + 1) ω))) ℱ μ)
    (hn_L2 : ∀ k, MemLp (fun ω ↦ gradOracle (k + 1) (transportPoint α (x k ω) (x (k + 1) ω)) ω -
        gradient f (transportPoint α (x k ω) (x (k + 1) ω))) 2 μ)
    (hn_var : ∀ k, ∫ ω, ‖gradOracle (k + 1) (transportPoint α (x k ω) (x (k + 1) ω)) ω -
        gradient f (transportPoint α (x k ω) (x (k + 1) ω))‖ ^ (2 : ℕ) ∂μ ≤ σ_g ^ (2 : ℕ))
    (hN0_int : Integrable (fun ω ↦ ‖H 0 ω - hessianMatrix f (x 0 ω)‖ ^ (3 : ℕ)) μ)
    (hN0_cube : ∫ ω, ‖H 0 ω - hessianMatrix f (x 0 ω)‖ ^ (3 : ℕ) ∂μ ≤ σ_h0 ^ (3 : ℕ))
    (hN_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω)))
    (hN_symm : ∀ k, ∀ᵐ ω ∂μ,
      (hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω)).IsSymm)
    (hN_mean : ∀ k,
      μ[fun ω ↦ hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω) | ℱ k] =ᵐ[μ] 0)
    (hN_var : ∀ k, ∀ᵐ ω ∂μ, μ[fun ω' ↦ (hessOracle (k + 1) (x (k + 1) ω') ω' -
        hessianMatrix f (x (k + 1) ω')) ^ (2 : ℕ) | ℱ k] ω ≤
        σ_h ^ (2 : ℕ) • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hN_bdd : ∀ k, ∀ᵐ ω ∂μ,
      ‖hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω)‖ ≤ δ_h)
    (hT : 1 ≤ T) :
    (1 / 1008 : ℝ) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, accuracyMeasure f M (x (t + 1) ω) ∂μ) ≤
      Real.sqrt M * F0 / (T : ℝ) +
        12 / (α * (T : ℝ)) * σ_g0 ^ ((3 : ℝ) / 2) +
        4 * Real.sqrt 3 * α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) +
        730 / (M ^ ((3 : ℝ) / 2) * β * (T : ℝ)) * σ_h0 ^ (3 : ℕ) +
        73 / M ^ ((3 : ℝ) / 2) * (β ^ ((3 : ℝ) / 2) * hessEffCubeVar d σ_h δ_h β) := by
  have hprog := avg_cubic_newton_progress_le hM hLM hf hf_lb hF0 hH_symm hstep hf_int hmu_int
    (fun t _ ↦ hr_int t)
    (fun t _ ↦ integrable_norm_it_grad_error_rpow hα0 hα1 hf hg hx_meas hg0_meas hn0_int hr_int
      hn hn_L2 t)
    (fun t _ ↦ integrable_norm_hb_hess_error_cube hβ0 hβ1 hf hH hx_meas hH0_meas hN0_int hr_int
      hN_meas hN_bdd t) hT
  have hgrad := it_grad_momentum_bound hα0 hα1 hσg0 hσg hf hg hn0_int hn0_bound hr_int hn hn_L2
    hn_var hT
  have hhess := hb_hess_momentum_bound hβ0 hβ1 hσh0 hσh hδh hf hH hN0_int hN0_cube hr_int
    hN_meas hN_symm hN_mean hN_var hN_bdd hT
  set R : ℝ := (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ
  have hR_nn : 0 ≤ R := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3)
  have h4g := mul_le_mul_of_nonneg_left hgrad (by norm_num : (0 : ℝ) ≤ 4)
  have h73h := mul_le_mul_of_nonneg_left hhess
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 73) (Real.rpow_nonneg hM.le ((3 : ℝ) / 2)))
  have hcancel := mul_nonpos_of_nonpos_of_nonneg
    (scnmCondition_damped_le_zero hf.nonneg hM hα0 hα1 hβ0 hcond) hR_nn
  rw [mul_add, mul_add] at h4g h73h; rw [sub_mul, add_mul] at hcancel
  linarith [hprog, h4g, h73h, hcancel,
    show 4 * (3 / (α * (T : ℝ)) * σ_g0 ^ ((3 : ℝ) / 2)) =
      12 / (α * (T : ℝ)) * σ_g0 ^ ((3 : ℝ) / 2) by ring,
    show 4 * (Real.sqrt 3 * α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2)) =
      4 * Real.sqrt 3 * α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) by ring,
    show 4 * (Real.sqrt 3 * (1 - α) ^ ((3 : ℝ) / 2) * L ^ ((3 : ℝ) / 2) / α ^ (3 : ℕ) * R) =
      4 * Real.sqrt 3 * (1 - α) ^ ((3 : ℝ) / 2) * L ^ ((3 : ℝ) / 2) / α ^ (3 : ℕ) * R by ring,
    show 73 / M ^ ((3 : ℝ) / 2) * (10 / (β * (T : ℝ)) * σ_h0 ^ (3 : ℕ)) =
      730 / (M ^ ((3 : ℝ) / 2) * β * (T : ℝ)) * σ_h0 ^ (3 : ℕ) by ring,
    show 73 / M ^ ((3 : ℝ) / 2) * (9 * (1 - β) * L ^ (3 : ℕ) / β ^ (3 : ℕ) * R) =
      73 / M ^ ((3 : ℝ) / 2) * (9 * (1 - β) * L ^ (3 : ℕ) / β ^ (3 : ℕ)) * R by ring]

/-- No-momentum sanity check at `α = 1, β = 1`: iterate-bias terms vanish identically for any
`M ≥ L` without requiring `scnmCondition`. -/
theorem nonconvex_rate_alpha_beta_one {L M σ_g0 σ_g σ_h0 σ_h δ_h fStar F0 : ℝ} {T : ℕ}
    (hM : 0 < M) (hLM : L ≤ M)
    (hσg0 : 0 ≤ σ_g0) (hσg : 0 ≤ σ_g) (hσh0 : 0 ≤ σ_h0) (hσh : 0 ≤ σ_h) (hδh : 0 ≤ δ_h)
    (hf : TauCeti.HasLipschitzHessian L f) (hf_lb : ∀ z, fStar ≤ f z)
    (hF0 : ∫ ω, (f (x 0 ω) - fStar) ∂μ ≤ F0)
    (hg : IsITGradMomentum 1 x g gradOracle) (hH : IsHBHessMomentum 1 x H hessOracle)
    (hH_symm : ∀ t < T, ∀ ω, (H t ω).IsSymm)
    (hstep : ∀ t < T, ∀ ω, IsCubicStep M (g t ω) (H t ω) (x t ω) (x (t + 1) ω))
    (hx_meas : ∀ s, AEStronglyMeasurable (x s) μ)
    (hg0_meas : AEStronglyMeasurable (g 0) μ) (hH0_meas : AEStronglyMeasurable (H 0) μ)
    (hf_int : ∀ t ≤ T, Integrable (fun ω ↦ f (x t ω)) μ)
    (hmu_int : ∀ t < T, Integrable (fun ω ↦ accuracyMeasure f M (x (t + 1) ω)) μ)
    (hr_int : ∀ k, Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ)) μ)
    (hn0_int : Integrable (fun ω ↦ ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2)) μ)
    (hn0_bound : ∫ ω, ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤ σ_g0 ^ ((3 : ℝ) / 2))
    (hn : IsMartingaleDifference
      (fun k ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)) ℱ μ)
    (hn_L2 : ∀ k, MemLp (fun ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω -
        gradient f (x (k + 1) ω)) 2 μ)
    (hn_var : ∀ k, ∫ ω, ‖gradOracle (k + 1) (x (k + 1) ω) ω -
        gradient f (x (k + 1) ω)‖ ^ (2 : ℕ) ∂μ ≤ σ_g ^ (2 : ℕ))
    (hN0_int : Integrable (fun ω ↦ ‖H 0 ω - hessianMatrix f (x 0 ω)‖ ^ (3 : ℕ)) μ)
    (hN0_cube : ∫ ω, ‖H 0 ω - hessianMatrix f (x 0 ω)‖ ^ (3 : ℕ) ∂μ ≤ σ_h0 ^ (3 : ℕ))
    (hN_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω)))
    (hN_symm : ∀ k, ∀ᵐ ω ∂μ,
      (hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω)).IsSymm)
    (hN_mean : ∀ k,
      μ[fun ω ↦ hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω) | ℱ k] =ᵐ[μ] 0)
    (hN_var : ∀ k, ∀ᵐ ω ∂μ, μ[fun ω' ↦ (hessOracle (k + 1) (x (k + 1) ω') ω' -
        hessianMatrix f (x (k + 1) ω')) ^ (2 : ℕ) | ℱ k] ω ≤
        σ_h ^ (2 : ℕ) • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hN_bdd : ∀ k, ∀ᵐ ω ∂μ,
      ‖hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω)‖ ≤ δ_h)
    (hT : 1 ≤ T) :
    (1 / 1008 : ℝ) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, accuracyMeasure f M (x (t + 1) ω) ∂μ) ≤
      Real.sqrt M * F0 / (T : ℝ) +
        12 / (T : ℝ) * σ_g0 ^ ((3 : ℝ) / 2) + 4 * Real.sqrt 3 * σ_g ^ ((3 : ℝ) / 2) +
        730 / (M ^ ((3 : ℝ) / 2) * (T : ℝ)) * σ_h0 ^ (3 : ℕ) +
        73 / M ^ ((3 : ℝ) / 2) * hessEffCubeVar d σ_h δ_h 1 := by
  have htr : (fun k ω ↦ gradOracle (k + 1) (transportPoint 1 (x k ω) (x (k + 1) ω)) ω -
      gradient f (transportPoint 1 (x k ω) (x (k + 1) ω))) =
      fun k ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω) := by
    ext k ω; rw [transportPoint_one]
  have hn' : IsMartingaleDifference
      (fun k ω ↦ gradOracle (k + 1) (transportPoint 1 (x k ω) (x (k + 1) ω)) ω -
        gradient f (transportPoint 1 (x k ω) (x (k + 1) ω))) ℱ μ := htr ▸ hn
  have hn_L2' : ∀ k, MemLp (fun ω ↦ gradOracle (k + 1) (transportPoint 1 (x k ω) (x (k + 1) ω)) ω -
      gradient f (transportPoint 1 (x k ω) (x (k + 1) ω))) 2 μ := fun k ↦ by
    simpa only [transportPoint_one] using hn_L2 k
  have hn_var' : ∀ k, ∫ ω, ‖gradOracle (k + 1) (transportPoint 1 (x k ω) (x (k + 1) ω)) ω -
      gradient f (transportPoint 1 (x k ω) (x (k + 1) ω))‖ ^ (2 : ℕ) ∂μ ≤ σ_g ^ (2 : ℕ) :=
    fun k ↦ by simpa only [transportPoint_one] using hn_var k
  have hprog := avg_cubic_newton_progress_le hM hLM hf hf_lb hF0 hH_symm hstep hf_int hmu_int
    (fun t _ ↦ hr_int t)
    (fun t _ ↦ integrable_norm_it_grad_error_rpow zero_lt_one le_rfl hf hg hx_meas hg0_meas hn0_int
      hr_int hn' hn_L2' t)
    (fun t _ ↦ integrable_norm_hb_hess_error_cube zero_lt_one le_rfl hf hH hx_meas hH0_meas hN0_int
      hr_int hN_meas hN_bdd t) hT
  have hgrad := it_grad_momentum_bound zero_lt_one le_rfl hσg0 hσg hf hg hn0_int hn0_bound hr_int
    hn' hn_L2' hn_var' hT
  have hhess := hb_hess_momentum_bound zero_lt_one le_rfl hσh0 hσh hδh hf hH hN0_int hN0_cube
    hr_int hN_meas hN_symm hN_mean hN_var hN_bdd hT
  simp only [sub_self, Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0), Real.one_rpow, one_mul,
    mul_one, mul_zero, zero_mul, zero_div, add_zero] at hgrad hhess
  have hr_nn : 0 ≤ (M ^ ((3 : ℝ) / 2) / 72) *
      ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ) :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg hM.le _) (by norm_num)) (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3))
  have h4g := mul_le_mul_of_nonneg_left hgrad (by norm_num : (0 : ℝ) ≤ 4)
  have h73h := mul_le_mul_of_nonneg_left hhess
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 73) (Real.rpow_nonneg hM.le ((3 : ℝ) / 2)))
  rw [mul_add] at h4g h73h
  linarith [hprog, h4g, h73h, hr_nn,
    show 4 * (3 / (T : ℝ) * σ_g0 ^ ((3 : ℝ) / 2)) = 12 / (T : ℝ) * σ_g0 ^ ((3 : ℝ) / 2) by ring,
    show 4 * (Real.sqrt 3 * σ_g ^ ((3 : ℝ) / 2)) = 4 * Real.sqrt 3 * σ_g ^ ((3 : ℝ) / 2) by ring,
    show (73 / M ^ ((3 : ℝ) / 2)) * (10 / (T : ℝ) * σ_h0 ^ (3 : ℕ)) =
      730 / (M ^ ((3 : ℝ) / 2) * (T : ℝ)) * σ_h0 ^ (3 : ℕ) by ring]

/-! ### 3. Default Momentum Schedules -/

private lemma four_mul_sqrt_three_le_eight : 4 * Real.sqrt 3 ≤ 8 := by
  linarith [Real.sqrt_le_iff.mpr (show (0 : ℝ) ≤ 2 ∧ (3 : ℝ) ≤ 2 ^ 2 by norm_num)]

private lemma four_mul_sqrt_three_mul_ten_rpow_le :
    4 * Real.sqrt 3 * (10 : ℝ) ^ ((3 : ℝ) / 4) ≤ 40 := by
  have h4 : (4 * Real.sqrt 3 * (10 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) ≤ (40 : ℝ) ^ (4 : ℕ) := by
    have h10 : ((10 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = 1000 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [mul_pow, mul_pow, show (Real.sqrt 3) ^ (4 : ℕ) = ((Real.sqrt 3) ^ (2 : ℕ)) ^ (2 : ℕ) by
        ring, Real.sq_sqrt (by norm_num), h10]; norm_num
  by_contra hlt; push Not at hlt
  linarith [pow_lt_pow_left₀ hlt (by norm_num : (0 : ℝ) ≤ 40) (by norm_num : 4 ≠ 0)]

private lemma cube_le_hessEffCubeVar {d : ℕ} {σ_h δ_h β : ℝ} (hσ : 0 ≤ σ_h) (hδ : 0 ≤ δ_h)
    (hβ : 0 ≤ β) : σ_h ^ (3 : ℕ) ≤ hessEffCubeVar d σ_h δ_h β := by
  rw [hessEffCubeVar_def]
  have hrpow : (1 : ℝ) ≤ (hessDimFactor d) ^ ((3 : ℝ) / 2) :=
    Real.one_le_rpow (by linarith [three_le_hessDimFactor d]) (by norm_num)
  have hr0 : 0 ≤ hessDimFactor d := (hessDimFactor_pos d).le
  nlinarith [pow_nonneg hσ 3,
    show 0 ≤ 512 * (hessDimFactor d) ^ (3 : ℕ) * β ^ ((3 : ℝ) / 2) * δ_h ^ (3 : ℕ) by positivity]

private lemma rpow_div_rpow_mul_self {a T p q : ℝ} (hT : 0 < T) :
    (a ^ p / T ^ q) * T = a ^ p * T ^ (1 - q) := by
  rw [div_mul_eq_mul_div, mul_div_assoc, Real.rpow_sub hT, Real.rpow_one]

/-- Pure algebraic bound evaluating the noise terms of `nonconvex_convergence_rate` at the default
momentum parameters `scnmAlpha` and `scnmBeta`. -/
theorem scnm_default_params_algebraic_bound {d : ℕ} {L M σ_g0 σ_g σ_h0 σ_h δ_h a_g a_h : ℝ}
    {T : ℕ} (hL : 0 < L) (hM : 0 < M) (hT : 1 ≤ T)
    (hσg0 : 0 ≤ σ_g0) (hσg : 0 ≤ σ_g) (hσg0_le : σ_g0 ≤ a_g * σ_g)
    (hσh0 : 0 ≤ σ_h0) (hσh : 0 ≤ σ_h) (hσh0_le : σ_h0 ≤ a_h * σ_h)
    (hδh : 0 ≤ δ_h) (hag0 : 0 ≤ a_g) (hah0 : 0 ≤ a_h) :
    let α := scnmAlpha a_g L M T
    let β := scnmBeta a_h L M T
    12 / (α * (T : ℝ)) * σ_g0 ^ ((3 : ℝ) / 2) +
        4 * Real.sqrt 3 * α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) +
        730 / (M ^ ((3 : ℝ) / 2) * β * (T : ℝ)) * σ_h0 ^ (3 : ℕ) +
        73 / M ^ ((3 : ℝ) / 2) * (β ^ ((3 : ℝ) / 2) * hessEffCubeVar d σ_h δ_h β) ≤
      40 * (L ^ ((3 : ℝ) / 8) / M ^ ((3 : ℝ) / 8)) * σ_g ^ ((3 : ℝ) / 2) +
        73 * (46 : ℝ) ^ ((3 : ℝ) / 2) * (L ^ ((3 : ℝ) / 2) / M ^ (3 : ℕ)) *
          hessEffCubeVar d σ_h δ_h (46 * (L / M)) +
        20 * (a_g ^ ((9 : ℝ) / 14) * σ_g ^ ((3 : ℝ) / 2) / (T : ℝ) ^ ((3 : ℝ) / 7)) +
        803 * (a_h ^ ((9 : ℝ) / 5) *
          hessEffCubeVar d σ_h δ_h (a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5)) /
            (M ^ ((3 : ℝ) / 2) * (T : ℝ) ^ ((3 : ℝ) / 5))) := by
  intro α β
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  set ug : ℝ := a_g ^ ((6 : ℝ) / 7) / (T : ℝ) ^ ((4 : ℝ) / 7)
  set vg : ℝ := 10 * Real.sqrt (L / M)
  set uh : ℝ := a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5)
  set vh : ℝ := 46 * (L / M)
  have hterm1 : 12 / (α * (T : ℝ)) * σ_g0 ^ ((3 : ℝ) / 2) ≤
      12 * (a_g ^ ((9 : ℝ) / 14) * σ_g ^ ((3 : ℝ) / 2) / (T : ℝ) ^ ((3 : ℝ) / 7)) := by
    rcases eq_or_lt_of_le hag0 with rfl | hag_pos
    · rw [le_antisymm (by linarith) hσg0, Real.zero_rpow (by norm_num), mul_zero]; positivity
    · have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 12)
        (mul_pos (by positivity : 0 < ug) hT_pos)
        (mul_le_mul_of_nonneg_right (rpow_div_le_scnmAlpha a_g L M T) hT_pos.le)
      have hσ := (Real.rpow_le_rpow hσg0 hσg0_le (by norm_num : (0 : ℝ) ≤ 3 / 2)).trans_eq
        (Real.mul_rpow hag_pos.le hσg)
      refine (mul_le_mul hdiv hσ (Real.rpow_nonneg hσg0 _) (by positivity)).trans_eq ?_
      have hugT : ug * (T : ℝ) = a_g ^ ((6 : ℝ) / 7) * (T : ℝ) ^ ((3 : ℝ) / 7) := by
        simpa only [show (1 : ℝ) - 4 / 7 = 3 / 7 by norm_num] using
          rpow_div_rpow_mul_self (a := a_g) (p := (6 : ℝ) / 7) (q := (4 : ℝ) / 7) hT_pos
      have ha_s : a_g ^ ((3 : ℝ) / 2) = a_g ^ ((6 : ℝ) / 7) * a_g ^ ((9 : ℝ) / 14) := by
        rw [← Real.rpow_add hag_pos]; norm_num
      rw [hugT, ha_s]
      field_simp [(Real.rpow_pos_of_pos hag_pos _).ne', (Real.rpow_pos_of_pos hT_pos _).ne']
  have hα_rpow : α ^ ((3 : ℝ) / 4) ≤ ug ^ ((3 : ℝ) / 4) + vg ^ ((3 : ℝ) / 4) := by
    rw [show α = max ug vg from scnmAlpha_def a_g L M T]
    rcases le_total ug vg with hle | hle
    · rw [max_eq_right hle]; linarith [Real.rpow_nonneg (by positivity : 0 ≤ ug) ((3 : ℝ) / 4)]
    · rw [max_eq_left hle]; linarith [Real.rpow_nonneg (by positivity : 0 ≤ vg) ((3 : ℝ) / 4)]
  have hterm2 : 4 * Real.sqrt 3 * α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) ≤
      40 * (L ^ ((3 : ℝ) / 8) / M ^ ((3 : ℝ) / 8)) * σ_g ^ ((3 : ℝ) / 2) +
        8 * (a_g ^ ((9 : ℝ) / 14) * σ_g ^ ((3 : ℝ) / 2) / (T : ℝ) ^ ((3 : ℝ) / 7)) := by
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hα_rpow (show (0 : ℝ) ≤ 4 * Real.sqrt 3 by positivity))
      (Real.rpow_nonneg hσg ((3 : ℝ) / 2))
    rw [show ug ^ ((3 : ℝ) / 4) = a_g ^ ((9 : ℝ) / 14) / (T : ℝ) ^ ((3 : ℝ) / 7) by
        simp only [ug]
        rw [Real.div_rpow (Real.rpow_nonneg hag0 _) (Real.rpow_nonneg hT_pos.le _),
          ← Real.rpow_mul hag0, ← Real.rpow_mul hT_pos.le]; norm_num,
      show vg ^ ((3 : ℝ) / 4) =
        (10 : ℝ) ^ ((3 : ℝ) / 4) * (L ^ ((3 : ℝ) / 8) / M ^ ((3 : ℝ) / 8)) by
        simp only [vg]
        rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
          ← Real.rpow_mul (div_nonneg hL.le hM.le),
          show (1 : ℝ) / 2 * (3 / 4) = 3 / 8 by norm_num, Real.div_rpow hL.le hM.le],
      mul_add, add_mul] at h1
    linarith [h1,
      mul_le_mul_of_nonneg_right four_mul_sqrt_three_mul_ten_rpow_le
        (show (0 : ℝ) ≤ (L ^ ((3 : ℝ) / 8) / M ^ ((3 : ℝ) / 8)) * σ_g ^ ((3 : ℝ) / 2) by
          positivity),
      mul_le_mul_of_nonneg_right four_mul_sqrt_three_le_eight
        (show (0 : ℝ) ≤ a_g ^ ((9 : ℝ) / 14) * σ_g ^ ((3 : ℝ) / 2) / (T : ℝ) ^ ((3 : ℝ) / 7) by
          positivity),
      show 4 * Real.sqrt 3 * (a_g ^ ((9 : ℝ) / 14) / (T : ℝ) ^ ((3 : ℝ) / 7)) *
          σ_g ^ ((3 : ℝ) / 2) =
        4 * Real.sqrt 3 * (a_g ^ ((9 : ℝ) / 14) * σ_g ^ ((3 : ℝ) / 2) / (T : ℝ) ^ ((3 : ℝ) / 7))
        by ring,
      show 4 * Real.sqrt 3 * ((10 : ℝ) ^ ((3 : ℝ) / 4) *
          (L ^ ((3 : ℝ) / 8) / M ^ ((3 : ℝ) / 8))) * σ_g ^ ((3 : ℝ) / 2) =
        4 * Real.sqrt 3 * (10 : ℝ) ^ ((3 : ℝ) / 4) *
          ((L ^ ((3 : ℝ) / 8) / M ^ ((3 : ℝ) / 8)) * σ_g ^ ((3 : ℝ) / 2)) by ring]
  have huh_nn : 0 ≤ uh := by positivity
  have hvh_nn : 0 ≤ vh := by positivity
  have heff_uh_nn : 0 ≤ hessEffCubeVar d σ_h δ_h uh := hessEffCubeVar_nonneg hσh hδh huh_nn
  have heff_vh_nn : 0 ≤ hessEffCubeVar d σ_h δ_h vh := hessEffCubeVar_nonneg hσh hδh hvh_nn
  have hterm3 : 730 / (M ^ ((3 : ℝ) / 2) * β * (T : ℝ)) * σ_h0 ^ (3 : ℕ) ≤
      730 * (a_h ^ ((9 : ℝ) / 5) * hessEffCubeVar d σ_h δ_h uh /
        (M ^ ((3 : ℝ) / 2) * (T : ℝ) ^ ((3 : ℝ) / 5))) := by
    rcases eq_or_lt_of_le hah0 with rfl | hah_pos
    · rw [le_antisymm (by linarith) hσh0, zero_pow (by norm_num), mul_zero]; positivity
    · have hM32_pos : 0 < M ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hM _
      have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 730)
        (mul_pos (mul_pos hM32_pos (by positivity : 0 < uh)) hT_pos)
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (rpow_div_le_scnmBeta a_h L M T) hM32_pos.le) hT_pos.le)
      have hσ : σ_h0 ^ (3 : ℕ) ≤ a_h ^ (3 : ℕ) * hessEffCubeVar d σ_h δ_h uh :=
        ((pow_le_pow_left₀ hσh0 hσh0_le 3).trans_eq (mul_pow a_h σ_h 3)).trans
          (mul_le_mul_of_nonneg_left (cube_le_hessEffCubeVar hσh hδh huh_nn)
            (pow_nonneg hah_pos.le 3))
      refine (mul_le_mul hdiv hσ (pow_nonneg hσh0 3) (by positivity)).trans_eq ?_
      have huhT : uh * (T : ℝ) = a_h ^ ((6 : ℝ) / 5) * (T : ℝ) ^ ((3 : ℝ) / 5) := by
        simpa only [show (1 : ℝ) - 2 / 5 = 3 / 5 by norm_num] using
          rpow_div_rpow_mul_self (a := a_h) (p := (6 : ℝ) / 5) (q := (2 : ℝ) / 5) hT_pos
      have ha_s : a_h ^ (3 : ℕ) = a_h ^ ((6 : ℝ) / 5) * a_h ^ ((9 : ℝ) / 5) := by
        rw [← Real.rpow_add hah_pos, ← Real.rpow_natCast a_h 3]; norm_num
      rw [mul_assoc (M ^ ((3 : ℝ) / 2)), huhT, ha_s]
      field_simp [hM32_pos.ne', (Real.rpow_pos_of_pos hah_pos _).ne',
        (Real.rpow_pos_of_pos hT_pos _).ne']
  have hβ_split : β ^ ((3 : ℝ) / 2) * hessEffCubeVar d σ_h δ_h β ≤
      uh ^ ((3 : ℝ) / 2) * hessEffCubeVar d σ_h δ_h uh +
        vh ^ ((3 : ℝ) / 2) * hessEffCubeVar d σ_h δ_h vh := by
    rw [show β = max uh vh from scnmBeta_def a_h L M T]
    rcases le_total uh vh with hle | hle
    · rw [max_eq_right hle]
      linarith [mul_nonneg (Real.rpow_nonneg huh_nn ((3 : ℝ) / 2)) heff_uh_nn]
    · rw [max_eq_left hle]
      linarith [mul_nonneg (Real.rpow_nonneg hvh_nn ((3 : ℝ) / 2)) heff_vh_nn]
  have hterm4 : 73 / M ^ ((3 : ℝ) / 2) * (β ^ ((3 : ℝ) / 2) * hessEffCubeVar d σ_h δ_h β) ≤
      73 * (46 : ℝ) ^ ((3 : ℝ) / 2) * (L ^ ((3 : ℝ) / 2) / M ^ (3 : ℕ)) *
          hessEffCubeVar d σ_h δ_h vh +
        73 * (a_h ^ ((9 : ℝ) / 5) * hessEffCubeVar d σ_h δ_h uh /
          (M ^ ((3 : ℝ) / 2) * (T : ℝ) ^ ((3 : ℝ) / 5))) := by
    have hmul := mul_le_mul_of_nonneg_left hβ_split
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 73) (Real.rpow_nonneg hM.le ((3 : ℝ) / 2)))
    have hM3 : M ^ ((3 : ℝ) / 2) * M ^ ((3 : ℝ) / 2) = M ^ (3 : ℕ) := by
      rw [← Real.rpow_add hM, ← Real.rpow_natCast M 3]; norm_num
    have hM32_ne : M ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hM _).ne'
    have hT35_ne : (T : ℝ) ^ ((3 : ℝ) / 5) ≠ 0 := (Real.rpow_pos_of_pos hT_pos _).ne'
    rw [show uh ^ ((3 : ℝ) / 2) = a_h ^ ((9 : ℝ) / 5) / (T : ℝ) ^ ((3 : ℝ) / 5) by
        simp only [uh]
        rw [Real.div_rpow (Real.rpow_nonneg hah0 _) (Real.rpow_nonneg hT_pos.le _),
          ← Real.rpow_mul hah0, ← Real.rpow_mul hT_pos.le]; norm_num,
      show vh ^ ((3 : ℝ) / 2) =
        (46 : ℝ) ^ ((3 : ℝ) / 2) * (L ^ ((3 : ℝ) / 2) / M ^ ((3 : ℝ) / 2)) by
        simp only [vh]
        rw [Real.mul_rpow (by norm_num) (div_nonneg hL.le hM.le), Real.div_rpow hL.le hM.le],
      mul_add,
      show 73 / M ^ ((3 : ℝ) / 2) *
            ((a_h ^ ((9 : ℝ) / 5) / (T : ℝ) ^ ((3 : ℝ) / 5)) * hessEffCubeVar d σ_h δ_h uh) =
          73 * (a_h ^ ((9 : ℝ) / 5) * hessEffCubeVar d σ_h δ_h uh /
            (M ^ ((3 : ℝ) / 2) * (T : ℝ) ^ ((3 : ℝ) / 5))) by field_simp [hM32_ne, hT35_ne],
      show 73 / M ^ ((3 : ℝ) / 2) *
            ((46 : ℝ) ^ ((3 : ℝ) / 2) * (L ^ ((3 : ℝ) / 2) / M ^ ((3 : ℝ) / 2)) *
              hessEffCubeVar d σ_h δ_h vh) =
          73 * (46 : ℝ) ^ ((3 : ℝ) / 2) * (L ^ ((3 : ℝ) / 2) / M ^ (3 : ℕ)) *
            hessEffCubeVar d σ_h δ_h vh by rw [← hM3]; field_simp [hM32_ne]] at hmul
    linarith
  linarith

/-- Nonconvex convergence rate under the default momentum schedules `scnmAlpha` and `scnmBeta`
for any regularization parameter `M ≥ 100 L`. -/
theorem nonconvex_convergence_rate_default_params {L M σ_g0 σ_g σ_h0 σ_h δ_h a_g a_h fStar F0 : ℝ}
    {T : ℕ} (hL : 0 < L) (hML : 100 * L ≤ M)
    (hag0 : 0 ≤ a_g) (hag1 : a_g ≤ 1) (hah0 : 0 ≤ a_h) (hah1 : a_h ≤ 1)
    (hσg0 : 0 ≤ σ_g0) (hσg : 0 ≤ σ_g) (hσg0_le : σ_g0 ≤ a_g * σ_g)
    (hσh0 : 0 ≤ σ_h0) (hσh : 0 ≤ σ_h) (hσh0_le : σ_h0 ≤ a_h * σ_h) (hδh : 0 ≤ δ_h)
    (hf : TauCeti.HasLipschitzHessian L f) (hf_lb : ∀ z, fStar ≤ f z)
    (hF0 : ∫ ω, (f (x 0 ω) - fStar) ∂μ ≤ F0)
    (hg : IsITGradMomentum (scnmAlpha a_g L M T) x g gradOracle)
    (hH : IsHBHessMomentum (scnmBeta a_h L M T) x H hessOracle)
    (hH_symm : ∀ t < T, ∀ ω, (H t ω).IsSymm)
    (hstep : ∀ t < T, ∀ ω, IsCubicStep M (g t ω) (H t ω) (x t ω) (x (t + 1) ω))
    (hx_meas : ∀ s, AEStronglyMeasurable (x s) μ)
    (hg0_meas : AEStronglyMeasurable (g 0) μ) (hH0_meas : AEStronglyMeasurable (H 0) μ)
    (hf_int : ∀ t ≤ T, Integrable (fun ω ↦ f (x t ω)) μ)
    (hmu_int : ∀ t < T, Integrable (fun ω ↦ accuracyMeasure f M (x (t + 1) ω)) μ)
    (hr_int : ∀ k, Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ)) μ)
    (hn0_int : Integrable (fun ω ↦ ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2)) μ)
    (hn0_bound : ∫ ω, ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤ σ_g0 ^ ((3 : ℝ) / 2))
    (hn : IsMartingaleDifference (fun k ω ↦ gradOracle (k + 1)
        (transportPoint (scnmAlpha a_g L M T) (x k ω) (x (k + 1) ω)) ω -
      gradient f (transportPoint (scnmAlpha a_g L M T) (x k ω) (x (k + 1) ω))) ℱ μ)
    (hn_L2 : ∀ k, MemLp (fun ω ↦ gradOracle (k + 1)
        (transportPoint (scnmAlpha a_g L M T) (x k ω) (x (k + 1) ω)) ω -
      gradient f (transportPoint (scnmAlpha a_g L M T) (x k ω) (x (k + 1) ω))) 2 μ)
    (hn_var : ∀ k, ∫ ω, ‖gradOracle (k + 1)
        (transportPoint (scnmAlpha a_g L M T) (x k ω) (x (k + 1) ω)) ω -
      gradient f (transportPoint (scnmAlpha a_g L M T) (x k ω) (x (k + 1) ω))‖ ^ (2 : ℕ) ∂μ ≤
      σ_g ^ (2 : ℕ))
    (hN0_int : Integrable (fun ω ↦ ‖H 0 ω - hessianMatrix f (x 0 ω)‖ ^ (3 : ℕ)) μ)
    (hN0_cube : ∫ ω, ‖H 0 ω - hessianMatrix f (x 0 ω)‖ ^ (3 : ℕ) ∂μ ≤ σ_h0 ^ (3 : ℕ))
    (hN_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω)))
    (hN_symm : ∀ k, ∀ᵐ ω ∂μ,
      (hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω)).IsSymm)
    (hN_mean : ∀ k,
      μ[fun ω ↦ hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω) | ℱ k] =ᵐ[μ] 0)
    (hN_var : ∀ k, ∀ᵐ ω ∂μ, μ[fun ω' ↦ (hessOracle (k + 1) (x (k + 1) ω') ω' -
        hessianMatrix f (x (k + 1) ω')) ^ (2 : ℕ) | ℱ k] ω ≤
        σ_h ^ (2 : ℕ) • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hN_bdd : ∀ k, ∀ᵐ ω ∂μ,
      ‖hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω)‖ ≤ δ_h)
    (hT : 1 ≤ T) :
    (1 / 1008 : ℝ) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, accuracyMeasure f M (x (t + 1) ω) ∂μ) ≤
      Real.sqrt M * F0 / (T : ℝ) +
        40 * (L ^ ((3 : ℝ) / 8) / M ^ ((3 : ℝ) / 8)) * σ_g ^ ((3 : ℝ) / 2) +
        73 * (46 : ℝ) ^ ((3 : ℝ) / 2) * (L ^ ((3 : ℝ) / 2) / M ^ (3 : ℕ)) *
          hessEffCubeVar d σ_h δ_h (46 * (L / M)) +
        20 * (a_g ^ ((9 : ℝ) / 14) * σ_g ^ ((3 : ℝ) / 2) / (T : ℝ) ^ ((3 : ℝ) / 7)) +
        803 * (a_h ^ ((9 : ℝ) / 5) *
          hessEffCubeVar d σ_h δ_h (a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5)) /
            (M ^ ((3 : ℝ) / 2) * (T : ℝ) ^ ((3 : ℝ) / 5))) := by
  have hM : 0 < M := by linarith
  have hrate := nonconvex_convergence_rate hM (by linarith) (scnmAlpha_pos hL hM)
    (scnmAlpha_le_one hM hML hag0 hag1 hT) (scnmBeta_pos hL hM)
    (scnmBeta_le_one hM hML hah0 hah1 hT) (scnmCondition_of_scnmParams hL hM)
    hσg0 hσg hσh0 hσh hδh hf hf_lb hF0 hg hH hH_symm hstep hx_meas hg0_meas hH0_meas hf_int
    hmu_int hr_int hn0_int hn0_bound hn hn_L2 hn_var hN0_int hN0_cube hN_meas hN_symm hN_mean
    hN_var hN_bdd hT
  have halg := scnm_default_params_algebraic_bound (d := d) hL hM hT hσg0 hσg hσg0_le
    hσh0 hσh hσh0_le hδh hag0 hah0
  linarith

/-! ### 4. Optimized Regularization Parameter `M` -/

/-- Horizon-dependent effective cubic Hessian variance used in the optimized regularization
parameter `ncvOptM`. -/
def ncvHessEffCubeT (d : ℕ) (L F0 σ_h δ_h : ℝ) (T : ℕ) : ℝ :=
  hessEffCubeVar d σ_h δ_h (min 1 (46 * L / max (100 * L)
    (L ^ ((3 : ℝ) / 7) * σ_h ^ ((6 : ℝ) / 7) * (T : ℝ) ^ ((2 : ℝ) / 7) / F0 ^ ((2 : ℝ) / 7))))

theorem ncvHessEffCubeT_def (d : ℕ) (L F0 σ_h δ_h : ℝ) (T : ℕ) :
    ncvHessEffCubeT d L F0 σ_h δ_h T = hessEffCubeVar d σ_h δ_h (min 1 (46 * L / max (100 * L)
      (L ^ ((3 : ℝ) / 7) * σ_h ^ ((6 : ℝ) / 7) * (T : ℝ) ^ ((2 : ℝ) / 7) /
        F0 ^ ((2 : ℝ) / 7)))) := by rfl

/-- Nonnegativity of `ncvHessEffCubeT`. -/
theorem ncvHessEffCubeT_nonneg {d : ℕ} {L F0 σ_h δ_h : ℝ} {T : ℕ} (hL : 0 < L)
    (hσh : 0 ≤ σ_h) (hδh : 0 ≤ δ_h) : 0 ≤ ncvHessEffCubeT d L F0 σ_h δ_h T := by
  rw [ncvHessEffCubeT_def]
  have hden : 0 < max (100 * L)
      (L ^ ((3 : ℝ) / 7) * σ_h ^ ((6 : ℝ) / 7) * (T : ℝ) ^ ((2 : ℝ) / 7) / F0 ^ ((2 : ℝ) / 7)) :=
    lt_of_lt_of_le (by positivity) (le_max_left _ _)
  exact hessEffCubeVar_nonneg hσh hδh (le_min zero_le_one (div_nonneg (by positivity) hden.le))

/-- Upper bound `ncvHessEffCubeT ≤ hessEffCubeVar d σ_h δ_h 1`. -/
theorem ncvHessEffCubeT_le_one {d : ℕ} {L F0 σ_h δ_h : ℝ} {T : ℕ} (hL : 0 < L) (hδh : 0 ≤ δ_h) :
    ncvHessEffCubeT d L F0 σ_h δ_h T ≤ hessEffCubeVar d σ_h δ_h 1 := by
  rw [ncvHessEffCubeT_def]
  have hden : 0 < max (100 * L)
      (L ^ ((3 : ℝ) / 7) * σ_h ^ ((6 : ℝ) / 7) * (T : ℝ) ^ ((2 : ℝ) / 7) / F0 ^ ((2 : ℝ) / 7)) :=
    lt_of_lt_of_le (by positivity) (le_max_left _ _)
  exact hessEffCubeVar_mono_beta hδh
    (le_min zero_le_one (div_nonneg (by positivity) hden.le)) (min_le_left _ _)

/-- Optimized cubic regularization parameter `M` balancing optimization, gradient noise, Hessian
noise, and initial Hessian noise terms in the nonconvex rate. -/
def ncvOptM (d : ℕ) (L F0 σ_g σ_h δ_h a_h : ℝ) (T : ℕ) : ℝ :=
  max (100 * L)
    (max (L ^ ((3 : ℝ) / 7) * σ_g ^ ((12 : ℝ) / 7) * (T : ℝ) ^ ((8 : ℝ) / 7) / F0 ^ ((8 : ℝ) / 7))
      (max (L ^ ((3 : ℝ) / 7) * (ncvHessEffCubeT d L F0 σ_h δ_h T) ^ ((2 : ℝ) / 7) *
          (T : ℝ) ^ ((2 : ℝ) / 7) / F0 ^ ((2 : ℝ) / 7))
        (a_h ^ ((9 : ℝ) / 10) *
          (hessEffCubeVar d σ_h δ_h (a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5))) ^
            ((1 : ℝ) / 2) * (T : ℝ) ^ ((1 : ℝ) / 5) / Real.sqrt F0)))

theorem ncvOptM_def (d : ℕ) (L F0 σ_g σ_h δ_h a_h : ℝ) (T : ℕ) :
    ncvOptM d L F0 σ_g σ_h δ_h a_h T = max (100 * L)
      (max (L ^ ((3 : ℝ) / 7) * σ_g ^ ((12 : ℝ) / 7) * (T : ℝ) ^ ((8 : ℝ) / 7) /
          F0 ^ ((8 : ℝ) / 7))
        (max (L ^ ((3 : ℝ) / 7) * (ncvHessEffCubeT d L F0 σ_h δ_h T) ^ ((2 : ℝ) / 7) *
            (T : ℝ) ^ ((2 : ℝ) / 7) / F0 ^ ((2 : ℝ) / 7))
          (a_h ^ ((9 : ℝ) / 10) *
            (hessEffCubeVar d σ_h δ_h (a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5))) ^
              ((1 : ℝ) / 2) * (T : ℝ) ^ ((1 : ℝ) / 5) / Real.sqrt F0))) := by rfl

/-- Lower bound `100 * L ≤ ncvOptM`. -/
theorem hundred_mul_le_ncvOptM (d : ℕ) (L F0 σ_g σ_h δ_h a_h : ℝ) (T : ℕ) :
    100 * L ≤ ncvOptM d L F0 σ_g σ_h δ_h a_h T := le_max_left _ _

private lemma sqrt_max_le_add (a b : ℝ) : Real.sqrt (max a b) ≤ Real.sqrt a + Real.sqrt b := by
  rcases le_total a b with hle | hle
  · rw [max_eq_right hle]; linarith [Real.sqrt_nonneg a]
  · rw [max_eq_left hle]; linarith [Real.sqrt_nonneg b]

private lemma rpow_prod3_div {a b c d p q r s e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (a ^ p * b ^ q * c ^ r / d ^ s) ^ e =
      a ^ (p * e) * b ^ (q * e) * c ^ (r * e) / d ^ (s * e) := by
  rw [Real.div_rpow (by positivity) (Real.rpow_nonneg hd _),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hc _),
    Real.mul_rpow (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _),
    ← Real.rpow_mul ha, ← Real.rpow_mul hb, ← Real.rpow_mul hc, ← Real.rpow_mul hd]

private lemma sqrt_branch_mul_div {a b F T p q r s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF : 0 < F) (hT : 0 < T) :
    Real.sqrt (a ^ p * b ^ q * T ^ r / F ^ s) * F / T =
      a ^ (p * (1 / 2)) * F ^ (1 - s * (1 / 2)) * b ^ (q * (1 / 2)) / T ^ (1 - r * (1 / 2)) := by
  rw [Real.sqrt_eq_rpow, rpow_prod3_div ha hb hT.le hF.le, Real.rpow_sub hF, Real.rpow_sub hT,
    Real.rpow_one, Real.rpow_one]
  field_simp [hF.ne', hT.ne', (Real.rpow_pos_of_pos hF _).ne', (Real.rpow_pos_of_pos hT _).ne']

/-- Algebraic bound substituting `M = ncvOptM` into the default-schedule nonconvex rate. -/
theorem ncv_opt_M_algebraic_bound {d : ℕ} {L F0 σ_g σ_h δ_h a_g a_h : ℝ} {T : ℕ}
    (hL : 0 < L) (hF0 : 0 < F0) (hσg : 0 ≤ σ_g) (hσh : 0 ≤ σ_h) (hδh : 0 ≤ δ_h)
    (hah0 : 0 ≤ a_h) (hT : 1 ≤ T) :
    let M := ncvOptM d L F0 σ_g σ_h δ_h a_h T
    Real.sqrt M * F0 / (T : ℝ) +
        40 * (L ^ ((3 : ℝ) / 8) / M ^ ((3 : ℝ) / 8)) * σ_g ^ ((3 : ℝ) / 2) +
        73 * (46 : ℝ) ^ ((3 : ℝ) / 2) * (L ^ ((3 : ℝ) / 2) / M ^ (3 : ℕ)) *
          hessEffCubeVar d σ_h δ_h (46 * (L / M)) +
        20 * (a_g ^ ((9 : ℝ) / 14) * σ_g ^ ((3 : ℝ) / 2) / (T : ℝ) ^ ((3 : ℝ) / 7)) +
        803 * (a_h ^ ((9 : ℝ) / 5) *
          hessEffCubeVar d σ_h δ_h (a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5)) /
            (M ^ ((3 : ℝ) / 2) * (T : ℝ) ^ ((3 : ℝ) / 5))) ≤
      10 * Real.sqrt L * F0 / (T : ℝ) +
        41 * L ^ ((3 : ℝ) / 14) * F0 ^ ((3 : ℝ) / 7) * σ_g ^ ((6 : ℝ) / 7) /
          (T : ℝ) ^ ((3 : ℝ) / 7) +
        (1 + 73 * (46 : ℝ) ^ ((3 : ℝ) / 2)) * L ^ ((3 : ℝ) / 14) * F0 ^ ((6 : ℝ) / 7) *
          (ncvHessEffCubeT d L F0 σ_h δ_h T) ^ ((1 : ℝ) / 7) / (T : ℝ) ^ ((6 : ℝ) / 7) +
        20 * a_g ^ ((9 : ℝ) / 14) * σ_g ^ ((3 : ℝ) / 2) / (T : ℝ) ^ ((3 : ℝ) / 7) +
        804 * a_h ^ ((9 : ℝ) / 20) *
          (hessEffCubeVar d σ_h δ_h (a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5))) ^
            ((1 : ℝ) / 4) * F0 ^ ((3 : ℝ) / 4) / (T : ℝ) ^ ((9 : ℝ) / 10) := by
  intro M
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  set HT : ℝ := ncvHessEffCubeT d L F0 σ_h δ_h T
  set H0 : ℝ := hessEffCubeVar d σ_h δ_h (a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5))
  have hHT_nn : 0 ≤ HT := ncvHessEffCubeT_nonneg hL hσh hδh
  have hH0_nn : 0 ≤ H0 := hessEffCubeVar_nonneg hσh hδh (by positivity)
  set M1 : ℝ := 100 * L
  set M2 : ℝ := L ^ ((3 : ℝ) / 7) * σ_g ^ ((12 : ℝ) / 7) * (T : ℝ) ^ ((8 : ℝ) / 7) /
      F0 ^ ((8 : ℝ) / 7)
  set M3 : ℝ := L ^ ((3 : ℝ) / 7) * HT ^ ((2 : ℝ) / 7) * (T : ℝ) ^ ((2 : ℝ) / 7) /
      F0 ^ ((2 : ℝ) / 7)
  set M4 : ℝ := a_h ^ ((9 : ℝ) / 10) * H0 ^ ((1 : ℝ) / 2) * (T : ℝ) ^ ((1 : ℝ) / 5) /
      Real.sqrt F0
  have hM_eq : M = max M1 (max M2 (max M3 M4)) := ncvOptM_def d L F0 σ_g σ_h δ_h a_h T
  have hM1_le : M1 ≤ M := hM_eq ▸ le_max_left _ _
  have hM2_le : M2 ≤ M := hM_eq ▸ le_trans (le_max_left _ _) (le_max_right _ _)
  have hM3_le : M3 ≤ M :=
    hM_eq ▸ le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hM4_le : M4 ≤ M :=
    hM_eq ▸ le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM1_le
  have hPartA : Real.sqrt M * F0 / (T : ℝ) ≤
      10 * Real.sqrt L * F0 / (T : ℝ) +
        L ^ ((3 : ℝ) / 14) * F0 ^ ((3 : ℝ) / 7) * σ_g ^ ((6 : ℝ) / 7) / (T : ℝ) ^ ((3 : ℝ) / 7) +
        L ^ ((3 : ℝ) / 14) * F0 ^ ((6 : ℝ) / 7) * HT ^ ((1 : ℝ) / 7) / (T : ℝ) ^ ((6 : ℝ) / 7) +
        a_h ^ ((9 : ℝ) / 20) * H0 ^ ((1 : ℝ) / 4) * F0 ^ ((3 : ℝ) / 4) /
          (T : ℝ) ^ ((9 : ℝ) / 10) := by
    have hmul := mul_le_mul_of_nonneg_right (show Real.sqrt M ≤
        Real.sqrt M1 + Real.sqrt M2 + Real.sqrt M3 + Real.sqrt M4 by
        rw [hM_eq]; linarith [sqrt_max_le_add M1 (max M2 (max M3 M4)),
          sqrt_max_le_add M2 (max M3 M4), sqrt_max_le_add M3 M4]) (div_nonneg hF0.le hT_pos.le)
    simp only [add_mul] at hmul
    rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc,
      show Real.sqrt M1 * F0 / (T : ℝ) = 10 * Real.sqrt L * F0 / (T : ℝ) by
        simp only [M1, show (100 : ℝ) * L = 10 ^ (2 : ℕ) * L by norm_num,
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 10 ^ (2 : ℕ)),
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)],
      show Real.sqrt M2 * F0 / (T : ℝ) =
        L ^ ((3 : ℝ) / 14) * F0 ^ ((3 : ℝ) / 7) * σ_g ^ ((6 : ℝ) / 7) / (T : ℝ) ^ ((3 : ℝ) / 7) by
        simp only [M2]; rw [sqrt_branch_mul_div hL.le hσg hF0 hT_pos]; norm_num,
      show Real.sqrt M3 * F0 / (T : ℝ) =
        L ^ ((3 : ℝ) / 14) * F0 ^ ((6 : ℝ) / 7) * HT ^ ((1 : ℝ) / 7) / (T : ℝ) ^ ((6 : ℝ) / 7) by
        simp only [M3]; rw [sqrt_branch_mul_div hL.le hHT_nn hF0 hT_pos]; norm_num,
      show Real.sqrt M4 * F0 / (T : ℝ) =
        a_h ^ ((9 : ℝ) / 20) * H0 ^ ((1 : ℝ) / 4) * F0 ^ ((3 : ℝ) / 4) /
          (T : ℝ) ^ ((9 : ℝ) / 10) by
        simp only [M4]; rw [Real.sqrt_eq_rpow F0, sqrt_branch_mul_div hah0 hH0_nn hF0 hT_pos]
        norm_num; ring] at hmul
    exact hmul
  have hPartB : 40 * (L ^ ((3 : ℝ) / 8) / M ^ ((3 : ℝ) / 8)) * σ_g ^ ((3 : ℝ) / 2) ≤
      40 * L ^ ((3 : ℝ) / 14) * F0 ^ ((3 : ℝ) / 7) * σ_g ^ ((6 : ℝ) / 7) /
        (T : ℝ) ^ ((3 : ℝ) / 7) := by
    rcases eq_or_lt_of_le hσg with rfl | hσg_pos
    · rw [Real.zero_rpow (by norm_num), mul_zero]; positivity
    · have hM2_pos : 0 < M2 := by positivity
      have hdiv := div_le_div_of_nonneg_left (Real.rpow_nonneg hL.le ((3 : ℝ) / 8))
        (Real.rpow_pos_of_pos hM2_pos ((3 : ℝ) / 8))
        (Real.rpow_le_rpow hM2_pos.le hM2_le (by norm_num : (0 : ℝ) ≤ 3 / 8))
      refine (show _ ≤ 40 * (L ^ ((3 : ℝ) / 8) / M2 ^ ((3 : ℝ) / 8)) * σ_g ^ ((3 : ℝ) / 2) by
        gcongr).trans_eq ?_
      rw [show M2 ^ ((3 : ℝ) / 8) = L ^ ((9 : ℝ) / 56) * σ_g ^ ((9 : ℝ) / 14) *
          (T : ℝ) ^ ((3 : ℝ) / 7) / F0 ^ ((3 : ℝ) / 7) by
        simp only [M2]; rw [rpow_prod3_div hL.le hσg_pos.le hT_pos.le hF0.le]; norm_num,
        show L ^ ((3 : ℝ) / 8) = L ^ ((9 : ℝ) / 56) * L ^ ((3 : ℝ) / 14) by
          rw [← Real.rpow_add hL]; norm_num,
        show σ_g ^ ((3 : ℝ) / 2) = σ_g ^ ((9 : ℝ) / 14) * σ_g ^ ((6 : ℝ) / 7) by
          rw [← Real.rpow_add hσg_pos]; norm_num]
      field_simp [(Real.rpow_pos_of_pos hL _).ne', (Real.rpow_pos_of_pos hσg_pos _).ne',
        (Real.rpow_pos_of_pos hF0 _).ne', (Real.rpow_pos_of_pos hT_pos _).ne']
  have hPartC : 73 * (46 : ℝ) ^ ((3 : ℝ) / 2) * (L ^ ((3 : ℝ) / 2) / M ^ (3 : ℕ)) *
        hessEffCubeVar d σ_h δ_h (46 * (L / M)) ≤
      73 * (46 : ℝ) ^ ((3 : ℝ) / 2) * L ^ ((3 : ℝ) / 14) * F0 ^ ((6 : ℝ) / 7) *
        HT ^ ((1 : ℝ) / 7) / (T : ℝ) ^ ((6 : ℝ) / 7) := by
    set Mh : ℝ := max (100 * L)
      (L ^ ((3 : ℝ) / 7) * σ_h ^ ((6 : ℝ) / 7) * (T : ℝ) ^ ((2 : ℝ) / 7) / F0 ^ ((2 : ℝ) / 7))
    have hMh_pos : 0 < Mh := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hMh_le_M : Mh ≤ M := by
      refine max_le hM1_le (le_trans ?_ hM3_le)
      have hσ_rpow : σ_h ^ ((6 : ℝ) / 7) ≤ HT ^ ((2 : ℝ) / 7) := by
        have hrp := Real.rpow_le_rpow (pow_nonneg hσh 3)
          (cube_le_hessEffCubeVar (d := d) hσh hδh
            (le_min zero_le_one (div_nonneg (by positivity) hMh_pos.le)) :
            σ_h ^ (3 : ℕ) ≤ hessEffCubeVar d σ_h δ_h (min 1 (46 * L / Mh)))
          (by norm_num : (0 : ℝ) ≤ 2 / 7)
        rw [← Real.rpow_natCast σ_h 3, ← Real.rpow_mul hσh] at hrp; norm_num at hrp; exact hrp
      dsimp only [M3]; gcongr
    have heff_le : hessEffCubeVar d σ_h δ_h (46 * (L / M)) ≤ HT :=
      hessEffCubeVar_mono_beta hδh (by positivity)
        (le_min (by rw [mul_div_assoc', div_le_one hM_pos]; linarith)
          (by rw [mul_div_assoc']
              exact div_le_div_of_nonneg_left (by positivity) hMh_pos hMh_le_M))
    rcases eq_or_lt_of_le hHT_nn with hHT0 | hHT_pos
    · rw [le_antisymm (by linarith) (hessEffCubeVar_nonneg hσh hδh (by positivity)), mul_zero]
      positivity
    · have hM3_pos : 0 < M3 := by positivity
      have hdiv := div_le_div_of_nonneg_left (Real.rpow_nonneg hL.le ((3 : ℝ) / 2))
        (pow_pos hM3_pos 3) (pow_le_pow_left₀ hM3_pos.le hM3_le 3)
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hdiv (by positivity)) heff_le
        (hessEffCubeVar_nonneg hσh hδh (by positivity)) (by positivity)).trans_eq ?_
      have hHT_s : HT / HT ^ ((6 : ℝ) / 7) = HT ^ ((1 : ℝ) / 7) := by
        rw [div_eq_iff (Real.rpow_pos_of_pos hHT_pos _).ne', ← Real.rpow_add hHT_pos]; norm_num
      rw [show M3 ^ (3 : ℕ) = L ^ ((9 : ℝ) / 7) * HT ^ ((6 : ℝ) / 7) * (T : ℝ) ^ ((6 : ℝ) / 7) /
          F0 ^ ((6 : ℝ) / 7) by
          rw [← Real.rpow_natCast M3 3]; simp only [M3]
          rw [rpow_prod3_div hL.le hHT_pos.le hT_pos.le hF0.le]; norm_num,
        show L ^ ((3 : ℝ) / 2) = L ^ ((9 : ℝ) / 7) * L ^ ((3 : ℝ) / 14) by
          rw [← Real.rpow_add hL]; norm_num, ← hHT_s]
      field_simp [(Real.rpow_pos_of_pos hL _).ne', (Real.rpow_pos_of_pos hHT_pos _).ne',
        (Real.rpow_pos_of_pos hF0 _).ne', (Real.rpow_pos_of_pos hT_pos _).ne']
  have hPartD : 803 * (a_h ^ ((9 : ℝ) / 5) * H0 / (M ^ ((3 : ℝ) / 2) * (T : ℝ) ^ ((3 : ℝ) / 5))) ≤
      803 * a_h ^ ((9 : ℝ) / 20) * H0 ^ ((1 : ℝ) / 4) * F0 ^ ((3 : ℝ) / 4) /
        (T : ℝ) ^ ((9 : ℝ) / 10) := by
    rcases eq_or_lt_of_le hah0 with rfl | hah_pos
    · rw [Real.zero_rpow (by norm_num), zero_mul, zero_div, mul_zero]; positivity
    · rcases eq_or_lt_of_le hH0_nn with hH0_zero | hH0_pos
      · rw [← hH0_zero, mul_zero, zero_div, mul_zero]; positivity
      · have hM4_pos : 0 < M4 := by positivity
        have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ a_h ^ ((9 : ℝ) / 5) * H0)
          (mul_pos (Real.rpow_pos_of_pos hM4_pos ((3 : ℝ) / 2))
            (Real.rpow_pos_of_pos hT_pos ((3 : ℝ) / 5)))
          (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hM4_pos.le hM4_le (by norm_num : (0 : ℝ) ≤ 3 / 2))
            (Real.rpow_nonneg hT_pos.le ((3 : ℝ) / 5)))
        refine (mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 803)).trans_eq ?_
        have hH0_s : H0 / H0 ^ ((3 : ℝ) / 4) = H0 ^ ((1 : ℝ) / 4) := by
          rw [div_eq_iff (Real.rpow_pos_of_pos hH0_pos _).ne', ← Real.rpow_add hH0_pos]; norm_num
        rw [show M4 ^ ((3 : ℝ) / 2) = a_h ^ ((27 : ℝ) / 20) * H0 ^ ((3 : ℝ) / 4) *
            (T : ℝ) ^ ((3 : ℝ) / 10) / F0 ^ ((3 : ℝ) / 4) by
            simp only [M4, Real.sqrt_eq_rpow]
            rw [rpow_prod3_div hah_pos.le hH0_pos.le hT_pos.le hF0.le]; norm_num,
          show a_h ^ ((9 : ℝ) / 5) = a_h ^ ((27 : ℝ) / 20) * a_h ^ ((9 : ℝ) / 20) by
            rw [← Real.rpow_add hah_pos]; norm_num, ← hH0_s,
          show (T : ℝ) ^ ((9 : ℝ) / 10) = (T : ℝ) ^ ((3 : ℝ) / 10) * (T : ℝ) ^ ((3 : ℝ) / 5) by
            rw [← Real.rpow_add hT_pos]; norm_num]
        field_simp [(Real.rpow_pos_of_pos hah_pos _).ne', (Real.rpow_pos_of_pos hH0_pos _).ne',
          (Real.rpow_pos_of_pos hF0 _).ne', (Real.rpow_pos_of_pos hT_pos _).ne']
  linarith [hPartA, hPartB, hPartC, hPartD,
    show 41 * L ^ ((3 : ℝ) / 14) * F0 ^ ((3 : ℝ) / 7) * σ_g ^ ((6 : ℝ) / 7) /
        (T : ℝ) ^ ((3 : ℝ) / 7) =
      L ^ ((3 : ℝ) / 14) * F0 ^ ((3 : ℝ) / 7) * σ_g ^ ((6 : ℝ) / 7) / (T : ℝ) ^ ((3 : ℝ) / 7) +
      40 * L ^ ((3 : ℝ) / 14) * F0 ^ ((3 : ℝ) / 7) * σ_g ^ ((6 : ℝ) / 7) /
        (T : ℝ) ^ ((3 : ℝ) / 7) by ring,
    show (1 + 73 * (46 : ℝ) ^ ((3 : ℝ) / 2)) * L ^ ((3 : ℝ) / 14) * F0 ^ ((6 : ℝ) / 7) *
        HT ^ ((1 : ℝ) / 7) / (T : ℝ) ^ ((6 : ℝ) / 7) =
      L ^ ((3 : ℝ) / 14) * F0 ^ ((6 : ℝ) / 7) * HT ^ ((1 : ℝ) / 7) / (T : ℝ) ^ ((6 : ℝ) / 7) +
      73 * (46 : ℝ) ^ ((3 : ℝ) / 2) * L ^ ((3 : ℝ) / 14) * F0 ^ ((6 : ℝ) / 7) *
        HT ^ ((1 : ℝ) / 7) / (T : ℝ) ^ ((6 : ℝ) / 7) by ring,
    show 20 * (a_g ^ ((9 : ℝ) / 14) * σ_g ^ ((3 : ℝ) / 2) / (T : ℝ) ^ ((3 : ℝ) / 7)) =
      20 * a_g ^ ((9 : ℝ) / 14) * σ_g ^ ((3 : ℝ) / 2) / (T : ℝ) ^ ((3 : ℝ) / 7) by ring,
    show 804 * a_h ^ ((9 : ℝ) / 20) * H0 ^ ((1 : ℝ) / 4) * F0 ^ ((3 : ℝ) / 4) /
        (T : ℝ) ^ ((9 : ℝ) / 10) =
      a_h ^ ((9 : ℝ) / 20) * H0 ^ ((1 : ℝ) / 4) * F0 ^ ((3 : ℝ) / 4) / (T : ℝ) ^ ((9 : ℝ) / 10) +
      803 * a_h ^ ((9 : ℝ) / 20) * H0 ^ ((1 : ℝ) / 4) * F0 ^ ((3 : ℝ) / 4) /
        (T : ℝ) ^ ((9 : ℝ) / 10) by ring]

/-- Optimized-`M` nonconvex convergence rate for Stochastic Cubic Newton with momentum
(`M = ncvOptM`, `α = scnmAlpha`, `β = scnmBeta`), achieving `O(T^(-3/7))` gradient-noise decay
and `O(T^(-6/7))` Hessian-noise decay for arbitrary batch size. -/
theorem nonconvex_convergence_rate_opt_M {L σ_g0 σ_g σ_h0 σ_h δ_h a_g a_h fStar F0 : ℝ} {T : ℕ}
    (hL : 0 < L) (hF0_pos : 0 < F0)
    (hag0 : 0 ≤ a_g) (hag1 : a_g ≤ 1) (hah0 : 0 ≤ a_h) (hah1 : a_h ≤ 1)
    (hσg0 : 0 ≤ σ_g0) (hσg : 0 ≤ σ_g) (hσg0_le : σ_g0 ≤ a_g * σ_g)
    (hσh0 : 0 ≤ σ_h0) (hσh : 0 ≤ σ_h) (hσh0_le : σ_h0 ≤ a_h * σ_h) (hδh : 0 ≤ δ_h)
    (hf : TauCeti.HasLipschitzHessian L f) (hf_lb : ∀ z, fStar ≤ f z)
    (hF0 : ∫ ω, (f (x 0 ω) - fStar) ∂μ ≤ F0)
    (hg : IsITGradMomentum (scnmAlpha a_g L (ncvOptM d L F0 σ_g σ_h δ_h a_h T) T)
      x g gradOracle)
    (hH : IsHBHessMomentum (scnmBeta a_h L (ncvOptM d L F0 σ_g σ_h δ_h a_h T) T)
      x H hessOracle)
    (hH_symm : ∀ t < T, ∀ ω, (H t ω).IsSymm)
    (hstep : ∀ t < T, ∀ ω,
      IsCubicStep (ncvOptM d L F0 σ_g σ_h δ_h a_h T) (g t ω) (H t ω) (x t ω) (x (t + 1) ω))
    (hx_meas : ∀ s, AEStronglyMeasurable (x s) μ)
    (hg0_meas : AEStronglyMeasurable (g 0) μ) (hH0_meas : AEStronglyMeasurable (H 0) μ)
    (hf_int : ∀ t ≤ T, Integrable (fun ω ↦ f (x t ω)) μ)
    (hmu_int : ∀ t < T,
      Integrable (fun ω ↦ accuracyMeasure f (ncvOptM d L F0 σ_g σ_h δ_h a_h T) (x (t + 1) ω)) μ)
    (hr_int : ∀ k, Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ)) μ)
    (hn0_int : Integrable (fun ω ↦ ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2)) μ)
    (hn0_bound : ∫ ω, ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤ σ_g0 ^ ((3 : ℝ) / 2))
    (hn : IsMartingaleDifference (fun k ω ↦ gradOracle (k + 1)
        (transportPoint (scnmAlpha a_g L (ncvOptM d L F0 σ_g σ_h δ_h a_h T) T)
          (x k ω) (x (k + 1) ω)) ω -
      gradient f (transportPoint (scnmAlpha a_g L (ncvOptM d L F0 σ_g σ_h δ_h a_h T) T)
        (x k ω) (x (k + 1) ω))) ℱ μ)
    (hn_L2 : ∀ k, MemLp (fun ω ↦ gradOracle (k + 1)
        (transportPoint (scnmAlpha a_g L (ncvOptM d L F0 σ_g σ_h δ_h a_h T) T)
          (x k ω) (x (k + 1) ω)) ω -
      gradient f (transportPoint (scnmAlpha a_g L (ncvOptM d L F0 σ_g σ_h δ_h a_h T) T)
        (x k ω) (x (k + 1) ω))) 2 μ)
    (hn_var : ∀ k, ∫ ω, ‖gradOracle (k + 1)
        (transportPoint (scnmAlpha a_g L (ncvOptM d L F0 σ_g σ_h δ_h a_h T) T)
          (x k ω) (x (k + 1) ω)) ω -
      gradient f (transportPoint (scnmAlpha a_g L (ncvOptM d L F0 σ_g σ_h δ_h a_h T) T)
        (x k ω) (x (k + 1) ω))‖ ^ (2 : ℕ) ∂μ ≤ σ_g ^ (2 : ℕ))
    (hN0_int : Integrable (fun ω ↦ ‖H 0 ω - hessianMatrix f (x 0 ω)‖ ^ (3 : ℕ)) μ)
    (hN0_cube : ∫ ω, ‖H 0 ω - hessianMatrix f (x 0 ω)‖ ^ (3 : ℕ) ∂μ ≤ σ_h0 ^ (3 : ℕ))
    (hN_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω)))
    (hN_symm : ∀ k, ∀ᵐ ω ∂μ,
      (hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω)).IsSymm)
    (hN_mean : ∀ k,
      μ[fun ω ↦ hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω) | ℱ k] =ᵐ[μ] 0)
    (hN_var : ∀ k, ∀ᵐ ω ∂μ, μ[fun ω' ↦ (hessOracle (k + 1) (x (k + 1) ω') ω' -
        hessianMatrix f (x (k + 1) ω')) ^ (2 : ℕ) | ℱ k] ω ≤
        σ_h ^ (2 : ℕ) • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hN_bdd : ∀ k, ∀ᵐ ω ∂μ,
      ‖hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω)‖ ≤ δ_h)
    (hT : 1 ≤ T) :
    let M := ncvOptM d L F0 σ_g σ_h δ_h a_h T
    (1 / 1008 : ℝ) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, accuracyMeasure f M (x (t + 1) ω) ∂μ) ≤
      10 * Real.sqrt L * F0 / (T : ℝ) +
        41 * L ^ ((3 : ℝ) / 14) * F0 ^ ((3 : ℝ) / 7) * σ_g ^ ((6 : ℝ) / 7) /
          (T : ℝ) ^ ((3 : ℝ) / 7) +
        (1 + 73 * (46 : ℝ) ^ ((3 : ℝ) / 2)) * L ^ ((3 : ℝ) / 14) * F0 ^ ((6 : ℝ) / 7) *
          (ncvHessEffCubeT d L F0 σ_h δ_h T) ^ ((1 : ℝ) / 7) / (T : ℝ) ^ ((6 : ℝ) / 7) +
        20 * a_g ^ ((9 : ℝ) / 14) * σ_g ^ ((3 : ℝ) / 2) / (T : ℝ) ^ ((3 : ℝ) / 7) +
        804 * a_h ^ ((9 : ℝ) / 20) *
          (hessEffCubeVar d σ_h δ_h (a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5))) ^
            ((1 : ℝ) / 4) * F0 ^ ((3 : ℝ) / 4) / (T : ℝ) ^ ((9 : ℝ) / 10) :=
  (nonconvex_convergence_rate_default_params hL (hundred_mul_le_ncvOptM d L F0 σ_g σ_h δ_h a_h T)
    hag0 hag1 hah0 hah1 hσg0 hσg hσg0_le hσh0 hσh hσh0_le hδh hf hf_lb hF0 hg hH hH_symm hstep
    hx_meas hg0_meas hH0_meas hf_int hmu_int hr_int hn0_int hn0_bound hn hn_L2 hn_var hN0_int
    hN0_cube hN_meas hN_symm hN_mean hN_var hN_bdd hT).trans
    (ncv_opt_M_algebraic_bound (d := d) (a_g := a_g) hL hF0_pos hσg hσh hδh hah0 hT)

/-! ### 5. Iteration Complexity for Second-Order Stationarity -/

/-- Explicit iteration complexity threshold guaranteeing expected second-order stationarity
`(1 / T) ∑ E[μ_M(x_{t+1})] ≤ ε ^ (3 / 2)` for Stochastic Cubic Newton with momentum. -/
def ncvIterComplexity (d : ℕ) (L F0 σ_g σ_h δ_h a_g a_h ε : ℝ) : ℝ :=
  50400 * (F0 * Real.sqrt L / ε ^ ((3 : ℝ) / 2)) +
    (5040 * 41 : ℝ) ^ ((7 : ℝ) / 3) * (F0 * Real.sqrt L * σ_g ^ (2 : ℕ) / ε ^ ((7 : ℝ) / 2)) +
    (5040 * (1 + 73 * (46 : ℝ) ^ ((3 : ℝ) / 2))) ^ ((7 : ℝ) / 6) *
      (F0 * L ^ ((1 : ℝ) / 4) * (hessEffCubeVar d σ_h δ_h 1) ^ ((1 : ℝ) / 6) /
        ε ^ ((7 : ℝ) / 4)) +
    (5040 * 20 : ℝ) ^ ((7 : ℝ) / 3) *
      (a_g ^ ((3 : ℝ) / 2) * σ_g ^ ((7 : ℝ) / 2) / ε ^ ((7 : ℝ) / 2)) +
    (5040 * 804 : ℝ) ^ ((10 : ℝ) / 9) *
      (a_h ^ ((1 : ℝ) / 2) * (hessEffCubeVar d σ_h δ_h 1) ^ ((5 : ℝ) / 18) *
        F0 ^ ((5 : ℝ) / 6) / ε ^ ((5 : ℝ) / 3))

theorem ncvIterComplexity_def (d : ℕ) (L F0 σ_g σ_h δ_h a_g a_h ε : ℝ) :
    ncvIterComplexity d L F0 σ_g σ_h δ_h a_g a_h ε =
      50400 * (F0 * Real.sqrt L / ε ^ ((3 : ℝ) / 2)) +
        (5040 * 41 : ℝ) ^ ((7 : ℝ) / 3) * (F0 * Real.sqrt L * σ_g ^ (2 : ℕ) / ε ^ ((7 : ℝ) / 2)) +
        (5040 * (1 + 73 * (46 : ℝ) ^ ((3 : ℝ) / 2))) ^ ((7 : ℝ) / 6) *
          (F0 * L ^ ((1 : ℝ) / 4) * (hessEffCubeVar d σ_h δ_h 1) ^ ((1 : ℝ) / 6) /
            ε ^ ((7 : ℝ) / 4)) +
        (5040 * 20 : ℝ) ^ ((7 : ℝ) / 3) *
          (a_g ^ ((3 : ℝ) / 2) * σ_g ^ ((7 : ℝ) / 2) / ε ^ ((7 : ℝ) / 2)) +
        (5040 * 804 : ℝ) ^ ((10 : ℝ) / 9) *
          (a_h ^ ((1 : ℝ) / 2) * (hessEffCubeVar d σ_h δ_h 1) ^ ((5 : ℝ) / 18) *
            F0 ^ ((5 : ℝ) / 6) / ε ^ ((5 : ℝ) / 3)) := by rfl

/-- When initial noise ratios vanish (`a_g = a_h = 0`), `ncvIterComplexity` reduces to the
three-term global complexity `O(F0 (√L / ε^(3/2) + L^(1/4) σ̃_h^(1/2) / ε^(7/4) +
√L σ_g^2 / ε^(7/2)))`. -/
theorem ncvIterComplexity_zero_init (d : ℕ) (L F0 σ_g σ_h δ_h ε : ℝ) :
    ncvIterComplexity d L F0 σ_g σ_h δ_h 0 0 ε =
      50400 * (F0 * Real.sqrt L / ε ^ ((3 : ℝ) / 2)) +
        (5040 * 41 : ℝ) ^ ((7 : ℝ) / 3) * (F0 * Real.sqrt L * σ_g ^ (2 : ℕ) / ε ^ ((7 : ℝ) / 2)) +
        (5040 * (1 + 73 * (46 : ℝ) ^ ((3 : ℝ) / 2))) ^ ((7 : ℝ) / 6) *
          (F0 * L ^ ((1 : ℝ) / 4) * (hessEffCubeVar d σ_h δ_h 1) ^ ((1 : ℝ) / 6) /
            ε ^ ((7 : ℝ) / 4)) := by
  rw [ncvIterComplexity_def, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]; ring

private lemma div_rpow_le_of_rpow_le {A E p t : ℝ} (hA : 0 ≤ A) (hE : 0 < E) (hp : 0 < p)
    (ht : 0 < t) (hle : (A / E) ^ (1 / p) ≤ t) : A / t ^ p ≤ E := by
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hA hE.le) _) hle hp.le
  rw [← Real.rpow_mul (div_nonneg hA hE.le), one_div_mul_cancel hp.ne', Real.rpow_one] at hpow
  rw [div_le_iff₀ (Real.rpow_pos_of_pos ht p)]
  exact (div_le_iff₀ hE).mp hpow |>.trans_eq (mul_comm _ _)

private lemma term_le_of_complexity {c a b g pa pb pg p ε t : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hg : 0 ≤ g) (hp : 0 < p) (hε : 0 < ε) (ht : 0 < t)
    (hle : (5040 * c) ^ (1 / p) * (a ^ (pa * (1 / p)) * b ^ (pb * (1 / p)) *
      g ^ (pg * (1 / p)) / ε ^ (((3 : ℝ) / 2) * (1 / p))) ≤ t) :
    c * a ^ pa * b ^ pb * g ^ pg / t ^ p ≤ ε ^ ((3 : ℝ) / 2) / 5040 := by
  refine div_rpow_le_of_rpow_le (by positivity) (div_pos (Real.rpow_pos_of_pos hε _) (by norm_num))
    hp ht ?_
  have heq : c * a ^ pa * b ^ pb * g ^ pg / (ε ^ ((3 : ℝ) / 2) / 5040) =
      (5040 * c) * (a ^ pa * b ^ pb * g ^ pg / ε ^ ((3 : ℝ) / 2)) := by ring
  rw [heq, Real.mul_rpow (by positivity) (by positivity), rpow_prod3_div ha hb hg hε.le]
  exact hle

private lemma ncv_iter_complexity_algebraic {d : ℕ} {L F0 σ_g σ_h δ_h a_g a_h ε : ℝ} {T : ℕ}
    (hL : 0 < L) (hF0 : 0 < F0) (hε : 0 < ε) (hag0 : 0 ≤ a_g) (hah0 : 0 ≤ a_h) (hah1 : a_h ≤ 1)
    (hσg : 0 ≤ σ_g) (hσh : 0 ≤ σ_h) (hδh : 0 ≤ δ_h) (hT : 1 ≤ T)
    (hT_ge : ncvIterComplexity d L F0 σ_g σ_h δ_h a_g a_h ε ≤ (T : ℝ)) :
    10 * Real.sqrt L * F0 / (T : ℝ) +
        41 * L ^ ((3 : ℝ) / 14) * F0 ^ ((3 : ℝ) / 7) * σ_g ^ ((6 : ℝ) / 7) /
          (T : ℝ) ^ ((3 : ℝ) / 7) +
        (1 + 73 * (46 : ℝ) ^ ((3 : ℝ) / 2)) * L ^ ((3 : ℝ) / 14) * F0 ^ ((6 : ℝ) / 7) *
          (ncvHessEffCubeT d L F0 σ_h δ_h T) ^ ((1 : ℝ) / 7) / (T : ℝ) ^ ((6 : ℝ) / 7) +
        20 * a_g ^ ((9 : ℝ) / 14) * σ_g ^ ((3 : ℝ) / 2) / (T : ℝ) ^ ((3 : ℝ) / 7) +
        804 * a_h ^ ((9 : ℝ) / 20) *
          (hessEffCubeVar d σ_h δ_h (a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5))) ^
            ((1 : ℝ) / 4) * F0 ^ ((3 : ℝ) / 4) / (T : ℝ) ^ ((9 : ℝ) / 10) ≤
      ε ^ ((3 : ℝ) / 2) / 1008 := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  set E : ℝ := ε ^ ((3 : ℝ) / 2) / 5040
  set H1 : ℝ := hessEffCubeVar d σ_h δ_h 1
  have hH1_nn : 0 ≤ H1 := hessEffCubeVar_nonneg hσh hδh zero_le_one
  have hHT_le : ncvHessEffCubeT d L F0 σ_h δ_h T ≤ H1 := ncvHessEffCubeT_le_one hL hδh
  have hH0_le : hessEffCubeVar d σ_h δ_h (a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5)) ≤ H1 := by
    have hden : (1 : ℝ) ≤ (T : ℝ) ^ ((2 : ℝ) / 5) :=
      Real.one_le_rpow (Nat.one_le_cast.mpr hT) (by norm_num)
    exact hessEffCubeVar_mono_beta hδh (by positivity)
      ((div_le_one (lt_of_lt_of_le zero_lt_one hden)).mpr
        ((Real.rpow_le_one hah0 hah1 (by norm_num)).trans hden))
  rw [ncvIterComplexity_def] at hT_ge
  have hnn1 : 0 ≤ 50400 * (F0 * Real.sqrt L / ε ^ ((3 : ℝ) / 2)) := by positivity
  have hnn2 : 0 ≤ (5040 * 41 : ℝ) ^ ((7 : ℝ) / 3) *
      (F0 * Real.sqrt L * σ_g ^ (2 : ℕ) / ε ^ ((7 : ℝ) / 2)) := by positivity
  have hnn3 : 0 ≤ (5040 * (1 + 73 * (46 : ℝ) ^ ((3 : ℝ) / 2))) ^ ((7 : ℝ) / 6) *
      (F0 * L ^ ((1 : ℝ) / 4) * H1 ^ ((1 : ℝ) / 6) / ε ^ ((7 : ℝ) / 4)) := by positivity
  have hnn4 : 0 ≤ (5040 * 20 : ℝ) ^ ((7 : ℝ) / 3) *
      (a_g ^ ((3 : ℝ) / 2) * σ_g ^ ((7 : ℝ) / 2) / ε ^ ((7 : ℝ) / 2)) := by positivity
  have hnn5 : 0 ≤ (5040 * 804 : ℝ) ^ ((10 : ℝ) / 9) *
      (a_h ^ ((1 : ℝ) / 2) * H1 ^ ((5 : ℝ) / 18) * F0 ^ ((5 : ℝ) / 6) / ε ^ ((5 : ℝ) / 3)) := by
    positivity
  have ht1 : 10 * Real.sqrt L * F0 / (T : ℝ) ≤ E := by
    rw [div_le_iff₀ hT_pos]
    have hmul := mul_le_mul_of_nonneg_left
      (show 50400 * (F0 * Real.sqrt L / ε ^ ((3 : ℝ) / 2)) ≤ (T : ℝ) by linarith)
      (show 0 ≤ E by positivity)
    linarith [show E * (50400 * (F0 * Real.sqrt L / ε ^ ((3 : ℝ) / 2))) = 10 * Real.sqrt L * F0 by
      simp only [E]; field_simp [(Real.rpow_pos_of_pos hε _).ne']; ring]
  have ht2 : 41 * L ^ ((3 : ℝ) / 14) * F0 ^ ((3 : ℝ) / 7) * σ_g ^ ((6 : ℝ) / 7) /
      (T : ℝ) ^ ((3 : ℝ) / 7) ≤ E := by
    refine (show _ = 41 * F0 ^ ((3 : ℝ) / 7) * L ^ ((3 : ℝ) / 14) * σ_g ^ ((6 : ℝ) / 7) /
        (T : ℝ) ^ ((3 : ℝ) / 7) by ring).trans_le
      (term_le_of_complexity (by norm_num) hF0.le hL.le hσg (by norm_num) hε hT_pos ?_)
    norm_num; rw [← Real.sqrt_eq_rpow]; linarith
  have ht3 : (1 + 73 * (46 : ℝ) ^ ((3 : ℝ) / 2)) * L ^ ((3 : ℝ) / 14) * F0 ^ ((6 : ℝ) / 7) *
      (ncvHessEffCubeT d L F0 σ_h δ_h T) ^ ((1 : ℝ) / 7) / (T : ℝ) ^ ((6 : ℝ) / 7) ≤ E := by
    have hHT_nn := ncvHessEffCubeT_nonneg (d := d) (T := T) hL hσh hδh (F0 := F0)
    refine (show _ ≤ (1 + 73 * (46 : ℝ) ^ ((3 : ℝ) / 2)) * F0 ^ ((6 : ℝ) / 7) * L ^ ((3 : ℝ) / 14) *
        H1 ^ ((1 : ℝ) / 7) / (T : ℝ) ^ ((6 : ℝ) / 7) by
        rw [show (1 + 73 * (46 : ℝ) ^ ((3 : ℝ) / 2)) * F0 ^ ((6 : ℝ) / 7) * L ^ ((3 : ℝ) / 14) *
          H1 ^ ((1 : ℝ) / 7) / (T : ℝ) ^ ((6 : ℝ) / 7) = (1 + 73 * (46 : ℝ) ^ ((3 : ℝ) / 2)) *
          L ^ ((3 : ℝ) / 14) * F0 ^ ((6 : ℝ) / 7) * H1 ^ ((1 : ℝ) / 7) / (T : ℝ) ^ ((6 : ℝ) / 7) by
          ring]; gcongr).trans
      (term_le_of_complexity (by positivity) hF0.le hL.le hH1_nn (by norm_num) hε hT_pos ?_)
    norm_num; linarith
  have ht4 : 20 * a_g ^ ((9 : ℝ) / 14) * σ_g ^ ((3 : ℝ) / 2) / (T : ℝ) ^ ((3 : ℝ) / 7) ≤ E := by
    refine (show _ = 20 * a_g ^ ((9 : ℝ) / 14) * σ_g ^ ((3 : ℝ) / 2) * (1 : ℝ) ^ (1 : ℝ) /
        (T : ℝ) ^ ((3 : ℝ) / 7) by ring).trans_le
      (term_le_of_complexity (by norm_num) hag0 hσg zero_le_one (by norm_num) hε hT_pos ?_)
    norm_num; linarith
  have ht5 : 804 * a_h ^ ((9 : ℝ) / 20) *
      (hessEffCubeVar d σ_h δ_h (a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5))) ^ ((1 : ℝ) / 4) *
      F0 ^ ((3 : ℝ) / 4) / (T : ℝ) ^ ((9 : ℝ) / 10) ≤ E := by
    have hH0_nn := hessEffCubeVar_nonneg (d := d) hσh hδh
      (show (0 : ℝ) ≤ a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5) by positivity)
    refine (show _ ≤ 804 * a_h ^ ((9 : ℝ) / 20) * H1 ^ ((1 : ℝ) / 4) * F0 ^ ((3 : ℝ) / 4) /
        (T : ℝ) ^ ((9 : ℝ) / 10) by gcongr).trans
      (term_le_of_complexity (by norm_num) hah0 hH1_nn hF0.le (by norm_num) hε hT_pos ?_)
    norm_num; linarith
  linarith [show 5 * E = ε ^ ((3 : ℝ) / 2) / 1008 by simp only [E]; ring]

/-- Nonconvex iteration complexity bound: once `(T : ℝ) ≥ ncvIterComplexity`, the expected accuracy
measure under the optimized regularization `ncvOptM` satisfies
`(1 / T) ∑ E[μ_M(x_{t+1})] ≤ ε ^ (3 / 2)`. -/
theorem nonconvex_iteration_complexity {L σ_g0 σ_g σ_h0 σ_h δ_h a_g a_h fStar F0 ε : ℝ} {T : ℕ}
    (hL : 0 < L) (hF0_pos : 0 < F0) (hε : 0 < ε)
    (hag0 : 0 ≤ a_g) (hag1 : a_g ≤ 1) (hah0 : 0 ≤ a_h) (hah1 : a_h ≤ 1)
    (hσg0 : 0 ≤ σ_g0) (hσg : 0 ≤ σ_g) (hσg0_le : σ_g0 ≤ a_g * σ_g)
    (hσh0 : 0 ≤ σ_h0) (hσh : 0 ≤ σ_h) (hσh0_le : σ_h0 ≤ a_h * σ_h) (hδh : 0 ≤ δ_h)
    (hf : TauCeti.HasLipschitzHessian L f) (hf_lb : ∀ z, fStar ≤ f z)
    (hF0 : ∫ ω, (f (x 0 ω) - fStar) ∂μ ≤ F0)
    (hg : IsITGradMomentum (scnmAlpha a_g L (ncvOptM d L F0 σ_g σ_h δ_h a_h T) T)
      x g gradOracle)
    (hH : IsHBHessMomentum (scnmBeta a_h L (ncvOptM d L F0 σ_g σ_h δ_h a_h T) T)
      x H hessOracle)
    (hH_symm : ∀ t < T, ∀ ω, (H t ω).IsSymm)
    (hstep : ∀ t < T, ∀ ω,
      IsCubicStep (ncvOptM d L F0 σ_g σ_h δ_h a_h T) (g t ω) (H t ω) (x t ω) (x (t + 1) ω))
    (hx_meas : ∀ s, AEStronglyMeasurable (x s) μ)
    (hg0_meas : AEStronglyMeasurable (g 0) μ) (hH0_meas : AEStronglyMeasurable (H 0) μ)
    (hf_int : ∀ t ≤ T, Integrable (fun ω ↦ f (x t ω)) μ)
    (hmu_int : ∀ t < T,
      Integrable (fun ω ↦ accuracyMeasure f (ncvOptM d L F0 σ_g σ_h δ_h a_h T) (x (t + 1) ω)) μ)
    (hr_int : ∀ k, Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ)) μ)
    (hn0_int : Integrable (fun ω ↦ ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2)) μ)
    (hn0_bound : ∫ ω, ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤ σ_g0 ^ ((3 : ℝ) / 2))
    (hn : IsMartingaleDifference (fun k ω ↦ gradOracle (k + 1)
        (transportPoint (scnmAlpha a_g L (ncvOptM d L F0 σ_g σ_h δ_h a_h T) T)
          (x k ω) (x (k + 1) ω)) ω -
      gradient f (transportPoint (scnmAlpha a_g L (ncvOptM d L F0 σ_g σ_h δ_h a_h T) T)
        (x k ω) (x (k + 1) ω))) ℱ μ)
    (hn_L2 : ∀ k, MemLp (fun ω ↦ gradOracle (k + 1)
        (transportPoint (scnmAlpha a_g L (ncvOptM d L F0 σ_g σ_h δ_h a_h T) T)
          (x k ω) (x (k + 1) ω)) ω -
      gradient f (transportPoint (scnmAlpha a_g L (ncvOptM d L F0 σ_g σ_h δ_h a_h T) T)
        (x k ω) (x (k + 1) ω))) 2 μ)
    (hn_var : ∀ k, ∫ ω, ‖gradOracle (k + 1)
        (transportPoint (scnmAlpha a_g L (ncvOptM d L F0 σ_g σ_h δ_h a_h T) T)
          (x k ω) (x (k + 1) ω)) ω -
      gradient f (transportPoint (scnmAlpha a_g L (ncvOptM d L F0 σ_g σ_h δ_h a_h T) T)
        (x k ω) (x (k + 1) ω))‖ ^ (2 : ℕ) ∂μ ≤ σ_g ^ (2 : ℕ))
    (hN0_int : Integrable (fun ω ↦ ‖H 0 ω - hessianMatrix f (x 0 ω)‖ ^ (3 : ℕ)) μ)
    (hN0_cube : ∫ ω, ‖H 0 ω - hessianMatrix f (x 0 ω)‖ ^ (3 : ℕ) ∂μ ≤ σ_h0 ^ (3 : ℕ))
    (hN_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω)))
    (hN_symm : ∀ k, ∀ᵐ ω ∂μ,
      (hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω)).IsSymm)
    (hN_mean : ∀ k,
      μ[fun ω ↦ hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω) | ℱ k] =ᵐ[μ] 0)
    (hN_var : ∀ k, ∀ᵐ ω ∂μ, μ[fun ω' ↦ (hessOracle (k + 1) (x (k + 1) ω') ω' -
        hessianMatrix f (x (k + 1) ω')) ^ (2 : ℕ) | ℱ k] ω ≤
        σ_h ^ (2 : ℕ) • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hN_bdd : ∀ k, ∀ᵐ ω ∂μ,
      ‖hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω)‖ ≤ δ_h)
    (hT : 1 ≤ T) (hT_ge : ncvIterComplexity d L F0 σ_g σ_h δ_h a_g a_h ε ≤ (T : ℝ)) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, accuracyMeasure f (ncvOptM d L F0 σ_g σ_h δ_h a_h T) (x (t + 1) ω) ∂μ ≤
      ε ^ ((3 : ℝ) / 2) := by
  have hrate := nonconvex_convergence_rate_opt_M hL hF0_pos hag0 hag1 hah0 hah1
    hσg0 hσg hσg0_le hσh0 hσh hσh0_le hδh hf hf_lb hF0 hg hH hH_symm hstep hx_meas hg0_meas
    hH0_meas hf_int hmu_int hr_int hn0_int hn0_bound hn hn_L2 hn_var hN0_int hN0_cube hN_meas
    hN_symm hN_mean hN_var hN_bdd hT
  have halg := ncv_iter_complexity_algebraic hL hF0_pos hε hag0 hah0 hah1 hσg hσh hδh hT hT_ge
  linarith

end NonconvexRates

/-! ### 6. Concrete Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

private def wUnit : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

private lemma wUnit_norm : ‖wUnit‖ = 1 := by
  have hsq : ‖wUnit‖ ^ (2 : ℕ) = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [wUnit]
  nlinarith [norm_nonneg wUnit]

private lemma eq_smul_wUnit (u : EuclideanSpace ℝ (Fin 1)) : u = (u 0) • wUnit := by
  ext i; fin_cases i; simp [wUnit]

private lemma norm_smul_wUnit (r : ℝ) : ‖r • wUnit‖ = |r| := by
  rw [norm_smul, Real.norm_eq_abs, wUnit_norm, mul_one]

private lemma inner_smul_wUnit (a b : ℝ) : ⟪a • wUnit, b • wUnit⟫_ℝ = a * b := by
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, wUnit_norm]; ring

private lemma toEuclideanLin_smul_one_wUnit (h r : ℝ) :
    (h • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin (r • wUnit) = (h * r) • wUnit := by
  ext i; fin_cases i; simp [wUnit]; ring

private lemma norm_smul_one_fin1 (c : ℝ) : ‖c • (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs, Matrix.cstar_norm_def,
    show Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) by ext v i; simp,
    ContinuousLinearMap.norm_id, mul_one]

private def cubicStep1D (M c h : ℝ) : ℝ :=
  if 0 ≤ c then (h - Real.sqrt (h ^ (2 : ℕ) + 2 * M * c)) / M
  else (Real.sqrt (h ^ (2 : ℕ) - 2 * M * c) - h) / M

private lemma cubicStep1D_opt {M c h : ℝ} (hM : 0 < M) (hh : 0 ≤ h) :
    c + h * cubicStep1D M c h + (M / 2) * |cubicStep1D M c h| * cubicStep1D M c h = 0 := by
  unfold cubicStep1D; split_ifs with hc
  · set s := Real.sqrt (h ^ (2 : ℕ) + 2 * M * c)
    have hs_ge : h ≤ s := by
      simpa [Real.sqrt_sq hh] using
        Real.sqrt_le_sqrt (show h ^ (2 : ℕ) ≤ h ^ (2 : ℕ) + 2 * M * c by nlinarith)
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hM.le)]
    have hs2 : s ^ (2 : ℕ) = h ^ (2 : ℕ) + 2 * M * c := Real.sq_sqrt (by nlinarith)
    field_simp [hM.ne']; nlinarith
  · push Not at hc; set s := Real.sqrt (h ^ (2 : ℕ) - 2 * M * c)
    have hs_ge : h ≤ s := by
      simpa [Real.sqrt_sq hh] using
        Real.sqrt_le_sqrt (show h ^ (2 : ℕ) ≤ h ^ (2 : ℕ) - 2 * M * c by nlinarith)
    rw [abs_of_nonneg (div_nonneg (by linarith) hM.le)]
    have hs2 : s ^ (2 : ℕ) = h ^ (2 : ℕ) - 2 * M * c := Real.sq_sqrt (by nlinarith)
    field_simp [hM.ne']; nlinarith

private lemma isCubicStep_fin1_smul {M c h : ℝ} (hM : 0 < M) (hh : 0 ≤ h)
    (x : EuclideanSpace ℝ (Fin 1)) :
    IsCubicStep M (c • wUnit) (h • (1 : Matrix (Fin 1) (Fin 1) ℝ)) x
      (x + cubicStep1D M c h • wUnit) := by
  rw [isCubicStep_iff]; intro y _
  set r := cubicStep1D M c h; set u := (y - x) 0
  have hopt := cubicStep1D_opt hM hh (c := c)
  change cubicModel M (c • wUnit) (h • (1 : Matrix (Fin 1) (Fin 1) ℝ)) x (x + r • wUnit) ≤
    cubicModel M (c • wUnit) (h • (1 : Matrix (Fin 1) (Fin 1) ℝ)) x y
  rw [show cubicModel M (c • wUnit) (h • (1 : Matrix (Fin 1) (Fin 1) ℝ)) x (x + r • wUnit) =
      c * r + (1 / 2 : ℝ) * h * r ^ (2 : ℕ) + (M / 6) * |r| ^ (3 : ℕ) by
      rw [cubicModel_def, add_sub_cancel_left, toEuclideanLin_smul_one_wUnit,
        inner_smul_wUnit, inner_smul_wUnit, norm_smul_wUnit]; ring,
    show cubicModel M (c • wUnit) (h • (1 : Matrix (Fin 1) (Fin 1) ℝ)) x y =
      c * u + (1 / 2 : ℝ) * h * u ^ (2 : ℕ) + (M / 6) * |u| ^ (3 : ℕ) by
      rw [cubicModel_def, eq_smul_wUnit (y - x), toEuclideanLin_smul_one_wUnit,
        inner_smul_wUnit, inner_smul_wUnit, norm_smul_wUnit]; ring]
  have hcub : 0 ≤ |u| ^ (3 : ℕ) + 2 * |r| ^ (3 : ℕ) - 3 * |r| * r * u := by
    have h1 := mul_le_mul_of_nonneg_left
      (show r * u ≤ |r| * |u| by rw [← abs_mul]; exact le_abs_self _)
      (show (0 : ℝ) ≤ 3 * |r| by positivity)
    linarith [h1, show 0 ≤ (|u| - |r|) ^ (2 : ℕ) * (|u| + 2 * |r|) by positivity,
      show 3 * |r| * (|r| * |u|) = 3 * |r| ^ (2 : ℕ) * |u| by ring,
      show 3 * |r| * (r * u) = 3 * |r| * r * u by ring,
      show (|u| - |r|) ^ (2 : ℕ) * (|u| + 2 * |r|) =
        |u| ^ (3 : ℕ) + 2 * |r| ^ (3 : ℕ) - 3 * |r| ^ (2 : ℕ) * |u| by ring]
  have hr2 : |r| * r ^ (2 : ℕ) = |r| ^ (3 : ℕ) := by rw [← sq_abs r]; ring
  have hdiff : (c * u + (1 / 2 : ℝ) * h * u ^ (2 : ℕ) + (M / 6) * |u| ^ (3 : ℕ)) -
        (c * r + (1 / 2 : ℝ) * h * r ^ (2 : ℕ) + (M / 6) * |r| ^ (3 : ℕ)) =
      (1 / 2 : ℝ) * h * (u - r) ^ (2 : ℕ) +
        (M / 6) * (|u| ^ (3 : ℕ) + 2 * |r| ^ (3 : ℕ) - 3 * |r| * r * u) := by
    rw [show c = -(h * r + (M / 2) * |r| * r) by linarith]; linear_combination (M / 2) * hr2
  linarith [hdiff, show (0 : ℝ) ≤ (1 / 2 : ℝ) * h * (u - r) ^ (2 : ℕ) by positivity,
    mul_nonneg (show (0 : ℝ) ≤ M / 6 by positivity) hcub]

private def fairCoinMu : Measure Bool :=
  (2 : ENNReal)⁻¹ • Measure.dirac false + (2 : ENNReal)⁻¹ • Measure.dirac true

private lemma isProbabilityMeasure_fairCoinMu : IsProbabilityMeasure fairCoinMu := by
  refine ⟨?_⟩
  simp only [fairCoinMu, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ .univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

private lemma integral_fairCoinMu {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (φ : Bool → E) :
    ∫ b, φ b ∂fairCoinMu = (1 / 2 : ℝ) • φ false + (1 / 2 : ℝ) • φ true := by
  have : IsProbabilityMeasure fairCoinMu := isProbabilityMeasure_fairCoinMu
  rw [fairCoinMu, integral_add_measure (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv]

private def fairCoinFilt : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq n := if n = 0 then ⊥ else ⊤
  mono' m n hmn := by
    by_cases hm : m = 0
    · simp only [hm, ↓reduceIte]; exact bot_le
    · have hn : n ≠ 0 := by omega
      simp only [hm, hn, ↓reduceIte]; exact le_rfl
  le' n := by split_ifs <;> [exact bot_le; exact le_rfl]

private def wSign (b : Bool) : ℝ := if b then 1 else -1

private def wGradNoise : ℕ → Bool → ℝ
  | 0, b => wSign b | 1, b => wSign b | _ + 2, _ => 0

private def wHessNoise : ℕ → Bool → ℝ
  | 0, b => (1 / 2 : ℝ) * wSign b | 1, b => (1 / 2 : ℝ) * wSign b | _ + 2, _ => 0

private def wQuad (z : EuclideanSpace ℝ (Fin 1)) : ℝ := ‖z‖ ^ (2 : ℕ) / 2

private lemma hessianMatrix_wQuad (z : EuclideanSpace ℝ (Fin 1)) :
    hessianMatrix wQuad z = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  apply (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin 1) (n := Fin 1)).injective
  ext v i; rw [toEuclideanLin_hessianMatrix]
  change (TauCeti.hessianOperator wQuad z v) i = _
  rw [show wQuad = fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ (2 : ℕ) / 2 from rfl,
    PaperLib.Optimization.hessianOperator_half_norm_sq z]; simp

private def wGradOracle (t : ℕ) (y : EuclideanSpace ℝ (Fin 1)) (b : Bool) :
    EuclideanSpace ℝ (Fin 1) := gradient wQuad y + wGradNoise t b • wUnit

private def wHessOracle (t : ℕ) (y : EuclideanSpace ℝ (Fin 1)) (b : Bool) :
    Matrix (Fin 1) (Fin 1) ℝ :=
  hessianMatrix wQuad y + wHessNoise t b • (1 : Matrix (Fin 1) (Fin 1) ℝ)

private def wState (α β M : ℝ) : ℕ → Bool → EuclideanSpace ℝ (Fin 1) × ℝ × ℝ
  | 0, b => (wUnit, 1 + wSign b, 1 + (1 / 2 : ℝ) * wSign b)
  | t + 1, b =>
      let st := wState α β M t b
      let xNext := st.1 + cubicStep1D M st.2.1 st.2.2 • wUnit
      (xNext, (1 - α) * st.2.1 + α * ((transportPoint α st.1 xNext) 0 + wGradNoise (t + 1) b),
        (1 - β) * st.2.2 + β * (1 + wHessNoise (t + 1) b))

private lemma wState_h_nonneg {α β M : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (t : ℕ) (b : Bool) :
    0 ≤ (wState α β M t b).2.2 := by
  induction t with
  | zero => cases b <;> simp [wState, wSign] <;> norm_num
  | succ k ih =>
    have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
    have hord : 0 ≤ 1 + wHessNoise (k + 1) b := by
      cases k <;> cases b <;> simp [wHessNoise, wSign] <;> norm_num
    change 0 ≤ (1 - β) * (wState α β M k b).2.2 + β * (1 + wHessNoise (k + 1) b); nlinarith

/-- Joint intended-domain non-vacuity witness: on `ℝ^1` with quadratic objective
`f(z) = ‖z‖^2 / 2`, `L = 1`, `M = 100`, `T = 2`, and a fair-coin Rademacher stochastic oracle
(`σ_g = 1`, `σ_h = δ_h = 1 / 2`, `F0 = 1 / 2`), all hypotheses of
`nonconvex_convergence_rate_default_params` hold simultaneously and yield its explicit rate. -/
theorem exists_nontrivial_nonconvex_scnm_run :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (L M σ_g0 σ_g σ_h0 σ_h δ_h a_g a_h fStar F0 : ℝ) (T : ℕ)
      (f : EuclideanSpace ℝ (Fin 1) → ℝ) (x g : ℕ → Bool → EuclideanSpace ℝ (Fin 1))
      (H : ℕ → Bool → Matrix (Fin 1) (Fin 1) ℝ)
      (gradOracle : ℕ → EuclideanSpace ℝ (Fin 1) → Bool → EuclideanSpace ℝ (Fin 1))
      (hessOracle : ℕ → EuclideanSpace ℝ (Fin 1) → Bool → Matrix (Fin 1) (Fin 1) ℝ),
      IsProbabilityMeasure μ ∧ 0 < L ∧ 100 * L ≤ M ∧ 1 ≤ T ∧
      0 < σ_g ∧ 0 < σ_h ∧ 0 < δ_h ∧ 0 < F0 ∧ σ_g0 ≤ a_g * σ_g ∧ σ_h0 ≤ a_h * σ_h ∧
      TauCeti.HasLipschitzHessian L f ∧
      (∀ z, fStar ≤ f z) ∧ (∫ ω, (f (x 0 ω) - fStar) ∂μ ≤ F0) ∧
      IsITGradMomentum (scnmAlpha a_g L M T) x g gradOracle ∧
      IsHBHessMomentum (scnmBeta a_h L M T) x H hessOracle ∧
      IsMartingaleDifference (fun k ω ↦ gradOracle (k + 1)
          (transportPoint (scnmAlpha a_g L M T) (x k ω) (x (k + 1) ω)) ω -
        gradient f (transportPoint (scnmAlpha a_g L M T) (x k ω) (x (k + 1) ω))) ℱ μ ∧
      (∫ ω, ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤ σ_g0 ^ ((3 : ℝ) / 2)) ∧
      (∫ ω, ‖H 0 ω - hessianMatrix f (x 0 ω)‖ ^ (3 : ℕ) ∂μ ≤ σ_h0 ^ (3 : ℕ)) ∧
      (∀ t < T, ∀ ω, (H t ω).IsSymm) ∧
      (∀ t < T, ∀ ω, IsCubicStep M (g t ω) (H t ω) (x t ω) (x (t + 1) ω)) ∧
      (1 / 1008 : ℝ) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          ∫ ω, accuracyMeasure f M (x (t + 1) ω) ∂μ) ≤
        Real.sqrt M * F0 / (T : ℝ) +
          40 * (L ^ ((3 : ℝ) / 8) / M ^ ((3 : ℝ) / 8)) * σ_g ^ ((3 : ℝ) / 2) +
          73 * (46 : ℝ) ^ ((3 : ℝ) / 2) * (L ^ ((3 : ℝ) / 2) / M ^ (3 : ℕ)) *
            hessEffCubeVar 1 σ_h δ_h (46 * (L / M)) +
          20 * (a_g ^ ((9 : ℝ) / 14) * σ_g ^ ((3 : ℝ) / 2) / (T : ℝ) ^ ((3 : ℝ) / 7)) +
          803 * (a_h ^ ((9 : ℝ) / 5) *
            hessEffCubeVar 1 σ_h δ_h (a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5)) /
              (M ^ ((3 : ℝ) / 2) * (T : ℝ) ^ ((3 : ℝ) / 5))) := by
  let : IsProbabilityMeasure fairCoinMu := isProbabilityMeasure_fairCoinMu
  set L : ℝ := 1; set M : ℝ := 100; set T : ℕ := 2
  set α : ℝ := scnmAlpha 1 L M T; set β : ℝ := scnmBeta 1 L M T
  have hL : 0 < L := by norm_num [L]
  have hM : 0 < M := by norm_num [M]
  have hML : 100 * L ≤ M := by norm_num [L, M]
  have hT : 1 ≤ T := by omega
  have hβ0 : 0 < β := scnmBeta_pos hL hM
  have hβ1 : β ≤ 1 := scnmBeta_le_one hM hML zero_le_one le_rfl hT
  let x : ℕ → Bool → EuclideanSpace ℝ (Fin 1) := fun t b ↦ (wState α β M t b).1
  let g : ℕ → Bool → EuclideanSpace ℝ (Fin 1) := fun t b ↦ (wState α β M t b).2.1 • wUnit
  let H : ℕ → Bool → Matrix (Fin 1) (Fin 1) ℝ :=
    fun t b ↦ (wState α β M t b).2.2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hf : TauCeti.HasLipschitzHessian L wQuad :=
    PaperLib.Optimization.hasLipschitzHessian_half_norm_sq.mono (by norm_num [L])
  have hf_lb : ∀ z, (0 : ℝ) ≤ wQuad z := fun z ↦ div_nonneg (sq_nonneg _) (by norm_num)
  have hF0 : ∫ ω, (wQuad (x 0 ω) - 0) ∂fairCoinMu ≤ 1 / 2 := by
    simp_rw [show ∀ b, wQuad (x 0 b) - 0 = 1 / 2 from fun _ ↦ by
      simp only [x, wState, wQuad, wUnit_norm, sub_zero]; norm_num]
    rw [integral_fairCoinMu]; norm_num
  have hg : IsITGradMomentum α x g wGradOracle := by
    rw [isITGradMomentum_iff]; refine ⟨fun b ↦ ?_, fun t b ↦ ?_⟩
    · simp only [g, x, wGradOracle, wState, wGradNoise,
        show gradient wQuad wUnit = wUnit from
          PaperLib.Optimization.gradient_half_norm_sq wUnit,
        add_smul, one_smul]
    · set y := transportPoint α (x t b) (x (t + 1) b)
      have hgrad_y : gradient wQuad y = (y 0) • wUnit :=
        (PaperLib.Optimization.gradient_half_norm_sq y).trans (eq_smul_wUnit y)
      change ((1 - α) * (wState α β M t b).2.1 + α * (y 0 + wGradNoise (t + 1) b)) • wUnit =
        (1 - α) • ((wState α β M t b).2.1 • wUnit) +
          α • (gradient wQuad y + wGradNoise (t + 1) b • wUnit)
      rw [hgrad_y, ← add_smul, smul_smul, smul_smul, ← add_smul]
  have hH : IsHBHessMomentum β x H wHessOracle := by
    rw [isHBHessMomentum_iff]; refine ⟨fun b ↦ ?_, fun t b ↦ ?_⟩
    · simp only [H, x, wHessOracle, wState, wHessNoise, hessianMatrix_wQuad, add_smul, one_smul]
    · change ((1 - β) * (wState α β M t b).2.2 + β * (1 + wHessNoise (t + 1) b)) •
          (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        (1 - β) • ((wState α β M t b).2.2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) +
          β • (hessianMatrix wQuad (x (t + 1) b) +
            wHessNoise (t + 1) b • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      rw [hessianMatrix_wQuad, show (1 : Matrix (Fin 1) (Fin 1) ℝ) +
          wHessNoise (t + 1) b • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
          (1 + wHessNoise (t + 1) b) • (1 : Matrix (Fin 1) (Fin 1) ℝ) by
        rw [add_smul, one_smul], smul_smul, smul_smul, ← add_smul]
  have hH_symm : ∀ t < T, ∀ ω, (H t ω).IsSymm := fun _ _ _ ↦ Matrix.isSymm_one.smul _
  have hstep : ∀ t < T, ∀ ω, IsCubicStep M (g t ω) (H t ω) (x t ω) (x (t + 1) ω) :=
    fun t _ b ↦ isCubicStep_fin1_smul hM (wState_h_nonneg hβ0 hβ1 t b) (x t b)
  have hgn_eq : ∀ k b, wGradOracle (k + 1) (transportPoint α (x k b) (x (k + 1) b)) b -
      gradient wQuad (transportPoint α (x k b) (x (k + 1) b)) = wGradNoise (k + 1) b • wUnit :=
    fun _ _ ↦ by simp only [wGradOracle, add_sub_cancel_left]
  have hHn_eq : ∀ k b, wHessOracle (k + 1) (x (k + 1) b) b -
      hessianMatrix wQuad (x (k + 1) b) = wHessNoise (k + 1) b • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    fun _ _ ↦ by simp only [wHessOracle, add_sub_cancel_left]
  have hn0_bound : ∫ ω, ‖g 0 ω - gradient wQuad (x 0 ω)‖ ^ ((3 : ℝ) / 2) ∂fairCoinMu ≤
      (1 : ℝ) ^ ((3 : ℝ) / 2) := by
    simp_rw [show ∀ b, ‖g 0 b - gradient wQuad (x 0 b)‖ ^ ((3 : ℝ) / 2) = 1 from fun b ↦ by
      rw [show g 0 b - gradient wQuad (x 0 b) = wSign b • wUnit by
          simp only [g, x, wState,
            show gradient wQuad wUnit = wUnit from
              PaperLib.Optimization.gradient_half_norm_sq wUnit,
            add_smul, one_smul, add_sub_cancel_left], norm_smul_wUnit]
      cases b <;> simp [wSign]]
    rw [integral_fairCoinMu]; norm_num
  have hn : IsMartingaleDifference
      (fun k ω ↦ wGradOracle (k + 1) (transportPoint α (x k ω) (x (k + 1) ω)) ω -
        gradient wQuad (transportPoint α (x k ω) (x (k + 1) ω))) fairCoinFilt fairCoinMu := by
    simp_rw [hgn_eq]; rw [isMartingaleDifference_iff]
    refine ⟨fun _ ↦ (@Measurable.of_discrete Bool _ ⊤ _ _ _).stronglyMeasurable,
      fun _ ↦ Integrable.of_finite, fun k ↦ ?_⟩
    cases k with
    | zero =>
      change fairCoinMu[fun b ↦ wGradNoise 1 b • wUnit | ⊥] =ᵐ[fairCoinMu] 0
      rw [condExp_bot]; exact ae_of_all _ fun _ ↦ by
        rw [integral_fairCoinMu]
        simp only [wGradNoise, wSign, Bool.false_eq_true, ↓reduceIte, Pi.zero_apply, smul_smul]
        norm_num
    | succ m =>
      rw [show (fun b ↦ wGradNoise (m + 2) b • wUnit) = 0 by ext b; simp [wGradNoise],
        condExp_zero]
  have hn_var : ∀ k, ∫ ω, ‖wGradOracle (k + 1) (transportPoint α (x k ω) (x (k + 1) ω)) ω -
      gradient wQuad (transportPoint α (x k ω) (x (k + 1) ω))‖ ^ (2 : ℕ) ∂fairCoinMu ≤
      (1 : ℝ) ^ (2 : ℕ) := by
    intro k; simp_rw [hgn_eq, norm_smul_wUnit]
    cases k with
    | zero =>
      simp_rw [show ∀ b, |wGradNoise 1 b| ^ (2 : ℕ) = 1 from by
        rintro (_ | _) <;> simp [wGradNoise, wSign]]
      rw [integral_fairCoinMu]; norm_num
    | succ m => simp [wGradNoise]
  have hN0_cube : ∫ ω, ‖H 0 ω - hessianMatrix wQuad (x 0 ω)‖ ^ (3 : ℕ) ∂fairCoinMu ≤
      (1 / 2 : ℝ) ^ (3 : ℕ) := by
    simp_rw [show ∀ b, ‖H 0 b - hessianMatrix wQuad (x 0 b)‖ ^ (3 : ℕ) = (1 / 2 : ℝ) ^ (3 : ℕ)
      from fun b ↦ by
        rw [show H 0 b - hessianMatrix wQuad (x 0 b) =
            ((1 / 2 : ℝ) * wSign b) • (1 : Matrix (Fin 1) (Fin 1) ℝ) by
            simp only [H, x, wState, hessianMatrix_wQuad, add_smul, one_smul, add_sub_cancel_left],
          norm_smul_one_fin1]
        cases b <;> simp [wSign]]
    rw [integral_fairCoinMu]; norm_num
  have hN_mean : ∀ k,
      fairCoinMu[fun ω ↦ wHessOracle (k + 1) (x (k + 1) ω) ω -
        hessianMatrix wQuad (x (k + 1) ω) | fairCoinFilt k] =ᵐ[fairCoinMu] 0 := by
    intro k; simp_rw [hHn_eq]
    cases k with
    | zero =>
      change fairCoinMu[fun b ↦ wHessNoise 1 b • (1 : Matrix (Fin 1) (Fin 1) ℝ) | ⊥] =ᵐ[fairCoinMu]
        0
      rw [condExp_bot]; exact ae_of_all _ fun _ ↦ by
        rw [integral_fairCoinMu]
        simp only [wHessNoise, wSign, Bool.false_eq_true, ↓reduceIte, Pi.zero_apply, smul_smul]
        norm_num
    | succ m =>
      rw [show (fun b ↦ wHessNoise (m + 2) b • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 0 by
        ext b; simp [wHessNoise], condExp_zero]
  have hN_var : ∀ k, ∀ᵐ ω ∂fairCoinMu,
      fairCoinMu[fun ω' ↦ (wHessOracle (k + 1) (x (k + 1) ω') ω' -
        hessianMatrix wQuad (x (k + 1) ω')) ^ (2 : ℕ) | fairCoinFilt k] ω ≤
        (1 / 2 : ℝ) ^ (2 : ℕ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    intro k; simp_rw [hHn_eq]
    cases k with
    | zero =>
      rw [show (fun b ↦ (wHessNoise 1 b • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ (2 : ℕ)) =
          fun _ ↦ (1 / 2 : ℝ) ^ (2 : ℕ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) by
          ext b i j; cases b <;> simp [wHessNoise, wSign, smul_pow],
        condExp_const (fairCoinFilt.le 0)]
      exact ae_of_all _ fun _ ↦ le_rfl
    | succ m =>
      rw [show (fun b ↦ (wHessNoise (m + 2) b • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ (2 : ℕ)) = 0 by
          ext b i j; simp [wHessNoise], condExp_zero]
      exact ae_of_all _ fun _ ↦ by
        rw [Pi.zero_apply, Matrix.le_iff, sub_zero]
        exact Matrix.PosSemidef.smul Matrix.PosSemidef.one (by norm_num)
  have hN_bdd : ∀ k, ∀ᵐ ω ∂fairCoinMu,
      ‖wHessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix wQuad (x (k + 1) ω)‖ ≤ 1 / 2 := by
    intro k; simp_rw [hHn_eq, norm_smul_one_fin1]
    exact ae_of_all _ fun b ↦ by cases k <;> cases b <;> simp [wHessNoise, wSign]
  have hrate := nonconvex_convergence_rate_default_params (a_g := 1) (a_h := 1)
    (σ_g0 := 1) (σ_g := 1) (σ_h0 := 1 / 2) (σ_h := 1 / 2) (δ_h := 1 / 2)
    (fStar := 0) (F0 := 1 / 2) hL hML zero_le_one le_rfl zero_le_one le_rfl
    zero_le_one zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hf hf_lb hF0 hg hH hH_symm hstep
    (fun _ ↦ (@Measurable.of_discrete Bool _ ⊤ _ _ _).aestronglyMeasurable)
    (@Measurable.of_discrete Bool _ ⊤ _ _ _).aestronglyMeasurable
    (@Measurable.of_discrete Bool _ ⊤ _ _ _).aestronglyMeasurable
    (fun _ _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite)
    (fun _ ↦ Integrable.of_finite) Integrable.of_finite hn0_bound hn (fun _ ↦ MemLp.of_discrete)
    hn_var Integrable.of_finite hN0_cube
    (fun _ ↦ (@Measurable.of_discrete Bool _ ⊤ _ _ _).stronglyMeasurable)
    (fun k ↦ ae_of_all _ fun b ↦ by rw [hHn_eq]; exact Matrix.isSymm_one.smul _)
    hN_mean hN_var hN_bdd hT
  exact ⟨fairCoinMu, fairCoinFilt, L, M, 1, 1, 1 / 2, 1 / 2, 1 / 2, 1, 1, 0, 1 / 2, T,
    wQuad, x, g, H, wGradOracle, wHessOracle, isProbabilityMeasure_fairCoinMu,
    hL, hML, hT, zero_lt_one, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hf, hf_lb, hF0, hg, hH, hn, hn0_bound, hN0_cube, hH_symm, hstep, hrate⟩

end NonVacuityWitness

end Papers.arxiv_2410_19644

end
