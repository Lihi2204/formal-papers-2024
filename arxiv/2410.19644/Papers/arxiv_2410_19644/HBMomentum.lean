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
# Heavy-Ball (HB) Gradient Momentum Bounds and Convergence Rates

Non-asymptotic moment bounds and nonconvex second-order convergence rates for Heavy-Ball (HB)
gradient momentum paired with fresh Hessian oracles (`β = 1`) in Stochastic Cubic Newton under
Lipschitz-continuous gradients, from Chayti, Doikov, and Jaggi, *Improving Stochastic Cubic Newton
with Momentum* (`arXiv:2410.19644`). All proofs use standard Lean axioms only.

## Main declarations

* Error recursion, unrolling, and bias: `hb_grad_error_rec`, `hb_grad_error_unroll`,
  `hb_grad_bias_perfect_prev`.
* HB gradient moment bounds: `integrable_norm_hb_grad_error_rpow`,
  `hb_grad_momentum_step_bound`, `hb_grad_momentum_bound_sharp`, `hb_grad_momentum_bound`.
* Hyperparameter schedules & nonconvex convergence (`β = 1`): `hbAlpha`, `hbEffHessCube`,
  `hbEffInitF0`, `hbEffInitF0_le_of_le`, `hbOptM`, `hb_nonconvex_rate_fixed_M`,
  `hb_nonconvex_rate_opt_M`, `hb_nonconvex_rate_opt_M_zero_init`.

## Source correspondence

From `arXiv:2410.19644`:
* Section 2.2 (single-step HB bias at exact previous estimate): `hb_grad_bias_perfect_prev`.
* Appendix E (`\label{sec:HB}`, `\eqref{HB}`): `hb_grad_error_rec`, `hb_grad_error_unroll`,
  `hb_grad_momentum_step_bound`, `hb_grad_momentum_bound_sharp`, `hb_grad_momentum_bound`,
  `hb_nonconvex_rate_fixed_M`, `hb_nonconvex_rate_opt_M`.
* Appendix A (HB summary rate for `σ_{g,0} = 0`): `hb_nonconvex_rate_opt_M_zero_init`.

## Formalization Notes

See `README.md#formalization-notes`. In particular:
* Retaining the factor `2 √3` (from `4 * (1 / 2) * √3`) on the iterate-bias term requires
  `α = min 1 (40 * L_g ^ (4 / 5) / (M ^ (2 / 5) * σ_g ^ (2 / 5)))` (since
  `40 ^ (3 / 2) = √64000 > √62208 = 144 √3`), with effective Hessian cube
  `hbEffHessCube L_g σ_h = 4 √3 * 40 ^ (15 / 4) * L_g ^ 3 + 73 * σ_h ^ 3`.
* `hbEffInitF0` retains both the `α = 1` and `α < 1` branches of `1 / α`, and decreases as `M`
  increases (`M ≥ L`).
* The third branch of `hbOptM` uses `(hbEffHessCube L_g σ_h) ^ (1 / 2) = σ̃_h ^ (3 / 2)` for
  dimensional consistency.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_19644

open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Private Algebraic and Integration Helpers -/

section PrivateHelpers

private lemma hb_unroll_linear_rec {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c a : ℝ) (ε u v : ℕ → E) (hrec : ∀ t, ε (t + 1) = c • ε t + c • u t + a • v t) (t : ℕ) :
    ε t = c ^ t • ε 0 + c • ∑ k ∈ Finset.range t, c ^ (t - 1 - k) • u k +
      a • ∑ k ∈ Finset.range t, c ^ (t - 1 - k) • v k := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hsum : ∀ w : ℕ → E, ∑ k ∈ Finset.range (t + 1), c ^ (t - k) • w k =
        c • (∑ k ∈ Finset.range t, c ^ (t - 1 - k) • w k) + w t := fun w ↦ by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_smul, Finset.smul_sum]
      congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hsub : t - k = (t - 1 - k) + 1 := by have := Finset.mem_range.mp hk; omega
      rw [hsub, pow_succ', mul_smul]
    rw [hrec t, ih, Nat.add_sub_cancel, hsum u, hsum v, pow_succ', mul_smul]
    simp only [smul_add, smul_smul, mul_comm c a]; abel

private lemma hb_sum_range_rev (f : ℕ → ℕ → ℝ) (t : ℕ) :
    ∑ k ∈ Finset.range t, f (t - 1 - k) k = ∑ i ∈ Finset.range t, f i (t - 1 - i) := by
  rw [← Finset.sum_range_reflect (fun k ↦ f (t - 1 - k) k) t]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h : t - 1 - (t - 1 - i) = i := by have := Finset.mem_range.mp hi; omega
  rw [h]

private lemma hb_integrable_fun_sum {Ω ι : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hb_integral_fun_sum {Ω ι : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (hb_integrable_fun_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma hb_integral_le_add3 {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {F A B C : Ω → ℝ} (hF_nn : ∀ ω, 0 ≤ F ω) (hFG : ∀ ω, F ω ≤ A ω + B ω + C ω)
    (hA : Integrable A μ) (hB : Integrable B μ) (hC : Integrable C μ) :
    ∫ ω, F ω ∂μ ≤ (∫ ω, A ω ∂μ) + (∫ ω, B ω ∂μ) + ∫ ω, C ω ∂μ := by
  have hAB : Integrable (fun ω ↦ A ω + B ω) μ := hA.add hB
  have hle : ∫ ω, F ω ∂μ ≤ ∫ ω, A ω + B ω + C ω ∂μ := by
    by_cases hF : Integrable F μ
    · exact integral_mono hF (hAB.add hC) hFG
    · rw [integral_undef hF]; exact integral_nonneg fun ω ↦ (hF_nn ω).trans (hFG ω)
  rwa [integral_add hAB hC, integral_add hA hB] at hle

private lemma rpow_three_halves_young {γ r : ℝ} (hγ : 0 < γ) (hr : 0 ≤ r) :
    r ^ ((3 : ℝ) / 2) ≤
      (1 / 2 : ℝ) / γ ^ ((3 : ℝ) / 2) + (1 / 2 : ℝ) * γ ^ ((3 : ℝ) / 2) * r ^ (3 : ℕ) := by
  have hγ32 : 0 < γ ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hγ _
  have hr_sq : (r ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) = r ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr, ← Real.rpow_natCast r 3]; norm_num
  have hmul : 2 * γ ^ ((3 : ℝ) / 2) * r ^ ((3 : ℝ) / 2) ≤
      1 + (γ ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) * r ^ (3 : ℕ) := by
    nlinarith [sq_nonneg (γ ^ ((3 : ℝ) / 2) * r ^ ((3 : ℝ) / 2) - 1), hr_sq]
  have hdiv := div_le_div_of_nonneg_right hmul (show 0 ≤ 2 * γ ^ ((3 : ℝ) / 2) by positivity)
  refine (le_of_eq ?_).trans (hdiv.trans_eq ?_) <;> field_simp [hγ32.ne']

private lemma integrable_norm_rpow_three_halves_of_cube {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] [SeminormedAddCommGroup E] {Y : Ω → E}
    (hY : Integrable (fun ω ↦ ‖Y ω‖ ^ (3 : ℕ)) μ) :
    Integrable (fun ω ↦ ‖Y ω‖ ^ ((3 : ℝ) / 2)) μ := by
  have heq : (fun ω ↦ ‖Y ω‖ ^ ((3 : ℝ) / 2)) = fun ω ↦ Real.sqrt (‖Y ω‖ ^ (3 : ℕ)) := by
    ext1 ω
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ‖Y ω‖ 3, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖Y ω‖ ^ ((3 : ℝ) / 2)) μ := by
    rw [heq]; exact Real.continuous_sqrt.comp_aestronglyMeasurable hY.aestronglyMeasurable
  refine ((integrable_const (1 / 2 : ℝ)).add (hY.const_mul (1 / 2 : ℝ))).mono' hmeas
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; dsimp only [Pi.add_apply]
  simpa only [Real.one_rpow, div_one, mul_one] using
    rpow_three_halves_young zero_lt_one (norm_nonneg (Y ω))

private lemma rpow_prod4 {a b c d p q r s e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) :
    (a ^ p * b ^ q * c ^ r / d ^ s) ^ e =
      a ^ (p * e) * b ^ (q * e) * c ^ (r * e) / d ^ (s * e) := by
  rw [Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul ha, ← Real.rpow_mul hb, ← Real.rpow_mul hc, ← Real.rpow_mul hd]

private lemma rpow_prod3 {a b c p q r e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a ^ p * b ^ q / c ^ r) ^ e = a ^ (p * e) * b ^ (q * e) / c ^ (r * e) := by
  rw [Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul ha, ← Real.rpow_mul hb, ← Real.rpow_mul hc]

private lemma hb_avg_one_step_progress {d : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {L M fStar F0 : ℝ} (hM : 0 < M) (hLM : L ≤ M) (hf : TauCeti.HasLipschitzHessian L f)
    (hf_lb : ∀ y, fStar ≤ f y) (hF0 : ∫ ω, f (x 0 ω) ∂μ - fStar ≤ F0)
    (hH_symm : ∀ t ω, (H t ω).IsSymm)
    (hstep : ∀ t ω, IsCubicStep M (g t ω) (H t ω) (x t ω) (x (t + 1) ω))
    (hf_int : ∀ t, Integrable (fun ω ↦ f (x t ω)) μ)
    (hμ_int : ∀ t, Integrable (fun ω ↦ accuracyMeasure f M (x (t + 1) ω)) μ)
    (hr_int : ∀ t, Integrable (fun ω ↦ ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ)) μ)
    (hε_int : ∀ t, Integrable (fun ω ↦ ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2)) μ)
    (hHess_int : ∀ t, Integrable (fun ω ↦ ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ)) μ)
    {T : ℕ} (hT : 1 ≤ T) :
    (1 / 1008 : ℝ) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, accuracyMeasure f M (x (t + 1) ω) ∂μ) +
      (M ^ ((3 : ℝ) / 2) / 72) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ) ≤
      Real.sqrt M * F0 / (T : ℝ) +
        4 * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ) +
        (73 / M ^ ((3 : ℝ) / 2)) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          ∫ ω, ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) ∂μ) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsqrtM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hM32_eq : Real.sqrt M * M = M ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]; nth_rw 2 [← Real.rpow_one M]; rw [← Real.rpow_add hM]; norm_num
  have hM2_eq : Real.sqrt M * M ^ ((3 : ℝ) / 2) = M ^ (2 : ℕ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hM, ← Real.rpow_natCast M 2]; norm_num
  have hpt : ∀ t ω,
      (1 / 1008 : ℝ) * accuracyMeasure f M (x (t + 1) ω) +
          (M ^ ((3 : ℝ) / 2) / 72) * ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ≤
        Real.sqrt M * (f (x t ω) - f (x (t + 1) ω)) +
          4 * ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) +
          (73 / M ^ ((3 : ℝ) / 2)) * ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) := fun t ω ↦ by
    have hmul := mul_le_mul_of_nonneg_left
      (one_step_cubic_newton_progress hM hLM hf (hH_symm t ω) (hstep t ω)) hsqrtM.le
    rw [norm_sub_rev (x t ω) (x (t + 1) ω), norm_sub_rev (gradient f (x t ω)) (g t ω),
      norm_sub_rev (hessianMatrix f (x t ω)) (H t ω)] at hmul
    have hM32_ne : M ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hM _).ne'
    have h1 : Real.sqrt M * ((1 / (1008 * Real.sqrt M)) * accuracyMeasure f M (x (t + 1) ω)) =
        (1 / 1008 : ℝ) * accuracyMeasure f M (x (t + 1) ω) := by field_simp [hsqrtM.ne']
    have h2 : Real.sqrt M * (M * ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) / 72) =
        (M ^ ((3 : ℝ) / 2) / 72) * ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) := by rw [← hM32_eq]; ring
    have h3 : Real.sqrt M * (4 * ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) / Real.sqrt M) =
        4 * ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) := by field_simp [hsqrtM.ne']
    have h4 : Real.sqrt M * (73 * ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) / M ^ (2 : ℕ)) =
        (73 / M ^ ((3 : ℝ) / 2)) * ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) := by
      rw [← hM2_eq]; field_simp [hsqrtM.ne', hM32_ne]
    rw [mul_sub, mul_sub, mul_add, h1, h2, h3, h4] at hmul; linarith
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ by
    have hf_sub : Integrable (fun ω ↦ f (x t ω) - f (x (t + 1) ω)) μ :=
      (hf_int t).sub (hf_int (t + 1))
    have hL_int : Integrable (fun ω ↦ (1 / 1008 : ℝ) * accuracyMeasure f M (x (t + 1) ω) +
        (M ^ ((3 : ℝ) / 2) / 72) * ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ)) μ :=
      ((hμ_int t).const_mul _).add ((hr_int t).const_mul _)
    have hR1_int : Integrable (fun ω ↦ Real.sqrt M * (f (x t ω) - f (x (t + 1) ω)) +
        4 * ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2)) μ :=
      (hf_sub.const_mul _).add ((hε_int t).const_mul _)
    have hR_int : Integrable (fun ω ↦ Real.sqrt M * (f (x t ω) - f (x (t + 1) ω)) +
        4 * ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) +
        (73 / M ^ ((3 : ℝ) / 2)) * ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ)) μ :=
      hR1_int.add ((hHess_int t).const_mul _)
    have hm := integral_mono hL_int hR_int (hpt t)
    rwa [integral_add ((hμ_int t).const_mul _) ((hr_int t).const_mul _),
      integral_add hR1_int ((hHess_int t).const_mul _),
      integral_add (hf_sub.const_mul _) ((hε_int t).const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_sub (hf_int t) (hf_int (t + 1))] at hm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_range_sub' (fun t ↦ ∫ ω, f (x t ω) ∂μ) T] at hsum
  have hfT : fStar ≤ ∫ ω, f (x T ω) ∂μ := by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const fStar) (hf_int T) fun ω ↦ hf_lb (x T ω)
  have hdiv := mul_le_mul_of_nonneg_left
    (show (1 / 1008 : ℝ) * ∑ t ∈ Finset.range T, ∫ ω, accuracyMeasure f M (x (t + 1) ω) ∂μ +
          (M ^ ((3 : ℝ) / 2) / 72) * ∑ t ∈ Finset.range T,
            ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ ≤
        Real.sqrt M * F0 +
          4 * ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ +
          (73 / M ^ ((3 : ℝ) / 2)) * ∑ t ∈ Finset.range T,
            ∫ ω, ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) ∂μ by
      linarith [mul_le_mul_of_nonneg_left (show ∫ ω, f (x 0 ω) ∂μ - ∫ ω, f (x T ω) ∂μ ≤ F0 by
        linarith) hsqrtM.le]) (show 0 ≤ 1 / (T : ℝ) by positivity)
  linarith [hdiv, show (1 / (T : ℝ)) * (Real.sqrt M * F0) = Real.sqrt M * F0 / (T : ℝ) by ring]

end PrivateHelpers

/-! ### 2. Heavy-Ball (HB) Gradient Error Recursion, Unrolling, and Single-Step Bias -/

section HBGradRecursion

variable {d : ℕ} {Ω : Type*} {α : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {gradOracle : ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}

/-- One-step error recursion for Heavy-Ball (HB) gradient momentum:
`ε_{t+1} = (1 - α) (ε_t + (∇f(x_t) - ∇f(x_{t+1}))) + α n_{t+1}`. -/
theorem hb_grad_error_rec (hg : IsHBGradMomentum α x g gradOracle) (t : ℕ) (ω : Ω) :
    g (t + 1) ω - gradient f (x (t + 1) ω) =
      (1 - α) • (g t ω - gradient f (x t ω) +
          (gradient f (x t ω) - gradient f (x (t + 1) ω))) +
        α • (gradOracle (t + 1) (x (t + 1) ω) ω - gradient f (x (t + 1) ω)) := by
  rw [((isHBGradMomentum_iff α x g gradOracle).mp hg).2 t ω]
  simp only [sub_add_sub_cancel, smul_sub]
  have h1 : (1 - α) • gradient f (x (t + 1) ω) + α • gradient f (x (t + 1) ω) =
      gradient f (x (t + 1) ω) := by rw [← add_smul, sub_add_cancel, one_smul]
  nth_rw 1 [← h1]; abel

/-- Unrolled error formula for Heavy-Ball (HB) gradient momentum for all `t : ℕ`. -/
theorem hb_grad_error_unroll (hg : IsHBGradMomentum α x g gradOracle) (t : ℕ) (ω : Ω) :
    g t ω - gradient f (x t ω) =
      (1 - α) ^ t • (g 0 ω - gradient f (x 0 ω)) +
        (1 - α) • ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) •
          (gradient f (x k ω) - gradient f (x (k + 1) ω)) +
        α • ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) •
          (gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)) :=
  hb_unroll_linear_rec (1 - α) α (fun s ↦ g s ω - gradient f (x s ω))
    (fun k ↦ gradient f (x k ω) - gradient f (x (k + 1) ω))
    (fun k ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω))
    (fun s ↦ by simpa only [smul_add] using hb_grad_error_rec hg s ω) t

/-- Single-step Heavy-Ball gradient bias identity when the previous estimator is exact
(`g t = ∇f(x t)`) and the fresh gradient oracle is unbiased. -/
theorem hb_grad_bias_perfect_prev {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    (hg : IsHBGradMomentum α x g gradOracle) (t : ℕ)
    (hprev : ∀ ω, g t ω = gradient f (x t ω))
    (hdiff_int : Integrable (fun ω ↦ gradient f (x t ω) - gradient f (x (t + 1) ω)) μ)
    (hn_int : Integrable
      (fun ω ↦ gradOracle (t + 1) (x (t + 1) ω) ω - gradient f (x (t + 1) ω)) μ)
    (hn_mean : ∫ ω, (gradOracle (t + 1) (x (t + 1) ω) ω - gradient f (x (t + 1) ω)) ∂μ = 0) :
    ∫ ω, (g (t + 1) ω - gradient f (x (t + 1) ω)) ∂μ =
      (1 - α) • ∫ ω, (gradient f (x t ω) - gradient f (x (t + 1) ω)) ∂μ := by
  have hpt : ∀ ω, g (t + 1) ω - gradient f (x (t + 1) ω) =
      (1 - α) • (gradient f (x t ω) - gradient f (x (t + 1) ω)) +
        α • (gradOracle (t + 1) (x (t + 1) ω) ω - gradient f (x (t + 1) ω)) := fun ω ↦ by
    simpa only [hprev ω, sub_self, zero_add] using hb_grad_error_rec (f := f) hg t ω
  have h1 : Integrable (fun ω ↦ (1 - α) • (gradient f (x t ω) - gradient f (x (t + 1) ω))) μ :=
    hdiff_int.smul (1 - α)
  have h2 : Integrable (fun ω ↦
      α • (gradOracle (t + 1) (x (t + 1) ω) ω - gradient f (x (t + 1) ω))) μ := hn_int.smul α
  simp_rw [hpt]
  rw [integral_add h1 h2, integral_smul, integral_smul, hn_mean, smul_zero, add_zero]

end HBGradRecursion

/-! ### 3. Heavy-Ball (HB) Gradient Momentum Moment Bounds -/

section HBGradMomentumBounds

variable {d : ℕ} {Ω : Type*} {α : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {gradOracle : ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}

private lemma hb_grad_error_rpow_pointwise_le {L_g : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hf_g : TauCeti.HasLipschitzGrad L_g f (gradient f))
    (hg : IsHBGradMomentum α x g gradOracle) (t : ℕ) (ω : Ω) :
    ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ≤
      Real.sqrt 3 *
        ((1 - α) ^ ((3 : ℝ) * (t : ℝ) / 2) * ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2) +
          (1 - α) ^ ((3 : ℝ) / 2) * L_g ^ ((3 : ℝ) / 2) / Real.sqrt α *
            ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) *
              ‖x (k + 1) ω - x k ω‖ ^ ((3 : ℝ) / 2) +
          α ^ ((3 : ℝ) / 2) *
            ‖∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) •
              (gradOracle (k + 1) (x (k + 1) ω) ω -
                gradient f (x (k + 1) ω))‖ ^ ((3 : ℝ) / 2)) := by
  have hLg : 0 ≤ L_g := hf_g.nonneg
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  set S_diff : EuclideanSpace ℝ (Fin d) :=
    ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) • (gradient f (x k ω) - gradient f (x (k + 1) ω))
  set S_noise : EuclideanSpace ℝ (Fin d) :=
    ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) •
      (gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω))
  have hdiff_norm : ‖S_diff‖ ≤
      L_g * ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * ‖x (k + 1) ω - x k ω‖ := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg h1α _)]
    have hk : ‖gradient f (x k ω) - gradient f (x (k + 1) ω)‖ ≤ L_g * ‖x (k + 1) ω - x k ω‖ := by
      simpa only [norm_sub_rev] using hf_g.lipschitz (x k ω) (x (k + 1) ω)
    exact (mul_le_mul_of_nonneg_left hk (pow_nonneg h1α _)).trans_eq (by ring)
  have hnorm_le : ‖g t ω - gradient f (x t ω)‖ ≤
      (1 - α) ^ t * ‖g 0 ω - gradient f (x 0 ω)‖ +
        (1 - α) * L_g * ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * ‖x (k + 1) ω - x k ω‖ +
        α * ‖S_noise‖ := by
    have htri1 := norm_add_le
      ((1 - α) ^ t • (g 0 ω - gradient f (x 0 ω)) + (1 - α) • S_diff) (α • S_noise)
    have htri2 := norm_add_le ((1 - α) ^ t • (g 0 ω - gradient f (x 0 ω))) ((1 - α) • S_diff)
    rw [hb_grad_error_unroll hg t ω]
    rw [norm_smul, Real.norm_of_nonneg hα0.le] at htri1
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg h1α t),
      Real.norm_of_nonneg h1α] at htri2
    linarith [mul_le_mul_of_nonneg_left hdiff_norm h1α]
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * ‖x (k + 1) ω - x k ω‖ :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg h1α _) (norm_nonneg _)
  have ht1 : ((1 - α) ^ t * ‖g 0 ω - gradient f (x 0 ω)‖) ^ ((3 : ℝ) / 2) =
      (1 - α) ^ ((3 : ℝ) * (t : ℝ) / 2) * ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2) := by
    rw [Real.mul_rpow (pow_nonneg h1α t) (norm_nonneg _), ← Real.rpow_natCast (1 - α) t,
      ← Real.rpow_mul h1α]; congr 2; ring
  have ht2 : ((1 - α) * L_g *
      ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * ‖x (k + 1) ω - x k ω‖) ^ ((3 : ℝ) / 2) ≤
      (1 - α) ^ ((3 : ℝ) / 2) * L_g ^ ((3 : ℝ) / 2) / Real.sqrt α *
        ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * ‖x (k + 1) ω - x k ω‖ ^ ((3 : ℝ) / 2) := by
    have hrefl_in := hb_sum_range_rev (fun m n ↦ (1 - α) ^ m * ‖x (n + 1) ω - x n ω‖) t
    have hrefl_out :=
      (hb_sum_range_rev (fun m n ↦ (1 - α) ^ m * ‖x (n + 1) ω - x n ω‖ ^ ((3 : ℝ) / 2)) t).symm
    have hj := rpow_three_halves_weighted_geom_sum_le hα0 hα1
      (fun i ↦ norm_nonneg (x (t - 1 - i + 1) ω - x (t - 1 - i) ω)) t
    rw [Real.mul_rpow (mul_nonneg h1α hLg) hsum_nn, Real.mul_rpow h1α hLg, hrefl_in]
    refine (mul_le_mul_of_nonneg_left (hrefl_out ▸ hj) (by positivity)).trans_eq ?_
    rw [one_div, Real.inv_rpow hα0.le, ← Real.sqrt_eq_rpow]; ring
  have ht3 : (α * ‖S_noise‖) ^ ((3 : ℝ) / 2) = α ^ ((3 : ℝ) / 2) * ‖S_noise‖ ^ ((3 : ℝ) / 2) :=
    Real.mul_rpow hα0.le (norm_nonneg _)
  refine (Real.rpow_le_rpow (norm_nonneg _) hnorm_le (by norm_num)).trans
    ((add_three_rpow_three_halves_le (by positivity) (by positivity) (by positivity)).trans ?_)
  rw [ht1, ht3]; exact mul_le_mul_of_nonneg_left (by linarith [ht2]) (Real.sqrt_nonneg 3)

section MomentBounds

variable {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}

/-- Integrability of `‖g t ω - ∇f(x t ω)‖^(3 / 2)` for HB gradient momentum iterates. -/
theorem integrable_norm_hb_grad_error_rpow {L_g : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hf_g : TauCeti.HasLipschitzGrad L_g f (gradient f))
    (hg : IsHBGradMomentum α x g gradOracle)
    (hx_meas : ∀ s, AEStronglyMeasurable (x s) μ) (hg0_meas : AEStronglyMeasurable (g 0) μ)
    (hn0_int : Integrable (fun ω ↦ ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2)) μ)
    (hr_int : ∀ k, Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ)) μ)
    (hn : IsMartingaleDifference
      (fun k ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)) ℱ μ)
    (hn_L2 : ∀ k, MemLp
      (fun ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)) 2 μ) (t : ℕ) :
    Integrable (fun ω ↦ ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2)) μ := by
  have hgrad_cont : Continuous (gradient f) := hf_g.continuous_grad
  let nSeq := fun k ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)
  have hg_meas : ∀ s, AEStronglyMeasurable (g s) μ := fun s ↦ by
    induction s with
    | zero => exact hg0_meas
    | succ k ih =>
      have horacle : AEStronglyMeasurable (fun ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω) μ := by
        convert (((hn.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).aestronglyMeasurable).add
          (hgrad_cont.comp_aestronglyMeasurable (hx_meas (k + 1))) using 1
        ext1 ω; exact (sub_add_cancel _ _).symm
      rw [show g (k + 1) = fun ω ↦ (1 - α) • g k ω + α • gradOracle (k + 1) (x (k + 1) ω) ω from
        funext (((isHBGradMomentum_iff α x g gradOracle).mp hg).2 k)]
      exact (ih.const_smul (1 - α)).add (horacle.const_smul α)
  have hrpow_meas : AEStronglyMeasurable
      (fun ω ↦ ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2)) μ :=
    ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).comp
      continuous_norm).comp_aestronglyMeasurable
      ((hg_meas t).sub (hgrad_cont.comp_aestronglyMeasurable (hx_meas t)))
  have hS_int : Integrable (fun ω ↦ ‖∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) •
      nSeq k ω‖ ^ ((3 : ℝ) / 2)) μ := by
    simpa only [weightedNoiseSum_def] using integrable_norm_rpow_three_halves_of_memLp
      (memLp_weightedNoiseSum (fun k ↦ (hn_L2 k).const_smul ((1 - α) ^ (t - 1 - k))) t)
  have hdom : Integrable (fun ω ↦ Real.sqrt 3 *
      ((1 - α) ^ ((3 : ℝ) * (t : ℝ) / 2) * ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2) +
        (1 - α) ^ ((3 : ℝ) / 2) * L_g ^ ((3 : ℝ) / 2) / Real.sqrt α *
          ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * ‖x (k + 1) ω - x k ω‖ ^ ((3 : ℝ) / 2) +
        α ^ ((3 : ℝ) / 2) * ‖∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) •
          nSeq k ω‖ ^ ((3 : ℝ) / 2))) μ :=
    (((hn0_int.const_mul _).add ((hb_integrable_fun_sum _ fun k _ ↦
      (integrable_norm_rpow_three_halves_of_cube (hr_int k)).const_mul _).const_mul _)).add
      (hS_int.const_mul _)).const_mul _
  refine hdom.mono' hrpow_meas (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact hb_grad_error_rpow_pointwise_le hα0 hα1 hf_g hg t ω

/-- Single-step `(3 / 2)`-moment bound for Heavy-Ball (HB) gradient momentum under `L_g`-Lipschitz
gradients. -/
theorem hb_grad_momentum_step_bound {L_g σ_g0 σ_g : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hσ : 0 ≤ σ_g)
    (hf_g : TauCeti.HasLipschitzGrad L_g f (gradient f))
    (hg : IsHBGradMomentum α x g gradOracle)
    (hn0_int : Integrable (fun ω ↦ ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2)) μ)
    (hn0_bound : ∫ ω, ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤ σ_g0 ^ ((3 : ℝ) / 2))
    (hr_int : ∀ k, Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ ((3 : ℝ) / 2)) μ)
    (hn : IsMartingaleDifference
      (fun k ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)) ℱ μ)
    (hn_L2 : ∀ k, MemLp
      (fun ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)) 2 μ)
    (hn_var : ∀ k, ∫ ω, ‖gradOracle (k + 1) (x (k + 1) ω) ω -
        gradient f (x (k + 1) ω)‖ ^ (2 : ℕ) ∂μ ≤ σ_g ^ (2 : ℕ))
    (t : ℕ) :
    ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤
      Real.sqrt 3 *
        ((1 - α) ^ ((3 : ℝ) * (t : ℝ) / 2) * σ_g0 ^ ((3 : ℝ) / 2) +
          (1 - α) ^ ((3 : ℝ) / 2) * L_g ^ ((3 : ℝ) / 2) / Real.sqrt α *
            ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) *
              ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ ((3 : ℝ) / 2) ∂μ +
          α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2)) := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  let nSeq := fun k ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)
  have hS_int : Integrable (fun ω ↦ ‖∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) •
      nSeq k ω‖ ^ ((3 : ℝ) / 2)) μ := by
    simpa only [weightedNoiseSum_def] using integrable_norm_rpow_three_halves_of_memLp
      (memLp_weightedNoiseSum (fun k ↦ (hn_L2 k).const_smul ((1 - α) ^ (t - 1 - k))) t)
  have hint_le := hb_integral_le_add3 (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (fun ω ↦ (hb_grad_error_rpow_pointwise_le hα0 hα1 hf_g hg t ω).trans_eq (by ring))
    (hn0_int.const_mul (Real.sqrt 3 * (1 - α) ^ ((3 : ℝ) * (t : ℝ) / 2)))
    ((hb_integrable_fun_sum _ fun k _ ↦ (hr_int k).const_mul _).const_mul
      (Real.sqrt 3 * ((1 - α) ^ ((3 : ℝ) / 2) * L_g ^ ((3 : ℝ) / 2) / Real.sqrt α)))
    (hS_int.const_mul (Real.sqrt 3 * α ^ ((3 : ℝ) / 2)))
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    hb_integral_fun_sum _ fun k _ ↦ (hr_int k).const_mul _] at hint_le
  simp_rw [integral_const_mul] at hint_le
  have hw_sq_le : ∑ k ∈ Finset.range t, ((1 - α) ^ (t - 1 - k)) ^ (2 : ℕ) ≤ 1 / α := by
    rw [hb_sum_range_rev (fun m _ ↦ ((1 - α) ^ m) ^ (2 : ℕ)) t]
    exact (Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm]).trans_le
      (geom_sum_one_sub_sq_le_inv hα0 hα1 t)
  have hnoise_bound : α ^ ((3 : ℝ) / 2) * ∫ ω, ‖∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) •
      nSeq k ω‖ ^ ((3 : ℝ) / 2) ∂μ ≤ α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) := by
    have hraw := (integral_norm_weighted_martingale_sum_rpow_three_halves_le hn hn_L2 hn_var hσ
      (fun k ↦ (1 - α) ^ (t - 1 - k)) t).trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hw_sq_le (by norm_num))
        (Real.rpow_nonneg hσ _))
    refine (mul_le_mul_of_nonneg_left hraw (Real.rpow_nonneg hα0.le _)).trans_eq ?_
    rw [← mul_assoc, one_div, Real.inv_rpow hα0.le, ← Real.rpow_neg hα0.le, ← Real.rpow_add hα0]
    norm_num
  have h0_bound := mul_le_mul_of_nonneg_left hn0_bound
    (mul_nonneg (Real.sqrt_nonneg 3) (Real.rpow_nonneg h1α ((3 : ℝ) * (t : ℝ) / 2)))
  have hnoise_sqrt := mul_le_mul_of_nonneg_left hnoise_bound (Real.sqrt_nonneg 3)
  rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  linarith [hint_le, h0_bound, hnoise_sqrt]

/-- Sharp time-averaged `(3 / 2)`-moment bound for Heavy-Ball (HB) gradient momentum (`T ≥ 1`),
retaining the `1 / 2` Young-inequality factors on the displacement terms. -/
theorem hb_grad_momentum_bound_sharp {L_g γ σ_g0 σ_g : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : 0 < γ) (hσ0 : 0 ≤ σ_g0) (hσ : 0 ≤ σ_g)
    (hf_g : TauCeti.HasLipschitzGrad L_g f (gradient f))
    (hg : IsHBGradMomentum α x g gradOracle)
    (hn0_int : Integrable (fun ω ↦ ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2)) μ)
    (hn0_bound : ∫ ω, ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤ σ_g0 ^ ((3 : ℝ) / 2))
    (hr_int : ∀ k, Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ)) μ)
    (hn : IsMartingaleDifference
      (fun k ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)) ℱ μ)
    (hn_L2 : ∀ k, MemLp
      (fun ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)) 2 μ)
    (hn_var : ∀ k, ∫ ω, ‖gradOracle (k + 1) (x (k + 1) ω) ω -
        gradient f (x (k + 1) ω)‖ ^ (2 : ℕ) ∂μ ≤ σ_g ^ (2 : ℕ))
    {T : ℕ} (hT : 1 ≤ T) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤
      Real.sqrt 3 * (σ_g0 ^ ((3 : ℝ) / 2) / (α * (T : ℝ)) +
        α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) +
        (1 / 2) * (1 - α) ^ ((3 : ℝ) / 2) * L_g ^ ((3 : ℝ) / 2) /
          (α ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2)) +
        (1 / 2) * (1 - α) ^ ((3 : ℝ) / 2) * L_g ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) /
          α ^ ((3 : ℝ) / 2) *
          ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ)) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hLg : 0 ≤ L_g := hf_g.nonneg
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hr32_int : ∀ k, Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ ((3 : ℝ) / 2)) μ :=
    fun k ↦ integrable_norm_rpow_three_halves_of_cube (hr_int k)
  have hsplit : ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ =
      (∫ ω, ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2) ∂μ) +
        ∑ t ∈ Finset.Ico 1 T, ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hT,
      Nat.Ico_zero_eq_range, Finset.sum_range_one]
  have hIco_le : ∑ t ∈ Finset.Ico 1 T, ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤
      Real.sqrt 3 * (((1 - α) / α) * σ_g0 ^ ((3 : ℝ) / 2) +
        (1 - α) ^ ((3 : ℝ) / 2) * L_g ^ ((3 : ℝ) / 2) / α ^ ((3 : ℝ) / 2) *
          ∑ t ∈ Finset.range T, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ ((3 : ℝ) / 2) ∂μ +
        (T : ℝ) * (α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2))) := by
    have hstep_sum := Finset.sum_le_sum fun t (_ : t ∈ Finset.Ico 1 T) ↦
      hb_grad_momentum_step_bound hα0 hα1 hσ hf_g hg hn0_int hn0_bound hr32_int hn hn_L2 hn_var t
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum] at hstep_sum
    have h1 := mul_le_mul_of_nonneg_right
      (geom_sum_Ico_one_sub_rpow_three_halves_le hα0 hα1 T) (Real.rpow_nonneg hσ0 ((3 : ℝ) / 2))
    have h2_eq : ∑ t ∈ Finset.Ico 1 T, ∑ k ∈ Finset.range t,
        (1 - α) ^ (t - 1 - k) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ ((3 : ℝ) / 2) ∂μ =
        ∑ t ∈ Finset.range T, ∑ k ∈ Finset.range t,
          (1 - α) ^ (t - 1 - k) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ ((3 : ℝ) / 2) ∂μ := by
      rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hT,
        Nat.Ico_zero_eq_range, Finset.sum_range_one, Finset.sum_range_zero, zero_add]
    have hα32 : Real.sqrt α * α = α ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]; nth_rw 2 [← Real.rpow_one α]; rw [← Real.rpow_add hα0]; norm_num
    have h2 := (h2_eq ▸ mul_le_mul_of_nonneg_left (sum_geom_rev_le hα0 hα1
        (fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) T)
      (show 0 ≤ (1 - α) ^ ((3 : ℝ) / 2) * L_g ^ ((3 : ℝ) / 2) / Real.sqrt α by positivity)).trans_eq
      (by rw [← mul_assoc, show (1 - α) ^ ((3 : ℝ) / 2) * L_g ^ ((3 : ℝ) / 2) / Real.sqrt α *
            (1 / α) = (1 - α) ^ ((3 : ℝ) / 2) * L_g ^ ((3 : ℝ) / 2) / α ^ ((3 : ℝ) / 2) by
          rw [← hα32]; field_simp [(Real.sqrt_pos.mpr hα0).ne', hα0.ne']])
    have h3 : ∑ _t ∈ Finset.Ico 1 T, α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) ≤
        (T : ℝ) * (α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2)) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le T 1) (by positivity)
    refine hstep_sum.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 3))
    linarith [h1, h2, h3]
  have hyoung_sum : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ ((3 : ℝ) / 2) ∂μ ≤
      (1 / 2 : ℝ) / γ ^ ((3 : ℝ) / 2) + (1 / 2 : ℝ) * γ ^ ((3 : ℝ) / 2) *
          ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ) := by
    have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ by
      have hR : Integrable (fun ω ↦ (1 / 2 : ℝ) / γ ^ ((3 : ℝ) / 2) +
          (1 / 2 : ℝ) * γ ^ ((3 : ℝ) / 2) * ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ)) μ :=
        (integrable_const _).add ((hr_int t).const_mul _)
      have hm := integral_mono (hr32_int t) hR fun ω ↦ rpow_three_halves_young hγ (norm_nonneg _)
      rwa [integral_add (integrable_const _) ((hr_int t).const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul] at hm
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum] at hsum
    exact (mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 / (T : ℝ) by positivity)).trans_eq
      (by field_simp [hT_pos.ne'])
  have hinit_coef : 1 + Real.sqrt 3 * ((1 - α) / α) ≤ Real.sqrt 3 / α := by
    rw [le_div_iff₀ hα0]
    have h1le : (1 : ℝ) ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
    nlinarith [show Real.sqrt 3 * ((1 - α) / α) * α = Real.sqrt 3 * (1 - α) by field_simp [hα0.ne']]
  have hinit := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hinit_coef (Real.rpow_nonneg hσ0 ((3 : ℝ) / 2)))
    (show 0 ≤ 1 / (T : ℝ) by positivity)
  have hdisp := mul_le_mul_of_nonneg_left hyoung_sum
    (show 0 ≤ Real.sqrt 3 * ((1 - α) ^ ((3 : ℝ) / 2) * L_g ^ ((3 : ℝ) / 2) / α ^ ((3 : ℝ) / 2))
      by positivity)
  rw [hsplit, mul_add]
  have hcomb1 := mul_le_mul_of_nonneg_left hn0_bound (show 0 ≤ 1 / (T : ℝ) by positivity)
  have hcomb2 := mul_le_mul_of_nonneg_left hIco_le (show 0 ≤ 1 / (T : ℝ) by positivity)
  have hTcancel : (1 / (T : ℝ)) * (Real.sqrt 3 * ((T : ℝ) *
      (α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2)))) =
      Real.sqrt 3 * (α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2)) := by field_simp [hT_pos.ne']
  ring_nf at hinit hdisp hcomb1 hcomb2 hTcancel ⊢; linarith

/-- Time-averaged `(3 / 2)`-moment bound for Heavy-Ball (HB) gradient momentum (`T ≥ 1`) with
unit coefficient on the Young-inequality bias terms. -/
theorem hb_grad_momentum_bound {L_g γ σ_g0 σ_g : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : 0 < γ) (hσ0 : 0 ≤ σ_g0) (hσ : 0 ≤ σ_g)
    (hf_g : TauCeti.HasLipschitzGrad L_g f (gradient f))
    (hg : IsHBGradMomentum α x g gradOracle)
    (hn0_int : Integrable (fun ω ↦ ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2)) μ)
    (hn0_bound : ∫ ω, ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤ σ_g0 ^ ((3 : ℝ) / 2))
    (hr_int : ∀ k, Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ)) μ)
    (hn : IsMartingaleDifference
      (fun k ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)) ℱ μ)
    (hn_L2 : ∀ k, MemLp
      (fun ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)) 2 μ)
    (hn_var : ∀ k, ∫ ω, ‖gradOracle (k + 1) (x (k + 1) ω) ω -
        gradient f (x (k + 1) ω)‖ ^ (2 : ℕ) ∂μ ≤ σ_g ^ (2 : ℕ))
    {T : ℕ} (hT : 1 ≤ T) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤
      Real.sqrt 3 * (σ_g0 ^ ((3 : ℝ) / 2) / (α * (T : ℝ)) +
        α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) +
        (1 - α) ^ ((3 : ℝ) / 2) * L_g ^ ((3 : ℝ) / 2) / (α ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2)) +
        (1 - α) ^ ((3 : ℝ) / 2) * L_g ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) / α ^ ((3 : ℝ) / 2) *
          ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ)) := by
  have hsharp := hb_grad_momentum_bound_sharp hα0 hα1 hγ hσ0 hσ hf_g hg hn0_int hn0_bound hr_int
    hn hn_L2 hn_var hT
  have hLg : 0 ≤ L_g := hf_g.nonneg
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hr_nn : 0 ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
      integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3)
  have ht1 : 0 ≤ (1 - α) ^ ((3 : ℝ) / 2) * L_g ^ ((3 : ℝ) / 2) /
      (α ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2)) := by positivity
  have ht2 : 0 ≤ (1 - α) ^ ((3 : ℝ) / 2) * L_g ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) /
      α ^ ((3 : ℝ) / 2) *
      ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ) := by
    positivity
  refine hsharp.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 3))
  ring_nf at ht1 ht2 ⊢; linarith

end MomentBounds

end HBGradMomentumBounds

/-! ### 4. Heavy-Ball (HB) Hyperparameters and Nonconvex Convergence (`β = 1`) -/

section HBConvergence

section HBParams

/-- Heavy-Ball gradient momentum parameter `α = min 1 (40 L_g^(4/5) / (M^(2/5) σ_g^(2/5)))`. -/
def hbAlpha (L_g M σ_g : ℝ) : ℝ :=
  min 1 (40 * L_g ^ ((4 : ℝ) / 5) / (M ^ ((2 : ℝ) / 5) * σ_g ^ ((2 : ℝ) / 5)))

theorem hbAlpha_def (L_g M σ_g : ℝ) :
    hbAlpha L_g M σ_g =
      min 1 (40 * L_g ^ ((4 : ℝ) / 5) / (M ^ ((2 : ℝ) / 5) * σ_g ^ ((2 : ℝ) / 5))) := by rfl

theorem hbAlpha_le_one (L_g M σ_g : ℝ) : hbAlpha L_g M σ_g ≤ 1 := min_le_left _ _

theorem hbAlpha_pos {L_g M σ_g : ℝ} (hLg : 0 < L_g) (hM : 0 < M) (hσg : 0 < σ_g) :
    0 < hbAlpha L_g M σ_g := by
  rw [hbAlpha_def]; exact lt_min zero_lt_one (by positivity)

/-- Effective cubic Hessian variance coefficient `σ̃_h^3 = 4√3 * 40^(15/4) * L_g^3 + 73 * σ_h^3`
for Heavy-Ball gradient momentum with `β = 1`. -/
def hbEffHessCube (L_g σ_h : ℝ) : ℝ :=
  4 * Real.sqrt 3 * (40 : ℝ) ^ ((15 : ℝ) / 4) * L_g ^ (3 : ℕ) + 73 * σ_h ^ (3 : ℕ)

theorem hbEffHessCube_def (L_g σ_h : ℝ) :
    hbEffHessCube L_g σ_h =
      4 * Real.sqrt 3 * (40 : ℝ) ^ ((15 : ℝ) / 4) * L_g ^ (3 : ℕ) + 73 * σ_h ^ (3 : ℕ) := by rfl

theorem hbEffHessCube_nonneg {L_g σ_h : ℝ} (hLg : 0 ≤ L_g) (hσh : 0 ≤ σ_h) :
    0 ≤ hbEffHessCube L_g σ_h := by rw [hbEffHessCube_def]; positivity

theorem hbEffHessCube_pos {L_g σ_h : ℝ} (hLg : 0 < L_g) (hσh : 0 ≤ σ_h) :
    0 < hbEffHessCube L_g σ_h := by rw [hbEffHessCube_def]; positivity

/-- Effective initial suboptimality `F̃_{0, M}` combining `F0` with both the `α = 1` and `α < 1`
initial gradient-noise contributions. -/
def hbEffInitF0 (L_g M σ_g σ_g0 F0 : ℝ) : ℝ :=
  F0 + 4 * Real.sqrt 3 * σ_g0 ^ ((3 : ℝ) / 2) / Real.sqrt M +
    4 * Real.sqrt 3 * σ_g ^ ((2 : ℝ) / 5) * σ_g0 ^ ((3 : ℝ) / 2) /
      (40 * L_g ^ ((4 : ℝ) / 5) * M ^ ((1 : ℝ) / 10))

theorem hbEffInitF0_def (L_g M σ_g σ_g0 F0 : ℝ) :
    hbEffInitF0 L_g M σ_g σ_g0 F0 =
      F0 + 4 * Real.sqrt 3 * σ_g0 ^ ((3 : ℝ) / 2) / Real.sqrt M +
        4 * Real.sqrt 3 * σ_g ^ ((2 : ℝ) / 5) * σ_g0 ^ ((3 : ℝ) / 2) /
          (40 * L_g ^ ((4 : ℝ) / 5) * M ^ ((1 : ℝ) / 10)) := by rfl

@[simp] theorem hbEffInitF0_zero_init (L_g M σ_g F0 : ℝ) :
    hbEffInitF0 L_g M σ_g 0 F0 = F0 := by
  rw [hbEffInitF0_def, Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0)]; simp

theorem hbEffInitF0_pos {L_g M σ_g σ_g0 F0 : ℝ} (hLg : 0 ≤ L_g) (hM : 0 ≤ M)
    (hσg : 0 ≤ σ_g) (hσg0 : 0 ≤ σ_g0) (hF0 : 0 < F0) :
    0 < hbEffInitF0 L_g M σ_g σ_g0 F0 := by
  rw [hbEffInitF0_def]
  have h1 : 0 ≤ 4 * Real.sqrt 3 * σ_g0 ^ ((3 : ℝ) / 2) / Real.sqrt M := by positivity
  have h2 : 0 ≤ 4 * Real.sqrt 3 * σ_g ^ ((2 : ℝ) / 5) * σ_g0 ^ ((3 : ℝ) / 2) /
      (40 * L_g ^ ((4 : ℝ) / 5) * M ^ ((1 : ℝ) / 10)) := by positivity
  linarith

/-- Monotonicity of `hbEffInitF0` in the regularization parameter: increasing `M` (`L ≤ M`)
decreases `hbEffInitF0`. -/
theorem hbEffInitF0_le_of_le {L M L_g σ_g σ_g0 F0 : ℝ} (hL : 0 < L) (hLM : L ≤ M)
    (hLg : 0 < L_g) (hσg : 0 ≤ σ_g) (hσg0 : 0 ≤ σ_g0) :
    hbEffInitF0 L_g M σ_g σ_g0 F0 ≤ hbEffInitF0 L_g L σ_g σ_g0 F0 := by
  rw [hbEffInitF0_def, hbEffInitF0_def]
  have h1 := div_le_div_of_nonneg_left
    (show 0 ≤ 4 * Real.sqrt 3 * σ_g0 ^ ((3 : ℝ) / 2) by positivity)
    (Real.sqrt_pos.mpr hL) (Real.sqrt_le_sqrt hLM)
  have h2 := div_le_div_of_nonneg_left
    (show 0 ≤ 4 * Real.sqrt 3 * σ_g ^ ((2 : ℝ) / 5) * σ_g0 ^ ((3 : ℝ) / 2) by positivity)
    (show 0 < 40 * L_g ^ ((4 : ℝ) / 5) * L ^ ((1 : ℝ) / 10) by positivity)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL.le hLM (by norm_num)) (by positivity))
  linarith

/-- Optimized cubic regularization parameter `M` for Heavy-Ball gradient momentum with `β = 1`. -/
def hbOptM (L L_g σ_g σ_h F0Tilde : ℝ) (T : ℕ) : ℝ :=
  max L (max
    (L_g ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) * (T : ℝ) ^ ((5 : ℝ) / 4) /
      F0Tilde ^ ((5 : ℝ) / 4))
    ((hbEffHessCube L_g σ_h) ^ ((1 : ℝ) / 2) * (T : ℝ) ^ ((1 : ℝ) / 2) /
      F0Tilde ^ ((1 : ℝ) / 2)))

theorem hbOptM_def (L L_g σ_g σ_h F0Tilde : ℝ) (T : ℕ) :
    hbOptM L L_g σ_g σ_h F0Tilde T =
      max L (max
        (L_g ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) * (T : ℝ) ^ ((5 : ℝ) / 4) /
          F0Tilde ^ ((5 : ℝ) / 4))
        ((hbEffHessCube L_g σ_h) ^ ((1 : ℝ) / 2) * (T : ℝ) ^ ((1 : ℝ) / 2) /
          F0Tilde ^ ((1 : ℝ) / 2))) := by rfl

theorem le_hbOptM_left (L L_g σ_g σ_h F0Tilde : ℝ) (T : ℕ) :
    L ≤ hbOptM L L_g σ_g σ_h F0Tilde T := le_max_left _ _

end HBParams

section HBConvergenceProofs

variable {d : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m0} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
  {gradOracle : ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
  {hessOracle : ℕ → EuclideanSpace ℝ (Fin d) → Ω → Matrix (Fin d) (Fin d) ℝ}

private lemma two_sqrt_three_div_forty_rpow_le :
    2 * Real.sqrt 3 / (40 : ℝ) ^ ((3 : ℝ) / 2) ≤ 1 / 72 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
  refine le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity) ?_
  have h40 : ((40 : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) = (40 : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (40 : ℝ) 3]
    norm_num
  rw [h40, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num

/-- Nonconvex second-order convergence rate of Stochastic Cubic Newton with Heavy-Ball gradient
momentum (`α = hbAlpha L_g M σ_g`) and fresh Hessian oracles (`β = 1`) for any fixed `M ≥ L`. -/
theorem hb_nonconvex_rate_fixed_M {L M L_g fStar F0 σ_g0 σ_g σ_h : ℝ}
    (hL : 0 < L) (hLM : L ≤ M) (hLg : 0 < L_g) (hσg0 : 0 ≤ σ_g0) (hσg : 0 < σ_g)
    (hf : TauCeti.HasLipschitzHessian L f)
    (hf_g : TauCeti.HasLipschitzGrad L_g f (gradient f))
    (hf_lb : ∀ y, fStar ≤ f y) (hF0 : ∫ ω, f (x 0 ω) ∂μ - fStar ≤ F0)
    (hH_symm : ∀ t ω, (H t ω).IsSymm)
    (hstep : ∀ t ω, IsCubicStep M (g t ω) (H t ω) (x t ω) (x (t + 1) ω))
    (hg : IsHBGradMomentum (hbAlpha L_g M σ_g) x g gradOracle)
    (hH : IsHBHessMomentum 1 x H hessOracle)
    (hf_int : ∀ t, Integrable (fun ω ↦ f (x t ω)) μ)
    (hμ_int : ∀ t, Integrable (fun ω ↦ accuracyMeasure f M (x (t + 1) ω)) μ)
    (hr_int : ∀ t, Integrable (fun ω ↦ ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ)) μ)
    (hε_int : ∀ t, Integrable (fun ω ↦ ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2)) μ)
    (hHess_int : ∀ t, Integrable (fun ω ↦ ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ)) μ)
    (hn0_bound : ∫ ω, ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤ σ_g0 ^ ((3 : ℝ) / 2))
    (hn : IsMartingaleDifference
      (fun k ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)) ℱ μ)
    (hn_L2 : ∀ k, MemLp
      (fun ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)) 2 μ)
    (hn_var : ∀ k, ∫ ω, ‖gradOracle (k + 1) (x (k + 1) ω) ω -
        gradient f (x (k + 1) ω)‖ ^ (2 : ℕ) ∂μ ≤ σ_g ^ (2 : ℕ))
    (hN_cube : ∀ t, ∫ ω, ‖hessOracle t (x t ω) ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) ∂μ ≤
      σ_h ^ (3 : ℕ))
    {T : ℕ} (hT : 1 ≤ T) :
    (1 / 1008 : ℝ) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, accuracyMeasure f M (x (t + 1) ω) ∂μ) ≤
      Real.sqrt M * hbEffInitF0 L_g M σ_g σ_g0 F0 / (T : ℝ) +
        (4 * Real.sqrt 3 * (40 : ℝ) ^ ((3 : ℝ) / 4) + 1 / 72) *
          (L_g ^ ((3 : ℝ) / 5) * σ_g ^ ((6 : ℝ) / 5) / M ^ ((3 : ℝ) / 10)) +
        hbEffHessCube L_g σ_h / M ^ ((3 : ℝ) / 2) := by
  have hM : 0 < M := lt_of_lt_of_le hL hLM
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  set b : ℝ := 40 * L_g ^ ((4 : ℝ) / 5) / (M ^ ((2 : ℝ) / 5) * σ_g ^ ((2 : ℝ) / 5))
  set α : ℝ := hbAlpha L_g M σ_g
  set γ₂ : ℝ := M ^ ((3 : ℝ) / 5) / (L_g ^ ((1 : ℝ) / 5) * σ_g ^ ((2 : ℝ) / 5))
  set γ : ℝ := min (M / (40 * L_g)) γ₂
  have hα0 : 0 < α := hbAlpha_pos hLg hM hσg
  have hα1 : α ≤ 1 := hbAlpha_le_one L_g M σ_g
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hγ : 0 < γ := lt_min (by positivity) (by positivity)
  have h40_γ₂ : 40 * L_g * γ₂ / M = b := by
    have h1 : L_g * (L_g ^ ((1 : ℝ) / 5))⁻¹ = L_g ^ ((4 : ℝ) / 5) := by
      rw [← Real.rpow_neg hLg.le]; nth_rw 1 [← Real.rpow_one L_g]
      rw [← Real.rpow_add hLg]; norm_num
    have h2 : M ^ ((3 : ℝ) / 5) * M⁻¹ = (M ^ ((2 : ℝ) / 5))⁻¹ := by
      rw [← Real.rpow_neg_one M, ← Real.rpow_add hM, ← Real.rpow_neg hM.le]; norm_num
    calc 40 * L_g * γ₂ / M
        = 40 * (L_g * (L_g ^ ((1 : ℝ) / 5))⁻¹) * (M ^ ((3 : ℝ) / 5) * M⁻¹) *
            (σ_g ^ ((2 : ℝ) / 5))⁻¹ := by simp only [γ₂]; ring
      _ = b := by rw [h1, h2]; simp only [b]; ring
  have hα_eq : α = 40 * L_g * γ / M := by
    have hmul := mul_min_of_nonneg (M / (40 * L_g)) γ₂ (show 0 ≤ 40 * L_g / M by positivity)
    rw [show 40 * L_g / M * (M / (40 * L_g)) = 1 by field_simp [hM.ne', hLg.ne'],
      show 40 * L_g / M * γ₂ = b by rw [← h40_γ₂]; ring] at hmul
    exact hmul.symm.trans (by ring)
  have hprog := hb_avg_one_step_progress hM hLM hf hf_lb hF0 hH_symm hstep hf_int hμ_int hr_int
    hε_int hHess_int hT
  have hgrad := hb_grad_momentum_bound_sharp hα0 hα1 hγ hσg0 hσg.le hf_g hg (hε_int 0) hn0_bound
    hr_int hn hn_L2 hn_var hT
  have hhess := mul_le_mul_of_nonneg_left (hb_hess_momentum_bound_beta_one hH hN_cube hT)
    (show 0 ≤ 73 / M ^ ((3 : ℝ) / 2) by positivity)
  have h1α_le : (1 - α) ^ ((3 : ℝ) / 2) ≤ 1 := Real.rpow_le_one h1α (by linarith) (by norm_num)
  have hbias_coef : 2 * Real.sqrt 3 * (1 - α) ^ ((3 : ℝ) / 2) * L_g ^ ((3 : ℝ) / 2) *
      γ ^ ((3 : ℝ) / 2) / α ^ ((3 : ℝ) / 2) ≤ M ^ ((3 : ℝ) / 2) / 72 := by
    have hrat : L_g ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) / α ^ ((3 : ℝ) / 2) =
        M ^ ((3 : ℝ) / 2) / (40 : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [← Real.mul_rpow hLg.le hγ.le, ← Real.div_rpow (by positivity) hα0.le,
        ← Real.div_rpow hM.le (by norm_num)]
      congr 1; rw [hα_eq]; field_simp [hM.ne', hLg.ne', hγ.ne']
    have hle1 := mul_le_mul_of_nonneg_right h1α_le
      (show 0 ≤ 2 * Real.sqrt 3 * (M ^ ((3 : ℝ) / 2) / (40 : ℝ) ^ ((3 : ℝ) / 2)) by positivity)
    have hle2 := mul_le_mul_of_nonneg_right two_sqrt_three_div_forty_rpow_le
      (Real.rpow_nonneg hM.le ((3 : ℝ) / 2))
    nth_rw 1 [← hrat] at hle1; ring_nf at hle1 hle2 ⊢; linarith
  have hinit_le : Real.sqrt M * F0 / (T : ℝ) +
      4 * Real.sqrt 3 * (σ_g0 ^ ((3 : ℝ) / 2) / (α * (T : ℝ))) ≤
      Real.sqrt M * hbEffInitF0 L_g M σ_g σ_g0 F0 / (T : ℝ) := by
    have hinv_α : 1 / α ≤ 1 + 1 / b := by
      rcases min_cases 1 b with ⟨h, _⟩ | ⟨h, _⟩
      · rw [show α = 1 from h]; linarith [show 0 ≤ 1 / b by positivity]
      · rw [show α = b from h]; linarith
    have hsqrtM_sp : M ^ ((2 : ℝ) / 5) * M ^ ((1 : ℝ) / 10) = Real.sqrt M := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hM]; norm_num
    have heq_eff : Real.sqrt M * hbEffInitF0 L_g M σ_g σ_g0 F0 / (T : ℝ) =
        Real.sqrt M * F0 / (T : ℝ) +
          (1 + 1 / b) * (4 * Real.sqrt 3 * σ_g0 ^ ((3 : ℝ) / 2) / (T : ℝ)) := by
      rw [hbEffInitF0_def]; simp only [b]
      have h1 : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
      have h2 : M ^ ((1 : ℝ) / 10) ≠ 0 := by positivity
      have h3 : L_g ^ ((4 : ℝ) / 5) ≠ 0 := by positivity
      have h4 : M ^ ((2 : ℝ) / 5) ≠ 0 := by positivity
      have h5 : σ_g ^ ((2 : ℝ) / 5) ≠ 0 := by positivity
      rw [← hsqrtM_sp] at h1 ⊢; field_simp [h1, h2, h3, h4, h5, hT_pos.ne']; ring
    rw [heq_eff]
    have hmul := mul_le_mul_of_nonneg_right hinv_α
      (show 0 ≤ 4 * Real.sqrt 3 * σ_g0 ^ ((3 : ℝ) / 2) / (T : ℝ) by positivity)
    ring_nf at hmul ⊢; linarith
  have hmid_le : 4 * Real.sqrt 3 * (α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2)) +
      2 * Real.sqrt 3 * (1 - α) ^ ((3 : ℝ) / 2) * L_g ^ ((3 : ℝ) / 2) /
        (α ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2)) ≤
      (4 * Real.sqrt 3 * (40 : ℝ) ^ ((3 : ℝ) / 4) + 1 / 72) *
        (L_g ^ ((3 : ℝ) / 5) * σ_g ^ ((6 : ℝ) / 5) / M ^ ((3 : ℝ) / 10)) +
      4 * Real.sqrt 3 * (40 : ℝ) ^ ((15 : ℝ) / 4) * L_g ^ (3 : ℕ) / M ^ ((3 : ℝ) / 2) := by
    rcases le_total b 1 with hb1 | hb1
    · have hαb : α = b := min_eq_right hb1
      have hγγ₂ : γ = γ₂ := mul_left_cancel₀ (show 40 * L_g / M ≠ 0 by positivity) (by
        have heq : 40 * L_g * γ / M = 40 * L_g * γ₂ / M := by rw [← hα_eq, hαb, h40_γ₂]
        linarith [show 40 * L_g / M * γ = 40 * L_g * γ / M by ring,
          show 40 * L_g / M * γ₂ = 40 * L_g * γ₂ / M by ring])
      have hnoise : 4 * Real.sqrt 3 * (α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2)) =
          4 * Real.sqrt 3 * (40 : ℝ) ^ ((3 : ℝ) / 4) *
            (L_g ^ ((3 : ℝ) / 5) * σ_g ^ ((6 : ℝ) / 5) / M ^ ((3 : ℝ) / 10)) := by
        rw [hαb]; simp only [b]
        rw [Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow (by norm_num) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hLg.le, ← Real.rpow_mul hM.le, ← Real.rpow_mul hσg.le]
        have hσ_sp : σ_g ^ ((3 : ℝ) / 2) / σ_g ^ ((3 : ℝ) / 10) = σ_g ^ ((6 : ℝ) / 5) := by
          rw [← Real.rpow_sub hσg]; norm_num
        norm_num; rw [← hσ_sp]; ring
      have hyoung : 2 * Real.sqrt 3 * (1 - α) ^ ((3 : ℝ) / 2) * L_g ^ ((3 : ℝ) / 2) /
            (α ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2)) ≤
          (1 / 72 : ℝ) * (L_g ^ ((3 : ℝ) / 5) * σ_g ^ ((6 : ℝ) / 5) / M ^ ((3 : ℝ) / 10)) := by
        have hrat : L_g ^ ((3 : ℝ) / 2) / (α ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2)) =
            M ^ ((3 : ℝ) / 2) / ((40 : ℝ) ^ ((3 : ℝ) / 2) * γ₂ ^ (3 : ℕ)) := by
          have h1 : L_g ^ ((3 : ℝ) / 2) / α ^ ((3 : ℝ) / 2) =
              M ^ ((3 : ℝ) / 2) / ((40 : ℝ) ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2)) := by
            rw [← Real.div_rpow hLg.le hα0.le, ← Real.mul_rpow (by norm_num) hγ.le,
              ← Real.div_rpow hM.le (by positivity)]
            congr 1; rw [hα_eq]; field_simp [hM.ne', hLg.ne', hγ.ne']
          have hγ3 : γ ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) = γ ^ (3 : ℕ) := by
            rw [← Real.rpow_add hγ]; norm_num
          rw [← div_div, h1, div_div, mul_assoc, hγ3, hγγ₂]
        have hγ₂3 : M ^ ((3 : ℝ) / 2) / γ₂ ^ (3 : ℕ) =
            L_g ^ ((3 : ℝ) / 5) * σ_g ^ ((6 : ℝ) / 5) / M ^ ((3 : ℝ) / 10) := by
          have hpow : γ₂ ^ (3 : ℕ) =
              M ^ ((9 : ℝ) / 5) / (L_g ^ ((3 : ℝ) / 5) * σ_g ^ ((6 : ℝ) / 5)) := by
            simp only [γ₂]
            rw [div_pow, mul_pow, ← Real.rpow_natCast _ 3, ← Real.rpow_natCast _ 3,
              ← Real.rpow_natCast _ 3, ← Real.rpow_mul hM.le, ← Real.rpow_mul hLg.le,
              ← Real.rpow_mul hσg.le]; norm_num
          have hMsp : M ^ ((3 : ℝ) / 2) / M ^ ((9 : ℝ) / 5) = (M ^ ((3 : ℝ) / 10))⁻¹ := by
            rw [← Real.rpow_sub hM, ← Real.rpow_neg hM.le]; norm_num
          rw [hpow, div_div_eq_mul_div, mul_div_right_comm, hMsp]; ring
        have hle1 : 2 * Real.sqrt 3 * (1 - α) ^ ((3 : ℝ) / 2) * L_g ^ ((3 : ℝ) / 2) /
            (α ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2)) ≤
            2 * Real.sqrt 3 / (40 : ℝ) ^ ((3 : ℝ) / 2) * (M ^ ((3 : ℝ) / 2) / γ₂ ^ (3 : ℕ)) := by
          have h := mul_le_mul_of_nonneg_right h1α_le
            (show 0 ≤ 2 * Real.sqrt 3 * (M ^ ((3 : ℝ) / 2) /
              ((40 : ℝ) ^ ((3 : ℝ) / 2) * γ₂ ^ (3 : ℕ))) by positivity)
          nth_rw 1 [← hrat] at h; ring_nf at h ⊢; linarith
        have hle2 := mul_le_mul_of_nonneg_right two_sqrt_three_div_forty_rpow_le
          (show 0 ≤ M ^ ((3 : ℝ) / 2) / γ₂ ^ (3 : ℕ) by positivity)
        have hle := hle1.trans hle2
        rw [hγ₂3] at hle; exact hle
      have hnn : 0 ≤ 4 * Real.sqrt 3 * (40 : ℝ) ^ ((15 : ℝ) / 4) * L_g ^ (3 : ℕ) /
          M ^ ((3 : ℝ) / 2) := by positivity
      linarith [hnoise, hyoung, hnn]
    · have hα_one : α = 1 := min_eq_left hb1
      have hσ_le : σ_g ^ ((2 : ℝ) / 5) ≤ 40 * L_g ^ ((4 : ℝ) / 5) / M ^ ((2 : ℝ) / 5) :=
        (le_div_iff₀ (by positivity)).mpr
          (by linarith [(le_div_iff₀ (by positivity)).mp hb1])
      have hσ32 : σ_g ^ ((3 : ℝ) / 2) ≤ (40 : ℝ) ^ ((15 : ℝ) / 4) * L_g ^ (3 : ℕ) /
          M ^ ((3 : ℝ) / 2) := by
        have hrp := Real.rpow_le_rpow (by positivity) hσ_le (show (0 : ℝ) ≤ 15 / 4 by norm_num)
        rw [← Real.rpow_mul hσg.le, Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hLg.le,
          ← Real.rpow_mul hM.le] at hrp
        norm_num at hrp; simpa only [Real.rpow_ofNat] using hrp
      rw [hα_one, sub_self, Real.one_rpow, one_mul, Real.zero_rpow (by norm_num),
        mul_zero, zero_mul, zero_div, add_zero]
      have hmul := mul_le_mul_of_nonneg_left hσ32 (show 0 ≤ 4 * Real.sqrt 3 by positivity)
      have hnn : 0 ≤ (4 * Real.sqrt 3 * (40 : ℝ) ^ ((3 : ℝ) / 4) + 1 / 72) *
          (L_g ^ ((3 : ℝ) / 5) * σ_g ^ ((6 : ℝ) / 5) / M ^ ((3 : ℝ) / 10)) := by positivity
      ring_nf at hmul hnn ⊢; linarith
  have h4grad := mul_le_mul_of_nonneg_left hgrad (by norm_num : (0 : ℝ) ≤ 4)
  have havg_r_nn : 0 ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3)
  have hbias_mul := mul_le_mul_of_nonneg_right hbias_coef havg_r_nn
  rw [hbEffHessCube_def]; ring_nf at hprog h4grad hhess hbias_mul hinit_le hmid_le ⊢; linarith

/-- Nonconvex second-order convergence rate of Stochastic Cubic Newton with Heavy-Ball gradient
momentum and fresh Hessian oracles (`β = 1`) at the optimized regularization
`M = hbOptM L L_g σ_g σ_h (hbEffInitF0 L_g L σ_g σ_g0 F0) T`. -/
theorem hb_nonconvex_rate_opt_M {L L_g fStar F0 σ_g0 σ_g σ_h : ℝ} {T : ℕ}
    (hL : 0 < L) (hLg : 0 < L_g) (hF0_pos : 0 < F0) (hσg0 : 0 ≤ σ_g0) (hσg : 0 < σ_g)
    (hσh : 0 ≤ σ_h)
    (hf : TauCeti.HasLipschitzHessian L f)
    (hf_g : TauCeti.HasLipschitzGrad L_g f (gradient f))
    (hf_lb : ∀ y, fStar ≤ f y) (hF0 : ∫ ω, f (x 0 ω) ∂μ - fStar ≤ F0)
    (hH_symm : ∀ t ω, (H t ω).IsSymm)
    (hstep : ∀ t ω,
      IsCubicStep (hbOptM L L_g σ_g σ_h (hbEffInitF0 L_g L σ_g σ_g0 F0) T)
        (g t ω) (H t ω) (x t ω) (x (t + 1) ω))
    (hg : IsHBGradMomentum
      (hbAlpha L_g (hbOptM L L_g σ_g σ_h (hbEffInitF0 L_g L σ_g σ_g0 F0) T) σ_g)
      x g gradOracle)
    (hH : IsHBHessMomentum 1 x H hessOracle)
    (hf_int : ∀ t, Integrable (fun ω ↦ f (x t ω)) μ)
    (hμ_int : ∀ t, Integrable (fun ω ↦
      accuracyMeasure f (hbOptM L L_g σ_g σ_h (hbEffInitF0 L_g L σ_g σ_g0 F0) T)
        (x (t + 1) ω)) μ)
    (hr_int : ∀ t, Integrable (fun ω ↦ ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ)) μ)
    (hε_int : ∀ t, Integrable (fun ω ↦ ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2)) μ)
    (hHess_int : ∀ t, Integrable (fun ω ↦ ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ)) μ)
    (hn0_bound : ∫ ω, ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤ σ_g0 ^ ((3 : ℝ) / 2))
    (hn : IsMartingaleDifference
      (fun k ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)) ℱ μ)
    (hn_L2 : ∀ k, MemLp
      (fun ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)) 2 μ)
    (hn_var : ∀ k, ∫ ω, ‖gradOracle (k + 1) (x (k + 1) ω) ω -
        gradient f (x (k + 1) ω)‖ ^ (2 : ℕ) ∂μ ≤ σ_g ^ (2 : ℕ))
    (hN_cube : ∀ t, ∫ ω, ‖hessOracle t (x t ω) ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) ∂μ ≤
      σ_h ^ (3 : ℕ))
    (hT : 1 ≤ T) :
    (1 / 1008 : ℝ) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, accuracyMeasure f (hbOptM L L_g σ_g σ_h (hbEffInitF0 L_g L σ_g σ_g0 F0) T)
          (x (t + 1) ω) ∂μ) ≤
      Real.sqrt L * hbEffInitF0 L_g L σ_g σ_g0 F0 / (T : ℝ) +
        (1 + 4 * Real.sqrt 3 * (40 : ℝ) ^ ((3 : ℝ) / 4) + 1 / 72) *
          (L_g * hbEffInitF0 L_g L σ_g σ_g0 F0 * σ_g ^ (2 : ℕ) / (T : ℝ)) ^ ((3 : ℝ) / 8) +
        2 * ((hbEffInitF0 L_g L σ_g σ_g0 F0) ^ ((3 : ℝ) / 4) *
          (hbEffHessCube L_g σ_h) ^ ((1 : ℝ) / 4) / (T : ℝ) ^ ((3 : ℝ) / 4)) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  set F0Tilde : ℝ := hbEffInitF0 L_g L σ_g σ_g0 F0
  set Hcube : ℝ := hbEffHessCube L_g σ_h
  set M : ℝ := hbOptM L L_g σ_g σ_h F0Tilde T
  set M₂ : ℝ := L_g ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) * (T : ℝ) ^ ((5 : ℝ) / 4) /
    F0Tilde ^ ((5 : ℝ) / 4)
  set M₃ : ℝ := Hcube ^ ((1 : ℝ) / 2) * (T : ℝ) ^ ((1 : ℝ) / 2) / F0Tilde ^ ((1 : ℝ) / 2)
  have hF0T_pos : 0 < F0Tilde := hbEffInitF0_pos hLg.le hL.le hσg.le hσg0 hF0_pos
  have hH_pos : 0 < Hcube := hbEffHessCube_pos hLg hσh
  have hM₁ : L ≤ M := le_max_left _ _
  have hM₂ : M₂ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM₃ : M₃ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hfixed := hb_nonconvex_rate_fixed_M hL hM₁ hLg hσg0 hσg hf hf_g hf_lb hF0 hH_symm hstep hg
    hH hf_int hμ_int hr_int hε_int hHess_int hn0_bound hn hn_L2 hn_var hN_cube hT
  have heff_le : Real.sqrt M * hbEffInitF0 L_g M σ_g σ_g0 F0 / (T : ℝ) ≤
      Real.sqrt M * F0Tilde / (T : ℝ) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hbEffInitF0_le_of_le hL hM₁ hLg hσg.le hσg0) (Real.sqrt_nonneg M))
      hT_pos.le
  have hgrad_eq : (L_g * F0Tilde * σ_g ^ (2 : ℕ) / (T : ℝ)) ^ ((3 : ℝ) / 8) =
      L_g ^ ((3 : ℝ) / 8) * F0Tilde ^ ((3 : ℝ) / 8) * σ_g ^ ((3 : ℝ) / 4) /
        (T : ℝ) ^ ((3 : ℝ) / 8) := by
    rw [Real.div_rpow (by positivity) hT_pos.le, Real.mul_rpow (by positivity) (sq_nonneg σ_g),
      Real.mul_rpow hLg.le hF0T_pos.le, ← Real.rpow_natCast σ_g 2, ← Real.rpow_mul hσg.le]; norm_num
  have hsqrt_M₂ : Real.sqrt M₂ * F0Tilde / (T : ℝ) =
      (L_g * F0Tilde * σ_g ^ (2 : ℕ) / (T : ℝ)) ^ ((3 : ℝ) / 8) := by
    rw [hgrad_eq, Real.sqrt_eq_rpow, show M₂ ^ ((1 : ℝ) / 2) = _ from
      rpow_prod4 hLg.le hσg.le hT_pos.le hF0T_pos.le]
    have hF : F0Tilde / F0Tilde ^ ((5 : ℝ) / 8) = F0Tilde ^ ((3 : ℝ) / 8) := by
      nth_rw 1 [← Real.rpow_one F0Tilde]; rw [← Real.rpow_sub hF0T_pos]; norm_num
    have hTt : (T : ℝ) ^ ((5 : ℝ) / 8) / (T : ℝ) = ((T : ℝ) ^ ((3 : ℝ) / 8))⁻¹ := by
      nth_rw 2 [← Real.rpow_one (T : ℝ)]; rw [← Real.rpow_sub hT_pos, ← Real.rpow_neg hT_pos.le]
      norm_num
    norm_num; rw [← hF]; calc _ = L_g ^ ((3 : ℝ) / 8) * (F0Tilde / F0Tilde ^ ((5 : ℝ) / 8)) *
        σ_g ^ ((3 : ℝ) / 4) * ((T : ℝ) ^ ((5 : ℝ) / 8) / (T : ℝ)) := by ring
      _ = _ := by rw [hTt]; ring
  have hsqrt_M₃ : Real.sqrt M₃ * F0Tilde / (T : ℝ) =
      F0Tilde ^ ((3 : ℝ) / 4) * Hcube ^ ((1 : ℝ) / 4) / (T : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, show M₃ ^ ((1 : ℝ) / 2) = _ from
      rpow_prod3 hH_pos.le hT_pos.le hF0T_pos.le]
    have hF : F0Tilde / F0Tilde ^ ((1 : ℝ) / 4) = F0Tilde ^ ((3 : ℝ) / 4) := by
      nth_rw 1 [← Real.rpow_one F0Tilde]; rw [← Real.rpow_sub hF0T_pos]; norm_num
    have hTt : (T : ℝ) ^ ((1 : ℝ) / 4) / (T : ℝ) = ((T : ℝ) ^ ((3 : ℝ) / 4))⁻¹ := by
      nth_rw 2 [← Real.rpow_one (T : ℝ)]; rw [← Real.rpow_sub hT_pos, ← Real.rpow_neg hT_pos.le]
      norm_num
    norm_num; rw [← hF]; calc _ = (F0Tilde / F0Tilde ^ ((1 : ℝ) / 4)) * Hcube ^ ((1 : ℝ) / 4) *
        ((T : ℝ) ^ ((1 : ℝ) / 4) / (T : ℝ)) := by ring
      _ = _ := by rw [hTt]; ring
  have hsqrt_M : Real.sqrt M * F0Tilde / (T : ℝ) ≤
      Real.sqrt L * F0Tilde / (T : ℝ) +
        (L_g * F0Tilde * σ_g ^ (2 : ℕ) / (T : ℝ)) ^ ((3 : ℝ) / 8) +
        F0Tilde ^ ((3 : ℝ) / 4) * Hcube ^ ((1 : ℝ) / 4) / (T : ℝ) ^ ((3 : ℝ) / 4) := by
    have hmax : Real.sqrt M ≤ Real.sqrt L + Real.sqrt M₂ + Real.sqrt M₃ := by
      have hcases : M = L ∨ M = M₂ ∨ M = M₃ := by
        simp only [M, hbOptM_def, M₂, M₃, Hcube]
        rcases max_cases L _ with ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl h
        · rw [h]; rcases max_cases M₂ M₃ with ⟨h2, _⟩ | ⟨h2, _⟩
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h2)
      rcases hcases with h | h | h <;> rw [h] <;>
        linarith [Real.sqrt_nonneg L, Real.sqrt_nonneg M₂, Real.sqrt_nonneg M₃]
    have hmul := mul_le_mul_of_nonneg_right hmax (show 0 ≤ F0Tilde / (T : ℝ) by positivity)
    ring_nf at hmul hsqrt_M₂ hsqrt_M₃ ⊢; linarith
  have hterm_M₂ : L_g ^ ((3 : ℝ) / 5) * σ_g ^ ((6 : ℝ) / 5) / M ^ ((3 : ℝ) / 10) ≤
      (L_g * F0Tilde * σ_g ^ (2 : ℕ) / (T : ℝ)) ^ ((3 : ℝ) / 8) := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow (by positivity) hM₂ (by norm_num))).trans_eq ?_
    rw [hgrad_eq, show M₂ ^ ((3 : ℝ) / 10) = _ from rpow_prod4 hLg.le hσg.le hT_pos.le hF0T_pos.le]
    have hLsp : L_g ^ ((3 : ℝ) / 5) / L_g ^ ((9 : ℝ) / 40) = L_g ^ ((3 : ℝ) / 8) := by
      rw [← Real.rpow_sub hLg]; norm_num
    have hσsp : σ_g ^ ((6 : ℝ) / 5) / σ_g ^ ((9 : ℝ) / 20) = σ_g ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_sub hσg]; norm_num
    norm_num; rw [div_div_eq_mul_div, ← hLsp, ← hσsp]; ring
  have hterm_M₃ : Hcube / M ^ ((3 : ℝ) / 2) ≤
      F0Tilde ^ ((3 : ℝ) / 4) * Hcube ^ ((1 : ℝ) / 4) / (T : ℝ) ^ ((3 : ℝ) / 4) := by
    refine (div_le_div_of_nonneg_left hH_pos.le (by positivity)
      (Real.rpow_le_rpow (by positivity) hM₃ (by norm_num))).trans_eq ?_
    rw [show M₃ ^ ((3 : ℝ) / 2) = _ from rpow_prod3 hH_pos.le hT_pos.le hF0T_pos.le]
    have hHsp : Hcube / Hcube ^ ((3 : ℝ) / 4) = Hcube ^ ((1 : ℝ) / 4) := by
      nth_rw 1 [← Real.rpow_one Hcube]; rw [← Real.rpow_sub hH_pos]; norm_num
    norm_num; rw [div_div_eq_mul_div, ← hHsp]; ring
  have hterm_M₂_mul := mul_le_mul_of_nonneg_left hterm_M₂
    (show 0 ≤ 4 * Real.sqrt 3 * (40 : ℝ) ^ ((3 : ℝ) / 4) + 1 / 72 by positivity)
  linarith [hfixed, heff_le, hsqrt_M, hterm_M₂_mul, hterm_M₃]

/-- Zero-initial-error specialization (`g 0 = ∇ f (x 0)`) of the optimized nonconvex Heavy-Ball
(`β = 1`) second-order convergence rate. -/
theorem hb_nonconvex_rate_opt_M_zero_init {L L_g fStar F0 σ_g σ_h : ℝ} {T : ℕ}
    (hL : 0 < L) (hLg : 0 < L_g) (hF0_pos : 0 < F0) (hσg : 0 < σ_g) (hσh : 0 ≤ σ_h)
    (hf : TauCeti.HasLipschitzHessian L f)
    (hf_g : TauCeti.HasLipschitzGrad L_g f (gradient f))
    (hf_lb : ∀ y, fStar ≤ f y) (hF0 : ∫ ω, f (x 0 ω) ∂μ - fStar ≤ F0)
    (hH_symm : ∀ t ω, (H t ω).IsSymm)
    (hstep : ∀ t ω,
      IsCubicStep (hbOptM L L_g σ_g σ_h F0 T) (g t ω) (H t ω) (x t ω) (x (t + 1) ω))
    (hg : IsHBGradMomentum
      (hbAlpha L_g (hbOptM L L_g σ_g σ_h F0 T) σ_g) x g gradOracle)
    (hH : IsHBHessMomentum 1 x H hessOracle)
    (hf_int : ∀ t, Integrable (fun ω ↦ f (x t ω)) μ)
    (hμ_int : ∀ t, Integrable (fun ω ↦
      accuracyMeasure f (hbOptM L L_g σ_g σ_h F0 T) (x (t + 1) ω)) μ)
    (hr_int : ∀ t, Integrable (fun ω ↦ ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ)) μ)
    (hε_int : ∀ t, Integrable (fun ω ↦ ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2)) μ)
    (hHess_int : ∀ t, Integrable (fun ω ↦ ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ)) μ)
    (hg0 : ∀ ω, g 0 ω = gradient f (x 0 ω))
    (hn : IsMartingaleDifference
      (fun k ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)) ℱ μ)
    (hn_L2 : ∀ k, MemLp
      (fun ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)) 2 μ)
    (hn_var : ∀ k, ∫ ω, ‖gradOracle (k + 1) (x (k + 1) ω) ω -
        gradient f (x (k + 1) ω)‖ ^ (2 : ℕ) ∂μ ≤ σ_g ^ (2 : ℕ))
    (hN_cube : ∀ t, ∫ ω, ‖hessOracle t (x t ω) ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) ∂μ ≤
      σ_h ^ (3 : ℕ))
    (hT : 1 ≤ T) :
    (1 / 1008 : ℝ) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, accuracyMeasure f (hbOptM L L_g σ_g σ_h F0 T) (x (t + 1) ω) ∂μ) ≤
      Real.sqrt L * F0 / (T : ℝ) +
        (1 + 4 * Real.sqrt 3 * (40 : ℝ) ^ ((3 : ℝ) / 4) + 1 / 72) *
          (L_g * F0 * σ_g ^ (2 : ℕ) / (T : ℝ)) ^ ((3 : ℝ) / 8) +
        2 * (F0 ^ ((3 : ℝ) / 4) * (hbEffHessCube L_g σ_h) ^ ((1 : ℝ) / 4) /
          (T : ℝ) ^ ((3 : ℝ) / 4)) := by
  have hn0_bound :
      ∫ ω, ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤ (0 : ℝ) ^ ((3 : ℝ) / 2) := by
    simp [hg0]
  have hopt := hb_nonconvex_rate_opt_M hL hLg hF0_pos le_rfl hσg hσh hf hf_g hf_lb hF0 hH_symm
    (by simpa only [hbEffInitF0_zero_init] using hstep)
    (by simpa only [hbEffInitF0_zero_init] using hg) hH hf_int
    (by simpa only [hbEffInitF0_zero_init] using hμ_int) hr_int hε_int hHess_int hn0_bound hn
    hn_L2 hn_var hN_cube hT
  simpa only [hbEffInitF0_zero_init] using hopt

end HBConvergenceProofs

end HBConvergence

end Papers.arxiv_2410_19644

end
