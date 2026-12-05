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

import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Second-Order Momentum (SOM) Gradient Bounds and Convergence Rates

Non-asymptotic moment bounds and nonconvex second-order convergence rates for Second-Order
Momentum (SOM) gradient estimation paired with Heavy-Ball (HB) Hessian momentum in Stochastic
Cubic Newton, from Chayti, Doikov, and Jaggi, *Improving Stochastic Cubic Newton with Momentum*
(`arXiv:2410.19644`). All proofs use standard Lean axioms only.

## Main declarations

* Error recursion & unrolling: `som_grad_error_rec`, `som_grad_error_unroll`.
* SOM gradient moment bounds: `integrable_norm_som_grad_error_rpow`,
  `som_grad_momentum_step_bound`, `som_grad_momentum_bound_of_hess_avg`,
  `som_grad_momentum_bound`, `som_grad_momentum_bound_beta_one`.
* Hyperparameter schedules & nonconvex convergence (`β = 1`): `somGamma`, `somAlpha`, `somOptM`,
  `som_iterate_bias_le`, `som_nonconvex_rate_fixed_M`, `som_nonconvex_rate_opt_M`,
  `som_nonconvex_rate_opt_M_zero_init`.

## Source correspondence

From `arXiv:2410.19644`:
* Appendix D (`\label{sec:SOM}`, `\eqref{SOM}`): `som_grad_error_rec`, `som_grad_error_unroll`,
  `som_grad_momentum_bound`, `som_grad_momentum_bound_beta_one`, `som_nonconvex_rate_fixed_M`,
  `som_nonconvex_rate_opt_M`.
* Appendix A (SOM summary rate for `σ_{g,0} = 0`): `som_nonconvex_rate_opt_M_zero_init`.

## Formalization Notes

See `README.md#formalization-notes`. In particular:
* The general-`β` SOM gradient bound retains the factor `L ^ 3` and convexity factor `9` from the
  HB Hessian momentum bound and avoids the singular equal-parameter geometric sum step by
  exchanging the double summation before substituting the Hessian bound.
* Optimizing `γ = min (M / 3175) (M ^ (3 / 5) * σ_h ^ (4 / 5) / σ_g ^ (2 / 5))` yields the
  dimensionally homogeneous cross term `σ_g ^ (6 / 5) * σ_h ^ (3 / 5) / M ^ (3 / 10)` (and
  optimized rate `σ_g ^ (3 / 4) * σ_h ^ (3 / 8) * F_0 ^ (3 / 8) / T ^ (3 / 8)` with
  `M` fourth branch `σ_h ^ (3 / 2) * T ^ (1 / 2) / F_0 ^ (1 / 2)` and threshold `3175 * L`).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_19644

open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### 1. Private Algebraic and Integration Helpers -/

section PrivateHelpers

private lemma som_unroll_linear_rec {E : Type*} [AddCommGroup E] [Module ℝ E]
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

private lemma som_sum_range_rev (f : ℕ → ℕ → ℝ) (t : ℕ) :
    ∑ k ∈ Finset.range t, f (t - 1 - k) k = ∑ i ∈ Finset.range t, f i (t - 1 - i) := by
  rw [← Finset.sum_range_reflect (fun k ↦ f (t - 1 - k) k) t]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h : t - 1 - (t - 1 - i) = i := by have := Finset.mem_range.mp hi; omega
  rw [h]

private lemma mul_le_half_gamma_sq {γ r s : ℝ} (hγ : 0 < γ) :
    s * r ≤ (γ / 2) * r ^ (2 : ℕ) + (1 / (2 * γ)) * s ^ (2 : ℕ) := by
  have hsq : 0 ≤ (γ * r - s) ^ (2 : ℕ) := sq_nonneg _
  have hmul : 2 * γ * (s * r) ≤ 2 * γ * ((γ / 2) * r ^ (2 : ℕ) + (1 / (2 * γ)) * s ^ (2 : ℕ)) := by
    have hdiv : 2 * γ * ((γ / 2) * r ^ (2 : ℕ) + (1 / (2 * γ)) * s ^ (2 : ℕ)) =
        (γ * r) ^ (2 : ℕ) + s ^ (2 : ℕ) := by field_simp [hγ.ne']
    linarith [hdiv]
  exact le_of_mul_le_mul_left hmul (by positivity)

private lemma avg_rpow_three_halves_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a + b) / 2) ^ ((3 : ℝ) / 2) ≤ (a ^ ((3 : ℝ) / 2) + b ^ ((3 : ℝ) / 2)) / 2 := by
  have hconv := (convexOn_rpow (by norm_num : (1 : ℝ) ≤ 3 / 2)).2
    (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have h1 : (1 / 2 : ℝ) * a + (1 / 2) * b = (a + b) / 2 := by ring
  have h2 : (1 / 2 : ℝ) * a ^ ((3 : ℝ) / 2) + (1 / 2) * b ^ ((3 : ℝ) / 2) =
      (a ^ ((3 : ℝ) / 2) + b ^ ((3 : ℝ) / 2)) / 2 := by ring
  rwa [h1, h2] at hconv

private lemma som_integrable_fun_sum {Ω ι : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma som_integral_fun_sum {Ω ι : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (som_integrable_fun_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_le_add4_of_nonneg {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {F A B C D : Ω → ℝ} (hF_nn : ∀ ω, 0 ≤ F ω)
    (hFG : ∀ ω, F ω ≤ A ω + B ω + C ω + D ω)
    (hA : Integrable A μ) (hB : Integrable B μ) (hC : Integrable C μ) (hD : Integrable D μ) :
    ∫ ω, F ω ∂μ ≤
      (∫ ω, A ω ∂μ) + (∫ ω, B ω ∂μ) + (∫ ω, C ω ∂μ) + ∫ ω, D ω ∂μ := by
  have hAB : Integrable (fun ω ↦ A ω + B ω) μ := hA.add hB
  have hABC : Integrable (fun ω ↦ A ω + B ω + C ω) μ := hAB.add hC
  have hle : ∫ ω, F ω ∂μ ≤ ∫ ω, A ω + B ω + C ω + D ω ∂μ := by
    by_cases hF : Integrable F μ
    · exact integral_mono hF (hABC.add hD) hFG
    · rw [integral_undef hF]; exact integral_nonneg fun ω ↦ (hF_nn ω).trans (hFG ω)
  rwa [integral_add hABC hD, integral_add hAB hC, integral_add hA hB] at hle

end PrivateHelpers

/-! ### 2. SOM Gradient Error Recursion and Unrolling -/

section SOMRecursion

variable {d : ℕ} {Ω : Type*} {α : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
  {gradOracle : ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}

/-- One-step error recursion for Second-Order Momentum (SOM) gradient estimation. -/
theorem som_grad_error_rec (hg : IsSOMGradMomentum α x g H gradOracle) (t : ℕ) (ω : Ω) :
    g (t + 1) ω - gradient f (x (t + 1) ω) =
      (1 - α) •
          ((g t ω - gradient f (x t ω)) + gradTaylorRem f (x t ω) (x (t + 1) ω) +
            (H (t + 1) ω - hessianMatrix f (x (t + 1) ω)).toEuclideanLin
              (x (t + 1) ω - x t ω)) +
        α • (gradOracle (t + 1) (x (t + 1) ω) ω - gradient f (x (t + 1) ω)) := by
  rw [((isSOMGradMomentum_iff α x g H gradOracle).mp hg).2 t ω, gradTaylorRem_def]
  have hlin : (H (t + 1) ω - hessianMatrix f (x (t + 1) ω)).toEuclideanLin (x (t + 1) ω - x t ω) =
      (H (t + 1) ω).toEuclideanLin (x (t + 1) ω - x t ω) -
        (hessianMatrix f (x (t + 1) ω)).toEuclideanLin (x (t + 1) ω - x t ω) := by
    simp only [map_sub, LinearMap.sub_apply]; abel
  have hneg : (hessianMatrix f (x (t + 1) ω)).toEuclideanLin (x t ω - x (t + 1) ω) =
      -((hessianMatrix f (x (t + 1) ω)).toEuclideanLin (x (t + 1) ω - x t ω)) := by
    rw [← map_neg, neg_sub]
  have h1 : (1 - α) • gradient f (x (t + 1) ω) + α • gradient f (x (t + 1) ω) =
      gradient f (x (t + 1) ω) := by rw [← add_smul, sub_add_cancel, one_smul]
  rw [hlin, hneg]
  simp only [smul_add, smul_sub, sub_neg_eq_add]
  nth_rw 1 [← h1]; abel

/-- Unrolled error formula for Second-Order Momentum (SOM) gradient estimation. -/
theorem som_grad_error_unroll (hg : IsSOMGradMomentum α x g H gradOracle) (t : ℕ) (ω : Ω) :
    g t ω - gradient f (x t ω) =
      (1 - α) ^ t • (g 0 ω - gradient f (x 0 ω)) +
        (1 - α) • ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) •
          (gradTaylorRem f (x k ω) (x (k + 1) ω) +
            (H (k + 1) ω - hessianMatrix f (x (k + 1) ω)).toEuclideanLin
              (x (k + 1) ω - x k ω)) +
        α • ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) •
          (gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)) := by
  refine som_unroll_linear_rec (1 - α) α (fun s ↦ g s ω - gradient f (x s ω))
    (fun k ↦ gradTaylorRem f (x k ω) (x (k + 1) ω) +
      (H (k + 1) ω - hessianMatrix f (x (k + 1) ω)).toEuclideanLin (x (k + 1) ω - x k ω))
    (fun k ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω))
    (fun s ↦ ?_) t
  rw [som_grad_error_rec hg s ω, add_assoc, smul_add]

end SOMRecursion

/-! ### 3. SOM Gradient Momentum Bounds -/

section SOMMomentumBounds

variable {d : ℕ} {Ω : Type*} {α : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
  {gradOracle : ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}

private lemma som_grad_error_rpow_pointwise_le {L γ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hγ : 0 < γ) (hf : TauCeti.HasLipschitzHessian L f)
    (hg : IsSOMGradMomentum α x g H gradOracle) (t : ℕ) (ω : Ω) :
    (1 / 2 : ℝ) * ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ≤
      (1 - α) ^ ((3 : ℝ) * (t : ℝ) / 2) * ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2) +
        (1 - α) ^ ((3 : ℝ) / 2) * (L ^ ((3 : ℝ) / 2) + γ ^ ((3 : ℝ) / 2)) /
            (2 * α ^ ((1 : ℝ) / 2)) *
          ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ) +
        (1 - α) ^ ((3 : ℝ) / 2) /
            ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) * α ^ ((1 : ℝ) / 2)) *
          ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) *
            ‖H (k + 1) ω - hessianMatrix f (x (k + 1) ω)‖ ^ (3 : ℕ) +
        α ^ ((3 : ℝ) / 2) *
          ‖∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) •
            (gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω))‖ ^ ((3 : ℝ) / 2) := by
  have hL : 0 ≤ L := hf.nonneg
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  set err0 : ℝ := ‖g 0 ω - gradient f (x 0 ω)‖
  set r : ℕ → ℝ := fun k ↦ ‖x (k + 1) ω - x k ω‖
  set s : ℕ → ℝ := fun k ↦ ‖H (k + 1) ω - hessianMatrix f (x (k + 1) ω)‖
  set S_bias : EuclideanSpace ℝ (Fin d) :=
    ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) •
      (gradTaylorRem f (x k ω) (x (k + 1) ω) +
        (H (k + 1) ω - hessianMatrix f (x (k + 1) ω)).toEuclideanLin (x (k + 1) ω - x k ω))
  set S_noise : EuclideanSpace ℝ (Fin d) :=
    ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) •
      (gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω))
  have hbias_norm : ‖S_bias‖ ≤
      ((L + γ) / 2) * (∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * (r k) ^ (2 : ℕ)) +
        (1 / (2 * γ)) * (∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * (s k) ^ (2 : ℕ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg h1α _)]
    have hrem : ‖gradTaylorRem f (x k ω) (x (k + 1) ω)‖ ≤ L / 2 * (r k) ^ (2 : ℕ) := by
      simpa only [norm_sub_rev, r] using norm_gradTaylorRem_le hf (x k ω) (x (k + 1) ω)
    have hterm : ‖gradTaylorRem f (x k ω) (x (k + 1) ω) +
        (H (k + 1) ω - hessianMatrix f (x (k + 1) ω)).toEuclideanLin (x (k + 1) ω - x k ω)‖ ≤
        ((L + γ) / 2) * (r k) ^ (2 : ℕ) + (1 / (2 * γ)) * (s k) ^ (2 : ℕ) := by
      have hlin := norm_toEuclideanLin_apply_le (H (k + 1) ω - hessianMatrix f (x (k + 1) ω))
        (x (k + 1) ω - x k ω)
      linarith [norm_add_le (gradTaylorRem f (x k ω) (x (k + 1) ω))
        ((H (k + 1) ω - hessianMatrix f (x (k + 1) ω)).toEuclideanLin (x (k + 1) ω - x k ω)),
        mul_le_half_gamma_sq (r := r k) (s := s k) hγ]
    exact (mul_le_mul_of_nonneg_left hterm (pow_nonneg h1α _)).trans_eq (by ring)
  have hnorm_le : ‖g t ω - gradient f (x t ω)‖ ≤
      (1 - α) ^ t * err0 +
        ((1 - α) * ((L + γ) / 2)) *
          (∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * (r k) ^ (2 : ℕ)) +
        ((1 - α) / (2 * γ)) *
          (∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * (s k) ^ (2 : ℕ)) +
        α * ‖S_noise‖ := by
    have htri := norm_add_le ((1 - α) ^ t • (g 0 ω - gradient f (x 0 ω)) + (1 - α) • S_bias)
      (α • S_noise)
    have htri2 := norm_add_le ((1 - α) ^ t • (g 0 ω - gradient f (x 0 ω))) ((1 - α) • S_bias)
    rw [som_grad_error_unroll hg t ω]
    rw [norm_smul, Real.norm_of_nonneg hα0.le] at htri
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg h1α t),
      Real.norm_of_nonneg h1α] at htri2
    linarith [htri, htri2, mul_le_mul_of_nonneg_left hbias_norm h1α,
      show (1 - α) * (((L + γ) / 2) *
          (∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * (r k) ^ (2 : ℕ)) +
        (1 / (2 * γ)) * (∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * (s k) ^ (2 : ℕ))) =
        ((1 - α) * ((L + γ) / 2)) *
          (∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * (r k) ^ (2 : ℕ)) +
        ((1 - α) / (2 * γ)) *
          (∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * (s k) ^ (2 : ℕ)) by ring]
  have hr_sum_nn : 0 ≤ ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * (r k) ^ (2 : ℕ) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg h1α _) (sq_nonneg _)
  have hs_sum_nn : 0 ≤ ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * (s k) ^ (2 : ℕ) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg h1α _) (sq_nonneg _)
  have hcomb := (Real.rpow_le_rpow (norm_nonneg _) hnorm_le (by norm_num : (0 : ℝ) ≤ 3 / 2)).trans
    (add_four_rpow_three_halves_le (mul_nonneg (pow_nonneg h1α t) (norm_nonneg _))
      (mul_nonneg (mul_nonneg h1α (by positivity)) hr_sum_nn)
      (mul_nonneg (div_nonneg h1α (by positivity)) hs_sum_nn)
      (mul_nonneg hα0.le (norm_nonneg S_noise)))
  have hweighted_sq : ∀ u : ℕ → ℝ, (∀ k, 0 ≤ u k) →
      (∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * (u k) ^ (2 : ℕ)) ^ ((3 : ℝ) / 2) ≤
        (1 / α ^ ((1 : ℝ) / 2)) *
          ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * (u k) ^ (3 : ℕ) := fun u hu ↦ by
    have hrefl_out :
        ∑ i ∈ Finset.range t, (1 - α) ^ i * ((u (t - 1 - i)) ^ (2 : ℕ)) ^ ((3 : ℝ) / 2) =
        ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * (u k) ^ (3 : ℕ) := by
      symm; rw [som_sum_range_rev (fun m n ↦ (1 - α) ^ m * (u n) ^ (3 : ℕ)) t]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hu _)]; norm_num
    have hj := rpow_three_halves_weighted_geom_sum_le hα0 hα1 (fun i ↦ sq_nonneg (u (t - 1 - i))) t
    rw [hrefl_out, Real.div_rpow zero_le_one hα0.le, Real.one_rpow] at hj
    rwa [som_sum_range_rev (fun m n ↦ (1 - α) ^ m * (u n) ^ (2 : ℕ)) t]
  have ht1 : ((1 - α) ^ t * err0) ^ ((3 : ℝ) / 2) =
      (1 - α) ^ ((3 : ℝ) * (t : ℝ) / 2) * err0 ^ ((3 : ℝ) / 2) := by
    rw [Real.mul_rpow (pow_nonneg h1α t) (norm_nonneg _), ← Real.rpow_natCast (1 - α) t,
      ← Real.rpow_mul h1α]; congr 2; ring
  have ht2 : (((1 - α) * ((L + γ) / 2)) *
      ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * (r k) ^ (2 : ℕ)) ^ ((3 : ℝ) / 2) ≤
      (1 - α) ^ ((3 : ℝ) / 2) * (L ^ ((3 : ℝ) / 2) + γ ^ ((3 : ℝ) / 2)) /
          (2 * α ^ ((1 : ℝ) / 2)) *
        ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * (r k) ^ (3 : ℕ) := by
    rw [Real.mul_rpow (mul_nonneg h1α (by positivity)) hr_sum_nn, Real.mul_rpow h1α (by positivity)]
    have hsum_r_nn : 0 ≤ ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * (r k) ^ (3 : ℕ) :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg h1α _) (pow_nonneg (norm_nonneg _) 3)
    exact (mul_le_mul
      (mul_le_mul_of_nonneg_left (avg_rpow_three_halves_le hL hγ.le) (Real.rpow_nonneg h1α _))
      (hweighted_sq r (fun _ ↦ norm_nonneg _)) (Real.rpow_nonneg hr_sum_nn _)
      (by positivity)).trans_eq (by ring)
  have ht3 : (((1 - α) / (2 * γ)) *
      ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * (s k) ^ (2 : ℕ)) ^ ((3 : ℝ) / 2) ≤
      (1 - α) ^ ((3 : ℝ) / 2) /
          ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) * α ^ ((1 : ℝ) / 2)) *
        ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * (s k) ^ (3 : ℕ) := by
    rw [Real.mul_rpow (div_nonneg h1α (by positivity)) hs_sum_nn,
      Real.div_rpow h1α (by positivity), Real.mul_rpow zero_le_two hγ.le]
    exact (mul_le_mul_of_nonneg_left (hweighted_sq s (fun _ ↦ norm_nonneg _))
      (by positivity)).trans_eq (by ring)
  rw [ht1, Real.mul_rpow hα0.le (norm_nonneg S_noise)] at hcomb
  linarith [ht2, ht3]

/-- Integrability of `‖g t ω - ∇f(x t ω)‖ ^ (3 / 2)` for SOM gradient momentum iterates. -/
theorem integrable_norm_som_grad_error_rpow {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {L : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hf : TauCeti.HasLipschitzHessian L f) (hg : IsSOMGradMomentum α x g H gradOracle)
    (hx_meas : ∀ s, AEStronglyMeasurable (x s) μ) (hg0_meas : AEStronglyMeasurable (g 0) μ)
    (hH_meas : ∀ s, AEStronglyMeasurable (H s) μ)
    (hn0_int : Integrable (fun ω ↦ ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2)) μ)
    (hr_int : ∀ k, Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ)) μ)
    (hHess_int : ∀ k, Integrable (fun ω ↦ ‖H k ω - hessianMatrix f (x k ω)‖ ^ (3 : ℕ)) μ)
    (hn : IsMartingaleDifference
      (fun k ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)) ℱ μ)
    (hn_L2 : ∀ k, MemLp
      (fun ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)) 2 μ) (t : ℕ) :
    Integrable (fun ω ↦ ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2)) μ := by
  have hgrad_cont : Continuous (gradient f) := hf.differentiable_gradient.continuous
  let nSeq := fun k ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)
  have hmatVec_meas : ∀ (Mseq : Ω → Matrix (Fin d) (Fin d) ℝ)
      (vseq : Ω → EuclideanSpace ℝ (Fin d)),
      AEStronglyMeasurable Mseq μ → AEStronglyMeasurable vseq μ →
      AEStronglyMeasurable (fun ω ↦ (Mseq ω).toEuclideanLin (vseq ω)) μ := by
    intro Mseq vseq hMm hvm
    have htoLp_cont : Continuous (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous
    have hofLp_cont : Continuous (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).continuous
    have hvec_m : AEStronglyMeasurable (fun ω ↦ (Mseq ω) *ᵥ WithLp.ofLp (vseq ω)) μ := by
      have hdecomp : (fun ω ↦ (Mseq ω) *ᵥ WithLp.ofLp (vseq ω)) =
          fun ω ↦ ∑ i : Fin d, ∑ j : Fin d,
            Pi.single i (Mseq ω i j * (WithLp.ofLp (vseq ω)) j) := by
        ext1 ω; ext1 i
        simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
      rw [hdecomp]
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
      have hij : AEStronglyMeasurable (fun ω ↦ Mseq ω i j) μ := by
        have hc : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A i j) := by fun_prop
        exact hc.comp_aestronglyMeasurable hMm
      have hvj : AEStronglyMeasurable (fun ω ↦ (WithLp.ofLp (vseq ω)) j) μ :=
        ((continuous_apply j).comp hofLp_cont).comp_aestronglyMeasurable hvm
      have hsing : Continuous (fun r : ℝ ↦ (Pi.single i r : Fin d → ℝ)) :=
        continuous_pi fun k ↦ by
          by_cases hk : k = i
          · subst hk; simpa only [Pi.single_eq_same] using continuous_id'
          · simpa only [Pi.single_eq_of_ne hk] using continuous_const
      exact hsing.comp_aestronglyMeasurable (hij.mul hvj)
    convert htoLp_cont.comp_aestronglyMeasurable hvec_m using 1
    ext1 ω; rfl
  have hg_meas : ∀ s, AEStronglyMeasurable (g s) μ := by
    intro s; induction s with
    | zero => exact hg0_meas
    | succ k ih =>
      have hHv : AEStronglyMeasurable
          (fun ω ↦ (H (k + 1) ω).toEuclideanLin (x (k + 1) ω - x k ω)) μ :=
        hmatVec_meas (H (k + 1)) (fun ω ↦ x (k + 1) ω - x k ω) (hH_meas (k + 1))
          ((hx_meas (k + 1)).sub (hx_meas k))
      have horacle : AEStronglyMeasurable (fun ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω) μ := by
        have hn_m : AEStronglyMeasurable (nSeq k) μ :=
          ((hn.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).aestronglyMeasurable
        convert hn_m.add (hgrad_cont.comp_aestronglyMeasurable (hx_meas (k + 1))) using 1
        ext1 ω; dsimp [nSeq]; exact (sub_add_cancel _ _).symm
      have hstep : g (k + 1) = fun ω ↦
          (1 - α) • (g k ω + (H (k + 1) ω).toEuclideanLin (x (k + 1) ω - x k ω)) +
            α • gradOracle (k + 1) (x (k + 1) ω) ω := by
        ext1 ω; exact ((isSOMGradMomentum_iff α x g H gradOracle).mp hg).2 k ω
      rw [hstep]; exact ((ih.add hHv).const_smul (1 - α)).add (horacle.const_smul α)
  have hrpow_meas : AEStronglyMeasurable
      (fun ω ↦ ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2)) μ :=
    ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).comp
      continuous_norm).comp_aestronglyMeasurable
      ((hg_meas t).sub (hgrad_cont.comp_aestronglyMeasurable (hx_meas t)))
  have hS_L2 : MemLp (weightedNoiseSum (fun k _ ↦ (1 - α) ^ (t - 1 - k)) nSeq t) 2 μ :=
    memLp_weightedNoiseSum (fun k ↦ (hn_L2 k).const_smul ((1 - α) ^ (t - 1 - k))) t
  have hNoise_int : Integrable (fun ω ↦ ‖∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) •
      nSeq k ω‖ ^ ((3 : ℝ) / 2)) μ := by
    simpa only [weightedNoiseSum_def] using integrable_norm_rpow_three_halves_of_memLp hS_L2
  have hdom : Integrable (fun ω ↦ 2 *
      ((1 - α) ^ ((3 : ℝ) * (t : ℝ) / 2) * ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2) +
        (1 - α) ^ ((3 : ℝ) / 2) * (L ^ ((3 : ℝ) / 2) + (1 : ℝ) ^ ((3 : ℝ) / 2)) /
            (2 * α ^ ((1 : ℝ) / 2)) *
          ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ) +
        (1 - α) ^ ((3 : ℝ) / 2) /
            ((2 : ℝ) ^ ((3 : ℝ) / 2) * (1 : ℝ) ^ ((3 : ℝ) / 2) * α ^ ((1 : ℝ) / 2)) *
          ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) *
            ‖H (k + 1) ω - hessianMatrix f (x (k + 1) ω)‖ ^ (3 : ℕ) +
        α ^ ((3 : ℝ) / 2) * ‖∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) •
          nSeq k ω‖ ^ ((3 : ℝ) / 2))) μ :=
    ((((hn0_int.const_mul _).add ((som_integrable_fun_sum _ fun k _ ↦
      (hr_int k).const_mul _).const_mul _)).add ((som_integrable_fun_sum _ fun k _ ↦
      (hHess_int (k + 1)).const_mul _).const_mul _)).add (hNoise_int.const_mul _)).const_mul 2
  refine hdom.mono' hrpow_meas (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  linarith [som_grad_error_rpow_pointwise_le (γ := 1) hα0 hα1 zero_lt_one hf hg t ω]

/-- Single-step `3 / 2`-moment bound for Second-Order Momentum (SOM) gradient estimation. -/
theorem som_grad_momentum_step_bound {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {L γ σ_g0 σ_g : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : 0 < γ) (hσ : 0 ≤ σ_g)
    (hf : TauCeti.HasLipschitzHessian L f) (hg : IsSOMGradMomentum α x g H gradOracle)
    (hn0_int : Integrable (fun ω ↦ ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2)) μ)
    (hn0_bound : ∫ ω, ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤ σ_g0 ^ ((3 : ℝ) / 2))
    (hr_int : ∀ k, Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ)) μ)
    (hHess_int : ∀ k, Integrable (fun ω ↦ ‖H k ω - hessianMatrix f (x k ω)‖ ^ (3 : ℕ)) μ)
    (hn : IsMartingaleDifference
      (fun k ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)) ℱ μ)
    (hn_L2 : ∀ k, MemLp
      (fun ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)) 2 μ)
    (hn_var : ∀ k, ∫ ω, ‖gradOracle (k + 1) (x (k + 1) ω) ω -
        gradient f (x (k + 1) ω)‖ ^ (2 : ℕ) ∂μ ≤ σ_g ^ (2 : ℕ))
    (t : ℕ) :
    (1 / 2 : ℝ) * ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤
      (1 - α) ^ ((3 : ℝ) * (t : ℝ) / 2) * σ_g0 ^ ((3 : ℝ) / 2) +
        (1 - α) ^ ((3 : ℝ) / 2) * (L ^ ((3 : ℝ) / 2) + γ ^ ((3 : ℝ) / 2)) /
            (2 * α ^ ((1 : ℝ) / 2)) *
          ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) *
            ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ) ∂μ +
        (1 - α) ^ ((3 : ℝ) / 2) /
            ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) * α ^ ((1 : ℝ) / 2)) *
          ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) *
            ∫ ω, ‖H (k + 1) ω - hessianMatrix f (x (k + 1) ω)‖ ^ (3 : ℕ) ∂μ +
        α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  let nSeq := fun k ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)
  have hS_L2 : MemLp (weightedNoiseSum (fun k _ ↦ (1 - α) ^ (t - 1 - k)) nSeq t) 2 μ :=
    memLp_weightedNoiseSum (fun k ↦ (hn_L2 k).const_smul ((1 - α) ^ (t - 1 - k))) t
  have hNoise_int : Integrable (fun ω ↦ ‖∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) •
      nSeq k ω‖ ^ ((3 : ℝ) / 2)) μ := by
    simpa only [weightedNoiseSum_def] using integrable_norm_rpow_three_halves_of_memLp hS_L2
  have hint_le := integral_le_add4_of_nonneg
    (fun _ ↦ mul_nonneg (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _))
    (fun ω ↦ som_grad_error_rpow_pointwise_le hα0 hα1 hγ hf hg t ω)
    (hn0_int.const_mul ((1 - α) ^ ((3 : ℝ) * (t : ℝ) / 2)))
    ((som_integrable_fun_sum _ fun k _ ↦ (hr_int k).const_mul _).const_mul _)
    ((som_integrable_fun_sum _ fun k _ ↦ (hHess_int (k + 1)).const_mul _).const_mul _)
    (hNoise_int.const_mul (α ^ ((3 : ℝ) / 2)))
  rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul,
    som_integral_fun_sum _ fun k _ ↦ (hr_int k).const_mul _,
    som_integral_fun_sum _ fun k _ ↦ (hHess_int (k + 1)).const_mul _] at hint_le
  simp_rw [integral_const_mul] at hint_le
  have hnoise_raw := integral_norm_weighted_martingale_sum_rpow_three_halves_le hn hn_L2 hn_var hσ
    (fun k ↦ (1 - α) ^ (t - 1 - k)) t
  have hw_sq_le : ∑ k ∈ Finset.range t, ((1 - α) ^ (t - 1 - k)) ^ (2 : ℕ) ≤ 1 / α := by
    have hrefl : ∑ k ∈ Finset.range t, ((1 - α) ^ (t - 1 - k)) ^ (2 : ℕ) =
        ∑ i ∈ Finset.range t, (1 - α) ^ (2 * i) := by
      rw [som_sum_range_rev (fun m _ ↦ ((1 - α) ^ m) ^ (2 : ℕ)) t]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm]
    rw [hrefl]; exact geom_sum_one_sub_sq_le_inv hα0 hα1 t
  have hnoise_bound : α ^ ((3 : ℝ) / 2) * ∫ ω, ‖∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) •
      nSeq k ω‖ ^ ((3 : ℝ) / 2) ∂μ ≤ α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) := by
    have hw_rpow : (∑ k ∈ Finset.range t, ((1 - α) ^ (t - 1 - k)) ^ (2 : ℕ)) ^ ((3 : ℝ) / 4) ≤
        (1 / α) ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hw_sq_le (by norm_num)
    have hα_cancel : α ^ ((3 : ℝ) / 2) * (1 / α) ^ ((3 : ℝ) / 4) = α ^ ((3 : ℝ) / 4) := by
      rw [one_div, Real.inv_rpow hα0.le, mul_inv_eq_iff_eq_mul₀ (Real.rpow_pos_of_pos hα0 _).ne',
        ← Real.rpow_add hα0]; norm_num
    calc α ^ ((3 : ℝ) / 2) * ∫ ω, ‖∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) •
          nSeq k ω‖ ^ ((3 : ℝ) / 2) ∂μ
        ≤ α ^ ((3 : ℝ) / 2) * ((1 / α) ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left
            (hnoise_raw.trans (mul_le_mul_of_nonneg_right hw_rpow (Real.rpow_nonneg hσ _)))
            (Real.rpow_nonneg hα0.le _)
      _ = α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) := by rw [← mul_assoc, hα_cancel]
  have h0_bound := mul_le_mul_of_nonneg_left hn0_bound
    (Real.rpow_nonneg h1α ((3 : ℝ) * (t : ℝ) / 2))
  linarith [hint_le, h0_bound, hnoise_bound]

/-- Time-averaged `3 / 2`-moment bound for SOM gradient momentum in terms of the time-averaged
step-norm cube and Hessian estimation error cube (`T ≥ 1`). -/
theorem som_grad_momentum_bound_of_hess_avg {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {L γ σ_g0 σ_g : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : 0 < γ) (hσ0 : 0 ≤ σ_g0) (hσ : 0 ≤ σ_g)
    (hf : TauCeti.HasLipschitzHessian L f) (hg : IsSOMGradMomentum α x g H gradOracle)
    (hn0_int : Integrable (fun ω ↦ ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2)) μ)
    (hn0_bound : ∫ ω, ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤ σ_g0 ^ ((3 : ℝ) / 2))
    (hr_int : ∀ k, Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ)) μ)
    (hHess_int : ∀ k, Integrable (fun ω ↦ ‖H k ω - hessianMatrix f (x k ω)‖ ^ (3 : ℕ)) μ)
    (hn : IsMartingaleDifference
      (fun k ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)) ℱ μ)
    (hn_L2 : ∀ k, MemLp
      (fun ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)) 2 μ)
    (hn_var : ∀ k, ∫ ω, ‖gradOracle (k + 1) (x (k + 1) ω) ω -
        gradient f (x (k + 1) ω)‖ ^ (2 : ℕ) ∂μ ≤ σ_g ^ (2 : ℕ))
    {T : ℕ} (hT : 1 ≤ T) :
    (1 / (2 * (T : ℝ))) *
        ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤
      σ_g0 ^ ((3 : ℝ) / 2) / (α * (T : ℝ)) +
        α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) +
        ((1 - α) ^ ((3 : ℝ) / 2) * (L ^ ((3 : ℝ) / 2) + γ ^ ((3 : ℝ) / 2)) /
            (2 * α ^ ((3 : ℝ) / 2))) *
          ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ) +
        ((1 - α) ^ ((3 : ℝ) / 2) /
            ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) * α ^ ((3 : ℝ) / 2))) *
          ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
            ∫ ω, ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) ∂μ) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hL : 0 ≤ L := hf.nonneg
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hα_mul : α ^ ((1 : ℝ) / 2) * α = α ^ ((3 : ℝ) / 2) := by
    nth_rw 2 [← Real.rpow_one α]; rw [← Real.rpow_add hα0]; norm_num
  have hsplit : (1 / 2 : ℝ) *
      ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ =
      (1 / 2 : ℝ) * (∫ ω, ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2) ∂μ) +
        ∑ t ∈ Finset.Ico 1 T,
          (1 / 2 : ℝ) * ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ := by
    rw [Finset.mul_sum, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hT,
      Nat.Ico_zero_eq_range, Finset.sum_range_one]
  have hIco_le : ∑ t ∈ Finset.Ico 1 T,
        (1 / 2 : ℝ) * ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤
      ((1 - α) / α) * σ_g0 ^ ((3 : ℝ) / 2) +
        ((1 - α) ^ ((3 : ℝ) / 2) * (L ^ ((3 : ℝ) / 2) + γ ^ ((3 : ℝ) / 2)) /
            (2 * α ^ ((3 : ℝ) / 2))) *
          ∑ t ∈ Finset.range T, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ +
        ((1 - α) ^ ((3 : ℝ) / 2) /
            ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) * α ^ ((3 : ℝ) / 2))) *
          ∑ t ∈ Finset.range T, ∫ ω, ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) ∂μ +
        (T : ℝ) * (α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2)) := by
    have hstep_sum := Finset.sum_le_sum fun t (_ : t ∈ Finset.Ico 1 T) ↦
      som_grad_momentum_step_bound hα0 hα1 hγ hσ hf hg hn0_int hn0_bound hr_int hHess_int
        hn hn_L2 hn_var t
    refine hstep_sum.trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_right
      (geom_sum_Ico_one_sub_rpow_three_halves_le hα0 hα1 T)
      (Real.rpow_nonneg hσ0 ((3 : ℝ) / 2))
    have h2_eq : ∑ t ∈ Finset.Ico 1 T, ∑ k ∈ Finset.range t,
        (1 - α) ^ (t - 1 - k) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ) ∂μ =
        ∑ t ∈ Finset.range T, ∑ k ∈ Finset.range t,
          (1 - α) ^ (t - 1 - k) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ) ∂μ := by
      rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hT,
        Nat.Ico_zero_eq_range, Finset.sum_range_one, Finset.sum_range_zero, zero_add]
    have h2 : (1 - α) ^ ((3 : ℝ) / 2) * (L ^ ((3 : ℝ) / 2) + γ ^ ((3 : ℝ) / 2)) /
          (2 * α ^ ((1 : ℝ) / 2)) *
          ∑ t ∈ Finset.Ico 1 T, ∑ k ∈ Finset.range t,
            (1 - α) ^ (t - 1 - k) * ∫ ω, ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ) ∂μ ≤
        ((1 - α) ^ ((3 : ℝ) / 2) * (L ^ ((3 : ℝ) / 2) + γ ^ ((3 : ℝ) / 2)) /
            (2 * α ^ ((3 : ℝ) / 2))) *
          ∑ s ∈ Finset.range T, ∫ ω, ‖x (s + 1) ω - x s ω‖ ^ (3 : ℕ) ∂μ := by
      rw [h2_eq]
      refine (mul_le_mul_of_nonneg_left
        (sum_geom_rev_le hα0 hα1 (fun _ ↦ integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3) T)
        (by positivity)).trans_eq ?_
      rw [← mul_assoc, ← hα_mul]; ring
    let b : ℕ → ℝ := fun k ↦
      if k + 1 < T then ∫ ω, ‖H (k + 1) ω - hessianMatrix f (x (k + 1) ω)‖ ^ (3 : ℕ) ∂μ else 0
    have hb_nn : ∀ k, 0 ≤ b k := fun k ↦ by
      dsimp [b]; split_ifs
      · exact integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3
      · exact le_rfl
    have h3_conv : ∑ t ∈ Finset.Ico 1 T, ∑ k ∈ Finset.range t,
        (1 - α) ^ (t - 1 - k) * ∫ ω, ‖H (k + 1) ω - hessianMatrix f (x (k + 1) ω)‖ ^ (3 : ℕ) ∂μ ≤
        (1 / α) * ∑ s ∈ Finset.range T, ∫ ω, ‖H s ω - hessianMatrix f (x s ω)‖ ^ (3 : ℕ) ∂μ := by
      have heq_b : ∑ t ∈ Finset.Ico 1 T, ∑ k ∈ Finset.range t,
          (1 - α) ^ (t - 1 - k) * ∫ ω, ‖H (k + 1) ω - hessianMatrix f (x (k + 1) ω)‖ ^ (3 : ℕ) ∂μ =
          ∑ t ∈ Finset.range T, ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * b k := by
        rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hT,
          Nat.Ico_zero_eq_range, Finset.sum_range_one, Finset.sum_range_zero, zero_add]
        refine Finset.sum_congr rfl fun t ht ↦ Finset.sum_congr rfl fun k hk ↦ ?_
        have hlt : k + 1 < T := by
          have := (Finset.mem_Ico.mp ht).2; have := Finset.mem_range.mp hk; omega
        simp only [b, ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
      have hb_sum : ∑ k ∈ Finset.range T, b k ≤
          ∑ s ∈ Finset.range T, ∫ ω, ‖H s ω - hessianMatrix f (x s ω)‖ ^ (3 : ℕ) ∂μ := by
        have hT1 : T = (T - 1) + 1 := by omega
        have hb_eq : ∑ k ∈ Finset.range T, b k =
            ∑ s ∈ Finset.Ico 1 T, ∫ ω, ‖H s ω - hessianMatrix f (x s ω)‖ ^ (3 : ℕ) ∂μ := by
          nth_rw 1 [hT1]
          rw [Finset.sum_range_succ, Finset.sum_Ico_eq_sum_range]
          have hlast : b (T - 1) = 0 := by
            dsimp only [b]; split_ifs with h
            · omega
            · rfl
          rw [hlast, add_zero]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hlt : k + 1 < T := by have := Finset.mem_range.mp hk; omega
          simp only [b, ite_eq_left_iff.mpr fun h ↦ (h hlt).elim, Nat.add_comm 1 k]
        rw [hb_eq, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hT,
          Nat.Ico_zero_eq_range, Finset.sum_range_one]
        linarith [integral_nonneg (μ := μ) fun ω ↦
          pow_nonneg (norm_nonneg (H 0 ω - hessianMatrix f (x 0 ω))) 3]
      rw [heq_b]
      exact (sum_geom_rev_le hα0 hα1 hb_nn T).trans
        (mul_le_mul_of_nonneg_left hb_sum (by positivity))
    have h3 : (1 - α) ^ ((3 : ℝ) / 2) /
          ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) * α ^ ((1 : ℝ) / 2)) *
          ∑ t ∈ Finset.Ico 1 T, ∑ k ∈ Finset.range t,
            (1 - α) ^ (t - 1 - k) *
              ∫ ω, ‖H (k + 1) ω - hessianMatrix f (x (k + 1) ω)‖ ^ (3 : ℕ) ∂μ ≤
        ((1 - α) ^ ((3 : ℝ) / 2) /
            ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) * α ^ ((3 : ℝ) / 2))) *
          ∑ s ∈ Finset.range T, ∫ ω, ‖H s ω - hessianMatrix f (x s ω)‖ ^ (3 : ℕ) ∂μ := by
      refine (mul_le_mul_of_nonneg_left h3_conv (by positivity)).trans_eq ?_
      rw [← mul_assoc, ← hα_mul]; ring
    have h4 : ∑ _t ∈ Finset.Ico 1 T, α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) ≤
        (T : ℝ) * (α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2)) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le T 1) (by positivity)
    linarith [h1, h2, h3, h4]
  have hinit_coef : (1 / 2 : ℝ) + (1 - α) / α ≤ 1 / α := by
    rw [le_div_iff₀ hα0]
    have hcancel : (1 - α) / α * α = 1 - α := div_mul_cancel₀ _ hα0.ne'
    linarith [show ((1 / 2 : ℝ) + (1 - α) / α) * α = α / 2 + (1 - α) / α * α by ring]
  have hinit : (1 / (T : ℝ)) * ((1 / 2 : ℝ) * σ_g0 ^ ((3 : ℝ) / 2)) +
      (1 / (T : ℝ)) * (((1 - α) / α) * σ_g0 ^ ((3 : ℝ) / 2)) ≤
      σ_g0 ^ ((3 : ℝ) / 2) / (α * (T : ℝ)) := by
    have hle := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hinit_coef (Real.rpow_nonneg hσ0 ((3 : ℝ) / 2)))
      (show 0 ≤ 1 / (T : ℝ) by positivity)
    linarith [hle,
      show (1 / (T : ℝ)) * (((1 / 2 : ℝ) + (1 - α) / α) * σ_g0 ^ ((3 : ℝ) / 2)) =
        (1 / (T : ℝ)) * ((1 / 2 : ℝ) * σ_g0 ^ ((3 : ℝ) / 2)) +
          (1 / (T : ℝ)) * (((1 - α) / α) * σ_g0 ^ ((3 : ℝ) / 2)) by ring,
      show (1 / (T : ℝ)) * (1 / α * σ_g0 ^ ((3 : ℝ) / 2)) =
        σ_g0 ^ ((3 : ℝ) / 2) / (α * (T : ℝ)) by ring]
  have hcomb1 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hn0_bound (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (show 0 ≤ 1 / (T : ℝ) by positivity)
  have hcomb2 := (mul_le_mul_of_nonneg_left hIco_le (show 0 ≤ 1 / (T : ℝ) by positivity)).trans_eq
    (show (1 / (T : ℝ)) *
        (((1 - α) / α) * σ_g0 ^ ((3 : ℝ) / 2) +
          ((1 - α) ^ ((3 : ℝ) / 2) * (L ^ ((3 : ℝ) / 2) + γ ^ ((3 : ℝ) / 2)) /
              (2 * α ^ ((3 : ℝ) / 2))) *
            ∑ t ∈ Finset.range T, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ +
          ((1 - α) ^ ((3 : ℝ) / 2) /
              ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) * α ^ ((3 : ℝ) / 2))) *
            ∑ t ∈ Finset.range T, ∫ ω, ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) ∂μ +
          (T : ℝ) * (α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2))) =
      (1 / (T : ℝ)) * (((1 - α) / α) * σ_g0 ^ ((3 : ℝ) / 2)) +
        ((1 - α) ^ ((3 : ℝ) / 2) * (L ^ ((3 : ℝ) / 2) + γ ^ ((3 : ℝ) / 2)) /
            (2 * α ^ ((3 : ℝ) / 2))) *
          ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ) +
        ((1 - α) ^ ((3 : ℝ) / 2) /
            ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) * α ^ ((3 : ℝ) / 2))) *
          ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
            ∫ ω, ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) ∂μ) +
        α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) by
      field_simp [hT_pos.ne'])
  have hlhs : (1 / (2 * (T : ℝ))) *
      ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ =
      (1 / (T : ℝ)) * ((1 / 2 : ℝ) *
        ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ) := by ring
  rw [hlhs, hsplit, mul_add]
  linarith [hcomb1, hcomb2, hinit]

/-- Time-averaged `3 / 2`-moment bound for SOM gradient momentum coupled with general-`β`
Heavy-Ball Hessian momentum (`α, β ∈ (0, 1]`, `γ > 0`, `T ≥ 1`). -/
theorem som_grad_momentum_bound {m0 : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {β L γ σ_g0 σ_g σ_h0 σ_h δ_h : ℝ}
    {hessOracle : ℕ → EuclideanSpace ℝ (Fin d) → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hγ : 0 < γ)
    (hσg0 : 0 ≤ σ_g0) (hσg : 0 ≤ σ_g) (hσh0 : 0 ≤ σ_h0) (hσh : 0 ≤ σ_h) (hδh : 0 ≤ δ_h)
    (hf : TauCeti.HasLipschitzHessian L f)
    (hg : IsSOMGradMomentum α x g H gradOracle)
    (hH : IsHBHessMomentum β x H hessOracle)
    (hn0_int : Integrable (fun ω ↦ ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2)) μ)
    (hn0_bound : ∫ ω, ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤ σ_g0 ^ ((3 : ℝ) / 2))
    (hN0_cube : ∫ ω, ‖H 0 ω - hessianMatrix f (x 0 ω)‖ ^ (3 : ℕ) ∂μ ≤ σ_h0 ^ (3 : ℕ))
    (hr_int : ∀ k, Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ)) μ)
    (hHess_int : ∀ k, Integrable (fun ω ↦ ‖H k ω - hessianMatrix f (x k ω)‖ ^ (3 : ℕ)) μ)
    (hn : IsMartingaleDifference
      (fun k ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)) ℱ μ)
    (hn_L2 : ∀ k, MemLp
      (fun ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)) 2 μ)
    (hn_var : ∀ k, ∫ ω, ‖gradOracle (k + 1) (x (k + 1) ω) ω -
        gradient f (x (k + 1) ω)‖ ^ (2 : ℕ) ∂μ ≤ σ_g ^ (2 : ℕ))
    (hN_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω)))
    (hN_symm : ∀ k, ∀ᵐ ω ∂μ,
      (hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω)).IsSymm)
    (hN_mean : ∀ k,
      μ[fun ω ↦ hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω) | ℱ k] =ᵐ[μ] 0)
    (hN_var : ∀ k, ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ (hessOracle (k + 1) (x (k + 1) ω') ω' -
        hessianMatrix f (x (k + 1) ω')) ^ (2 : ℕ) | ℱ k] ω ≤
        σ_h ^ (2 : ℕ) • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hN_bdd : ∀ k, ∀ᵐ ω ∂μ,
      ‖hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix f (x (k + 1) ω)‖ ≤ δ_h)
    {T : ℕ} (hT : 1 ≤ T) :
    (1 / (2 * (T : ℝ))) *
        ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤
      σ_g0 ^ ((3 : ℝ) / 2) / (α * (T : ℝ)) +
        10 * (1 - α) ^ ((3 : ℝ) / 2) * σ_h0 ^ (3 : ℕ) /
            ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) * α ^ ((3 : ℝ) / 2) * β * (T : ℝ)) +
        α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) +
        (1 - α) ^ ((3 : ℝ) / 2) * β ^ ((3 : ℝ) / 2) /
            ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) * α ^ ((3 : ℝ) / 2)) *
          hessEffCubeVar d σ_h δ_h β +
        (1 - α) ^ ((3 : ℝ) / 2) *
            ((L ^ ((3 : ℝ) / 2) + γ ^ ((3 : ℝ) / 2)) / (2 * α ^ ((3 : ℝ) / 2)) +
              9 * (1 - β) * L ^ (3 : ℕ) /
                ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) * α ^ ((3 : ℝ) / 2) * β ^ (3 : ℕ))) *
          ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ) := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hsom := som_grad_momentum_bound_of_hess_avg hα0 hα1 hγ hσg0 hσg hf hg hn0_int hn0_bound
    hr_int hHess_int hn hn_L2 hn_var hT
  have hhess := hb_hess_momentum_bound hβ0 hβ1 hσh0 hσh hδh hf hH (hHess_int 0) hN0_cube hr_int
    hN_meas hN_symm hN_mean hN_var hN_bdd hT
  have hcH_nn : 0 ≤ (1 - α) ^ ((3 : ℝ) / 2) /
      ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) * α ^ ((3 : ℝ) / 2)) := by positivity
  have hplug := mul_le_mul_of_nonneg_left hhess hcH_nn
  exact (hsom.trans (add_le_add_right hplug _)).trans_eq (by ring)

/-- Time-averaged `3 / 2`-moment bound for SOM gradient momentum with fresh Hessian oracles
(`β = 1`, `α ∈ (0, 1]`, `γ > 0`, `T ≥ 1`). -/
theorem som_grad_momentum_bound_beta_one {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {L γ σ_g0 σ_g σ_h : ℝ}
    {hessOracle : ℕ → EuclideanSpace ℝ (Fin d) → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : 0 < γ) (hσg0 : 0 ≤ σ_g0) (hσg : 0 ≤ σ_g)
    (hf : TauCeti.HasLipschitzHessian L f)
    (hg : IsSOMGradMomentum α x g H gradOracle)
    (hH : IsHBHessMomentum 1 x H hessOracle)
    (hn0_int : Integrable (fun ω ↦ ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2)) μ)
    (hn0_bound : ∫ ω, ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤ σ_g0 ^ ((3 : ℝ) / 2))
    (hr_int : ∀ k, Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ)) μ)
    (hHess_int : ∀ k, Integrable (fun ω ↦ ‖H k ω - hessianMatrix f (x k ω)‖ ^ (3 : ℕ)) μ)
    (hn : IsMartingaleDifference
      (fun k ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)) ℱ μ)
    (hn_L2 : ∀ k, MemLp
      (fun ω ↦ gradOracle (k + 1) (x (k + 1) ω) ω - gradient f (x (k + 1) ω)) 2 μ)
    (hn_var : ∀ k, ∫ ω, ‖gradOracle (k + 1) (x (k + 1) ω) ω -
        gradient f (x (k + 1) ω)‖ ^ (2 : ℕ) ∂μ ≤ σ_g ^ (2 : ℕ))
    (hN_cube : ∀ t, ∫ ω, ‖hessOracle t (x t ω) ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) ∂μ ≤
      σ_h ^ (3 : ℕ))
    {T : ℕ} (hT : 1 ≤ T) :
    (1 / (2 * (T : ℝ))) *
        ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤
      σ_g0 ^ ((3 : ℝ) / 2) / (α * (T : ℝ)) +
        α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) +
        ((1 - α) ^ ((3 : ℝ) / 2) * (L ^ ((3 : ℝ) / 2) + γ ^ ((3 : ℝ) / 2)) /
            (2 * α ^ ((3 : ℝ) / 2))) *
          ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ) +
        (1 - α) ^ ((3 : ℝ) / 2) * σ_h ^ (3 : ℕ) /
          ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) * α ^ ((3 : ℝ) / 2)) := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hsom := som_grad_momentum_bound_of_hess_avg hα0 hα1 hγ hσg0 hσg hf hg hn0_int hn0_bound
    hr_int hHess_int hn hn_L2 hn_var hT
  have hhess := hb_hess_momentum_bound_beta_one hH hN_cube hT
  have hcH_nn : 0 ≤ (1 - α) ^ ((3 : ℝ) / 2) /
      ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) * α ^ ((3 : ℝ) / 2)) := by positivity
  have hplug := mul_le_mul_of_nonneg_left hhess hcH_nn
  exact (hsom.trans (add_le_add_right hplug _)).trans_eq (by ring)

end SOMMomentumBounds

/-! ### 4. SOM Hyperparameter Schedules and Nonconvex Convergence (`β = 1`) -/

section SOMConvergence

section ScheduleDefs
variable (L M γ F0 σ_g σ_h : ℝ) (T : ℕ)

/-- Auxiliary trade-off parameter `γ` balancing gradient and Hessian variance in SOM (`β = 1`). -/
def somGamma : ℝ :=
  min (M / 3175) (M ^ ((3 : ℝ) / 5) * σ_h ^ ((4 : ℝ) / 5) / σ_g ^ ((2 : ℝ) / 5))
theorem somGamma_def :
    somGamma M σ_g σ_h =
      min (M / 3175) (M ^ ((3 : ℝ) / 5) * σ_h ^ ((4 : ℝ) / 5) / σ_g ^ ((2 : ℝ) / 5)) := by rfl

/-- Gradient momentum parameter `α = 3175 * max (L / M) (γ / M)` for SOM (`β = 1`). -/
def somAlpha : ℝ := 3175 * max (L / M) (γ / M)
theorem somAlpha_def : somAlpha L M γ = 3175 * max (L / M) (γ / M) := by rfl

/-- Regularization parameter `M` optimizing the nonconvex SOM (`β = 1`) convergence bound. -/
def somOptM : ℝ :=
  max (3175 * L)
    (max (σ_g ^ ((3 : ℝ) / 2) * σ_h ^ ((3 : ℝ) / 4) * (T : ℝ) ^ ((5 : ℝ) / 4) /
        F0 ^ ((5 : ℝ) / 4))
      (max (L ^ ((3 : ℝ) / 5) * σ_g ^ ((6 : ℝ) / 5) * (T : ℝ) ^ ((4 : ℝ) / 5) /
          F0 ^ ((4 : ℝ) / 5))
        (σ_h ^ ((3 : ℝ) / 2) * (T : ℝ) ^ ((1 : ℝ) / 2) / F0 ^ ((1 : ℝ) / 2))))
theorem somOptM_def :
    somOptM L F0 σ_g σ_h T =
      max (3175 * L)
        (max (σ_g ^ ((3 : ℝ) / 2) * σ_h ^ ((3 : ℝ) / 4) * (T : ℝ) ^ ((5 : ℝ) / 4) /
            F0 ^ ((5 : ℝ) / 4))
          (max (L ^ ((3 : ℝ) / 5) * σ_g ^ ((6 : ℝ) / 5) * (T : ℝ) ^ ((4 : ℝ) / 5) /
              F0 ^ ((4 : ℝ) / 5))
            (σ_h ^ ((3 : ℝ) / 2) * (T : ℝ) ^ ((1 : ℝ) / 2) / F0 ^ ((1 : ℝ) / 2)))) := by rfl
end ScheduleDefs

/-- `somGamma` is strictly positive for strictly positive `M`, `σ_g`, `σ_h`. -/
theorem somGamma_pos {M σ_g σ_h : ℝ} (hM : 0 < M) (hσg : 0 < σ_g) (hσh : 0 < σ_h) :
    0 < somGamma M σ_g σ_h := by
  rw [somGamma_def, lt_min_iff]; exact ⟨by positivity, by positivity⟩

/-- `somGamma` satisfies the upper cap `somGamma M σ_g σ_h ≤ M / 3175`. -/
theorem somGamma_le_div (M σ_g σ_h : ℝ) : somGamma M σ_g σ_h ≤ M / 3175 := min_le_left _ _

/-- `somGamma` satisfies the variance-balance upper bound
`somGamma M σ_g σ_h ≤ M ^ (3 / 5) * σ_h ^ (4 / 5) / σ_g ^ (2 / 5)`. -/
theorem somGamma_le_balance (M σ_g σ_h : ℝ) :
    somGamma M σ_g σ_h ≤ M ^ ((3 : ℝ) / 5) * σ_h ^ ((4 : ℝ) / 5) / σ_g ^ ((2 : ℝ) / 5) :=
  min_le_right _ _

/-- `somAlpha` is strictly positive whenever `0 < L` and `0 < M`. -/
theorem somAlpha_pos {L M γ : ℝ} (hL : 0 < L) (hM : 0 < M) : 0 < somAlpha L M γ := by
  rw [somAlpha_def]
  exact mul_pos (by norm_num) (lt_of_lt_of_le (div_pos hL hM) (le_max_left _ _))

/-- `somAlpha ≤ 1` whenever `0 < M`, `3175 * L ≤ M`, and `γ ≤ M / 3175`. -/
theorem somAlpha_le_one {L M γ : ℝ} (hM : 0 < M) (hML : 3175 * L ≤ M) (hγM : γ ≤ M / 3175) :
    somAlpha L M γ ≤ 1 := by
  rw [somAlpha_def, show (1 : ℝ) = 3175 * (1 / 3175) by norm_num]
  refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (by norm_num)
  · rw [div_le_div_iff₀ hM (by norm_num)]; linarith
  · rw [div_le_div_iff₀ hM (by norm_num)]; linarith

/-- The parameter choice `α = somAlpha L M γ` cancels the SOM iterate-bias term against
`M ^ (3 / 2) / 72`. -/
theorem som_iterate_bias_le {L M γ : ℝ} (hL : 0 < L) (hML : 3175 * L ≤ M)
    (hγ : 0 < γ) (hγM : γ ≤ M / 3175) :
    4 * (1 - somAlpha L M γ) ^ ((3 : ℝ) / 2) * (L ^ ((3 : ℝ) / 2) + γ ^ ((3 : ℝ) / 2)) /
        (somAlpha L M γ) ^ ((3 : ℝ) / 2) ≤
      M ^ ((3 : ℝ) / 2) / 72 := by
  have hM : 0 < M := by linarith
  have hα0 : 0 < somAlpha L M γ := somAlpha_pos hL hM
  have hα1 : somAlpha L M γ ≤ 1 := somAlpha_le_one hM hML hγM
  have h1α_le : (1 - somAlpha L M γ) ^ ((3 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one (sub_nonneg.mpr hα1) (by linarith) (by norm_num)
  have hL_div : L / somAlpha L M γ ≤ M / 3175 := by
    rw [div_le_iff₀ hα0, somAlpha_def]
    have h1 : 3175 * (L / M) ≤ 3175 * max (L / M) (γ / M) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ M / 3175 by positivity)
    have h3 : (M / 3175) * (3175 * (L / M)) = L := by field_simp [hM.ne']
    linarith
  have hγ_div : γ / somAlpha L M γ ≤ M / 3175 := by
    rw [div_le_iff₀ hα0, somAlpha_def]
    have h1 : 3175 * (γ / M) ≤ 3175 * max (L / M) (γ / M) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ M / 3175 by positivity)
    have h3 : (M / 3175) * (3175 * (γ / M)) = γ := by field_simp [hM.ne']
    linarith
  have hLr : L ^ ((3 : ℝ) / 2) / (somAlpha L M γ) ^ ((3 : ℝ) / 2) ≤
      M ^ ((3 : ℝ) / 2) / (3175 : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [← Real.div_rpow hL.le hα0.le, ← Real.div_rpow hM.le (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) hL_div (by norm_num)
  have hγr : γ ^ ((3 : ℝ) / 2) / (somAlpha L M γ) ^ ((3 : ℝ) / 2) ≤
      M ^ ((3 : ℝ) / 2) / (3175 : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [← Real.div_rpow hγ.le hα0.le, ← Real.div_rpow hM.le (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) hγ_div (by norm_num)
  have h3175 : (576 : ℝ) ≤ (3175 : ℝ) ^ ((3 : ℝ) / 2) := by
    have hge : (3175 : ℝ) ≤ (3175 : ℝ) ^ ((3 : ℝ) / 2) := by
      nth_rw 1 [← Real.rpow_one (3175 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    linarith
  have hcoef : 8 / (3175 : ℝ) ^ ((3 : ℝ) / 2) ≤ 1 / 72 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  calc 4 * (1 - somAlpha L M γ) ^ ((3 : ℝ) / 2) * (L ^ ((3 : ℝ) / 2) + γ ^ ((3 : ℝ) / 2)) /
        (somAlpha L M γ) ^ ((3 : ℝ) / 2)
      ≤ 4 * 1 * (L ^ ((3 : ℝ) / 2) + γ ^ ((3 : ℝ) / 2)) /
          (somAlpha L M γ) ^ ((3 : ℝ) / 2) := by
        gcongr
    _ = 4 * (L ^ ((3 : ℝ) / 2) / (somAlpha L M γ) ^ ((3 : ℝ) / 2) +
          γ ^ ((3 : ℝ) / 2) / (somAlpha L M γ) ^ ((3 : ℝ) / 2)) := by ring
    _ ≤ 4 * (M ^ ((3 : ℝ) / 2) / (3175 : ℝ) ^ ((3 : ℝ) / 2) +
          M ^ ((3 : ℝ) / 2) / (3175 : ℝ) ^ ((3 : ℝ) / 2)) := by linarith
    _ = (8 / (3175 : ℝ) ^ ((3 : ℝ) / 2)) * M ^ ((3 : ℝ) / 2) := by ring
    _ ≤ (1 / 72) * M ^ ((3 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hM.le _)
    _ = M ^ ((3 : ℝ) / 2) / 72 := by ring

/-- `somOptM` satisfies the lower threshold `3175 * L ≤ somOptM L F0 σ_g σ_h T`. -/
theorem somOptM_ge_3175_mul_L (L F0 σ_g σ_h : ℝ) (T : ℕ) :
    3175 * L ≤ somOptM L F0 σ_g σ_h T := le_max_left _ _

/-- `somOptM` is strictly positive whenever `0 < L`. -/
theorem somOptM_pos {L : ℝ} (hL : 0 < L) (F0 σ_g σ_h : ℝ) (T : ℕ) :
    0 < somOptM L F0 σ_g σ_h T :=
  lt_of_lt_of_le (by positivity) (somOptM_ge_3175_mul_L L F0 σ_g σ_h T)

private lemma rpow_balance_sqrt {a b c d p q r s t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hp : p * (1 / 2) = q) (hr : r * (1 / 2) = s)
    (ht : t * (1 / 2) + (1 - t / 2) = 1) :
    Real.sqrt (a ^ p * b ^ r * c ^ t / d ^ t) * d / c =
      a ^ q * b ^ s * d ^ (1 - t / 2) / c ^ (1 - t / 2) := by
  rw [Real.sqrt_eq_rpow, Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le, ← Real.rpow_mul hc.le, ← Real.rpow_mul hd.le,
    hp, hr]
  have hd_eq : d ^ (t * (1 / 2)) * d ^ (1 - t / 2) = d := by
    rw [← Real.rpow_add hd, ht, Real.rpow_one]
  have hc_eq : c ^ (t * (1 / 2)) * c ^ (1 - t / 2) = c := by
    rw [← Real.rpow_add hc, ht, Real.rpow_one]
  nth_rw 2 [← hd_eq]; nth_rw 2 [← hc_eq]
  have h1 : d ^ (t * (1 / 2)) ≠ 0 := by positivity
  have h2 : c ^ (t * (1 / 2)) ≠ 0 := by positivity
  have h3 : c ^ (1 - t / 2) ≠ 0 := by positivity
  field_simp [h1, h2, h3]

private lemma rpow_balance_div {M a b c d p q r s t e a' b' e' : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hM : a ^ p * b ^ r * c ^ t / d ^ t ≤ M)
    (h1 : p * e + a' = q) (h2 : r * e + b' = s) (h3 : t * e = e') :
    a ^ q * b ^ s / M ^ e ≤ a ^ a' * b ^ b' * d ^ e' / c ^ e' := by
  have hM0 : 0 < a ^ p * b ^ r * c ^ t / d ^ t := by positivity
  refine (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hM0 e)
    (Real.rpow_le_rpow hM0.le hM he.le)).trans_eq ?_
  rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le,
    ← Real.rpow_mul hc.le, ← Real.rpow_mul hd.le, h3]
  have ha_eq : a ^ (p * e) * a ^ a' = a ^ q := by rw [← Real.rpow_add ha, h1]
  have hb_eq : b ^ (r * e) * b ^ b' = b ^ s := by rw [← Real.rpow_add hb, h2]
  rw [← ha_eq, ← hb_eq]
  have hne1 : a ^ (p * e) ≠ 0 := by positivity
  have hne2 : b ^ (r * e) ≠ 0 := by positivity
  have hne3 : c ^ e' ≠ 0 := by positivity
  have hne4 : d ^ e' ≠ 0 := by positivity
  field_simp [hne1, hne2, hne3, hne4]

section ConvergenceTheorems

variable {d : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m0} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
  {gradOracle : ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
  {hessOracle : ℕ → EuclideanSpace ℝ (Fin d) → Ω → Matrix (Fin d) (Fin d) ℝ}

private lemma avg_one_step_cubic_newton_progress {L M fStar F0 : ℝ}
    (hM : 0 < M) (hLM : L ≤ M) (hf : TauCeti.HasLipschitzHessian L f)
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
  have hstep_int : ∀ t,
      (1 / (1008 * Real.sqrt M)) * ∫ ω, accuracyMeasure f M (x (t + 1) ω) ∂μ +
        (M / 72) * ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ ≤
        (∫ ω, f (x t ω) ∂μ - ∫ ω, f (x (t + 1) ω) ∂μ) +
          (4 / Real.sqrt M) * ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ +
          (73 / M ^ (2 : ℕ)) * ∫ ω, ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) ∂μ := fun t ↦ by
    have hpt : ∀ ω, (1 / (1008 * Real.sqrt M)) * accuracyMeasure f M (x (t + 1) ω) +
          (M / 72) * ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ≤
        (f (x t ω) - f (x (t + 1) ω)) +
          (4 / Real.sqrt M) * ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) +
          (73 / M ^ (2 : ℕ)) * ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) := fun ω ↦ by
      have h1 := one_step_cubic_newton_progress hM hLM hf (hH_symm t ω) (hstep t ω)
      rw [norm_sub_rev (x t ω), norm_sub_rev (gradient f (x t ω)),
        norm_sub_rev (hessianMatrix f (x t ω))] at h1
      linarith [show (M / 72) * ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) =
          M * ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) / 72 by ring,
        show (4 / Real.sqrt M) * ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) =
          4 * ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) / Real.sqrt M by ring,
        show (73 / M ^ (2 : ℕ)) * ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) =
          73 * ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) / M ^ (2 : ℕ) by ring]
    have hR1 : Integrable (fun ω ↦ f (x t ω) - f (x (t + 1) ω)) μ := (hf_int t).sub (hf_int (t + 1))
    have hR12 : Integrable (fun ω ↦ (f (x t ω) - f (x (t + 1) ω)) +
        (4 / Real.sqrt M) * ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2)) μ :=
      hR1.add ((hε_int t).const_mul _)
    have hmono := integral_mono (f := fun ω ↦ (1 / (1008 * Real.sqrt M)) *
        accuracyMeasure f M (x (t + 1) ω) + (M / 72) * ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ))
      (g := fun ω ↦ (f (x t ω) - f (x (t + 1) ω)) +
        (4 / Real.sqrt M) * ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) +
        (73 / M ^ (2 : ℕ)) * ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ))
      (((hμ_int t).const_mul _).add ((hr_int t).const_mul _))
      (hR12.add ((hHess_int t).const_mul _)) hpt
    rw [integral_add ((hμ_int t).const_mul _) ((hr_int t).const_mul _),
      integral_add hR12 ((hHess_int t).const_mul _), integral_add hR1 ((hε_int t).const_mul _),
      integral_sub (hf_int t) (hf_int (t + 1)), integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul] at hmono
    exact hmono
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hstep_int t
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have htelesc : ∑ t ∈ Finset.range T, (∫ ω, f (x t ω) ∂μ - ∫ ω, f (x (t + 1) ω) ∂μ) =
      ∫ ω, f (x 0 ω) ∂μ - ∫ ω, f (x T ω) ∂μ := by
    have hgo : ∀ N, ∑ t ∈ Finset.range N, (∫ ω, f (x t ω) ∂μ - ∫ ω, f (x (t + 1) ω) ∂μ) =
        ∫ ω, f (x 0 ω) ∂μ - ∫ ω, f (x N ω) ∂μ := fun N ↦ by
      induction N with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    exact hgo T
  have hfT : fStar ≤ ∫ ω, f (x T ω) ∂μ := by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const fStar) (hf_int T) fun ω ↦ hf_lb (x T ω)
  have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ Real.sqrt M / (T : ℝ) by positivity)
  have hM32_ne : M ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hM _).ne'
  have halgL : Real.sqrt M / (T : ℝ) *
      ((1 / (1008 * Real.sqrt M)) *
          ∑ t ∈ Finset.range T, ∫ ω, accuracyMeasure f M (x (t + 1) ω) ∂μ +
        (M / 72) * ∑ t ∈ Finset.range T, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ) =
      (1 / 1008 : ℝ) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, accuracyMeasure f M (x (t + 1) ω) ∂μ) +
      (M ^ ((3 : ℝ) / 2) / 72) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ) := by
    rw [← hM32_eq]; field_simp [hsqrtM.ne', hT_pos.ne']
  have halgR : Real.sqrt M / (T : ℝ) *
      ((∫ ω, f (x 0 ω) ∂μ - ∫ ω, f (x T ω) ∂μ) +
        (4 / Real.sqrt M) * ∑ t ∈ Finset.range T,
          ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ +
        (73 / M ^ (2 : ℕ)) * ∑ t ∈ Finset.range T,
          ∫ ω, ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) ∂μ) =
      Real.sqrt M * (∫ ω, f (x 0 ω) ∂μ - ∫ ω, f (x T ω) ∂μ) / (T : ℝ) +
        4 * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ) +
        (73 / M ^ ((3 : ℝ) / 2)) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          ∫ ω, ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) ∂μ) := by
    rw [← hM2_eq]; field_simp [hsqrtM.ne', hM32_ne, hT_pos.ne']
  rw [htelesc, halgL, halgR] at hmul
  have hF0_le : Real.sqrt M * (∫ ω, f (x 0 ω) ∂μ - ∫ ω, f (x T ω) ∂μ) / (T : ℝ) ≤
      Real.sqrt M * F0 / (T : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hsqrtM.le) hT_pos.le
  linarith

private lemma rpow_3175_three_quarters_le : (3175 : ℝ) ^ ((3 : ℝ) / 4) ≤ 512 := by
  have h1 : (3175 : ℝ) ^ ((3 : ℝ) / 4) ≤ (4096 : ℝ) ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  have h2 : (4096 : ℝ) ^ ((3 : ℝ) / 4) = 512 := by
    rw [show (4096 : ℝ) = (8 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast (8 : ℝ) 4,
      ← Real.rpow_mul (by norm_num)]; norm_num
  linarith

private lemma rpow_3175_three_halves_le : (3175 : ℝ) ^ ((3 : ℝ) / 2) ≤ 185193 := by
  have h1 : (3175 : ℝ) ^ ((3 : ℝ) / 2) ≤ (3249 : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  have h2 : (3249 : ℝ) ^ ((3 : ℝ) / 2) = 185193 := by
    rw [show (3249 : ℝ) = (57 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (57 : ℝ) 2,
      ← Real.rpow_mul (by norm_num)]; norm_num
  linarith

/-- Nonconvex second-order convergence rate of Stochastic Cubic Newton with SOM gradient momentum
and fresh Hessian oracles (`β = 1`) for any fixed regularization `M ≥ 3175 * L`. -/
theorem som_nonconvex_rate_fixed_M {L M fStar F0 σ_g0 σ_g σ_h : ℝ}
    (hL : 0 < L) (hML : 3175 * L ≤ M) (hσg0 : 0 ≤ σ_g0) (hσg : 0 < σ_g) (hσh : 0 < σ_h)
    (hf : TauCeti.HasLipschitzHessian L f)
    (hf_lb : ∀ y, fStar ≤ f y) (hF0 : ∫ ω, f (x 0 ω) ∂μ - fStar ≤ F0)
    (hH_symm : ∀ t ω, (H t ω).IsSymm)
    (hstep : ∀ t ω, IsCubicStep M (g t ω) (H t ω) (x t ω) (x (t + 1) ω))
    (hg : IsSOMGradMomentum (somAlpha L M (somGamma M σ_g σ_h)) x g H gradOracle)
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
      Real.sqrt M * F0 / (T : ℝ) +
        (8 * M / (3175 * L * (T : ℝ))) * σ_g0 ^ ((3 : ℝ) / 2) +
        4096 * (L ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) / M ^ ((3 : ℝ) / 4)) +
        4097 * (σ_g ^ ((6 : ℝ) / 5) * σ_h ^ ((3 : ℝ) / 5) / M ^ ((3 : ℝ) / 10)) +
        741000 * (σ_h ^ (3 : ℕ) / M ^ ((3 : ℝ) / 2)) := by
  have hM : 0 < M := by linarith
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  set γ : ℝ := somGamma M σ_g σ_h
  set α : ℝ := somAlpha L M γ
  have hγ : 0 < γ := somGamma_pos hM hσg hσh
  have hγM : γ ≤ M / 3175 := somGamma_le_div M σ_g σ_h
  have hα0 : 0 < α := somAlpha_pos hL hM
  have hα1 : α ≤ 1 := somAlpha_le_one hM hML hγM
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hprog := avg_one_step_cubic_newton_progress hM (by linarith) hf hf_lb hF0 hH_symm hstep
    hf_int hμ_int hr_int hε_int hHess_int hT
  have hsom := som_grad_momentum_bound_beta_one hα0 hα1 hγ hσg0 hσg.le hf hg hH (hε_int 0)
    hn0_bound hr_int hHess_int hn hn_L2 hn_var hN_cube hT
  have hhess_mul := mul_le_mul_of_nonneg_left (hb_hess_momentum_bound_beta_one hH hN_cube hT)
    (show 0 ≤ 73 / M ^ ((3 : ℝ) / 2) by positivity)
  have hr_avg_nn : 0 ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
      integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3)
  have h8som : 4 * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ) ≤
      8 * (σ_g0 ^ ((3 : ℝ) / 2) / (α * (T : ℝ))) +
        8 * (α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2)) +
        (M ^ ((3 : ℝ) / 2) / 72) *
          ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ) +
        8 * ((1 - α) ^ ((3 : ℝ) / 2) * σ_h ^ (3 : ℕ) /
          ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) * α ^ ((3 : ℝ) / 2))) := by
    have hmul := mul_le_mul_of_nonneg_left hsom (by norm_num : (0 : ℝ) ≤ 8)
    have hbias_mul := mul_le_mul_of_nonneg_right (som_iterate_bias_le hL hML hγ hγM) hr_avg_nn
    linarith [hmul, hbias_mul,
      show 8 * ((1 / (2 * (T : ℝ))) * ∑ t ∈ Finset.range T,
          ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ) =
        4 * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ) by ring,
      show 8 * (((1 - α) ^ ((3 : ℝ) / 2) * (L ^ ((3 : ℝ) / 2) + γ ^ ((3 : ℝ) / 2)) /
          (2 * α ^ ((3 : ℝ) / 2))) *
            ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ)) =
        (4 * (1 - α) ^ ((3 : ℝ) / 2) * (L ^ ((3 : ℝ) / 2) + γ ^ ((3 : ℝ) / 2)) /
          α ^ ((3 : ℝ) / 2)) *
            ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ) by ring]
  have hinit_le : 8 * (σ_g0 ^ ((3 : ℝ) / 2) / (α * (T : ℝ))) ≤
      (8 * M / (3175 * L * (T : ℝ))) * σ_g0 ^ ((3 : ℝ) / 2) := by
    have hα_ge_L : 3175 * (L / M) ≤ α :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
    have hinv : 1 / α ≤ M / (3175 * L) := by
      rw [div_le_div_iff₀ hα0 (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hα_ge_L hM.le,
        show M * (3175 * (L / M)) = 3175 * L by field_simp [hM.ne']]
    have hmul := mul_le_mul_of_nonneg_right hinv
      (show 0 ≤ 8 * σ_g0 ^ ((3 : ℝ) / 2) / (T : ℝ) by positivity)
    linarith [show (1 / α) * (8 * σ_g0 ^ ((3 : ℝ) / 2) / (T : ℝ)) =
        8 * (σ_g0 ^ ((3 : ℝ) / 2) / (α * (T : ℝ))) by ring,
      show (M / (3175 * L)) * (8 * σ_g0 ^ ((3 : ℝ) / 2) / (T : ℝ)) =
        (8 * M / (3175 * L * (T : ℝ))) * σ_g0 ^ ((3 : ℝ) / 2) by ring]
  set γ₂ : ℝ := M ^ ((3 : ℝ) / 5) * σ_h ^ ((4 : ℝ) / 5) / σ_g ^ ((2 : ℝ) / 5)
  have hγ₂_pos : 0 < γ₂ := by positivity
  have hγ₂_cross : (γ₂ / M) ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) =
      σ_g ^ ((6 : ℝ) / 5) * σ_h ^ ((3 : ℝ) / 5) / M ^ ((3 : ℝ) / 10) := by
    have hdiv : γ₂ / M = M ^ (-(2 : ℝ) / 5) * σ_h ^ ((4 : ℝ) / 5) * σ_g ^ (-(2 : ℝ) / 5) := by
      have h1 : M ^ ((3 : ℝ) / 5) * M⁻¹ = M ^ (-(2 : ℝ) / 5) := by
        rw [← Real.rpow_neg_one M, ← Real.rpow_add hM]; norm_num
      have h2 : (σ_g ^ ((2 : ℝ) / 5))⁻¹ = σ_g ^ (-(2 : ℝ) / 5) := by
        rw [← Real.rpow_neg hσg.le]; norm_num
      calc γ₂ / M = (M ^ ((3 : ℝ) / 5) * M⁻¹) * σ_h ^ ((4 : ℝ) / 5) *
              (σ_g ^ ((2 : ℝ) / 5))⁻¹ := by simp only [γ₂]; ring
        _ = M ^ (-(2 : ℝ) / 5) * σ_h ^ ((4 : ℝ) / 5) * σ_g ^ (-(2 : ℝ) / 5) := by rw [h1, h2]
    rw [hdiv, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hM.le, ← Real.rpow_mul hσh.le,
      ← Real.rpow_mul hσg.le,
      show M ^ (-(2 : ℝ) / 5 * (3 / 4)) = (M ^ ((3 : ℝ) / 10))⁻¹ by
        rw [← Real.rpow_neg hM.le]; norm_num,
      show (4 : ℝ) / 5 * (3 / 4) = 3 / 5 by norm_num, mul_assoc,
      show σ_g ^ (-(2 : ℝ) / 5 * (3 / 4)) * σ_g ^ ((3 : ℝ) / 2) = σ_g ^ ((6 : ℝ) / 5) by
        rw [← Real.rpow_add hσg]; norm_num, div_eq_mul_inv]
    ring
  have hgrad_noise : 8 * (α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2)) ≤
      4096 * (L ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) / M ^ ((3 : ℝ) / 4)) +
        4096 * (σ_g ^ ((6 : ℝ) / 5) * σ_h ^ ((3 : ℝ) / 5) / M ^ ((3 : ℝ) / 10)) := by
    have hmax_le : (max (L / M) (γ / M)) ^ ((3 : ℝ) / 4) ≤
        (L / M) ^ ((3 : ℝ) / 4) + (γ₂ / M) ^ ((3 : ℝ) / 4) := by
      have hγr : (γ / M) ^ ((3 : ℝ) / 4) ≤ (γ₂ / M) ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_right (somGamma_le_balance M σ_g σ_h) hM.le) (by norm_num)
      rcases max_cases (L / M) (γ / M) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · linarith [Real.rpow_nonneg (div_nonneg hγ₂_pos.le hM.le) ((3 : ℝ) / 4)]
      · linarith [Real.rpow_nonneg (div_nonneg hL.le hM.le) ((3 : ℝ) / 4)]
    have hα_rpow : α ^ ((3 : ℝ) / 4) ≤
        512 * ((L / M) ^ ((3 : ℝ) / 4) + (γ₂ / M) ^ ((3 : ℝ) / 4)) := by
      rw [show α = 3175 * max (L / M) (γ / M) from rfl,
        Real.mul_rpow (by norm_num) (le_trans (div_nonneg hL.le hM.le) (le_max_left _ _))]
      exact mul_le_mul rpow_3175_three_quarters_le hmax_le (by positivity) (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hα_rpow (Real.rpow_nonneg hσg.le ((3 : ℝ) / 2)))
      (by norm_num : (0 : ℝ) ≤ 8)
    rw [Real.div_rpow hL.le hM.le] at hmul
    linarith [hmul, hγ₂_cross,
      show 8 * (512 * (L ^ ((3 : ℝ) / 4) / M ^ ((3 : ℝ) / 4) + (γ₂ / M) ^ ((3 : ℝ) / 4)) *
          σ_g ^ ((3 : ℝ) / 2)) =
        4096 * (L ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) / M ^ ((3 : ℝ) / 4)) +
          4096 * ((γ₂ / M) ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2)) by ring]
  have hhess_cross : 8 * ((1 - α) ^ ((3 : ℝ) / 2) * σ_h ^ (3 : ℕ) /
        ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) * α ^ ((3 : ℝ) / 2))) ≤
      (σ_g ^ ((6 : ℝ) / 5) * σ_h ^ ((3 : ℝ) / 5) / M ^ ((3 : ℝ) / 10)) +
        (4 * 185193) * (σ_h ^ (3 : ℕ) / M ^ ((3 : ℝ) / 2)) := by
    have hden_ge : 2 * (3175 : ℝ) ^ ((3 : ℝ) / 2) * γ ^ (3 : ℕ) / M ^ ((3 : ℝ) / 2) ≤
        (2 : ℝ) ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) * α ^ ((3 : ℝ) / 2) := by
      have h2_ge : (2 : ℝ) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) := by
        nth_rw 1 [← Real.rpow_one (2 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hαr : (3175 : ℝ) ^ ((3 : ℝ) / 2) * (γ ^ ((3 : ℝ) / 2) / M ^ ((3 : ℝ) / 2)) ≤
          α ^ ((3 : ℝ) / 2) := by
        rw [← Real.div_rpow hγ.le hM.le, ← Real.mul_rpow (by norm_num) (by positivity)]
        exact Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) (by norm_num)
      have hγ3 : γ ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) = γ ^ (3 : ℕ) := by
        rw [← Real.rpow_add hγ]; norm_num
      calc 2 * (3175 : ℝ) ^ ((3 : ℝ) / 2) * γ ^ (3 : ℕ) / M ^ ((3 : ℝ) / 2)
          = 2 * (γ ^ ((3 : ℝ) / 2) * ((3175 : ℝ) ^ ((3 : ℝ) / 2) *
              (γ ^ ((3 : ℝ) / 2) / M ^ ((3 : ℝ) / 2)))) := by rw [← hγ3]; ring
        _ ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) * (γ ^ ((3 : ℝ) / 2) * α ^ ((3 : ℝ) / 2)) :=
            mul_le_mul h2_ge
              (mul_le_mul_of_nonneg_left hαr (Real.rpow_nonneg hγ.le ((3 : ℝ) / 2)))
              (by positivity) (by positivity)
        _ = (2 : ℝ) ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) * α ^ ((3 : ℝ) / 2) := by ring
    have hstep_div : 8 * ((1 - α) ^ ((3 : ℝ) / 2) * σ_h ^ (3 : ℕ) /
          ((2 : ℝ) ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) * α ^ ((3 : ℝ) / 2))) ≤
        (4 / (3175 : ℝ) ^ ((3 : ℝ) / 2)) * (M ^ ((3 : ℝ) / 2) * σ_h ^ (3 : ℕ) / γ ^ (3 : ℕ)) := by
      have hnum : (1 - α) ^ ((3 : ℝ) / 2) * σ_h ^ (3 : ℕ) ≤ σ_h ^ (3 : ℕ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (Real.rpow_le_one h1α (by linarith) (by norm_num)) (pow_nonneg hσh.le 3)
      refine (mul_le_mul_of_nonneg_left
        (div_le_div₀ (pow_nonneg hσh.le 3) hnum (by positivity) hden_ge) (by norm_num)).trans_eq ?_
      have h1 : (3175 : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := by positivity
      have h2 : M ^ ((3 : ℝ) / 2) ≠ 0 := by positivity
      field_simp [h1, h2, hγ.ne']; ring
    have hinv_γ : 1 / γ ^ (3 : ℕ) ≤ 1 / (M / 3175) ^ (3 : ℕ) + 1 / γ₂ ^ (3 : ℕ) := by
      rcases min_cases (M / 3175) γ₂ with ⟨h, _⟩ | ⟨h, _⟩
      · rw [show γ = M / 3175 from h]; linarith [show 0 ≤ 1 / γ₂ ^ (3 : ℕ) by positivity]
      · rw [show γ = γ₂ from h]; linarith [show 0 ≤ 1 / (M / 3175) ^ (3 : ℕ) by positivity]
    have hbranch1 : (4 / (3175 : ℝ) ^ ((3 : ℝ) / 2)) *
        (M ^ ((3 : ℝ) / 2) * σ_h ^ (3 : ℕ) * (1 / (M / 3175) ^ (3 : ℕ))) ≤
        (4 * 185193) * (σ_h ^ (3 : ℕ) / M ^ ((3 : ℝ) / 2)) := by
      have heq : (4 / (3175 : ℝ) ^ ((3 : ℝ) / 2)) *
          (M ^ ((3 : ℝ) / 2) * σ_h ^ (3 : ℕ) * (1 / (M / 3175) ^ (3 : ℕ))) =
          4 * (3175 : ℝ) ^ ((3 : ℝ) / 2) * (σ_h ^ (3 : ℕ) / M ^ ((3 : ℝ) / 2)) := by
        rw [div_pow, ← show (3175 : ℝ) ^ ((3 : ℝ) / 2) * (3175 : ℝ) ^ ((3 : ℝ) / 2) =
            (3175 : ℝ) ^ (3 : ℕ) by rw [← Real.rpow_add (by norm_num)]; norm_num,
          ← show M ^ ((3 : ℝ) / 2) * M ^ ((3 : ℝ) / 2) = M ^ (3 : ℕ) by
            rw [← Real.rpow_add hM]; norm_num]
        have h1 : (3175 : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := by positivity
        have h2 : M ^ ((3 : ℝ) / 2) ≠ 0 := by positivity
        field_simp [h1, h2]
      rw [heq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left rpow_3175_three_halves_le (by norm_num)) (by positivity)
    have hbranch2 : (4 / (3175 : ℝ) ^ ((3 : ℝ) / 2)) *
        (M ^ ((3 : ℝ) / 2) * σ_h ^ (3 : ℕ) * (1 / γ₂ ^ (3 : ℕ))) ≤
        σ_g ^ ((6 : ℝ) / 5) * σ_h ^ ((3 : ℝ) / 5) / M ^ ((3 : ℝ) / 10) := by
      have hγ₂_cube : γ₂ ^ (3 : ℕ) =
          M ^ ((9 : ℝ) / 5) * σ_h ^ ((12 : ℝ) / 5) / σ_g ^ ((6 : ℝ) / 5) := by
        simp only [γ₂]
        rw [div_pow, mul_pow, ← Real.rpow_natCast _ 3, ← Real.rpow_natCast _ 3,
          ← Real.rpow_natCast _ 3, ← Real.rpow_mul hM.le, ← Real.rpow_mul hσh.le,
          ← Real.rpow_mul hσg.le]; norm_num
      have heq : M ^ ((3 : ℝ) / 2) * σ_h ^ (3 : ℕ) * (1 / γ₂ ^ (3 : ℕ)) =
          σ_g ^ ((6 : ℝ) / 5) * σ_h ^ ((3 : ℝ) / 5) / M ^ ((3 : ℝ) / 10) := by
        rw [hγ₂_cube,
          ← show M ^ ((3 : ℝ) / 2) * M ^ ((3 : ℝ) / 10) = M ^ ((9 : ℝ) / 5) by
            rw [← Real.rpow_add hM]; norm_num,
          ← show σ_h ^ ((12 : ℝ) / 5) * σ_h ^ ((3 : ℝ) / 5) = σ_h ^ (3 : ℕ) by
            rw [← Real.rpow_add hσh]; norm_num]
        have h1 : M ^ ((3 : ℝ) / 2) ≠ 0 := by positivity
        have h2 : M ^ ((3 : ℝ) / 10) ≠ 0 := by positivity
        have h3 : σ_h ^ ((12 : ℝ) / 5) ≠ 0 := by positivity
        have h4 : σ_g ^ ((6 : ℝ) / 5) ≠ 0 := by positivity
        field_simp [h1, h2, h3, h4]
      rw [heq]
      refine mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr ?_)
      have hge : (3175 : ℝ) ≤ (3175 : ℝ) ^ ((3 : ℝ) / 2) := by
        nth_rw 1 [← Real.rpow_one (3175 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      linarith
    have hsplit_γ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hinv_γ (show 0 ≤ M ^ ((3 : ℝ) / 2) * σ_h ^ (3 : ℕ) by positivity))
      (show 0 ≤ 4 / (3175 : ℝ) ^ ((3 : ℝ) / 2) by positivity)
    linarith [hstep_div, hsplit_γ, hbranch1, hbranch2,
      show (4 / (3175 : ℝ) ^ ((3 : ℝ) / 2)) *
          (M ^ ((3 : ℝ) / 2) * σ_h ^ (3 : ℕ) * (1 / (M / 3175) ^ (3 : ℕ) + 1 / γ₂ ^ (3 : ℕ))) =
        (4 / (3175 : ℝ) ^ ((3 : ℝ) / 2)) *
            (M ^ ((3 : ℝ) / 2) * σ_h ^ (3 : ℕ) * (1 / (M / 3175) ^ (3 : ℕ))) +
          (4 / (3175 : ℝ) ^ ((3 : ℝ) / 2)) *
            (M ^ ((3 : ℝ) / 2) * σ_h ^ (3 : ℕ) * (1 / γ₂ ^ (3 : ℕ))) by ring,
      show (4 / (3175 : ℝ) ^ ((3 : ℝ) / 2)) *
          (M ^ ((3 : ℝ) / 2) * σ_h ^ (3 : ℕ) / γ ^ (3 : ℕ)) =
        (4 / (3175 : ℝ) ^ ((3 : ℝ) / 2)) *
          (M ^ ((3 : ℝ) / 2) * σ_h ^ (3 : ℕ) * (1 / γ ^ (3 : ℕ))) by ring]
  have hhess_tot : (73 / M ^ ((3 : ℝ) / 2)) * σ_h ^ (3 : ℕ) +
      (4 * 185193) * (σ_h ^ (3 : ℕ) / M ^ ((3 : ℝ) / 2)) ≤
      741000 * (σ_h ^ (3 : ℕ) / M ^ ((3 : ℝ) / 2)) := by
    linarith [mul_le_mul_of_nonneg_right (show (73 + 4 * 185193 : ℝ) ≤ 741000 by norm_num)
        (show 0 ≤ σ_h ^ (3 : ℕ) / M ^ ((3 : ℝ) / 2) by positivity),
      show (73 / M ^ ((3 : ℝ) / 2)) * σ_h ^ (3 : ℕ) +
          (4 * 185193) * (σ_h ^ (3 : ℕ) / M ^ ((3 : ℝ) / 2)) =
        (73 + 4 * 185193) * (σ_h ^ (3 : ℕ) / M ^ ((3 : ℝ) / 2)) by ring]
  linarith [hprog, h8som, hhess_mul, hinit_le, hgrad_noise, hhess_cross, hhess_tot]

/-- Nonconvex second-order convergence rate of Stochastic Cubic Newton with SOM gradient momentum
and fresh Hessian oracles (`β = 1`) at the optimized regularization `M = somOptM L F0 σ_g σ_h T`.
-/
theorem som_nonconvex_rate_opt_M {L fStar F0 σ_g0 σ_g σ_h : ℝ} {T : ℕ}
    (hL : 0 < L) (hF0_pos : 0 < F0) (hσg0 : 0 ≤ σ_g0) (hσg : 0 < σ_g) (hσh : 0 < σ_h)
    (hf : TauCeti.HasLipschitzHessian L f)
    (hf_lb : ∀ y, fStar ≤ f y) (hF0 : ∫ ω, f (x 0 ω) ∂μ - fStar ≤ F0)
    (hH_symm : ∀ t ω, (H t ω).IsSymm)
    (hstep : ∀ t ω, IsCubicStep (somOptM L F0 σ_g σ_h T) (g t ω) (H t ω) (x t ω) (x (t + 1) ω))
    (hg : IsSOMGradMomentum
      (somAlpha L (somOptM L F0 σ_g σ_h T) (somGamma (somOptM L F0 σ_g σ_h T) σ_g σ_h))
      x g H gradOracle)
    (hH : IsHBHessMomentum 1 x H hessOracle)
    (hf_int : ∀ t, Integrable (fun ω ↦ f (x t ω)) μ)
    (hμ_int : ∀ t, Integrable (fun ω ↦ accuracyMeasure f (somOptM L F0 σ_g σ_h T) (x (t + 1) ω)) μ)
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
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, accuracyMeasure f (somOptM L F0 σ_g σ_h T) (x (t + 1) ω) ∂μ ≤
      1008 *
        (57 * (Real.sqrt L * F0 / (T : ℝ)) +
          4098 * (σ_g ^ ((3 : ℝ) / 4) * σ_h ^ ((3 : ℝ) / 8) * F0 ^ ((3 : ℝ) / 8) /
            (T : ℝ) ^ ((3 : ℝ) / 8)) +
          4097 * (L ^ ((3 : ℝ) / 10) * σ_g ^ ((3 : ℝ) / 5) * F0 ^ ((3 : ℝ) / 5) /
            (T : ℝ) ^ ((3 : ℝ) / 5)) +
          741001 * (σ_h ^ ((3 : ℝ) / 4) * F0 ^ ((3 : ℝ) / 4) / (T : ℝ) ^ ((3 : ℝ) / 4)) +
          (8 * somOptM L F0 σ_g σ_h T / (3175 * L * (T : ℝ))) * σ_g0 ^ ((3 : ℝ) / 2)) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  set M : ℝ := somOptM L F0 σ_g σ_h T
  set M₁ : ℝ := 3175 * L
  set M₂ : ℝ := σ_g ^ ((3 : ℝ) / 2) * σ_h ^ ((3 : ℝ) / 4) * (T : ℝ) ^ ((5 : ℝ) / 4) /
    F0 ^ ((5 : ℝ) / 4)
  set M₃ : ℝ := L ^ ((3 : ℝ) / 5) * σ_g ^ ((6 : ℝ) / 5) * (T : ℝ) ^ ((4 : ℝ) / 5) /
    F0 ^ ((4 : ℝ) / 5)
  set M₄ : ℝ := σ_h ^ ((3 : ℝ) / 2) * (T : ℝ) ^ ((1 : ℝ) / 2) / F0 ^ ((1 : ℝ) / 2)
  have hM₁ : M₁ ≤ M := le_max_left _ _
  have hM₂ : M₂ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM₃ : M₃ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hM₄ : M₄ ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hfixed := som_nonconvex_rate_fixed_M hL hM₁ hσg0 hσg hσh hf hf_lb hF0 hH_symm hstep hg hH
    hf_int hμ_int hr_int hε_int hHess_int hn0_bound hn hn_L2 hn_var hN_cube hT
  have hsqrt_M₁ : Real.sqrt M₁ * F0 / (T : ℝ) ≤ 57 * (Real.sqrt L * F0 / (T : ℝ)) := by
    rw [show M₁ = 3175 * L from rfl, Real.sqrt_mul (by norm_num)]
    linarith [mul_le_mul_of_nonneg_right
        (show Real.sqrt 3175 ≤ 57 from Real.sqrt_le_iff.mpr (by norm_num))
        (show 0 ≤ Real.sqrt L * F0 / (T : ℝ) by positivity),
      show Real.sqrt 3175 * (Real.sqrt L * F0 / (T : ℝ)) =
        Real.sqrt 3175 * Real.sqrt L * F0 / (T : ℝ) by ring]
  have hsqrt_M₂ : Real.sqrt M₂ * F0 / (T : ℝ) =
      σ_g ^ ((3 : ℝ) / 4) * σ_h ^ ((3 : ℝ) / 8) * F0 ^ ((3 : ℝ) / 8) / (T : ℝ) ^ ((3 : ℝ) / 8) := by
    simpa only [show (1 : ℝ) - (5 : ℝ) / 4 / 2 = 3 / 8 by norm_num] using
      rpow_balance_sqrt hσg hσh hT_pos hF0_pos (p := 3 / 2) (q := 3 / 4) (r := 3 / 4) (s := 3 / 8)
        (t := 5 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hsqrt_M₃ : Real.sqrt M₃ * F0 / (T : ℝ) =
      L ^ ((3 : ℝ) / 10) * σ_g ^ ((3 : ℝ) / 5) * F0 ^ ((3 : ℝ) / 5) / (T : ℝ) ^ ((3 : ℝ) / 5) := by
    simpa only [show (1 : ℝ) - (4 : ℝ) / 5 / 2 = 3 / 5 by norm_num] using
      rpow_balance_sqrt hL hσg hT_pos hF0_pos (p := 3 / 5) (q := 3 / 10) (r := 6 / 5) (s := 3 / 5)
        (t := 4 / 5) (by norm_num) (by norm_num) (by norm_num)
  have hsqrt_M₄ : Real.sqrt M₄ * F0 / (T : ℝ) =
      σ_h ^ ((3 : ℝ) / 4) * F0 ^ ((3 : ℝ) / 4) / (T : ℝ) ^ ((3 : ℝ) / 4) := by
    simpa only [Real.one_rpow, one_mul, show (1 : ℝ) - (1 : ℝ) / 2 / 2 = 3 / 4 by norm_num] using
      rpow_balance_sqrt zero_lt_one hσh hT_pos hF0_pos (p := 0) (q := 0) (r := 3 / 2) (s := 3 / 4)
        (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hsqrt_M : Real.sqrt M * F0 / (T : ℝ) ≤
      57 * (Real.sqrt L * F0 / (T : ℝ)) +
        σ_g ^ ((3 : ℝ) / 4) * σ_h ^ ((3 : ℝ) / 8) * F0 ^ ((3 : ℝ) / 8) / (T : ℝ) ^ ((3 : ℝ) / 8) +
        L ^ ((3 : ℝ) / 10) * σ_g ^ ((3 : ℝ) / 5) * F0 ^ ((3 : ℝ) / 5) / (T : ℝ) ^ ((3 : ℝ) / 5) +
        σ_h ^ ((3 : ℝ) / 4) * F0 ^ ((3 : ℝ) / 4) / (T : ℝ) ^ ((3 : ℝ) / 4) := by
    have hmax : Real.sqrt M ≤ Real.sqrt M₁ + Real.sqrt M₂ + Real.sqrt M₃ + Real.sqrt M₄ := by
      have hcases : M = M₁ ∨ M = M₂ ∨ M = M₃ ∨ M = M₄ := by
        simp only [M, somOptM_def, M₁, M₂, M₃, M₄]
        rcases max_cases (3175 * L) _ with ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl h
        · rw [h]; rcases max_cases M₂ _ with ⟨h2, _⟩ | ⟨h2, _⟩
          · exact Or.inr (Or.inl h2)
          · rw [h2]; rcases max_cases M₃ M₄ with ⟨h3, _⟩ | ⟨h3, _⟩
            · exact Or.inr (Or.inr (Or.inl h3))
            · exact Or.inr (Or.inr (Or.inr h3))
      rcases hcases with h | h | h | h <;> rw [h] <;>
        linarith [Real.sqrt_nonneg M₁, Real.sqrt_nonneg M₂,
          Real.sqrt_nonneg M₃, Real.sqrt_nonneg M₄]
    linarith [mul_le_mul_of_nonneg_right hmax (show 0 ≤ F0 / (T : ℝ) by positivity),
      hsqrt_M₁, hsqrt_M₂, hsqrt_M₃, hsqrt_M₄,
      show Real.sqrt M * (F0 / (T : ℝ)) = Real.sqrt M * F0 / (T : ℝ) by ring,
      show (Real.sqrt M₁ + Real.sqrt M₂ + Real.sqrt M₃ + Real.sqrt M₄) * (F0 / (T : ℝ)) =
        Real.sqrt M₁ * F0 / (T : ℝ) + Real.sqrt M₂ * F0 / (T : ℝ) +
          Real.sqrt M₃ * F0 / (T : ℝ) + Real.sqrt M₄ * F0 / (T : ℝ) by ring]
  have hterm_M₃ : L ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) / M ^ ((3 : ℝ) / 4) ≤
      L ^ ((3 : ℝ) / 10) * σ_g ^ ((3 : ℝ) / 5) * F0 ^ ((3 : ℝ) / 5) / (T : ℝ) ^ ((3 : ℝ) / 5) :=
    rpow_balance_div hL hσg hT_pos hF0_pos (by norm_num) hM₃ (by norm_num) (by norm_num)
      (by norm_num)
  have hterm_M₂ : σ_g ^ ((6 : ℝ) / 5) * σ_h ^ ((3 : ℝ) / 5) / M ^ ((3 : ℝ) / 10) ≤
      σ_g ^ ((3 : ℝ) / 4) * σ_h ^ ((3 : ℝ) / 8) * F0 ^ ((3 : ℝ) / 8) / (T : ℝ) ^ ((3 : ℝ) / 8) :=
    rpow_balance_div hσg hσh hT_pos hF0_pos (by norm_num) hM₂ (by norm_num) (by norm_num)
      (by norm_num)
  have hterm_M₄ : σ_h ^ (3 : ℕ) / M ^ ((3 : ℝ) / 2) ≤
      σ_h ^ ((3 : ℝ) / 4) * F0 ^ ((3 : ℝ) / 4) / (T : ℝ) ^ ((3 : ℝ) / 4) := by
    have h := rpow_balance_div zero_lt_one hσh hT_pos hF0_pos (p := 0) (q := 0) (r := 3 / 2)
      (s := 3) (t := 1 / 2) (e := 3 / 2) (a' := 0) (b' := 3 / 4) (e' := 3 / 4) (by norm_num)
      (by simpa only [Real.one_rpow, one_mul] using hM₄) (by norm_num) (by norm_num) (by norm_num)
    simpa only [Real.one_rpow, one_mul, Real.rpow_ofNat] using h
  linarith [hfixed, hsqrt_M, hterm_M₃, hterm_M₂, hterm_M₄]

/-- Zero-initial-error specialization (`σ_{g,0} = 0`) of the optimized nonconvex SOM (`β = 1`)
second-order convergence rate. -/
theorem som_nonconvex_rate_opt_M_zero_init {L fStar F0 σ_g σ_h : ℝ} {T : ℕ}
    (hL : 0 < L) (hF0_pos : 0 < F0) (hσg : 0 < σ_g) (hσh : 0 < σ_h)
    (hf : TauCeti.HasLipschitzHessian L f)
    (hf_lb : ∀ y, fStar ≤ f y) (hF0 : ∫ ω, f (x 0 ω) ∂μ - fStar ≤ F0)
    (hH_symm : ∀ t ω, (H t ω).IsSymm)
    (hstep : ∀ t ω, IsCubicStep (somOptM L F0 σ_g σ_h T) (g t ω) (H t ω) (x t ω) (x (t + 1) ω))
    (hg : IsSOMGradMomentum
      (somAlpha L (somOptM L F0 σ_g σ_h T) (somGamma (somOptM L F0 σ_g σ_h T) σ_g σ_h))
      x g H gradOracle)
    (hH : IsHBHessMomentum 1 x H hessOracle)
    (hf_int : ∀ t, Integrable (fun ω ↦ f (x t ω)) μ)
    (hμ_int : ∀ t, Integrable (fun ω ↦ accuracyMeasure f (somOptM L F0 σ_g σ_h T) (x (t + 1) ω)) μ)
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
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, accuracyMeasure f (somOptM L F0 σ_g σ_h T) (x (t + 1) ω) ∂μ ≤
      1008 *
        (57 * (Real.sqrt L * F0 / (T : ℝ)) +
          4098 * (σ_g ^ ((3 : ℝ) / 4) * σ_h ^ ((3 : ℝ) / 8) * F0 ^ ((3 : ℝ) / 8) /
            (T : ℝ) ^ ((3 : ℝ) / 8)) +
          4097 * (L ^ ((3 : ℝ) / 10) * σ_g ^ ((3 : ℝ) / 5) * F0 ^ ((3 : ℝ) / 5) /
            (T : ℝ) ^ ((3 : ℝ) / 5)) +
          741001 * (σ_h ^ ((3 : ℝ) / 4) * F0 ^ ((3 : ℝ) / 4) / (T : ℝ) ^ ((3 : ℝ) / 4))) := by
  have hn0_bound :
      ∫ ω, ‖g 0 ω - gradient f (x 0 ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤ (0 : ℝ) ^ ((3 : ℝ) / 2) := by
    simp [hg0]
  have hopt := som_nonconvex_rate_opt_M hL hF0_pos le_rfl hσg hσh hf hf_lb hF0 hH_symm hstep hg hH
    hf_int hμ_int hr_int hε_int hHess_int hn0_bound hn hn_L2 hn_var hN_cube hT
  simpa only [Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0), mul_zero, add_zero] using hopt

end ConvergenceTheorems

end SOMConvergence

end Papers.arxiv_2410_19644

end
