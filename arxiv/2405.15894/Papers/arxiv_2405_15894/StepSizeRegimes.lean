module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franck Iutzeler, Edouard Pauwels, Samuel
   Vaiter, "Derivatives of Stochastic Gradient Descent in parametric optimization",
   arXiv:2405.15894 (v1), https://arxiv.org/abs/2405.15894. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15894.JacobianInexactBridge
public import Papers.arxiv_2405_15894.MainTheorem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Step-Size Regimes, Parameter Rescaling, and Joint Non-Vacuity Witnesses

Parameter monotonicity for `IsParametricSgdObj` and `IsParametricSgdNoise`, formal analysis and
index-shifted repair of Remark 2.3, small-step interpolation rates, and
joint non-vacuity witnesses for Theorem 2.2 on `d = 2, m = 2`, open `Θ = Metric.ball 0 1`,
non-quadratic `M > 0`, and `Ω = ℕ → Bool` under `Measure.infinitePi` from Franck Iutzeler,
Edouard Pauwels, and Samuel Vaiter, *Derivatives of Stochastic Gradient Descent in parametric
optimization* (`arXiv:2405.15894`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_15894.IsParametricSgdObj.mono_constants`,
  `Papers.arxiv_2405_15894.IsParametricSgdNoise.mono_variance`: parameter monotonicity.
* `Papers.arxiv_2405_15894.exists_remark_stepsize_parametric_counterexample`: quadratic
  counterexample showing unshifted Remark 2.3 rescaling `L' = (2 / c) √(u / 8)` can fail `L' ≥ L`,
  `IsParametricSgdObj`, and `IsInexactSgdObjective` when `c > 2 / μ`.
* `Papers.arxiv_2405_15894.remStepSize_sublinear_of_two_mul_sq_le`,
  `Papers.arxiv_2405_15894.remStepSize_sublinear_of_two_mul_sq_le_isBigO`,
  `Papers.arxiv_2405_15894.remStepSize_sublinear`: `O(log(k + u)^2 / (k + u))` rates for
  `η k = c / (k + u)` (`2 c^2 L^2 ≤ u` directly and general `c ≥ 2 / μ`, `u > 0` via shift).
* `Papers.arxiv_2405_15894.remStepSize_interpolation_sharp`,
  `Papers.arxiv_2405_15894.remStepSize_interpolation_kappaPrime`: `O(k (1 - μ η / 2)^k)` and
  `O(k (1 - 1 / (8 κ'^2))^k)` rates for `σ = 0` and `0 < η ≤ μ / (4 L^2)`.
* `Papers.arxiv_2405_15894.exists_nonvacuous_parametricSgd_noisy`,
  `Papers.arxiv_2405_15894.exists_nonvacuous_parametricSgd_interpolation`,
  `Papers.arxiv_2405_15894.exists_nonvacuous_mainResult_noisy`,
  `Papers.arxiv_2405_15894.exists_nonvacuous_mainResult_interpolation`: joint non-vacuity
  witnesses for Theorem 2.2 (including explicit general, vanishing, sublinear, and interpolation
  conclusions) in the noisy (`σ > 0`, `M > 0`) and interpolation (`σ = 0`, `M > 0`) non-quadratic
  regimes.

## Source correspondence

* `Parts/setup.tex`: Section 2.2–2.3, Remark 2.3 and Theorem 2.2.

## Formalization Notes

* In Remark 2.3 of `Parts/setup.tex`,
  for `η_k = c / (k + u)` with `c ≥ 2 / μ` and `u ≥ 8 κ^2`, the rescaled smoothness constant
  `L' := μ' κ' = (2 / c) √(u / 8)` need not satisfy `L' ≥ L` when `c > 2 / μ` (witnessed on
  `f(x, θ; s) = (1/2) ‖x‖^2 + ⟪x, θ⟫_ℝ` with `μ = 1, L = 2, c = 8, u = 32`, giving `L' = 1/2 < L`
  in `exists_remark_stepsize_parametric_counterexample`). The claimed `O(log(k + u)^2 / (k + u))`
  rate holds by shifting to `k₀` with `k₀ + u ≥ 2 c^2 L^2`, where `(2 / c) √((k₀ + u) / 8) ≥ L`
  (`remStepSize_sublinear`).
-/

public section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set Topology
open scoped Matrix Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_15894

private lemma nonempty_of_prob {α : Type*} [MeasurableSpace α] (Q : Measure α)
    [IsProbabilityMeasure Q] : Nonempty α := by
  by_contra h
  have hemp : (Set.univ : Set α) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun a _ ↦ h ⟨a⟩
  have h1 : Q Set.univ = 1 := measure_univ
  rw [hemp, measure_empty] at h1
  exact zero_ne_one h1

private lemma norm_fst_le_prod {d m : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin m)) : ‖x‖ ≤ ‖WithLp.toLp 2 (x, θ)‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_right (sq_nonneg _))

private lemma norm_snd_le_prod {d m : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin m)) : ‖θ‖ ≤ ‖WithLp.toLp 2 (x, θ)‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_left (sq_nonneg _))

/-! ### 1. Parameter Monotonicity -/

section Monotonicity

/-- Monotonicity of `IsParametricSgdObj` in the Lipschitz-Hessian (`M ≤ M'`), smoothness
(`L ≤ L'`), and strong convexity (`0 < μ' ≤ μ`) constants. -/
theorem IsParametricSgdObj.mono_constants {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
    {M L μ M' L' μ' : ℝ} (h : IsParametricSgdObj Θ f M L μ)
    (hM : M ≤ M') (hL : L ≤ L') (hμ'_pos : 0 < μ') (hμ : μ' ≤ μ) :
    IsParametricSgdObj Θ f M' L' μ' :=
  isParametricSgdObj_iff.mpr
    ⟨h.isOpen, h.M_nonneg.trans hM, h.L_pos.trans_le hL, hμ'_pos, h.contDiffOn,
      fun x₁ x₂ _ hθ₁ _ hθ₂ ξ ↦ (h.lipschitz_jointHessian x₁ x₂ hθ₁ hθ₂ ξ).trans
        (mul_le_mul_of_nonneg_right hM (norm_nonneg _)),
      fun x₁ x₂ _ hθ₁ _ hθ₂ ξ ↦ (h.lipschitz_paramGrad x₁ x₂ hθ₁ hθ₂ ξ).trans
        (mul_le_mul_of_nonneg_right hL (norm_nonneg _)),
      fun _ hθ ξ ↦ (h.strongConvexOn hθ ξ).mono hμ, h.measurable⟩

/-- Monotonicity of `IsParametricSgdNoise` in the variance upper bound `σ ≤ σ'`. -/
theorem IsParametricSgdNoise.mono_variance {d m : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
    {μΩ : Measure Ω} {P : Measure Ξ} {ξ : ℕ → Ω → Ξ} {σ σ' : ℝ}
    (h : IsParametricSgdNoise Θ f μΩ P ξ σ) (hσ : σ ≤ σ') :
    IsParametricSgdNoise Θ f μΩ P ξ σ' :=
  isParametricSgdNoise_iff.mpr
    ⟨h.measurable_sample, h.iIndepFun, h.hasLaw, h.σ_nonneg.trans hσ,
      fun _ hθ ↦ ⟨h.memLp_paramGrad_optSol hθ,
        (h.variance_paramGrad_optSol hθ).trans (pow_le_pow_left₀ h.σ_nonneg hσ 2)⟩,
      fun _ hθ ↦ ⟨h.memLp_optDerGrad_optSol hθ,
        (h.variance_optDerGrad_optSol hθ).trans (pow_le_pow_left₀ h.σ_nonneg hσ 2)⟩,
      h.exists_integrable⟩

end Monotonicity

/-! ### 2. Remark 2.3 Counterexample to Unshifted Smoothness Rescaling -/

section Counterexample

private lemma hasGradientAt_remCex (x θ : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 + ⟪y, θ⟫_ℝ) (x + θ) x := by
  have h1 := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (1 / 2 : ℝ)
  have h2 : HasFDerivAt (fun y ↦ ⟪y, θ⟫_ℝ) (innerSL ℝ θ) x := by
    simpa [real_inner_comm] using (innerSL ℝ θ).hasFDerivAt (x := x)
  have hdual : ((1 / 2 : ℝ) • (2 • innerSL ℝ x)) + innerSL ℝ θ =
      toDual ℝ (EuclideanSpace ℝ (Fin 1)) (x + θ) := by ext v; simp
  exact hasGradientAt_iff_hasFDerivAt.mpr (hdual ▸ h1.add h2)

/-- Concrete parametric quadratic counterexample to unshifted Remark 2.3 smoothness rescaling:
on `d = 1, m = 1`, `Θ = Metric.ball 0 1`, `f(x, θ; s) = (1/2) ‖x‖^2 + ⟪x, θ⟫_ℝ`, and
`(M, L, μ, c, u) = (0, 2, 1, 8, 32)`, all standing hypotheses hold and `2 / μ ≤ c`,
`8 * (L / μ)^2 ≤ u`, yet `L' = (2 / c) √(u / 8) = 1 / 2 < L` violates `IsParametricSgdObj` and
both state and derivative `IsInexactSgdObjective` at every `θ ∈ Θ`. -/
theorem exists_remark_stepsize_parametric_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μΩ : Measure Ω) (_ : IsProbabilityMeasure μΩ)
      (P : Measure Unit) (_ : IsProbabilityMeasure P)
      (Θ : Set (EuclideanSpace ℝ (Fin 1)))
      (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Unit → ℝ)
      (ξ : ℕ → Ω → Unit) (M L μ c u : ℝ),
      IsOpen Θ ∧ Θ.Nonempty ∧ IsParametricSgdObj Θ f M L μ ∧
      IsParametricSgdNoise Θ f μΩ P ξ 0 ∧ 2 / μ ≤ c ∧ 8 * (L / μ) ^ 2 ≤ u ∧
      let μ' := 2 / c; let κ' := Real.sqrt (u / 8); let L' := μ' * κ'
      L' < L ∧ ¬ IsParametricSgdObj Θ f M L' μ' ∧
      (∀ θ ∈ Θ, ¬ IsInexactSgdObjective P (fun x s ↦ f x θ s) (optSol f P θ) L' μ' 0) ∧
      (∀ θ ∈ Θ, ¬ IsInexactSgdObjective P (optDerSampleObj f P θ)
          (optSolJacobian f P θ) L' μ' 0) := by
  let P : Measure Unit := Measure.dirac (); let Ω := ℕ → Unit
  let μΩ : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ P; let ξ : ℕ → Ω → Unit := fun k ω ↦ ω k
  let Θ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Unit → ℝ :=
    fun x θ _ ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + ⟪x, θ⟫_ℝ
  let Z := WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
  let fstL := WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
  let sndL := WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
  let π₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hgrad : ∀ x θ s, paramGrad f x θ s = x + θ := fun x θ _ ↦ by
    rw [paramGrad_def]; exact (hasGradientAt_remCex x θ).gradient
  let Lmap : Z →L[ℝ] Z := (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    ((fstL + sndL : Z →L[ℝ] _).prod fstL)
  have hLmap : ∀ z : Z, gradient (fun w : Z ↦ f w.ofLp.1 w.ofLp.2 ()) z = Lmap z := fun z ↦ by
    have hf_eq : (fun w : Z ↦ f w.ofLp.1 w.ofLp.2 ()) =
        fun w : Z ↦ (1 / 2 : ℝ) * ‖fstL w‖ ^ 2 + π₀ (fstL w) * π₀ (sndL w) := by
      ext w; simp [f, π₀, fstL, sndL, WithLp.fstL_apply, WithLp.sndL_apply,
        PiLp.inner_apply, mul_comm]
    have h1 := (((hasStrictFDerivAt_norm_sq z.ofLp.1).hasFDerivAt).comp z
      (fstL.hasFDerivAt (x := z))).const_mul (1 / 2 : ℝ)
    have h2 := ((π₀.comp fstL).hasFDerivAt (x := z)).mul ((π₀.comp sndL).hasFDerivAt (x := z))
    have hfd : HasFDerivAt (fun w : Z ↦ f w.ofLp.1 w.ofLp.2 ()) (toDual ℝ Z (Lmap z)) z := by
      rw [hf_eq]; refine (h1.add h2).congr_fderiv ?_
      ext h; dsimp only [Z] at *; rw [toDual_apply_apply, WithLp.prod_inner_apply]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        Lmap, π₀, fstL, sndL, WithLp.fstL_apply, WithLp.sndL_apply, PiLp.inner_apply,
        Fin.sum_univ_one]
      simp; ring
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hObj : IsParametricSgdObj Θ f 0 2 1 := by
    refine isParametricSgdObj_iff.mpr
      ⟨isOpen_ball, le_rfl, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun _ ↦ ((contDiff_const.mul (contDiff_norm_sq ℝ |>.comp fstL.contDiff)).add
        (fstL.contDiff.inner ℝ sndL.contDiff)).contDiffOn
    · intro x₁ x₂ θ₁ _ θ₂ _ s; cases s
      have hJeq : ∀ x θ, jointHessianMatrix f x θ () =
          Matrix.of (fun a b ↦ ⟪Lmap (jointBasisVec b), jointBasisVec a⟫_ℝ) := fun x θ ↦ by
        ext a b
        rw [jointHessianMatrix_apply, show gradient (fun w : Z ↦ f w.ofLp.1 w.ofLp.2 ()) = Lmap
          from funext hLmap, Lmap.hasFDerivAt.fderiv]; rfl
      rw [hJeq x₁ θ₁, hJeq x₂ θ₂, sub_self, norm_zero, zero_mul]
    · intro x₁ x₂ θ₁ _ θ₂ _ s
      rw [hgrad, hgrad, show x₁ + θ₁ - (x₂ + θ₂) = (x₁ - x₂) + (θ₁ - θ₂) by abel]
      refine (norm_add_le _ _).trans ?_
      linarith [norm_fst_le_prod (x₁ - x₂) (θ₁ - θ₂), norm_snd_le_prod (x₁ - x₂) (θ₁ - θ₂)]
    · intro θ _ _
      rw [strongConvexOn_iff_convex, show (fun x ↦ f x θ () - 1 / 2 * ‖x‖ ^ 2) =
        fun x ↦ (innerSL ℝ θ) x by ext x; simp [f, real_inner_comm]]
      exact (innerSL ℝ θ).toLinearMap.convexOn convex_univ
    · exact fun _ _ _ ↦ measurable_const
  have hξ : ∀ k, Measurable (ξ k) := fun k ↦ measurable_pi_apply k
  have hIndep : ProbabilityTheory.iIndepFun ξ μΩ := by
    simpa [ξ, μΩ] using ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ P) (X := fun _ u ↦ u) (fun _ ↦ measurable_id)
  have hLaw : ∀ k, ProbabilityTheory.HasLaw (ξ k) P μΩ :=
    fun k ↦ ⟨(hξ k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  have hIntG : ∃ x₀, ∃ θ₀ ∈ Θ, Integrable (fun s ↦ paramGrad f x₀ θ₀ s) P :=
    ⟨0, 0, Metric.mem_ball_self zero_lt_one, integrable_const (paramGrad f 0 0 ())⟩
  have hOpt : ∀ θ ∈ Θ, optSol f P θ = -θ := fun θ hθ ↦
    ((expectedParamGrad_eq_zero_iff hObj hIntG hθ).mp (by
      rw [expectedParamGrad_apply]; simp [hgrad, P])).symm
  have hOptJac : ∀ θ ∈ Θ, optSolJacobian f P θ = -(1 : Matrix (Fin 1) (Fin 1) ℝ) := fun θ hθ ↦ by
    have hev : optSol f P =ᶠ[𝓝 θ] Neg.neg := by
      filter_upwards [isOpen_ball.mem_nhds hθ] with θ' hθ'; exact hOpt θ' hθ'
    apply euclideanCLM_injective
    rw [optSolJacobian_apply, euclideanCLM_jacobianMatrix,
      ((hasFDerivAt_id θ).neg.congr_of_eventuallyEq hev).fderiv]; ext v i; simp
  have hHxx : ∀ x θ s, paramHessianXX f x θ s = (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun x θ s ↦ by
    apply euclideanCLM_injective
    rw [paramHessianXX_def, euclideanCLM_jacobianMatrix, euclideanCLM_one,
      show (fun y ↦ paramGrad f y θ s) = fun y ↦ y + θ from funext fun y ↦ hgrad y θ s]
    exact ((hasFDerivAt_id x).add_const θ).fderiv
  have hHxt : ∀ x θ s, paramHessianXTheta f x θ s = (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun x θ s ↦ by
    apply euclideanCLM_injective
    rw [paramHessianXTheta_def, euclideanCLM_jacobianMatrix, euclideanCLM_one,
      show (fun θ' ↦ paramGrad f x θ' s) = fun θ' ↦ x + θ' from funext fun θ' ↦ hgrad x θ' s]
    exact ((hasFDerivAt_id θ).const_add x).fderiv
  have hNoise : IsParametricSgdNoise Θ f μΩ P ξ 0 := isParametricSgdNoise_iff.mpr
    ⟨hξ, hIndep, hLaw, le_rfl,
      fun θ hθ ↦ by
        have h0 : ∀ s, paramGrad f (optSol f P θ) θ s = 0 := fun s ↦ by
          rw [hgrad, hOpt θ hθ, neg_add_cancel]
        simp_rw [h0]; exact ⟨MeasureTheory.memLp_const 0, by simp⟩,
      fun θ hθ ↦ by
        have h0 : ∀ s, paramHessianXX f (optSol f P θ) θ s * optSolJacobian f P θ +
            paramHessianXTheta f (optSol f P θ) θ s = 0 := fun s ↦ by
          rw [hHxx, hOptJac θ hθ, hHxt]; simp
        simp_rw [h0]; exact ⟨MeasureTheory.memLp_const 0, by simp⟩,
      ⟨0, 0, Metric.mem_ball_self zero_lt_one, integrable_const (f 0 0 ()),
        integrable_const (jointGrad f 0 0 ())⟩⟩
  have hL'_eq : (2 / (8 : ℝ)) * Real.sqrt ((32 : ℝ) / 8) = 1 / 2 := by
    rw [show (32 : ℝ) / 8 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]; norm_num
  refine ⟨Ω, inferInstance, μΩ, inferInstance, P, inferInstance, Θ, f, ξ,
    0, 2, 1, 8, 32, isOpen_ball, ⟨0, Metric.mem_ball_self zero_lt_one⟩, hObj, hNoise,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [hL'_eq]; norm_num
  · rw [hL'_eq]; intro hBad
    have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Θ := Metric.mem_ball_self zero_lt_one
    have hlip := hBad.lipschitz_paramGrad (EuclideanSpace.single 0 1) 0 h0 h0 ()
    rw [hgrad, hgrad, sub_zero, sub_zero, add_sub_add_right_eq_sub, sub_zero] at hlip
    have hnorm1 : ‖(WithLp.toLp 2 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
        (0 : EuclideanSpace ℝ (Fin 1))) : Z)‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [WithLp.prod_norm_sq_eq_of_L2]; simp)
    rw [hnorm1, PiLp.norm_single, norm_one] at hlip; linarith
  · intro θ _ hBad; rw [hL'_eq] at hBad
    have hlip := hBad.lipschitz_gradient (EuclideanSpace.single 0 1) 0 ()
    have hg : ∀ y, gradient (fun z ↦ f z θ ()) y = y + θ :=
      fun y ↦ (hasGradientAt_remCex y θ).gradient
    rw [hg, hg, add_sub_add_right_eq_sub, sub_zero, PiLp.norm_single, norm_one] at hlip; linarith
  · intro θ hθ hBad; rw [hL'_eq] at hBad
    have hlip := hBad.lipschitz_gradient (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 ()
    rw [gradient_optDerSampleObj hObj hθ 1 (), gradient_optDerSampleObj hObj hθ 0 (),
      hHxx, hHxt, mul_one, mul_zero, add_sub_add_right_eq_sub, sub_zero,
      show ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 by
        rw [Matrix.frobenius_norm_one, Fintype.card_fin]; norm_num] at hlip
    linarith

end Counterexample

/-! ### 3. Remark 2.3 Sublinear and Interpolation Regimes -/

section RemarkStepSize

private lemma harmonic_shift_jacobian_sq_le {d m : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
    {M L μ σ : ℝ} {μΩ : Measure Ω} {P : Measure Ξ}
    [IsProbabilityMeasure μΩ] [IsProbabilityMeasure P]
    {x₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {η : ℕ → ℝ} {ξ : ℕ → Ω → Ξ}
    (hd : 0 < d) (hObj : IsParametricSgdObj Θ f M L μ)
    (hNoise : IsParametricSgdNoise Θ f μΩ P ξ σ)
    (hx₀ : DifferentiableOn ℝ x₀ Θ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    (k₀ : ℕ) (hη_nn : ∀ k, 0 ≤ η k) (hη_shift : ∀ j : ℕ, η (k₀ + j) = harmonicStepSize μ L j)
    {R : ℝ} (hR_nn : 0 ≤ R)
    (hR : ∀ j : ℕ, ∀ ω : Ω, ‖sgdIterJacobian f x₀ η ξ (k₀ + j) θ ω‖ ≤ R) (j : ℕ) :
    ∫ ω, ‖sgdIterJacobian f x₀ η ξ (k₀ + j) θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ ≤
      (16 * (L / μ) ^ 2 * inexactSgdRmsError μΩ
            (fun n ω ↦ sgdIterJacobian f x₀ η ξ n θ ω) (optSolJacobian f P θ) k₀ ^ 2 +
          2 / μ ^ 2 * (5 * ((M * (1 + R)) ^ 2 * (32 * σ ^ 2 / μ ^ 2 +
              (16 * (L / μ) ^ 2 * inexactSgdRmsError μΩ
                (fun n ω ↦ sgdIter f x₀ η ξ n θ ω) (optSol f P θ) k₀ ^ 2 + 4 * σ ^ 2 / L ^ 2))) +
            8 * σ ^ 2)) *
        (Real.log ((j : ℝ) + 8 * (L / μ) ^ 2) ^ 2 / ((j : ℝ) + 8 * (L / μ) ^ 2)) := by
  have : Nonempty Ξ := nonempty_of_prob P
  have hμ := hObj.μ_pos; have hL := hObj.L_pos; have hμL := hObj.le_smooth hd ⟨θ, hθ⟩
  have hκ1 : 1 ≤ L / μ := (one_le_div hμ).mpr hμL
  have hη_step4 : ∀ i, 4 * L ^ 2 * η (k₀ + i) ≤ μ := fun i ↦ by
    rw [hη_shift i, harmonicStepSize_def, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [show (0 : ℝ) ≤ μ ^ 2 * (i : ℝ) by positivity, hμ]
  let DxState : ℕ → ℝ := fun n ↦
    inexactSgdRmsError μΩ (fun n' ω ↦ sgdIter f x₀ η ξ n' θ ω) (optSol f P θ) n
  let DxStateS : ℕ → ℝ := fun i ↦ DxState (k₀ + i)
  have hDxStateS_rec : ∀ i, DxStateS (i + 1) ^ 2 ≤
      (1 - μ * harmonicStepSize μ L i) * DxStateS i ^ 2 +
        4 * harmonicStepSize μ L i ^ 2 * σ ^ 2 := fun i ↦ by
    have h := sgdIter_rmsError_succ_sq_le (x₀ := x₀) hObj hNoise hθ (hη_nn (k₀ + i)) (hη_step4 i)
    rw [hη_shift i] at h; dsimp only [DxStateS, DxState]
    rwa [show k₀ + (i + 1) = k₀ + i + 1 by omega]
  have hDxStateS_le := convergence_one_over_k_x_all hμ hμL hDxStateS_rec
  let C := M * (1 + R); have hC_nn : 0 ≤ C := mul_nonneg hObj.M_nonneg (by linarith)
  let A₀ := 16 * (L / μ) ^ 2 * DxState k₀ ^ 2 + 4 * σ ^ 2 / L ^ 2; let B₀ := 32 * σ ^ 2 / μ ^ 2
  have hA₀_nn : 0 ≤ A₀ := by positivity
  have hB₀_nn : 0 ≤ B₀ := by positivity
  let u := 8 * (L / μ) ^ 2
  let B_tail : ℕ → ℝ := fun i ↦ C * Real.sqrt ((A₀ + B₀ * Real.log ((i : ℝ) + u)) / ((i : ℝ) + u))
  have hB_tail_nn : ∀ i, 0 ≤ B_tail i := fun i ↦ mul_nonneg hC_nn (Real.sqrt_nonneg _)
  have hB_tail_anti : Antitone B_tail := fun i₁ i₂ hi ↦
    mul_le_mul_of_nonneg_left (antitone_sqrt_add_mul_log_div hκ1 hA₀_nn hB₀_nn hi) hC_nn
  let errSq : ℕ → ℝ := fun n ↦ ∫ ω, ‖derSgdError f P x₀ η ξ θ (n + 1) ω‖ ^ 2 ∂μΩ
  let preSum : ℝ := ∑ i ∈ Finset.range k₀, Real.sqrt (errSq i)
  have hpre_nn : 0 ≤ preSum := Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  let B : ℕ → ℝ := fun n ↦ if n < k₀ then B_tail 0 + preSum else B_tail (n - k₀)
  have hB_nn : ∀ n, 0 ≤ B n := fun n ↦ by
    dsimp [B]; split_ifs
    · exact add_nonneg (hB_tail_nn 0) hpre_nn
    · exact hB_tail_nn _
  have hB_anti : Antitone B := fun n₁ n₂ hle ↦ by
    dsimp [B]; split_ifs with h2 h1 h1
    · exact le_rfl
    · omega
    · exact (hB_tail_anti (Nat.zero_le _)).trans (le_add_of_nonneg_right hpre_nn)
    · exact hB_tail_anti (Nat.sub_le_sub_right hle k₀)
  have hB_lp : ∀ n, MeasureTheory.MemLp (derSgdError f P x₀ η ξ θ (n + 1)) 2 μΩ :=
    fun n ↦ memLp_two_derSgdError_succ hObj hNoise hx₀ hθ n (fun i _ ↦ hη_nn i)
  have hInside_nn : ∀ i : ℕ, 0 ≤ (A₀ + B₀ * Real.log ((i : ℝ) + u)) / ((i : ℝ) + u) := fun i ↦ by
    have hi1 : 1 ≤ (i : ℝ) + u := by dsimp [u]; nlinarith [Nat.cast_nonneg (α := ℝ) i]
    exact div_nonneg (add_nonneg hA₀_nn (mul_nonneg hB₀_nn (Real.log_nonneg hi1))) (by linarith)
  have hB_sq : ∀ n, ∫ ω, ‖derSgdError f P x₀ η ξ θ (n + 1) ω‖ ^ 2 ∂μΩ ≤ B n ^ 2 := fun n ↦ by
    dsimp [B]; split_ifs with hn
    · have hle : Real.sqrt (errSq n) ≤ B_tail 0 + preSum := le_add_of_nonneg_of_le (hB_tail_nn 0)
        (Finset.single_le_sum (fun i _ ↦ Real.sqrt_nonneg (errSq i)) (Finset.mem_range.mpr hn))
      calc errSq n = Real.sqrt (errSq n) ^ 2 :=
            (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
        _ ≤ (B_tail 0 + preSum) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    · have hnk : k₀ + (n - k₀) = n := Nat.add_sub_of_le (le_of_not_gt hn)
      have h1 := integral_norm_derSgdError_succ_sq_le_of_bound hObj hNoise hx₀ hθ (hR (n - k₀))
      rw [hnk] at h1
      have h2 := hDxStateS_le (n - k₀)
      rw [show DxStateS (n - k₀) = DxState n by dsimp [DxStateS]; rw [hnk]] at h2
      rw [show B_tail (n - k₀) ^ 2 = C ^ 2 * ((A₀ + B₀ *
          Real.log (((n - k₀ : ℕ) : ℝ) + u)) / (((n - k₀ : ℕ) : ℝ) + u)) by
        dsimp [B_tail]; rw [mul_pow, Real.sq_sqrt (hInside_nn (n - k₀))]]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg C))
  let D_S : ℕ → ℝ := fun i ↦
    inexactSgdRmsError μΩ (fun m ω ↦ sgdIterJacobian f x₀ η ξ m θ ω) (optSolJacobian f P θ) (k₀ + i)
  have hD_S_rec : ∀ i, D_S (i + 1) ^ 2 ≤
      (1 - μ * harmonicStepSize μ L i) * D_S i ^ 2 +
        2 * harmonicStepSize μ L i ^ 2 * (B_tail i ^ 2 + 2 * σ ^ 2) +
        2 * harmonicStepSize μ L i * B_tail i * D_S i := fun i ↦ by
    have h := sgdIterJacobian_rmsError_succ_sq_le hObj hNoise hx₀ hθ hB_nn hB_anti hB_lp hB_sq
      (hη_nn (k₀ + i)) (hη_step4 i)
    have hB_eq : B (k₀ + i) = B_tail i := by
      dsimp [B]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), Nat.add_sub_cancel_left]
    rw [hB_eq, hη_shift i] at h; dsimp only [D_S]; rwa [show k₀ + (i + 1) = k₀ + i + 1 by omega]
  have hB_tail_sq : ∀ i, B_tail i ^ 2 ≤
      (C ^ 2 * A₀ + C ^ 2 * B₀ * Real.log ((i : ℝ) + u)) / ((i : ℝ) + u) := fun i ↦ by
    dsimp [B_tail]; rw [mul_pow, Real.sq_sqrt (hInside_nn i)]; exact le_of_eq (by ring)
  have hmain := convergence_one_over_k_der_x_all hμ hμL (mul_nonneg (sq_nonneg C) hA₀_nn)
    (mul_nonneg (sq_nonneg C) hB₀_nn) hD_S_rec hB_tail_sq j
  dsimp only [D_S] at hmain; rw [inexactSgdRmsError_sq, Nat.add_zero] at hmain
  refine hmain.trans_eq ?_; ring

/-- Explicit sublinear derivative bound under Remark 2.3's harmonic schedule `η k = c / (k + u)`
when `0 < d`, `2 / μ ≤ c`, and `2 * c ^ 2 * L ^ 2 ≤ u`. -/
theorem remStepSize_sublinear_of_two_mul_sq_le {d m : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
    {M L μ σ : ℝ} {μΩ : Measure Ω} {P : Measure Ξ}
    [IsProbabilityMeasure μΩ] [IsProbabilityMeasure P]
    {x₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {η : ℕ → ℝ} {ξ : ℕ → Ω → Ξ}
    (hd : 0 < d) (hObj : IsParametricSgdObj Θ f M L μ)
    (hNoise : IsParametricSgdNoise Θ f μΩ P ξ σ)
    (hx₀ : DifferentiableOn ℝ x₀ Θ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    {c u : ℝ} (hc : 2 / μ ≤ c) (hu : 2 * c ^ 2 * L ^ 2 ≤ u)
    (hη : ∀ k : ℕ, η k = c / ((k : ℝ) + u)) (k : ℕ) :
    ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ ≤
      let μ' := 2 / c; let κ' := Real.sqrt (u / 8); let L' := μ' * κ'
      let R := max ‖jacobianMatrix x₀ θ‖ (2 * Real.sqrt m * (κ' + 1) ^ 2); let C := M * (1 + R)
      let A := C ^ 2 * (16 * κ' ^ 2 * ‖x₀ θ - optSol f P θ‖ ^ 2 + 4 * σ ^ 2 / L' ^ 2)
      let B := C ^ 2 * (32 * σ ^ 2 / μ' ^ 2)
      (16 * κ' ^ 2 * ‖jacobianMatrix x₀ θ - optSolJacobian f P θ‖ ^ 2 +
          2 / μ' ^ 2 * (5 * (B + A) + 8 * σ ^ 2)) *
        (Real.log ((k : ℝ) + u) ^ 2 / ((k : ℝ) + u)) := by
  have hc_pos : 0 < c := lt_of_lt_of_le (div_pos zero_lt_two hObj.μ_pos) hc
  have hμ'_pos : 0 < 2 / c := div_pos zero_lt_two hc_pos
  have hObj' := hObj.mono_constants le_rfl
    (le_mul_sqrt_div_eight_of_two_mul_sq_le hc_pos hObj.L_nonneg hu) hμ'_pos
    ((div_le_iff₀ hc_pos).mpr ((div_le_iff₀' hObj.μ_pos).mp hc))
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity [hObj.L_pos]) hu
  have hη' : ∀ j : ℕ, η (0 + j) = harmonicStepSize (2 / c) (2 / c * Real.sqrt (u / 8)) j :=
    fun j ↦ by rw [zero_add, hη j, harmonicStepSize_two_div_mul_sqrt_div_eight hc_pos hu_pos.le j]
  have hη_nn : ∀ j, 0 ≤ η j := fun j ↦ by
    rw [hη j]; exact div_nonneg hc_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hη_le : ∀ j, η j ≤ (2 / c) / (2 / c * Real.sqrt (u / 8)) ^ 2 := fun j ↦ by
    have h0 := hη' j; rw [zero_add, harmonicStepSize_def] at h0; rw [h0]
    rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hObj'.L_pos)]
    nlinarith [show (0 : ℝ) ≤ (2 / c) ^ 2 * (j : ℝ) by positivity, hμ'_pos]
  have hbase := harmonic_shift_jacobian_sq_le hd hObj' hNoise hx₀ hθ 0 hη_nn hη'
    ((norm_nonneg _).trans (le_max_left _ _))
    (fun j ω ↦ by rw [zero_add]; exact norm_sgdIterJacobian_le hObj' hx₀ η ξ hη_nn hη_le hθ j ω) k
  have hκ'_eq : (2 / c * Real.sqrt (u / 8)) / (2 / c) = Real.sqrt (u / 8) := by
    have h0 : (2 : ℝ) / c ≠ 0 := hμ'_pos.ne'; field_simp
  have h8_eq : 8 * ((2 / c * Real.sqrt (u / 8)) / (2 / c)) ^ 2 = u := by
    rw [hκ'_eq, Real.sq_sqrt (div_nonneg hu_pos.le (by norm_num))]; ring
  have hD0 : inexactSgdRmsError μΩ (fun n ω ↦ sgdIterJacobian f x₀ η ξ n θ ω)
      (optSolJacobian f P θ) 0 ^ 2 = ‖jacobianMatrix x₀ θ - optSolJacobian f P θ‖ ^ 2 := by
    rw [inexactSgdRmsError_sq]; simp
  have hDx0 : inexactSgdRmsError μΩ (fun n ω ↦ sgdIter f x₀ η ξ n θ ω) (optSol f P θ) 0 ^ 2 =
      ‖x₀ θ - optSol f P θ‖ ^ 2 := by rw [inexactSgdRmsError_sq]; simp
  rw [zero_add, hD0, hDx0, h8_eq, hκ'_eq] at hbase; refine hbase.trans_eq ?_; ring

/-- Asymptotic `O(log(k + u)^2 / (k + u))` derivative convergence rate under Remark 2.3's
harmonic schedule `η k = c / (k + u)` when `0 < d`, `2 / μ ≤ c`, and `2 * c ^ 2 * L ^ 2 ≤ u`. -/
theorem remStepSize_sublinear_of_two_mul_sq_le_isBigO {d m : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
    {M L μ σ : ℝ} {μΩ : Measure Ω} {P : Measure Ξ}
    [IsProbabilityMeasure μΩ] [IsProbabilityMeasure P]
    {x₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {η : ℕ → ℝ} {ξ : ℕ → Ω → Ξ}
    (hd : 0 < d) (hObj : IsParametricSgdObj Θ f M L μ)
    (hNoise : IsParametricSgdNoise Θ f μΩ P ξ σ)
    (hx₀ : DifferentiableOn ℝ x₀ Θ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    {c u : ℝ} (hc : 2 / μ ≤ c) (hu : 2 * c ^ 2 * L ^ 2 ≤ u)
    (hη : ∀ k : ℕ, η k = c / ((k : ℝ) + u)) :
    Asymptotics.IsBigO Filter.atTop
      (fun k : ℕ ↦ ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ)
      (fun k : ℕ ↦ Real.log ((k : ℝ) + u) ^ 2 / ((k : ℝ) + u)) := by
  have hc_pos : 0 < c := lt_of_lt_of_le (div_pos zero_lt_two hObj.μ_pos) hc
  have hL_pos := hObj.L_pos; have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu
  let μ' := 2 / c; let κ' := Real.sqrt (u / 8); let L' := μ' * κ'
  let R := max ‖jacobianMatrix x₀ θ‖ (2 * Real.sqrt m * (κ' + 1) ^ 2); let C := M * (1 + R)
  let A := C ^ 2 * (16 * κ' ^ 2 * ‖x₀ θ - optSol f P θ‖ ^ 2 + 4 * σ ^ 2 / L' ^ 2)
  let B := C ^ 2 * (32 * σ ^ 2 / μ' ^ 2)
  refine Asymptotics.IsBigO.of_bound
    (16 * κ' ^ 2 * ‖jacobianMatrix x₀ θ - optSolJacobian f P θ‖ ^ 2 +
      2 / μ' ^ 2 * (5 * (B + A) + 8 * σ ^ 2)) ?_
  filter_upwards with k
  have hden : 0 < (k : ℝ) + u := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hden.le)]
  exact remStepSize_sublinear_of_two_mul_sq_le hd hObj hNoise hx₀ hθ hc hu hη k

private lemma norm_augIterMatrix_sgdIterJacobian_step_le {d m : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
    {M L μ : ℝ} (hObj : IsParametricSgdObj Θ f M L μ)
    {x₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    (hx₀ : DifferentiableOn ℝ x₀ Θ) (η : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (hd : 0 < d)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) {k : ℕ} (hη_nn : 0 ≤ η k)
    (hη_le : η k ≤ μ / L ^ 2) (ω : Ω) {C : ℝ}
    (hC : (2 * Real.sqrt m * (L / μ + 1) ^ 2) ^ 2 ≤ C)
    (hDk : ‖augIterMatrix (sgdIterJacobian f x₀ η ξ k θ ω)‖ ^ 2 ≤ C) :
    ‖augIterMatrix (sgdIterJacobian f x₀ η ξ (k + 1) θ ω)‖ ^ 2 ≤ C := by
  let : Nonempty Ξ := ⟨ξ 0 ω⟩
  have hLpos := hObj.L_pos; have hμpos := hObj.μ_pos
  set κ := L / μ; set δ := 2 * Real.sqrt m * (κ + 1)
  set Ak := sgdIterJacobian f x₀ η ξ k θ ω; set Dk := augIterMatrix Ak
  set xk := sgdIter f x₀ η ξ k θ ω; set ξk := ξ (k + 1) ω; set Jk := augBlockJacobian f xk θ ξk
  have hsucc := augIterMatrix_sgdIterJacobian_succ hObj hx₀ η ξ k hθ ω
  have hJD : ‖Jk * Dk‖ ≤ L * ‖Dk‖ := (frobenius_norm_mul_le_toEuclideanCLM Jk Dk).trans
    (mul_le_mul_of_nonneg_right (hObj.norm_toEuclideanCLM_augBlockJacobian_le xk hθ ξk)
      (norm_nonneg Dk))
  by_cases hbig : δ ≤ ‖Dk‖
  · have hstep_sq : η k ^ 2 * L ^ 2 ≤ η k * μ := by
      have h1 : η k * L ^ 2 ≤ μ := (le_div_iff₀ (sq_pos_of_pos hLpos)).mp hη_le
      nlinarith [mul_le_mul_of_nonneg_left h1 hη_nn]
    have hinner_s : ⟪Dk, η k • (Jk * Dk)⟫_ℝ = η k * ⟪Dk, Jk * Dk⟫_ℝ := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [smul_eq_mul]; ring
    have hdecr : ‖augIterMatrix (sgdIterJacobian f x₀ η ξ (k + 1) θ ω)‖ ^ 2 - ‖Dk‖ ^ 2 ≤
        -2 * η k * ⟪Dk, Jk * Dk⟫_ℝ + η k * μ * ‖Dk‖ ^ 2 := by
      rw [hsucc, norm_sub_sq_real, hinner_s, norm_smul, Real.norm_of_nonneg hη_nn, mul_pow]
      have hJD_sq : ‖Jk * Dk‖ ^ 2 ≤ L ^ 2 * ‖Dk‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hJD 2
      linarith [mul_le_mul_of_nonneg_left hJD_sq (sq_nonneg (η k)),
        mul_le_mul_of_nonneg_right hstep_sq (sq_nonneg ‖Dk‖)]
    have hinner_split : ⟪Dk, Jk * Dk⟫_ℝ =
        ⟪Ak, paramHessianXX f xk θ ξk * Ak⟫_ℝ + ⟪Ak, paramHessianXTheta f xk θ ξk⟫_ℝ := by
      have hprod := augBlockJacobian_mul_augIterMatrix f xk θ ξk Ak
      rw [Matrix.frobenius_real_inner_eq_sum_mul, Fintype.sum_sum_type]
      have hbot : ∑ i : Fin m, ∑ j : Fin m, Dk (Sum.inr i) j * (Jk * Dk) (Sum.inr i) j = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
          rw [hprod]; change Dk (Sum.inr i) j * (0 : Matrix (Fin m) (Fin m) ℝ) i j = 0; simp
      have htop : ∑ i : Fin d, ∑ j : Fin m, Dk (Sum.inl i) j * (Jk * Dk) (Sum.inl i) j =
          ⟪Ak, paramHessianXX f xk θ ξk * Ak + paramHessianXTheta f xk θ ξk⟫_ℝ := by
        rw [Matrix.frobenius_real_inner_eq_sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          dsimp [Dk]; rw [hprod, augIterMatrix_inl]; rfl
      rw [htop, hbot, add_zero, inner_add_right]
    have hcs : -Real.sqrt m * L * ‖Ak‖ ≤ ⟪Ak, paramHessianXTheta f xk θ ξk⟫_ℝ := by
      linarith [(abs_le.mp (abs_real_inner_le_norm Ak (paramHessianXTheta f xk θ ξk))).1,
        mul_le_mul_of_nonneg_left (hObj.frobenius_paramHessianXTheta_le xk hθ ξk) (norm_nonneg Ak)]
    have hquad_pos : 0 ≤ ‖Dk‖ ^ 2 - 2 * (m : ℝ) - 2 * Real.sqrt m * κ * ‖Dk‖ := by
      set s := Real.sqrt m; set u := ‖Dk‖ - 2 * s * (κ + 1)
      have hs_sq : s ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
      have hs_nn : 0 ≤ s := Real.sqrt_nonneg m
      have hκ_nn : 0 ≤ κ := (div_pos hLpos hμpos).le
      have hu_nn : 0 ≤ u := sub_nonneg.mpr hbig
      rw [← hs_sq, show ‖Dk‖ = 2 * s * (κ + 1) + u by ring,
        show (2 * s * (κ + 1) + u) ^ 2 - 2 * s ^ 2 - 2 * s * κ * (2 * s * (κ + 1) + u) =
          4 * s ^ 2 * κ + 2 * s ^ 2 + 2 * s * κ * u + 4 * s * u + u ^ 2 by ring]
      positivity
    have hinner_ge : (μ / 2) * ‖Dk‖ ^ 2 ≤ ⟪Dk, Jk * Dk⟫_ℝ := by
      have hL_eq : L = μ * κ := by dsimp [κ]; field_simp [hμpos.ne']
      have hpd := hObj.frobenius_inner_paramHessianXX_mul_ge xk hθ ξk Ak
      have hAk_sq : ‖Ak‖ ^ 2 = ‖Dk‖ ^ 2 - (m : ℝ) := by linarith [augIterMatrix_norm_sq Ak]
      have hprod : Real.sqrt m * L * ‖Ak‖ ≤ Real.sqrt m * L * ‖Dk‖ :=
        mul_le_mul_of_nonneg_left (norm_le_augIterMatrix Ak) (by positivity)
      have hstep1 : μ * (‖Dk‖ ^ 2 - m) - Real.sqrt m * L * ‖Dk‖ ≤ ⟪Dk, Jk * Dk⟫_ℝ := by
        rw [← hAk_sq] at *; linarith
      rw [show μ * (‖Dk‖ ^ 2 - m) - Real.sqrt m * L * ‖Dk‖ = (μ / 2) * ‖Dk‖ ^ 2 +
          (μ / 2) * (‖Dk‖ ^ 2 - 2 * (m : ℝ) - 2 * Real.sqrt m * κ * ‖Dk‖) by
        rw [hL_eq]; ring] at hstep1
      linarith [mul_nonneg (by positivity : 0 ≤ μ / 2) hquad_pos]
    linarith [mul_le_mul_of_nonneg_left hinner_ge (mul_nonneg zero_le_two hη_nn), hdecr, hDk]
  · have hsmall : ‖Dk‖ ≤ δ := le_of_not_ge hbig
    have hLη_le : 1 + L * η k ≤ κ + 1 := by
      have h1 : L * η k ≤ μ / L :=
        (mul_le_mul_of_nonneg_left hη_le hLpos.le).trans_eq (by field_simp [hLpos.ne'])
      have h2 : μ / L ≤ κ := ((div_le_one hLpos).mpr (hObj.le_smooth hd ⟨θ, hθ⟩)).trans
        (hObj.one_le_condNum hd ⟨θ, hθ⟩)
      dsimp [κ] at h2 ⊢; linarith
    have hnorm_succ : ‖augIterMatrix (sgdIterJacobian f x₀ η ξ (k + 1) θ ω)‖ ≤ δ * (κ + 1) := by
      rw [hsucc]
      calc ‖Dk - η k • (Jk * Dk)‖ ≤ ‖Dk‖ + ‖η k • (Jk * Dk)‖ := norm_sub_le _ _
        _ = ‖Dk‖ + η k * ‖Jk * Dk‖ := by rw [norm_smul, Real.norm_of_nonneg hη_nn]
        _ ≤ ‖Dk‖ * (1 + L * η k) := by nlinarith
        _ ≤ δ * (κ + 1) := mul_le_mul hsmall hLη_le (by positivity) (by positivity)
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_succ 2).trans
      ((by dsimp [δ, κ]; ring : (δ * (κ + 1)) ^ 2 = (2 * Real.sqrt m * (L / μ + 1) ^ 2) ^ 2) ▸ hC)

private lemma exists_norm_sgdIterJacobian_add_le {d m : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
    {M L μ : ℝ} (hObj : IsParametricSgdObj Θ f M L μ)
    {x₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    (hx₀ : DifferentiableOn ℝ x₀ Θ) (η : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (hd : 0 < d)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (k₀ : ℕ)
    (hη_nn : ∀ k, 0 ≤ η k) (hη_le : ∀ j, η (k₀ + j) ≤ μ / L ^ 2) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ j : ℕ, ∀ ω : Ω, ‖sgdIterJacobian f x₀ η ξ (k₀ + j) θ ω‖ ≤ R := by
  obtain ⟨R₀, _, hR₀⟩ := exists_norm_sgdIterJacobian_le hObj hx₀ η ξ k₀ (fun i _ ↦ hη_nn i) hθ
  let C := max (R₀ ^ 2 + m) ((2 * Real.sqrt m * (L / μ + 1) ^ 2) ^ 2)
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun j ω ↦ ?_⟩
  have haug : ‖augIterMatrix (sgdIterJacobian f x₀ η ξ (k₀ + j) θ ω)‖ ^ 2 ≤ C := by
    induction j with
    | zero =>
      rw [Nat.add_zero, augIterMatrix_norm_sq]
      linarith [pow_le_pow_left₀ (norm_nonneg _) (hR₀ ω) 2,
        le_max_left (R₀ ^ 2 + (m : ℝ)) ((2 * Real.sqrt m * (L / μ + 1) ^ 2) ^ 2)]
    | succ j ih =>
      rw [← Nat.add_assoc]
      exact norm_augIterMatrix_sgdIterJacobian_step_le hObj hx₀ η ξ hd hθ (hη_nn (k₀ + j))
        (hη_le j) ω (le_max_right _ _) ih
  exact (norm_le_augIterMatrix _).trans (Real.le_sqrt_of_sq_le haug)

/-- Repaired full Remark 2.3: for any `c ≥ 2 / μ`, `u > 0`, and
`η k = c / (k + u)`, the mean-squared Jacobian error satisfies `O(log(k + u)^2 / (k + u))`. -/
theorem remStepSize_sublinear {d m : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
    {M L μ σ : ℝ} {μΩ : Measure Ω} {P : Measure Ξ}
    [IsProbabilityMeasure μΩ] [IsProbabilityMeasure P]
    {x₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {η : ℕ → ℝ} {ξ : ℕ → Ω → Ξ}
    (hObj : IsParametricSgdObj Θ f M L μ) (hNoise : IsParametricSgdNoise Θ f μΩ P ξ σ)
    (hx₀ : DifferentiableOn ℝ x₀ Θ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    {c u : ℝ} (hc : 2 / μ ≤ c) (hu : 0 < u) (hη : ∀ k : ℕ, η k = c / ((k : ℝ) + u)) :
    Asymptotics.IsBigO Filter.atTop
      (fun k : ℕ ↦ ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ)
      (fun k : ℕ ↦ Real.log ((k : ℝ) + u) ^ 2 / ((k : ℝ) + u)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [show (fun k : ℕ ↦ ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ) =
      0 from funext fun k ↦ by
        simp [Subsingleton.elim (sgdIterJacobian f x₀ η ξ k θ _) (optSolJacobian f P θ)]]
    exact Asymptotics.isBigO_zero _ _
  · have hc_pos : 0 < c := lt_of_lt_of_le (div_pos zero_lt_two hObj.μ_pos) hc
    have hμ'_pos : 0 < 2 / c := div_pos zero_lt_two hc_pos
    obtain ⟨k₀, hk₀⟩ := exists_nat_ge (2 * c ^ 2 * L ^ 2 - u); let v : ℝ := (k₀ : ℝ) + u
    have hv : 2 * c ^ 2 * L ^ 2 ≤ v := by dsimp [v]; linarith
    have hv_pos : 0 < v := by dsimp [v]; linarith [Nat.cast_nonneg (α := ℝ) k₀]
    let μ' := 2 / c; let L' := μ' * Real.sqrt (v / 8)
    have hObj' := hObj.mono_constants le_rfl
      (le_mul_sqrt_div_eight_of_two_mul_sq_le hc_pos hObj.L_nonneg hv) hμ'_pos
      ((div_le_iff₀ hc_pos).mpr ((div_le_iff₀' hObj.μ_pos).mp hc))
    have h8_eq : 8 * (L' / μ') ^ 2 = v := by
      have h0 : μ' ≠ 0 := hμ'_pos.ne'
      dsimp [L']; rw [mul_div_cancel_left₀ _ h0, Real.sq_sqrt (div_nonneg hv_pos.le (by norm_num))]
      ring
    have hη_nn : ∀ k, 0 ≤ η k := fun k ↦ by rw [hη k]; positivity [Nat.cast_nonneg (α := ℝ) k]
    have hη_shift : ∀ j : ℕ, η (k₀ + j) = harmonicStepSize μ' L' j := fun j ↦ by
      rw [hη (k₀ + j), harmonicStepSize_two_div_mul_sqrt_div_eight hc_pos hv_pos.le j]
      dsimp [v]; push_cast; ring_nf
    have hη_le' : ∀ j : ℕ, η (k₀ + j) ≤ μ' / L' ^ 2 := fun j ↦ by
      rw [hη_shift j, harmonicStepSize_def,
        div_le_div_iff₀ (by positivity) (sq_pos_of_pos hObj'.L_pos)]
      nlinarith [show (0 : ℝ) ≤ μ' ^ 2 * (j : ℝ) by positivity, hμ'_pos]
    obtain ⟨R, hR_nn, hR⟩ := exists_norm_sgdIterJacobian_add_le hObj' hx₀ η ξ hd hθ k₀ hη_nn hη_le'
    let C_O := 16 * (L' / μ') ^ 2 * inexactSgdRmsError μΩ
        (fun n ω ↦ sgdIterJacobian f x₀ η ξ n θ ω) (optSolJacobian f P θ) k₀ ^ 2 +
      2 / μ' ^ 2 * (5 * ((M * (1 + R)) ^ 2 * (32 * σ ^ 2 / μ' ^ 2 +
        (16 * (L' / μ') ^ 2 * inexactSgdRmsError μΩ
          (fun n ω ↦ sgdIter f x₀ η ξ n θ ω) (optSol f P θ) k₀ ^ 2 + 4 * σ ^ 2 / L' ^ 2))) +
        8 * σ ^ 2)
    refine Asymptotics.IsBigO.of_bound C_O (Filter.eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩)
    have hbase := harmonic_shift_jacobian_sq_le hd hObj' hNoise hx₀ hθ k₀ hη_nn hη_shift
      hR_nn hR (k - k₀)
    have hshift : ((k - k₀ : ℕ) : ℝ) + 8 * (L' / μ') ^ 2 = (k : ℝ) + u := by
      rw [h8_eq]; dsimp [v]; rw [Nat.cast_sub hk]; ring
    rw [hshift, Nat.add_sub_of_le hk] at hbase
    have hden : 0 < (k : ℝ) + u := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hden.le)]
    exact hbase

/-- Sharper exponential convergence rate `O(k (1 - μ η / 2)^k)` in the interpolation regime
(`σ = 0`) for any constant step size `0 < ηConst ≤ μ / (4 * L ^ 2)`. -/
theorem remStepSize_interpolation_sharp {d m : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
    {M L μ : ℝ} {μΩ : Measure Ω} {P : Measure Ξ}
    [IsProbabilityMeasure μΩ] [IsProbabilityMeasure P]
    {x₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {η : ℕ → ℝ} {ξ : ℕ → Ω → Ξ}
    (hObj : IsParametricSgdObj Θ f M L μ) (hNoise : IsParametricSgdNoise Θ f μΩ P ξ 0)
    (hx₀ : DifferentiableOn ℝ x₀ Θ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    {ηConst : ℝ} (hη_pos : 0 < ηConst) (hη_le : ηConst ≤ μ / (4 * L ^ 2))
    (hη : ∀ k : ℕ, η k = ηConst) :
    Asymptotics.IsBigO Filter.atTop
      (fun k : ℕ ↦ ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ)
      (fun k : ℕ ↦ (k : ℝ) * (1 - μ * ηConst / 2) ^ k) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [show (fun k : ℕ ↦ ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ) =
      0 from funext fun k ↦ by
        simp [Subsingleton.elim (sgdIterJacobian f x₀ η ξ k θ _) (optSolJacobian f P θ)]]
    exact Asymptotics.isBigO_zero _ _
  · have : Nonempty Ξ := nonempty_of_prob P
    have hμ := hObj.μ_pos; have hL := hObj.L_pos; have hμL := hObj.le_smooth hd ⟨θ, hθ⟩
    have hη_lt : ηConst < 1 / (2 * μ) := by
      have h1 : μ / (4 * L ^ 2) ≤ μ / (4 * μ ^ 2) :=
        div_le_div_of_nonneg_left hμ.le (by positivity) (by nlinarith)
      have h2 : μ / (4 * μ ^ 2) = 1 / (4 * μ) := by field_simp [hμ.ne']
      have h3 : 1 / (4 * μ) < 1 / (2 * μ) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      exact (hη_le.trans h1).trans_lt (h2.symm ▸ h3)
    let ρ := 1 - μ * ηConst / 2
    have hμη_lt : 2 * μ * ηConst < 1 := (lt_div_iff₀' (by positivity)).mp hη_lt
    have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
    have hρ_le1 : ρ ≤ 1 := by dsimp [ρ]; linarith [mul_nonneg hμ.le hη_pos.le]
    have hη_step4 : 4 * L ^ 2 * ηConst ≤ μ := (le_div_iff₀' (by positivity)).mp hη_le
    have hη_le_muL2 : ∀ k, η k ≤ μ / L ^ 2 := fun k ↦ by
      rw [hη k]
      exact hη_le.trans (div_le_div_of_nonneg_left hμ.le (by positivity)
        (by nlinarith [sq_nonneg L]))
    let R := max ‖jacobianMatrix x₀ θ‖ (2 * Real.sqrt m * (L / μ + 1) ^ 2); let C := M * (1 + R)
    have hR_nn : 0 ≤ R := (norm_nonneg _).trans (le_max_left _ _)
    have hC_nn : 0 ≤ C := mul_nonneg hObj.M_nonneg (by linarith)
    let B : ℕ → ℝ := fun k ↦ C * ‖x₀ θ - optSol f P θ‖ * (Real.sqrt ρ) ^ k
    have hB_nn : ∀ k, 0 ≤ B k := fun k ↦ by dsimp [B]; positivity
    have hB_anti : Antitone B := fun i j hij ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hρ_le1) hij)
      (mul_nonneg hC_nn (norm_nonneg _))
    have hB_lp : ∀ k, MeasureTheory.MemLp (derSgdError f P x₀ η ξ θ (k + 1)) 2 μΩ :=
      fun k ↦ memLp_two_derSgdError_succ hObj hNoise hx₀ hθ k (fun i _ ↦ hη i ▸ hη_pos.le)
    have hB_sq : ∀ k, ∫ ω, ‖derSgdError f P x₀ η ξ θ (k + 1) ω‖ ^ 2 ∂μΩ ≤ B k ^ 2 := fun k ↦ by
      have h1 := integral_norm_derSgdError_succ_sq_le_of_bound hObj hNoise hx₀ hθ
        (norm_sgdIterJacobian_le hObj hx₀ η ξ (fun i ↦ hη i ▸ hη_pos.le) hη_le_muL2 hθ k)
      have h2 := sgdIter_interpolation_sq_le (x₀ := x₀) hObj hNoise hθ hη_pos.le hη_step4 hη
        hρ_pos.le k
      rw [show B k ^ 2 = C ^ 2 * (‖x₀ θ - optSol f P θ‖ ^ 2 * ρ ^ k) by
        dsimp [B]; rw [mul_pow, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hρ_pos.le]
        ring]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg C))
    let D : ℕ → ℝ := fun k ↦
      inexactSgdRmsError μΩ (fun j ω ↦ sgdIterJacobian f x₀ η ξ j θ ω) (optSolJacobian f P θ) k
    have hrec : ∀ k, D (k + 1) ^ 2 ≤ (1 - μ * ηConst) * D k ^ 2 +
        2 * ηConst ^ 2 * B k ^ 2 + 2 * ηConst * B k * D k := fun k ↦ by
      have h := sgdIterJacobian_rmsError_succ_sq_le hObj hNoise hx₀ hθ hB_nn hB_anti hB_lp hB_sq
        (hη k ▸ hη_pos.le) (hη k ▸ hη_step4)
      rw [hη k] at h; simpa [D] using h
    have hB_le : ∀ k, B k ^ 2 ≤ (C ^ 2 * ‖x₀ θ - optSol f P θ‖ ^ 2) * ρ ^ k := fun k ↦ by
      dsimp [B]; rw [mul_pow, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hρ_pos.le]
    simpa only [D, inexactSgdRmsError_sq] using
      convergence_linear_der_x_isBigO hμ hη_pos hη_lt hrec hB_le

/-- Interpolation-regime convergence rate of Remark 2.3: for `σ = 0`
and constant step size `0 < ηConst ≤ μ / (4 * L ^ 2)`, setting `κ' := 1 / (4 * L * ηConst)`
yields `O(k (1 - 1 / (8 * κ'^2))^k)`. -/
theorem remStepSize_interpolation_kappaPrime {d m : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
    {M L μ : ℝ} {μΩ : Measure Ω} {P : Measure Ξ}
    [IsProbabilityMeasure μΩ] [IsProbabilityMeasure P]
    {x₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {η : ℕ → ℝ} {ξ : ℕ → Ω → Ξ}
    (hObj : IsParametricSgdObj Θ f M L μ) (hNoise : IsParametricSgdNoise Θ f μΩ P ξ 0)
    (hx₀ : DifferentiableOn ℝ x₀ Θ) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    {ηConst : ℝ} (hη_pos : 0 < ηConst) (hη_le : ηConst ≤ μ / (4 * L ^ 2))
    (hη : ∀ k : ℕ, η k = ηConst) :
    let κ' := 1 / (4 * L * ηConst)
    Asymptotics.IsBigO Filter.atTop
      (fun k : ℕ ↦ ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ)
      (fun k : ℕ ↦ (k : ℝ) * (1 - 1 / (8 * κ' ^ 2)) ^ k) := by
  have hL := hObj.L_pos; let μ' := 4 * L ^ 2 * ηConst
  have hObj' := hObj.mono_constants le_rfl le_rfl (by positivity : 0 < μ')
    ((le_div_iff₀' (by positivity : 0 < 4 * L ^ 2)).mp hη_le)
  have hη_le' : ηConst ≤ μ' / (4 * L ^ 2) := by
    dsimp [μ']; have h0 : L ≠ 0 := hL.ne'; field_simp; rfl
  have hrate : μ' * ηConst / 2 = 1 / (8 * (1 / (4 * L * ηConst)) ^ 2) := by
    have h0 : L ≠ 0 := hL.ne'; have h1 : ηConst ≠ 0 := hη_pos.ne'
    dsimp [μ']; field_simp; ring
  have hbase := remStepSize_interpolation_sharp hObj' hNoise hx₀ hθ hη_pos hη_le' hη
  dsimp only; rwa [← hrate]

end RemarkStepSize

/-! ### 4. Joint Non-Vacuity Witnesses on `d = 2, m = 2`, Open `Θ = Metric.ball 0 1` -/

section NonVacuityWitnesses

open scoped ENNReal

private noncomputable def bernoulliHalfMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private instance : IsProbabilityMeasure bernoulliHalfMeasure :=
  ⟨by simp [bernoulliHalfMeasure, ENNReal.inv_two_add_inv_two]⟩

private lemma integral_bernoulliHalf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : Bool → E) :
    ∫ b, g b ∂bernoulliHalfMeasure = (1 / 2 : ℝ) • g true + (1 / 2 : ℝ) • g false := by
  have hHalfNeTop : (2⁻¹ : ℝ≥0∞) ≠ ∞ := by simp
  simp only [bernoulliHalfMeasure]
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure hHalfNeTop)
      ((integrable_dirac (by simp)).smul_measure hHalfNeTop),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]

private noncomputable def nonQuadPhi (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖u‖ ^ 2 + (1 / 4 : ℝ) * (1 - Real.cos (u.ofLp 0))

private noncomputable def nonQuadGradPhi (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (2 : ℝ) • u + ((1 / 4 : ℝ) * Real.sin (u.ofLp 0)) • EuclideanSpace.single 0 1

private noncomputable def nonQuadSampleObj (w v : Bool → ℝ)
    (x θ : EuclideanSpace ℝ (Fin 2)) (b : Bool) : ℝ :=
  w b * nonQuadPhi (x - θ) + v b * x.ofLp 1

private lemma hasGradientAt_nonQuadPhi (u : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt nonQuadPhi (nonQuadGradPhi u) u := by
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  have hcos : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 4 : ℝ) * (1 - Real.cos (y.ofLp 0)))
      (((1 / 4 : ℝ) * Real.sin (u.ofLp 0)) • π₀) u := by
    refine (((hasFDerivAt_const (1 : ℝ) u).sub
      ((Real.hasDerivAt_cos (u.ofLp 0)).comp_hasFDerivAt u π₀.hasFDerivAt)).const_mul
        (1 / 4 : ℝ)).congr_fderiv ?_
    ext h; simp [π₀]; ring
  have hdual : 2 • innerSL ℝ u + ((1 / 4 : ℝ) * Real.sin (u.ofLp 0)) • π₀ =
      toDual ℝ (EuclideanSpace ℝ (Fin 2)) (nonQuadGradPhi u) := by
    ext h; simp [nonQuadGradPhi, π₀, EuclideanSpace.inner_single_left]
  exact hasGradientAt_iff_hasFDerivAt.mpr
    (hdual ▸ (hasStrictFDerivAt_norm_sq u).hasFDerivAt.add hcos)

private lemma paramGrad_nonQuadSampleObj (w v : Bool → ℝ)
    (x θ : EuclideanSpace ℝ (Fin 2)) (b : Bool) :
    paramGrad (nonQuadSampleObj w v) x θ b =
      w b • nonQuadGradPhi (x - θ) + v b • EuclideanSpace.single 1 1 := by
  have h1 := ((hasGradientAt_nonQuadPhi (x - θ)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const θ)).const_smul (w b)
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hdual : w b • (toDual ℝ (EuclideanSpace ℝ (Fin 2)) (nonQuadGradPhi (x - θ))).comp
      (ContinuousLinearMap.id ℝ _) + v b • π₁ =
      toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (w b • nonQuadGradPhi (x - θ) + v b • EuclideanSpace.single 1 1) := by
    ext h; simp [π₁, EuclideanSpace.inner_single_left]
  rw [paramGrad_def]
  exact (hasGradientAt_iff_hasFDerivAt.mpr
    (hdual ▸ h1.add ((π₁.hasFDerivAt (x := x)).const_smul (v b)))).gradient

private lemma strongConvexOn_nonQuadPhi : StrongConvexOn Set.univ (1 : ℝ) nonQuadPhi := by
  rw [strongConvexOn_iff_convex]
  let g₁ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t ^ 2 + (1 / 4 : ℝ) * (1 - Real.cos t)
  have hg₁_conv : ConvexOn ℝ Set.univ g₁ := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := fun t ↦ t + (1 / 4 : ℝ) * Real.sin t)
      (f'' := fun t ↦ 1 + (1 / 4 : ℝ) * Real.cos t) convex_univ
      (by fun_prop : Continuous g₁).continuousOn (fun t _ ↦ ?_) (fun t _ ↦ ?_) (fun t _ ↦ ?_)
    · convert (((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).add
        (((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).const_mul
          (1 / 4 : ℝ))).hasDerivWithinAt using 1; ring
    · convert ((hasDerivAt_id t).add
        ((Real.hasDerivAt_sin t).const_mul (1 / 4 : ℝ))).hasDerivWithinAt using 1; ext t; simp
    · linarith [Real.neg_one_le_cos t]
  let g₂ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t ^ 2
  have hg₂_conv : ConvexOn ℝ Set.univ g₂ := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := fun t ↦ t) (f'' := fun _ ↦ 1) convex_univ
      (by fun_prop : Continuous g₂).continuousOn (fun t _ ↦ ?_)
      (fun t _ ↦ (hasDerivAt_id t).hasDerivWithinAt) (fun _ _ ↦ by norm_num)
    convert ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).hasDerivWithinAt using 1; ring
  let π₀ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap
  let π₁ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap
  have heq : (fun u : EuclideanSpace ℝ (Fin 2) ↦ nonQuadPhi u - 1 / 2 * ‖u‖ ^ 2) =
      (g₁ ∘ π₀) + (g₂ ∘ π₁) := by
    ext u
    have hnorm : ‖u‖ ^ 2 = (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    dsimp [nonQuadPhi, g₁, g₂, π₀, π₁]; rw [hnorm]; ring
  rw [heq]; exact (hg₁_conv.comp_linearMap π₀).add (hg₂_conv.comp_linearMap π₁)

private lemma hasFDerivAt_nonQuadGradPhi (u : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt nonQuadGradPhi
      ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
        (((1 / 4 : ℝ) * Real.cos (u.ofLp 0)) •
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single 0 1))) u := by
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  have h1 := (hasFDerivAt_id (𝕜 := ℝ) u).const_smul (2 : ℝ)
  have hsin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 4 : ℝ) * Real.sin (y.ofLp 0))
      (((1 / 4 : ℝ) * Real.cos (u.ofLp 0)) • π₀) u := by
    refine (((Real.hasDerivAt_sin (u.ofLp 0)).comp_hasFDerivAt u π₀.hasFDerivAt).const_mul
      (1 / 4 : ℝ)).congr_fderiv ?_
    ext h'; simp [π₀]; ring
  refine (h1.add (hsin.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))).congr_fderiv ?_
  ext h'; simp [π₀, ContinuousLinearMap.smulRight_apply]

private lemma isParametricSgdObj_nonQuadSampleObj (w v : Bool → ℝ)
    (hw_lo : ∀ b, 1 ≤ w b) {W : ℝ} (hw_hi : ∀ b, w b ≤ W) (hW_pos : 0 < W) :
    IsParametricSgdObj (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (nonQuadSampleObj w v)
      (2 * W) (9 * W / 2) 1 := by
  let f := nonQuadSampleObj w v
  let Z := WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
  let fstL := WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
  let sndL := WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
  let Dsub : Z →L[ℝ] EuclideanSpace ℝ (Fin 2) := fstL - sndL
  have hDsub : ∀ q : Z, Dsub q = q.ofLp.1 - q.ofLp.2 := fun _ ↦ rfl
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hZgrad : ∀ (b : Bool) (z : Z),
      gradient (fun q : Z ↦ f q.ofLp.1 q.ofLp.2 b) z =
        WithLp.toLp 2 (w b • nonQuadGradPhi (z.ofLp.1 - z.ofLp.2) + v b • e₁,
          -(w b • nonQuadGradPhi (z.ofLp.1 - z.ofLp.2))) := fun b z ↦ by
    have h1 :=
      (((hasGradientAt_nonQuadPhi (Dsub z)).hasFDerivAt).comp z Dsub.hasFDerivAt).const_smul (w b)
    let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    have hdual : w b • (toDual ℝ _ (nonQuadGradPhi (Dsub z))).comp Dsub + v b • (π₁.comp fstL) =
        toDual ℝ Z (WithLp.toLp 2 (w b • nonQuadGradPhi (z.ofLp.1 - z.ofLp.2) + v b • e₁,
          -(w b • nonQuadGradPhi (z.ofLp.1 - z.ofLp.2)))) := by
      ext h; dsimp only [Z] at *; rw [toDual_apply_apply, WithLp.prod_inner_apply]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, toDual_apply_apply,
        inner_sub_right, hDsub, fstL, WithLp.fstL_apply]
      rw [inner_add_left, inner_neg_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, show ⟪e₁, h.ofLp.1⟫_ℝ = h.ofLp.1.ofLp 1 by
          simpa [e₁] using EuclideanSpace.inner_single_left (1 : Fin 2) (1 : ℝ) h.ofLp.1]
      change w b * (⟪nonQuadGradPhi (z.ofLp.1 - z.ofLp.2), h.ofLp.1⟫_ℝ -
          ⟪nonQuadGradPhi (z.ofLp.1 - z.ofLp.2), h.ofLp.2⟫_ℝ) + v b * h.ofLp.1.ofLp 1 = _
      ring
    exact (hasGradientAt_iff_hasFDerivAt.mpr
      (hdual ▸ h1.add (((π₁.comp fstL).hasFDerivAt (x := z)).const_smul (v b)))).gradient
  refine isParametricSgdObj_iff.mpr
    ⟨isOpen_ball, by positivity, by positivity, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    have hphi : ContDiff ℝ 2 nonQuadPhi :=
      (contDiff_norm_sq ℝ).add (contDiff_const.mul (contDiff_const.sub
        (Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)))
    exact ((contDiff_const.mul (hphi.comp Dsub.contDiff)).add
      (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp
        fstL.contDiff))).contDiffOn
  · intro x₁ x₂ θ₁ _ θ₂ _ b
    let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] Z :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
        ((w b • ContinuousLinearMap.id ℝ _).prod (-(w b • ContinuousLinearMap.id ℝ _)))
    have hL₁ : ∀ u, L₁ u = WithLp.toLp 2 (w b • u, -(w b • u)) := fun _ ↦ rfl
    let c₀ : Z := WithLp.toLp 2 (v b • e₁, 0)
    have hG_eq : (fun q : Z ↦ gradient (fun q' : Z ↦ f q'.ofLp.1 q'.ofLp.2 b) q) =
        fun q ↦ L₁ (nonQuadGradPhi (Dsub q)) + c₀ := by
      funext q; rw [hZgrad, hL₁, hDsub]
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
      rw [map_add]; ext <;> simp [c₀]
    let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun u ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ _ +
        (((1 / 4 : ℝ) * Real.cos (u.ofLp 0)) •
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight e₀)
    have hfd : ∀ z : Z, fderiv ℝ (fun q : Z ↦ gradient (fun q' : Z ↦ f q'.ofLp.1 q'.ofLp.2 b) q) z =
        L₁.comp ((T (Dsub z)).comp Dsub) := fun z ↦ by
      rw [hG_eq]; exact (((L₁.hasFDerivAt.comp z ((hasFDerivAt_nonQuadGradPhi (Dsub z)).comp z
        Dsub.hasFDerivAt))).add_const c₀).fderiv
    let Δz : Z := WithLp.toLp 2 (x₁ - x₂, θ₁ - θ₂)
    have hu : |(x₁ - θ₁).ofLp 0 - (x₂ - θ₂).ofLp 0| ≤ 2 * ‖Δz‖ := by
      rw [show |(x₁ - θ₁).ofLp 0 - (x₂ - θ₂).ofLp 0| = |((x₁ - x₂) - (θ₁ - θ₂)).ofLp 0| by
        simp [sub_eq_add_neg]; ring_nf]
      refine (PiLp.norm_apply_le ((x₁ - x₂) - (θ₁ - θ₂)) (0 : Fin 2)).trans
        ((norm_sub_le _ _).trans ?_)
      dsimp only [Δz]
      linarith [norm_fst_le_prod (x₁ - x₂) (θ₁ - θ₂), norm_snd_le_prod (x₁ - x₂) (θ₁ - θ₂)]
    have hentry : ∀ r c : Fin 2 ⊕ Fin 2,
        |(jointHessianMatrix f x₁ θ₁ b - jointHessianMatrix f x₂ θ₂ b) r c| ≤
          (W / 2) * ‖Δz‖ := fun r c ↦ by
      rw [Matrix.sub_apply, jointHessianMatrix_apply, jointHessianMatrix_apply, ← inner_sub_left,
        ← sub_apply]
      change |⟪(fderiv ℝ (fun q : Z ↦ gradient (fun q' : Z ↦ f q'.ofLp.1 q'.ofLp.2 b) q)
          (WithLp.toLp 2 (x₁, θ₁)) -
        fderiv ℝ (fun q : Z ↦ gradient (fun q' : Z ↦ f q'.ofLp.1 q'.ofLp.2 b) q)
          (WithLp.toLp 2 (x₂, θ₂))) (jointBasisVec c), jointBasisVec r⟫_ℝ| ≤ _
      rw [hfd, hfd]
      let α := (1 / 4 : ℝ) * (Real.cos (x₁.ofLp 0 - θ₁.ofLp 0) - Real.cos (x₂.ofLp 0 - θ₂.ofLp 0))
      let s := (Dsub (jointBasisVec c)).ofLp 0
      have hs : |s| ≤ 1 := by
        dsimp [s]; rw [hDsub]; cases c with
        | inl i => fin_cases i <;> simp
        | inr j => fin_cases j <;> simp
      have hvec : (L₁.comp ((T (Dsub (WithLp.toLp 2 (x₁, θ₁)))).comp Dsub) -
          L₁.comp ((T (Dsub (WithLp.toLp 2 (x₂, θ₂)))).comp Dsub)) (jointBasisVec c) =
          WithLp.toLp 2 ((w b * (α * s)) • e₀, -((w b * (α * s)) • e₀)) := by
        rw [sub_apply]
        change L₁ ((T (Dsub (WithLp.toLp 2 (x₁, θ₁)))) (Dsub (jointBasisVec c))) -
            L₁ ((T (Dsub (WithLp.toLp 2 (x₂, θ₂)))) (Dsub (jointBasisVec c))) = _
        rw [← map_sub]
        have hTdiff : T (Dsub (WithLp.toLp 2 (x₁, θ₁))) (Dsub (jointBasisVec c)) -
            T (Dsub (WithLp.toLp 2 (x₂, θ₂))) (Dsub (jointBasisVec c)) = (α * s) • e₀ := by
          ext i; simp only [T, add_apply, smul_apply, ContinuousLinearMap.id_apply,
            ContinuousLinearMap.smulRight_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, hDsub, α, s]
          fin_cases i
          · simp [e₀]; ring
          · simp [e₀]
        rw [hTdiff, hL₁, smul_smul]
      rw [hvec]
      have hinner_le : |⟪WithLp.toLp 2 ((w b * (α * s)) • e₀, -((w b * (α * s)) • e₀)),
          jointBasisVec r⟫_ℝ| ≤ |w b| * |α| * |s| := by
        cases r with
        | inl i =>
          fin_cases i
          · simp [jointBasisVec_inl, WithLp.prod_inner_apply, EuclideanSpace.inner_single_right, e₀,
              abs_mul, mul_assoc]
          · have h0 : |⟪WithLp.toLp 2 ((w b * (α * s)) • e₀, -((w b * (α * s)) • e₀)),
                jointBasisVec (Sum.inl 1)⟫_ℝ| = 0 := by
              simp [jointBasisVec_inl, WithLp.prod_inner_apply,
                EuclideanSpace.inner_single_right, e₀]
            exact le_trans (le_of_eq h0) (by positivity)
        | inr j =>
          fin_cases j
          · simp [jointBasisVec_inr, WithLp.prod_inner_apply, EuclideanSpace.inner_single_right, e₀,
              abs_mul, mul_assoc]
          · have h0 : |⟪WithLp.toLp 2 ((w b * (α * s)) • e₀, -((w b * (α * s)) • e₀)),
                jointBasisVec (Sum.inr 1)⟫_ℝ| = 0 := by
              simp [jointBasisVec_inr, WithLp.prod_inner_apply,
                EuclideanSpace.inner_single_right, e₀]
            exact le_trans (le_of_eq h0) (by positivity)
      have hα : |α| ≤ (1 / 4 : ℝ) * (2 * ‖Δz‖) := by
        dsimp [α]; rw [abs_mul, abs_of_pos (by norm_num)]
        exact mul_le_mul_of_nonneg_left ((Real.abs_cos_sub_cos_le _ _).trans hu) (by norm_num)
      have hwb : |w b| ≤ W := by rw [abs_of_nonneg (by linarith [hw_lo b])]; exact hw_hi b
      exact hinner_le.trans ((mul_le_mul (mul_le_mul hwb hα (abs_nonneg _) hW_pos.le) hs
        (abs_nonneg _) (by positivity)).trans_eq (by ring))
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_; rw [frobenius_norm_sq_eq_sum]
    calc ∑ r : Fin 2 ⊕ Fin 2, ∑ c : Fin 2 ⊕ Fin 2,
            ((jointHessianMatrix f x₁ θ₁ b - jointHessianMatrix f x₂ θ₂ b) r c) ^ 2
        ≤ ∑ _r : Fin 2 ⊕ Fin 2, ∑ _c : Fin 2 ⊕ Fin 2, ((W / 2) * ‖Δz‖) ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦ by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hentry r c) 2
      _ = (2 * W * ‖Δz‖) ^ 2 := by simp; ring
  · intro x₁ x₂ θ₁ _ θ₂ _ b
    rw [paramGrad_nonQuadSampleObj, paramGrad_nonQuadSampleObj,
      add_sub_add_right_eq_sub, ← smul_sub]
    let u₁ := x₁ - θ₁; let u₂ := x₂ - θ₂; let Δz : Z := WithLp.toLp 2 (x₁ - x₂, θ₁ - θ₂)
    have hgrad_diff : ‖nonQuadGradPhi u₁ - nonQuadGradPhi u₂‖ ≤ (9 / 4 : ℝ) * ‖u₁ - u₂‖ := by
      have hrew : nonQuadGradPhi u₁ - nonQuadGradPhi u₂ = (2 : ℝ) • (u₁ - u₂) +
          ((1 / 4 : ℝ) * (Real.sin (u₁.ofLp 0) - Real.sin (u₂.ofLp 0))) • e₀ := by
        ext i; simp only [nonQuadGradPhi, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, e₀]
        fin_cases i <;> simp <;> ring
      rw [hrew]
      have hsin : |Real.sin (u₁.ofLp 0) - Real.sin (u₂.ofLp 0)| ≤ ‖u₁ - u₂‖ :=
        (Real.abs_sin_sub_sin_le _ _).trans
          (by simpa using PiLp.norm_apply_le (u₁ - u₂) (0 : Fin 2))
      calc ‖(2 : ℝ) • (u₁ - u₂) +
              ((1 / 4 : ℝ) * (Real.sin (u₁.ofLp 0) - Real.sin (u₂.ofLp 0))) • e₀‖
          ≤ ‖(2 : ℝ) • (u₁ - u₂)‖ +
              ‖((1 / 4 : ℝ) * (Real.sin (u₁.ofLp 0) - Real.sin (u₂.ofLp 0))) • e₀‖ :=
            norm_add_le _ _
        _ = 2 * ‖u₁ - u₂‖ + (1 / 4 : ℝ) * |Real.sin (u₁.ofLp 0) - Real.sin (u₂.ofLp 0)| := by
            rw [norm_smul, norm_smul, show ‖e₀‖ = 1 by simp [e₀], mul_one,
              Real.norm_of_nonneg (by norm_num), Real.norm_eq_abs,
              abs_mul, abs_of_pos (by norm_num)]
        _ ≤ (9 / 4 : ℝ) * ‖u₁ - u₂‖ := by linarith
    have hu : ‖u₁ - u₂‖ ≤ 2 * ‖Δz‖ := by
      rw [show u₁ - u₂ = (x₁ - x₂) - (θ₁ - θ₂) by dsimp [u₁, u₂]; abel]
      refine (norm_sub_le _ _).trans ?_; dsimp only [Δz]
      linarith [norm_fst_le_prod (x₁ - x₂) (θ₁ - θ₂), norm_snd_le_prod (x₁ - x₂) (θ₁ - θ₂)]
    have hwb : ‖w b‖ ≤ W := by rw [Real.norm_of_nonneg (by linarith [hw_lo b])]; exact hw_hi b
    calc ‖w b • (nonQuadGradPhi u₁ - nonQuadGradPhi u₂)‖
        = ‖w b‖ * ‖nonQuadGradPhi u₁ - nonQuadGradPhi u₂‖ := norm_smul _ _
      _ ≤ W * ((9 / 4 : ℝ) * (2 * ‖Δz‖)) :=
          mul_le_mul hwb (hgrad_diff.trans (mul_le_mul_of_nonneg_left hu (by norm_num)))
            (norm_nonneg _) hW_pos.le
      _ = 9 * W / 2 * ‖Δz‖ := by ring
  · intro θ _ b
    have hshift : StrongConvexOn Set.univ (1 : ℝ) (fun x ↦ nonQuadPhi (x - θ)) := by
      refine ⟨convex_univ, fun x _ y _ a b' ha hb hab ↦ ?_⟩
      have hsc := strongConvexOn_nonQuadPhi.2 (mem_univ (x - θ)) (mem_univ (y - θ)) ha hb hab
      rw [show a • (x - θ) + b' • (y - θ) = (a • x + b' • y) - θ by
        calc a • (x - θ) + b' • (y - θ) = (a • x + b' • y) - (a + b') • θ := by module
          _ = (a • x + b' • y) - θ := by rw [hab, one_smul],
        show (x - θ) - (y - θ) = x - y by abel] at hsc; exact hsc
    have hmul : StrongConvexOn Set.univ (w b) (fun x ↦ w b * nonQuadPhi (x - θ)) :=
      ⟨convex_univ, fun x _ y _ a b' ha hb hab ↦ by
        have h1 := mul_le_mul_of_nonneg_left (hshift.2 (mem_univ x) (mem_univ y) ha hb hab)
          (by linarith [hw_lo b] : 0 ≤ w b)
        dsimp only [smul_eq_mul] at h1 ⊢; linarith⟩
    have hmono := hmul.mono (hw_lo b); rw [strongConvexOn_iff_convex] at hmono ⊢
    let π₁ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap
    rw [show (fun x ↦ f x θ b - 1 / 2 * ‖x‖ ^ 2) =
        (fun x ↦ w b * nonQuadPhi (x - θ) - 1 / 2 * ‖x‖ ^ 2) + (fun x ↦ (v b • π₁) x) by
      ext x; simp [f, nonQuadSampleObj, π₁]; ring]
    exact hmono.add ((v b • π₁).convexOn convex_univ)
  · exact fun _ _ _ ↦ measurable_of_countable _

private lemma paramHessianXX_nonQuadSampleObj_zero_zero (w v : Bool → ℝ)
    (x θ : EuclideanSpace ℝ (Fin 2)) (b : Bool) :
    paramHessianXX (nonQuadSampleObj w v) x θ b 0 0 =
      w b * (2 + (1 / 4 : ℝ) * Real.cos (x.ofLp 0 - θ.ofLp 0)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have heq : (fun y ↦ paramGrad (nonQuadSampleObj w v) y θ b) =
      fun y ↦ w b • nonQuadGradPhi (y - θ) + v b • EuclideanSpace.single 1 1 :=
    funext fun y ↦ paramGrad_nonQuadSampleObj w v y θ b
  have hfd : HasFDerivAt (fun y ↦ paramGrad (nonQuadSampleObj w v) y θ b)
      (w b • ((2 : ℝ) • ContinuousLinearMap.id ℝ _ +
        (((1 / 4 : ℝ) * Real.cos ((x - θ).ofLp 0)) •
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight e₀))) x := by
    rw [heq]; exact (((hasFDerivAt_nonQuadGradPhi (x - θ)).comp x
      ((hasFDerivAt_id x).sub_const θ)).const_smul (w b)).add_const _
  rw [paramHessianXX_def, jacobianMatrix_apply, hfd.fderiv]
  simp [ContinuousLinearMap.smulRight_apply, e₀]; ring

private lemma optSol_nonQuadSampleObj (w v : Bool → ℝ) {M L μ : ℝ}
    (hObj : IsParametricSgdObj (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (nonQuadSampleObj w v) M L μ) (hv_int : ∫ b, v b ∂bernoulliHalfMeasure = 0)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    optSol (nonQuadSampleObj w v) bernoulliHalfMeasure θ = θ ∧
      optSolJacobian (nonQuadSampleObj w v) bernoulliHalfMeasure θ = 1 := by
  have hIntG : ∃ x₀, ∃ θ₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Integrable (fun b ↦ paramGrad (nonQuadSampleObj w v) x₀ θ₀ b) bernoulliHalfMeasure :=
    ⟨0, 0, Metric.mem_ball_self zero_lt_one,
      (MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable
        (max ‖paramGrad (nonQuadSampleObj w v) 0 0 true‖
          ‖paramGrad (nonQuadSampleObj w v) 0 0 false‖)
        (Eventually.of_forall fun b ↦ by cases b <;> simp)).integrable one_le_two⟩
  have hopt_at : ∀ θ' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      optSol (nonQuadSampleObj w v) bernoulliHalfMeasure θ' = θ' := fun θ' hθ' ↦ by
    refine ((expectedParamGrad_eq_zero_iff hObj hIntG hθ').mp ?_).symm
    have hpeq : ∀ b, paramGrad (nonQuadSampleObj w v) θ' θ' b =
        v b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := fun b ↦ by
      rw [paramGrad_nonQuadSampleObj, sub_self]; simp [nonQuadGradPhi]
    rw [expectedParamGrad_apply]; simp_rw [hpeq]; rw [integral_smul_const, hv_int, zero_smul]
  have hev : optSol (nonQuadSampleObj w v) bernoulliHalfMeasure =ᶠ[𝓝 θ] id := by
    filter_upwards [isOpen_ball.mem_nhds hθ] with θ' hθ'; exact hopt_at θ' hθ'
  refine ⟨hopt_at θ hθ, ?_⟩
  apply euclideanCLM_injective
  rw [optSolJacobian_apply, euclideanCLM_jacobianMatrix,
    ((hasFDerivAt_id θ).congr_of_eventuallyEq hev).fderiv, euclideanCLM_one]

private lemma isParametricSgdNoise_nonQuadSampleObj (w v : Bool → ℝ) {M L μ σ : ℝ}
    (hObj : IsParametricSgdObj (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (nonQuadSampleObj w v) M L μ) (hv_int : ∫ b, v b ∂bernoulliHalfMeasure = 0)
    (hσ_nn : 0 ≤ σ) (hσ_v : ∫ b, ‖v b‖ ^ 2 ∂bernoulliHalfMeasure ≤ σ ^ 2) :
    IsParametricSgdNoise (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (nonQuadSampleObj w v) (Measure.infinitePi fun _ : ℕ ↦ bernoulliHalfMeasure)
      bernoulliHalfMeasure (fun k ω ↦ ω k) σ := by
  let P := bernoulliHalfMeasure; let Ω := ℕ → Bool
  let μΩ : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ P; let ξ : ℕ → Ω → Bool := fun k ω ↦ ω k
  have hξ : ∀ k, Measurable (ξ k) := fun k ↦ measurable_pi_apply k
  have hIndep : ProbabilityTheory.iIndepFun ξ μΩ := by
    simpa [ξ, μΩ] using ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ P) (X := fun _ b ↦ b) (fun _ ↦ measurable_id)
  have hLaw : ∀ k, ProbabilityTheory.HasLaw (ξ k) P μΩ :=
    fun k ↦ ⟨(hξ k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  refine isParametricSgdNoise_iff.mpr
    ⟨hξ, hIndep, hLaw, hσ_nn, ?_, ?_, ⟨0, 0, Metric.mem_ball_self zero_lt_one,
      Integrable.of_finite, Integrable.of_finite⟩⟩
  · intro θ hθ
    obtain ⟨hopt, _⟩ := optSol_nonQuadSampleObj w v hObj hv_int hθ
    have hpeq : ∀ b, ‖paramGrad (nonQuadSampleObj w v)
        (optSol (nonQuadSampleObj w v) bernoulliHalfMeasure θ) θ b‖ ^ 2 = ‖v b‖ ^ 2 := fun b ↦ by
      rw [hopt, paramGrad_nonQuadSampleObj, sub_self,
        show nonQuadGradPhi 0 = 0 by simp [nonQuadGradPhi],
        smul_zero, zero_add, norm_smul, PiLp.norm_single, norm_one, mul_one]
    let g := fun b ↦
      paramGrad (nonQuadSampleObj w v) (optSol (nonQuadSampleObj w v) bernoulliHalfMeasure θ) θ b
    refine ⟨MeasureTheory.MemLp.of_bound (measurable_of_countable g).aestronglyMeasurable
      (max ‖g true‖ ‖g false‖) (Eventually.of_forall fun b ↦ by cases b <;> simp [g]), ?_⟩
    simp_rw [hpeq]; exact hσ_v
  · intro θ hθ
    obtain ⟨hopt, hjac⟩ := optSol_nonQuadSampleObj w v hObj hv_int hθ
    have hzero : ∀ b, paramHessianXX (nonQuadSampleObj w v)
        (optSol (nonQuadSampleObj w v) bernoulliHalfMeasure θ) θ b *
        optSolJacobian (nonQuadSampleObj w v) bernoulliHalfMeasure θ +
        paramHessianXTheta (nonQuadSampleObj w v)
          (optSol (nonQuadSampleObj w v) bernoulliHalfMeasure θ) θ b = 0 := by
      intro b; rw [hopt, hjac, Matrix.mul_one]
      let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      let D0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
          (((1 / 4 : ℝ) * Real.cos ((θ - θ).ofLp 0)) •
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight e₀)
      have hx_eq : (fun y ↦ paramGrad (nonQuadSampleObj w v) y θ b) =
          fun y ↦ w b • nonQuadGradPhi (y - θ) + v b • EuclideanSpace.single 1 1 :=
        funext fun y ↦ paramGrad_nonQuadSampleObj w v y θ b
      have hθ_eq : (fun θ' ↦ paramGrad (nonQuadSampleObj w v) θ θ' b) =
          fun θ' ↦ w b • nonQuadGradPhi (θ - θ') + v b • EuclideanSpace.single 1 1 :=
        funext fun θ' ↦ paramGrad_nonQuadSampleObj w v θ θ' b
      have hx_fd : HasFDerivAt (fun y ↦ paramGrad (nonQuadSampleObj w v) y θ b)
          (w b • D0) θ := by
        rw [hx_eq]
        refine (((hasFDerivAt_nonQuadGradPhi (θ - θ)).comp (x := θ) (f := fun y ↦ y - θ)
          ((hasFDerivAt_id θ).sub_const θ)).const_smul (w b)).add_const _ |>.congr_fderiv ?_
        ext u; simp [D0, e₀]
      have hθ_fd : HasFDerivAt (fun θ' ↦ paramGrad (nonQuadSampleObj w v) θ θ' b)
          (-(w b • D0)) θ := by
        rw [hθ_eq]
        refine (((hasFDerivAt_nonQuadGradPhi (θ - θ)).comp (x := θ) (f := fun θ' ↦ θ - θ')
          ((hasFDerivAt_const θ θ).sub (hasFDerivAt_id θ))).const_smul (w b)).add_const _
          |>.congr_fderiv ?_
        ext u; simp [D0, e₀]
      apply euclideanCLM_injective
      rw [euclideanCLM_add, paramHessianXX_def, paramHessianXTheta_def,
        euclideanCLM_jacobianMatrix, euclideanCLM_jacobianMatrix, hx_fd.fderiv, hθ_fd.fderiv,
        add_neg_cancel, euclideanCLM_zero]
    simp_rw [hzero]; refine ⟨MeasureTheory.memLp_const 0, ?_⟩; simp [sq_nonneg σ]

private lemma nonQuad_hessian_zero_ne_single (w v : Bool → ℝ) (hw : 0 < w true) :
    paramHessianXX (nonQuadSampleObj w v) 0 0 true ≠
      paramHessianXX (nonQuadSampleObj w v) (EuclideanSpace.single 0 1) 0 true := by
  intro hEq
  have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) hEq
  rw [paramHessianXX_nonQuadSampleObj_zero_zero, paramHessianXX_nonQuadSampleObj_zero_zero] at h
  simp only [PiLp.zero_apply, sub_zero, Real.cos_zero, PiLp.single_apply, ↓reduceIte] at h
  have hcos : Real.cos 1 < 1 :=
    (Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨zero_le_one, one_le_two.trans Real.two_le_pi⟩ zero_lt_one).trans_eq Real.cos_zero
  nlinarith

/-- Joint non-vacuity witness for Theorem 2.2 in the noisy non-quadratic regime (`M > 0`, `σ > 0`,
`d = 2, m = 2`, open `Θ = Metric.ball 0 1`, `Ω = ℕ → Bool` under `Measure.infinitePi`). -/
theorem exists_nonvacuous_parametricSgd_noisy :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μΩ : Measure Ω) (_ : IsProbabilityMeasure μΩ)
      (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (Θ : Set (EuclideanSpace ℝ (Fin 2)))
      (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Bool → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ξ : ℕ → Ω → Bool) (M L μ σ : ℝ),
      Θ = Metric.ball 0 1 ∧ IsOpen Θ ∧ Θ.Nonempty ∧ 0 < M ∧ 0 < σ ∧
      IsParametricSgdObj Θ f M L μ ∧ IsParametricSgdNoise Θ f μΩ P ξ σ ∧
      DifferentiableOn ℝ x₀ Θ ∧
      (∀ θ ∈ Θ, jacobianMatrix x₀ θ = 0 ∧ optSol f P θ = θ ∧ optSolJacobian f P θ = 1) ∧
      (∀ θ ∈ Θ, paramGrad f θ θ true ≠ paramGrad f θ θ false) ∧
      paramHessianXX f 0 0 true ≠ paramHessianXX f (EuclideanSpace.single 0 1) 0 true := by
  let w : Bool → ℝ := fun _ ↦ 1; let v : Bool → ℝ := fun b ↦ if b then 1 else -1
  let f := nonQuadSampleObj w v
  have hv_int : ∫ b, v b ∂bernoulliHalfMeasure = 0 := by rw [integral_bernoulliHalf]; norm_num [v]
  have hv_sq : ∫ b, ‖v b‖ ^ 2 ∂bernoulliHalfMeasure ≤ (1 : ℝ) ^ 2 := by
    rw [integral_bernoulliHalf]; norm_num [v]
  have hObj := isParametricSgdObj_nonQuadSampleObj w v (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) zero_lt_one
  have hNoise := isParametricSgdNoise_nonQuadSampleObj w v hObj hv_int zero_le_one hv_sq
  refine ⟨ℕ → Bool, inferInstance, Measure.infinitePi fun _ ↦ bernoulliHalfMeasure, inferInstance,
    bernoulliHalfMeasure, inferInstance, Metric.ball 0 1, f, fun _ ↦ 0, fun k ω ↦ ω k,
    2 * 1, 9 * 1 / 2, 1, 1, rfl, isOpen_ball, ⟨0, Metric.mem_ball_self zero_lt_one⟩,
    by norm_num, zero_lt_one, hObj, hNoise, differentiableOn_const 0, fun θ hθ ↦ ?_,
    fun θ _ hEq ↦ ?_, nonQuad_hessian_zero_ne_single w v zero_lt_one⟩
  · obtain ⟨hopt, hjac⟩ := optSol_nonQuadSampleObj w v hObj hv_int hθ
    exact ⟨by ext i j; simp [jacobianMatrix_apply], hopt, hjac⟩
  · have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) hEq
    rw [paramGrad_nonQuadSampleObj, paramGrad_nonQuadSampleObj, sub_self] at h
    simp [nonQuadGradPhi, v] at h; norm_num at h

/-- Joint non-vacuity witness for Theorem 2.2 in the double-interpolation non-quadratic regime
(`M > 0`, `σ = 0`, sample-dependent Hessians `∇²_{xx} f(θ, θ; true) ≠ ∇²_{xx} f(θ, θ; false)`,
`d = 2, m = 2`, open `Θ = Metric.ball 0 1`, `Ω = ℕ → Bool` under `Measure.infinitePi`). -/
theorem exists_nonvacuous_parametricSgd_interpolation :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μΩ : Measure Ω) (_ : IsProbabilityMeasure μΩ)
      (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (Θ : Set (EuclideanSpace ℝ (Fin 2)))
      (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Bool → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ξ : ℕ → Ω → Bool) (M L μ : ℝ),
      Θ = Metric.ball 0 1 ∧ IsOpen Θ ∧ Θ.Nonempty ∧ 0 < M ∧
      IsParametricSgdObj Θ f M L μ ∧ IsParametricSgdNoise Θ f μΩ P ξ 0 ∧
      DifferentiableOn ℝ x₀ Θ ∧
      (∀ θ ∈ Θ, jacobianMatrix x₀ θ = 0 ∧ optSol f P θ = θ ∧ optSolJacobian f P θ = 1) ∧
      (∀ θ ∈ Θ, paramHessianXX f θ θ true ≠ paramHessianXX f θ θ false) ∧
      (∀ θ ∈ Θ, ∀ x, x ≠ θ → paramGrad f x θ true ≠ paramGrad f x θ false) ∧
      paramHessianXX f 0 0 true ≠ paramHessianXX f (EuclideanSpace.single 0 1) 0 true := by
  let w : Bool → ℝ := fun b ↦ if b then 1 else 2; let v : Bool → ℝ := fun _ ↦ 0
  let f := nonQuadSampleObj w v
  have hv_int : ∫ b, v b ∂bernoulliHalfMeasure = 0 := by simp [v]
  have hv_sq : ∫ b, ‖v b‖ ^ 2 ∂bernoulliHalfMeasure ≤ (0 : ℝ) ^ 2 := by simp [v]
  have hObj := isParametricSgdObj_nonQuadSampleObj w v
    (fun b ↦ by cases b <;> norm_num [w]) (fun b ↦ by cases b <;> norm_num [w]) zero_lt_two
  have hNoise := isParametricSgdNoise_nonQuadSampleObj w v hObj hv_int le_rfl hv_sq
  refine ⟨ℕ → Bool, inferInstance, Measure.infinitePi fun _ ↦ bernoulliHalfMeasure, inferInstance,
    bernoulliHalfMeasure, inferInstance, Metric.ball 0 1, f, fun _ ↦ 0, fun k ω ↦ ω k,
    2 * 2, 9 * 2 / 2, 1, rfl, isOpen_ball, ⟨0, Metric.mem_ball_self zero_lt_one⟩,
    by norm_num, hObj, hNoise, differentiableOn_const 0, fun θ hθ ↦ ?_,
    fun θ _ hEq ↦ ?_, fun θ hθ x hx hEq ↦ ?_, nonQuad_hessian_zero_ne_single w v zero_lt_one⟩
  · obtain ⟨hopt, hjac⟩ := optSol_nonQuadSampleObj w v hObj hv_int hθ
    exact ⟨by ext i j; simp [jacobianMatrix_apply], hopt, hjac⟩
  · have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) hEq
    rw [paramHessianXX_nonQuadSampleObj_zero_zero, paramHessianXX_nonQuadSampleObj_zero_zero] at h
    simp only [sub_self, Real.cos_zero, w, ↓reduceIte, Bool.false_eq_true] at h; linarith
  · rw [paramGrad_nonQuadSampleObj, paramGrad_nonQuadSampleObj] at hEq
    simp only [v, zero_smul, add_zero, w, ↓reduceIte, Bool.false_eq_true, one_smul] at hEq
    have hzero : nonQuadGradPhi (x - θ) = 0 := by
      have : (2 : ℝ) • nonQuadGradPhi (x - θ) - nonQuadGradPhi (x - θ) = 0 := by
        rw [← hEq, sub_self]
      simpa [two_smul] using this
    have hmono := (hObj.strongConvexOn hθ true).add_inner_add_half_le_of_hasFDerivAt
      (g := fun y ↦ paramGrad f y θ true) (hObj.hasGradientAt_x x hθ true).hasFDerivAt θ
    have hmono2 := (hObj.strongConvexOn hθ true).add_inner_add_half_le_of_hasFDerivAt
      (g := fun y ↦ paramGrad f y θ true) (hObj.hasGradientAt_x θ hθ true).hasFDerivAt x
    have hp1 : paramGrad f x θ true = 0 := by rw [paramGrad_nonQuadSampleObj]; simp [w, v, hzero]
    have hp2 : paramGrad f θ θ true = 0 := by
      rw [paramGrad_nonQuadSampleObj]; simp [w, v, nonQuadGradPhi]
    rw [hp1, inner_zero_left, add_zero] at hmono
    rw [hp2, inner_zero_left, add_zero, norm_sub_rev x θ] at hmono2
    have hpos : 0 < ‖θ - x‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hx.symm)
    linarith

/-- End-to-end joint instantiation of Theorem 2.2 (`mainResult_general_estimate`,
`mainResult_general_estimate_vanishing`, and `mainResult_sublinear_rate`) on the concrete `d = 2`,
`m = 2`, open `Θ = Metric.ball 0 1`, non-quadratic (`M = 2 > 0`), noisy (`σ = 1 > 0`) object. -/
theorem exists_nonvacuous_mainResult_noisy :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μΩ : Measure Ω) (_ : IsProbabilityMeasure μΩ)
      (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (Θ : Set (EuclideanSpace ℝ (Fin 2)))
      (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Bool → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ξ : ℕ → Ω → Bool) (ηConst ηSub : ℕ → ℝ) (M L μ σ : ℝ),
      0 < M ∧ 0 < σ ∧
      IsParametricSgdObj Θ f M L μ ∧ IsParametricSgdNoise Θ f μΩ P ξ σ ∧
      (∀ θ ∈ Θ,
        Filter.limsup (fun k ↦ ∫ ω,
            ‖sgdIterJacobian f x₀ ηConst ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ) atTop ≤
          (4 * σ ^ 2 * (μ / (4 * L ^ 2)) / μ) *
            (1 + 3 * M * (1 + 2 * Real.sqrt 2 * (L / μ + 1) ^ 2) / μ) ^ 2 ∧
        Tendsto (fun k ↦ ∫ ω,
            ‖sgdIterJacobian f x₀ ηSub ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ)
          atTop (𝓝 0) ∧
        Asymptotics.IsBigO Filter.atTop
          (fun k : ℕ ↦ ∫ ω, ‖sgdIterJacobian f x₀ ηSub ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ)
          (fun k : ℕ ↦
            Real.log ((k : ℝ) + 8 * (L / μ) ^ 2) ^ 2 / ((k : ℝ) + 8 * (L / μ) ^ 2))) := by
  let w : Bool → ℝ := fun _ ↦ 1; let v : Bool → ℝ := fun b ↦ if b then 1 else -1
  let f := nonQuadSampleObj w v; let M : ℝ := 2; let L : ℝ := 9 / 2; let μ : ℝ := 1
  let σ : ℝ := 1; let x₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let ηConst : ℕ → ℝ := fun _ ↦ μ / (4 * L ^ 2)
  let ηSub : ℕ → ℝ := fun k ↦ 1 / μ * (2 / ((k : ℝ) + 8 * (L / μ) ^ 2))
  have hv_int : ∫ b, v b ∂bernoulliHalfMeasure = 0 := by rw [integral_bernoulliHalf]; norm_num [v]
  have hv_sq : ∫ b, ‖v b‖ ^ 2 ∂bernoulliHalfMeasure ≤ (1 : ℝ) ^ 2 := by
    rw [integral_bernoulliHalf]; norm_num [v]
  have hObj : IsParametricSgdObj (Metric.ball 0 1) f M L μ :=
    (isParametricSgdObj_nonQuadSampleObj (W := 1) w v (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      zero_lt_one).mono_constants (by norm_num [M]) (by norm_num [L])
      (by norm_num [μ]) (by norm_num [μ])
  have hNoise := isParametricSgdNoise_nonQuadSampleObj w v hObj hv_int zero_le_one hv_sq
  have hSub_eq : ηSub = harmonicStepSize μ L := funext fun k ↦ by
    dsimp [ηSub]; rw [harmonicStepSize_eq_one_div_mul (by norm_num [μ])]
  have hConst_ns : ¬ Summable ηConst := fun hsum ↦ by
    have h0 := hsum.tendsto_atTop_zero
    have h1 := tendsto_nhds_unique h0 (tendsto_const_nhds (x := μ / (4 * L ^ 2)))
    norm_num [μ, L] at h1
  refine ⟨ℕ → Bool, inferInstance, Measure.infinitePi fun _ ↦ bernoulliHalfMeasure, inferInstance,
    bernoulliHalfMeasure, inferInstance, Metric.ball 0 1, f, x₀, fun k ω ↦ ω k,
    ηConst, ηSub, M, L, μ, σ, by norm_num, by norm_num, hObj, hNoise, fun θ hθ ↦ ?_⟩
  have hJx₀ : jacobianMatrix x₀ θ = 0 := by ext i j; simp [x₀, jacobianMatrix_apply]
  refine ⟨mainResult_general_estimate hObj hNoise (differentiableOn_const 0) hθ hJx₀
      (fun _ ↦ by norm_num [ηConst, μ, L]) antitone_const hConst_ns le_rfl tendsto_const_nhds,
    mainResult_general_estimate_vanishing hObj hNoise (differentiableOn_const 0) hθ
      (fun k ↦ by dsimp [ηSub, μ, L]; positivity)
      (hSub_eq ▸ antitone_harmonicStepSize (by norm_num [μ]) (by norm_num [L]))
      (hSub_eq ▸ not_summable_harmonicStepSize (by norm_num [μ]) (by norm_num [L]))
      (by rw [hSub_eq, harmonicStepSize_zero])
      (hSub_eq ▸ tendsto_harmonicStepSize_zero (by norm_num [μ]) (by norm_num [L])),
    mainResult_sublinear_rate hObj hNoise (differentiableOn_const 0) hθ hJx₀ fun _ ↦ rfl⟩

/-- End-to-end joint instantiation of Theorem 2.2 (`mainResult_interpolation_rate`) on the
concrete `d = 2, m = 2`, open `Θ = Metric.ball 0 1`, non-quadratic (`M = 4 > 0`),
double-interpolation (`σ = 0`, sample-dependent Hessians and gradients) object. -/
theorem exists_nonvacuous_mainResult_interpolation :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μΩ : Measure Ω) (_ : IsProbabilityMeasure μΩ)
      (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (Θ : Set (EuclideanSpace ℝ (Fin 2)))
      (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Bool → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ξ : ℕ → Ω → Bool) (η : ℕ → ℝ) (M L μ : ℝ),
      0 < M ∧
      IsParametricSgdObj Θ f M L μ ∧ IsParametricSgdNoise Θ f μΩ P ξ 0 ∧
      (∀ θ ∈ Θ, paramHessianXX f θ θ true ≠ paramHessianXX f θ θ false) ∧
      (∀ θ ∈ Θ,
        Asymptotics.IsBigO Filter.atTop
          (fun k : ℕ ↦ ∫ ω, ‖sgdIterJacobian f x₀ η ξ k θ ω - optSolJacobian f P θ‖ ^ 2 ∂μΩ)
          (fun k : ℕ ↦ (k : ℝ) * (1 - 1 / (8 * (L / μ) ^ 2)) ^ k)) := by
  let w : Bool → ℝ := fun b ↦ if b then 1 else 2; let v : Bool → ℝ := fun _ ↦ 0
  let f := nonQuadSampleObj w v; let M : ℝ := 4; let L : ℝ := 9; let μ : ℝ := 1
  let x₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let η : ℕ → ℝ := fun _ ↦ μ / (4 * L ^ 2)
  have hv_int : ∫ b, v b ∂bernoulliHalfMeasure = 0 := by simp [v]
  have hv_sq : ∫ b, ‖v b‖ ^ 2 ∂bernoulliHalfMeasure ≤ (0 : ℝ) ^ 2 := by simp [v]
  have hObj : IsParametricSgdObj (Metric.ball 0 1) f M L μ :=
    (isParametricSgdObj_nonQuadSampleObj w v (fun b ↦ by cases b <;> norm_num [w])
      (fun b ↦ by cases b <;> norm_num [w]) zero_lt_two).mono_constants
      (by norm_num [M]) (by norm_num [L]) (by norm_num [μ]) (by norm_num [μ])
  have hNoise := isParametricSgdNoise_nonQuadSampleObj w v hObj hv_int le_rfl hv_sq
  refine ⟨ℕ → Bool, inferInstance, Measure.infinitePi fun _ ↦ bernoulliHalfMeasure, inferInstance,
    bernoulliHalfMeasure, inferInstance, Metric.ball 0 1, f, x₀, fun k ω ↦ ω k,
    η, M, L, μ, by norm_num, hObj, hNoise, fun θ _ hEq ↦ ?_, fun θ hθ ↦ ?_⟩
  · have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) hEq
    rw [paramHessianXX_nonQuadSampleObj_zero_zero, paramHessianXX_nonQuadSampleObj_zero_zero] at h
    simp only [sub_self, Real.cos_zero, w, ↓reduceIte, Bool.false_eq_true] at h; linarith
  · have hJx₀ : jacobianMatrix x₀ θ = 0 := by ext i j; simp [x₀, jacobianMatrix_apply]
    exact mainResult_interpolation_rate hObj hNoise (differentiableOn_const 0) hθ hJx₀
      fun _ ↦ rfl

end NonVacuityWitnesses

end Papers.arxiv_2405_15894
