module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Chayti, Martin Jaggi, "A New
   First-Order Meta-Learning Algorithm with Convergence Guarantees", arXiv:2409.03682 (v1),
   https://arxiv.org/abs/2409.03682. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2409_03682.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Counterexamples for Source Statement Discrepancies and Inner Curvature Sharpness

This module constructs concrete one-dimensional real Hilbert-space counterexamples (`H = ℝ`)
documenting the statement discrepancies recorded in `README.md#formalization-notes`, together
with a smooth quartic-cubic example illustrating that non-degenerate inner curvature is essential
for the perturbation meta-gradient identity. Every counterexample explicitly verifies inside its
conclusion that all applicable standing and local regularity, strong convexity, proximal
conditioning, task-similarity, and solver-accuracy hypotheses hold simultaneously alongside the
negation of the literal unadjusted formula.

## Main declarations

* `Papers.arxiv_2409_03682.errata_smoothness_quarter_factor_counterexample`: refutes the
  literal `1 / 4` factor in the per-task smoothness modulus when `fHat = 0` and `f = Real.sin`.
* `Papers.arxiv_2409_03682.errata_multitask_zero_L1_smoothness_counterexample`: refutes
  transferring `(L₀, L₁)`-smoothness from individual tasks to the multi-task empirical objective
  with `L₀ = c₀ * L₁` (`L₁ = 0`) when task heterogeneity `ζ > 0` is omitted from `L₀`.
* `Papers.arxiv_2409_03682.errata_forward_bias_missing_L0_div_mu_counterexample`: refutes any
  parameter-uniform forward estimator bias bound of the form
  `C * (lam * ν * (L₁ / μ + L₀ * LHat₂ / μ ^ 2))` omitting `(L₁ * L₀) / μ ^ 2`.
* `Papers.arxiv_2409_03682.errata_symmetric_bias_missing_L0_div_mu_sq_counterexample`: refutes
  any parameter-uniform symmetric estimator bias bound omitting higher-order `L₀`-dependent terms
  when `fHat = 0` (`LHat₂ = LHat₃ = 0`).
* `Papers.arxiv_2409_03682.errata_app_ovb_missing_lambda_counterexample`: refutes the inexact
  forward overall-bias display omitting the factor `lam` on `2 * δ / ν`.
* `Papers.arxiv_2409_03682.errata_thm1_stochastic_missing_det_term_counterexample`: refutes
  omitting the deterministic optimization complexity term from the stochastic outer-iteration
  bound as positive task-sampling variance `outerTaskVariance M B ζ` approaches `0`.
* `Papers.arxiv_2409_03682.prop1_requires_nondegenerate_inner_curvature`: exhibits smooth `fHat`
  and `f` with globally unique inner and perturbed minimizers, failed `IsInnerStronglyConvex`, and
  `gradient (bmamlTaskObj f fHat 1) 0 = 1 ≠ 3 = -1 • deriv (fun ν ↦ perturbedSol f fHat 1 ν 0) 0`.

## Source correspondence

* `arXiv:2409.03682v1`, `prop:smooth` (`main.tex:419-420, 821-825`):
  `errata_smoothness_quarter_factor_counterexample`.
* `arXiv:2409.03682v1`, `prop:smooth` to `Th1` multi-task reduction (`main.tex:418-435`):
  `errata_multitask_zero_L1_smoothness_counterexample`.
* `arXiv:2409.03682v1`, `prop:refined_bias` (`main.tex:393, 397`):
  `errata_forward_bias_missing_L0_div_mu_counterexample`,
  `errata_symmetric_bias_missing_L0_div_mu_sq_counterexample`.
* `arXiv:2409.03682v1`, `eq:AppOVB` (`main.tex:749`):
  `errata_app_ovb_missing_lambda_counterexample`.
* `arXiv:2409.03682v1`, `Th1` stochastic case (`main.tex:432`):
  `errata_thm1_stochastic_missing_det_term_counterexample`.
* `arXiv:2409.03682v1`, `prop:1` (`main.tex:269-272`) and `assumption3` (`main.tex:367-369`):
  `prop1_requires_nondegenerate_inner_curvature`.

## Formalization Notes

Documents concrete counterexamples for the statement discrepancies summarized in
`README.md#formalization-notes`: the inverted `(1 - LHat₁ / lam)` factor in `prop:smooth`, the
omitted `L₁_smooth * ζ` heterogeneity shift in multi-task generalized smoothness, the omitted `L₀`
factors in the parameter-uniform `prop:refined_bias` brackets, the missing `lam` factor on
`2 * δ / ν` in `eq:AppOVB`, and the omitted deterministic complexity additive term in the
stochastic branch of `Th1`.
-/

public section

namespace Papers.arxiv_2409_03682

open Filter Function Set
open scoped Topology

/-! ### Reusable 1D Regularity and Zero-Training Inner Solution Helpers -/

private lemma opNorm_fderiv_sub_le_of_deriv {g g' : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ z : ℝ, HasDerivAt g (g' z) z)
    (hlip : ∀ x y : ℝ, |g' x - g' y| ≤ L * |x - y|) (x y : ℝ) :
    ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ L * ‖x - y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL (norm_nonneg (x - y))) fun v ↦ ?_
  simp only [sub_apply, fderiv_eq_smul_deriv, (hg x).deriv, (hg y).deriv, smul_eq_mul,
    Real.norm_eq_abs]
  calc |v * g' x - v * g' y| = |g' x - g' y| * |v| := by rw [← mul_sub, abs_mul, mul_comm]
    _ ≤ (L * |x - y|) * |v| := mul_le_mul_of_nonneg_right (hlip x y) (abs_nonneg v)

private lemma hasDerivAt_const_mul_id (a x : ℝ) : HasDerivAt (fun y : ℝ ↦ a * y) a x := by
  convert (hasDerivAt_id' x).const_mul a using 1; ring

private lemma trainHigherRegularity_zero :
    TrainHigherRegularity 0 0 0 (fun _ : ℝ ↦ (0 : ℝ)) := by
  have hgrad : gradient (fun _ : ℝ ↦ (0 : ℝ)) = fun _ : ℝ ↦ (0 : ℝ) := gradient_fun_const' (0 : ℝ)
  have hfderiv1 : fderiv ℝ (gradient (fun _ : ℝ ↦ (0 : ℝ))) = fun _ : ℝ ↦ (0 : ℝ →L[ℝ] ℝ) := by
    rw [hgrad]; ext x; simp
  rw [trainHigherRegularity_iff, trainRegularity_iff]
  refine ⟨⟨le_rfl, le_rfl, contDiff_const, fun x y ↦ ?_, fun x y ↦ ?_⟩,
    le_rfl, contDiff_const, fun x y ↦ ?_⟩
  · simp [hgrad]
  · rw [hfderiv1]; simp
  · rw [hfderiv1]; simp

private lemma trainRegularity_zero_of_nonneg {LHat₁ LHat₂ : ℝ}
    (h₁ : 0 ≤ LHat₁) (h₂ : 0 ≤ LHat₂) :
    TrainRegularity LHat₁ LHat₂ (fun _ : ℝ ↦ (0 : ℝ)) := by
  have h0 := trainHigherRegularity_zero.toTrainRegularity
  rw [trainRegularity_iff] at h0 ⊢
  refine ⟨h₁, h₂, h0.2.2.1, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · exact (h0.2.2.2.1 x y).trans (by rw [zero_mul]; positivity)
  · exact (h0.2.2.2.2 x y).trans (by rw [zero_mul]; positivity)

private lemma isInnerStronglyConvex_zero {lam : ℝ} (hlam : 0 < lam) :
    IsInnerStronglyConvex lam lam (fun _ : ℝ ↦ (0 : ℝ)) := by
  simpa using trainHigherRegularity_zero.toTrainRegularity.isInnerStronglyConvex_of_lt hlam

private lemma innerSol_zero_train {lam : ℝ} (hlam : 0 < lam) (θ : ℝ) :
    innerSol (fun _ : ℝ ↦ (0 : ℝ)) lam θ = θ :=
  (((isInnerStronglyConvex_zero hlam).eq_innerSol_iff_stationary
    (differentiable_const 0) θ θ).mpr (by rw [gradient_fun_const θ (0 : ℝ)]; simp)).symm

private lemma gradient_const_mul_sin (K x : ℝ) :
    gradient (fun φ : ℝ ↦ K * Real.sin φ) x = K * Real.cos x := by
  rw [gradient_eq_deriv', ((Real.hasDerivAt_sin x).const_mul K).deriv]

private lemma gradient_one_sub_cos (x : ℝ) :
    gradient (fun φ : ℝ ↦ 1 - Real.cos φ) x = Real.sin x := by
  have hd : HasDerivAt (fun φ : ℝ ↦ 1 - Real.cos φ) (0 - -Real.sin x) x :=
    (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)
  rw [gradient_eq_deriv', hd.deriv]; ring

private lemma testHigherRegularity_const_mul_sin {K : ℝ} (hK : 0 ≤ K) :
    TestHigherRegularity K K K (fun φ : ℝ ↦ K * Real.sin φ) := by
  rw [testHigherRegularity_iff, testRegularity_iff]
  refine ⟨⟨hK, hK, Real.differentiable_sin.const_mul K, fun x ↦ ?_, fun x y ↦ ?_⟩,
    hK, contDiff_const.mul Real.contDiff_sin, fun x y ↦ ?_⟩
  · rw [gradient_const_mul_sin, Real.norm_eq_abs, abs_mul, abs_of_nonneg hK]
    exact mul_le_of_le_one_right hK (Real.abs_cos_le_one x)
  · rw [gradient_const_mul_sin, gradient_const_mul_sin, Real.norm_eq_abs, Real.norm_eq_abs,
      ← mul_sub, abs_mul, abs_of_nonneg hK]
    exact mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le x y) hK
  · have hg : gradient (fun φ : ℝ ↦ K * Real.sin φ) = fun z : ℝ ↦ K * Real.cos z :=
      funext (gradient_const_mul_sin K)
    rw [hg]
    refine opNorm_fderiv_sub_le_of_deriv hK
      (fun z ↦ (Real.hasDerivAt_cos z).const_mul K) (fun u v ↦ ?_) x y
    have hring : K * -Real.sin u - K * -Real.sin v = K * (Real.sin v - Real.sin u) := by ring
    rw [hring, abs_mul, abs_of_nonneg hK, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le u v) hK

/-! ### Discrepancy 1a: Per-Task Generalized Smoothness `1 / 4` Factor -/

/-- Concrete `1D` counterexample (`fHat = 0`, `f = Real.sin`, `lam = 1`, `μ = 1`) satisfying
`TrainHigherRegularity 0 0 0 fHat`, `TestHigherRegularity 1 1 1 f`,
`IsInnerStronglyConvex 1 1 fHat`, and `2 * 0 ≤ 1`, yet refuting the literal `L_1 / 4` coefficient
in the per-task generalized smoothness inequality between `θ = 0` and `θ' = Real.pi / 2`. -/
theorem errata_smoothness_quarter_factor_counterexample :
    let fHat : ℝ → ℝ := fun _ ↦ 0
    let f : ℝ → ℝ := Real.sin
    let L_paper : ℝ → ℝ := fun z ↦
      (1 : ℝ) / 4 + ((0 : ℝ) / (4 * 1)) * ‖gradient (bmamlTaskObj f fHat 1) z‖
    TrainHigherRegularity 0 0 0 fHat ∧
    TestHigherRegularity 1 1 1 f ∧
    IsInnerStronglyConvex 1 1 fHat ∧
    (2 : ℝ) * 0 ≤ 1 ∧
    (∀ θ : ℝ, bmamlTaskObj f fHat 1 θ = Real.sin θ) ∧
    (∀ θ : ℝ, gradient (bmamlTaskObj f fHat 1) θ = Real.cos θ) ∧
    ¬ (‖gradient (bmamlTaskObj f fHat 1) 0 -
          gradient (bmamlTaskObj f fHat 1) (Real.pi / 2)‖ ≤
        min (L_paper 0) (L_paper (Real.pi / 2)) * ‖(0 : ℝ) - Real.pi / 2‖) := by
  intro fHat f L_paper
  have htest : TestHigherRegularity 1 1 1 f := by
    simpa only [f, one_mul] using testHigherRegularity_const_mul_sin (K := 1) zero_le_one
  have hobj : bmamlTaskObj f fHat 1 = Real.sin := by
    ext θ; rw [bmamlTaskObj_apply, innerSol_zero_train zero_lt_one]
  have hgrad : ∀ θ : ℝ, gradient (bmamlTaskObj f fHat 1) θ = Real.cos θ := fun θ ↦ by
    rw [hobj, gradient_eq_deriv', (Real.hasDerivAt_sin θ).deriv]
  refine ⟨trainHigherRegularity_zero, htest, isInnerStronglyConvex_zero zero_lt_one, by norm_num,
    fun θ ↦ congrFun hobj θ, hgrad, fun hineq ↦ ?_⟩
  dsimp only [L_paper] at hineq
  rw [hgrad 0, hgrad (Real.pi / 2), Real.cos_zero, Real.cos_pi_div_two] at hineq
  have hL : (1 : ℝ) / 4 + (0 : ℝ) / (4 * 1) * ‖(1 : ℝ)‖ = 1 / 4 ∧
      (1 : ℝ) / 4 + (0 : ℝ) / (4 * 1) * ‖(0 : ℝ)‖ = 1 / 4 := ⟨by ring, by ring⟩
  have hpi_pos : 0 < Real.pi := Real.pi_gt_three.trans' (by norm_num)
  have hnorm_rhs : ‖(0 : ℝ) - Real.pi / 2‖ = Real.pi / 2 := by
    rw [zero_sub, norm_neg, Real.norm_eq_abs, abs_of_pos (half_pos hpi_pos)]
  rw [hL.1, hL.2, min_self, (by norm_num : ‖(1 : ℝ) - 0‖ = 1), hnorm_rhs] at hineq
  linarith [Real.pi_lt_four]

/-! ### Discrepancy 1b: Multi-Task Generalized Smoothness Omitting Heterogeneity `ζ` -/

private lemma trainRegularity_one_sub_cos :
    TrainRegularity 1 1 (fun φ : ℝ ↦ 1 - Real.cos φ) := by
  have hgrad : gradient (fun φ : ℝ ↦ 1 - Real.cos φ) = Real.sin := funext gradient_one_sub_cos
  rw [trainRegularity_iff]
  refine ⟨zero_le_one, zero_le_one, contDiff_const.sub Real.contDiff_cos, fun x y ↦ ?_,
    fun x y ↦ ?_⟩
  · simpa only [hgrad, Real.norm_eq_abs, one_mul] using Real.abs_sin_sub_sin_le x y
  · rw [hgrad]
    exact opNorm_fderiv_sub_le_of_deriv zero_le_one Real.hasDerivAt_sin
      (fun u v ↦ by simpa only [one_mul] using Real.abs_cos_sub_cos_le u v) x y

private lemma testRegularity_linear {a : ℝ} (ha : |a| ≤ 1) :
    TestRegularity 1 0 (fun φ : ℝ ↦ a * φ) := by
  have hgrad : ∀ x : ℝ, gradient (fun φ : ℝ ↦ a * φ) x = a := fun x ↦ by
    rw [gradient_eq_deriv', (hasDerivAt_const_mul_id a x).deriv]
  rw [testRegularity_iff]
  refine ⟨zero_le_one, le_rfl, differentiable_id.const_mul a, fun x ↦ ?_, fun x y ↦ ?_⟩
  · simpa only [hgrad, Real.norm_eq_abs] using ha
  · simp [hgrad]

private lemma hasDerivAt_innerSol_one_sub_cos (θ : ℝ) :
    HasDerivAt (innerSol (fun φ : ℝ ↦ 1 - Real.cos φ) 4)
      (1 + (1 / 4 : ℝ) * Real.cos (innerSol (fun φ : ℝ ↦ 1 - Real.cos φ) 4 θ))⁻¹ θ := by
  set fHat : ℝ → ℝ := fun φ ↦ 1 - Real.cos φ
  set z : ℝ → ℝ := innerSol fHat 4
  set ψ : ℝ → ℝ := fun φ ↦ φ + (1 / 4 : ℝ) * Real.sin φ
  have hsc : IsInnerStronglyConvex 4 3 fHat := by
    simpa only [(by norm_num : (4 : ℝ) - 1 = 3)] using
      trainRegularity_one_sub_cos.isInnerStronglyConvex_of_lt (by norm_num : (1 : ℝ) < 4)
  have hψz : ∀ y : ℝ, ψ (z y) = y := fun y ↦ by
    have hstat := hsc.gradient_innerSol trainRegularity_one_sub_cos.differentiable y
    rw [gradient_one_sub_cos, smul_eq_mul] at hstat
    dsimp only [ψ, z]; linarith
  have hcont : ContinuousAt z θ := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨(3 / 4 : ℝ) * ε, by positivity, fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have htri : |z y - z θ| - |(1 / 4 : ℝ) * (Real.sin (z y) - Real.sin (z θ))| ≤ |y - θ| := by
      have h := abs_sub_abs_le_abs_sub (z y - z θ)
        (-((1 / 4 : ℝ) * (Real.sin (z y) - Real.sin (z θ))))
      have heq : (z y - z θ) - (-((1 / 4 : ℝ) * (Real.sin (z y) - Real.sin (z θ)))) = y - θ := by
        have h1 := hψz y; have h2 := hψz θ; dsimp only [ψ] at h1 h2; linarith
      rwa [abs_neg, heq] at h
    have hquarter : |(1 / 4 : ℝ) * (Real.sin (z y) - Real.sin (z θ))| ≤
        (1 / 4 : ℝ) * |z y - z θ| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le (z y) (z θ)) (by norm_num)
    linarith
  have hdψ : HasDerivAt ψ (1 + (1 / 4 : ℝ) * Real.cos (z θ)) (z θ) :=
    (hasDerivAt_id (z θ)).add ((Real.hasDerivAt_sin (z θ)).const_mul (1 / 4 : ℝ))
  have hne : (1 + (1 / 4 : ℝ) * Real.cos (z θ)) ≠ 0 := by linarith [Real.neg_one_le_cos (z θ)]
  exact HasDerivAt.of_local_left_inverse hcont hdψ hne (Eventually.of_forall hψz)

/-- Concrete two-task (`M = 2`) counterexample on `ℝ` (`lam = 4`, `L₁ = 0` on both tasks)
satisfying `TrainRegularity 1 1`, `TestRegularity 1 0`, `IsInnerStronglyConvex 4 3`, `2 * 1 ≤ 4`,
and `HasTaskSimilarity f fHat 4 (16 / 15)`, where the empirical objective `bmamlObj f fHat 4` has
vanishing gradient at `0` and gradient `1 / 10` at `Real.pi / 2 + 1 / 4`, refuting any multi-task
`(L₀, L₁)`-smoothness bound with `L₀ = c₀ * L₁ = 0` omitting task heterogeneity `ζ`. -/
theorem errata_multitask_zero_L1_smoothness_counterexample :
    let f : Fin 2 → ℝ → ℝ := fun i φ ↦ if i = 0 then φ else -(4 / 5 : ℝ) * φ
    let fHat : Fin 2 → ℝ → ℝ := fun i φ ↦ if i = 0 then 1 - Real.cos φ else 0
    (∀ i : Fin 2, TrainRegularity 1 1 (fHat i) ∧ TestRegularity 1 0 (f i) ∧
      IsInnerStronglyConvex 4 3 (fHat i) ∧ (2 : ℝ) * 1 ≤ 4) ∧
    HasTaskSimilarity f fHat 4 (16 / 15) ∧
    gradient (bmamlObj f fHat 4) 0 = 0 ∧
    gradient (bmamlObj f fHat 4) (Real.pi / 2 + 1 / 4) = 1 / 10 ∧
    ∀ c₀ c₁ : ℝ,
      let L₀_no_zeta : ℝ := c₀ * 0
      ¬ (‖gradient (bmamlObj f fHat 4) (Real.pi / 2 + 1 / 4) -
            gradient (bmamlObj f fHat 4) 0‖ ≤
          min (L₀_no_zeta + c₁ * ‖gradient (bmamlObj f fHat 4) (Real.pi / 2 + 1 / 4)‖)
            (L₀_no_zeta + c₁ * ‖gradient (bmamlObj f fHat 4) 0‖) *
            ‖(Real.pi / 2 + 1 / 4 : ℝ) - 0‖) := by
  intro f fHat
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have htask_assump : ∀ i : Fin 2, TrainRegularity 1 1 (fHat i) ∧ TestRegularity 1 0 (f i) ∧
      IsInnerStronglyConvex 4 3 (fHat i) ∧ (2 : ℝ) * 1 ≤ 4 := by
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · dsimp only [f, fHat]; simp only [↓reduceIte]
      have htr := trainRegularity_one_sub_cos
      have hsc : IsInnerStronglyConvex 4 3 (fun φ : ℝ ↦ 1 - Real.cos φ) := by
        simpa only [(by norm_num : (4 : ℝ) - 1 = 3)] using
          htr.isInnerStronglyConvex_of_lt (by norm_num : (1 : ℝ) < 4)
      have hte : TestRegularity 1 0 (fun φ : ℝ ↦ φ) := by
        simpa only [one_mul] using testRegularity_linear (a := 1) (by norm_num)
      exact ⟨htr, hte, hsc, by norm_num⟩
    · dsimp only [f, fHat]; simp only [h10, ↓reduceIte]
      have htr := trainRegularity_zero_of_nonneg (LHat₁ := 1) (LHat₂ := 1) zero_le_one zero_le_one
      have hsc : IsInnerStronglyConvex 4 3 (fun _ : ℝ ↦ (0 : ℝ)) := by
        simpa only [(by norm_num : (4 : ℝ) - 1 = 3)] using
          htr.isInnerStronglyConvex_of_lt (by norm_num : (1 : ℝ) < 4)
      exact ⟨htr, testRegularity_linear (by norm_num), hsc, by norm_num⟩
  have hF0 : bmamlTaskObj (f 0) (fHat 0) 4 = innerSol (fun φ : ℝ ↦ 1 - Real.cos φ) 4 := by
    ext θ; simp [bmamlTaskObj_apply, f, fHat]
  have hF1 : bmamlTaskObj (f 1) (fHat 1) 4 = fun θ : ℝ ↦ -(4 / 5 : ℝ) * θ := by
    ext θ
    simp [bmamlTaskObj_apply, f, fHat, h10, innerSol_zero_train (by norm_num : (0 : ℝ) < 4)]
  have hF : bmamlObj f fHat 4 = fun θ : ℝ ↦
      (2 : ℝ)⁻¹ * (innerSol (fun φ : ℝ ↦ 1 - Real.cos φ) 4 θ + -(4 / 5 : ℝ) * θ) := by
    ext θ; rw [bmamlObj_apply, Fin.sum_univ_two, congrFun hF0 θ, congrFun hF1 θ]; norm_num
  have hgrad0 : ∀ θ : ℝ, gradient (bmamlTaskObj (f 0) (fHat 0) 4) θ =
      (1 + (1 / 4 : ℝ) * Real.cos (innerSol (fun φ : ℝ ↦ 1 - Real.cos φ) 4 θ))⁻¹ := fun θ ↦ by
    rw [hF0, gradient_eq_deriv', (hasDerivAt_innerSol_one_sub_cos θ).deriv]
  have hgrad1 : ∀ θ : ℝ, gradient (bmamlTaskObj (f 1) (fHat 1) 4) θ = -(4 / 5 : ℝ) := fun θ ↦ by
    rw [hF1, gradient_eq_deriv', (hasDerivAt_const_mul_id (-(4 / 5 : ℝ)) θ).deriv]
  have hgradF : ∀ θ : ℝ, gradient (bmamlObj f fHat 4) θ =
      (1 / 2 : ℝ) * ((1 + (1 / 4 : ℝ) *
        Real.cos (innerSol (fun φ : ℝ ↦ 1 - Real.cos φ) 4 θ))⁻¹ - 4 / 5) := fun θ ↦ by
    rw [hF, gradient_eq_deriv']
    have hd : HasDerivAt
        (fun y : ℝ ↦
          (2 : ℝ)⁻¹ * (innerSol (fun φ : ℝ ↦ 1 - Real.cos φ) 4 y + -(4 / 5 : ℝ) * y))
        ((2 : ℝ)⁻¹ * ((1 + (1 / 4 : ℝ) *
          Real.cos (innerSol (fun φ : ℝ ↦ 1 - Real.cos φ) 4 θ))⁻¹ + -(4 / 5 : ℝ))) θ :=
      ((hasDerivAt_innerSol_one_sub_cos θ).add
        (hasDerivAt_const_mul_id (-(4 / 5 : ℝ)) θ)).const_mul (2 : ℝ)⁻¹
    rw [hd.deriv]; ring
  have hsim : HasTaskSimilarity f fHat 4 (16 / 15) := by
    rw [hasTaskSimilarity_iff]
    refine ⟨by norm_num, fun θ ↦ ?_⟩
    rw [Fin.sum_univ_two, hgrad0 θ, hgrad1 θ, hgradF θ]
    set c : ℝ := Real.cos (innerSol (fun φ : ℝ ↦ 1 - Real.cos φ) 4 θ)
    set g₀ : ℝ := (1 + (1 / 4 : ℝ) * c)⁻¹
    have hc_lo : -1 ≤ c := Real.neg_one_le_cos _
    have hc_hi : c ≤ 1 := Real.cos_le_one _
    have hden_pos : 0 < 1 + (1 / 4 : ℝ) * c := by linarith
    have hg₀_lo : 4 / 5 ≤ g₀ :=
      (le_inv_comm₀ (by norm_num) hden_pos).mpr (by norm_num; linarith)
    have hg₀_hi : g₀ ≤ 4 / 3 :=
      (inv_le_comm₀ hden_pos (by norm_num)).mpr (by norm_num; linarith)
    simp only [Nat.cast_ofNat, Real.norm_eq_abs, sq_abs]
    nlinarith
  have hsc0 : IsInnerStronglyConvex 4 3 (fun φ : ℝ ↦ 1 - Real.cos φ) := (htask_assump 0).2.2.1
  have hdiff0 := trainRegularity_one_sub_cos.differentiable
  have hz0 : innerSol (fun φ : ℝ ↦ 1 - Real.cos φ) 4 0 = 0 :=
    ((hsc0.eq_innerSol_iff_stationary hdiff0 0 0).mpr
      (by rw [gradient_one_sub_cos, Real.sin_zero]; norm_num)).symm
  have hz1 : innerSol (fun φ : ℝ ↦ 1 - Real.cos φ) 4 (Real.pi / 2 + 1 / 4) = Real.pi / 2 :=
    ((hsc0.eq_innerSol_iff_stationary hdiff0 (Real.pi / 2 + 1 / 4) (Real.pi / 2)).mpr
      (by rw [gradient_one_sub_cos, Real.sin_pi_div_two, smul_eq_mul]; ring)).symm
  have hgF0 : gradient (bmamlObj f fHat 4) 0 = 0 := by
    rw [hgradF 0, hz0, Real.cos_zero]; norm_num
  have hgF1 : gradient (bmamlObj f fHat 4) (Real.pi / 2 + 1 / 4) = 1 / 10 := by
    rw [hgradF (Real.pi / 2 + 1 / 4), hz1, Real.cos_pi_div_two]; norm_num
  refine ⟨htask_assump, hsim, hgF0, hgF1, fun c₀ c₁ hle ↦ ?_⟩
  rw [hgF0, hgF1] at hle
  have hmin_le : min (c₀ * 0 + c₁ * ‖(1 / 10 : ℝ)‖) (c₀ * 0 + c₁ * ‖(0 : ℝ)‖) ≤ 0 := by
    rw [show c₀ * 0 + c₁ * ‖(0 : ℝ)‖ = 0 by simp]; exact min_le_right _ 0
  have hrhs_le := mul_nonpos_of_nonpos_of_nonneg hmin_le
    (norm_nonneg ((Real.pi / 2 + 1 / 4 : ℝ) - 0))
  linarith [(by norm_num : ‖(1 / 10 : ℝ) - 0‖ = 1 / 10)]

/-! ### Discrepancy 2a: Parameter-Uniform Forward and Symmetric Bias Bounds Omitting `L₀` -/

/-- Refutation of any universal parameter-uniform constant `C > 0` bounding the exact forward
estimator bias by `C * (lam * ν * (L₁ / μ + L₀ * LHat₂ / μ ^ 2))` across all instances satisfying
`TrainHigherRegularity`, `TestHigherRegularity`, and `IsInnerStronglyConvex` with
`ν ∈ (0, μ / (2 * L₁))`: when `fHat = 0` (`LHat₂ = 0`), `lam = μ = 1`, and `f φ = K * Real.sin φ`
for large `K`, the bias at `θ = Real.pi / 4` grows quadratically as `K ^ 2 * ν` whereas the
putative bracket grows only linearly as `K * ν`. -/
theorem errata_forward_bias_missing_L0_div_mu_counterexample :
    ¬ ∃ C > (0 : ℝ), ∀ (K : ℝ), 0 < K → ∀ (f fHat : ℝ → ℝ),
      TrainHigherRegularity 0 0 0 fHat →
      TestHigherRegularity K K K f →
      IsInnerStronglyConvex 1 1 fHat →
      ∀ ν ∈ Set.Ioo (0 : ℝ) (1 / (2 * K)), ∀ θ : ℝ,
        ‖gradient (bmamlTaskObj f fHat 1) θ - forwardApprox f fHat 1 ν θ‖ ≤
          C * (1 * ν * (K / 1 + K * 0 / 1 ^ 2)) := by
  rintro ⟨C, hC_pos, hbound⟩
  set K : ℝ := 8 * C + 4
  have hK_gt4 : 4 < K := by dsimp only [K]; linarith
  have hK_pos : 0 < K := by linarith
  set fHat : ℝ → ℝ := fun _ ↦ 0
  set f : ℝ → ℝ := fun φ ↦ K * Real.sin φ
  set ν : ℝ := 1 / (4 * K ^ 2)
  set θ : ℝ := Real.pi / 4
  have hν_pos : 0 < ν := by positivity
  have hν_mem : ν ∈ Set.Ioo (0 : ℝ) (1 / (2 * K)) := by
    refine ⟨hν_pos, ?_⟩
    dsimp only [ν]
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  have hhtest : TestHigherRegularity K K K f := testHigherRegularity_const_mul_sin hK_pos.le
  have hhinner : IsInnerStronglyConvex 1 1 fHat := isInnerStronglyConvex_zero zero_lt_one
  have hspec := hbound K hK_pos f fHat trainHigherRegularity_zero hhtest hhinner ν hν_mem θ
  have hνK_eq : ν * K = 1 / (4 * K) := by
    dsimp only [ν]; field_simp [hK_pos.ne']
  have hνK_lt : |ν| * K < 1 := by
    rw [abs_of_pos hν_pos, hνK_eq, div_lt_one (by positivity)]
    linarith
  set z : ℝ := perturbedSol f fHat 1 ν θ
  have hstat := gradient_perturbedInnerObj_perturbedSol hhinner hhtest.toTestRegularity
    (differentiable_const 0) hνK_lt θ
  have hgrad_fHat0 : gradient fHat z = 0 := gradient_fun_const z (0 : ℝ)
  rw [show perturbedSol f fHat 1 ν θ = z from rfl, gradient_const_mul_sin, hgrad_fHat0,
    smul_eq_mul, smul_eq_mul, one_mul, add_zero] at hstat
  have hz_sub : z - θ = -(ν * (K * Real.cos z)) := eq_neg_of_add_eq_zero_right hstat
  have hforw : forwardApprox f fHat 1 ν θ = K * Real.cos z := by
    rw [forwardApprox_apply, innerSol_zero_train zero_lt_one, hz_sub,
      smul_eq_mul, smul_eq_mul, neg_mul, one_mul, inv_mul_eq_div]
    field_simp [hν_pos.ne']
  have htask : bmamlTaskObj f fHat 1 = f := by
    ext x; rw [bmamlTaskObj_apply, innerSol_zero_train zero_lt_one]
  have hgrad_task : gradient (bmamlTaskObj f fHat 1) θ = K * Real.cos θ := by
    rw [htask, gradient_const_mul_sin]
  have hz_dist : |z - θ| ≤ 1 / 16 := by
    calc |z - θ|
        = ν * K * |Real.cos z| := by
          rw [hz_sub, abs_neg, ← mul_assoc, abs_mul, abs_of_pos (mul_pos hν_pos hK_pos)]
      _ ≤ ν * K * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one z) (by positivity)
      _ = 1 / (4 * K) := by rw [mul_one, hνK_eq]
      _ ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hz_lo : Real.pi / 6 < z := by
    have h1 := (abs_le.mp hz_dist).1; dsimp only [θ] at h1; linarith
  have hz_hi : z < Real.pi / 3 := by
    have h2 := (abs_le.mp hz_dist).2; dsimp only [θ] at h2; linarith
  have hcos_z_ge : 1 / 2 ≤ Real.cos z := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hz_hi.le
  have hθ_sub_z_ge : (1 / 2 : ℝ) * (ν * K) ≤ θ - z := by
    have hθz : θ - z = (ν * K) * Real.cos z := by linarith
    rw [hθz]; nlinarith [mul_pos hν_pos hK_pos]
  have hz_lt_θ : z < θ := by linarith [mul_pos hν_pos hK_pos]
  obtain ⟨ξ, ⟨hξ_lo, hξ_hi⟩, hξ_slope⟩ := exists_hasDerivAt_eq_slope Real.cos
    (fun x ↦ -Real.sin x) hz_lt_θ Real.continuous_cos.continuousOn
    (fun x _ ↦ Real.hasDerivAt_cos x)
  have hsin_ξ_ge : 1 / 2 ≤ Real.sin ξ := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith)
      (by dsimp only [θ] at hξ_hi; linarith) (hz_lo.trans hξ_lo).le
  have hcos_diff_eq : Real.cos z - Real.cos θ = Real.sin ξ * (θ - z) := by
    have hmul := (eq_div_iff (sub_ne_zero.mpr hz_lt_θ.ne')).mp hξ_slope
    linarith
  have hcos_diff_ge : (1 / 4 : ℝ) * (ν * K) ≤ Real.cos z - Real.cos θ := by
    rw [hcos_diff_eq]
    calc (1 / 4 : ℝ) * (ν * K) = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (ν * K)) := by ring
      _ ≤ Real.sin ξ * (θ - z) := mul_le_mul hsin_ξ_ge hθ_sub_z_ge (by positivity) (by linarith)
  have hlhs_ge : (1 / 4 : ℝ) * K ^ 2 * ν ≤
      ‖gradient (bmamlTaskObj f fHat 1) θ - forwardApprox f fHat 1 ν θ‖ := by
    rw [hgrad_task, hforw, Real.norm_eq_abs]
    have hsub : K * Real.cos θ - K * Real.cos z = -(K * (Real.cos z - Real.cos θ)) := by ring
    have hcd_nn : 0 ≤ Real.cos z - Real.cos θ :=
      le_trans (by positivity) hcos_diff_ge
    rw [hsub, abs_neg, abs_of_nonneg (mul_nonneg hK_pos.le hcd_nn)]
    nlinarith [mul_le_mul_of_nonneg_left hcos_diff_ge hK_pos.le]
  rw [show C * (1 * ν * (K / 1 + K * 0 / 1 ^ 2)) = C * K * ν by ring] at hspec
  have hgt : C * (K * ν) < ((1 / 4 : ℝ) * K) * (K * ν) :=
    mul_lt_mul_of_pos_right (by dsimp only [K]; linarith) (mul_pos hK_pos hν_pos)
  linarith

/-- Refutation of any universal parameter-uniform constant `C > 0` bounding the exact symmetric
estimator bias by `C * (lam * ν ^ 2 * (L₂ / μ + (L₁ * LHat₂ + L₀ * LHat₃) / μ ^ 2 +
L₀ * LHat₂ ^ 2 / μ ^ 3))` across all instances satisfying `TrainHigherRegularity`,
`TestHigherRegularity`, and `IsInnerStronglyConvex` with `ν ∈ (0, μ / (2 * L₁))`: when `fHat = 0`
(`LHat₂ = LHat₃ = 0`), `lam = μ = 1`, and `f φ = K * Real.sin φ` for large `K`, the bias at
`θ = 0` equals `K * (1 - Real.cos (perturbedSol f fHat 1 ν 0)) ≥ (1 / 32) * K ^ 3 * ν ^ 2`,
strictly outgrowing `C * K * ν ^ 2`. -/
theorem errata_symmetric_bias_missing_L0_div_mu_sq_counterexample :
    ¬ ∃ C > (0 : ℝ), ∀ (K : ℝ), 0 < K → ∀ (f fHat : ℝ → ℝ),
      TrainHigherRegularity 0 0 0 fHat →
      TestHigherRegularity K K K f →
      IsInnerStronglyConvex 1 1 fHat →
      ∀ ν ∈ Set.Ioo (0 : ℝ) (1 / (2 * K)), ∀ θ : ℝ,
        ‖gradient (bmamlTaskObj f fHat 1) θ - symmetricApprox f fHat 1 ν θ‖ ≤
          C * (1 * ν ^ 2 * (K / 1 + (K * 0 + K * 0) / 1 ^ 2 + K * 0 ^ 2 / 1 ^ 3)) := by
  rintro ⟨C, hC_pos, hbound⟩
  set K : ℝ := 4 * C + 6
  have hK_gt6 : 6 < K := by dsimp only [K]; linarith
  have hK_pos : 0 < K := by linarith
  set fHat : ℝ → ℝ := fun _ ↦ 0
  set f : ℝ → ℝ := fun φ ↦ K * Real.sin φ
  set ν : ℝ := 1 / (4 * K ^ 2)
  have hν_pos : 0 < ν := by positivity
  have hν_mem : ν ∈ Set.Ioo (0 : ℝ) (1 / (2 * K)) :=
    ⟨hν_pos, one_div_lt_one_div_of_lt (by positivity) (by nlinarith)⟩
  have hhtest : TestHigherRegularity K K K f := testHigherRegularity_const_mul_sin hK_pos.le
  have hhinner : IsInnerStronglyConvex 1 1 fHat := isInnerStronglyConvex_zero zero_lt_one
  have hspec := hbound K hK_pos f fHat trainHigherRegularity_zero hhtest hhinner ν hν_mem 0
  have hνK_eq : ν * K = 1 / (4 * K) := by dsimp only [ν]; field_simp [hK_pos.ne']
  have hνK_lt : |ν| * K < 1 := by
    rw [abs_of_pos hν_pos, hνK_eq, div_lt_one (by positivity)]; linarith
  have hνK_neg_lt : |-ν| * K < 1 := by rwa [abs_neg]
  set z : ℝ := perturbedSol f fHat 1 ν 0
  have hstat := gradient_perturbedInnerObj_perturbedSol hhinner hhtest.toTestRegularity
    (differentiable_const 0) hνK_lt 0
  rw [show perturbedSol f fHat 1 ν 0 = z from rfl, gradient_const_mul_sin,
    gradient_fun_const z (0 : ℝ), smul_eq_mul, smul_eq_mul, one_mul, sub_zero, add_zero] at hstat
  have hz_eq : z = -(ν * (K * Real.cos z)) := eq_neg_of_add_eq_zero_right hstat
  have hz_neg : perturbedSol f fHat 1 (-ν) 0 = -z := by
    symm
    rw [eq_perturbedSol_iff_stationary hhinner hhtest.toTestRegularity
      (differentiable_const 0) hνK_neg_lt 0 (-z), gradient_const_mul_sin, Real.cos_neg,
      gradient_fun_const (-z) (0 : ℝ), smul_eq_mul, smul_eq_mul, one_mul, sub_zero, add_zero]
    linarith
  have h2z : z - (-z) = -2 * (ν * K * Real.cos z) := by linarith [hz_eq]
  have hsym : symmetricApprox f fHat 1 ν 0 = K * Real.cos z := by
    rw [symmetricApprox_apply, show perturbedSol f fHat 1 ν 0 = z from rfl, hz_neg, h2z,
      smul_eq_mul, smul_eq_mul, neg_mul, one_mul, inv_mul_eq_div]
    field_simp [hν_pos.ne']
  have htask : bmamlTaskObj f fHat 1 = f := by
    ext x; rw [bmamlTaskObj_apply, innerSol_zero_train zero_lt_one]
  have hgrad0 : gradient (bmamlTaskObj f fHat 1) 0 = K := by
    rw [htask, gradient_const_mul_sin, Real.cos_zero, mul_one]
  have habs_z : |z| = (ν * K) * |Real.cos z| := by
    conv_lhs => rw [hz_eq]
    rw [abs_neg, ← mul_assoc, abs_mul, abs_of_pos (mul_pos hν_pos hK_pos)]
  have hz_abs_le : |z| ≤ 1 / 24 := by
    calc |z| = (ν * K) * |Real.cos z| := habs_z
      _ ≤ (ν * K) * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one z) (by positivity)
      _ = 1 / (4 * K) := by rw [mul_one, hνK_eq]
      _ ≤ 1 / 24 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hcos_z_ge : 1 / 2 ≤ Real.cos z := by
    rw [← Real.cos_abs z, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg z) (by linarith) (by linarith)
  have hz_abs_ge : (1 / 2 : ℝ) * (ν * K) ≤ |z| := by
    rw [habs_z, abs_of_nonneg (by linarith)]; nlinarith [mul_pos hν_pos hK_pos]
  have hz_sq_ge : (1 / 4 : ℝ) * (ν ^ 2 * K ^ 2) ≤ z ^ 2 := by
    nlinarith [mul_self_le_mul_self (by positivity) hz_abs_ge, sq_abs z]
  have hone_sub_cos : (1 / 8 : ℝ) * z ^ 2 ≤ 1 - Real.cos z := by
    have hbound_cos := Real.cos_le_one_sub_mul_cos_sq (x := z) (by linarith)
    have hcoeff : (1 / 8 : ℝ) ≤ 2 / Real.pi ^ 2 :=
      (div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_right hcoeff (sq_nonneg z)]
  have hlhs_ge : (1 / 32 : ℝ) * K ^ 3 * ν ^ 2 ≤
      ‖gradient (bmamlTaskObj f fHat 1) 0 - symmetricApprox f fHat 1 ν 0‖ := by
    rw [hgrad0, hsym, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [Real.cos_le_one z])]
    have hstep : (1 / 32 : ℝ) * (ν ^ 2 * K ^ 2) ≤ 1 - Real.cos z := by linarith
    linarith [mul_le_mul_of_nonneg_left hstep hK_pos.le]
  rw [show C * (1 * ν ^ 2 * (K / 1 + (K * 0 + K * 0) / 1 ^ 2 + K * 0 ^ 2 / 1 ^ 3)) =
      C * K * ν ^ 2 by ring] at hspec
  have hgt : C * (K * ν ^ 2) < ((1 / 32 : ℝ) * K ^ 2) * (K * ν ^ 2) :=
    mul_lt_mul_of_pos_right (by dsimp only [K]; nlinarith) (by positivity)
  linarith

/-! ### Discrepancy 2b: Inexact Forward Overall Bias Omitting `lam` on `2 * δ / ν` -/

/-- Concrete `1D` counterexample (`f = 0`, `fHat = 0`, `lam = 2`, `μ = 2`, `ν = 1`, `δ = 1`,
`θ = 0`, `φNu = 1`, `φZero = -1`) satisfying `TrainHigherRegularity 0 0 0 fHat`,
`TestHigherRegularity 0 0 0 f`, `IsInnerStronglyConvex 2 2 fHat`, `2 * 0 ≤ 2`, and deterministic
`δ`-accuracy `IsApproxPerturbedSol` at both `ν = 1` and `ν = 0`, where the inexact forward
estimator error equals `4 = 2 * lam * δ / ν`, strictly exceeding the unscaled `2 * δ / ν = 2`. -/
theorem errata_app_ovb_missing_lambda_counterexample :
    let f : ℝ → ℝ := fun _ ↦ 0
    let fHat : ℝ → ℝ := fun _ ↦ 0
    TrainHigherRegularity 0 0 0 fHat ∧
    TestHigherRegularity 0 0 0 f ∧
    IsInnerStronglyConvex 2 2 fHat ∧
    (2 : ℝ) * 0 ≤ 2 ∧
    IsApproxPerturbedSol f fHat 2 1 1 0 (1 : ℝ) ∧
    IsApproxPerturbedSol f fHat 2 0 1 0 (-1 : ℝ) ∧
    ‖gradient (bmamlTaskObj f fHat 2) 0 - inexactForwardEst 2 1 (1 : ℝ) (-1 : ℝ)‖ = 4 ∧
    ¬ (‖gradient (bmamlTaskObj f fHat 2) 0 - inexactForwardEst 2 1 (1 : ℝ) (-1 : ℝ)‖ ≤
        ((0 : ℝ) / 2) * (0 + 0 * 0 / 2) * 1 + 2 * 1 / 1) := by
  have htest0 : TestHigherRegularity 0 0 0 (fun _ : ℝ ↦ (0 : ℝ)) := by
    simpa only [zero_mul] using testHigherRegularity_const_mul_sin (K := 0) le_rfl
  have hinner2 : IsInnerStronglyConvex 2 2 (fun _ : ℝ ↦ (0 : ℝ)) :=
    isInnerStronglyConvex_zero zero_lt_two
  have hp1 : perturbedSol (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (0 : ℝ)) 2 1 0 = 0 := by
    symm
    rw [eq_perturbedSol_iff_stationary hinner2 htest0.toTestRegularity
      (differentiable_const 0) (by norm_num) 0 0]
    simp [gradient_fun_const]
  have hp0 : perturbedSol (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (0 : ℝ)) 2 0 0 = 0 := by
    rw [perturbedSol_zero, innerSol_zero_train zero_lt_two]
  have happrox1 :
      IsApproxPerturbedSol (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (0 : ℝ)) 2 1 1 0 1 := by
    rw [isApproxPerturbedSol_iff, hp1]; norm_num
  have happrox0 :
      IsApproxPerturbedSol (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (0 : ℝ)) 2 0 1 0 (-1) := by
    rw [isApproxPerturbedSol_iff, hp0]; norm_num
  have hgrad :
      gradient (bmamlTaskObj (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (0 : ℝ)) 2) 0 = 0 := by
    rw [bmamlTaskObj_def]; exact gradient_fun_const (0 : ℝ) (0 : ℝ)
  have herr :
      ‖gradient (bmamlTaskObj (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (0 : ℝ)) 2) 0 -
        inexactForwardEst 2 1 (1 : ℝ) (-1 : ℝ)‖ = 4 := by
    rw [hgrad, inexactForwardEst_apply]; norm_num
  exact ⟨trainHigherRegularity_zero, htest0, hinner2, by norm_num, happrox1, happrox0, herr,
    by rw [herr]; norm_num⟩

/-! ### Discrepancy 3: Stochastic Outer Complexity Omitting Deterministic Term -/

/-- For every putative universal constant `C > 0` and every `L₀_smooth > 0` and `L₁_smooth : ℝ`,
there exist a two-task instance `f, fHat : Fin 2 → ℝ → ℝ` on `ℝ` (`M = 2`, `B = 1`, `lam = 1`,
`μ = 1`, `ε = 1 / 2`, `b = 0`, `θ₀ = 0`, `FStar = -1`) and `ζ > 0` satisfying all standing
assumptions with strictly positive `outerTaskVariance 2 1 ζ` such that
`C * (bmamlObj f fHat 1 0 - (-1)) * outerTaskVariance 2 1 ζ *
max (L₀_smooth / (1 / 2) ^ 4) (L₁_smooth ^ 4 / L₀_smooth ^ 3) < 1` (forcing any natural step count
`T` bounded by that expression to satisfy `T = 0`), while `‖gradient (bmamlObj f fHat 1) 0‖ = 1`
strictly exceeds `1 / 2`. -/
theorem errata_thm1_stochastic_missing_det_term_counterexample
    {C L₀_smooth L₁_smooth : ℝ} (hC : 0 < C) (hL₀ : 0 < L₀_smooth) :
    ∃ (ζ : ℝ) (f fHat : Fin 2 → ℝ → ℝ),
      (∀ i : Fin 2, TrainRegularity 0 0 (fHat i) ∧ TestRegularity 2 2 (f i) ∧
        IsInnerStronglyConvex 1 1 (fHat i) ∧ (2 : ℝ) * 0 ≤ 1) ∧
      HasTaskSimilarity f fHat 1 ζ ∧
      0 < outerTaskVariance 2 1 ζ ∧
      (∀ θ : ℝ, (-1 : ℝ) ≤ bmamlObj f fHat 1 θ) ∧
      (∀ θ θ' : ℝ,
        ‖gradient (bmamlObj f fHat 1) θ - gradient (bmamlObj f fHat 1) θ'‖ ≤ ‖θ - θ'‖) ∧
      C * (bmamlObj f fHat 1 0 - (-1)) * outerTaskVariance 2 1 ζ *
          max (L₀_smooth / (1 / 2 : ℝ) ^ 4) (L₁_smooth ^ 4 / L₀_smooth ^ 3) < 1 ∧
      (∀ T : ℕ,
        (T : ℝ) ≤ C * (bmamlObj f fHat 1 0 - (-1)) * outerTaskVariance 2 1 ζ *
          max (L₀_smooth / (1 / 2 : ℝ) ^ 4) (L₁_smooth ^ 4 / L₀_smooth ^ 3) → T = 0) ∧
      ‖gradient (bmamlObj f fHat 1) 0‖ = 1 ∧
      ¬ (‖gradient (bmamlObj f fHat 1) 0‖ ≤ (1 / 2 : ℝ) + 0) := by
  set M_fac : ℝ := max (L₀_smooth / (1 / 2 : ℝ) ^ 4) (L₁_smooth ^ 4 / L₀_smooth ^ 3)
  have hM_pos : 0 < M_fac := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set α : ℝ := 1 / (C * M_fac + 2)
  have hden_gt2 : 2 < C * M_fac + 2 := by linarith [mul_pos hC hM_pos]
  have hα_pos : 0 < α := by positivity
  have hα_lt1 : α < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  set fHat : Fin 2 → ℝ → ℝ := fun _ _ ↦ 0
  set f : Fin 2 → ℝ → ℝ := fun i φ ↦
    if i = 0 then (1 + α) * Real.sin φ else (1 - α) * Real.sin φ
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hF0 : bmamlTaskObj (f 0) (fHat 0) 1 = fun θ : ℝ ↦ (1 + α) * Real.sin θ := by
    ext θ; simp [bmamlTaskObj_apply, f, fHat, innerSol_zero_train zero_lt_one]
  have hF1 : bmamlTaskObj (f 1) (fHat 1) 1 = fun θ : ℝ ↦ (1 - α) * Real.sin θ := by
    ext θ; simp [bmamlTaskObj_apply, f, fHat, h10, innerSol_zero_train zero_lt_one]
  have hF : bmamlObj f fHat 1 = Real.sin := by
    ext θ; rw [bmamlObj_apply, Fin.sum_univ_two, congrFun hF0 θ, congrFun hF1 θ]; ring
  have hrate_lt1 : C * (bmamlObj f fHat 1 0 - (-1)) * outerTaskVariance 2 1 α * M_fac < 1 := by
    rw [hF, Real.sin_zero, outerTaskVariance_apply]
    have hα_sq : α ^ 2 < α := by nlinarith
    have hα_prod : C * M_fac * α < 1 := by
      dsimp only [α]; rw [mul_one_div, div_lt_one (by linarith)]; linarith
    have hvar : (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / (((2 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) * α ^ 2 =
        α ^ 2 / 2 := by norm_num; ring
    rw [hvar]; nlinarith [mul_pos hC hM_pos]
  have hgradF0 : ‖gradient (bmamlObj f fHat 1) 0‖ = 1 := by
    rw [hF, gradient_eq_deriv', (Real.hasDerivAt_sin 0).deriv, Real.cos_zero]; norm_num
  refine ⟨α, f, fHat, ?_, ?_, ?_, fun θ ↦ hF ▸ Real.neg_one_le_sin θ, ?_, hrate_lt1, ?_,
    hgradF0, by rw [hgradF0]; norm_num⟩
  · intro i
    refine ⟨trainHigherRegularity_zero.toTrainRegularity, ?_,
      isInnerStronglyConvex_zero zero_lt_one, by norm_num⟩
    have hcoeff : ∃ K : ℝ, 0 ≤ K ∧ K ≤ 2 ∧ f i = fun φ : ℝ ↦ K * Real.sin φ := by
      by_cases hi : i = 0
      · exact ⟨1 + α, by linarith, by linarith, by ext φ; simp [f, hi]⟩
      · exact ⟨1 - α, by linarith, by linarith, by ext φ; simp [f, hi]⟩
    obtain ⟨K, hK0, hK2, hfi⟩ := hcoeff
    rw [hfi]
    have hK := (testHigherRegularity_const_mul_sin hK0).toTestRegularity
    rw [testRegularity_iff] at hK ⊢
    refine ⟨by norm_num, by norm_num, hK.2.2.1, fun x ↦ (hK.2.2.2.1 x).trans hK2, fun x y ↦ ?_⟩
    exact (hK.2.2.2.2 x y).trans (mul_le_mul_of_nonneg_right hK2 (norm_nonneg _))
  · rw [hasTaskSimilarity_iff]
    refine ⟨hα_pos.le, fun θ ↦ ?_⟩
    rw [Fin.sum_univ_two, hF0, hF1, hF, gradient_const_mul_sin, gradient_const_mul_sin,
      gradient_eq_deriv', (Real.hasDerivAt_sin θ).deriv]
    simp only [Nat.cast_ofNat, Real.norm_eq_abs, sq_abs]
    calc (2 : ℝ)⁻¹ * (((1 + α) * Real.cos θ - Real.cos θ) ^ 2 +
            ((1 - α) * Real.cos θ - Real.cos θ) ^ 2)
        = α ^ 2 * (Real.cos θ) ^ 2 := by ring
      _ ≤ α ^ 2 := mul_le_of_le_one_right (sq_nonneg α) (Real.cos_sq_le_one θ)
  · rw [outerTaskVariance_apply]; positivity
  · intro θ θ'
    rw [hF, gradient_eq_deriv', gradient_eq_deriv', (Real.hasDerivAt_sin θ).deriv,
      (Real.hasDerivAt_sin θ').deriv, Real.norm_eq_abs, Real.norm_eq_abs]
    exact Real.abs_cos_sub_cos_le θ θ'
  · intro T hT
    have hlt1 : (T : ℝ) < 1 := hT.trans_lt hrate_lt1
    exact Nat.lt_one_iff.mp (by exact_mod_cast hlt1)

/-! ### Supplementary Sharpness Note: Non-Degenerate Inner Curvature Is Essential -/

private noncomputable def realCubeRoot (θ : ℝ) : ℝ :=
  if 0 ≤ θ then θ ^ (1 / 3 : ℝ) else -((-θ) ^ (1 / 3 : ℝ))

private lemma realCubeRoot_pow_three (θ : ℝ) : (realCubeRoot θ) ^ 3 = θ := by
  dsimp only [realCubeRoot]
  split_ifs with hθ
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hθ]; norm_num
  · push Not at hθ
    have hpow : ((-θ) ^ (1 / 3 : ℝ)) ^ 3 = -θ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ -θ)]; norm_num
    linear_combination -hpow

/-- Smooth quartic-cubic example (`fHat φ = -(1 / 2) * φ ^ 2 + (1 / 4) * φ ^ 4`, `f φ = φ ^ 3`,
`lam = 1`) demonstrating that the standing inner strong-convexity hypothesis
`IsInnerStronglyConvex` (non-degenerate regularized inner Hessian) is essential for the
perturbation meta-gradient identity: although `fHat` and `f` are `C^∞` and both
`innerObj fHat 1 θ` (for every `θ : ℝ`) and `perturbedInnerObj f fHat 1 ν 0` (for every `ν : ℝ`)
admit globally unique minimizers with smooth paths `bmamlTaskObj f fHat 1 θ = θ` and
`perturbedSol f fHat 1 ν 0 = -3 * ν`, `IsInnerStronglyConvex 1 μ fHat` fails for every `μ` because
`(fHat + (1 / 2) * ‖·‖ ^ 2)''(0) = 0`, and at `θ = 0` one has
`gradient (bmamlTaskObj f fHat 1) 0 = 1` whereas
`-(1 : ℝ) • deriv (fun ν ↦ perturbedSol f fHat 1 ν 0) 0 = 3`. -/
theorem prop1_requires_nondegenerate_inner_curvature :
    let fHat : ℝ → ℝ := fun φ ↦ -(1 / 2 : ℝ) * φ ^ 2 + (1 / 4 : ℝ) * φ ^ 4
    let f : ℝ → ℝ := fun φ ↦ φ ^ 3
    ContDiff ℝ (⊤ : ℕ∞) fHat ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧
    (¬ ∃ μ : ℝ, IsInnerStronglyConvex 1 μ fHat) ∧
    (∀ θ : ℝ, (∃! φ : ℝ, IsMinOn (innerObj fHat 1 θ) univ φ) ∧
      bmamlTaskObj f fHat 1 θ = θ) ∧
    (∀ ν : ℝ, (∃! φ : ℝ, IsMinOn (perturbedInnerObj f fHat 1 ν 0) univ φ) ∧
      perturbedSol f fHat 1 ν 0 = -3 * ν) ∧
    DifferentiableAt ℝ (bmamlTaskObj f fHat 1) 0 ∧
    DifferentiableAt ℝ (fun ν : ℝ ↦ perturbedSol f fHat 1 ν 0) 0 ∧
    gradient (bmamlTaskObj f fHat 1) 0 = 1 ∧
    -(1 : ℝ) • deriv (fun ν : ℝ ↦ perturbedSol f fHat 1 ν 0) 0 = 3 ∧
    gradient (bmamlTaskObj f fHat 1) 0 ≠
      -(1 : ℝ) • deriv (fun ν : ℝ ↦ perturbedSol f fHat 1 ν 0) 0 := by
  intro fHat f
  have hcfHat : ContDiff ℝ (⊤ : ℕ∞) fHat :=
    (contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul (contDiff_id.pow 4))
  have hcf : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_id.pow 3
  have hinner0 : ∀ φ : ℝ, innerObj fHat 1 0 φ = (1 / 4 : ℝ) * φ ^ 4 := fun φ ↦ by
    rw [innerObj_apply, sub_zero, Real.norm_eq_abs, sq_abs]; dsimp only [fHat]; ring
  have hno_sc : ¬ ∃ μ : ℝ, IsInnerStronglyConvex 1 μ fHat := by
    rintro ⟨μ, hsc⟩
    rw [isInnerStronglyConvex_iff] at hsc
    obtain ⟨hμ_pos, hsc0⟩ := hsc
    have hmin0 : IsMinOn (innerObj fHat 1 0) univ 0 := by
      rw [isMinOn_iff]; intro φ _; rw [hinner0 φ, hinner0 0]; norm_num; positivity
    set y : ℝ := min 1 μ
    have hy_pos : 0 < y := lt_min zero_lt_one hμ_pos
    have hqg := isMinOn_quadratic_growth_of_strongConvexOn (hsc0 0) hmin0 y
    rw [hinner0 0, hinner0 y, sub_zero, Real.norm_eq_abs, sq_abs] at hqg
    have hy4 : y ^ 4 ≤ μ * y ^ 2 := by
      have hy2_le : y ^ 2 ≤ μ := by nlinarith [min_le_left 1 μ, min_le_right 1 μ]
      nlinarith [sq_nonneg y]
    nlinarith [sq_pos_of_pos hy_pos]
  have hinner_all : ∀ θ : ℝ, (∃! φ : ℝ, IsMinOn (innerObj fHat 1 θ) univ φ) ∧
      bmamlTaskObj f fHat 1 θ = θ := fun θ ↦ by
    set c : ℝ := realCubeRoot θ
    have hc3 : c ^ 3 = θ := realCubeRoot_pow_three θ
    have hsos : ∀ φ : ℝ, innerObj fHat 1 θ φ - innerObj fHat 1 θ c =
        (1 / 4 : ℝ) * (φ - c) ^ 2 * ((φ + c) ^ 2 + 2 * c ^ 2) := fun φ ↦ by
      rw [innerObj_apply, innerObj_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        ← hc3]
      dsimp only [fHat]; ring
    have hmin_c : IsMinOn (innerObj fHat 1 θ) univ c := by
      rw [isMinOn_iff]; intro φ _
      linarith [hsos φ,
        (by positivity : 0 ≤ (1 / 4 : ℝ) * (φ - c) ^ 2 * ((φ + c) ^ 2 + 2 * c ^ 2))]
    have heu : ∃! φ : ℝ, IsMinOn (innerObj fHat 1 θ) univ φ := by
      refine ⟨c, hmin_c, fun φ hφ ↦ ?_⟩
      have hle : innerObj fHat 1 θ φ ≤ innerObj fHat 1 θ c := hφ (mem_univ c)
      have hprod_le : (1 / 4 : ℝ) * (φ - c) ^ 2 * ((φ + c) ^ 2 + 2 * c ^ 2) ≤ 0 := by
        linarith [hsos φ]
      by_contra hne
      have hpos1 : 0 < (φ - c) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      have hpos2 : 0 < (φ + c) ^ 2 + 2 * c ^ 2 := by
        by_cases hc0 : c = 0
        · rw [hc0] at hpos1 ⊢; simpa using hpos1
        · have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc0
          positivity
      linarith [(by positivity : 0 < (1 / 4 : ℝ) * (φ - c) ^ 2 * ((φ + c) ^ 2 + 2 * c ^ 2))]
    exact ⟨heu, by rw [bmamlTaskObj_apply, innerSol_eq_of_isMinOn heu hmin_c]; exact hc3⟩
  have hpert_all : ∀ ν : ℝ, (∃! φ : ℝ, IsMinOn (perturbedInnerObj f fHat 1 ν 0) univ φ) ∧
      perturbedSol f fHat 1 ν 0 = -3 * ν := fun ν ↦ by
    have hsos : ∀ φ : ℝ,
        perturbedInnerObj f fHat 1 ν 0 φ - perturbedInnerObj f fHat 1 ν 0 (-3 * ν) =
          (1 / 4 : ℝ) * (φ + 3 * ν) ^ 2 * ((φ - ν) ^ 2 + 2 * ν ^ 2) := fun φ ↦ by
      rw [perturbedInnerObj_apply, perturbedInnerObj_apply, sub_zero, sub_zero,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      dsimp only [f, fHat]; ring
    have hmin_ν : IsMinOn (perturbedInnerObj f fHat 1 ν 0) univ (-3 * ν) := by
      rw [isMinOn_iff]; intro φ _
      linarith [hsos φ,
        (by positivity : 0 ≤ (1 / 4 : ℝ) * (φ + 3 * ν) ^ 2 * ((φ - ν) ^ 2 + 2 * ν ^ 2))]
    have heu : ∃! φ : ℝ, IsMinOn (perturbedInnerObj f fHat 1 ν 0) univ φ := by
      refine ⟨-3 * ν, hmin_ν, fun φ hφ ↦ ?_⟩
      have hle : perturbedInnerObj f fHat 1 ν 0 φ ≤
          perturbedInnerObj f fHat 1 ν 0 (-3 * ν) := hφ (mem_univ _)
      have hprod_le : (1 / 4 : ℝ) * (φ + 3 * ν) ^ 2 * ((φ - ν) ^ 2 + 2 * ν ^ 2) ≤ 0 := by
        linarith [hsos φ]
      by_contra hne
      have hpos1 : 0 < (φ + 3 * ν) ^ 2 := sq_pos_of_ne_zero fun h0 ↦ hne (by linarith)
      have hpos2 : 0 < (φ - ν) ^ 2 + 2 * ν ^ 2 := by
        by_cases hν0 : ν = 0
        · rw [hν0] at hpos1 ⊢; simpa using hpos1
        · have hν2 : 0 < ν ^ 2 := sq_pos_of_ne_zero hν0
          positivity
      linarith [(by positivity : 0 < (1 / 4 : ℝ) * (φ + 3 * ν) ^ 2 * ((φ - ν) ^ 2 + 2 * ν ^ 2))]
    exact ⟨heu, perturbedSol_eq_of_isMinOn heu hmin_ν⟩
  have hF_eq : bmamlTaskObj f fHat 1 = id := funext fun θ ↦ (hinner_all θ).2
  have hp_eq : (fun ν : ℝ ↦ perturbedSol f fHat 1 ν 0) = fun ν : ℝ ↦ -3 * ν :=
    funext fun ν ↦ (hpert_all ν).2
  have hdF : HasDerivAt (bmamlTaskObj f fHat 1) 1 0 := by rw [hF_eq]; exact hasDerivAt_id 0
  have hdp : HasDerivAt (fun ν : ℝ ↦ perturbedSol f fHat 1 ν 0) (-3) 0 := by
    rw [hp_eq]; exact hasDerivAt_const_mul_id (-3) 0
  have hgF : gradient (bmamlTaskObj f fHat 1) 0 = 1 := by rw [gradient_eq_deriv', hdF.deriv]
  have hderiv_p : -(1 : ℝ) • deriv (fun ν : ℝ ↦ perturbedSol f fHat 1 ν 0) 0 = 3 := by
    rw [hdp.deriv, smul_eq_mul]; norm_num
  exact ⟨hcfHat, hcf, hno_sc, hinner_all, hpert_all, hdF.differentiableAt, hdp.differentiableAt,
    hgF, hderiv_p, by rw [hgF, hderiv_p]; norm_num⟩

end Papers.arxiv_2409_03682
