module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Haoyan Zhai, Qianli Hu, and Jiangning Chen,
"Hybrid Reinforcement Learning Framework for Mixed-Variable Problems", arXiv:2405.20500 (v1),
https://arxiv.org/abs/2405.20500. Original paper copyright (c) 2024 Haoyan Zhai, Qianli Hu, and
Jiangning Chen, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Statistics.Bayesian.ExpectedImprovement
public import PaperLib.Statistics.Bayesian.OrdinaryKriging
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2405_20500.GradientBandit
public import Papers.arxiv_2405_20500.SyntheticBenchmarks

import Mathlib.Tactic.FinCases

/-!
# Gaussian-Process Expected Improvement and Stateful Hybrid RL Optimizer

This module formalizes the continuous Bayesian Optimization reward mechanism, the stateful Hybrid
Reinforcement Learning optimizer, the sliding-window stopping criterion, and a concrete
mixed-variable instantiation on the Composition Function benchmark from Haoyan Zhai, Qianli Hu,
and Jiangning Chen, *Hybrid Reinforcement Learning Framework for Mixed-Variable Problems*
(`arXiv:2405.20500v1`, Section 3.2.2, Algorithm 1, and Section 4.2.1 / Figure 2):

1. **Gaussian-process kriging surrogate and maximization Expected Improvement**: kernel Gram
   matrices `kernelGram`, cross-correlation vectors `kernelCross`, simple-kriging posterior mean,
   variance, and standard deviation (`gpPosteriorMean`, `gpPosteriorVar`, `gpPosteriorStd`), exact
   interpolation at cached sites, positive uncertainty under positive-definite extended Gram
   matrices, maximization Expected Improvement (`maxExpectedImprovement`, `gpMaxEIAcquisition`),
   and the one-dimensional Gaussian RBF kernel `rbfKernel1D` with positive-definite two-point and
   symmetric three-point Gram matrices.
2. **Per-action continuous step iteration and cached best reward**: sequential continuous step
   iteration `iterateContSteps`, deterministic finite-candidate maximization `argmaxList`,
   `cacheIncumbent`, and `gpGreedyStep`, and the cached best reward `cachedBestReward` (Section
   3.2.2 reward equation), with subset and reload monotonicity plus bilevel `fiberSup` and
   `IsMixedGlobalMaxOn` bounds.
3. **Stateful Hybrid RL optimizer and pigeonhole stopping criterion**: optimizer state
   `HybridOptimizerState`, initialization `initHybridState`, single outer iteration `hybridRLStep`,
   multi-step execution `hybridRLRun` (Algorithm 1), exact identification of learned preferences
   with `gradientBanditTrajectory` under `runningRewardAvg`, preference zero-sum conservation,
   persistent Softmax exploration, cache isolation, exact `t * n` evaluation budget, monotonic
   per-action reward improvement, and finite-incumbent pigeonhole termination for
   `appearsAtLeastInLast`.
4. **Concrete instantiation on the Composition Function benchmark (`n = 3`)**: mixed-variable
   formulation `compositionMixedObj` on `(Fin 3 × Fin 5) × ℝ`, genuine GP-EI step rule
   `compositionBOStep` with `rbfKernel1D 1`, and joint verification theorem
   `hybridRL_compositionBench_witness`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2405_20500.Optimization`:

- `kernelGram`, `kernelCross`, `gpPosteriorMean`, `gpPosteriorVar`, `gpPosteriorStd`,
  `gpPosteriorMean_eval_eq`, `gpPosteriorStd_eval_eq_zero`, `gpPosteriorStd_pos_of_snoc_posDef`.
- `maxExpectedImprovement`, `maxExpectedImprovement_nonneg`, `maxExpectedImprovement_pos`,
  `maxExpectedImprovement_zero_std`, `maxExpectedImprovement_mono_mean`,
  `maxExpectedImprovement_anti_yBest`, `strictMonoOn_maxExpectedImprovement_stdDev`,
  `gpMaxEIAcquisition`, `gpMaxEIAcquisition_eval_eq_zero`,
  `gpMaxEIAcquisition_pos_of_snoc_posDef`.
- `rbfKernel1D`, `rbfKernel1D_self`, `det_kernelGram_rbfKernel1D_two_pos`,
  `posDef_kernelGram_rbfKernel1D_two`, `posDef_kernelGram_rbfKernel1D_symm_three`.
- `iterateContSteps`, `length_iterateContSteps`, `prefix_iterateContSteps`,
  `mem_iterateContSteps_of_mem`, `iterateContSteps_ne_nil_of_pos`, `argmaxList`, `cacheIncumbent`,
  `gpGreedyStep`.
- `cachedBestReward`, `cachedBestReward_singleton`, `le_cachedBestReward`,
  `exists_mem_eq_cachedBestReward`, `cachedBestReward_le_iff`, `cachedBestReward_mono_subset`,
  `cachedBestReward_le_iterateContSteps`, `cachedBestReward_le_fiberSup`,
  `cachedBestReward_eq_of_isMixedGlobalMaxOn`, `right_lt_cachedBestReward_pair`,
  `left_lt_cachedBestReward_pair`.
- `HybridOptimizerState`, `initHybridState`, `hybridRLStep`, `hybridRLRun`, `hybridStepReward`,
  `hybridStepIncumbent`, `pref_hybridRLRun_eq_gradientBanditTrajectory`,
  `sum_pref_hybridRLRun_eq_zero`, `softmaxProb_hybridRLRun_pos`, `sum_length_cache_hybridRLRun`,
  `cachedBestReward_hybridRLRun_mono`.
- `windowCount`, `appearsAtLeastInLast`, `appearsAtLeastInLast_of_mapsTo_finite`,
  `hybridRL_stops_of_finite_candidates`.
- `compositionDiscX`, `compositionMixedObj`, `compositionBOStep`,
  `iterateContSteps_compositionBOStep_three`, `hybridRL_compositionBench_witness`.

## Source correspondence

- Section 3.2.2 (*Continuous Optimization Techniques*, cached reward equation
  $R_t(A_t) = \max_s f(A_t, X_s)$): `kernelGram`, `kernelCross`, `gpPosteriorMean`,
  `gpPosteriorStd`, `maxExpectedImprovement`, `gpMaxEIAcquisition`, `iterateContSteps`,
  `gpGreedyStep`, `cachedBestReward`, `cachedBestReward_le_iterateContSteps`,
  `cachedBestReward_le_fiberSup`.
- Algorithm 1 (*Hybrid RL Optimizer*): `HybridOptimizerState`, `initHybridState`, `hybridRLStep`,
  `hybridRLRun`, `pref_hybridRLRun_eq_gradientBanditTrajectory`, `sum_pref_hybridRLRun_eq_zero`,
  `softmaxProb_hybridRLRun_pos`, `sum_length_cache_hybridRLRun`,
  `cachedBestReward_hybridRLRun_mono`, `windowCount`, `appearsAtLeastInLast`,
  `appearsAtLeastInLast_of_mapsTo_finite`, `hybridRL_stops_of_finite_candidates` (see
  `README.md#formalization-notes` for the cache-maximization convention).
- Section 4.2.1, Item 2 (Composition function $f_2$) and Section 4.3, Figure 2 caption (`n = 3`
  for the Composition Function): `compositionDiscX`, `compositionMixedObj`, `compositionBOStep`,
  `iterateContSteps_compositionBOStep_three`, `hybridRL_compositionBench_witness`.
-/

public section
noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2405_20500.Optimization

/-! ### 1. Gaussian-Process Surrogate, Maximization Expected Improvement, and 1D RBF Kernel -/

section KernelGP

variable {X : Type*} {m : ℕ}

/-- Correlation Gram matrix $\Psi_{i, j} = K(x_i, x_j)$ of `K : X → X → ℝ` at `xs : Fin m → X`. -/
def kernelGram (K : X → X → ℝ) (xs : Fin m → X) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ K (xs i) (xs j)

lemma kernelGram_def (K : X → X → ℝ) (xs : Fin m → X) :
    kernelGram K xs = Matrix.of fun i j ↦ K (xs i) (xs j) := (rfl)

@[simp, grind =] lemma kernelGram_apply (K : X → X → ℝ) (xs : Fin m → X) (i j : Fin m) :
    kernelGram K xs i j = K (xs i) (xs j) := (rfl)

/-- Any symmetric kernel `K` induces a symmetric Gram matrix `kernelGram K xs`. -/
theorem isSymm_kernelGram {K : X → X → ℝ} (hK : ∀ x y, K x y = K y x) (xs : Fin m → X) :
    (kernelGram K xs).IsSymm := by
  ext i j; exact hK (xs j) (xs i)

/-- Cross-correlation vector $v_i(x) = K(x_i, x)$ between `xs : Fin m → X` and `x : X`. -/
def kernelCross (K : X → X → ℝ) (xs : Fin m → X) (x : X) : Fin m → ℝ := fun i ↦ K (xs i) x

lemma kernelCross_def (K : X → X → ℝ) (xs : Fin m → X) (x : X) :
    kernelCross K xs x = fun i ↦ K (xs i) x := (rfl)

@[simp, grind =] lemma kernelCross_apply (K : X → X → ℝ) (xs : Fin m → X) (x : X) (i : Fin m) :
    kernelCross K xs x i = K (xs i) x := (rfl)

private lemma kernelCross_eval_eq_col (K : X → X → ℝ) (xs : Fin m → X) (i : Fin m) :
    kernelCross K xs (xs i) = fun j ↦ kernelGram K xs j i := (rfl)

/-- Gaussian-process (simple-kriging) posterior predictive mean at `x : X`. -/
def gpPosteriorMean (K : X → X → ℝ) (μ₀ : ℝ) (xs : Fin m → X) (ys : Fin m → ℝ) (x : X) : ℝ :=
  ProbabilityTheory.simpleKrigingMean (kernelGram K xs) (kernelCross K xs x) ys μ₀

lemma gpPosteriorMean_def (K : X → X → ℝ) (μ₀ : ℝ) (xs : Fin m → X) (ys : Fin m → ℝ) (x : X) :
    gpPosteriorMean K μ₀ xs ys x =
      ProbabilityTheory.simpleKrigingMean (kernelGram K xs) (kernelCross K xs x) ys μ₀ := (rfl)

/-- Gaussian-process (simple-kriging) posterior predictive variance at `x : X`. -/
def gpPosteriorVar (K : X → X → ℝ) (σSq : ℝ) (xs : Fin m → X) (x : X) : ℝ :=
  ProbabilityTheory.simpleKrigingVar (kernelGram K xs) (kernelCross K xs x) σSq

lemma gpPosteriorVar_def (K : X → X → ℝ) (σSq : ℝ) (xs : Fin m → X) (x : X) :
    gpPosteriorVar K σSq xs x =
      ProbabilityTheory.simpleKrigingVar (kernelGram K xs) (kernelCross K xs x) σSq := (rfl)

/-- Gaussian-process (simple-kriging) posterior predictive standard deviation at `x : X`. -/
def gpPosteriorStd (K : X → X → ℝ) (σ : ℝ) (xs : Fin m → X) (x : X) : ℝ :=
  ProbabilityTheory.simpleKrigingStd (kernelGram K xs) (kernelCross K xs x) σ

lemma gpPosteriorStd_def (K : X → X → ℝ) (σ : ℝ) (xs : Fin m → X) (x : X) :
    gpPosteriorStd K σ xs x =
      ProbabilityTheory.simpleKrigingStd (kernelGram K xs) (kernelCross K xs x) σ := (rfl)

/-- Nonnegativity of `gpPosteriorStd` whenever `0 ≤ σ`. -/
theorem gpPosteriorStd_nonneg (K : X → X → ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (xs : Fin m → X) (x : X) :
    0 ≤ gpPosteriorStd K σ xs x := by
  rw [gpPosteriorStd_def, ProbabilityTheory.simpleKrigingStd_def]
  exact mul_nonneg hσ (Real.sqrt_nonneg _)

/-- For `0 ≤ σ`, `gpPosteriorStd K σ xs x = Real.sqrt (gpPosteriorVar K (σ ^ 2) xs x)`. -/
theorem gpPosteriorStd_eq_sqrt_gpPosteriorVar (K : X → X → ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (xs : Fin m → X) (x : X) :
    gpPosteriorStd K σ xs x = Real.sqrt (gpPosteriorVar K (σ ^ 2) xs x) := by
  rw [gpPosteriorStd_def, gpPosteriorVar_def, ProbabilityTheory.simpleKrigingStd_def,
    ProbabilityTheory.simpleKrigingVar_def, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ]

/-- Exact GP posterior mean interpolation at `xs i` when `IsUnit (kernelGram K xs).det`. -/
theorem gpPosteriorMean_eval_eq {K : X → X → ℝ} {xs : Fin m → X}
    (hdet : IsUnit (kernelGram K xs).det) (μ₀ : ℝ) (ys : Fin m → ℝ) (i : Fin m) :
    gpPosteriorMean K μ₀ xs ys (xs i) = ys i := by
  rw [gpPosteriorMean_def, kernelCross_eval_eq_col]
  exact ProbabilityTheory.simpleKrigingMean_col_eq_of_isUnit_det hdet ys μ₀ i

/-- Exact vanishing of GP posterior variance at `xs i` when `IsUnit (kernelGram K xs).det` and
`K (xs i) (xs i) = 1`. -/
theorem gpPosteriorVar_eval_eq_zero {K : X → X → ℝ} {xs : Fin m → X}
    (hdet : IsUnit (kernelGram K xs).det) {i : Fin m} (hii : K (xs i) (xs i) = 1) (σSq : ℝ) :
    gpPosteriorVar K σSq xs (xs i) = 0 := by
  rw [gpPosteriorVar_def, kernelCross_eval_eq_col]
  exact ProbabilityTheory.simpleKrigingVar_col_eq_zero hdet.ne_zero hii σSq

/-- Exact vanishing of GP posterior standard deviation at `xs i` when `IsUnit (kernelGram K xs).det`
and `K (xs i) (xs i) = 1`. -/
theorem gpPosteriorStd_eval_eq_zero {K : X → X → ℝ} {xs : Fin m → X}
    (hdet : IsUnit (kernelGram K xs).det) {i : Fin m} (hii : K (xs i) (xs i) = 1) (σ : ℝ) :
    gpPosteriorStd K σ xs (xs i) = 0 := by
  rw [gpPosteriorStd_def, kernelCross_eval_eq_col]
  exact ProbabilityTheory.simpleKrigingStd_col_eq_zero hdet.ne_zero hii σ

/-- Strict positivity of `gpPosteriorStd` at `x` when `K` is symmetric, `K x x = 1`, `0 < σ`, and
`kernelGram K (Fin.snoc xs x)` is positive definite. -/
theorem gpPosteriorStd_pos_of_snoc_posDef {K : X → X → ℝ} (hK : ∀ a b, K a b = K b a)
    {xs : Fin m → X} {x : X} (hxx : K x x = 1) (hpos : (kernelGram K (Fin.snoc xs x)).PosDef)
    {σ : ℝ} (hσ : 0 < σ) :
    0 < gpPosteriorStd K σ xs x := by
  let e : Fin m ⊕ Fin 1 ≃ Fin (m + 1) := finSumFinEquiv
  have he_inl : ∀ i : Fin m, e (Sum.inl i) = i.castSucc := fun i ↦ by ext; simp [e]
  have he_inr : e (Sum.inr 0) = Fin.last m := by ext; simp [e]
  have hsub := hpos.submatrix e.injective
  have hblk : (kernelGram K (Fin.snoc xs x)).submatrix e e =
      Matrix.fromBlocks (kernelGram K xs) (Matrix.replicateCol (Fin 1) (kernelCross K xs x))
        (Matrix.replicateRow (Fin 1) (kernelCross K xs x)) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext u v
    rcases u with i | i <;> rcases v with j | j
    · simp [he_inl]
    · fin_cases j; simp [he_inl, he_inr]
    · fin_cases i; simp [he_inl, he_inr, hK x (xs j)]
    · fin_cases i; fin_cases j; simp [he_inr, hxx]
  rw [hblk] at hsub
  have hvar : 0 < gpPosteriorVar K (σ ^ 2) xs x := by
    rw [gpPosteriorVar_def]
    exact ProbabilityTheory.simpleKrigingVar_pos_of_fromBlocks_posDef hsub (sq_pos_of_pos hσ)
  rw [gpPosteriorStd_eq_sqrt_gpPosteriorVar K hσ.le xs x]
  exact Real.sqrt_pos.mpr hvar

end KernelGP

section MaxEI

/-- Maximization Expected Improvement $\mathrm{EI}_{\max}(y_{\mathrm{best}}, m, s) =
\mathbb{E}[\max(Y - y_{\mathrm{best}}, 0)]$ for $Y \sim \mathcal{N}(m, s^2)$, defined via duality
$-Y \sim \mathcal{N}(-m, s^2)$ against minimization target $-y_{\mathrm{best}}$. -/
def maxExpectedImprovement (yBest mean s : ℝ) : ℝ :=
  ProbabilityTheory.expectedImprovement (-yBest) (-mean) s

lemma maxExpectedImprovement_def (yBest mean s : ℝ) :
    maxExpectedImprovement yBest mean s =
      ProbabilityTheory.expectedImprovement (-yBest) (-mean) s := (rfl)

/-- Closed-form maximization Expected Improvement formula for `0 < s`. -/
theorem maxExpectedImprovement_of_pos {s : ℝ} (hs : 0 < s) (yBest mean : ℝ) :
    maxExpectedImprovement yBest mean s =
      (mean - yBest) *
          ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) ((mean - yBest) / s) +
        s * ProbabilityTheory.gaussianPDFReal 0 1 ((mean - yBest) / s) := by
  rw [maxExpectedImprovement_def, ProbabilityTheory.expectedImprovement_of_pos hs,
    ProbabilityTheory.standardizedImprovement_def]
  have hsub : -yBest - -mean = mean - yBest := by ring
  rw [hsub]

/-- Deterministic reduction of `maxExpectedImprovement` for `s ≤ 0` to `max (mean - yBest) 0`. -/
theorem maxExpectedImprovement_of_nonpos {s : ℝ} (hs : s ≤ 0) (yBest mean : ℝ) :
    maxExpectedImprovement yBest mean s = max (mean - yBest) 0 := by
  rw [maxExpectedImprovement_def, ProbabilityTheory.expectedImprovement_of_nonpos hs]
  have hsub : -yBest - -mean = mean - yBest := by ring
  rw [hsub]

@[simp, grind =] theorem maxExpectedImprovement_zero (yBest mean : ℝ) :
    maxExpectedImprovement yBest mean 0 = max (mean - yBest) 0 :=
  maxExpectedImprovement_of_nonpos le_rfl yBest mean

/-- Whenever `s ≤ 0` and `mean ≤ yBest`, `maxExpectedImprovement yBest mean s = 0`. -/
theorem maxExpectedImprovement_zero_std {yBest mean s : ℝ} (hs : s ≤ 0) (hm : mean ≤ yBest) :
    maxExpectedImprovement yBest mean s = 0 := by
  rw [maxExpectedImprovement_of_nonpos hs]; exact max_eq_right (sub_nonpos.mpr hm)

/-- Nonnegativity of `maxExpectedImprovement` for all `yBest, mean, s : ℝ`. -/
theorem maxExpectedImprovement_nonneg (yBest mean s : ℝ) :
    0 ≤ maxExpectedImprovement yBest mean s :=
  ProbabilityTheory.expectedImprovement_nonneg (-yBest) (-mean) s

/-- Strict positivity of `maxExpectedImprovement` whenever `0 < s`. -/
theorem maxExpectedImprovement_pos (yBest mean : ℝ) {s : ℝ} (hs : 0 < s) :
    0 < maxExpectedImprovement yBest mean s :=
  ProbabilityTheory.expectedImprovement_pos (-yBest) (-mean) hs

/-- Monotonicity of `maxExpectedImprovement` in the predictive mean `mean`. -/
theorem maxExpectedImprovement_mono_mean (yBest s : ℝ) :
    Monotone (fun mean ↦ maxExpectedImprovement yBest mean s) := by
  intro m₁ m₂ hm; dsimp only; rw [maxExpectedImprovement_def, maxExpectedImprovement_def]
  exact ProbabilityTheory.expectedImprovement_anti_mean (-yBest) s (neg_le_neg hm)

/-- Antitonicity of `maxExpectedImprovement` in the incumbent threshold `yBest`. -/
theorem maxExpectedImprovement_anti_yBest (mean s : ℝ) :
    Antitone (fun yBest ↦ maxExpectedImprovement yBest mean s) := by
  intro y₁ y₂ hy; dsimp only; rw [maxExpectedImprovement_def, maxExpectedImprovement_def]
  exact ProbabilityTheory.expectedImprovement_mono_yTarget (-mean) s (neg_le_neg hy)

/-- Strict monotonicity of `maxExpectedImprovement` in `s` on `[0, ∞)`. -/
theorem strictMonoOn_maxExpectedImprovement_stdDev (yBest mean : ℝ) :
    StrictMonoOn (maxExpectedImprovement yBest mean) (Set.Ici 0) :=
  ProbabilityTheory.strictMonoOn_expectedImprovement_stdDev (-yBest) (-mean)

/-- Monotonicity of `maxExpectedImprovement` in `s` on `[0, ∞)`. -/
theorem monotoneOn_maxExpectedImprovement_stdDev (yBest mean : ℝ) :
    MonotoneOn (maxExpectedImprovement yBest mean) (Set.Ici 0) :=
  (strictMonoOn_maxExpectedImprovement_stdDev yBest mean).monotoneOn

/-- Gaussian-process maximization Expected Improvement acquisition function at `x : X`. -/
def gpMaxEIAcquisition {X : Type*} {m : ℕ} (K : X → X → ℝ) (μ₀ σ yBest : ℝ)
    (xs : Fin m → X) (ys : Fin m → ℝ) (x : X) : ℝ :=
  maxExpectedImprovement yBest (gpPosteriorMean K μ₀ xs ys x) (gpPosteriorStd K σ xs x)

lemma gpMaxEIAcquisition_def {X : Type*} {m : ℕ} (K : X → X → ℝ) (μ₀ σ yBest : ℝ)
    (xs : Fin m → X) (ys : Fin m → ℝ) (x : X) :
    gpMaxEIAcquisition K μ₀ σ yBest xs ys x =
      maxExpectedImprovement yBest (gpPosteriorMean K μ₀ xs ys x) (gpPosteriorStd K σ xs x) := (rfl)

/-- Nonnegativity of `gpMaxEIAcquisition` everywhere. -/
theorem gpMaxEIAcquisition_nonneg {X : Type*} {m : ℕ} (K : X → X → ℝ) (μ₀ σ yBest : ℝ)
    (xs : Fin m → X) (ys : Fin m → ℝ) (x : X) :
    0 ≤ gpMaxEIAcquisition K μ₀ σ yBest xs ys x :=
  maxExpectedImprovement_nonneg _ _ _

/-- At any cached site `xs i` with `ys i ≤ yBest`, `gpMaxEIAcquisition` vanishes whenever
`IsUnit (kernelGram K xs).det` and `K (xs i) (xs i) = 1`. -/
theorem gpMaxEIAcquisition_eval_eq_zero {X : Type*} {m : ℕ} {K : X → X → ℝ} {xs : Fin m → X}
    (hdet : IsUnit (kernelGram K xs).det) {i : Fin m} (hii : K (xs i) (xs i) = 1)
    (μ₀ σ : ℝ) {yBest : ℝ} {ys : Fin m → ℝ} (hle : ys i ≤ yBest) :
    gpMaxEIAcquisition K μ₀ σ yBest xs ys (xs i) = 0 := by
  rw [gpMaxEIAcquisition_def, gpPosteriorMean_eval_eq hdet μ₀ ys i,
    gpPosteriorStd_eval_eq_zero hdet hii σ]
  exact maxExpectedImprovement_zero_std le_rfl hle

/-- Strict positivity of `gpMaxEIAcquisition` at an unvisited candidate `x` when `K` is symmetric,
`K x x = 1`, `0 < σ`, and `kernelGram K (Fin.snoc xs x)` is positive definite. -/
theorem gpMaxEIAcquisition_pos_of_snoc_posDef {X : Type*} {m : ℕ} {K : X → X → ℝ}
    (hK : ∀ a b, K a b = K b a) {xs : Fin m → X} {x : X} (hxx : K x x = 1)
    (hpos : (kernelGram K (Fin.snoc xs x)).PosDef) (μ₀ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (yBest : ℝ) (ys : Fin m → ℝ) :
    0 < gpMaxEIAcquisition K μ₀ σ yBest xs ys x :=
  maxExpectedImprovement_pos yBest _ (gpPosteriorStd_pos_of_snoc_posDef hK hxx hpos hσ)

end MaxEI

section RBFKernel

/-- One-dimensional Gaussian radial basis function (RBF) correlation kernel
$K_\ell(x_1, x_2) = \exp\bigl(-(x_1 - x_2)^2 / (2 \ell^2)\bigr)$ with lengthscale `ℓ : ℝ`. -/
def rbfKernel1D (ℓ x₁ x₂ : ℝ) : ℝ := Real.exp (-((x₁ - x₂) ^ 2) / (2 * ℓ ^ 2))

lemma rbfKernel1D_def (ℓ x₁ x₂ : ℝ) :
    rbfKernel1D ℓ x₁ x₂ = Real.exp (-((x₁ - x₂) ^ 2) / (2 * ℓ ^ 2)) := (rfl)

/-- Unit self-correlation `rbfKernel1D ℓ x x = 1` for `ℓ ≠ 0`. -/
theorem rbfKernel1D_self {ℓ : ℝ} (hℓ : ℓ ≠ 0) (x : ℝ) : rbfKernel1D ℓ x x = 1 := by
  have _hden : 2 * ℓ ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hℓ)
  rw [rbfKernel1D_def, sub_self, zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero]

/-- Symmetry `rbfKernel1D ℓ x₁ x₂ = rbfKernel1D ℓ x₂ x₁`. -/
theorem rbfKernel1D_comm (ℓ x₁ x₂ : ℝ) : rbfKernel1D ℓ x₁ x₂ = rbfKernel1D ℓ x₂ x₁ := by
  rw [rbfKernel1D_def, rbfKernel1D_def]; congr 1; ring

/-- Strict positivity of `rbfKernel1D ℓ x₁ x₂`. -/
theorem rbfKernel1D_pos (ℓ x₁ x₂ : ℝ) : 0 < rbfKernel1D ℓ x₁ x₂ := Real.exp_pos _

/-- Off-diagonal correlation bound `rbfKernel1D ℓ x₁ x₂ < 1` for `x₁ ≠ x₂` and `ℓ ≠ 0`. -/
theorem rbfKernel1D_lt_one_of_ne {ℓ x₁ x₂ : ℝ} (hℓ : ℓ ≠ 0) (hne : x₁ ≠ x₂) :
    rbfKernel1D ℓ x₁ x₂ < 1 := by
  rw [rbfKernel1D_def, Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
    (mul_pos zero_lt_two (sq_pos_of_ne_zero hℓ))

/-- Closed-form determinant `1 - rbfKernel1D ℓ (xs 0) (xs 1) ^ 2` of a two-point RBF Gram matrix. -/
theorem det_kernelGram_rbfKernel1D_two {ℓ : ℝ} (hℓ : ℓ ≠ 0) (xs : Fin 2 → ℝ) :
    (kernelGram (rbfKernel1D ℓ) xs).det = 1 - rbfKernel1D ℓ (xs 0) (xs 1) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [kernelGram_apply, rbfKernel1D_self hℓ, rbfKernel1D_comm ℓ (xs 1) (xs 0)]; ring

/-- Strictly positive determinant of `kernelGram (rbfKernel1D ℓ) xs` when `xs 0 ≠ xs 1`, `ℓ ≠ 0`. -/
theorem det_kernelGram_rbfKernel1D_two_pos {ℓ : ℝ} (hℓ : ℓ ≠ 0) {xs : Fin 2 → ℝ}
    (hne : xs 0 ≠ xs 1) : 0 < (kernelGram (rbfKernel1D ℓ) xs).det := by
  rw [det_kernelGram_rbfKernel1D_two hℓ xs]
  nlinarith [rbfKernel1D_pos ℓ (xs 0) (xs 1), rbfKernel1D_lt_one_of_ne hℓ hne]

private lemma isHermitian_kernelGram_rbfKernel1D {m : ℕ} (ℓ : ℝ) (xs : Fin m → ℝ) :
    (kernelGram (rbfKernel1D ℓ) xs).IsHermitian := by
  ext i j; simp [rbfKernel1D_comm ℓ (xs j) (xs i)]

/-- Strict positive definiteness of `kernelGram (rbfKernel1D ℓ) xs` on any distinct pair
`xs : Fin 2 → ℝ` (`xs 0 ≠ xs 1`) with `ℓ ≠ 0`. -/
theorem posDef_kernelGram_rbfKernel1D_two {ℓ : ℝ} (hℓ : ℓ ≠ 0) {xs : Fin 2 → ℝ}
    (hne : xs 0 ≠ xs 1) : (kernelGram (rbfKernel1D ℓ) xs).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_kernelGram_rbfKernel1D ℓ xs) fun v hv ↦ ?_
  set r := rbfKernel1D ℓ (xs 0) (xs 1)
  have hr_pos : 0 < r := rbfKernel1D_pos ℓ (xs 0) (xs 1)
  have hr_lt : r < 1 := rbfKernel1D_lt_one_of_ne hℓ hne
  have hquad : star v ⬝ᵥ (kernelGram (rbfKernel1D ℓ) xs *ᵥ v) =
      (v 0 + r * v 1) ^ 2 + (1 - r ^ 2) * v 1 ^ 2 := by
    rw [star_trivial]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, kernelGram_apply,
      rbfKernel1D_self hℓ, rbfKernel1D_comm ℓ (xs 1) (xs 0)]; ring
  rw [hquad]
  by_cases hv1 : v 1 = 0
  · have hv0 : v 0 ≠ 0 := fun hv0 ↦ hv (by ext i; fin_cases i; exacts [hv0, hv1])
    rw [hv1]; linarith [sq_pos_of_ne_zero hv0]
  · have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos h1mr2 (sq_pos_of_ne_zero hv1))

/-- Strict positive definiteness of the three-point symmetric RBF Gram matrix
`kernelGram (rbfKernel1D ℓ) ![x₀ - δ, x₀ + δ, x₀]` for any `x₀ : ℝ`, `δ ≠ 0`, and `ℓ ≠ 0`. -/
theorem posDef_kernelGram_rbfKernel1D_symm_three {ℓ : ℝ} (hℓ : ℓ ≠ 0) (x₀ : ℝ)
    {δ : ℝ} (hδ : δ ≠ 0) :
    (kernelGram (rbfKernel1D ℓ) ![x₀ - δ, x₀ + δ, x₀]).PosDef := by
  set xs : Fin 3 → ℝ := ![x₀ - δ, x₀ + δ, x₀]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_kernelGram_rbfKernel1D ℓ xs) fun v hv ↦ ?_
  set a := Real.exp (-(δ ^ 2) / (2 * ℓ ^ 2))
  have ha_pos : 0 < a := Real.exp_pos _
  have ha_lt : a < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero hδ))
      (mul_pos zero_lt_two (sq_pos_of_ne_zero hℓ)))
  have hxs0 : xs 0 = x₀ - δ := rfl
  have hxs1 : xs 1 = x₀ + δ := rfl
  have hxs2 : xs 2 = x₀ := rfl
  have h02 : rbfKernel1D ℓ (xs 0) (xs 2) = a := by rw [hxs0, hxs2, rbfKernel1D_def]; congr 1; ring
  have h12 : rbfKernel1D ℓ (xs 1) (xs 2) = a := by rw [hxs1, hxs2, rbfKernel1D_def]; congr 1; ring
  have h01 : rbfKernel1D ℓ (xs 0) (xs 1) = a ^ 4 := by
    rw [hxs0, hxs1, rbfKernel1D_def]; dsimp only [a]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hquad : star v ⬝ᵥ (kernelGram (rbfKernel1D ℓ) xs *ᵥ v) =
      (v 2 + a * (v 0 + v 1)) ^ 2 + (1 / 2) * (1 - a ^ 2) ^ 2 * (v 0 + v 1) ^ 2 +
        (1 / 2) * (1 - a ^ 4) * (v 0 - v 1) ^ 2 := by
    rw [star_trivial]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, kernelGram_apply,
      rbfKernel1D_self hℓ, rbfKernel1D_comm ℓ (xs 1) (xs 0),
      rbfKernel1D_comm ℓ (xs 2) (xs 0), rbfKernel1D_comm ℓ (xs 2) (xs 1), h01, h02, h12]; ring
  rw [hquad]
  have h1ma2 : 0 < (1 / 2 : ℝ) * (1 - a ^ 2) ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_ne_zero (by nlinarith))
  have h1ma4 : 0 < (1 / 2 : ℝ) * (1 - a ^ 4) :=
    mul_pos (by norm_num) (sub_pos.mpr (pow_lt_one₀ ha_pos.le ha_lt (by decide)))
  by_cases hd : v 0 - v 1 = 0
  · by_cases hs : v 0 + v 1 = 0
    · have hv0 : v 0 = 0 := by linarith
      have hv1 : v 1 = 0 := by linarith
      have hv2 : v 2 ≠ 0 := fun hv2 ↦ hv (by ext i; fin_cases i; exacts [hv0, hv1, hv2])
      rw [hd, hs]; simpa using sq_pos_of_ne_zero hv2
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos h1ma2 (sq_pos_of_ne_zero hs)))
        (mul_nonneg h1ma4.le (sq_nonneg _))
  · exact add_pos_of_nonneg_of_pos
      (add_nonneg (sq_nonneg _) (mul_nonneg h1ma2.le (sq_nonneg _)))
      (mul_pos h1ma4 (sq_pos_of_ne_zero hd))

end RBFKernel

/-! ### 2. Per-Action Continuous Optimization Steps and Cached Best Reward (Section 3.2.2) -/

section CachedContinuousOpt

variable {A X : Type*}

/-- Sequential execution of `n` continuous optimization steps `step : List X → X` from `xs`. -/
def iterateContSteps (step : List X → X) : ℕ → List X → List X
  | 0, xs => xs
  | n + 1, xs => iterateContSteps step n (xs ++ [step xs])

@[simp, grind =] theorem iterateContSteps_zero (step : List X → X) (xs : List X) :
    iterateContSteps step 0 xs = xs := (rfl)

theorem iterateContSteps_succ (step : List X → X) (n : ℕ) (xs : List X) :
    iterateContSteps step (n + 1) xs = iterateContSteps step n (xs ++ [step xs]) := (rfl)

@[simp, grind =] theorem iterateContSteps_one (step : List X → X) (xs : List X) :
    iterateContSteps step 1 xs = xs ++ [step xs] := (rfl)

/-- Reload composition law: `m` steps followed by `n` reloaded steps equals `m + n` steps. -/
theorem iterateContSteps_add (step : List X → X) (m n : ℕ) (xs : List X) :
    iterateContSteps step (m + n) xs = iterateContSteps step n (iterateContSteps step m xs) := by
  induction m generalizing xs with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, iterateContSteps_succ, iterateContSteps_succ, ih]

/-- Running `n` continuous steps appends `n` evaluations to `xs`. -/
@[simp, grind =] theorem length_iterateContSteps (step : List X → X) (n : ℕ) (xs : List X) :
    (iterateContSteps step n xs).length = xs.length + n := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih => rw [iterateContSteps_succ, ih, List.length_append, List.length_singleton]; omega

/-- The initial cache `xs` is always a prefix of `iterateContSteps step n xs`. -/
theorem prefix_iterateContSteps (step : List X → X) (n : ℕ) (xs : List X) :
    xs <+: iterateContSteps step n xs := by
  induction n generalizing xs with
  | zero => exact List.prefix_rfl
  | succ n ih => exact (List.prefix_append xs [step xs]).trans (ih (xs ++ [step xs]))

/-- Every previously evaluated point `x ∈ xs` remains in `iterateContSteps step n xs`. -/
theorem mem_iterateContSteps_of_mem {step : List X → X} {n : ℕ} {xs : List X} {x : X}
    (hx : x ∈ xs) : x ∈ iterateContSteps step n xs :=
  (prefix_iterateContSteps step n xs).subset hx

/-- Whenever `0 < n`, `iterateContSteps step n xs` is nonempty. -/
theorem iterateContSteps_ne_nil_of_pos {step : List X → X} {n : ℕ} (hn : 0 < n) (xs : List X) :
    iterateContSteps step n xs ≠ [] := by
  intro hnil; have hlen := length_iterateContSteps step n xs; rw [hnil, List.length_nil] at hlen
  omega

/-- Domain invariance of `iterateContSteps` when `step` preserves feasibility in `sX`. -/
theorem forall_mem_iterateContSteps {step : List X → X} {sX : Set X}
    (hstep : ∀ ys : List X, (∀ y ∈ ys, y ∈ sX) → step ys ∈ sX) :
    ∀ (n : ℕ) {xs : List X}, (∀ x ∈ xs, x ∈ sX) → ∀ x ∈ iterateContSteps step n xs, x ∈ sX
  | 0, _, hxs, x, hx => hxs x hx
  | n + 1, xs, hxs, x, hx =>
    forall_mem_iterateContSteps hstep n
      (fun y hy ↦ (List.mem_append.mp hy).elim (hxs y) fun h ↦ List.mem_singleton.mp h ▸ hstep xs
        hxs) x hx

/-- Deterministic maximizer of `score : X → ℝ` over `x₀ :: xs` without `DecidableEq X`. -/
def argmaxList (score : X → ℝ) (x₀ : X) : List X → X
  | [] => x₀
  | y :: ys => if score (argmaxList score x₀ ys) < score y then y else argmaxList score x₀ ys

@[simp, grind =] theorem argmaxList_nil (score : X → ℝ) (x₀ : X) :
    argmaxList score x₀ [] = x₀ := (rfl)

theorem argmaxList_cons (score : X → ℝ) (x₀ y : X) (ys : List X) :
    argmaxList score x₀ (y :: ys) =
      if score (argmaxList score x₀ ys) < score y then y else argmaxList score x₀ ys := (rfl)

/-- `argmaxList score x₀ xs` always belongs to `x₀ :: xs`. -/
theorem argmaxList_mem (score : X → ℝ) (x₀ : X) (xs : List X) :
    argmaxList score x₀ xs ∈ x₀ :: xs := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    rw [argmaxList_cons]; split_ifs
    · exact List.mem_cons_of_mem x₀ List.mem_cons_self
    · rcases List.mem_cons.mp ih with h0 | hmem
      · rw [h0]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem x₀ (List.mem_cons_of_mem y hmem)

/-- `argmaxList score x₀ xs` dominates every element of `x₀ :: xs` under `score`. -/
theorem score_le_score_argmaxList (score : X → ℝ) (x₀ : X) (xs : List X) {z : X}
    (hz : z ∈ x₀ :: xs) : score z ≤ score (argmaxList score x₀ xs) := by
  induction xs generalizing z with
  | nil => rcases List.mem_singleton.mp hz with rfl; exact le_rfl
  | cons y ys ih =>
    rw [argmaxList_cons]
    have hdom : ∀ w ∈ x₀ :: ys, score w ≤
        score (if score (argmaxList score x₀ ys) < score y then y else argmaxList score x₀ ys) :=
      fun w hw ↦ by split_ifs with hlt; exacts [(ih hw).trans hlt.le, ih hw]
    rcases List.mem_cons.mp hz with rfl | hzy
    · exact hdom z List.mem_cons_self
    · rcases List.mem_cons.mp hzy with rfl | hzys
      · split_ifs with hlt; exacts [le_rfl, not_lt.mp hlt]
      · exact hdom z (List.mem_cons_of_mem x₀ hzys)

/-- `argmaxList score x₀ xs` maximizes `score` over `{z | z ∈ x₀ :: xs}`. -/
theorem isMaxOn_argmaxList (score : X → ℝ) (x₀ : X) (xs : List X) :
    IsMaxOn score {z | z ∈ x₀ :: xs} (argmaxList score x₀ xs) :=
  isMaxOn_iff.mpr fun _ hz ↦ score_le_score_argmaxList score x₀ xs hz

/-- Uniqueness of `argmaxList` at any strictly dominant candidate `xStar ∈ x₀ :: xs`. -/
theorem argmaxList_eq_of_strict_max {score : X → ℝ} {x₀ : X} {xs : List X} {xStar : X}
    (hmem : xStar ∈ x₀ :: xs) (hstrict : ∀ y ∈ x₀ :: xs, y ≠ xStar → score y < score xStar) :
    argmaxList score x₀ xs = xStar := by
  by_contra hne
  exact lt_irrefl _
    ((hstrict _ (argmaxList_mem score x₀ xs) hne).trans_le
      (score_le_score_argmaxList score x₀ xs hmem))

/-- Deterministic incumbent point in a cache `xs : List X` (`fallback` only on `[]`). -/
def cacheIncumbent (score : X → ℝ) (fallback : X) : List X → X
  | [] => fallback
  | x :: ys => argmaxList score x ys

@[simp, grind =] theorem cacheIncumbent_nil (score : X → ℝ) (fallback : X) :
    cacheIncumbent score fallback [] = fallback := (rfl)

@[simp, grind =] theorem cacheIncumbent_cons (score : X → ℝ) (fallback x : X) (ys : List X) :
    cacheIncumbent score fallback (x :: ys) = argmaxList score x ys := (rfl)

/-- Whenever `xs ≠ []`, `cacheIncumbent score fallback xs` belongs to `xs`. -/
theorem cacheIncumbent_mem (score : X → ℝ) (fallback : X) {xs : List X} (hxs : xs ≠ []) :
    cacheIncumbent score fallback xs ∈ xs := by
  cases xs with
  | nil => exact (hxs rfl).elim
  | cons x ys => exact argmaxList_mem score x ys

/-- Cached best reward $R_t(a) = \max_{x \in \mathrm{Cache}[a]} f(a, x)$ from the Section 3.2.2
reward equation (`0` on `[]`, exact maximum over `xs` when `xs ≠ []`). -/
def cachedBestReward (f : A → X → ℝ) (a : A) : List X → ℝ
  | [] => 0
  | [x] => f a x
  | x :: y :: xs => max (f a x) (cachedBestReward f a (y :: xs))

@[simp, grind =] theorem cachedBestReward_nil (f : A → X → ℝ) (a : A) :
    cachedBestReward f a [] = 0 := (rfl)

@[simp, grind =] theorem cachedBestReward_singleton (f : A → X → ℝ) (a : A) (x : X) :
    cachedBestReward f a [x] = f a x := (rfl)

@[simp, grind =] theorem cachedBestReward_cons_cons (f : A → X → ℝ) (a : A) (x y : X)
    (xs : List X) :
    cachedBestReward f a (x :: y :: xs) = max (f a x) (cachedBestReward f a (y :: xs)) := (rfl)

/-- Two-element cache formula `cachedBestReward f a [x₁, x₂] = max (f a x₁) (f a x₂)`. -/
theorem cachedBestReward_pair (f : A → X → ℝ) (a : A) (x₁ x₂ : X) :
    cachedBestReward f a [x₁, x₂] = max (f a x₁) (f a x₂) := (rfl)

/-- Every cached evaluation `x ∈ xs` satisfies `f a x ≤ cachedBestReward f a xs`. -/
theorem le_cachedBestReward {f : A → X → ℝ} {a : A} {x : X} {xs : List X} (hx : x ∈ xs) :
    f a x ≤ cachedBestReward f a xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    cases ys with
    | nil => rcases List.mem_singleton.mp hx with rfl; exact le_rfl
    | cons z zs =>
      rw [cachedBestReward_cons_cons]
      exact (List.mem_cons.mp hx).elim (fun h ↦ h ▸ le_max_left _ _)
        fun h ↦ (ih h).trans (le_max_right _ _)

/-- Every nonempty cache `xs ≠ []` contains an evaluation point attaining `cachedBestReward`. -/
theorem exists_mem_eq_cachedBestReward (f : A → X → ℝ) (a : A) {xs : List X} (hxs : xs ≠ []) :
    ∃ x ∈ xs, f a x = cachedBestReward f a xs := by
  induction xs with
  | nil => exact (hxs rfl).elim
  | cons y ys ih =>
    cases ys with
    | nil => exact ⟨y, List.mem_singleton.mpr rfl, rfl⟩
    | cons z zs =>
      obtain ⟨w, hw_mem, hw_eq⟩ := ih (List.cons_ne_nil z zs)
      rw [cachedBestReward_cons_cons]
      rcases le_total (f a y) (cachedBestReward f a (z :: zs)) with hle | hge
      · exact ⟨w, List.mem_cons_of_mem y hw_mem, hw_eq.trans (max_eq_right hle).symm⟩
      · exact ⟨y, List.mem_cons_self, (max_eq_left hge).symm⟩

/-- Upper-bound equivalence for `cachedBestReward` on any nonempty cache `xs ≠ []`. -/
theorem cachedBestReward_le_iff {f : A → X → ℝ} {a : A} {xs : List X} (hxs : xs ≠ []) {c : ℝ} :
    cachedBestReward f a xs ≤ c ↔ ∀ x ∈ xs, f a x ≤ c := by
  refine ⟨fun hle x hx ↦ (le_cachedBestReward hx).trans hle, fun hall ↦ ?_⟩
  obtain ⟨x, hx, hfx⟩ := exists_mem_eq_cachedBestReward f a hxs
  exact hfx ▸ hall x hx

/-- `cacheIncumbent (f a) fallback xs` attains `cachedBestReward f a xs` whenever `xs ≠ []`. -/
theorem apply_cacheIncumbent_eq_cachedBestReward (f : A → X → ℝ) (a : A) (fallback : X)
    {xs : List X} (hxs : xs ≠ []) :
    f a (cacheIncumbent (f a) fallback xs) = cachedBestReward f a xs := by
  cases xs with
  | nil => exact (hxs rfl).elim
  | cons x ys =>
    exact le_antisymm (le_cachedBestReward (argmaxList_mem (f a) x ys))
      ((cachedBestReward_le_iff (List.cons_ne_nil x ys)).mpr fun _ hz ↦
        score_le_score_argmaxList (f a) x ys hz)

/-- Subset monotonicity of `cachedBestReward`: extending a nonempty cache never decreases it. -/
theorem cachedBestReward_mono_subset (f : A → X → ℝ) (a : A) {xs ys : List X} (hxs : xs ≠ [])
    (hsub : ∀ x ∈ xs, x ∈ ys) :
    cachedBestReward f a xs ≤ cachedBestReward f a ys :=
  (cachedBestReward_le_iff hxs).mpr fun _ hx ↦ le_cachedBestReward (hsub _ hx)

/-- Reloading a nonempty action cache `xs` and running `n` additional continuous optimization steps
never decreases `cachedBestReward`. -/
theorem cachedBestReward_le_iterateContSteps (f : A → X → ℝ) (a : A) (step : List X → X) (n : ℕ)
    {xs : List X} (hxs : xs ≠ []) :
    cachedBestReward f a xs ≤ cachedBestReward f a (iterateContSteps step n xs) :=
  cachedBestReward_mono_subset f a hxs fun _ hx ↦ mem_iterateContSteps_of_mem hx

/-- Continuous-fiber supremum upper bound `cachedBestReward f a xs ≤ fiberSup f sX a`. -/
theorem cachedBestReward_le_fiberSup {f : A → X → ℝ} {sX : Set X} {a : A} {xs : List X}
    (hxs : xs ≠ []) (hmem : ∀ x ∈ xs, x ∈ sX) (hbdd : BddAbove (f a '' sX)) :
    cachedBestReward f a xs ≤ fiberSup f sX a :=
  (cachedBestReward_le_iff hxs).mpr fun _ hx ↦ le_fiberSup hbdd (hmem _ hx)

/-- Attainment of `f a xStar` by `cachedBestReward` once a fiber maximizer `xStar` is in `xs`. -/
theorem cachedBestReward_eq_of_isMaxOn {f : A → X → ℝ} {sX : Set X} {a : A} {xs : List X}
    {xStar : X} (hx : xStar ∈ xs) (hsub : ∀ x ∈ xs, x ∈ sX) (hmax : IsMaxOn (f a) sX xStar) :
    cachedBestReward f a xs = f a xStar :=
  le_antisymm ((cachedBestReward_le_iff (List.ne_nil_of_mem hx)).mpr fun y hy ↦
    isMaxOn_iff.mp hmax y (hsub y hy)) (le_cachedBestReward hx)

/-- Attainment of the mixed global maximum `f a xStar` once `xStar ∈ xs` (`xs ⊆ sX`). -/
theorem cachedBestReward_eq_of_isMixedGlobalMaxOn {f : A → X → ℝ} {sA : Set A} {sX : Set X}
    {a : A} {xStar : X} {xs : List X} (hp : IsMixedGlobalMaxOn f sA sX (a, xStar))
    (hx : xStar ∈ xs) (hsub : ∀ x ∈ xs, x ∈ sX) :
    cachedBestReward f a xs = f a xStar :=
  cachedBestReward_eq_of_isMaxOn hx hsub (isMixedGlobalMaxOn_iff_fiber.mp hp).2.2.1

/-- For `n = 2` evaluations `[x₁, x₂]`, `f a x₂ < cachedBestReward f a [x₁, x₂]` whenever
`f a x₂ < f a x₁` (contrasting full-cache maximization with single-endpoint indexing). -/
theorem right_lt_cachedBestReward_pair (f : A → X → ℝ) (a : A) {x₁ x₂ : X}
    (hlt : f a x₂ < f a x₁) : f a x₂ < cachedBestReward f a [x₁, x₂] := by
  rw [cachedBestReward_pair, max_eq_left hlt.le]; exact hlt

/-- Symmetric strict dominance `f a x₁ < cachedBestReward f a [x₁, x₂]` when `f a x₁ < f a x₂`. -/
theorem left_lt_cachedBestReward_pair (f : A → X → ℝ) (a : A) {x₁ x₂ : X}
    (hlt : f a x₁ < f a x₂) : f a x₁ < cachedBestReward f a [x₁, x₂] := by
  rw [cachedBestReward_pair, max_eq_right hlt.le]; exact hlt

/-- Greedy GP Expected Improvement continuous step rule: returns `x₀` on `[]` and maximizes
`gpMaxEIAcquisition` over `x₀ :: cands` on any nonempty cache `xs`. -/
def gpGreedyStep (K : X → X → ℝ) (μ₀ σ : ℝ) (x₀ : X) (cands : List X) (f : A → X → ℝ) (a : A)
    (xs : List X) : X :=
  if xs = [] then x₀
  else
    argmaxList
      (gpMaxEIAcquisition K μ₀ σ (cachedBestReward f a xs)
        (fun i : Fin xs.length ↦ xs[i]) (fun i : Fin xs.length ↦ f a xs[i]))
      x₀ cands

@[simp, grind =] theorem gpGreedyStep_nil (K : X → X → ℝ) (μ₀ σ : ℝ) (x₀ : X) (cands : List X)
    (f : A → X → ℝ) (a : A) : gpGreedyStep K μ₀ σ x₀ cands f a [] = x₀ := (rfl)

/-- On a nonempty cache `xs ≠ []`, `gpGreedyStep` evaluates `argmaxList` of `gpMaxEIAcquisition`. -/
theorem gpGreedyStep_of_ne_nil (K : X → X → ℝ) (μ₀ σ : ℝ) (x₀ : X) (cands : List X)
    (f : A → X → ℝ) (a : A) {xs : List X} (hxs : xs ≠ []) :
    gpGreedyStep K μ₀ σ x₀ cands f a xs =
      argmaxList
        (gpMaxEIAcquisition K μ₀ σ (cachedBestReward f a xs)
          (fun i : Fin xs.length ↦ xs[i]) (fun i : Fin xs.length ↦ f a xs[i]))
        x₀ cands := by
  simp [gpGreedyStep, hxs]

/-- `gpGreedyStep` always returns an element of `x₀ :: cands`. -/
theorem gpGreedyStep_mem (K : X → X → ℝ) (μ₀ σ : ℝ) (x₀ : X) (cands : List X) (f : A → X → ℝ)
    (a : A) (xs : List X) :
    gpGreedyStep K μ₀ σ x₀ cands f a xs ∈ x₀ :: cands := by
  by_cases hxs : xs = []
  · rw [hxs]; simp
  · rw [gpGreedyStep_of_ne_nil K μ₀ σ x₀ cands f a hxs]; exact argmaxList_mem _ x₀ cands

/-- On `xs ≠ []`, `gpGreedyStep` maximizes `gpMaxEIAcquisition` over `{z | z ∈ x₀ :: cands}`. -/
theorem isMaxOn_gpGreedyStep (K : X → X → ℝ) (μ₀ σ : ℝ) (x₀ : X) (cands : List X)
    (f : A → X → ℝ) (a : A) {xs : List X} (hxs : xs ≠ []) :
    IsMaxOn
      (gpMaxEIAcquisition K μ₀ σ (cachedBestReward f a xs)
        (fun i : Fin xs.length ↦ xs[i]) (fun i : Fin xs.length ↦ f a xs[i]))
      {z | z ∈ x₀ :: cands}
      (gpGreedyStep K μ₀ σ x₀ cands f a xs) := by
  rw [gpGreedyStep_of_ne_nil K μ₀ σ x₀ cands f a hxs]; exact isMaxOn_argmaxList _ x₀ cands

end CachedContinuousOpt

/-! ### 3. Stateful Hybrid RL Optimizer and Stopping Criterion (Algorithm 1) -/

section StatefulHybridRL

/-- Mutable solver state of Algorithm 1 (*Hybrid RL Optimizer*): discrete action preferences
`pref`, per-action continuous evaluation cache `cache`, observed reward history `rewards`, and
incumbent trajectory `incumbents`. -/
@[ext]
structure HybridOptimizerState (A X : Type*) where
  /-- Numerical action preferences $H_t : \mathcal{A} \to \mathbb{R}$. -/
  pref : A → ℝ
  /-- Per-action continuous evaluation cache $\mathrm{Cache}[a]$. -/
  cache : A → List X
  /-- Chronological sequence of observed rewards $[R_0, \dots, R_{t-1}]$. -/
  rewards : List ℝ
  /-- Chronological sequence of step incumbents $[(X_0, R_0), \dots, (X_{t-1}, R_{t-1})]$. -/
  incumbents : List (X × ℝ)

/-- Initial Hybrid RL Optimizer state (`H_0 = 0`, `Cache[a] = []`, empty histories). -/
def initHybridState (A X : Type*) : HybridOptimizerState A X := ⟨0, fun _ ↦ [], [], []⟩

lemma initHybridState_def (A X : Type*) :
    initHybridState A X = ⟨0, fun _ ↦ [], [], []⟩ := (rfl)

@[simp, grind =] theorem initHybridState_pref (A X : Type*) :
    (initHybridState A X).pref = 0 := (rfl)

@[simp, grind =] theorem initHybridState_cache (A X : Type*) (a : A) :
    (initHybridState A X).cache a = [] := (rfl)

@[simp, grind =] theorem initHybridState_rewards (A X : Type*) :
    (initHybridState A X).rewards = [] := (rfl)

@[simp, grind =] theorem initHybridState_incumbents (A X : Type*) :
    (initHybridState A X).incumbents = [] := (rfl)

section FintypeRun

variable {A X : Type*} [Fintype A]

/-- One outer iteration of Algorithm 1 (*Hybrid RL Optimizer*) at `aChosen`. -/
def hybridRLStep (f : A → X → ℝ) (contStep : A → List X → X) (α : ℝ) (n : ℕ)
    (st : HybridOptimizerState A X) (aChosen : A) : HybridOptimizerState A X :=
  let c := iterateContSteps (contStep aChosen) n (st.cache aChosen)
  let r := cachedBestReward f aChosen c
  let rs := st.rewards ++ [r]
  { pref := gradientBanditUpdate α st.pref aChosen r (rs.sum / (rs.length : ℝ))
    cache := fun a ↦ @ite (List X) (a = aChosen) (Classical.propDecidable _) c (st.cache a)
    rewards := rs
    incumbents := st.incumbents ++ [(cacheIncumbent (f aChosen) (contStep aChosen []) c, r)] }

lemma hybridRLStep_def (f : A → X → ℝ) (contStep : A → List X → X) (α : ℝ) (n : ℕ)
    (st : HybridOptimizerState A X) (aChosen : A) :
    hybridRLStep f contStep α n st aChosen =
      let c := iterateContSteps (contStep aChosen) n (st.cache aChosen)
      let r := cachedBestReward f aChosen c
      let rs := st.rewards ++ [r]
      { pref := gradientBanditUpdate α st.pref aChosen r (rs.sum / (rs.length : ℝ))
        cache := fun a ↦ @ite (List X) (a = aChosen) (Classical.propDecidable _) c (st.cache a)
        rewards := rs
        incumbents :=
          st.incumbents ++ [(cacheIncumbent (f aChosen) (contStep aChosen []) c, r)] } := (rfl)

@[simp, grind =]
theorem hybridRLStep_cache_self (f : A → X → ℝ) (contStep : A → List X → X) (α : ℝ) (n : ℕ)
    (st : HybridOptimizerState A X) (aChosen : A) :
    (hybridRLStep f contStep α n st aChosen).cache aChosen =
      iterateContSteps (contStep aChosen) n (st.cache aChosen) := by
  simp [hybridRLStep_def]

/-- Cache isolation: every non-selected action `b ≠ aChosen` retains its exact previous cache. -/
theorem hybridRLStep_cache_of_ne (f : A → X → ℝ) (contStep : A → List X → X) (α : ℝ) (n : ℕ)
    (st : HybridOptimizerState A X) {aChosen b : A} (hb : b ≠ aChosen) :
    (hybridRLStep f contStep α n st aChosen).cache b = st.cache b := by
  simp [hybridRLStep_def, hb]

/-- Each outer Hybrid RL step adds `n` continuous evaluations across all action caches. -/
theorem sum_length_cache_hybridRLStep (f : A → X → ℝ) (contStep : A → List X → X) (α : ℝ)
    (n : ℕ) (st : HybridOptimizerState A X) (aChosen : A) :
    ∑ a : A, ((hybridRLStep f contStep α n st aChosen).cache a).length =
      (∑ a : A, (st.cache a).length) + n := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ aChosen),
    ← Finset.add_sum_erase _ (fun a ↦ (st.cache a).length) (Finset.mem_univ aChosen),
    hybridRLStep_cache_self, length_iterateContSteps]
  have hrest : ∑ a ∈ Finset.univ.erase aChosen,
      ((hybridRLStep f contStep α n st aChosen).cache a).length =
        ∑ a ∈ Finset.univ.erase aChosen, (st.cache a).length :=
    Finset.sum_congr rfl fun b hb ↦ by
      rw [hybridRLStep_cache_of_ne f contStep α n st (Finset.mem_erase.mp hb).1]
  rw [hrest]; omega

/-- Preference sum conservation under `hybridRLStep`. -/
theorem sum_pref_hybridRLStep (f : A → X → ℝ) (contStep : A → List X → X) (α : ℝ) (n : ℕ)
    (st : HybridOptimizerState A X) (aChosen : A) :
    ∑ a : A, (hybridRLStep f contStep α n st aChosen).pref a = ∑ a : A, st.pref a :=
  sum_gradientBanditUpdate α st.pref aChosen _ _

section RunInvariants

variable (f : A → X → ℝ) (contStep : A → List X → X) (α : ℝ) (n : ℕ) (actions : ℕ → A)

/-- Multi-step execution of Algorithm 1 along a discrete action sequence `actions : ℕ → A`. -/
def hybridRLRun : ℕ → HybridOptimizerState A X
  | 0 => initHybridState A X
  | t + 1 => hybridRLStep f contStep α n (hybridRLRun t) (actions t)

@[simp, grind =] theorem hybridRLRun_zero :
    hybridRLRun f contStep α n actions 0 = initHybridState A X := (rfl)

theorem hybridRLRun_succ (t : ℕ) :
    hybridRLRun f contStep α n actions (t + 1) =
      hybridRLStep f contStep α n (hybridRLRun f contStep α n actions t) (actions t) := (rfl)

/-- Step-$t$ observed reward $R_t$ produced along `hybridRLRun`. -/
def hybridStepReward (t : ℕ) : ℝ :=
  cachedBestReward f (actions t)
    (iterateContSteps (contStep (actions t)) n
      ((hybridRLRun f contStep α n actions t).cache (actions t)))

lemma hybridStepReward_def (t : ℕ) :
    hybridStepReward f contStep α n actions t =
      cachedBestReward f (actions t)
        (iterateContSteps (contStep (actions t)) n
          ((hybridRLRun f contStep α n actions t).cache (actions t))) := (rfl)

/-- Step-$t$ incumbent pair `(X_t, R_t) : X × ℝ` recorded for Algorithm 1 line 173. -/
def hybridStepIncumbent (t : ℕ) : X × ℝ :=
  let c := iterateContSteps (contStep (actions t)) n
    ((hybridRLRun f contStep α n actions t).cache (actions t))
  (cacheIncumbent (f (actions t)) (contStep (actions t) []) c, cachedBestReward f (actions t) c)

lemma hybridStepIncumbent_def (t : ℕ) :
    hybridStepIncumbent f contStep α n actions t =
      (cacheIncumbent (f (actions t)) (contStep (actions t) [])
          (iterateContSteps (contStep (actions t)) n
            ((hybridRLRun f contStep α n actions t).cache (actions t))),
        hybridStepReward f contStep α n actions t) := (rfl)

/-- Exact characterization of the reward history list at step `t`. -/
theorem rewards_hybridRLRun_eq_map_range (t : ℕ) :
    (hybridRLRun f contStep α n actions t).rewards =
      (List.range t).map (hybridStepReward f contStep α n actions) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [hybridRLRun_succ, hybridRLStep_def, List.range_succ, List.map_append, List.map_singleton]
    dsimp only; rw [ih, ← hybridStepReward_def]

@[simp, grind =] theorem length_rewards_hybridRLRun (t : ℕ) :
    (hybridRLRun f contStep α n actions t).rewards.length = t := by
  rw [rewards_hybridRLRun_eq_map_range, List.length_map, List.length_range]

/-- Exact characterization of the incumbent history list at step `t`. -/
theorem incumbents_hybridRLRun_eq_map_range (t : ℕ) :
    (hybridRLRun f contStep α n actions t).incumbents =
      (List.range t).map (hybridStepIncumbent f contStep α n actions) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [hybridRLRun_succ, hybridRLStep_def, List.range_succ, List.map_append, List.map_singleton]
    dsimp only; rw [ih, hybridStepIncumbent_def, hybridStepReward_def]

@[simp, grind =] theorem length_incumbents_hybridRLRun (t : ℕ) :
    (hybridRLRun f contStep α n actions t).incumbents.length = t := by
  rw [incumbents_hybridRLRun_eq_map_range, List.length_map, List.length_range]

private lemma list_range_map_sum_eq_finset_sum (g : ℕ → ℝ) (k : ℕ) :
    ((List.range k).map g).sum = ∑ i ∈ Finset.range k, g i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, Finset.sum_range_succ, ih]

/-- The empirical reward average inside `hybridRLStep` at step `t` agrees identically with
`runningRewardAvg (hybridStepReward f contStep α n actions) t`. -/
theorem sum_rewards_div_length_hybridRLRun_succ_eq_runningRewardAvg (t : ℕ) :
    (hybridRLRun f contStep α n actions (t + 1)).rewards.sum /
        ((hybridRLRun f contStep α n actions (t + 1)).rewards.length : ℝ) =
      runningRewardAvg (hybridStepReward f contStep α n actions) t := by
  rw [length_rewards_hybridRLRun, rewards_hybridRLRun_eq_map_range,
    list_range_map_sum_eq_finset_sum, runningRewardAvg_def]
  push_cast; rfl

/-- Exact trajectory bridge: at every outer step `t : ℕ`, the preference vector of `hybridRLRun`
equals `gradientBanditTrajectory α actions (hybridStepReward f contStep α n actions) t`. -/
theorem pref_hybridRLRun_eq_gradientBanditTrajectory (t : ℕ) :
    (hybridRLRun f contStep α n actions t).pref =
      gradientBanditTrajectory α actions (hybridStepReward f contStep α n actions) t := by
  induction t with
  | zero => rw [hybridRLRun_zero, initHybridState_pref, gradientBanditTrajectory_zero]
  | succ t ih =>
    have havg := sum_rewards_div_length_hybridRLRun_succ_eq_runningRewardAvg f contStep α n
      actions t
    rw [hybridRLRun_succ, hybridRLStep_def] at havg ⊢
    dsimp only at havg ⊢
    rw [havg, ← hybridStepReward_def, ih, gradientBanditTrajectory_succ]

/-- At `t = 1`, `hybridRLRun` preferences remain `0` because `R_0 - \bar{R}_0 = 0`. -/
theorem pref_hybridRLRun_one_eq_zero : (hybridRLRun f contStep α n actions 1).pref = 0 := by
  rw [pref_hybridRLRun_eq_gradientBanditTrajectory, gradientBanditTrajectory_one_eq_zero]

/-- Preference zero-sum invariant: `∑ a : A, (hybridRLRun ... t).pref a = 0` for all `t : ℕ`. -/
theorem sum_pref_hybridRLRun_eq_zero (t : ℕ) :
    ∑ a : A, (hybridRLRun f contStep α n actions t).pref a = 0 := by
  rw [pref_hybridRLRun_eq_gradientBanditTrajectory]
  exact sum_gradientBanditTrajectory_eq_zero α actions _ t

/-- Persistent full-support Softmax exploration on every discrete action `a : A`. -/
theorem softmaxProb_hybridRLRun_pos (t : ℕ) (a : A) :
    0 < softmaxProb (hybridRLRun f contStep α n actions t).pref a :=
  softmaxProb_pos (hybridRLRun f contStep α n actions t).pref a

/-- Cumulative evaluation budget invariant: after `t` outer RL iterations with `n` inner steps per
iteration, the total number of cached continuous evaluations across all actions is `t * n`. -/
theorem sum_length_cache_hybridRLRun (t : ℕ) :
    ∑ a : A, ((hybridRLRun f contStep α n actions t).cache a).length = t * n := by
  induction t with
  | zero => simp
  | succ t ih => rw [hybridRLRun_succ, sum_length_cache_hybridRLStep, ih, Nat.succ_mul]

/-- Prefix monotonicity of every per-action cache across outer iterations `t₁ ≤ t₂`. -/
theorem prefix_cache_hybridRLRun_of_le (a : A) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    (hybridRLRun f contStep α n actions t₁).cache a <+:
      (hybridRLRun f contStep α n actions t₂).cache a := by
  induction hle with
  | refl => exact List.prefix_rfl
  | @step m _ ih =>
    refine ih.trans ?_; rw [hybridRLRun_succ]
    by_cases ha : a = actions m
    · rw [ha, hybridRLStep_cache_self]; exact prefix_iterateContSteps (contStep (actions m)) n _
    · rw [hybridRLStep_cache_of_ne f contStep α n _ ha]

/-- Monotonic per-action reward improvement across outer iterations `t₁ ≤ t₂` whenever `cache a`
is nonempty at `t₁`. -/
theorem cachedBestReward_hybridRLRun_mono {a : A} {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (hne : (hybridRLRun f contStep α n actions t₁).cache a ≠ []) :
    cachedBestReward f a ((hybridRLRun f contStep α n actions t₁).cache a) ≤
      cachedBestReward f a ((hybridRLRun f contStep α n actions t₂).cache a) :=
  cachedBestReward_mono_subset f a hne
    (prefix_cache_hybridRLRun_of_le f contStep α n actions a hle).subset

end RunInvariants

/-- Persistent full-support `softmaxPolicy` mass in `ℝ` on any nonempty finite action space. -/
theorem toReal_softmaxPolicy_hybridRLRun_pos [Nonempty A] (f : A → X → ℝ)
    (contStep : A → List X → X) (α : ℝ) (n : ℕ) (actions : ℕ → A) (t : ℕ) (a : A) :
    0 < (softmaxPolicy (hybridRLRun f contStep α n actions t).pref a).toReal := by
  rw [toReal_softmaxPolicy_apply]; exact softmaxProb_hybridRLRun_pos f contStep α n actions t a

/-- Whenever `0 < n`, the incumbent coordinate `(hybridStepIncumbent ... t).1` achieves
`(hybridStepIncumbent ... t).2` at `actions t`. -/
theorem apply_fst_hybridStepIncumbent (f : A → X → ℝ) (contStep : A → List X → X) (α : ℝ)
    {n : ℕ} (hn : 0 < n) (actions : ℕ → A) (t : ℕ) :
    f (actions t) (hybridStepIncumbent f contStep α n actions t).1 =
      (hybridStepIncumbent f contStep α n actions t).2 := by
  rw [hybridStepIncumbent_def, hybridStepReward_def]
  exact apply_cacheIncumbent_eq_cachedBestReward f (actions t) (contStep (actions t) [])
    (iterateContSteps_ne_nil_of_pos hn _)

/-- Once an action is selected at step `k < t` with `0 < n`, its cache at step `t` is nonempty. -/
theorem cache_hybridRLRun_ne_nil_of_visited (f : A → X → ℝ) (contStep : A → List X → X) (α : ℝ)
    {n : ℕ} (hn : 0 < n) (actions : ℕ → A) {k t : ℕ} (hkt : k < t) :
    (hybridRLRun f contStep α n actions t).cache (actions k) ≠ [] := by
  have h1 : (hybridRLRun f contStep α n actions (k + 1)).cache (actions k) ≠ [] := by
    rw [hybridRLRun_succ, hybridRLStep_cache_self]; exact iterateContSteps_ne_nil_of_pos hn _
  have hpref := prefix_cache_hybridRLRun_of_le f contStep α n actions (actions k)
    (Nat.succ_le_of_lt hkt)
  intro hnil; rw [hnil, List.prefix_nil] at hpref; exact h1 hpref

/-- Domain invariance of all action caches along `hybridRLRun`. -/
theorem forall_mem_cache_hybridRLRun (f : A → X → ℝ) {contStep : A → List X → X} {sX : Set X}
    (hstep : ∀ (a : A) (ys : List X), (∀ y ∈ ys, y ∈ sX) → contStep a ys ∈ sX)
    (α : ℝ) (n : ℕ) (actions : ℕ → A) (t : ℕ) (a : A) :
    ∀ x ∈ (hybridRLRun f contStep α n actions t).cache a, x ∈ sX := by
  induction t generalizing a with
  | zero => simp
  | succ t ih =>
    rw [hybridRLRun_succ]
    by_cases ha : a = actions t
    · rw [ha, hybridRLStep_cache_self]
      exact forall_mem_iterateContSteps (hstep (actions t)) n (ih (actions t))
    · rw [hybridRLStep_cache_of_ne f contStep α n _ ha]; exact ih a

end FintypeRun

/-- Number of occurrences of `z : β` along `seq : ℕ → β` within the trailing window
`Finset.Ico ((t + 1) - T) (t + 1)` of up to `T` iterations ending at `t`. -/
def windowCount {β : Type*} (T : ℕ) (seq : ℕ → β) (t : ℕ) (z : β) : ℕ :=
  (@Finset.filter ℕ (fun k ↦ seq k = z) (Classical.decPred _)
    (Finset.Ico ((t + 1) - T) (t + 1))).card

lemma windowCount_def {β : Type*} (T : ℕ) (seq : ℕ → β) (t : ℕ) (z : β) :
    windowCount T seq t z =
      (@Finset.filter ℕ (fun k ↦ seq k = z) (Classical.decPred _)
        (Finset.Ico ((t + 1) - T) (t + 1))).card := (rfl)

/-- Sliding-window stopping predicate (Algorithm 1 line 173): some element `z : β` appears at
least `m` times among the last `T` iterates ending at step `t`. -/
def appearsAtLeastInLast {β : Type*} (m T : ℕ) (seq : ℕ → β) (t : ℕ) : Prop :=
  ∃ z : β, m ≤ windowCount T seq t z

lemma appearsAtLeastInLast_def {β : Type*} (m T : ℕ) (seq : ℕ → β) (t : ℕ) :
    appearsAtLeastInLast m T seq t = (∃ z : β, m ≤ windowCount T seq t z) := (rfl)

@[simp, grind =] theorem appearsAtLeastInLast_iff {β : Type*} {m T : ℕ} {seq : ℕ → β} {t : ℕ} :
    appearsAtLeastInLast m T seq t ↔ ∃ z : β, m ≤ windowCount T seq t z := Iff.rfl

/-- Finite-incumbent pigeonhole termination theorem: if `seq : ℕ → β` takes values in a finite set
`S : Set β` and `1 ≤ m`, then for any window length `T` with `S.ncard * (m - 1) + 1 ≤ T` and step
`t` with `T ≤ t + 1`, `appearsAtLeastInLast m T seq t` holds unconditionally. -/
theorem appearsAtLeastInLast_of_mapsTo_finite {β : Type*} {S : Set β} (hS : S.Finite)
    {seq : ℕ → β} (hmem : ∀ k : ℕ, seq k ∈ S) {m T t : ℕ} (hm : 1 ≤ m)
    (hT : S.ncard * (m - 1) + 1 ≤ T) (ht : T ≤ t + 1) :
    appearsAtLeastInLast m T seq t := by
  classical
  let W : Finset ℕ := Finset.Ico ((t + 1) - T) (t + 1)
  let F : Finset β := hS.toFinset
  have hF_card : F.card = S.ncard := (Set.ncard_eq_toFinset_card S hS).symm
  have hW_card : W.card = T := by simp only [W, Nat.card_Ico]; omega
  have hmaps : ∀ k ∈ W, seq k ∈ F := fun k _ ↦ hS.mem_toFinset.mpr (hmem k)
  have hsum : ∑ z ∈ F, windowCount T seq t z = T := by
    calc
      ∑ z ∈ F, windowCount T seq t z
          = ∑ z ∈ F, (W.filter fun k ↦ seq k = z).card :=
            Finset.sum_congr rfl fun z _ ↦ by rw [windowCount_def]
      _ = W.card := (Finset.card_eq_sum_card_fiberwise hmaps).symm
      _ = T := hW_card
  by_contra hnot
  rw [appearsAtLeastInLast_iff] at hnot; push Not at hnot
  have hbound : ∀ z ∈ F, windowCount T seq t z ≤ m - 1 := fun z _ ↦ by have := hnot z; omega
  have hsum_le : ∑ z ∈ F, windowCount T seq t z ≤ F.card * (m - 1) := by
    simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul F (fun z ↦ windowCount T seq t z)
      (m - 1) hbound
  rw [hsum, hF_card] at hsum_le; omega

/-- Concrete stopping guarantee for `hybridStepIncumbent`: when `A` is finite, `0 < n`, and
`contStep` proposes candidates inside a finite set `sX : Set X`, Algorithm 1's stopping criterion
holds at every step `t` once `(Fintype.card A * sX.ncard) * (m - 1) + 1 ≤ T ≤ t + 1` (`1 ≤ m`). -/
theorem hybridRL_stops_of_finite_candidates {A X : Type*} [Fintype A] (f : A → X → ℝ)
    {contStep : A → List X → X} {sX : Set X} (hsX : sX.Finite)
    (hstep : ∀ (a : A) (ys : List X), (∀ y ∈ ys, y ∈ sX) → contStep a ys ∈ sX)
    (α : ℝ) {n : ℕ} (hn : 0 < n) (actions : ℕ → A) {m T t : ℕ} (hm : 1 ≤ m)
    (hT : (Fintype.card A * sX.ncard) * (m - 1) + 1 ≤ T) (ht : T ≤ t + 1) :
    appearsAtLeastInLast m T (hybridStepIncumbent f contStep α n actions) t := by
  let S : Set (X × ℝ) := (fun p : A × X ↦ (p.2, f p.1 p.2)) '' ((Set.univ : Set A) ×ˢ sX)
  have hprod_fin : ((Set.univ : Set A) ×ˢ sX).Finite := Set.finite_univ.prod hsX
  have hS_fin : S.Finite := hprod_fin.image _
  have hS_card : S.ncard ≤ Fintype.card A * sX.ncard := by
    have himg : S.ncard ≤ ((Set.univ : Set A) ×ˢ sX).ncard := Set.ncard_image_le hprod_fin
    have hprd : ((Set.univ : Set A) ×ˢ sX).ncard = Fintype.card A * sX.ncard := by
      rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card]
    omega
  have hmem : ∀ k : ℕ, hybridStepIncumbent f contStep α n actions k ∈ S := fun k ↦ by
    have hcache_sX := forall_mem_iterateContSteps (hstep (actions k)) n
      (forall_mem_cache_hybridRLRun f hstep α n actions k (actions k))
    have hx_mem : (hybridStepIncumbent f contStep α n actions k).1 ∈ sX :=
      hcache_sX _ (cacheIncumbent_mem (f (actions k)) (contStep (actions k) [])
        (iterateContSteps_ne_nil_of_pos hn _))
    exact ⟨(actions k, (hybridStepIncumbent f contStep α n actions k).1),
      ⟨Set.mem_univ _, hx_mem⟩, Prod.ext rfl (apply_fst_hybridStepIncumbent f contStep α hn
        actions k)⟩
  have hT' : S.ncard * (m - 1) + 1 ≤ T := by
    have := Nat.mul_le_mul_right (m - 1) hS_card; omega
  exact appearsAtLeastInLast_of_mapsTo_finite hS_fin hmem hm hT' ht

end StatefulHybridRL

/-! ### 4. Concrete Instantiation on the Composition Function Benchmark (`n = 3`) -/

section CompositionInstantiation

/-- Discrete second-coordinate embedding `Fin 5 → ℝ` mapping `{0, 1, 2, 3, 4}` onto
`{-1, 0, 1, 2, 3}` for Benchmark 2 (Composition function $f_2$). -/
def compositionDiscX (j : Fin 5) : ℝ := (j.val : ℝ) - 1

lemma compositionDiscX_def (j : Fin 5) : compositionDiscX j = (j.val : ℝ) - 1 := (rfl)

/-- Mixed-variable Composition Function objective `f_2` on `(Fin 3 × Fin 5) × ℝ`. -/
def compositionMixedObj (a : Fin 3 × Fin 5) (y : ℝ) : ℝ :=
  compositionBench a.1 (compositionDiscX a.2) y

lemma compositionMixedObj_def (a : Fin 3 × Fin 5) (y : ℝ) :
    compositionMixedObj a y = compositionBench a.1 (compositionDiscX a.2) y := (rfl)

/-- Every pair `(a, y)` with `y ∈ [-5, 5]` embeds into `compositionSearchRegion`. -/
theorem compositionMixedObj_mem_searchRegion (a : Fin 3 × Fin 5) {y : ℝ}
    (hy : y ∈ Set.Icc (-5) 5) :
    (a.1, compositionDiscX a.2, y) ∈ compositionSearchRegion := by
  rw [mem_compositionSearchRegion, compositionDiscX_def]
  refine ⟨⟨(a.2.val : ℤ) - 1, ⟨by omega, ?_⟩, by push_cast; ring⟩, hy⟩
  have hlt : a.2.val < 5 := a.2.isLt; omega

/-- Optimal value `compositionMixedObj (2, 1) 0 = 20` (`u = 2`, `x = 0`, `y = 0`). -/
@[simp, grind =] theorem compositionMixedObj_opt : compositionMixedObj (2, 1) 0 = 20 := by
  rw [compositionMixedObj_def, compositionDiscX_def]; norm_num [compositionBench_opt]

/-- Global upper bound `compositionMixedObj a y ≤ 20`. -/
theorem compositionMixedObj_le_twenty (a : Fin 3 × Fin 5) (y : ℝ) :
    compositionMixedObj a y ≤ 20 :=
  compositionBench_le_twenty a.1 (compositionDiscX a.2) y

/-- `((2, 1), 0)` is a mixed global maximizer of `compositionMixedObj` on
`Set.univ ×ˢ Set.Icc (-5) 5`. -/
theorem isMixedGlobalMaxOn_compositionMixedObj :
    IsMixedGlobalMaxOn compositionMixedObj Set.univ (Set.Icc (-5) 5) ((2, 1), 0) := by
  rw [isMixedGlobalMaxOn_iff_fiber]
  refine ⟨Set.mem_univ _, ⟨by norm_num, by norm_num⟩,
    isMaxOn_iff.mpr fun y _ ↦ ?_, fun b _ y _ ↦ ?_⟩
  · rw [compositionMixedObj_opt]; exact compositionMixedObj_le_twenty (2, 1) y
  · rw [compositionMixedObj_opt]; exact compositionMixedObj_le_twenty b y

/-- The joint supremum of `compositionMixedObj` over `Set.univ ×ˢ Set.Icc (-5) 5` equals `20`. -/
theorem sSup_compositionMixedObj_eq_twenty :
    sSup (Function.uncurry compositionMixedObj '' (Set.univ ×ˢ Set.Icc (-5) 5)) = 20 := by
  rw [isMixedGlobalMaxOn_compositionMixedObj.sSup_eq, Function.uncurry_apply_pair,
    compositionMixedObj_opt]

/-- Concrete Bayesian Optimization step rule for `compositionMixedObj` on `[-5, 5]`: evaluates
initial exploration endpoints `-2`, `2` and thereafter maximizes `gpMaxEIAcquisition` with
`rbfKernel1D 1` over `[-2, 0, 2]`. -/
def compositionBOStep (a : Fin 3 × Fin 5) : List ℝ → ℝ
  | [] => -2
  | [_] => 2
  | x₁ :: x₂ :: rest =>
      gpGreedyStep (rbfKernel1D 1) 0 1 (-2) [0, 2] compositionMixedObj a (x₁ :: x₂ :: rest)

@[simp, grind =] theorem compositionBOStep_nil (a : Fin 3 × Fin 5) :
    compositionBOStep a [] = -2 := (rfl)

@[simp, grind =] theorem compositionBOStep_singleton (a : Fin 3 × Fin 5) (x : ℝ) :
    compositionBOStep a [x] = 2 := (rfl)

theorem compositionBOStep_cons_cons (a : Fin 3 × Fin 5) (x₁ x₂ : ℝ) (rest : List ℝ) :
    compositionBOStep a (x₁ :: x₂ :: rest) =
      gpGreedyStep (rbfKernel1D 1) 0 1 (-2) [0, 2] compositionMixedObj a (x₁ :: x₂ :: rest) := (rfl)

/-- Every candidate selected by `compositionBOStep` lies in `[-5, 5]`. -/
theorem compositionBOStep_mem_Icc (a : Fin 3 × Fin 5) (xs : List ℝ) :
    compositionBOStep a xs ∈ Set.Icc (-5) 5 := by
  rcases xs with _ | ⟨x₁, _ | ⟨x₂, rest⟩⟩
  · norm_num
  · norm_num
  · rw [compositionBOStep_cons_cons]
    have hmem := gpGreedyStep_mem (rbfKernel1D 1) 0 1 (-2) [0, 2] compositionMixedObj a
      (x₁ :: x₂ :: rest)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h <;> rw [h] <;> norm_num

/-- After initial exploration `[-2, 2]`, GP Expected Improvement maximization with `rbfKernel1D 1`
over `[-2, 0, 2]` strictly prefers and selects the unvisited midpoint `0`. -/
theorem compositionBOStep_pair_neg_two_two (a : Fin 3 × Fin 5) :
    compositionBOStep a [-2, 2] = 0 := by
  rw [compositionBOStep_cons_cons,
    gpGreedyStep_of_ne_nil _ _ _ _ _ _ _ (List.cons_ne_nil (-2) [2])]
  set xs : Fin 2 → ℝ := ![-2, 2]
  set ys : Fin 2 → ℝ := fun i ↦ compositionMixedObj a (xs i)
  set yBest : ℝ := cachedBestReward compositionMixedObj a [-2, 2]
  have hxs_eq : (fun i : Fin ([-2, 2] : List ℝ).length ↦ ([-2, 2] : List ℝ)[i]) = xs := by
    funext i; fin_cases i <;> rfl
  have hys_eq :
      (fun i : Fin ([-2, 2] : List ℝ).length ↦ compositionMixedObj a ([-2, 2] : List ℝ)[i]) =
        ys := by
    funext i; fin_cases i <;> rfl
  rw [hxs_eq, hys_eq]
  have hpos2 : (kernelGram (rbfKernel1D 1) xs).PosDef :=
    posDef_kernelGram_rbfKernel1D_two one_ne_zero (by norm_num [xs])
  have hunit : IsUnit (kernelGram (rbfKernel1D 1) xs).det := hpos2.det_pos.ne'.isUnit
  have hsnoc : Fin.snoc xs (0 : ℝ) = ![-2, 2, 0] := by funext i; fin_cases i <;> rfl
  have hpos3 : (kernelGram (rbfKernel1D 1) (Fin.snoc xs 0)).PosDef := by
    rw [hsnoc]
    simpa using posDef_kernelGram_rbfKernel1D_symm_three one_ne_zero 0 (two_ne_zero : (2 : ℝ) ≠ 0)
  have hei0_pos : 0 < gpMaxEIAcquisition (rbfKernel1D 1) 0 1 yBest xs ys 0 :=
    gpMaxEIAcquisition_pos_of_snoc_posDef (rbfKernel1D_comm 1)
      (rbfKernel1D_self one_ne_zero 0) hpos3 0 zero_lt_one yBest ys
  have hei_neg2 : gpMaxEIAcquisition (rbfKernel1D 1) 0 1 yBest xs ys (-2) = 0 :=
    gpMaxEIAcquisition_eval_eq_zero (i := 0) hunit (rbfKernel1D_self one_ne_zero (xs 0)) 0 1
      (le_cachedBestReward (by simp : (-2 : ℝ) ∈ ([-2, 2] : List ℝ)))
  have hei_pos2 : gpMaxEIAcquisition (rbfKernel1D 1) 0 1 yBest xs ys 2 = 0 :=
    gpMaxEIAcquisition_eval_eq_zero (i := 1) hunit (rbfKernel1D_self one_ne_zero (xs 1)) 0 1
      (le_cachedBestReward (by simp : (2 : ℝ) ∈ ([-2, 2] : List ℝ)))
  refine argmaxList_eq_of_strict_max (by simp) fun y hy hne ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl <;> [linarith; exact (hne rfl).elim; linarith]

/-- Executing `n = 3` continuous steps of `compositionBOStep a` from `[]` yields `[-2, 2, 0]`. -/
@[simp, grind =] theorem iterateContSteps_compositionBOStep_three (a : Fin 3 × Fin 5) :
    iterateContSteps (compositionBOStep a) 3 [] = [-2, 2, 0] := by
  simp [iterateContSteps_succ, compositionBOStep_pair_neg_two_two]

/-- Joint non-vacuity and optimality witness on Benchmark 2 (`compositionMixedObj`, `n = 3` inner
BO steps per Figure 2 caption, `rbfKernel1D 1`, `α = 1 / 2`):
1. Cached points `![-2, 2]` yield a strictly positive definite `2 × 2` RBF Gram matrix and strictly
   positive `gpMaxEIAcquisition` at unvisited candidate `0`, so `compositionBOStep` visits `0`.
2. Across every action sequence `actions` and horizon `t`, `hybridRLRun` conserves
   `∑ a, pref a = 0`, maintains strictly positive `softmaxProb` on all `15` discrete actions, and
   uses `t * 3` continuous evaluations inside `[-5, 5]`.
3. Once optimal discrete action `(2, 1)` (`u = 2, x = 0`) is visited at `k < t`, its cached best
   reward at step `t` equals the exact mixed global maximum `20 = sSup ...`. -/
theorem hybridRL_compositionBench_witness :
    (kernelGram (rbfKernel1D 1) ![-2, 2]).PosDef ∧
      (∀ (yBest : ℝ) (ys : Fin 2 → ℝ),
        0 < gpMaxEIAcquisition (rbfKernel1D 1) 0 1 yBest ![-2, 2] ys 0) ∧
      (∀ (actions : ℕ → Fin 3 × Fin 5) (t : ℕ),
        (∑ a : Fin 3 × Fin 5,
            (hybridRLRun compositionMixedObj compositionBOStep (1 / 2) 3 actions t).pref a = 0) ∧
        (∀ a : Fin 3 × Fin 5,
          0 < softmaxProb
            (hybridRLRun compositionMixedObj compositionBOStep (1 / 2) 3 actions t).pref a) ∧
        (∑ a : Fin 3 × Fin 5,
            ((hybridRLRun compositionMixedObj compositionBOStep (1 / 2) 3 actions t).cache
              a).length = t * 3) ∧
        (∀ (k : ℕ), k < t → actions k = (2, 1) →
          cachedBestReward compositionMixedObj (2, 1)
              ((hybridRLRun compositionMixedObj compositionBOStep (1 / 2) 3 actions t).cache
                (2, 1)) =
            sSup (Function.uncurry compositionMixedObj '' (Set.univ ×ˢ Set.Icc (-5) 5)))) := by
  have hpos2 : (kernelGram (rbfKernel1D 1) ![-2, 2]).PosDef :=
    posDef_kernelGram_rbfKernel1D_two one_ne_zero (by norm_num)
  have hsnoc : Fin.snoc ![-2, 2] (0 : ℝ) = ![-2, 2, 0] := by funext i; fin_cases i <;> rfl
  have hpos3 : (kernelGram (rbfKernel1D 1) (Fin.snoc ![-2, 2] 0)).PosDef := by
    rw [hsnoc]
    simpa using posDef_kernelGram_rbfKernel1D_symm_three one_ne_zero 0 (two_ne_zero : (2 : ℝ) ≠ 0)
  refine ⟨hpos2,
    fun yBest ys ↦ gpMaxEIAcquisition_pos_of_snoc_posDef (rbfKernel1D_comm 1)
      (rbfKernel1D_self one_ne_zero 0) hpos3 0 zero_lt_one yBest ys,
    fun actions t ↦ ⟨sum_pref_hybridRLRun_eq_zero _ _ _ _ actions t,
      fun a ↦ softmaxProb_hybridRLRun_pos _ _ _ _ actions t a,
      sum_length_cache_hybridRLRun _ _ _ _ actions t, fun k hkt hact ↦ ?_⟩⟩
  rw [sSup_compositionMixedObj_eq_twenty]
  have hmem_t : ∀ y ∈
      (hybridRLRun compositionMixedObj compositionBOStep (1 / 2) 3 actions t).cache (2, 1),
      y ∈ Set.Icc (-5) 5 :=
    forall_mem_cache_hybridRLRun compositionMixedObj
      (fun a ys _ ↦ compositionBOStep_mem_Icc a ys) (1 / 2) 3 actions t (2, 1)
  have hzero_or_nil : ∀ (s : ℕ) (a : Fin 3 × Fin 5),
      (hybridRLRun compositionMixedObj compositionBOStep (1 / 2) 3 actions s).cache a = [] ∨
        (0 : ℝ) ∈
          (hybridRLRun compositionMixedObj compositionBOStep (1 / 2) 3 actions s).cache a := by
    intro s; induction s with
    | zero => intro a; exact Or.inl rfl
    | succ s ih =>
      intro a; rw [hybridRLRun_succ]
      by_cases ha : a = actions s
      · rw [ha, hybridRLStep_cache_self]
        exact (ih (actions s)).elim
          (fun hnil ↦ by
            rw [hnil, iterateContSteps_compositionBOStep_three]
            exact Or.inr (by simp))
          fun hmem0 ↦ Or.inr (mem_iterateContSteps_of_mem hmem0)
      · rw [hybridRLStep_cache_of_ne _ _ _ _ _ ha]; exact ih a
  have hne : (hybridRLRun compositionMixedObj compositionBOStep (1 / 2) 3 actions t).cache
      (2, 1) ≠ [] := by
    rw [← hact]
    exact cache_hybridRLRun_ne_nil_of_visited compositionMixedObj compositionBOStep (1 / 2)
      (by decide : 0 < 3) actions hkt
  rw [cachedBestReward_eq_of_isMixedGlobalMaxOn isMixedGlobalMaxOn_compositionMixedObj
    ((hzero_or_nil t (2, 1)).resolve_left hne) hmem_t, compositionMixedObj_opt]

end CompositionInstantiation

end Papers.arxiv_2405_20500.Optimization

end
end
