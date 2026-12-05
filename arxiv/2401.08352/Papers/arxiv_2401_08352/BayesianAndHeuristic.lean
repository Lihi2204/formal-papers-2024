module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury Zabegaev, Eirik Keilegavlen, Einar
   Iversen, Inga Berre, "Automated solver selection for simulation of multiphysics processes in
   porous media", arXiv:2401.08352, https://arxiv.org/abs/2401.08352v1, DOI:
   https://doi.org/10.1016/j.cma.2024.117031. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import PaperLib.Statistics.Bayesian.OrdinaryKriging
public import Mathlib.Probability.Independence.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Bayesian Gaussian Process Optimization and Heuristic Exploration for Solver Selection

This module formalizes the machine learning regression, Bayesian optimization, and heuristic
$\varepsilon$-greedy exploration policies of Zabegaev, Keilegavlen, Iversen, and Berre
(`arXiv:2401.08352v1`) for online solver selection in multiphysics porous media simulations:

1. **Radial Basis Function (RBF) Kernel and Canonical Gaussian Process Realization**:
   `SolverSelection.rbfKernel`, symmetry, unit diagonal, strict positivity, upper bound by $1$,
   distance-monotonicity, isometry invariance, far-field decay to $0$, positive semidefiniteness on
   finite-dimensional Euclidean spaces (`SolverSelection.isCovarianceKernel_rbfKernel`,
   `SolverSelection.posSemidef_rbfGramMatrix`), and canonical zero-mean Gaussian process realization
   (`SolverSelection.rbfGaussianProcessLaw`) with multivariate normal finite-dimensional marginals,
   zero coordinate mean, RBF coordinate covariance, and unit prior variance.
2. **Gaussian Process Posterior Mean and Variance via Simple Kriging**:
   `SolverSelection.rbfGramMatrix`, `SolverSelection.rbfCrossVec`,
   `SolverSelection.gpPosteriorMean`, and `SolverSelection.gpPosteriorVar`, positive definiteness of
   nugget-regularized, single-node, and two-node Gram matrices, exact noiseless interpolation and
   vanishing posterior variance at training nodes, posterior variance bounds
   $0 \le \sigma_D^2 \le 1$ on `EuclideanSpace ℝ ι`, the closed-form single-node posterior variance
   and its strict increase with distance from the training point, and $n$-node far-field convergence
   $\sigma_D^2(x) \to 1$ as $\|x\| \to \infty$.
3. **Upper Confidence Bound (UCB) Acquisition Function**:
   `SolverSelection.ucbAcquisition` and `SolverSelection.gpUCB`, reduction to pure exploitation at
   zero variance or zero exploration weight, monotonicity in mean, variance, and $\alpha$, sharp
   exploration-dominance threshold characterization, and exact recovery of observed rewards at
   noiseless training nodes.
4. **Heuristic $\varepsilon$-Greedy Policy, Piecewise-Constant Ensembles, and Multi-Instance
   Exploration**: multiplicative exploration decay `SolverSelection.epsSchedule`, piecewise-constant
   indicator regression ensembles `SolverSelection.indicatorEnsemble`, and multi-instance
   exploration probability `SolverSelection.multiExploreProb`
   ($1 - \prod_{i=1}^k (1 - \varepsilon_i)$) with a measure-theoretic union-of-independent-events
   theorem (`SolverSelection.prob_iUnion_eq_multiExploreProb`), strict monotonicity in the number of
   solver categories, and exact evaluations for $2$ and $19$ categorical instances at
   $\varepsilon = 1/2$.

## Main declarations

* `SolverSelection.rbfKernel`, `SolverSelection.isCovarianceKernel_rbfKernel`,
  `SolverSelection.rbfGaussianProcessLaw`: radial basis function kernel, positive semidefiniteness
  on `EuclideanSpace ℝ ι`, and canonical Gaussian process path law.
* `SolverSelection.rbfGramMatrix`, `SolverSelection.rbfCrossVec`,
  `SolverSelection.gpPosteriorMean`, `SolverSelection.gpPosteriorVar`,
  `SolverSelection.gpPosteriorMean_at_node`, `SolverSelection.gpPosteriorVar_at_node`,
  `SolverSelection.gpPosteriorVar_nonneg`, `SolverSelection.gpPosteriorVar_le_one`,
  `SolverSelection.gpPosteriorVar_fin_one`, `SolverSelection.tendsto_gpPosteriorVar_one`: Gaussian
  process posterior predictors, exact interpolation, variance bounds, single-node monotonicity, and
  far-field variance convergence to $1$.
* `SolverSelection.ucbAcquisition`, `SolverSelection.gpUCB`,
  `SolverSelection.ucbAcquisition_lt_iff_of_var_lt`, `SolverSelection.gpUCB_at_node_eq_obs`: UCB
  acquisition function, exploration-vs-exploitation dominance threshold, and training-node value.
* `SolverSelection.epsSchedule`, `SolverSelection.indicatorEnsemble`,
  `SolverSelection.multiExploreProb`, `SolverSelection.prob_iUnion_eq_multiExploreProb`:
  multiplicative $\varepsilon$-schedule, piecewise-constant regression ensemble, and multi-instance
  exploration probability.

## Source correspondence

* `2.2_algorithm.tex`:
  * : `SolverSelection.rbfKernel`, `SolverSelection.rbfKernel_def`,
    `SolverSelection.rbfKernel_symm`, `SolverSelection.rbfKernel_self`,
    `SolverSelection.rbfKernel_pos`, `SolverSelection.rbfKernel_le_one`,
    `SolverSelection.rbfKernel_eq_one_iff`, `SolverSelection.rbfKernel_lt_rbfKernel_of_dist_lt`,
    `SolverSelection.rbfKernel_isometry`,
    `SolverSelection.tendsto_rbfKernel_zero_of_tendsto_dist_atTop`,
    `SolverSelection.isCovarianceKernel_rbfKernel`, `SolverSelection.posSemidef_rbfGramMatrix`,
    `SolverSelection.rbfGaussianProcessLaw`,
    `SolverSelection.isGaussianProcess_eval_rbfGaussianProcessLaw`,
    `SolverSelection.hasGaussianLaw_restrict_rbfGaussianProcessLaw`,
    `SolverSelection.integral_eval_rbfGaussianProcessLaw`,
    `SolverSelection.covariance_eval_rbfGaussianProcessLaw`,
    `SolverSelection.variance_eval_rbfGaussianProcessLaw`, `SolverSelection.rbfGramMatrix`,
    `SolverSelection.rbfCrossVec`, `SolverSelection.gpPosteriorMean`,
    `SolverSelection.gpPosteriorVar`, `SolverSelection.posDef_nugget_rbfGramMatrix`,
    `SolverSelection.posDef_rbfGramMatrix_fin_one`, `SolverSelection.posDef_rbfGramMatrix_fin_two`,
    `SolverSelection.gpPosteriorMean_at_node`, `SolverSelection.gpPosteriorVar_at_node`,
    `SolverSelection.gpPosteriorVar_nonneg`, `SolverSelection.gpPosteriorVar_nonneg_of_posDef`,
    `SolverSelection.gpPosteriorVar_le_one`, `SolverSelection.gpPosteriorVar_fin_one`,
    `SolverSelection.gpPosteriorVar_fin_one_lt_of_dist_lt`,
    `SolverSelection.tendsto_rbfCrossVec_zero`, `SolverSelection.tendsto_gpPosteriorVar_one`.
  * : `SolverSelection.ucbAcquisition`,
    `SolverSelection.ucbAcquisition_def`, `SolverSelection.ucbAcquisition_zero_var`,
    `SolverSelection.ucbAcquisition_zero_alpha`, `SolverSelection.ucbAcquisition_mono_mean`,
    `SolverSelection.ucbAcquisition_mono_var`, `SolverSelection.ucbAcquisition_mono_alpha`,
    `SolverSelection.ucbAcquisition_strictMono_alpha`,
    `SolverSelection.ucbAcquisition_lt_iff_of_var_lt`,
    `SolverSelection.ucbAcquisition_lt_of_var_lt`, `SolverSelection.gpUCB`,
    `SolverSelection.gpUCB_def`, `SolverSelection.gpUCB_at_node_eq_obs`.
  * : `SolverSelection.epsSchedule`, `SolverSelection.epsSchedule_def`,
    `SolverSelection.epsSchedule_zero`, `SolverSelection.epsSchedule_succ`,
    `SolverSelection.epsSchedule_nonneg`, `SolverSelection.epsSchedule_le_one`,
    `SolverSelection.epsSchedule_succ_lt`, `SolverSelection.tendsto_epsSchedule_zero`,
    `SolverSelection.indicatorEnsemble`, `SolverSelection.indicatorEnsemble_def`,
    `SolverSelection.indicatorEnsemble_add_weights`,
    `SolverSelection.indicatorEnsemble_smul_weights`,
    `SolverSelection.indicatorEnsemble_eq_of_mem_iff`,
    `SolverSelection.indicatorEnsemble_eq_sum_of_mem_iInter`,
    `SolverSelection.indicatorEnsemble_eq_of_pairwiseDisjoint`, `SolverSelection.multiExploreProb`,
    `SolverSelection.multiExploreProb_def`, `SolverSelection.multiExploreProb_nonneg`,
    `SolverSelection.multiExploreProb_le_one`, `SolverSelection.prob_iUnion_eq_multiExploreProb`,
    `SolverSelection.multiExploreProb_fin_lt_succ`.
* `4.2_experiments.tex`:
  * : `SolverSelection.multiExploreProb_fin_two_half`.
  * :
    `SolverSelection.multiExploreProb_fin_nineteen_half`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Filter Matrix MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Topology

namespace SolverSelection

/-! ### Radial basis function kernel and canonical Gaussian process realization -/

section RBFKernelPseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- The radial basis function (squared-exponential) kernel
$k_l(x, y) = \exp\bigl(-d(x, y)^2 / (2 l^2)\bigr)$ on a pseudometric space $X$ with length-scale
parameter $l \in \mathbb{R}$. -/
noncomputable def rbfKernel (l : ℝ) (x y : X) : ℝ :=
  Real.exp (-dist x y ^ 2 / (2 * l ^ 2))

/-- Definitional expansion of `SolverSelection.rbfKernel`. -/
theorem rbfKernel_def (l : ℝ) (x y : X) :
    rbfKernel l x y = Real.exp (-dist x y ^ 2 / (2 * l ^ 2)) := rfl

/-- The RBF kernel is symmetric in its two arguments: $k_l(x, y) = k_l(y, x)$. -/
theorem rbfKernel_symm (l : ℝ) (x y : X) : rbfKernel l x y = rbfKernel l y x := by
  rw [rbfKernel_def, rbfKernel_def, dist_comm]

/-- The RBF kernel takes unit value on the diagonal: $k_l(x, x) = 1$. -/
@[simp, grind =]
theorem rbfKernel_self (l : ℝ) (x : X) : rbfKernel l x x = 1 := by simp [rbfKernel_def]

/-- At zero length scale $l = 0$, totalized division yields $k_0(x, y) = 1$. -/
@[simp, grind =]
theorem rbfKernel_zero_length (x y : X) : rbfKernel 0 x y = 1 := by simp [rbfKernel_def]

/-- Every RBF kernel value is strictly positive: $0 < k_l(x, y)$. -/
theorem rbfKernel_pos (l : ℝ) (x y : X) : 0 < rbfKernel l x y := Real.exp_pos _

/-- Every RBF kernel value is nonnegative: $0 \le k_l(x, y)$. -/
theorem rbfKernel_nonneg (l : ℝ) (x y : X) : 0 ≤ rbfKernel l x y := (rbfKernel_pos l x y).le

/-- Every RBF kernel value is bounded above by $1$: $k_l(x, y) \le 1$. -/
theorem rbfKernel_le_one (l : ℝ) (x y : X) : rbfKernel l x y ≤ 1 := by
  rw [rbfKernel_def, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

/-- For $l \ne 0$, $k_l(x, y) = 1$ if and only if $d(x, y) = 0$. -/
theorem rbfKernel_eq_one_iff {l : ℝ} (hl : l ≠ 0) (x y : X) :
    rbfKernel l x y = 1 ↔ dist x y = 0 := by
  have hden : 2 * l ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hl)
  rw [rbfKernel_def, Real.exp_eq_one_iff, div_eq_zero_iff, or_iff_left hden, neg_eq_zero,
    sq_eq_zero_iff]

/-- For positive length scale $l > 0$, the RBF kernel is strictly decreasing in the pairwise
distance $d(x, y)$. -/
theorem rbfKernel_lt_rbfKernel_of_dist_lt {l : ℝ} (hl : 0 < l) {x₁ y₁ x₂ y₂ : X}
    (hd : dist x₁ y₁ < dist x₂ y₂) : rbfKernel l x₂ y₂ < rbfKernel l x₁ y₁ := by
  rw [rbfKernel_def, rbfKernel_def, Real.exp_lt_exp]
  have hsq : dist x₁ y₁ ^ 2 < dist x₂ y₂ ^ 2 := pow_lt_pow_left₀ hd dist_nonneg two_ne_zero
  exact div_lt_div_of_pos_right (neg_lt_neg hsq) (by positivity)

/-- For $l > 0$ and points at strictly positive distance $d(x, y) > 0$, $k_l(x, y) < 1$. -/
theorem rbfKernel_lt_one_of_dist_pos {l : ℝ} (hl : 0 < l) {x y : X} (hd : 0 < dist x y) :
    rbfKernel l x y < 1 := by
  rw [← rbfKernel_self l x]
  exact rbfKernel_lt_rbfKernel_of_dist_lt hl (by simpa using hd)

/-- Any isometric map preserves the RBF kernel identically. -/
theorem rbfKernel_isometry {Y : Type*} [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f)
    (l : ℝ) (x y : X) : rbfKernel l (f x) (f y) = rbfKernel l x y := by
  rw [rbfKernel_def, rbfKernel_def, hf.dist_eq x y]

/-- Far-field decay of the RBF kernel: for $l > 0$, whenever $d(f(a), g(a)) \to \infty$ along a
filter $F$, $k_l(f(a), g(a)) \to 0$. -/
theorem tendsto_rbfKernel_zero_of_tendsto_dist_atTop {α : Type*} {F : Filter α} {l : ℝ}
    (hl : 0 < l) {f g : α → X} (hd : Tendsto (fun a ↦ dist (f a) (g a)) F atTop) :
    Tendsto (fun a ↦ rbfKernel l (f a) (g a)) F (𝓝 0) := by
  have hsq : Tendsto (fun a ↦ dist (f a) (g a) ^ 2) F atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hd
  have hdiv : Tendsto (fun a ↦ -dist (f a) (g a) ^ 2 / (2 * l ^ 2)) F atBot :=
    (tendsto_neg_atTop_atBot.comp hsq).atBot_div_const (by positivity)
  exact Real.tendsto_exp_atBot.comp hdiv

end RBFKernelPseudoMetric

section RBFKernelMetric

variable {X : Type*} [MetricSpace X]

/-- On a metric space, for $l \ne 0$, $k_l(x, y) = 1$ if and only if $x = y$. -/
theorem rbfKernel_eq_one_iff_eq {l : ℝ} (hl : l ≠ 0) (x y : X) :
    rbfKernel l x y = 1 ↔ x = y := by
  rw [rbfKernel_eq_one_iff hl, dist_eq_zero]

end RBFKernelMetric

/-! ### Gram matrices, positive semidefiniteness on Euclidean space, and GP realization -/

section RBFGramGeneral

variable {X n : Type*} [PseudoMetricSpace X]

/-- The $n \times n$ RBF Gram matrix $G_{i, j} = k_l(x_i, x_j)$ for training locations
`pts : n → X`. -/
noncomputable def rbfGramMatrix (l : ℝ) (pts : n → X) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ rbfKernel l (pts i) (pts j)

/-- Definitional expansion of `SolverSelection.rbfGramMatrix`. -/
theorem rbfGramMatrix_def (l : ℝ) (pts : n → X) :
    rbfGramMatrix l pts = Matrix.of fun i j ↦ rbfKernel l (pts i) (pts j) := rfl

/-- Entrywise evaluation of `SolverSelection.rbfGramMatrix`. -/
@[simp, grind =]
theorem rbfGramMatrix_apply (l : ℝ) (pts : n → X) (i j : n) :
    rbfGramMatrix l pts i j = rbfKernel l (pts i) (pts j) := rfl

/-- Every diagonal entry of `rbfGramMatrix` equals $1$. -/
@[grind =]
theorem rbfGramMatrix_diag (l : ℝ) (pts : n → X) (i : n) :
    rbfGramMatrix l pts i i = 1 :=
  rbfKernel_self l (pts i)

/-- The RBF Gram matrix is symmetric. -/
theorem isSymm_rbfGramMatrix (l : ℝ) (pts : n → X) : (rbfGramMatrix l pts).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ rbfKernel_symm l (pts j) (pts i)

/-- The RBF Gram matrix is Hermitian over $\mathbb{R}$. -/
theorem isHermitian_rbfGramMatrix (l : ℝ) (pts : n → X) : (rbfGramMatrix l pts).IsHermitian :=
  Matrix.IsHermitian.ext fun i j ↦ by simpa using rbfKernel_symm l (pts j) (pts i)

/-- Cross-covariance vector $v_i(x) = k_l(x_i, x)$ between training locations `pts : n → X` and a
query point $x \in X$. -/
noncomputable def rbfCrossVec (l : ℝ) (pts : n → X) (x : X) : n → ℝ :=
  fun i ↦ rbfKernel l (pts i) x

/-- Definitional expansion of `SolverSelection.rbfCrossVec`. -/
theorem rbfCrossVec_def (l : ℝ) (pts : n → X) (x : X) :
    rbfCrossVec l pts x = fun i ↦ rbfKernel l (pts i) x := rfl

/-- Coordinatewise evaluation of `SolverSelection.rbfCrossVec`. -/
@[simp, grind =]
theorem rbfCrossVec_apply (l : ℝ) (pts : n → X) (x : X) (i : n) :
    rbfCrossVec l pts x i = rbfKernel l (pts i) x := rfl

/-- Evaluating `rbfCrossVec` at the $i$-th training point recovers the $i$-th column of
`rbfGramMatrix`. -/
theorem rbfCrossVec_at_node (l : ℝ) (pts : n → X) (i : n) :
    rbfCrossVec l pts (pts i) = fun j ↦ rbfGramMatrix l pts j i := rfl

end RBFGramGeneral

section RBFEuclideanPSD

private lemma sum_mul_inner_pow_nonneg {ι n : Type*} [Fintype ι] [Fintype n]
    (pts : n → EuclideanSpace ℝ ι) (d : n → ℝ) (m : ℕ) :
    0 ≤ ∑ i : n, ∑ j : n, d i * d j * ⟪pts i, pts j⟫ ^ m := by
  have hpow (i j : n) : ⟪pts i, pts j⟫ ^ m =
      ∑ α : Fin m → ι, (∏ r : Fin m, pts i (α r)) * (∏ r : Fin m, pts j (α r)) := by
    have hinner : ⟪pts i, pts j⟫ = ∑ k : ι, pts i k * pts j k := by
      simp [PiLp.inner_apply, mul_comm]
    rw [hinner, Fintype.sum_pow]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.prod_mul_distrib
  have hswap : (∑ i : n, ∑ j : n, d i * d j * ⟪pts i, pts j⟫ ^ m) =
      ∑ α : Fin m → ι, (∑ i : n, d i * ∏ r : Fin m, pts i (α r)) ^ 2 := by
    simp_rw [hpow, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hswap]
  exact Finset.sum_nonneg fun α _ ↦ sq_nonneg _

private lemma sum_mul_rbfKernel_nonneg {ι n : Type*} [Fintype ι] [Fintype n]
    (l : ℝ) (pts : n → EuclideanSpace ℝ ι) (c : n → ℝ) :
    0 ≤ ∑ i : n, ∑ j : n, c i * c j * rbfKernel l (pts i) (pts j) := by
  by_cases hl : l = 0
  · subst hl
    have hconst :
        (∑ i : n, ∑ j : n, c i * c j * rbfKernel 0 (pts i) (pts j)) = (∑ i : n, c i) ^ 2 := by
      simp only [rbfKernel_zero_length, mul_one, sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    exact hconst ▸ sq_nonneg _
  · let γ : ℝ := 1 / (2 * l ^ 2)
    have hγ : 0 < γ := by positivity
    let d : n → ℝ := fun i ↦ c i * Real.exp (-γ * ‖pts i‖ ^ 2)
    have hterm (i j : n) :
        c i * c j * rbfKernel l (pts i) (pts j) =
          d i * d j * Real.exp (2 * γ * ⟪pts i, pts j⟫) := by
      have hexp : -dist (pts i) (pts j) ^ 2 / (2 * l ^ 2) =
          (-γ * ‖pts i‖ ^ 2 + -γ * ‖pts j‖ ^ 2) + 2 * γ * ⟪pts i, pts j⟫ := by
        rw [dist_eq_norm, norm_sub_sq_real]; dsimp only [γ]; ring
      rw [rbfKernel_def, hexp, Real.exp_add, Real.exp_add]; dsimp only [d]; ring
    simp_rw [hterm]
    have hHasSum_ij (i j : n) :
        HasSum (fun m : ℕ ↦ d i * d j * ((2 * γ * ⟪pts i, pts j⟫) ^ m / (m.factorial : ℝ)))
          (d i * d j * Real.exp (2 * γ * ⟪pts i, pts j⟫)) := by
      have hexp := NormedSpace.expSeries_div_hasSum_exp (2 * γ * ⟪pts i, pts j⟫)
      rw [← Real.exp_eq_exp_ℝ] at hexp
      exact hexp.mul_left (d i * d j)
    have hHasSum :
        HasSum (fun m : ℕ ↦ ∑ i : n, ∑ j : n,
            d i * d j * ((2 * γ * ⟪pts i, pts j⟫) ^ m / (m.factorial : ℝ)))
          (∑ i : n, ∑ j : n, d i * d j * Real.exp (2 * γ * ⟪pts i, pts j⟫)) :=
      hasSum_sum fun i _ ↦ hasSum_sum fun j _ ↦ hHasSum_ij i j
    refine hHasSum.nonneg fun m ↦ ?_
    have hm_eq :
        (∑ i : n, ∑ j : n, d i * d j * ((2 * γ * ⟪pts i, pts j⟫) ^ m / (m.factorial : ℝ))) =
          ((2 * γ) ^ m / (m.factorial : ℝ)) *
            ∑ i : n, ∑ j : n, d i * d j * ⟪pts i, pts j⟫ ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow]; ring
    rw [hm_eq]
    exact mul_nonneg (by positivity) (sum_mul_inner_pow_nonneg pts d m)

/-- For any index type $n$, finite-dimensional Euclidean space `EuclideanSpace ℝ ι`, and length
scale $l \in \mathbb{R}$, the RBF Gram matrix `rbfGramMatrix l pts` is positive semidefinite. -/
theorem posSemidef_rbfGramMatrix {ι n : Type*} [Fintype ι]
    (l : ℝ) (pts : n → EuclideanSpace ℝ ι) : (rbfGramMatrix l pts).PosSemidef := by
  refine ⟨isHermitian_rbfGramMatrix l pts, fun x ↦ ?_⟩
  have hsum :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * rbfGramMatrix l pts i j * xj) =
        ∑ i : x.support, ∑ j : x.support, x i.1 * x j.1 * rbfKernel l (pts i.1) (pts j.1) := by
    simp only [Finsupp.sum, star_trivial, rbfGramMatrix_apply]
    rw [← Finset.sum_coe_sort x.support]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_coe_sort x.support]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  exact sum_mul_rbfKernel_nonneg l (fun i : x.support ↦ pts i.1) (fun i : x.support ↦ x i.1)

/-- **Positive Semidefiniteness of the RBF Kernel**: on any finite-dimensional Euclidean space
`EuclideanSpace ℝ ι`, `rbfKernel l` is a positive-semidefinite covariance kernel for every
$l \in \mathbb{R}$. -/
theorem isCovarianceKernel_rbfKernel {ι : Type*} [Fintype ι] (l : ℝ) :
    ProbabilityTheory.IsCovarianceKernel
      (rbfKernel l : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ) :=
  ProbabilityTheory.isCovarianceKernel_iff.mpr fun _ ↦ posSemidef_rbfGramMatrix l Subtype.val

/-- **Canonical Zero-Mean RBF Gaussian Process Law** on the path space
`EuclideanSpace ℝ ι → ℝ`, constructed via Kolmogorov projective extension from the positive
semidefinite covariance kernel `rbfKernel l`. -/
noncomputable def rbfGaussianProcessLaw (ι : Type*) [Fintype ι] (l : ℝ) :
    Measure (EuclideanSpace ℝ ι → ℝ) :=
  ProbabilityTheory.gaussianProcessLaw (fun _ ↦ 0) (rbfKernel l) (isCovarianceKernel_rbfKernel l)

/-- Definitional expansion of `SolverSelection.rbfGaussianProcessLaw`. -/
theorem rbfGaussianProcessLaw_def (ι : Type*) [Fintype ι] (l : ℝ) :
    rbfGaussianProcessLaw ι l =
      ProbabilityTheory.gaussianProcessLaw (fun _ ↦ 0) (rbfKernel l)
        (isCovarianceKernel_rbfKernel l) := rfl

/-- `rbfGaussianProcessLaw ι l` is a probability measure on `EuclideanSpace ℝ ι → ℝ`. -/
instance instIsProbabilityMeasureRbfGaussianProcessLaw (ι : Type*) [Fintype ι] (l : ℝ) :
    IsProbabilityMeasure (rbfGaussianProcessLaw ι l) := by
  rw [rbfGaussianProcessLaw_def]; infer_instance

/-- Coordinate evaluation `(x, ω) ↦ ω x` under `rbfGaussianProcessLaw ι l` is a Gaussian stochastic
process. -/
theorem isGaussianProcess_eval_rbfGaussianProcessLaw (ι : Type*) [Fintype ι] (l : ℝ) :
    ProbabilityTheory.IsGaussianProcess
      (fun (x : EuclideanSpace ℝ ι) (ω : EuclideanSpace ℝ ι → ℝ) ↦ ω x)
      (rbfGaussianProcessLaw ι l) := by
  rw [rbfGaussianProcessLaw_def]
  exact ProbabilityTheory.isGaussianProcess_eval_gaussianProcessLaw _ _ _

/-- For any finite set of query points $I \subset \mathbb{R}^\iota$, the joint evaluation vector
`I.restrict` follows a multivariate Gaussian distribution under `rbfGaussianProcessLaw ι l`. -/
theorem hasGaussianLaw_restrict_rbfGaussianProcessLaw {ι : Type*} [Fintype ι] (l : ℝ)
    (I : Finset (EuclideanSpace ℝ ι)) :
    ProbabilityTheory.HasGaussianLaw I.restrict (rbfGaussianProcessLaw ι l) :=
  (isGaussianProcess_eval_rbfGaussianProcessLaw ι l).hasGaussianLaw I

/-- Every point evaluation has prior mean $0$ under `rbfGaussianProcessLaw ι l`. -/
@[simp]
theorem integral_eval_rbfGaussianProcessLaw {ι : Type*} [Fintype ι] (l : ℝ)
    (x : EuclideanSpace ℝ ι) : ∫ ω, ω x ∂rbfGaussianProcessLaw ι l = 0 := by
  rw [rbfGaussianProcessLaw_def]
  exact ProbabilityTheory.integral_eval_gaussianProcessLaw _ _ _ x

/-- The prior covariance between evaluations at $x$ and $y$ under `rbfGaussianProcessLaw ι l` equals
`rbfKernel l x y`. -/
@[simp]
theorem covariance_eval_rbfGaussianProcessLaw {ι : Type*} [Fintype ι] (l : ℝ)
    (x y : EuclideanSpace ℝ ι) :
    cov[fun ω ↦ ω x, fun ω ↦ ω y; rbfGaussianProcessLaw ι l] = rbfKernel l x y := by
  rw [rbfGaussianProcessLaw_def]
  exact ProbabilityTheory.covariance_eval_gaussianProcessLaw _ _ _ x y

/-- Every point evaluation has unit prior variance $\mathrm{Var}[R(x)] = 1$ under
`rbfGaussianProcessLaw ι l`. -/
@[simp]
theorem variance_eval_rbfGaussianProcessLaw {ι : Type*} [Fintype ι] (l : ℝ)
    (x : EuclideanSpace ℝ ι) : Var[fun ω ↦ ω x; rbfGaussianProcessLaw ι l] = 1 := by
  rw [rbfGaussianProcessLaw_def, ProbabilityTheory.variance_eval_gaussianProcessLaw,
    rbfKernel_self]

end RBFEuclideanPSD

/-! ### Gaussian process posterior mean and variance via simple kriging -/

section GPPosteriorPseudoMetric

variable {X n : Type*} [PseudoMetricSpace X] [Fintype n] [DecidableEq n]

/-- Zero-prior-mean Gaussian process posterior mean
$\mathbb{E}_D[R(x)] = r^\top (G + \tau I_n)^{-1} v(x)$ with RBF length scale $l$, nugget
regularization $\tau$, training locations `pts : n → X`, and observed rewards `r : n → ℝ`. -/
noncomputable def gpPosteriorMean (l τ : ℝ) (pts : n → X) (r : n → ℝ) (x : X) : ℝ :=
  ProbabilityTheory.simpleKrigingMean
    (ProbabilityTheory.nuggetMatrix (rbfGramMatrix l pts) τ) (rbfCrossVec l pts x) r 0

/-- Definitional expansion of `SolverSelection.gpPosteriorMean`. -/
theorem gpPosteriorMean_def (l τ : ℝ) (pts : n → X) (r : n → ℝ) (x : X) :
    gpPosteriorMean l τ pts r x =
      ProbabilityTheory.simpleKrigingMean
        (ProbabilityTheory.nuggetMatrix (rbfGramMatrix l pts) τ) (rbfCrossVec l pts x) r 0 := rfl

/-- The GP posterior mean vanishes when all observed rewards are zero. -/
@[simp, grind =]
theorem gpPosteriorMean_zero_obs (l τ : ℝ) (pts : n → X) (x : X) :
    gpPosteriorMean l τ pts 0 x = 0 := by
  rw [gpPosteriorMean_def]
  simpa using ProbabilityTheory.simpleKrigingMean_const_obs
    (ProbabilityTheory.nuggetMatrix (rbfGramMatrix l pts) τ) (rbfCrossVec l pts x) 0

/-- Unit-prior-variance Gaussian process posterior variance
$\sigma_D^2[R(x)] = 1 - v(x)^\top (G + \tau I_n)^{-1} v(x)$ with RBF length scale $l$, nugget
regularization $\tau$, and training locations `pts : n → X`. -/
noncomputable def gpPosteriorVar (l τ : ℝ) (pts : n → X) (x : X) : ℝ :=
  ProbabilityTheory.simpleKrigingVar
    (ProbabilityTheory.nuggetMatrix (rbfGramMatrix l pts) τ) (rbfCrossVec l pts x) 1

/-- Definitional expansion of `SolverSelection.gpPosteriorVar`. -/
theorem gpPosteriorVar_def (l τ : ℝ) (pts : n → X) (x : X) :
    gpPosteriorVar l τ pts x =
      ProbabilityTheory.simpleKrigingVar
        (ProbabilityTheory.nuggetMatrix (rbfGramMatrix l pts) τ) (rbfCrossVec l pts x) 1 := rfl

/-- With an empty training set, the GP posterior variance equals the unit prior variance $1$. -/
@[simp]
theorem gpPosteriorVar_empty [IsEmpty n] (l τ : ℝ) (pts : n → X) (x : X) :
    gpPosteriorVar l τ pts x = 1 := by
  have hv : rbfCrossVec l pts x = 0 := Subsingleton.elim _ _
  rw [gpPosteriorVar_def, hv, ProbabilityTheory.simpleKrigingVar_zero_cov]

end GPPosteriorPseudoMetric

section RBFGramPosDef

variable {X n : Type*} [PseudoMetricSpace X]

/-- Any single-node RBF Gram matrix (`Fin 1`) equals the identity matrix and is positive definite.
-/
theorem posDef_rbfGramMatrix_fin_one (l : ℝ) (pts : Fin 1 → X) :
    (rbfGramMatrix l pts).PosDef := by
  have heq : rbfGramMatrix l pts = 1 := by
    ext i j; fin_cases i; fin_cases j; simp
  exact heq ▸ Matrix.PosDef.one

/-- Any two-node RBF Gram matrix (`Fin 2`) with positive length scale $l > 0$ and separated nodes
$d(x_0, x_1) > 0$ is positive definite. -/
theorem posDef_rbfGramMatrix_fin_two {l : ℝ} (hl : 0 < l) {pts : Fin 2 → X}
    (hd : 0 < dist (pts 0) (pts 1)) : (rbfGramMatrix l pts).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_rbfGramMatrix l pts, fun v hv ↦ ?_⟩
  let c : ℝ := rbfKernel l (pts 0) (pts 1)
  have hc_pos : 0 < c := rbfKernel_pos l (pts 0) (pts 1)
  have hc_lt : c < 1 := rbfKernel_lt_one_of_dist_pos hl hd
  have hc_sq : c ^ 2 < 1 := by nlinarith
  have hsymm : rbfKernel l (pts 1) (pts 0) = c := rbfKernel_symm l (pts 1) (pts 0)
  have hquad : star v ⬝ᵥ (rbfGramMatrix l pts *ᵥ v) =
      (v 0 + c * v 1) ^ 2 + (1 - c ^ 2) * v 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, rbfGramMatrix_apply,
      rbfKernel_self, Pi.star_apply, star_trivial, hsymm]
    dsimp only [c]; ring
  rw [hquad]
  by_cases hv1 : v 1 = 0
  · have hv0 : v 0 ≠ 0 := fun hv0 ↦ hv (by ext i; fin_cases i <;> assumption)
    rw [hv1]
    simpa using sq_pos_of_ne_zero hv0
  · nlinarith [sq_pos_of_ne_zero hv1, sq_nonneg (v 0 + c * v 1)]

/-- If `rbfGramMatrix l pts` is positive definite and $\tau \ge 0$, then its nugget-regularized
matrix is positive definite. -/
theorem posDef_nugget_rbfGramMatrix_of_posDef [DecidableEq n] {l τ : ℝ} {pts : n → X}
    (hG : (rbfGramMatrix l pts).PosDef) (hτ : 0 ≤ τ) :
    (ProbabilityTheory.nuggetMatrix (rbfGramMatrix l pts) τ).PosDef :=
  ProbabilityTheory.posDef_nuggetMatrix_of_posDef hG hτ

end RBFGramPosDef

section GPPosteriorInterpolation

variable {X n : Type*} [PseudoMetricSpace X] [Fintype n] [DecidableEq n]

/-- **Noiseless GP Mean Interpolation**: at zero nugget $\tau = 0$, whenever `rbfGramMatrix l pts`
is positive definite, the GP posterior mean reproduces the exact observed reward $r_i$ at every
training node $x_i$. -/
theorem gpPosteriorMean_at_node {l : ℝ} {pts : n → X}
    (hG : (rbfGramMatrix l pts).PosDef) (r : n → ℝ) (i : n) :
    gpPosteriorMean l 0 pts r (pts i) = r i := by
  rw [gpPosteriorMean_def, ProbabilityTheory.nuggetMatrix_zero, rbfCrossVec_at_node]
  exact ProbabilityTheory.simpleKrigingMean_col_eq hG.det_pos.ne' r 0 i

/-- **Noiseless GP Posterior Variance Vanishing**: at zero nugget $\tau = 0$, whenever
`rbfGramMatrix l pts` is positive definite, the GP posterior variance vanishes at every training
node $x_i$. -/
theorem gpPosteriorVar_at_node {l : ℝ} {pts : n → X}
    (hG : (rbfGramMatrix l pts).PosDef) (i : n) :
    gpPosteriorVar l 0 pts (pts i) = 0 := by
  rw [gpPosteriorVar_def, ProbabilityTheory.nuggetMatrix_zero, rbfCrossVec_at_node]
  exact ProbabilityTheory.simpleKrigingVar_col_eq_zero hG.det_pos.ne' (rbfGramMatrix_diag l pts i) 1

/-- Explicit closed-form posterior variance for a single training point $x_0$ (`Fin 1`) when
$1 + \tau \ne 0$:
$\sigma_D^2[R(x)] = 1 - (1 + \tau)^{-1} \exp(-d(x, x_0)^2 / l^2)$. -/
theorem gpPosteriorVar_fin_one (l : ℝ) {τ : ℝ} (hτ : 1 + τ ≠ 0) (x₀ x : X) :
    gpPosteriorVar l τ (fun _ : Fin 1 ↦ x₀) x =
      1 - (1 + τ)⁻¹ * Real.exp (-dist x x₀ ^ 2 / l ^ 2) := by
  let Ψ : Matrix (Fin 1) (Fin 1) ℝ :=
    ProbabilityTheory.nuggetMatrix (rbfGramMatrix l (fun _ : Fin 1 ↦ x₀)) τ
  have hΨ00 : Ψ 0 0 = 1 + τ := by simp [Ψ, ProbabilityTheory.nuggetMatrix_apply]
  have hunit : IsUnit Ψ.det := by rw [Matrix.det_fin_one, hΨ00]; exact hτ.isUnit
  have hinv00 : Ψ⁻¹ 0 0 = (1 + τ)⁻¹ := by
    have hmul := congrArg (fun M ↦ M 0 0) (Matrix.mul_nonsing_inv Ψ hunit)
    simp only [Matrix.mul_apply, Fin.sum_univ_one, hΨ00, Matrix.one_apply_eq] at hmul
    exact eq_inv_of_mul_eq_one_right hmul
  rw [gpPosteriorVar_def, ProbabilityTheory.simpleKrigingVar_def]
  change 1 * (1 - rbfCrossVec l (fun _ : Fin 1 ↦ x₀) x ⬝ᵥ
    (Ψ⁻¹ *ᵥ rbfCrossVec l (fun _ : Fin 1 ↦ x₀) x)) = _
  simp only [one_mul, dotProduct, Matrix.mulVec, Fin.sum_univ_one, hinv00, rbfCrossVec_apply,
    rbfKernel_def, dist_comm x₀ x]
  have hmul :
      Real.exp (-dist x x₀ ^ 2 / (2 * l ^ 2)) * Real.exp (-dist x x₀ ^ 2 / (2 * l ^ 2)) =
        Real.exp (-dist x x₀ ^ 2 / l ^ 2) := by
    rw [← Real.exp_add, ← add_div, ← two_mul, mul_div_mul_left _ _ two_ne_zero]
  rw [show Real.exp (-dist x x₀ ^ 2 / (2 * l ^ 2)) *
      ((1 + τ)⁻¹ * Real.exp (-dist x x₀ ^ 2 / (2 * l ^ 2))) =
      (1 + τ)⁻¹ * (Real.exp (-dist x x₀ ^ 2 / (2 * l ^ 2)) *
        Real.exp (-dist x x₀ ^ 2 / (2 * l ^ 2))) by ring, hmul]

/-- For a single training point $x_0$ with length scale $l > 0$ and nugget $\tau > -1$
($1 + \tau > 0$), the GP posterior variance strictly increases as $x$ moves farther from $x_0$. -/
theorem gpPosteriorVar_fin_one_lt_of_dist_lt {l τ : ℝ} (hl : 0 < l) (hτ : -1 < τ)
    (x₀ : X) {x₁ x₂ : X} (hd : dist x₁ x₀ < dist x₂ x₀) :
    gpPosteriorVar l τ (fun _ : Fin 1 ↦ x₀) x₁ <
      gpPosteriorVar l τ (fun _ : Fin 1 ↦ x₀) x₂ := by
  have h1τ : 0 < 1 + τ := by linarith
  rw [gpPosteriorVar_fin_one l h1τ.ne' x₀ x₁, gpPosteriorVar_fin_one l h1τ.ne' x₀ x₂]
  have hsq : dist x₁ x₀ ^ 2 < dist x₂ x₀ ^ 2 := pow_lt_pow_left₀ hd dist_nonneg two_ne_zero
  have hexp : Real.exp (-dist x₂ x₀ ^ 2 / l ^ 2) < Real.exp (-dist x₁ x₀ ^ 2 / l ^ 2) :=
    Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg hsq) (by positivity))
  linarith [mul_lt_mul_of_pos_left hexp (inv_pos.mpr h1τ)]

end GPPosteriorInterpolation

section GPPosteriorEuclidean

variable {ι n : Type*} [Fintype ι] [DecidableEq n]

/-- On `EuclideanSpace ℝ ι`, for any strictly positive nugget $\tau > 0$, the nugget-regularized
RBF Gram matrix is strictly positive definite regardless of point coincidences. -/
theorem posDef_nugget_rbfGramMatrix (l : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (pts : n → EuclideanSpace ℝ ι) :
    (ProbabilityTheory.nuggetMatrix (rbfGramMatrix l pts) τ).PosDef :=
  ProbabilityTheory.posDef_nuggetMatrix_of_posSemidef (posSemidef_rbfGramMatrix l pts) hτ

private lemma posSemidef_augmented_nugget_rbfGramMatrix (l : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (pts : n → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    (Matrix.fromBlocks
      (ProbabilityTheory.nuggetMatrix (rbfGramMatrix l pts) τ)
      (Matrix.of fun i (_ : Fin 1) ↦ rbfCrossVec l pts x i)
      (Matrix.of fun (_ : Fin 1) j ↦ rbfCrossVec l pts x j)
      (Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℝ))).PosSemidef := by
  let augPts : n ⊕ Fin 1 → EuclideanSpace ℝ ι := Sum.elim pts (fun _ ↦ x)
  let d : n ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ τ) (fun _ ↦ 0)
  have hd : 0 ≤ d := fun k ↦ by cases k with | inl _ => exact hτ | inr _ => exact le_rfl
  have hsum :
      Matrix.fromBlocks
        (ProbabilityTheory.nuggetMatrix (rbfGramMatrix l pts) τ)
        (Matrix.of fun i (_ : Fin 1) ↦ rbfCrossVec l pts x i)
        (Matrix.of fun (_ : Fin 1) j ↦ rbfCrossVec l pts x j)
        (Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℝ)) =
      rbfGramMatrix l augPts + Matrix.diagonal d := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp [augPts, d, ProbabilityTheory.nuggetMatrix_apply, Matrix.diagonal_apply,
          Matrix.one_apply]
      | inr j => simp [augPts, d]
    | inr i =>
      cases j with
      | inl j => simp [augPts, d, rbfKernel_symm]
      | inr j => fin_cases i; fin_cases j; simp [augPts, d]
  rw [hsum]
  exact (posSemidef_rbfGramMatrix l augPts).add (Matrix.PosSemidef.diagonal hd)

/-- On `EuclideanSpace ℝ ι`, whenever `rbfGramMatrix l pts` is positive definite and $\tau \ge 0$,
the GP posterior variance is nonnegative everywhere: $0 \le \sigma_D^2[R(x)]$. -/
theorem gpPosteriorVar_nonneg_of_posDef [Fintype n] {l τ : ℝ} {pts : n → EuclideanSpace ℝ ι}
    (hG : (rbfGramMatrix l pts).PosDef) (hτ : 0 ≤ τ) (x : EuclideanSpace ℝ ι) :
    0 ≤ gpPosteriorVar l τ pts x := by
  have hΨ := posDef_nugget_rbfGramMatrix_of_posDef hG hτ
  have hschur := ProbabilityTheory.schurComplement_nonneg_of_fromBlocks_posSemidef hΨ
    (posSemidef_augmented_nugget_rbfGramMatrix l hτ pts x)
  simpa [gpPosteriorVar_def, ProbabilityTheory.simpleKrigingVar_def] using hschur

/-- On `EuclideanSpace ℝ ι`, for any strictly positive nugget $\tau > 0$, the GP posterior variance
is nonnegative everywhere without any node-separation assumption. -/
theorem gpPosteriorVar_nonneg [Fintype n] (l : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (pts : n → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    0 ≤ gpPosteriorVar l τ pts x := by
  have hΨ := posDef_nugget_rbfGramMatrix l hτ pts
  have hschur := ProbabilityTheory.schurComplement_nonneg_of_fromBlocks_posSemidef hΨ
    (posSemidef_augmented_nugget_rbfGramMatrix l hτ.le pts x)
  simpa [gpPosteriorVar_def, ProbabilityTheory.simpleKrigingVar_def] using hschur

/-- On `EuclideanSpace ℝ ι`, for any $\tau \ge 0$, the GP posterior variance never exceeds the unit
prior variance: $\sigma_D^2[R(x)] \le 1$. -/
theorem gpPosteriorVar_le_one [Fintype n] (l : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (pts : n → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    gpPosteriorVar l τ pts x ≤ 1 := by
  let Ψ := ProbabilityTheory.nuggetMatrix (rbfGramMatrix l pts) τ
  have hΨ_psd : Ψ.PosSemidef := by
    rw [show Ψ = rbfGramMatrix l pts + τ • (1 : Matrix n n ℝ) from
      ProbabilityTheory.nuggetMatrix_def _ _]
    exact (posSemidef_rbfGramMatrix l pts).add (Matrix.PosSemidef.one.smul hτ)
  have hquad : 0 ≤ rbfCrossVec l pts x ⬝ᵥ (Ψ⁻¹ *ᵥ rbfCrossVec l pts x) := by
    simpa using hΨ_psd.inv.dotProduct_mulVec_nonneg (rbfCrossVec l pts x)
  rw [gpPosteriorVar_def, ProbabilityTheory.simpleKrigingVar_def, one_mul]
  linarith

end GPPosteriorEuclidean

section GPPosteriorFarField

variable {X n : Type*} [NormedAddCommGroup X]

/-- On any normed group $X$, for $l > 0$, as $\|x\| \to \infty$ along a filter `l_filt`, the
cross-covariance vector `rbfCrossVec l pts x` converges to $0$. -/
theorem tendsto_rbfCrossVec_zero {l : ℝ} (hl : 0 < l) (pts : n → X) {l_filt : Filter X}
    (hx : Tendsto (fun x : X ↦ ‖x‖) l_filt atTop) :
    Tendsto (fun x : X ↦ rbfCrossVec l pts x) l_filt (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro i
  have hdist : Tendsto (fun x : X ↦ dist (pts i) x) l_filt atTop := by
    refine tendsto_atTop_mono (fun x ↦ ?_) (hx.atTop_add (tendsto_const_nhds (x := -‖pts i‖)))
    have hle := norm_sub_norm_le x (pts i)
    rw [dist_comm, dist_eq_norm]; linarith
  simpa [rbfCrossVec_apply] using tendsto_rbfKernel_zero_of_tendsto_dist_atTop hl hdist

/-- **Multi-Point Far-Field Posterior Variance Convergence**: on any normed group $X$ (including
`EuclideanSpace ℝ ι`), for $l > 0$ and any finite training set `pts : n → X`, as $\|x\| \to \infty$
along `l_filt`, the GP posterior variance $\sigma_D^2[R(x)]$ converges to its global prior maximum
$1$. -/
theorem tendsto_gpPosteriorVar_one [Fintype n] [DecidableEq n] {l : ℝ} (hl : 0 < l) (τ : ℝ)
    (pts : n → X) {l_filt : Filter X} (hx : Tendsto (fun x : X ↦ ‖x‖) l_filt atTop) :
    Tendsto (fun x : X ↦ gpPosteriorVar l τ pts x) l_filt (𝓝 1) := by
  let Ψ : Matrix n n ℝ := ProbabilityTheory.nuggetMatrix (rbfGramMatrix l pts) τ
  let quad : (n → ℝ) → ℝ := fun v ↦ 1 - ∑ i : n, v i * ∑ j : n, Ψ⁻¹ i j * v j
  have hcont : Continuous quad := by fun_prop
  have hquad0 : quad 0 = 1 := by simp [quad]
  have heq : (fun x : X ↦ gpPosteriorVar l τ pts x) = quad ∘ (fun x ↦ rbfCrossVec l pts x) := by
    ext x
    simp [gpPosteriorVar_def, ProbabilityTheory.simpleKrigingVar_def, quad, Ψ, dotProduct,
      Matrix.mulVec]
  rw [heq, ← hquad0]
  exact (hcont.tendsto 0).comp (tendsto_rbfCrossVec_zero hl pts hx)

end GPPosteriorFarField

/-! ### Upper Confidence Bound (UCB) acquisition function -/

section UCBAcquisition

/-- Upper Confidence Bound acquisition score $\mathrm{UCB}(\mu, \sigma^2, \alpha) = \mu + \alpha
\sigma^2$ combining predicted reward $\mu$, predictive variance $\sigma^2$, and exploration weight
$\alpha$. -/
def ucbAcquisition (mean var α : ℝ) : ℝ := mean + α * var

/-- Definitional expansion of `SolverSelection.ucbAcquisition`. -/
theorem ucbAcquisition_def (mean var α : ℝ) : ucbAcquisition mean var α = mean + α * var := rfl

/-- At zero predictive uncertainty $\sigma^2 = 0$, the UCB acquisition function reduces to pure
exploitation of the predicted mean. -/
@[simp, grind =]
theorem ucbAcquisition_zero_var (mean α : ℝ) : ucbAcquisition mean 0 α = mean := by
  simp [ucbAcquisition_def]

/-- At zero exploration weight $\alpha = 0$, the UCB acquisition function reduces to the predicted
mean. -/
@[simp, grind =]
theorem ucbAcquisition_zero_alpha (mean var : ℝ) : ucbAcquisition mean var 0 = mean := by
  simp [ucbAcquisition_def]

/-- The UCB acquisition function is monotone in the predicted mean. -/
theorem ucbAcquisition_mono_mean {mean₁ mean₂ : ℝ} (hmean : mean₁ ≤ mean₂) (var α : ℝ) :
    ucbAcquisition mean₁ var α ≤ ucbAcquisition mean₂ var α := by
  rw [ucbAcquisition_def, ucbAcquisition_def]; linarith

/-- The UCB acquisition function is strictly monotone in the predicted mean. -/
theorem ucbAcquisition_strictMono_mean {mean₁ mean₂ : ℝ} (hmean : mean₁ < mean₂) (var α : ℝ) :
    ucbAcquisition mean₁ var α < ucbAcquisition mean₂ var α := by
  rw [ucbAcquisition_def, ucbAcquisition_def]; linarith

/-- For $\alpha \ge 0$, the UCB acquisition function is monotone in the predictive variance. -/
theorem ucbAcquisition_mono_var (mean : ℝ) {var₁ var₂ α : ℝ} (hα : 0 ≤ α) (hvar : var₁ ≤ var₂) :
    ucbAcquisition mean var₁ α ≤ ucbAcquisition mean var₂ α := by
  rw [ucbAcquisition_def, ucbAcquisition_def]; nlinarith

/-- For $\alpha > 0$, the UCB acquisition function is strictly monotone in the predictive
variance. -/
theorem ucbAcquisition_strictMono_var (mean : ℝ) {var₁ var₂ α : ℝ} (hα : 0 < α)
    (hvar : var₁ < var₂) : ucbAcquisition mean var₁ α < ucbAcquisition mean var₂ α := by
  rw [ucbAcquisition_def, ucbAcquisition_def]; nlinarith

/-- For nonnegative variance $\sigma^2 \ge 0$, increasing $\alpha$ increases the UCB score. -/
theorem ucbAcquisition_mono_alpha (mean : ℝ) {var α₁ α₂ : ℝ} (hvar : 0 ≤ var) (hα : α₁ ≤ α₂) :
    ucbAcquisition mean var α₁ ≤ ucbAcquisition mean var α₂ := by
  rw [ucbAcquisition_def, ucbAcquisition_def]; nlinarith

/-- For strictly positive variance $\sigma^2 > 0$, the UCB score is strictly increasing in
$\alpha$. -/
theorem ucbAcquisition_strictMono_alpha (mean : ℝ) {var α₁ α₂ : ℝ} (hvar : 0 < var)
    (hα : α₁ < α₂) : ucbAcquisition mean var α₁ < ucbAcquisition mean var α₂ := by
  rw [ucbAcquisition_def, ucbAcquisition_def]; nlinarith

/-- **Exploration Dominance Threshold**: when candidate $2$ has strictly higher uncertainty
($\sigma_1^2 < \sigma_2^2$), candidate $2$ achieves a strictly higher UCB score than candidate $1$
if and only if the exploration weight satisfies
$(\mu_1 - \mu_2) / (\sigma_2^2 - \sigma_1^2) < \alpha$. -/
theorem ucbAcquisition_lt_iff_of_var_lt {mean₁ mean₂ var₁ var₂ α : ℝ} (hvar : var₁ < var₂) :
    ucbAcquisition mean₁ var₁ α < ucbAcquisition mean₂ var₂ α ↔
      (mean₁ - mean₂) / (var₂ - var₁) < α := by
  rw [ucbAcquisition_def, ucbAcquisition_def, div_lt_iff₀ (sub_pos.mpr hvar)]
  constructor <;> intro h <;> linarith

/-- Sufficient condition for UCB exploration dominance when $\sigma_1^2 < \sigma_2^2$ and
$(\mu_1 - \mu_2) / (\sigma_2^2 - \sigma_1^2) < \alpha$. -/
theorem ucbAcquisition_lt_of_var_lt {mean₁ mean₂ var₁ var₂ α : ℝ} (hvar : var₁ < var₂)
    (hα : (mean₁ - mean₂) / (var₂ - var₁) < α) :
    ucbAcquisition mean₁ var₁ α < ucbAcquisition mean₂ var₂ α :=
  (ucbAcquisition_lt_iff_of_var_lt hvar).mpr hα

/-- Pointwise Gaussian process UCB acquisition function
$\mathrm{UCB}_D(x) = \mathbb{E}_D[R(x)] + \alpha \cdot \sigma_D^2[R(x)]$. -/
noncomputable def gpUCB {X n : Type*} [PseudoMetricSpace X] [Fintype n] [DecidableEq n]
    (l τ α : ℝ) (pts : n → X) (r : n → ℝ) (x : X) : ℝ :=
  ucbAcquisition (gpPosteriorMean l τ pts r x) (gpPosteriorVar l τ pts x) α

/-- Definitional expansion of `SolverSelection.gpUCB`. -/
theorem gpUCB_def {X n : Type*} [PseudoMetricSpace X] [Fintype n] [DecidableEq n]
    (l τ α : ℝ) (pts : n → X) (r : n → ℝ) (x : X) :
    gpUCB l τ α pts r x =
      ucbAcquisition (gpPosteriorMean l τ pts r x) (gpPosteriorVar l τ pts x) α := rfl

/-- At zero exploration weight $\alpha = 0$, `gpUCB` reduces to `gpPosteriorMean`. -/
@[simp, grind =]
theorem gpUCB_zero_alpha {X n : Type*} [PseudoMetricSpace X] [Fintype n] [DecidableEq n]
    (l τ : ℝ) (pts : n → X) (r : n → ℝ) (x : X) :
    gpUCB l τ 0 pts r x = gpPosteriorMean l τ pts r x := by
  simp [gpUCB_def]

/-- At any noiseless training node $x_i$ ($\tau = 0$) of a positive definite RBF Gram matrix, the GP
UCB score equals the exact observed reward $r_i$ independently of the exploration weight $\alpha$.
-/
theorem gpUCB_at_node_eq_obs {X n : Type*} [PseudoMetricSpace X] [Fintype n] [DecidableEq n]
    {l : ℝ} (α : ℝ) {pts : n → X} (hG : (rbfGramMatrix l pts).PosDef) (r : n → ℝ) (i : n) :
    gpUCB l 0 α pts r (pts i) = r i := by
  rw [gpUCB_def, gpPosteriorMean_at_node hG r i, gpPosteriorVar_at_node hG i,
    ucbAcquisition_zero_var]

end UCBAcquisition

/-! ### Heuristic $\varepsilon$-greedy decay, piecewise-constant ensembles, and multi-instance
exploration -/

section EpsGreedySchedule

/-- Multiplicative exploration decay schedule $\varepsilon_t = \varepsilon_0 \gamma^t$ after $t$
exploratory steps (`steps : ℕ`). -/
def epsSchedule (ε₀ γ : ℝ) (steps : ℕ) : ℝ := ε₀ * γ ^ steps

/-- Definitional expansion of `SolverSelection.epsSchedule`. -/
theorem epsSchedule_def (ε₀ γ : ℝ) (steps : ℕ) : epsSchedule ε₀ γ steps = ε₀ * γ ^ steps := rfl

/-- At step $0$, `epsSchedule` equals the initial exploration probability $\varepsilon_0$. -/
@[simp, grind =]
theorem epsSchedule_zero (ε₀ γ : ℝ) : epsSchedule ε₀ γ 0 = ε₀ := by simp [epsSchedule_def]

/-- One-step multiplicative update $\varepsilon_{t + 1} = \varepsilon_t \cdot \gamma$. -/
@[simp, grind =]
theorem epsSchedule_succ (ε₀ γ : ℝ) (steps : ℕ) :
    epsSchedule ε₀ γ (steps + 1) = epsSchedule ε₀ γ steps * γ := by
  rw [epsSchedule_def, epsSchedule_def, pow_succ, mul_assoc]

/-- Zero initial exploration remains zero at all steps. -/
@[simp, grind =]
theorem epsSchedule_zero_init (γ : ℝ) (steps : ℕ) : epsSchedule 0 γ steps = 0 := by
  simp [epsSchedule_def]

/-- Unit decay factor $\gamma = 1$ leaves the exploration rate constant at $\varepsilon_0$. -/
@[simp, grind =]
theorem epsSchedule_one_decay (ε₀ : ℝ) (steps : ℕ) : epsSchedule ε₀ 1 steps = ε₀ := by
  simp [epsSchedule_def]

/-- For $\varepsilon_0 \ge 0$ and $\gamma \ge 0$, `epsSchedule ε₀ γ steps` is nonnegative. -/
theorem epsSchedule_nonneg {ε₀ γ : ℝ} (hε : 0 ≤ ε₀) (hγ : 0 ≤ γ) (steps : ℕ) :
    0 ≤ epsSchedule ε₀ γ steps := by rw [epsSchedule_def]; positivity

/-- For $\varepsilon_0 \in [0, 1]$ and $\gamma \in [0, 1]$, `epsSchedule ε₀ γ steps` never exceeds
$1$. -/
theorem epsSchedule_le_one {ε₀ γ : ℝ} (hε₀ : 0 ≤ ε₀) (hε₁ : ε₀ ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (steps : ℕ) :
    epsSchedule ε₀ γ steps ≤ 1 := by
  rw [epsSchedule_def]
  exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hγ₀ hγ₁) hε₀).trans (by linarith)

/-- Monotone step decay: for $\varepsilon_0 \ge 0$ and $\gamma \in [0, 1]$,
$\varepsilon_{t + 1} \le \varepsilon_t$. -/
theorem epsSchedule_succ_le {ε₀ γ : ℝ} (hε : 0 ≤ ε₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (steps : ℕ) :
    epsSchedule ε₀ γ (steps + 1) ≤ epsSchedule ε₀ γ steps := by
  rw [epsSchedule_succ]
  exact mul_le_of_le_one_right (epsSchedule_nonneg hε hγ₀ steps) hγ₁

/-- Strict step decay: for $\varepsilon_0 > 0$ and $\gamma \in (0, 1)$, every exploratory step
strictly decreases the exploration probability: $\varepsilon_{t + 1} < \varepsilon_t$. -/
theorem epsSchedule_succ_lt {ε₀ γ : ℝ} (hε : 0 < ε₀) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (steps : ℕ) :
    epsSchedule ε₀ γ (steps + 1) < epsSchedule ε₀ γ steps := by
  have hpos : 0 < epsSchedule ε₀ γ steps := by rw [epsSchedule_def]; positivity
  rw [epsSchedule_succ]
  exact mul_lt_of_lt_one_right hpos hγ₁

/-- Asymptotic vanishing of the exploration probability when $|\gamma| < 1$:
$\lim_{t \to \infty} \varepsilon_0 \gamma^t = 0$. -/
theorem tendsto_epsSchedule_zero (ε₀ : ℝ) {γ : ℝ} (hγ : |γ| < 1) :
    Tendsto (epsSchedule ε₀ γ) atTop (𝓝 0) := by
  rw [show epsSchedule ε₀ γ = fun steps ↦ ε₀ * γ ^ steps from rfl]
  simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hγ).const_mul ε₀

end EpsGreedySchedule

section IndicatorEnsemble

variable {X ι : Type*} [Fintype ι]

/-- Piecewise-constant regression ensemble $\hat{R}(x) = \sum_{i \in \iota} w_i \mathbf{1}_{S_i}(x)$
modeling boosted tree / region-indicator predictors over regions `regions : ι → Set X` with leaf
weights `weights : ι → ℝ`. -/
noncomputable def indicatorEnsemble (regions : ι → Set X) (weights : ι → ℝ) (x : X) : ℝ :=
  ∑ i, (regions i).indicator (fun _ ↦ weights i) x

/-- Definitional expansion of `SolverSelection.indicatorEnsemble`. -/
theorem indicatorEnsemble_def (regions : ι → Set X) (weights : ι → ℝ) (x : X) :
    indicatorEnsemble regions weights x = ∑ i, (regions i).indicator (fun _ ↦ weights i) x := rfl

/-- At zero leaf weights, `indicatorEnsemble` vanishes identically. -/
@[simp, grind =]
theorem indicatorEnsemble_zero_weights (regions : ι → Set X) (x : X) :
    indicatorEnsemble regions 0 x = 0 := by
  simp [indicatorEnsemble_def]

/-- Additivity of `indicatorEnsemble` in the weight vector. -/
theorem indicatorEnsemble_add_weights (regions : ι → Set X) (w₁ w₂ : ι → ℝ) (x : X) :
    indicatorEnsemble regions (w₁ + w₂) x =
      indicatorEnsemble regions w₁ x + indicatorEnsemble regions w₂ x := by
  simp only [indicatorEnsemble_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hx : x ∈ regions i <;> simp [hx]

/-- Scalar homogeneity of `indicatorEnsemble` in the weight vector. -/
theorem indicatorEnsemble_smul_weights (regions : ι → Set X) (c : ℝ) (weights : ι → ℝ) (x : X) :
    indicatorEnsemble regions (c • weights) x = c * indicatorEnsemble regions weights x := by
  simp only [indicatorEnsemble_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hx : x ∈ regions i <;> simp [hx]

/-- `indicatorEnsemble` is constant across any two points sharing the same region-membership pattern
(in particular, on every intersection cell generated by `regions`). -/
theorem indicatorEnsemble_eq_of_mem_iff (regions : ι → Set X) (weights : ι → ℝ) {x y : X}
    (hmem : ∀ i, x ∈ regions i ↔ y ∈ regions i) :
    indicatorEnsemble regions weights x = indicatorEnsemble regions weights y := by
  simp only [indicatorEnsemble_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hx : x ∈ regions i
  · simp [hx, (hmem i).mp hx]
  · have hy : y ∉ regions i := fun hy ↦ hx ((hmem i).mpr hy)
    simp [hx, hy]

/-- On the intersection $\bigcap_{i \in J} S_i \cap \bigcap_{i \notin J} S_i^{\mathrm{c}}$ of a
prescribed active region set $J$, `indicatorEnsemble` takes the constant value $\sum_{i \in J} w_i$.
-/
theorem indicatorEnsemble_eq_sum_of_mem_iInter [DecidableEq ι] (regions : ι → Set X)
    (weights : ι → ℝ) (J : Finset ι) {x : X}
    (hJ : x ∈ (⋂ i ∈ J, regions i) ∩ (⋂ i ∈ Jᶜ, (regions i)ᶜ)) :
    indicatorEnsemble regions weights x = ∑ i ∈ J, weights i := by
  rw [indicatorEnsemble_def, ← Finset.sum_subset (Finset.subset_univ J)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact Set.indicator_of_mem ((Set.mem_iInter₂.mp hJ.1) i hi) _
  · intro i _ hiJ
    have hnot : x ∉ regions i := (Set.mem_iInter₂.mp hJ.2) i (Finset.mem_compl.mpr hiJ)
    exact Set.indicator_of_notMem hnot _

/-- When `regions` are pairwise disjoint and $x \in S_i$, `indicatorEnsemble` evaluates to $w_i$. -/
theorem indicatorEnsemble_eq_of_pairwiseDisjoint {regions : ι → Set X}
    (hdisj : Pairwise fun i j ↦ Disjoint (regions i) (regions j)) (weights : ι → ℝ)
    {i : ι} {x : X} (hx : x ∈ regions i) :
    indicatorEnsemble regions weights x = weights i := by
  rw [indicatorEnsemble_def, Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hx _
  · intro j _ hji
    exact Set.indicator_of_notMem (fun hxj ↦ Set.disjoint_left.mp (hdisj hji) hxj hx) _
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

end IndicatorEnsemble

section MultiInstanceExploration

/-- Overall probability $1 - \prod_{i \in \iota} (1 - \varepsilon_i)$ that at least one independent
algorithm instance explores when instance $i$ explores with probability $\varepsilon_i$. -/
def multiExploreProb {ι : Type*} [Fintype ι] (ε : ι → ℝ) : ℝ := 1 - ∏ i, (1 - ε i)

/-- Definitional expansion of `SolverSelection.multiExploreProb`. -/
theorem multiExploreProb_def {ι : Type*} [Fintype ι] (ε : ι → ℝ) :
    multiExploreProb ε = 1 - ∏ i, (1 - ε i) := rfl

/-- Over an empty family of instances, `multiExploreProb` equals $0$. -/
@[simp]
theorem multiExploreProb_empty {ι : Type*} [Fintype ι] [IsEmpty ι] (ε : ι → ℝ) :
    multiExploreProb ε = 0 := by simp [multiExploreProb_def]

/-- Over a single instance, `multiExploreProb` equals that instance's exploration rate. -/
@[simp]
theorem multiExploreProb_unique {ι : Type*} [Fintype ι] [Unique ι] (ε : ι → ℝ) :
    multiExploreProb ε = ε default := by simp [multiExploreProb_def]

/-- When every instance has zero exploration probability, `multiExploreProb` equals $0$. -/
@[simp, grind =]
theorem multiExploreProb_zero (ι : Type*) [Fintype ι] :
    multiExploreProb (fun _ : ι ↦ (0 : ℝ)) = 0 := by simp [multiExploreProb_def]

/-- If at least one instance explores with probability $1$, the overall exploration probability is
$1$. -/
theorem multiExploreProb_eq_one_of_eq_one {ι : Type*} [Fintype ι] {ε : ι → ℝ} {i : ι}
    (hi : ε i = 1) : multiExploreProb ε = 1 := by
  rw [multiExploreProb_def, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), sub_zero]

/-- On a nonempty family where every instance explores with probability $1$, `multiExploreProb`
equals $1$. -/
@[simp]
theorem multiExploreProb_one {ι : Type*} [Fintype ι] [Nonempty ι] :
    multiExploreProb (fun _ : ι ↦ (1 : ℝ)) = 1 :=
  let ⟨i⟩ := ‹Nonempty ι›
  multiExploreProb_eq_one_of_eq_one (i := i) rfl

/-- Closed-form expression $1 - (1 - c)^{|\iota|}$ for identical exploration probabilities $c$. -/
@[simp]
theorem multiExploreProb_const {ι : Type*} [Fintype ι] (c : ℝ) :
    multiExploreProb (fun _ : ι ↦ c) = 1 - (1 - c) ^ Fintype.card ι := by
  simp [multiExploreProb_def]

/-- If every instance exploration rate lies in $[0, 1]$, then `0 ≤ multiExploreProb ε`. -/
theorem multiExploreProb_nonneg {ι : Type*} [Fintype ι] {ε : ι → ℝ}
    (hε : ∀ i, 0 ≤ ε i ∧ ε i ≤ 1) : 0 ≤ multiExploreProb ε := by
  rw [multiExploreProb_def, sub_nonneg]
  exact Finset.prod_le_one₀ (fun i _ ↦ by linarith [(hε i).2]) (fun i _ ↦ by linarith [(hε i).1])

/-- If every instance exploration rate lies in $[0, 1]$, then `multiExploreProb ε ≤ 1`. -/
theorem multiExploreProb_le_one {ι : Type*} [Fintype ι] {ε : ι → ℝ}
    (hε : ∀ i, 0 ≤ ε i ∧ ε i ≤ 1) : multiExploreProb ε ≤ 1 := by
  rw [multiExploreProb_def]
  have hprod : 0 ≤ ∏ i, (1 - ε i) := Finset.prod_nonneg fun i _ ↦ by linarith [(hε i).2]
  linarith

/-- **Multi-Instance Independent Exploration Identity**: on any probability space $(\Omega, P)$,
for a finite family of mutually independent measurable exploration events $(E_i)_{i \in \iota}$, the
probability that at least one instance explores equals
`multiExploreProb (fun i ↦ P.real (E i))` $= 1 - \prod_{i \in \iota} (1 - P(E_i))$. -/
theorem prob_iUnion_eq_multiExploreProb {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P] {E : ι → Set Ω}
    (hMeas : ∀ i, MeasurableSet (E i)) (hIndep : ProbabilityTheory.iIndepSet E P) :
    P.real (⋃ i, E i) = multiExploreProb (fun i ↦ P.real (E i)) := by
  have hInter : P (⋂ i, (E i)ᶜ) = ∏ i, P ((E i)ᶜ) :=
    ((ProbabilityTheory.iIndepSet_iff_iIndep E P).mp hIndep).meas_iInter fun i ↦
      (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton (E i))).compl
  have hRealInter : P.real (⋂ i, (E i)ᶜ) = ∏ i, P.real ((E i)ᶜ) := by
    simp only [MeasureTheory.measureReal_def, hInter]
    rw [ENNReal.toReal_prod]
  have hUnion : P.real (⋃ i, E i) = 1 - P.real ((⋃ i, E i)ᶜ) := by
    have hc := MeasureTheory.probReal_compl_eq_one_sub (μ := P) (MeasurableSet.iUnion hMeas)
    linarith
  rw [hUnion, Set.compl_iUnion, hRealInter, multiExploreProb_def]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ MeasureTheory.probReal_compl_eq_one_sub (hMeas i)

/-- Strict monotonicity of the multi-instance exploration probability in the number of categorical
instances $k$ when each instance has exploration rate $\varepsilon \in (0, 1)$. -/
theorem multiExploreProb_fin_lt_succ {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (k : ℕ) :
    multiExploreProb (fun _ : Fin k ↦ ε) < multiExploreProb (fun _ : Fin (k + 1) ↦ ε) := by
  simp only [multiExploreProb_const, Fintype.card_fin]
  have hpow : (1 - ε) ^ (k + 1) < (1 - ε) ^ k := by
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos (by linarith) k) (by linarith)
  linarith

/-- For $2$ categorical solver instances (CPR vs. Schur-complement) at initial exploration rate
$\varepsilon = 1/2$, the overall exploration probability equals $3/4$. -/
theorem multiExploreProb_fin_two_half :
    multiExploreProb (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = 3 / 4 := by
  rw [multiExploreProb_const, Fintype.card_fin]; norm_num

/-- For the extended solver space of $19$ categorical solver instances at initial exploration rate
$\varepsilon = 1/2$, the overall exploration probability equals $1 - (1/2)^{19}$. -/
theorem multiExploreProb_fin_nineteen_half :
    multiExploreProb (fun _ : Fin 19 ↦ (1 / 2 : ℝ)) = 1 - (1 / 2 : ℝ) ^ 19 := by
  rw [multiExploreProb_const, Fintype.card_fin]
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hsub]

end MultiInstanceExploration

end SolverSelection
